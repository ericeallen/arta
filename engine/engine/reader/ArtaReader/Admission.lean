module
public import ArtaReader.Grammar
public import ArtaReader.BookPattern

/-!
# Grammar Admission Checker

Checks that a formula grammar table (the fixed table plus any book-declared rows and precedence
rules) satisfies the 24 structural, lexical, and precedence conditions (`A1`–`V`) required for
unambiguous parsing.

**Design choices:**
- **Whole-table check and incremental extension with identical verdicts.** `check` validates an
  entire `Grammar.Table` (unrolling variadics, indexing heads/followers/forks/guards/runs, and
  running Kahn-based cycle detection `a6`), returning a sealed `Admitted` table carrying a proof
  of `R6` (`lexes`). `declare` adds one book declaration incrementally while preserving the exact
  same verdict and site attribution as `check` on the full table, and `combine` merges imported
  tables with an order-independent accept/refuse verdict (attributing refusals to the import that
  completes them).
- **Metered linear-time graph algorithms (`spend`).** Precedence checks (`g2`, `a6`) and
  word-run prefix-cover checks (`cover`, `runsCheck`) use hash maps, dynamic programming, and
  exclusive-ownership bucket updates (`addToBucket`) so admission stays within linear/polynomial
  charges on the request's search allowance (`SearchWork`) even on large books.

**Map:**
- `Condition`, `Problem`, `Index`: the 24 admission conditions and incremental grammar index.
- `compare`, `recordHead`, `follower`, `spelling`, `insertRow`, `runsCheck`, `variadicsCheck`,
  `segmentsCheck`: per-condition checks (`A1`–`A8`, `K1`–`K2`, `L`, `P`, `R2`–`R3`, `S`, `T`, `V`).
- `g1`, `g2`, `g3`, `owns`, `inOrder`, `a6`: precedence and owner checks (`G1`–`G3`, `O`, `A6`).
- `Admitted`, `check`, `checkPattern`, `declare`, `combine`: sealed admission entry points;
  `fixedAdmitted`, the fixed table's admission, which the reader's first declaration extends.
- `describe`: problems as an author reads them.
-/

public section
namespace ArtaReader.Admission
open Grammar ArtaStep5

/-- Take `cost` units of the request's allowance, exhausting it when fewer remain, as `Search.step`
takes one. -/
private def spend (cost : Nat := 1) : SearchWork Unit := fun n =>
  if cost ≤ n then some ((), n - cost) else none

/-- Pop pending items in order, spending one unit per pop. The visitor supplies the next worklist
and accumulator. Even a visitor that repeatedly puts its item back runs out of allowance: at most
the balance's pops succeed, and one more iteration sees an empty list or exhausts. -/
private def forWorklist {α β : Type} (roots : List α) (initial : β)
    (visit : α → List α → β → SearchWork (List α × β)) : SearchWork β := do
  let rec walk : Nat → List α → β → SearchWork β
    | _, [], state => pure state
    | 0, _ :: _, _ => Search.exhausted
    | bound + 1, item :: rest, state => do
      spend
      let (pending, state) ← visit item rest state
      walk bound pending state
  walk ((← get) + 1) roots initial

/-- The 24 grammar-admission conditions checked on fixed and book-declared notation tables. -/
inductive Condition where
  | A1 | A2 | A3a | A3b | A3c | A4 | A5 | A6 | A7 | A8 | G1 | G2 | G3 | R2 | R3 | R6 | L | K1 | K2 | O | P | S | T | V
  deriving DecidableEq, Repr

/-- A condition's name, as the conditions are written. -/
def Condition.name : Condition → String
  | .A1 => "A1" | .A2 => "A2" | .A3a => "A3a" | .A3b => "A3b" | .A3c => "A3c" | .A4 => "A4" | .A5 => "A5"
  | .A6 => "A6" | .A7 => "A7" | .A8 => "A8" | .G1 => "G1" | .G2 => "G2" | .G3 => "G3" | .R2 => "R2"
  | .R3 => "R3" | .R6 => "R6" | .L => "L" | .K1 => "K1" | .K2 => "K2" | .O => "O" | .P => "P" | .S => "S"
  | .T => "T" | .V => "V"

/-- The first site and the witnesses retain declaration identities and original byte spans. -/
structure Problem where
  condition : Condition
  site : Site
  witnesses : List Site := []
  deriving BEq, Repr

abbrev Problems := Array Problem

private def siteText : Site → String
  | .fixed production => s!"the fixed row '{production}'"
  | .written declaration => toString declaration.owner
  | .location owner _ => toString owner

/-- Problems as an author reads them: each condition, the site where it fails, and the sites it fails
against. -/
def describe (ps : Problems) : String :=
  "admission: " ++ "; ".intercalate (ps.toList.map fun p =>
    s!"{p.condition.name} at {siteText p.site}" ++
      if p.witnesses.isEmpty then "" else ", with " ++ ", ".intercalate (p.witnesses.map siteText))

private def issue (c : Condition) (s : Site) (others : List Site := []) : Problem := ⟨c, s, others⟩

private def opens : Kind → Bool
  | .generator | .toEnd | .list => true
  | _ => false

private def asLiteral : Part → Option Literal
  | .lit l => some l
  | _ => none

private def headLiteral : Head → Literal
  | .initial l | .afterHole l => l

/-- The unconsumed suffixes at the first difference. Every pair with this head
is compared once, including two separate declarations with identical values. -/
private def fork (p q : List Part) : List Part × List Part :=
  match p, q with
  | x :: xs, y :: ys => if x == y then fork xs ys else (p, q)
  | _, _ => (p, q)

private structure Continuation where
  shorter : Compared
  longer : Compared
  openEnd : Bool

/-- A row as admission compares it, with the join as the comma (`Production.joinAsComma`): the row
the grammar theorem's table holds. Every condition but T reads `row`; T's two tests of the join,
`joinCheck` and the one in `continuation`, read the pieces as written. -/
private structure Indexed where
  row : Compared
  written : List Part

/-- Each row enters admission here, once. -/
private def indexed (r : Production) : Indexed := ⟨r.joinAsComma, r.pieces⟩

/-- **T**: the join follows a hole of a list row. -/
private def joinCheck (e : Indexed) : SearchWork Problems := do
  spend e.written.length
  let mut out := #[]
  let mut previousHole := false
  for p in e.written do
    if p == .lit .join && (!previousHole || e.row.kind != .list) then out := out.push (issue .T e.row.site)
    previousHole := p == .hole
  return out

private structure ForkSites where
  literal : Site
  hole : Site

private structure Run where
  words : List String
  /-- The run as written. `spelling` adds the first run of each spelling only, so the runs of an index
  have a spelling each, and only the article can share one, with a row spelled `a`. -/
  spelling : String
  site : Site

private structure Index where
  rows : Std.HashMap Head (List Indexed) := {}
  starts : Std.HashMap Literal Site := {}
  infixes : Std.HashMap Literal (GroupId × Site) := {}
  -- Every following literal, and the subset after the head (A3b).
  followers : Std.HashMap Literal (List (GroupId × Site)) := {}
  afterHead : Std.HashMap Literal Site := {}
  forks : Std.HashMap Literal (List ForkSites) := {}
  guards : Std.HashMap Literal (List Continuation) := {}
  runs : List Run := []
  prefixes : List (Run × Run) := []
  wordClass : Std.HashMap String (Bool × Site) := {}
  symbolRole : Std.HashMap String (TokenRole × Site) := {}
  listSite : Option Site := none
  hasGroup : Bool := false

private def a5 (c : Continuation) (g : GroupId) (s : Site) (ps : Problems) : Problems :=
  if !c.openEnd || c.shorter.group == g then ps else ps.push (issue .A5 c.shorter.site [c.longer.site, s])

private def continuation (idx : Index) (shorter longer : Indexed) (next : Part) (ps : Problems) :
    SearchWork (Index × Problems) := do
  let short := shorter.row
  let long := longer.row
  let mut out := ps
  let openEnd := short.pieces.getLast? == some .hole
  unless openEnd do out := out.push (issue .A4 short.site [long.site])
  let ownList := short.kind == .list && long.kind == .list
  if (opens short.kind || opens long.kind) && !ownList then
    out := out.push (issue .K2 short.site [long.site])
  -- T: a list goes on into a longer one only through the joining comma, which no clause comma
  -- matches. That is the continuation `Kind.exemptsA5` assumes: through a plain comma, a clause comma
  -- would go on with the list too. `next` is the comma whether it was written as the join or not, so T
  -- reads the written piece.
  if ownList && longer.written[short.pieces.length]? != some (.lit .join) then
    out := out.push (issue .T short.site [long.site])
  let some l := asLiteral next | return (idx, out)
  if short.kind.exemptsA5 then return (idx, out)
  let c := ⟨short, long, openEnd⟩
  for (g, s) in idx.followers[l]?.getD [] do
    spend
    out := a5 c g s out
  if l == .token ")" .closing && [short, long].all (fun r => r.kind != .list && r.kind != .segment) then
    out := out.push (issue .P short.site [long.site])
  if short.kind != .list && long.kind != .list && l == commaLit then
    if let some s := idx.listSite then out := out.push (issue .T short.site [long.site, s])
  return ({idx with guards := idx.guards.insert l (c :: idx.guards[l]?.getD [])}, out)

private def compare (idx : Index) (r s : Indexed) (ps : Problems) : SearchWork (Index × Problems) := do
  match fork r.row.pieces s.row.pieces with
  | ([], []) => return (idx, ps.push (issue .A2 r.row.site [s.row.site]))
  | ([], x :: _) => continuation idx r s x ps
  | (x :: _, []) => continuation idx s r x ps
  | (.bind :: _, .hole :: _) | (.hole :: _, .bind :: _) =>
    return (idx, ps.push (issue .A8 r.row.site [s.row.site]))
  | (.lit l :: _, .hole :: _) => return addFork l r.row.site s.row.site
  | (.hole :: _, .lit l :: _) => return addFork l s.row.site r.row.site
  | _ => return (idx, ps)
where
  addFork (l : Literal) (a b : Site) : Index × Problems :=
    let ps := match idx.starts[l]? with
      | some owner => ps.push (issue .A3c a [b, owner])
      | none => ps
    ({idx with forks := idx.forks.insert l (⟨a, b⟩ :: idx.forks[l]?.getD [])}, ps)

private def recordHead (idx : Index) (head : Head) (r : Compared) (ps : Problems) :
    SearchWork (Index × Problems) := do
  let l := headLiteral head
  let mut out := ps
  if let some s := idx.afterHead[l]? then out := out.push (issue .A3b r.site [s])
  match head with
  | .initial _ =>
    if let some (_, s) := idx.infixes[l]? then out := out.push (issue .A3a r.site [s])
    if idx.starts.contains l then return (idx, out)
    for f in idx.forks[l]?.getD [] do
      spend
      out := out.push (issue .A3c r.site [f.literal, f.hole])
    return ({idx with starts := idx.starts.insert l r.site}, out)
  | .afterHole _ =>
    if let some s := idx.starts[l]? then out := out.push (issue .A3a r.site [s])
    if let some (g, s) := idx.infixes[l]? then
      if r.group != g then out := out.push (issue .A7 r.site [s])
      return (idx, out)
    return ({idx with infixes := idx.infixes.insert l (r.group, r.site)}, out)

private def follower (idx : Index) (r : Compared) (l : Literal) (after : Bool) (ps : Problems) :
    SearchWork (Index × Problems) := do
  let mut idx := idx
  let mut ps := ps
  if after then
    if let some s := idx.starts[l]? then ps := ps.push (issue .A3b r.site [s])
    if let some (_, s) := idx.infixes[l]? then ps := ps.push (issue .A3b r.site [s])
    idx := {idx with afterHead := idx.afterHead.insert l r.site}
  let sites := idx.followers[l]?.getD []
  spend sites.length
  unless sites.any (fun (g, _) => g == r.group) do
    for c in idx.guards[l]?.getD [] do
      spend
      ps := a5 c r.group r.site ps
    idx := {idx with followers := idx.followers.insert l ((r.group, r.site) :: sites)}
  return (idx, ps)

private def spelling (idx : Index) (r : Compared) (lit : Literal) (takes : Bool) (ps : Problems) :
    Index × Problems := Id.run do
  let .token s role := lit | return (idx, ps)
  if role == .word then
    if let some (prior, atSite) := idx.wordClass[s]? then
      return (idx, if prior == takes then ps else ps.push (issue .R3 r.site [atSite]))
    -- L compares the component words. R3 still uses the written spelling.
    let words := Lexicon.runWords s
    if words.isEmpty then return (idx, ps.push (issue .L r.site))
    return ({idx with wordClass := idx.wordClass.insert s (takes, r.site),
                      runs := ⟨words, s, r.site⟩ :: idx.runs},
            if words == ["a"] then ps.push (issue .L r.site [.fixed "article"]) else ps)
  if role == .binary || role == .trailing then
    if let some (prior, atSite) := idx.symbolRole[s]? then
      return (idx, if prior == role then ps else ps.push (issue .R2 r.site [atSite]))
    return ({idx with symbolRole := idx.symbolRole.insert s (role, r.site)}, ps)
  return (idx, ps)

/-- Record the two positions of a triple even if its third declaration arrives later.
The table of followers includes the initial hole for A5. A3b starts after the head. -/
private def insertRow (idx : Index) (e : Indexed) (ps : Problems) : SearchWork (Index × Problems) := do
  let r := e.row
  spend (1 + r.pieces.length)
  let some head := r.head | return (idx, ps.push (issue .A1 r.site))
  let mut (idx, out) ← recordHead idx head r ps
  let ends := r.pieces.getLast?
  if ends == some .bind then out := out.push (issue .A1 r.site)
  if opens r.kind && (!(r.pieces.head?.bind asLiteral).isSome || ends != some .hole) then
    out := out.push (issue .K1 r.site)
    if r.kind == .list then out := out.push (issue .T r.site)
  if r.kind == .list && idx.listSite.isNone then
    for c in idx.guards[commaLit]?.getD [] do
      spend
      if c.shorter.kind != .list && c.longer.kind != .list then
        out := out.push (issue .T r.site [c.shorter.site, c.longer.site])
    idx := {idx with listSite := some r.site}
  let mut previousHole := false
  let mut seen := false
  let mut previousLit := none
  for piece in r.pieces do
    if let some l := previousLit then
      (idx, out) := spelling idx r l (asLiteral piece).isNone out
    previousLit := asLiteral piece
    if let some (.token text _) := previousLit then spend text.utf8ByteSize
    if previousHole then
      if let some l := previousLit then
        (idx, out) ← follower idx r l seen out
        if r.kind == .list && l != commaLit then out := out.push (issue .T r.site)
      else out := out.push (issue .A1 r.site)
    previousHole := piece == .hole
    seen := seen || previousLit.isSome
  if let some l := previousLit then (idx, out) := spelling idx r l false out
  let peers := idx.rows[head]?.getD []
  for s in peers do
    spend (1 + min r.pieces.length s.row.pieces.length)
    (idx, out) ← compare idx e s out
  return ({idx with rows := idx.rows.insert head (e :: peers),
                    hasGroup := idx.hasGroup || r.toRow == groupRow.toRow}, out)

/-- Work backwards over the remainder. A cover may finish partway through its last run.
Each suffix is decided once, even when many cuts reach it, from every run: of the runs that begin a
cover of it, the one with the least spelling, and of the article and a row spelled `a`, the article,
which `runsCheck` lists first. So the cover found and the work charged depend on the runs, not on the
order they are listed in, which is the order the rows were indexed. -/
private def cover (rest : List String) (code : List Run) : SearchWork (Option (List Site)) := do
  let mut paths : Std.HashMap Nat (List Site) := {}
  let mut suffix_ : List String := []
  let mut n := 0
  for w in rest.reverse do
    n := n + 1
    suffix_ := w :: suffix_
    let mut best : Option (String × List Site) := none
    for r in code do
      spend (1 + min n r.words.length)
      let path? : Option (List Site) :=
        if suffix_.isPrefixOf r.words then some [r.site]
        else if r.words.isPrefixOf suffix_ then (paths[n - r.words.length]?).map (r.site :: ·)
        else none
      if let some path := path? then
        if best.all (fun b => r.spelling < b.1) then best := some (r.spelling, path)
    if let some (_, path) := best then paths := paths.insert n path
  return paths[n]?

/-- Only pairs containing a fresh word can create a new proper prefix.
An old pair can acquire a cover if a fresh word spells part of its remainder. -/
private def runsCheck (idx : Index) (fresh : List Run) (old : List Run) (ps : Problems) :
    SearchWork (Index × Problems) := do
  if fresh.isEmpty then return (idx, ps)
  let article : Run := ⟨["a"], "a", .fixed "article"⟩
  let code := article :: idx.runs
  let mut known := article :: old
  let mut pairs := idx.prefixes
  let mut inspect := []
  for (short, long) in pairs do
    let rest := long.words.drop short.words.length
    let mut suffix_ := rest
    let mut touches := false
    for _ in rest do
      for r in fresh do
        spend (1 + min r.words.length suffix_.length)
        if r.words.isPrefixOf suffix_ || suffix_.isPrefixOf r.words then touches := true
      suffix_ := suffix_.tail
    if touches then inspect := (short, long) :: inspect
  for r in fresh do
    for other in known do
      spend (1 + min r.words.length other.words.length)
      let (short, long) := if r.words.length < other.words.length then (r, other) else (other, r)
      if short.words.length < long.words.length && short.words.isPrefixOf long.words then
        pairs := (short, long) :: pairs
        inspect := (short, long) :: inspect
    known := r :: known
  let mut out := ps
  for (short, long) in inspect do
    if let some path ← cover (long.words.drop short.words.length) code then
      out := out.push (issue .L long.site (short.site :: path))
  return ({idx with prefixes := pairs}, out)

private def vSite (v : Variadic) : Site := .fixed (v.name ++ v.suffix)

private def variadicsCheck (vs : List ComparedVariadic) : SearchWork Problems := do
  let mut out := #[]
  let mut seen : Std.HashMap Head ComparedVariadic := {}
  for v in vs do
    let site := vSite v.toVariadic
    spend (1 + v.stem.length + v.segment.length)
    if v.segment.isEmpty || v.tail.isEmpty then out := out.push (issue .V site)
    if let some h := v.head then
      if let some w := seen[h]? then
        unless v.stem == w.stem && v.segment == w.segment do out := out.push (issue .V site [vSite w.toVariadic])
      else seen := seen.insert h v
    else out := out.push (issue .V site)
  return out

private structure Segment where
  row : Compared
  mark : Literal
  separator : Option Literal
  repeats : Nat

/-- Read a row of alternating terms and literals up to its one final marker. -/
private def segment? (r : Compared) : Option Segment := do
  let .hole :: .lit mark :: .hole :: rest := r.pieces.reverse | none
  let mut separator := none
  let mut repeats := 0
  let mut wantLit := true
  for p in rest do
    if wantLit then
      let .lit l := p | none
      if separator.any (· != l) then none
      separator := some l
      repeats := repeats + 1
    else if p != .hole then none
    wantLit := !wantLit
  guard wantLit
  return ⟨r, mark, separator, repeats⟩

/-- **S**, on the compared rows. `association` gives a group's association, from the table's
`declarations` group declarations. -/
private def segmentsCheck (association : GroupId → Association) (declarations : Nat) (rows : List Compared)
    (ps : Problems) : SearchWork (List Segment × Problems) := do
  let mut family : List Segment := []
  let mut out := ps
  for r in rows do
    spend
    if r.kind == .segment then
      spend r.pieces.length
      if let some member_ := segment? r then
        spend family.length
        if let some twin := family.find? (fun n => n.mark == member_.mark && n.repeats == member_.repeats) then
          out := out.push (issue .S r.site [twin.row.site])
        family := member_ :: family
      else out := out.push (issue .S r.site)
  for m in family do
    for r in rows do
      spend
      if r.head == some (.afterHole m.mark) && r.kind != .segment then
        out := out.push (issue .S r.site [m.row.site])
    for n in family do
      spend
      if m.mark == n.mark && (m.row.group != n.row.group ||
          (m.separator.isSome && n.separator.isSome && m.separator != n.separator)) then
        out := out.push (issue .S m.row.site [n.row.site])
      if m.mark != n.mark && n.row.head == some (.afterHole m.mark) then
        out := out.push (issue .S n.row.site [m.row.site])
    if let some sep := m.separator then
      spend (rows.length + family.length + declarations)
      unless association m.row.group == .left &&
          rows.any (fun r => r.kind == .plain && r.group == m.row.group && r.pieces == [.hole, .lit sep, .hole]) &&
          family.any (fun n => n.mark == m.mark && n.repeats + 1 == m.repeats) do
        out := out.push (issue .S m.row.site)
  return (family, out)

/-- Only a successful check constructs this table and its declaration indexes. -/
structure Admitted where
  private mk ::
  table : Grammar.Table
  private index : Index
  private segments : List Segment
  private bounds : List (Variadic × Nat)
  /-- Each written row's owner, with its row's site: what O reads when `declare` adds a row. -/
  private owners : Std.HashMap Lean.Name Site
  /-- R6 holds of every row the table holds and of every member of its variadic rows: the members
  of depth 0 and 1 decide the rest. Only `check` and `declare` construct this, after checking R6. -/
  lexes : table.lexRows.all (lexes ·.pieces) = true

/-- R6 reads each piece of each row it reads, and each byte of a token's text, as `declare` charges
a pattern. -/
private def lexCharge (rows : List Production) : SearchWork Unit :=
  spend (rows.foldl (fun n r => r.pieces.foldl (fun m p => m + cost p) (n + 1)) 0)
where
  cost : Part → Nat
    | .lit (.token s _) => 1 + s.utf8ByteSize
    | _ => 1

/-- The rows R6 refuses. -/
private def unlexed (rows : List Production) : List Production := rows.filter fun r => !lexes r.pieces

private theorem lexes_of_unlexed {rows : List Production} (h : unlexed rows = []) :
    rows.all (lexes ·.pieces) = true := by
  simpa [unlexed, List.filter_eq_nil_iff, List.all_eq_true] using h

private theorem lexes_written {t : Grammar.Table} {owner : Lean.Name} {span : OperandSpan} {shape : Shape}
    {groups : List (GroupId × Association)} {edges : List (GroupId × GroupId)}
    (hr : lexes (t.write owner span shape groups edges).1.pieces = true)
    (h : t.lexRows.all (lexes ·.pieces) = true) :
    (t.write owner span shape groups edges).2.lexRows.all (lexes ·.pieces) = true := by
  simp only [Table.lexRows_write, List.all_cons, hr, Bool.true_and]
  exact h

private def boundsFor (t : Grammar.Table) : SearchWork (List (Variadic × Nat)) := do
  let compared := t.joinAsComma
  let mut bounds := []
  for v in t.variadics do
    spend (t.rows.length + t.variadics.length + 1)
    bounds := (v, compared.bound v.joinAsComma) :: bounds
  return bounds.reverse

private def expand (v : Variadic) (first bound : Nat) : SearchWork (List Production) := do
  let count := bound + 1 - first
  let width := 1 + v.stem.length + v.tail.length
  spend (count * width + v.segment.length * (first + bound) * count / 2)
  return v.members first bound

private def endpoints (edges : List Edge) : SearchWork (List GroupId) := do
  let mut known : Std.HashSet GroupId := {}
  for e in edges do
    spend
    known := (known.insert e.high).insert e.low
  return known.toList

/-! ## Precedence: G1, G2, G3 and A6

G1, G2 and A6 are `Precedence`'s, which `Precedence.extend` applies to the reader's declarations;
here they read a table's declarations, with their sites. G3 is admission's alone. G2 and A6 give
`Precedence.undeclared`'s and `Precedence.cycle?`'s answers from sets and maps, where those search
lists, so that each reads every group and edge a bounded number of times and is charged for what it
reads. Searching the lists gave no verdict for a total order of 90 book groups. -/

/-- **G1**: one association per group. A declaration in force that gives a group another association
than the group's first declaration did is refused, with the first as witness. -/
private def g1 (t : Grammar.Table) : SearchWork (List Problem) := do
  let decls := t.declarations
  spend ((1 + decls.length) ^ 2)
  return (Precedence.conflicts (decls.map fun d => (d.group, d.association, d.site))).map
    fun (_, later, first) => issue .G1 later [first]

/-- The groups that rows, variadic rows and edges name, each with its site. -/
private def uses (rows : List Production) (vs : List Variadic) (edges : List Edge) :
    List (List GroupId × Site) :=
  rows.map (fun r => ([r.group], r.site)) ++ vs.map (fun v => ([v.group], vSite v)) ++
    edges.map fun e => ([e.high, e.low], e.site)

/-- **G2**: a row, a variadic row or an edge names only groups that a declaration in force names.
Each use reads each group it names once. -/
private def g2 (inForce : Std.HashSet GroupId) (named : List (List GroupId × Site)) : SearchWork (List Problem) := do
  spend (named.foldl (fun n u => n + 1 + u.1.length) 1)
  return named.filterMap fun (gs, s) => if gs.all inForce.contains then none else some (issue .G2 s)

/-- The sites of a table's declarations: its rows', its variadic rows', its edges' and its group
declarations', each list newest first. -/
private def sites (t : Grammar.Table) : List Site :=
  t.rows.map (·.site) ++ t.variadics.map vSite ++ t.edges.map (·.site) ++ t.groups.map (·.site)

/-- A table's declaration sites, oldest first: each site's first place in `sites`, read backwards.
`Table.write` gives each declaration a row at a written site of its own and puts its row, groups and
edges before the table's, so for a table built from declarations these are its declarations in the
order they were written, after the fixed table's. A site with no row, in a table written whole,
counts as older than every row, its group declarations before its edges. -/
private def declarationOrder (t : Grammar.Table) : SearchWork (List Site) := do
  let all := sites t
  spend (1 + all.length)
  let mut seen : Std.HashSet Site := {}
  let mut order := []
  for s in all do
    unless seen.contains s do
      seen := seen.insert s
      order := s :: order
  return order

/-- **O**: a row has one qualified owner. A written
row whose owner an earlier row holds is refused at its own site, with that row's site as witness.
`held` gives each owner its row's site; the owners `rows` add come back with the problems. -/
private def owns (held : Std.HashMap Lean.Name Site) (rows : List Production) :
    SearchWork (Std.HashMap Lean.Name Site × List Problem) := do
  spend (1 + rows.length)
  let mut held := held
  let mut out := []
  for r in rows do
    if let .written w := r.site then
      match held[w.owner]? with
      | some first => out := issue .O r.site [first] :: out
      | none => held := held.insert w.owner r.site
  return (held, out.reverse)

/-- O and G2 on a whole table, declaration before use: one fold over its
declaration sites, oldest first, each written site one declaration's (`Table.write`). At each site
the row is refused if an earlier row holds its owner (O), and the groups it declares join those in
force, the fixed declarations' first, which its rows, variadic rows and edges read (G2). `declare`
takes the same step for the one declaration it adds, so `check` and `declare` give one table one
verdict, naming the same row with the same problem. The owners come back for `Admitted`. -/
private def inOrder (t : Grammar.Table) : SearchWork (List Problem × Std.HashMap Lean.Name Site) := do
  let order ← declarationOrder t
  let named := uses t.rows t.variadics t.edges
  spend (1 + fixedDeclarations.length + t.groups.length + named.length + t.rows.length)
  let mut declaredAt : Std.HashMap Site (List GroupId) := {}
  for d in t.groups do declaredAt := declaredAt.insert d.site (d.group :: declaredAt.getD d.site [])
  let mut usedAt : Std.HashMap Site (List (List GroupId × Site)) := {}
  for u in named.reverse do usedAt := usedAt.insert u.2 (u :: usedAt.getD u.2 [])
  let mut rowsAt : Std.HashMap Site (List Production) := {}
  for r in t.rows do rowsAt := rowsAt.insert r.site (r :: rowsAt.getD r.site [])
  let mut inForce : Std.HashSet GroupId := Std.HashSet.ofList (fixedDeclarations.map (·.group))
  let mut held : Std.HashMap Lean.Name Site := {}
  let mut out : Array Problem := #[]
  for s in order do
    let (owners, refused) ← owns held (rowsAt.getD s [])
    held := owners
    out := out ++ refused
    for g in declaredAt.getD s [] do inForce := inForce.insert g
    if let some here := usedAt[s]? then out := out ++ (← g2 inForce here)
  return (out.toList, held)

/-- Whether a row is a book row: one a declaration wrote, not one of the fixed table's. -/
private def written (r : Production) : Bool :=
  match r.site with
  | .written _ => true
  | .fixed _ | .location .. => false

/-- **G3**: the Big shape puts a book generator in the pinned
generator group, and a tighter/looser clause on it that names that group restates one of the group's
pinned edges. A book generator joins the group and adds no edge to it; any other book group acquires
the edges it declares, edges to the generator group among them. G3 reads each generator's own row
and the edges declared at its site, so its verdict on a declaration is the same whatever else the
table holds, and in every order of the declarations. -/
private def g3 (rows : List Production) (edges : List Edge) : SearchWork (List Problem) := do
  let generators := rows.filter fun r => r.kind == .generator && written r
  spend ((1 + rows.length) + (1 + edges.length) * (1 + generators.length))
  let names (e : Edge) := e.high == .fixed .generator || e.low == .fixed .generator
  let clauses := edges.filter fun e => names e && generators.any (·.site == e.site)
  spend ((1 + clauses.length) * (1 + fixed.edges.length))
  let pinned (e : Edge) := fixed.edges.any fun p => p.high == e.high && p.low == e.low
  return (generators.filter (·.group != .fixed .generator)).map (issue .G3 ·.site) ++
    (clauses.filter (!pinned ·)).map (issue .G3 ·.site)

/-- `x` added to the bucket at `k`. The bucket leaves the map before `push` sees it, so `push` holds
its only reference and adds in place. A push onto a bucket the map still held would copy it whole,
so a group's bucket of `d` edges took time quadratic in `d` for `d` units of work.
`push` is a parameter only so that a validation control can watch each push made here
(`AdmissionControls.exclusiveBuckets`). -/
@[inline] def addToBucket [BEq κ] [Hashable κ] (m : Std.HashMap κ (Array α)) (k : κ) (x : α)
    (push : Array α → α → Array α := Array.push) : Std.HashMap κ (Array α) :=
  let bucket := m.getD k #[]
  let m := m.erase k
  m.insert k (push bucket x)

/-- The edges each group begins, each with its place in `edges`, in order. -/
private def edgesFrom (edges : List Edge) : SearchWork (Std.HashMap GroupId (Array (Edge × Nat))) := do
  let mut out : Std.HashMap GroupId (Array (Edge × Nat)) := {}
  for (e, i) in edges.zipIdx do
    spend
    out := addToBucket out e.high (e, i)
  return out

/-- The groups reachable from `starts` by `out`'s edges, `starts` among them, each once. -/
private def reachable (out : Std.HashMap GroupId (Array (Edge × Nat))) (edgeCount : Nat)
    (starts : List GroupId) : SearchWork (Array GroupId) := do
  let mut seen : Std.HashSet GroupId := {}
  let mut found : Array GroupId := #[]
  for g in starts do
    spend
    unless seen.contains g do
      seen := seen.insert g
      found := found.push g
  -- Each step reads one group of `found`, which a start or an edge put there once, so the steps
  -- are at most the starts and the edges.
  let mut next := 0
  for _ in [0:starts.length + edgeCount] do
    let some g := found[next]? | break
    next := next + 1
    for (e, _) in out.getD g #[] do
      spend
      unless seen.contains e.low do
        seen := seen.insert e.low
        found := found.push e.low
  return found

/-- The groups on a cycle among the edges that `groups` begin, or after one: those left by removing,
one at a time, a group that no edge from a group left enters (Kahn's algorithm). The edges that
`groups` begin end in `groups`. -/
private def cycleCore (out : Std.HashMap GroupId (Array (Edge × Nat))) (groups : Array GroupId) :
    SearchWork (Std.HashSet GroupId) := do
  let mut entering : Std.HashMap GroupId Nat := {}
  for g in groups do
    for (e, _) in out.getD g #[] do
      spend
      entering := entering.insert e.low (entering.getD e.low 0 + 1)
  spend (1 + groups.size)
  let mut removed := groups.filter (entering.getD · 0 == 0)
  -- A group is removed once, when the last edge into it from a group left goes.
  let mut next := 0
  for _ in [0:groups.size] do
    let some g := removed[next]? | break
    next := next + 1
    for (e, _) in out.getD g #[] do
      spend
      let d := entering.getD e.low 0 - 1
      entering := entering.insert e.low d
      if d == 0 then removed := removed.push e.low
  spend (removed.size + groups.size)
  let gone := Std.HashSet.ofArray removed
  return Std.HashSet.ofArray (groups.filter (!gone.contains ·))

/-- **A6**: the edges are acyclic. A cycle is refused at its first-listed edge, with its other edges
as witnesses; `declare` lists a declaration's edges first, so A6 refuses the declaration that
closes it. The cycle is `Precedence.cycle?`'s: from the first-listed edge between two groups on a
cycle or after one, walk back by the first-listed edge into each from such a group until a group
repeats. A6 finds it with maps, where `Precedence.cycle?` searches lists. With `starts`, A6 reads only
the groups reachable from them: `declare` passes the lower groups of its own edges. The prior table's
edges are acyclic, so a cycle runs through one of the new edges, and every group on a cycle or after
one is reachable from that edge's lower group; the groups found, and so the cycle, are the same. -/
private def a6 (edges : List Edge) (starts : Option (List GroupId) := none) : SearchWork (List Problem) := do
  let out ← edgesFrom edges
  let groups ← match starts with
    | some gs => reachable out edges.length gs
    | none => (·.toArray) <$> endpoints edges
  let core ← cycleCore out groups
  if core.isEmpty then return []
  -- The first-listed edge between two groups of the core, and the first-listed edge into each group
  -- of the core from one.
  let mut first : Option (Edge × Nat) := none
  let mut firstInto : Std.HashMap GroupId (Edge × Nat) := {}
  for g in groups do
    spend
    if core.contains g then
      for (e, i) in out.getD g #[] do
        spend
        if core.contains e.low then
          if first.all (i < ·.2) then first := some (e, i)
          if (firstInto[e.low]?).all (i < ·.2) then firstInto := firstInto.insert e.low (e, i)
  let some (start, _) := first | return []
  -- Every group of the core has an edge into it from the core, so the walk closes within the core's
  -- size: `visited` holds each group's step, and `walked` the edge taken at each step. The walk is
  -- charged its bound, and the cycle the core's size, not the steps taken, which follow the order the
  -- edges are listed in: so every order of a list of edges costs the same.
  let mut visited : Std.HashMap GroupId Nat := ({} : Std.HashMap GroupId Nat).insert start.low 0
  let mut walked : Array (Edge × Nat) := #[]
  let mut here := start.low
  let mut cycle : Array (Edge × Nat) := #[]
  spend (core.size + 1)
  for _ in [0:core.size + 1] do
    let some (e, i) := firstInto[here]? | break
    match visited[e.high]? with
    | some step =>
      cycle := #[(e, i)] ++ (walked.extract step walked.size).reverse
      break
    | none =>
      visited := visited.insert e.high (walked.size + 1)
      walked := walked.push (e, i)
      here := e.high
  spend (1 + core.size)
  let least := cycle.foldl (fun m (_, i) => min m i) edges.length
  let k := (cycle.findIdx? (·.2 == least)).getD 0
  match (cycle.extract k cycle.size ++ cycle.extract 0 k).toList.map (·.1.site) with
  | f :: path => return [issue .A6 f path]
  -- Not reached, as for `Precedence.cycle?`: refusing at the first edge of the core keeps A6 sound.
  | [] => return [issue .A6 start.site]

/-! ## The members of `the list` near a row

A row with the list's head can meet members of `the list` that the table does not write out. Admission reads,
beside each such row, every member a pairwise condition can compare with it, found by a walk through the members
that is a loop over a worklist and charged as it goes: a unit for each step, the pieces of each block it compares
and, before it builds a member, the member's pieces. A long row exhausts the allowance during the walk, never after
it, and the walk's stack is the worklist, not native frames. -/

/-- How far past the place where a member of `the list` parts from a row admission reads it: a member that agrees
with the row on its first `k` pieces is read if it has at most `k + listSlack` pieces. A pairwise condition on a
row and a member reads only their common pieces, the piece where they part or where one ends, and the next piece
of the longer; and from any place a member reaches with its first `k + 1` pieces, it ends within five more. -/
private def listSlack : Nat := 6

/-- Where a walk through the members of `the list` stands after a block: where a segment begins, after the head
or the joiner; after an item; or after a finish, where the member may end. -/
private inductive ListPlace where
  | segment | item | finish

/-- A walk through the members against a row's pieces: its length, where it parted from the row, if it has, and
the extra leading terms of each segment so far, newest first. -/
private structure ListWalk where
  length : Nat
  parted : Option Nat
  extras : List Nat

/-- The walk after `block`; `none` once it is more than `listSlack` pieces past where it parted. A member's
pieces are compared with the join as the comma, as the row's are. -/
private def ListWalk.extend (row : Array Part) (w : ListWalk) : List Part → Option ListWalk
  | [] => some w
  | p :: block =>
    let parted := if w.parted.isNone && row[w.length]? != some p.joinAsComma then some w.length else w.parted
    if parted.any (w.length + 1 > · + listSlack) then none
    else ListWalk.extend row {w with length := w.length + 1, parted} block

/-- The blocks a walk at `place` may append, in the order it tries them, each with the place after it and the
extra leading terms after it: a segment begins with an item; an item is followed by another item of its segment
or by its finish; and after a finish, where a member ends, the joiner begins another segment. -/
private def ListWalk.steps (w : ListWalk) : ListPlace → List (List Part × ListPlace × List Nat)
  | .segment => [(listItem, .item, 0 :: w.extras)]
  | .item => [(listItem, .item, match w.extras with | e :: es => (e + 1) :: es | [] => []),
              (listFinish, .finish, w.extras)]
  | .finish => [(listJoiner, .segment, w.extras)]

/-- `found` and `held` with the members of `the list` that agree with `pieces`, a row's pieces as compared, on
their first `k` pieces, for some `k`, and have at most `k + listSlack` pieces: every member a pairwise condition
can compare with the row. A member `held` holds is not added again. The walk is depth first, a member before the
members that go on from it, and it charges each step, each block it compares and each member before building it. -/
private def listNear (pieces : List Part) (held : Std.HashSet Site) (found : Array Production) :
    SearchWork (Std.HashSet Site × Array Production) := do
  let row := pieces.toArray
  spend listHead.length
  let some start := ({ length := 0, parted := none, extras := [] } : ListWalk).extend row listHead
    | return (held, found)
  forWorklist [(ListPlace.segment, start)] (held, found) fun (place, w) pending (held, found) => do
    let mut held := held
    let mut found := found
    if let .finish := place then
      if let first :: rest := w.extras.reverse then
        -- The walk has appended exactly the member's pieces.
        spend (1 + w.length)
        let m := listRow first rest
        unless held.contains m.site do
          held := held.insert m.site
          found := found.push m
    let mut grown := []
    for (block, next, extras) in w.steps place do
      spend block.length
      if let some w' := w.extend row block then grown := (next, {w' with extras}) :: grown
    return (grown.reverse ++ pending, (held, found))

/-- The members of `the list` that admission reads beside `rows`, a table's rows and its variadic rows' members,
and that `rows` do not hold, each once, in the order of the rows. Rows that hold the list's base read, beside each
row with the list's head that is not a member itself, the members near it (`listNear`); any other rows read only
the members they hold. Each row costs a unit, and a row with the list's head its pieces and, if it is of the list's
kind, the member `isListMember` builds to compare with it, which has at most six pieces for each of the row's
segments, of which a row of `n` pieces has at most `n + 1`. -/
def listMembersNear (rows : List Production) : SearchWork (List Production) := do
  spend
  let mut held : Std.HashSet Site := {}
  let mut beside : Array Production := #[]
  for r in rows.toArray do
    spend
    if r.pieces.head? == listHead.head? then
      spend r.pieces.length
      if r.kind == .list then spend (6 * (r.pieces.length + 1))
      if r.isListMember then held := held.insert r.site else beside := beside.push r
  if beside.isEmpty || !fixedLists.all (held.contains ·.site) then return []
  let mut found : Array Production := #[]
  for r in beside do
    (held, found) ← listNear r.joinAsComma.pieces held found
  return found.toList

/-- Validates an entire `Grammar.Table` against all 24 admission conditions (`A1`–`V`), returning
either the accumulated `Problems` or a sealed `Admitted` table carrying its incremental index and
R6 proof. -/
def check (t : Grammar.Table) : SearchWork (Except Problems Admitted) := do
  -- V reads only the table's variadic rows, before the fold in declaration order, and that is not a
  -- second procedure: the variadic rows are the base table's, since `declare` takes none and keeps
  -- its prior's bounds, so they stand at fixed sites before every declaration and no declaration can
  -- change V's verdict.
  let vs ← variadicsCheck (t.variadics.map Variadic.joinAsComma)
  unless vs.isEmpty do return .error vs
  let bounds ← boundsFor t
  let mut rows := t.rows
  for (v, bound) in bounds do rows := (← expand v 0 bound) ++ rows
  -- The members of `the list` near the rows stand after them, as its base stands after the book rows among the
  -- fixed rows, so a problem between a book row and a member names the two as it names a book row and a member
  -- of the base.
  rows := rows ++ (← listMembersNear rows)
  let entries := rows.map indexed
  let (ordered, owners) ← inOrder t
  let mut ps := ((← g1 t) ++ ordered ++ (← g3 t.rows t.edges) ++ (← a6 t.edges)).toArray
  for e in entries do ps := ps ++ (← joinCheck e)
  let (segments, segmentProblems) ← segmentsCheck t.association t.declarations.length (entries.map (·.row)) ps
  ps := segmentProblems
  let mut idx : Index := {}
  for e in entries do
    -- The binary view contains the shortest member of each segment family.
    if e.row.kind != .segment || e.row.pieces.length == 3 then (idx, ps) ← insertRow idx e ps
  unless idx.hasGroup do ps := ps.push (issue .P groupRow.site)
  (idx, ps) ← runsCheck idx idx.runs [] ps
  lexCharge t.lexRows
  if h : unlexed t.lexRows = [] then
    if ps.isEmpty then return .ok ⟨t, idx, segments, bounds, owners, lexes_of_unlexed h⟩
  return .error (ps ++ ((unlexed t.lexRows).map fun r => issue .R6 r.site).toArray)

/-- Consecutive word literals of a written pattern are one declared run. -/
private def fromPieces (pieces : List ArtaReader.Piece) : List Part := Id.run do
  let mut words := []
  let mut out := []
  for p in pieces do
    match p with
    | .literal s .word => words := s :: words
    | _ =>
      unless words.isEmpty do out := word (String.intercalate " " words.reverse) :: out
      words := []
      match p with
      | .field _ => out := .hole :: out
      | .literal s r => out := tok s r :: out
  unless words.isEmpty do out := word (String.intercalate " " words.reverse) :: out
  return out.reverse

/-- A book row's shape, from its written pattern: its pieces, its group and its kind. -/
def shapeOf (pattern : Pattern) (group : Group) : Shape :=
  let (pieces, kind) := match pattern with
    | .pieces ps => (fromPieces ps, Kind.plain)
    | .big symbol domain =>
      let fields := match domain with
        | .collection => [.hole]
        | .interval => [.hole, sep ":", .hole]
      ([tok (symbol ++ "[") .leading, .bind, sep "←"] ++ fields ++ [tok "]" .closing, .hole], Kind.generator)
  ⟨pieces, groupOf pieces group, kind⟩

/-- A book declaration's records added to a table (`Table.write`): the table `declare` checks, and
every table written whole from declarations, so that each written site names one declaration. -/
def assemble (t : Grammar.Table) (owner : Lean.Name) (span : OperandSpan) (pattern : Pattern) (group : Group)
    (groups : List (GroupId × Association) := []) (edges : List (GroupId × GroupId) := []) : Grammar.Table :=
  (t.write owner span (shapeOf pattern group) groups edges).2

private def checkSymbol (s : String) := !s.isEmpty && s.toList.all isOrdinarySymbol

/-- R5 and R2′ on a book row's written pattern (moved from Notation.lean, unchanged). -/
def checkPattern (pattern : Pattern) : Read Unit := do
  match pattern with
  | .big symbol _ => unless checkSymbol symbol || ["∑", "∏"].contains symbol do throw "illegal generator symbol"
  | .pieces ps =>
    if !ps.any (!·.isField) then throw "R2: a book row needs a fixed item"
    if (ps.zip (ps.drop 1)).any (fun (a,b) => a.isField && b.isField) then throw "R2: adjacent expression fields"
    let mut stack := []
    for p in ps do
      match p with
      | .field _ => pure ()
      | .literal s .word =>
        if s == "fun" || Tokens.conditionalWord s then throw s!"R5: structural word '{s}' in a book row"
        if s.contains '-' then Lexicon.compound (s.splitOn "-") else discard <| Lexicon.check .phraseWord s
      | .literal s .separator => unless s == "," do throw s!"R5: structural token '{s}' is owned by its production"
      | .literal s .opening =>
        if s == "(" then throw "round parentheses belong to the grouping production"
        let some mate := (delimiterPairs.lookup s).orElse fun _ => if symmetricBars.contains s then some s else none
          | throw s!"unknown encloser '{s}'"
        stack := mate :: stack
      | .literal s .closing =>
        unless stack.head? == some s do throw s!"unmatched closer '{s}'"
        stack := stack.drop 1
      | .literal s .superscript => throw s!"superscript '{s}' belongs to the fixed postfix production"
      | .literal s r =>
        if symmetricBars.contains s then throw "symmetric bars are reserved for enclosers"
        unless operatorSpelling s do throw s!"illegal operator '{s}'"
        if s == "|_" && r != .binary then throw "restriction requires its left and right operands"
        if s == "*" && r == .binary then throw "write ⋅ for infix multiplication"
    unless stack.isEmpty do throw "unclosed encloser in row"
    unless ps.getLast?.any ArtaReader.Piece.endsOperand do throw "R2′: the row must end in an operand end"
    -- The conditions accept an infix `√` or `¬` between two fields, which a reader takes for the prefix.
    if let [.field _, .literal s .binary, .field _] := ps then
      if s == "√" || s == "¬" then throw s!"'{s}' is a prefix operator"

/-- The fixed table's admission, on an allowance of its own. It depends on no input, so it is taken
once per process, at the first declaration, and charged to no request. -/
def fixedAdmitted : Thunk (Option Admitted) := Thunk.mk fun _ =>
  match (check fixed).run Search.defaultFuel with
  | some (.ok admitted, _) => some admitted
  | _ => none

/-- Add one book declaration with its precedence declarations, on the chapter's balance. -/
def declare (prior : Admitted) (owner : Lean.Name) (span : OperandSpan) (pattern : Pattern) (group : Group)
    (groups : List (GroupId × Association) := []) (edges : List (GroupId × GroupId) := []) :
    SearchWork (Except Problems Admitted) := do
  match pattern with
  | .big symbol _ => spend (1 + symbol.utf8ByteSize)
  | .pieces pieces =>
    for p in pieces do
      spend (match p with | .literal s _ => 1 + s.utf8ByteSize | .field _ => 1)
  let added := prior.table.write owner span (shapeOf pattern group) groups edges
  let r := added.1
  let t := added.2
  -- A row with the list's head brings the members of `the list` near it (`listMembersNear`), which can meet any
  -- row of the table, so the table is checked whole, as it is when a segment row's family grows.
  if r.pieces.head? == listHead.head? then return ← check t
  -- `Table.write` puts the declaration's edges first.
  let additions := t.edges.take edges.length
  -- The prior table passed O, G1, G2, G3 and A6, so only this declaration can break them, and A6
  -- need only search from its own edges. O and G2 are `inOrder`'s step for this one declaration,
  -- and the problems come in `check`'s order.
  let inForce := Std.HashSet.ofList (t.declarations.map (·.group))
  spend (1 + t.declarations.length)
  let (owners, refused) ← owns prior.owners [r]
  let precedence := (← g1 t) ++ refused ++ (← g2 inForce (uses [r] [] additions)) ++ (← g3 [r] additions) ++
    (← if additions.isEmpty then pure [] else a6 t.edges (some (additions.map (·.low))))
  let mut idx := prior.index
  let mut out := precedence.toArray
  let mut bounds := []
  let e := indexed r
  for (v, old) in prior.bounds do
    spend
    let compared := v.joinAsComma
    let bound := if e.row.head == compared.head then max old (v.bound r.pieces.length) else old
    bounds := (v, bound) :: bounds
    if bound > old then
      -- Non-book segment templates require a new family check if their size changes.
      if v.kind == .segment then return ← check t
      if let some head := compared.head then
        -- V and the old bound preserve every old fork, guard and follower.
        -- Only the incoming row can distinguish these longer members.
        let members ← expand v (old + 1) bound
        idx := {idx with rows := idx.rows.insert head (members.map indexed ++ idx.rows[head]?.getD [])}
  let oldWords := idx.wordClass.size
  out := out ++ (← joinCheck e)
  (idx, out) ← insertRow idx e out
  let fresh := idx.runs.take (idx.wordClass.size - oldWords)
  (idx, out) ← runsCheck idx fresh prior.index.runs out
  for s in prior.segments do
    spend
    if e.row.head == some (.afterHole s.mark) then out := out.push (issue .S r.site [s.row.site])
  lexCharge [r]
  if hr : lexes r.pieces = true then
    if out.isEmpty then
      return .ok ⟨t, idx, prior.segments, bounds.reverse, owners, lexes_written hr prior.lexes⟩
    return .error out
  return .error (out.push (issue .R6 r.site))

/-- A site's records in one table: the rows, variadic rows, edges and group declarations written
there, each list in the table's order. -/
private structure Records where
  rows : List Production := []
  variadics : List Variadic := []
  edges : List Edge := []
  groups : List GroupDeclaration := []
  deriving BEq

/-- The units comparing a site's records reads: one per record and one per piece of each row. -/
private def Records.size (r : Records) : Nat :=
  r.rows.foldl (fun n p => n + 1 + p.pieces.length) 0 +
  r.variadics.foldl (fun n v => n + 1 + v.stem.length + v.segment.length + v.tail.length) 0 +
  r.edges.length + r.groups.length

/-- Each site's records in `t`, one unit per record. -/
private def recordsAt (t : Grammar.Table) : SearchWork (Std.HashMap Site Records) := do
  spend (1 + (sites t).length)
  let add (m : Std.HashMap Site Records) (s : Site) (f : Records → Records) := m.insert s (f (m.getD s {}))
  let mut out := t.rows.foldr (fun r m => add m r.site fun x => {x with rows := r :: x.rows}) {}
  out := t.variadics.foldr (fun v m => add m (vSite v) fun x => {x with variadics := v :: x.variadics}) out
  out := t.edges.foldr (fun e m => add m e.site fun x => {x with edges := e :: x.edges}) out
  return t.groups.foldr (fun g m => add m g.site fun x => {x with groups := g :: x.groups}) out

/-- The table in force where a chapter opens: the fixed table and each import's table together, each
declaration once, as its site identifies it. The verdict is `check`'s on the union, whatever the
order of the imports. A refusal is located at the import that completes it, the first by which every
declaration the problem names is in force, with the problem's own sites as witnesses.

A declaration at a site that the fixed table or an earlier import holds is taken from there. A
written site names one declaration (`Table.write`), so a declaration that two imports hold, one
extending the other, is in force once, and two declarations of one owner are two rows, the later of
which O refuses. An import whose records at a held site differ from the ones held there is refused
with O at that import, the held site its witness: one site cannot hold two declarations. -/
def combine (imports : List (Site × Admitted)) : SearchWork (Except Problems Admitted) := do
  let base := sites fixed
  spend base.length
  let fixedSites : Std.HashSet Site := Std.HashSet.ofList base
  let mut union := fixed
  let mut first : Std.HashMap Site Nat := {}
  let mut recordsHeld ← recordsAt fixed
  let mut conflicts : Problems := #[]
  for ((importSite, a), k) in imports.zipIdx do
    let t := a.table
    spend (2 * (1 + (sites t).length))
    let held (s : Site) := fixedSites.contains s || first.contains s
    union := { rows := t.rows.filter (!held ·.site) ++ union.rows,
               variadics := t.variadics.filter (fun v => !held (vSite v)) ++ union.variadics,
               edges := t.edges.filter (!held ·.site) ++ union.edges,
               groups := t.groups.filter (!held ·.site) ++ union.groups }
    let mine ← recordsAt t
    let mut seen : Std.HashSet Site := {}
    for s in sites t do
      if seen.contains s then continue
      seen := seen.insert s
      let records := mine.getD s {}
      if held s then
        let prior := recordsHeld.getD s {}
        spend (1 + prior.size + records.size)
        unless prior == records do conflicts := conflicts.push (issue .O importSite [s])
      else
        first := first.insert s k
        recordsHeld := recordsHeld.insert s records
  unless conflicts.isEmpty do return .error conflicts
  match ← check union with
  | .ok admitted => return .ok admitted
  | .error ps =>
    spend (ps.foldl (fun n p => n + 1 + p.witnesses.length) 0)
    return .error <| ps.map fun p =>
      let named := p.site :: p.witnesses
      match (named.filterMap (first[·]?)).max? with
      | some k => ⟨p.condition, (imports[k]?.map (·.1)).getD p.site, named⟩
      | none => p

end ArtaReader.Admission
