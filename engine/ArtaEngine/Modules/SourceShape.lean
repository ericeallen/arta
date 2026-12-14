module
public import ArtaEngine.Modules.SourceScan
public import ArtaEngine.Structural
public import ArtaReader.Elaborate
public import ArtaReader.BookInput

public section
/-! Read each heading from its own chapter position. Re-reading a displayed
chapter starts at the same pinned base and has no access to an earlier reading. -/
namespace ArtaEngine.Modules
open Lean

/-- The two standing noun forms exercised by the registered heading fixture. -/
inductive NounRule where
  | ofType (phrase : String) (typeName : Name)
  | carrierOver (phrase : String) (className : Name)

/-- The book declarations in a source prefix, with their owners for the chapter
scope and the length of the input that bounds their universe encodings. -/
structure ShapingRows where
  private mk ::
  declarations : Array Json
  owners : Array Name
  inputLength : Nat
  digest : Option Digest := none

def ShapingRows.empty : ShapingRows := ⟨#[], #[], 0, none⟩

def ShapingRows.read (source : String) : ArtaReader.Read ShapingRows := do
  let rows ← (← Json.parse source).getArr?
  let owners ← rows.mapM ArtaReader.bookRowOwner
  let digest := if rows.isEmpty then none else some (Digest.ofBytes (Json.arr rows).compress.toUTF8)
  return ⟨rows, owners, source.length, digest⟩

structure ShapingBase where
  chapter : ChapterId
  namespaceRoot : Name
  publishedSource : Name
  host : ArtaReader.Signatures
  visible : Std.HashSet Name
  nouns : Array NounRule
  imports : Array (Name × ImportPin) := #[]
  bookRows : ShapingRows := .empty
  /-- A private template body needs its designated kernel-checked definition. -/
  checkedDefinition : Name → ArtaReader.Read ArtaReader.Signature :=
    fun n => throw s!"kernel check required for definition {n}"

/-- Preserve the formula reader's verdict at both the heading and the chain boundary. -/
def formulaReading {α : Type} (r : ArtaReader.FormulaRead α) : Except AdmissionError α :=
  r.result.mapError fun
    | .refused why => .refused why
    | .noVerdict why => .unavailable why

private def KernelExport.signatureSource (r : KernelExport) : ArtaReader.SignatureSource :=
  let (kind, value) := match r with
    | .definition d => (ArtaReader.SignatureKind.definition (d.safety == .safe), some d.value)
    | .inductiveType d => (.inductiveType (!d.isUnsafe), none)
    | .constructor c => (.constructor (!c.isUnsafe) ⟨c.induct, c.numParams, c.numFields⟩, none)
    | .recursor _ | .theoremHeader .. => (.other, none)
  ⟨r.header.name, r.header.levelParams, r.header.type, kind, value⟩

/-- Install a whole imported chapter at once so mutually referring signatures
see the completed block. Theorems contribute only their headers. -/
def ShapingBase.withExports (base : ShapingBase) (records : Array KernelExport) : Except AdmissionError ShapingBase := do
  let host ← formulaReading <| ArtaReader.extendSignatures base.host (records.map KernelExport.signatureSource)
    fun e => match Structural.constants Structural.termBudget e with
      | .ok names => pure names.toList
      | .error why => throw (.noVerdict why)
  return {base with host, visible := records.foldl (fun ns r => ns.insert r.header.name) base.visible}

def ShapingBase.withExport (base : ShapingBase) (record : KernelExport) : Except AdmissionError ShapingBase :=
  base.withExports #[record]

private def captured (b : StandingBinder) : ArtaReader.CapturedLocal :=
  { name := b.name, type := b.type, info := b.visibility, visible := !b.name.isAnonymous,
    value := b.value.map (·, false),
    activeClass := if b.visibility == .instImplicit then b.type.getAppFn.constName? else none }

private def atSite (base : ShapingBase) (scope : ChapterScope) (atByte : Nat)
    (explicit : Array StandingBinder := #[]) : ArtaReader.Search ArtaReader.InitialContext := do
  let mut names := []
  let mut scopes := []
  for op in scope.opens do
    match op with
    | .namespace_ n excluded => names := names ++ [.simple n excluded.toList]
    | .names n selected => names := names ++ selected.toList.map (fun short => .alias short (n ++ short))
    | .scopedRows n => scopes := scopes ++ [n]
  let lexical : ArtaReader.Scope := {
    namespaceName := scope.namespaceName, opens := names, activeScopes := scopes
    chapterNames := base.visible, site := .heading }
  ArtaReader.Context.fromSnapshot base.host lexical (.num `_artaFresh atByte)
    ((scope.standing ++ explicit).map captured).toList

private def ShapingBase.parseAtSite {Γ : ArtaReader.Binders} (base : ShapingBase) (c : ArtaReader.Context Γ)
    (text : String) : ArtaReader.FormulaRead ((t : ArtaReader.BookTable) ×
      ArtaReader.ParsedFormula (ArtaReader.Library.atScope c.scope) t Γ) := do
  liftM <| ArtaReader.readBookFormula base.checkedDefinition c base.bookRows.declarations base.bookRows.inputLength text

private def readTerm {Γ : ArtaReader.Binders} (base : ShapingBase) (c : ArtaReader.Context Γ) (text : String)
    (expected : Option (ArtaReader.Term Γ)) : ArtaReader.FormulaRead (ArtaReader.Term Γ) := do
  let ⟨_, tree⟩ ← base.parseAtSite c text
  ArtaReader.elaborateFormula c tree expected

/-- A domain may use an earlier standing binder. Close the body first, so those
uses survive even when they occur only in the domain of another retained binder. -/
private def closeClaim {Γ : ArtaReader.Binders} :
    List Bool → ArtaReader.Term Γ → Except String (Nat × ArtaReader.Term Γ)
  | [], body => return (0, body)
  | standing :: tail, .lam b t e bi => do
    let (count, claim) ← closeClaim tail e
    if standing then
      if let some independent := claim.dropNewest then return (count, independent)
    return (count + 1, .forallE b t claim bi)
  | _ :: tail, .letE b t v e nondep => do
    let (count, claim) ← closeClaim tail e
    return (count, .letE b t v claim nondep)
  | _ :: _, _ => throw "reader did not close the full heading telescope"

private def words (s : String) := (s.replace "\t" " ").splitOn " " |>.filter (!·.isEmpty)

private def nameOf (text : String) : Except String Name := do
  (text.splitOn ".").foldlM (init := .anonymous) fun parent part => do
    let first :: rest := part.toList | throw s!"empty name component: {text}"
    unless isIdFirst first && rest.all isIdRest do throw s!"unsupported identifier: {part}"
    return Name.str parent part

private def sentence (text : String) : Except String String := do
  unless text.endsWith "." do throw "unterminated heading sentence"
  return (text.dropEnd 1).trimAscii.toString

/-- A written binder is one name of the lexicon, by the check a formula's own binders pass. A
spelling that check refuses is refused here, so a heading never holds a binder that its formulas
cannot write. The refusal quotes the spelling. Its byte is where the sentence's first line begins:
the scanner keeps no finer position. -/
private def binderName (atByte : Nat) (text : String) : Except String ArtaReader.Ident :=
  (ArtaReader.Lexicon.check .binder text).mapError fun why => s!"sentence at byte {atByte}: {why}"

private def ordinaryBinding (atByte : Nat) (text : String) : Except String (List ArtaReader.Ident × String) := do
  let sep := if text.contains " : " then " : " else " ∈ "
  let names :: domain :: [] := text.splitOn sep | throw "expected a binder and its domain"
  let ns ← (names.splitOn ",").mapM (fun n => binderName atByte n.trimAscii.toString)
  unless !domain.isEmpty do throw "invalid binder group"
  return (ns, domain)

/-- SourceScan has already removed comments. The comma followed by an ellipsis
after the first word selects the list grammar, including its own diagnostics. -/
private def binding {Γ : ArtaReader.Binders} (ctx : ArtaReader.Context Γ) (text : String) :
    ArtaReader.FormulaRead (Option (ArtaReader.ListBinder (ArtaReader.Library.atScope ctx.scope) Γ)) := do
  let rest := (text.trimAsciiStart.dropWhile ArtaReader.Lexicon.wordChar).trimAsciiStart
  unless rest.startsWith "," && (rest.drop 1).trimAsciiStart.startsWith "…" do return none
  return some (← ArtaReader.parseListBinder ctx.scope Γ text (some .let_))

/-- Source-order allocation of the carrier universes. A section restores this count
with its standing binders. A heading starts with the count at its own site. -/
private structure ReadingScope extends ChapterScope where
  universeCount : Nat := 0

private structure Bindings where
  binders : Array StandingBinder := #[]
  universeCount : Nat

/-- Why a heading adds a binder. A written Let introduces data and a Suppose a fact. A binder the
shaper synthesizes for a standing noun's class keeps the class its checked type has. -/
private inductive BinderPurpose where
  | data | fact | synthesized

/-- The one place a binder enters a heading or a standing scope. A written name arrives as the
lexicon's checked `Ident`; only an instance or a hypothesis, which the author did not name, has none. -/
private def addBinder {Γ : ArtaReader.Binders} (ctx : ArtaReader.Context Γ)
    (standing : Array StandingBinder) (explicit : Bindings) (written : Option ArtaReader.Ident)
    (domain : ArtaReader.Term Γ) (visibility : BinderInfo) (purpose : BinderPurpose) : ArtaReader.Search Bindings := do
  let name : Name := written.elim .anonymous ArtaReader.Ident.name
  if let some token := written then
    if (standing ++ explicit.binders).any (·.name == name) then throw s!"binder already in scope: {token}"
  let checked ← ctx.asType domain
  -- The sort of the elaborated domain decides, whichever sentence wrote the binder.
  match purpose, (← ctx.classify checked).cls with
  | .data, .proposition => throw "Let requires a data domain"
  | .fact, .data => throw "Suppose requires a proposition"
  | _, _ => pure ()
  let count := if checked matches .sort (.succ (.param _)) then 1 else 0
  let erased ← liftM checked.toWireExpr
  return ⟨explicit.binders.push ⟨name,erased,visibility,none⟩, explicit.universeCount + count⟩

private def addBindings (base : ShapingBase) (scope : ChapterScope) (atByte : Nat)
    (explicit : Bindings) (text : String) (standing : Bool) : ArtaReader.FormulaRead Bindings := do
  let visibility := if standing then BinderInfo.implicit else .default
  let mut out := explicit
  let mut position := atByte
  for group in text.splitOn " and " do
    let groupSite := position
    position := position + group.utf8ByteSize + 5
    let ⟨locals, ctx, _⟩ ← atSite base scope groupSite out.binders
    if let some list ← binding ctx group then
      let ⟨site, sameScope⟩ := ctx.atBinder list.stem
      let domain ← ArtaReader.elaborateFormula site (sameScope.symm ▸ (← list.familyDomain)) none
      out ← addBinder ctx scope.standing out (some list.stem) domain visibility .data
    else if let [subject, phrase] := group.splitOn " be " then
      let n ← binderName atByte subject
      let mut resolved := false
      for row in base.nouns do
        match row with
        | .ofType spelling typeName =>
          if phrase == spelling then
            if resolved then throw (.refused s!"ambiguous standing noun: {phrase}")
            out ← addBinder ctx scope.standing out (some n) (← ctx.constant typeName) visibility .data
            resolved := true
        | .carrierOver spelling className =>
          if let [noun, parameter] := phrase.splitOn " over " then
            if noun == spelling then
              if resolved then throw (.refused s!"ambiguous standing noun: {phrase}")
              let arg ← readTerm base ctx parameter none
              let u := Level.param (Name.mkSimple s!"u_{out.universeCount + 1}")
              let carrier := ArtaReader.Term.sort (Γ := locals) (.succ u)
              out ← addBinder ctx scope.standing out (some n) carrier visibility .data
              let ⟨binders, current, _⟩ ← atSite base scope groupSite out.binders
              let carrier ← readTerm base current subject none
              let parameter ← ArtaReader.Term.fromWire binders (← liftM arg.toWireExpr)
              let inst ← current.call className [u] #[carrier,parameter]
              out ← addBinder current scope.standing out none inst .instImplicit .synthesized
              resolved := true
      unless resolved do throw (.noVerdict s!"unavailable standing noun: {phrase}")
    else
      let (names, domain) ← ordinaryBinding atByte group
      let ⟨_, tree⟩ ← base.parseAtSite ctx domain
      for name in names do
        -- The group shares its lexical scope. Each binder owns the fresh levels
        -- of its domain, including when the same Type* was written only once.
        let ⟨site, sameScope⟩ := ctx.atBinder name.name
        let domain ← ArtaReader.elaborateFormula site (sameScope.symm ▸ tree) none
        out ← addBinder ctx scope.standing out (some name) domain visibility .data
  return out

private inductive HeadingNode where
  | term {Γ : ArtaReader.Binders} (value : ArtaReader.Term Γ)
  | levels (values : List Level)

/-- Collect parameters from the closed heading in occurrence order. Each term and
level occurrence spends one step, including repeated occurrences in a shared DAG. -/
def headingUniverses {Γ : ArtaReader.Binders} (term : ArtaReader.Term Γ)
    (budget : Nat := Structural.termBudget) : Except AdmissionError (List Name) :=
  visit budget [.term term] {} []
where
  visit : Nat → List HeadingNode → NameSet → List Name → Except AdmissionError (List Name)
    | _, [], _, names => return names.reverse
    | 0, _ :: _, _, _ => throw (.unavailable "heading universe traversal budget exhausted")
    | fuel + 1, node :: tail, seen, names => do
      match node with
      | .levels [] => visit fuel tail seen names
      | .levels (u :: us) =>
        let pending := if us.isEmpty then tail else .levels us :: tail
        match u with
        | .zero => visit fuel pending seen names
        | .succ v => visit fuel (.levels [v] :: pending) seen names
        | .max a b | .imax a b => visit fuel (.levels [a,b] :: pending) seen names
        | .param n => if seen.contains n then visit fuel pending seen names
                      else visit fuel pending (seen.insert n) (n :: names)
        | .mvar _ => throw (.unavailable "unresolved universe in a heading")
      | .term t =>
        match t with
        | .var _ | .lit _ | .const _ [] => visit fuel tail seen names
        | .const _ us => visit fuel (.levels us :: tail) seen names
        | .sort u => visit fuel (.levels [u] :: tail) seen names
        | .app f a _ => visit fuel (.term f :: .term a :: tail) seen names
        | .lam _ d b _ | .forallE _ d b _ => visit fuel (.term d :: .term b :: tail) seen names
        | .letE _ t v b _ => visit fuel (.term t :: .term v :: .term b :: tail) seen names
        | .proj _ _ x => visit fuel (.term x :: tail) seen names

private def heading (base : ShapingBase) (scope : ReadingScope) (command : SourceScan.Command)
    (kind : DeclarationKind) : Except AdmissionError DeclarationReading := do
  let parsed ← (ArtaReader.parseHeadingName command.first.text).mapError .refused
  let n := parsed.id.inNamespace scope.namespaceName
  let atByte := command.first.span.startByte
  let mut arguments : Bindings := { universeCount := scope.universeCount }
  let scope := scope.toChapterScope
  let mut sentences := #[]
  let mut pending := ""
  let mut clauseStart := atByte
  for line in command.body do
    if pending.isEmpty then clauseStart := line.span.startByte
    pending := if pending.isEmpty then line.text else pending ++ " " ++ line.text
    if pending.endsWith "." then
      sentences := sentences.push (clauseStart, ← (sentence pending).mapError .refused)
      pending := ""
  unless pending.isEmpty do throw (.refused "unterminated sentence in heading")
  let some (conclusionSite, conclusion) := sentences.back? | throw (.refused "missing heading conclusion")
  for (clauseSite, clause) in sentences.pop do
    if clause.startsWith "Let " then
      arguments ← formulaReading (addBindings base scope clauseSite arguments (clause.drop 4).toString false)
    else if clause.startsWith "Suppose " then
      arguments ← formulaReading do
        let ⟨_, ctx, _⟩ ← atSite base scope clauseSite arguments.binders
        let prop ← readTerm base ctx (clause.drop 8).toString (some (.sort .zero))
        liftM (addBinder ctx scope.standing arguments none prop .default .fact)
    else throw (.unavailable s!"unsupported heading clause: {clause}")
  unless conclusion.startsWith "Then " do throw (.unavailable "heading requires a supported conclusion")
  let origins := List.replicate scope.standing.size true ++ List.replicate arguments.binders.size false
  let (parameterCount, closed, target) ← formulaReading do
    let ⟨_, ctx, _⟩ ← atSite base scope conclusionSite arguments.binders
    let closedClaim := ctx.close (← readTerm base ctx (conclusion.drop 5).toString (some (.sort .zero)))
    -- closeClaim's error is no verdict, which formulaReading reports as unavailable.
    let (parameterCount, closed) ← match closeClaim origins closedClaim with
      | .ok closing => pure closing
      | .error why => throw (.noVerdict why)
    return (parameterCount, closed, ← liftM closed.toWireExpr)
  let levels ← headingUniverses closed
  return {record := .theoremHeader ⟨n, levels, target⟩ [n], kind, parameterCount, origin := .written command.span,
          item := parsed.item.map (fun (k, part) => .item base.publishedSource
            (if kind == .conjecture then `Conjecture else `Theorem) k part),
          title := parsed.title}

private def opening (tokens : List String) : Except String (Array Opening) := do
  match tokens with
  | ["scoped"] => throw "open scoped has no namespace"
  | "scoped" :: ns => return (← ns.mapM (fun n => Opening.scopedRows <$> nameOf n)).toArray
  | [_, "hiding"] => throw "open hiding has no names"
  | ns :: "hiding" :: names => return #[.namespace_ (← nameOf ns) (← names.mapM nameOf).toArray]
  | ns :: first :: rest =>
    if first.startsWith "(" then
      let selection := String.intercalate " " (first :: rest)
      unless selection.endsWith ")" do throw "unterminated open selection"
      let names := words ((selection.drop 1).dropEnd 1).toString
      unless !names.isEmpty do throw "empty open selection"
      return #[.names (← nameOf ns) (← names.mapM nameOf).toArray]
    return (← (ns :: first :: rest).mapM (fun n => do return Opening.namespace_ (← nameOf n) #[])).toArray
  | [] => throw "empty open"
  | [ns] => return #[.namespace_ (← nameOf ns) #[]]

/-- One pass over the frozen chapter. A command with unknown semantics prevents
a shape. A heading sees only the scope established before its first byte. -/
def ShapingBase.readChapter (base : ShapingBase) (source : SourceSnapshot) : Except AdmissionError ChapterReadings := do
  let commands ← (SourceScan.commands source).mapError .refused
  let mut scope : ReadingScope := { fromByte := 0, namespaceName := base.namespaceRoot, rows := base.bookRows.owners }
  let mut scopes := #[scope.toChapterScope]
  let mut sourceDeclared := false
  let mut inRoot := false
  let mut sections : List (Name × ReadingScope × Bool) := []
  let mut decls := #[]
  let mut current := base
  let mut imports := #[]
  let mut remainingImports := base.imports
  let mut importsOpen := true
  for cmd in commands do
    let tokens := words cmd.first.text
    if let ["import", moduleName] := tokens then
      unless importsOpen && cmd.body.isEmpty do throw (.refused "imports must precede chapter commands")
      let n ← (nameOf moduleName).mapError .refused
      let #[(_, pin)] := remainingImports.filter (·.1 == n)
        | throw (.refused s!"missing or nonunique pinned import: {n}")
      remainingImports := remainingImports.filter (·.1 != n)
      imports := imports.push pin
      continue
    unless remainingImports.isEmpty do throw (.refused "source does not establish the pinned import base")
    importsOpen := false
    match tokens with
    | "Theorem" :: _ | "Conjecture" :: _ =>
      unless inRoot && sourceDeclared do throw (.refused "heading outside its declared source or namespace")
      let kind := if tokens.head? == some "Theorem" then DeclarationKind.theoremHeading else .conjecture
      let decl ← heading current scope cmd kind
      current ← current.withExport decl.record
      decls := decls.push decl
    | _ =>
      unless cmd.body.isEmpty do throw (.unavailable "unsupported chapter command with a body")
      match tokens with
      | ["compass_book", "source", key] =>
        if sourceDeclared then throw (.refused "duplicate published source declaration")
        sourceDeclared := true
        unless (← (nameOf key).mapError .refused) == base.publishedSource do
          throw (.refused "published source differs from its pin")
        continue
      | ["namespace", ns] =>
        let n ← (nameOf ns).mapError .refused
        unless inRoot || n == base.namespaceRoot do throw (.refused "namespace outside the registered chapter")
        sections := (n,scope,inRoot) :: sections
        scope := {scope with namespaceName := if inRoot then scope.namespaceName ++ n else n}
        inRoot := true
      | ["section"] | ["section", _] =>
        let n ← (tokens[1]?.mapM nameOf).mapError .refused
        sections := (n.getD .anonymous,scope,inRoot) :: sections
      | ["end"] | ["end", _] =>
        let (n, saved, inside) :: tail := sections | throw (.refused "end has no enclosing scope")
        if let some written := tokens[1]? then
          unless (← (nameOf written).mapError .refused) == n do throw (.refused "wrong end name")
        scope := saved
        inRoot := inside
        sections := tail
      | "open" :: ns => scope := {scope with opens := scope.opens ++ (← (opening ns).mapError .refused)}
      | "Throughout," :: "let" :: _ =>
        let text ← (sentence (cmd.first.text.dropPrefix "Throughout, let ").toString).mapError .refused
        let group ← formulaReading (addBindings current scope.toChapterScope cmd.first.span.startByte
          {universeCount := scope.universeCount} text true)
        scope := {scope with standing := scope.standing ++ group.binders, universeCount := group.universeCount}
      | _ => throw (.unavailable s!"unsupported chapter command: {cmd.first.text}")
      scope := {scope with fromByte := cmd.span.endByte}
      scopes := scopes.push scope.toChapterScope
  unless remainingImports.isEmpty do throw (.refused "source does not establish the pinned import base")
  unless sections.isEmpty do throw (.refused "unclosed chapter scope")
  unless sourceDeclared do throw (.refused "missing published source declaration")
  return ⟨imports, scopes, decls⟩

end ArtaEngine.Modules
