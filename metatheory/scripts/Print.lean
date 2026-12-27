import Lean
import Arta.Rules
import Arta.Sanity

/-! Print the calculus directly from the environment of this import. Syntax constructors
have surface spellings. Rule premises, conclusions, record fields and productions are
discovered by opening the corresponding constructor types with Lean's telescope API. -/

open Lean Meta

namespace ArtaPrint

set_option pp.structureInstances.defaults true
set_option pp.deepTerms true
set_option pp.fieldNotation.generalized false

private def shortName (n : Name) := n.getString!

/-- Shared surface spellings for grammar productions and occurrences in rules. -/
private def syntaxView : Name → List String → Option String
  | ``Arta.Proof.have, [m, r, h, φ, j, p] => some s!"have^{m} {r} {h} : {φ} by {j} · {p}"
  | ``Arta.Proof.show, [r, φ, j] => some s!"show {r} {φ} by {j}"
  | ``Arta.Proof.suffices, [r, φ, j, p] => some s!"suffices {r} {φ} by {j} · {p}"
  | ``Arta.Proof.let, [x, a, p] => some s!"let {x} : {a} · {p}"
  | ``Arta.Proof.suppose, [h, φ, p] => some s!"suppose {h} : {φ} · {p}"
  | ``Arta.Proof.choose, [r, x, a, h, φ, j, p] => some s!"choose {r} {x} : {a}, {h} : {φ} by {j} · {p}"
  | ``Arta.Proof.take, [a, p] => some s!"take {a} · {p}"
  | ``Arta.Proof.letDef, [x, h, a, p] => some s!"let {x} = {a} naming equation {h} · {p}"
  | ``Arta.Proof.split, [parts] => some ("split {" ++ parts ++ "}")
  | ``Arta.Proof.cases, [xs, vs, e, bs, r, side, arms] =>
    some (s!"cases {xs} for {vs} via {e} {bs} (reason {r}, side {side}) " ++ "{" ++ arms ++ "}")
  | ``Arta.SplitPart.mk, [_, h, p] => some s!"{h} : {p}"
  | ``Arta.CaseArm.mk, [_, c, ys, p] => some s!"{c} {ys} · {p}"
  | ``Arta.Reason.mk, [w, facts, citations] => some ("(" ++ String.intercalate "; " [w, facts, citations] ++ ")")
  | ``Arta.JustificationForm.block, [p] => some ("{" ++ p ++ "}")
  | ``Arta.JustificationForm.just, [j] | ``Arta.Component.just, [j] => some j
  | ``Arta.Justification.term, [t] | ``Arta.Argument.term, [t] | ``Arta.Component.term, [t] => some t
  | ``Arta.Argument.hole, [] => some "_"
  | ``Arta.Builtin.refl, [] => some "Eq.refl"
  | ``Arta.Builtin.eq, [] => some "Eq"
  | ``Arta.Builtin.exists, [] => some "Exists"
  | ``Arta.Builtin.not, [] => some "Not"
  | ``Arta.Builtin.false, [] => some "False"
  | ``Arta.Justification.app, [c, args] => some s!"{c} {args}"
  | ``Arta.Justification.tuple, [bs] => some s!"⟨{bs}⟩"
  | ``Arta.Justification.closer, [κ, ts] | ``Arta.Argument.closer, [κ, ts] => some s!"{κ}[{ts}]"
  | ``Arta.Head.fact, [h] => some h
  | ``Arta.Head.result, [r, us] => some s!"{r}.⟨{us}⟩"
  | _, _ => none

private def parens (needed : Bool) (s : String) := if needed then "(" ++ s ++ ")" else s

/-- A dependent match can generalize a proof that no alternative inspects or uses.
Erase that column only when all its patterns bind the same unused local proof. -/
private def omitUnusedProof (stx : Syntax) : MetaM (Option Syntax) := do
  let `(match $subject:term, $h:ident with $[| $pat:term, $unused:ident => $rhs:term]*) := stx
    | return none
  let some decl := (← getLCtx).findFromUserName? h.getId | return none
  unless (← isProp decl.type) && unused.all (·.getId == h.getId) do return none
  if (rhs ++ pat).any (fun t => (t.raw.find? (fun s => s.isIdent && s.getId == h.getId)).isSome) then
    return none
  return some (← `(match $subject:term with $[| $pat:term => $rhs:term]*)).raw

private def displaySyntax (stx : Syntax) : MetaM Syntax := do
  if let some reduced ← omitUnusedProof stx then return reduced
  if let `(have $n:ident := $v:term; $body:term) := stx then
    return (← `(let $n:ident := $v:term; $body:term)).raw
  return stx

private def pretty (e : Expr) : MetaM String := do
  let lctx ← getLCtx
  let names := lctx.foldl (init := lctx) fun ctx decl =>
    if decl.userName == `Sg then ctx.setUserName decl.fvarId (.mkSimple "Σ") else ctx
  withLCtx names (← getLocalInstances) do
    withTheReader Core.Context (fun ctx => {ctx with openDecls := [.simple `Arta []]}) do
      let stx ← (← PrettyPrinter.delab e).raw.rewriteBottomUpM displaySyntax
      return ((← PrettyPrinter.ppTerm ⟨stx⟩).pretty 88).replace "«Σ»" "Σ"

private def localName (x : Expr) : MetaM String := do
  let n := (← x.fvarId!.getDecl).userName.eraseMacroScopes
  return if n == `Sg then "Σ" else n.toString (escape := false)

private partial def freshBinder (ctx : LocalContext) (bound : List String) (i := 0) : String :=
  let name := if i == 0 then "y" else s!"y{i}"
  if bound.contains name || (ctx.findFromUserName? (.mkSimple name)).isSome then freshBinder ctx bound (i+1)
  else name

/-- Render an expression without dropping any premises. Unknown forms go through Lean's
delaborator, so adding a rule or a new shape cannot leave a blank in the specification. -/
private partial def view (e : Expr) (prec : Nat := 0) (bound : List String := []) : MetaM String := do
  let e := e.consumeMData
  if e.isFVar then return ← localName e
  if let .lam n _ _ _ := e then
    if !n.isAnonymous then
      return ← lambdaTelescope e fun xs body => do
        let params ← xs.mapM localName
        return parens (prec > 20) s!"λ {" ".intercalate params.toList} · {← view body 0 bound}"
  if let .forallE n dom body bi := e then
    return ← withLocalDecl n bi dom fun x => do
      let left ← view dom 26 bound
      let right ← view (body.instantiate1 x) 0 bound
      if body.hasLooseBVar 0 then
        return parens (prec > 20) s!"∀ ({← localName x} : {left}), {right}"
      return parens (prec > 25) s!"{left} → {right}"
  let f := e.getAppFn
  let head ← if f.isFVar then pure (← f.fvarId!.getDecl).userName else pure (f.constName?.getD .anonymous)
  let args := e.getAppArgs.toList
  let render (a : Expr) (p : Nat) := view a p bound
  let v (a : Expr) := render a 0
  let context (sg u ctx : Expr) := do return s!"{← v sg}; {← v u}; {← v ctx}"
  let protect (s : String) := parens (prec > 40) s
  let binder := freshBinder (← getLCtx) bound
  let levels (us : Expr) := do
    if let some (_, ts) := us.listLit? then
      if ts.isEmpty then return ""
      return ".⟨" ++ String.intercalate ", " (← ts.mapM v) ++ "⟩"
    return s!".⟨{← v us}⟩"
  if (← getEnv).isConstructor head && (← getEnv).getModuleIdxFor? head ==
      (← getEnv).getModuleIdxFor? ``Arta.Proof then
    let words ← args.mapM v
    return (syntaxView head words).getD (String.intercalate " " (shortName head :: words))
  match head, args with
  | ``Arta.Derivation, [h, l, sg, u, j] =>
    if (← v h) == "H" && (← v l) == "L" && (← v sg) == "Σ" && (← v u) == "U" then render j prec
    else return s!"Derivation({← v h}, {← v l}, {← v sg}, {← v u}) [{← v j}]"
  | ``Arta.Judgment.mk, [ctx, subject, goal, term] =>
    let Γ ← v ctx
    let G ← v goal
    let t ← v term
    match subject.getAppFn.constName?.getD .anonymous, subject.getAppArgs.toList with
    | ``Arta.Subject.proof, [p] => return s!"{Γ} ⊢ {← v p} ⇐ {G} ⇝ {t}"
    | ``Arta.Subject.obligation, [r,j] => return s!"{Γ} ⊢ₒ {← v r} ; {← v j} ⇐ {G} ⇝ {t}"
    | ``Arta.Subject.just, [j] => return s!"{Γ} ⊢ⱼ {← v j} ⇒ {t} : {G}"
    | ``Arta.Subject.argument, [a] => return s!"{Γ} ⊢ₐ {← v a} ⇒ {t} ⇐ {G}"
    | ``Arta.Subject.component, [a] => return s!"{Γ} ⊢ᵦ {← v a} ⇒ {t} ⇐ {G}"
    | _, _ => pretty e
  | ``Arta.Reading, [_, _, sg, u, ctx, mode, t, expected, term] =>
    let kind ← if mode.isConstOf ``Bool.true then pure "stated" else if mode.isConstOf ``Bool.false then pure "raw"
      else v mode
    return s!"{← context sg u ctx} ⊢ read[{kind}]({← v t}, {← v expected}) = {← v term}"
  | ``Arta.Language.met, [_, _, sg, u, ctx, r, t] =>
    return s!"{← v r} is met by {← v t} in {← context sg u ctx}"
  | ``Arta.Host.typing, [_, sg, u, ctx, t, a] | `typing, [sg, u, ctx, t, a] =>
    return parens (prec > 0) s!"{← context sg u ctx} ⊢ {← v t} : {← v a}"
  | ``Arta.Host.equal, [_, sg, u, ctx, a, b] | `equal, [sg, u, ctx, a, b] =>
    return parens (prec > 0) s!"{← context sg u ctx} ⊢ {← v a} ≡ {← v b}"
  | ``Arta.Host.IsProp, [_, sg, u, ctx, a] => return s!"{← context sg u ctx} ⊢ {← v a} : Prop"
  | ``Arta.Host.IsType, [_, sg, u, ctx, a] => return s!"{← v a} is a type in {← context sg u ctx}"
  | ``Arta.Host.SWF, [_, sg] | ``Arta.SigWellFormed, [_, sg] => return s!"WFsig({← v sg})"
  | ``Arta.Host.WF, [_, sg, u, ctx] | ``Arta.WellFormed, [_, sg, u, ctx] =>
    return s!"WFtel({← context sg u ctx})"
  | ``Arta.Realization, [typing, equal, s, t, u, units, fixed, σ] =>
    return s!"Realization({← v typing}, {← v equal}, {← v s}, {← v t}, {← v u}, {← v units}, {← v fixed}, {← v σ})"
  | ``Arta.Telescope.fresh, [ctx, x] => return s!"{← v x} fresh for {← v ctx}"
  | ``Arta.Telescope.bind, [ctx, x, a] => return s!"{← v ctx}, {← v x} : {← v a}"
  | ``Arta.Telescope.define, [ctx, x, a, t] => return s!"{← v ctx}, {← v x} : {← v a} := {← v t}"
  | ``Arta.Telescope.mark, [ctx, h, x, a] => return s!"{← v ctx}, {← v h} : {← v a} [equation of {← v x}]"
  | ``Arta.Host.whnf, [_, sg, u, a] | `whnf, [sg, u, a] => return s!"whnf[{← v sg}; {← v u}]({← v a})"
  | ``Arta.Term.free, [x] | ``Arta.Head.term, [x] => v x
  | ``Arta.Term.prop, [] => return "Prop"
  | ``Arta.Term.sort, [u] => return s!"Sort {← v u}"
  | ``Arta.Term.app, [f,a] => return parens (prec > 100) s!"{← render f 100} {← render a 101}"
  | ``Arta.Term.const, [c,us] => return s!"{← v c}{← levels us}"
  | ``Arta.Term.bound, [i] =>
    if let some d ← getNatValue? i then if let some x := bound[d]? then return x
    return s!"bound({← v i})"
  | ``Arta.Term.all, [x,a,b] =>
    if x.isFVar then return protect s!"Π {← v x} : {← v a} · {← v b}"
    return s!"Term.all({← v x}, {← v a}, {← v b})"
  | ``Arta.Term.letE, [a,t,b] => return protect s!"let {binder} : {← v a} := {← v t} in {← view b 0 (binder :: bound)}"
  | ``Arta.Term.pi, [a,b] => return protect s!"Π {binder} : {← v a} · {← view b 0 (binder :: bound)}"
  | ``Arta.Term.lam, [a,b] => return protect s!"λ {binder} : {← v a} · {← view b 0 (binder :: bound)}"
  | ``Arta.Term.openAt, [a, n, b] =>
    if (← getNatValue? n) == some 0 then return s!"{← render b 100}[{← v a}/{binder}]"
    else pretty e
  | ``Arta.Term.lambda, [x,a,b] =>
    if x.isFVar then return protect s!"λ {← v x} : {← v a} · {← v b}"
    return s!"Term.lambda({← v x}, {← v a}, {← v b})"
  | ``Arta.Term.lets, [x,a,t,b] => return protect s!"let {← v x} : {← v a} := {← v t} in {← v b}"
  | ``Arta.Term.arrow, [a,b] => return parens (prec > 25) s!"{← render a 26} → {← render b 25}"
  | ``Arta.Term.apps, [fn, as] =>
    let terms ← if let some (_, ts) := as.listLit? then ts.mapM (render · 101)
      else do
        let sequence ← v as
        pure [parens (sequence.any Char.isWhitespace) sequence ++ "…"]
    return parens (prec > 100) (String.intercalate " " ((← render fn 100) :: terms))
  | ``Arta.Builtin.term, [b, us] =>
    return s!"{← v b}{← levels us}"
  | ``Arta.Builtin.existsTerm, [u,a,p] => return parens (prec > 100) s!"Exists.⟨{← v u}⟩ {← render a 101} {← render p 101}"
  | ``Arta.Builtin.eqTerm, [u,a,x,y] => return parens (prec > 100) s!"Eq.⟨{← v u}⟩ {← render a 101} {← render x 101} {← render y 101}"
  | ``Arta.TupleInstance.assembled, _ =>
    if let some body ← unfoldDefinition? e then render body prec else pretty e
  | ``Arta.CasesInstance.assembled, _ | ``Arta.SplitInstance.assembled, _ => pretty e
  | ``List.foldr, [_, _, op, initial, items] =>
    return s!"foldr({← v op}, {← v initial}, {← v items})"
  | ``Option.some, [_, a] => return parens (prec > 100) s!"some {← render a 101}"
  | ``Iff, [a,b] => return parens (prec > 22) s!"{← render a 23} ↔ {← render b 23}"
  | ``Exists, [_, .lam n dom body bi] =>
    withLocalDecl n bi dom fun x => do
      return parens (prec > 20) s!"∃ ({← localName x} : {← v dom}), {← v (body.instantiate1 x)}"
  | ``Arta.Term.occurs, [x,t] => return s!"{← v x} free in {← v t}"
  | ``Arta.Term.constant, [c,t] => return s!"{← v c} occurs as a constant in {← v t}"
  | ``And, [a,b] => return parens (prec > 35) s!"{← render a 36} ∧ {← render b 35}"
  | ``Or, [a,b] => return parens (prec > 30) s!"{← render a 31} ∨ {← render b 30}"
  | ``Eq, [_,a,b] => return protect s!"{← render a 41} = {← render b 41}"
  | ``Not, [a] => return s!"¬({← v a})"
  | _, _ =>
    -- FullHost inherits the Host fields under their original names.
    if let .fvar parent :: rest := args then
      if head.getPrefix == ``Arta.Host && (← getEnv).isProjectionFn head &&
          (← parent.getDecl).userName == `toHost then
        let field := " ".intercalate (shortName head :: (← rest.mapM (render · 101)))
        return parens (prec ≥ 100 && !rest.isEmpty) field
    let s ← pretty e
    return parens (prec ≥ 100 && s.any Char.isWhitespace) s

private def wrapLine (line : String) (width : Nat := 96) : String := Id.run do
  if line.length ≤ width then return line
  let body := line.trimAsciiStart.toString
  let indent := String.ofList (List.replicate (line.length - body.length) ' ')
  let comment := body.startsWith "-- "
  let first := indent ++ (if comment then "-- " else "")
  let next := if comment then first else indent ++ "    "
  let mut lines := #[]
  let mut current := first
  for word in (if comment then (body.drop 3).toString else body).splitOn " " do
    if current.length + word.length > width && current != first then
      lines := lines.push current.trimAsciiEnd.toString
      current := next
    current := current ++ word ++ " "
  return "\n".intercalate (lines.push current.trimAsciiEnd.toString).toList

private def wrap (s : String) := "\n".intercalate ((s.splitOn "\n").map (wrapLine ·))

private def fence (s : String) := "```text\n" ++ wrap s ++ "\n```\n"

private def doc (n : Name) : MetaM String := do
  let some d ← findDocString? (← getEnv) n | throwError "missing docstring for {n}"
  return " ".intercalate ((d.trimAscii.toString.splitOn "\n").map (·.trimAscii.toString))

private def displayName (n : Name) : String :=
  (n.replacePrefix `Arta .anonymous).toString (escape := false)

private def definitionAnchor (n : Name) : String :=
  ((displayName n).replace "." "").toLower

private def assemblies := [``Arta.TupleInstance.assembled, ``Arta.SplitInstance.assembled, ``Arta.CasesInstance.assembled]

private def rule (ctor : Name) (heading := "## ") : MetaM (String × Array Name) := do
  let info ← getConstInfoCtor ctor
  forallTelescope info.type fun xs conclusion => do
    let mut premises := #[]
    let mut details := #[]
    for x in xs[info.numParams...*] do
      let decl ← x.fvarId!.getDecl
      if decl.binderInfo.isExplicit || (← isProp decl.type) then
        let recName := decl.type.getAppFn.constName?.getD .anonymous
        let env ← getEnv
        if isStructure env recName && env.getModuleIdxFor? recName == env.getModuleIdxFor? ``Arta.Derivation then
          details := details.push recName
        premises := premises.push s!"{← localName x}   {← view decl.type}"
    let label := (shortName ctor).replace "_" "-"
    let result ← view conclusion
    let width := min 96 (premises.foldl (init := max 16 result.length) fun w s => max w s.length)
    let bar := String.ofList (List.replicate width '─')
    let gloss := ((← doc ctor).splitOn "`. ").getLast!
    let links := details.toList.map fun n => s!"[{shortName n}][{definitionAnchor n}]"
    let used := conclusion.getUsedConstants
    let links := links ++ assemblies.filterMap fun n =>
      if used.contains n then some s!"[Assembly equation][{definitionAnchor n}]"
      else none
    let more := if links.isEmpty then "" else "\n" ++ " · ".intercalate links ++ "\n"
    return (s!"{heading}{label}\n\n{gloss}\n\n" ++ fence ("\n".intercalate (premises.toList ++ [bar, result])) ++ more, details)

private def structureFields (structName : Name) : MetaM (Array (Name × String)) := do
  let ctor := getStructureCtor (← getEnv) structName
  forallTelescope ctor.type fun xs _ => do
    xs[ctor.numParams...*].toArray.mapM fun x => do
      let decl ← x.fvarId!.getDecl
      return (structName ++ decl.userName, ← view decl.type)

private def parameters (xs : Array Expr) : MetaM String := do
  return " ".intercalate (← xs.mapM fun x => do
    let decl ← x.fvarId!.getDecl
    let param := s!"{← localName x} : {← pretty decl.type}"
    return if decl.binderInfo.isExplicit then "(" ++ param ++ ")" else "{" ++ param ++ "}").toList

private def recordDetails (n : Name) (heading := "###") : MetaM String := do
  let ctor := getStructureCtor (← getEnv) n
  let signature ← forallBoundedTelescope (← getConstInfo n).type (some ctor.numParams) fun xs _ => do
    return (displayName n ++ " " ++ (← parameters xs)).trimAsciiEnd.toString
  forallTelescope ctor.type fun xs _ => do
    let fields := xs.extract ctor.numParams xs.size
    -- A direct equality determines the value of its left-hand field. Keep relational
    -- and indexed constraints (such as armShapes) in their original form.
    let ctx ← getLCtx
    let lets := if n != ``Arta.CasesInstance then #[] else fields.filterMap fun proof => do
      let decl ← ctx.find? proof.fvarId!
      let (_, lhs, rhs) ← decl.type.eq?
      let i ← fields.idxOf? lhs
      guard (!(fields.extract i fields.size).any (rhs.containsFVar ·.fvarId!))
      return (lhs, proof, rhs)
    let lets := lets.filter fun (lhs, _, _) => (lets.filter (fun (other, _, _) => lhs == other)).size == 1
    let mut lines := #[signature]
    for x in fields do
      unless lets.any (fun (_, h, _) => h == x) do
        let name ← localName x
        let decl ← x.fvarId!.getDecl
        if let some note ← findDocString? (← getEnv) (n ++ decl.userName) then
          lines := lines.push ("-- " ++ " ".intercalate (note.trimAscii.toString.splitOn "\n"))
        let mut line := s!"{name} : {← view decl.type}"
        if let some (_, witness, rhs) := lets.find? (fun (lhs, _, _) => lhs == x) then
          line := s!"-- {← localName witness} fixes {name}.\n" ++ line ++ " := " ++ (← pretty rhs)
        lines := lines.push line
    return s!"{heading} {displayName n}\n\n{← doc n}\n\n" ++ fence ("\n".intercalate lines.toList)

/-- Give the anonymous arguments of compiler-generated recursion equations printable names.
The same local context is used for their declarations and every occurrence in the body. -/
private def nameFormals (xs : Array Expr) (k : MetaM String) : MetaM String := do
  let mut ctx ← getLCtx
  for x in xs do
    let decl ← x.fvarId!.getDecl
    if decl.userName.hasMacroScopes || decl.userName.isAnonymous then
      let stem := match decl.type.getAppFn.constName? with
        | some ``Arta.Term => `t | some ``Arta.Telescope => `Δ | some ``Arta.Level => `u
        | some ``Arta.TermContext => `C | some ``Nat => `i | some ``List => `xs | _ => `x
      ctx := ctx.setUserName x.fvarId! (ctx.getUnusedName stem)
  withLCtx ctx (← getLocalInstances) k

/-- Print the clauses of a right-associated conjunction at the same indentation. -/
private def conjuncts (e : Expr) : List Expr :=
  match e with
  | .app (.app (.const ``And _) first) rest => first :: conjuncts rest
  | _ => [e]

private def equationBody (rhs : Expr) : MetaM String := do
  if rhs.isAppOfArity ``And 2 then
    let parts ← (conjuncts rhs).mapM fun clause => do return "(" ++ (← pretty clause) ++ ")"
    return " ∧\n".intercalate parts
  return ← pretty rhs

private def equation (n : Name) : MetaM String := do
  let render xs rhs := nameFormals xs do
    let lhs := (displayName n ++ " " ++ (← parameters xs)).trimAsciiEnd.toString
    return fence (lhs ++ " :=\n" ++ "\n".intercalate (((← equationBody rhs).splitOn "\n").map ("  " ++ ·)))
  let body ← if let some eqn ← getUnfoldEqnFor? n (nonRec := true) then
    forallTelescope (← getConstInfo eqn).type fun xs eq => do
      let some (_, lhs, rhs) := eq.eq? | throwError "expected an equation for {n}"
      unless lhs.getAppFn.isConstOf n && lhs.getAppArgs == xs do
        throwError "unexpected left-hand side in the unfolding equation for {n}"
      render xs rhs
  else do
    let some value := (← getConstInfo n).value? | throwError "missing definition {n}"
    lambdaTelescope value render
  return s!"### {displayName n}\n\n{← doc n}\n\n" ++ body

private def inductiveDetails (n : Name) : MetaM String := do
  let info ← getConstInfoInduct n
  let signature ← forallBoundedTelescope info.type (some info.numParams) fun xs result => do
    return (displayName n ++ " " ++ (← parameters xs)).trimAsciiEnd.toString ++ " : " ++ (← pretty result)
  let mut rows := #[signature]
  for c in info.ctors do
    let ci ← getConstInfoCtor c
    let statement ← forallBoundedTelescope ci.type (some ci.numParams) fun _ ty => view ty
    rows := rows.push s!"-- {← doc c}" |>.push s!"{shortName c} : {statement}"
  return s!"### {displayName n}\n\n{← doc n}\n\n" ++ fence ("\n".intercalate rows.toList)

private def rules : MetaM (String × Array Name) := do
  let constructors := (← getConstInfoInduct ``Arta.Derivation).ctors
  let mut sections := #[
    "# Inference rules\n\n" ++
    "The five turnstiles distinguish a proof (⊢), an obligation (⊢ₒ), a justification (⊢ⱼ), " ++
    "an application argument (⊢ₐ), and a tuple component (⊢ᵦ). " ++
    s!"Figures 4–6 give each of the {constructors.length} derivation rules its own label. " ++
    "A-Term checks a term as an application argument and A-ComponentTerm checks one as a tuple component. " ++
    "Only a tuple component admits A-Just. " ++
    "Read the named premises above each line and the conclusion below it. Metavariables range " ++
    "over the rule. All Arta judgments share a host H, a language L, a signature Σ and the " ++
    "item’s universe context U. A parameter at index i is in scope when i < U.\n\n" ++
    "In `read[mode](input, expected)`, true (stated) and false (raw) select parse-tree checks " ++
    "for written inputs. The expected type is some A or none. B[d/y] opens the body of an " ++
    "erased binder named y for display. A trailing … applies a list of arguments in order. " ++
    "A constant’s .⟨ ⟩ lists its universe instance. " ++
    "[When a reason is met][languagemet] · " ++
    "[Grammar][syntax] · [Definitions and assembly][definitions] · [Host contracts][host]\n"]
  let mut records := #[]
  for ctor in constructors do
    let (block, premises) ← rule ctor
    sections := sections.push block
    for n in premises do unless records.contains n do records := records.push n
  sections := sections.push <| "## Reading an input\n\n" ++
    "The language supplies raw and the host supplies statedTree. The document requires stated " ++
    "inputs to be raw, with no fact, result or reference. The model leaves this implication " ++
    "and its implementation open. [Reading contracts][reading-and-setup]\n"
  for ctor in (← getConstInfoInduct ``Arta.Reading).ctors do
    sections := sections.push (← rule ctor "### Rd-").1
  return ("\n".intercalate sections.toList, records)

private def definitions (records : Array Name) : MetaM String := do
  let mut sections := #[
    "# Definitions used by the rules\n\n" ++
    "A record requires every listed field. A field written with := is fixed by its defining " ++
    "equality. In a defining equation, braces bind parameters inferred from the explicit " ++
    "arguments. In `H ⟦Σ; U; Γ ⊢ a : A⟧` and `H ⟦Σ; U; Γ ⊢ a ≡ b⟧`, H supplies " ++
    "the host typing and equality judgments in brackets. U counts the item’s " ++
    "universe parameters. In the equations below, `Term.occurs x t` means that x occurs free in t and " ++
    "`Term.constant c t` means that t mentions the constant c. The order of a list is significant, " ++
    "indices start at zero, and xs[i]! is a total lookup with a default beyond the list. " ++
    "Each indexed family of subderivations has a bound. [Inference rules][rules] · [Host assumptions][host]\n"]
  let groups := #[
    ("Reasons and the language", #[``Arta.Language, ``Arta.Language.met, ``Arta.Language.isFact,
      ``Arta.Language.isResult, ``Arta.Language.isData, ``Arta.Language.isDefinition, ``Arta.Language.base]),
    ("Premises of applications, tuples, closers, split and cases", records),
    ("Assembly and substitution", #[``Arta.TupleInstance.fieldsAt, ``Arta.TupleInstance.assembled,
      ``Arta.SplitInstance.assembled, ``Arta.CasesInstance.sideGoal, ``Arta.CasesInstance.assembled]),
    ("Constructor and eliminator declarations", #[``Arta.SingleConstructor, ``Arta.SingleConstructor.result,
      ``Arta.SingleConstructor.typeType, ``Arta.SingleConstructor.constructorType, ``Arta.BinderRole,
      ``Arta.Eliminator, ``Arta.Eliminator.entries, ``Arta.Eliminator.indices, ``Arta.Eliminator.Valid,
      ``Arta.Eliminator.SameDeclaration, ``Arta.Eliminator.displayedBinders]),
    ("Restriction, dependency and exposure", #[``Arta.RestrictionCandidate, ``Arta.Restriction,
      ``Arta.Dependents, ``Arta.Closure, ``Arta.Exposes, ``Arta.HeadType, ``Arta.GenerationHeadType,
      ``Arta.HasBinders, ``Arta.productPrefix, ``Arta.Head.term]),
    ("Telescopes and signatures", #[``Arta.Entry, ``Arta.Entry.unmark, ``Arta.Telescope, ``Arta.Telescope.names, ``Arta.Telescope.fresh,
      ``Arta.Telescope.bind, ``Arta.Telescope.define, ``Arta.Telescope.mark, ``Arta.Telescope.equation,
      ``Arta.Telescope.mentions, ``Arta.Telescope.mentionsConst, ``Arta.Telescope.pi, ``Arta.Telescope.lambda,
      ``Arta.Telescope.arguments, ``Arta.Telescope.subst, ``Arta.Telescope.substMany, ``Arta.Declaration,
      ``Arta.Signature, ``Arta.Declared, ``Arta.SigContains, ``Arta.ClosedIn, ``Arta.SigClosed,
      ``Arta.WellFormed, ``Arta.SigWellFormed, ``Arta.Host.WF, ``Arta.Host.SWF, ``Arta.Host.IsProp,
      ``Arta.Host.IsType]),
    ("Host terms and one-hole contexts", #[``Arta.Name, ``Arta.Level, ``Arta.Level.ofNat, ``Arta.Level.wf, ``Arta.Level.instantiate,
      ``Arta.Term, ``Arta.Term.prop, ``Arta.Term.apps, ``Arta.Term.all, ``Arta.Term.lambda, ``Arta.Term.lets,
      ``Arta.Term.arrow, ``Arta.Term.close, ``Arta.Term.openAt, ``Arta.Term.subst, ``Arta.Term.substMany,
      ``Arta.Term.instantiateLevels, ``Arta.Term.levelsWF, ``Arta.Term.locallyClosedAt, ``Arta.Term.occurs, ``Arta.Term.constant,
      ``Arta.TermContext, ``Arta.TermContext.fill, ``Arta.TermContext.binders]),
    ("Builtin names and applications", #[``Arta.Builtin, ``Arta.Builtin.name, ``Arta.Builtin.term,
      ``Arta.Builtin.existsTerm, ``Arta.Builtin.eqTerm, ``Arta.Builtin.notTerm]),
    ("Realizations in FullHost", #[``Arta.Realization, ``Arta.RealizedTelescope, ``Arta.Term.realize])]
  for (title, names) in groups do
    sections := sections.push s!"## {title}\n"
    for n in names do
      let block ← if isStructure (← getEnv) n then recordDetails n
        else if (← getConstInfo n).isInductive then inductiveDetails n else equation n
      sections := sections.push block
  return "\n".intercalate sections.toList

private def tableCell (s : String) := s.replace "|" "\\|" |>.replace "\n" " "

private def host : MetaM String := do
  let mut sections := #[
    "# Host assumptions\n\n" ++
    "Σ; U; Γ ⊢ a : A denotes typing. Σ; U; Γ ⊢ a ≡ b denotes typed equality. " ++
    "U counts the universe parameters of the item. WFtel(Σ; U; Γ) checks its telescope at U. " ++
    "WFsig(Σ) checks each declaration under its own universe parameters. " ++
    "The rows labeled Marks describe equation marks on telescope entries. " ++
    "FullHost inherits the fields of Host. [Auxiliary definitions][definitions]\n"]
  for n in [``Arta.Host, ``Arta.FullHost] do
    let mut rows := #["| Label | Field | Statement | Meaning |", "| --- | --- | --- | --- |"]
    for (field, statement) in ← structureFields n do
      if (isSubobjectField? (← getEnv) n (.mkSimple (shortName field))).isSome then continue
      let description ← doc field
      let label := (description.splitOn ". ").head!
      rows := rows.push s!"| {label} | `{shortName field}` | `{tableCell statement}` | {tableCell description} |"
    sections := sections.push s!"## {shortName n}\n\n{← doc n}\n\n{"\n".intercalate rows.toList}\n"
  sections := sections.push (← recordDetails ``Arta.Setup "##")
  sections := sections.push <| "## Reading and setup\n\n" ++
    "- **Binding and order.** P0 and X2 spell out freshness when opening binders. H1 also excludes " ++
    "dangling indices in terms and their types. H2 extends a telescope or signature by retaining " ++
    "its entries unchanged and in order. H5 applies beneath an exposed binder. Weak-head reduction " ++
    "can stop before a binder reachable by definitional equality.\n" ++
    "- **H6.** A successful read gives a typing judgment by H6_expected or H6_infer. " ++
    "Applying X1 proves Host.H6_wf, which gives a well-formed telescope and a sort for any " ++
    "expected type. The appendix also requires the reader to resolve instance-implicit arguments " ++
    "from the instances offered by the library. The reader enforces this clause separately.\n" ++
    "- **Written input.** Raw permits only declared node kinds and identifiers bound in the input, local to Γ, or " ++
    "resolved through open names to a non-eliminator constant of Σ. Stated further excludes " ++
    "facts, results and references. The model takes L.raw " ++
    "and H.statedTree as independent predicates.\n" ++
    "- **Proof arguments.** FullHost supplies nonInstanceProofArgument. For each argument it " ++
    "identifies in a stated reading, H6_proofArgument requires a local fact at the argument’s " ++
    "exact formula that occurs free in the result.\n" ++
    "- **Host and FullHost.** T1⁺ and T2 use Host. FullHost adds the equality clauses for " ++
    "signature weakening and telescope strengthening, the proof-argument clause for stated readings, " ++
    "H7 for declaration blocks and H8 for transport through realizations.\n\n" ++
    "**Scope notes**\n\n" ++
    "- **Registered instances.** In Language, the library registers single-constructor types and " ++
    "eliminators one universe instance at a time. J-Tuple and Split check the type and constructor " ++
    "declarations at the exposed instance. The library must ensure that they share a declaration " ++
    "unit and that the constructor belongs to Σ₀. Cases requires an eliminator registered at " ++
    "the instance it uses.\n" ++
    "- **Core and equations.** Setup requires Σ to declare the four rule constants. The library " ++
    "must ensure that all four belong to Σ₀ and that every name in eqn(f) denotes a declared " ++
    "result that mentions f.\n" ++
    "- **Root marks.** WellFormed permits arbitrary equation marks on assumptions. The checker " ++
    "must verify that each mark in the starting telescope names an earlier definition x : A := d " ++
    "and is on a fact of type Eq A x d. LetDef constructs such a fact when it introduces x.\n"
  sections := sections.push <| "## Status for Lean\n\n" ++
    "Checking the host assumptions against Lean4Lean’s declarative formalization exposed a defect " ++
    "in universe scope. A constant can receive the right number of levels even when one mentions " ++
    "an undeclared parameter. Lookup and transparent unfolding now require every supplied level " ++
    "to be in scope at the use site.\n\n" ++
    "Unique typing, which would give H4b, remains open for Lean, as does telescope strengthening (X3). " ++
    "Section 2.5 of Carneiro’s *Lean4Lean* (TYPES 2025) gives unique typing as Conjecture 7 " ++
    "and strengthening as Conjecture 10, with the typed form in Corollary 11(2).\n\n" ++
    "The equality judgment hides its common type. Conversion (H4a) and transitivity (H4_trans) " ++
    "in this form, and beta reduction from a typed application (H4_beta), remain conditional. " ++
    "X4 also remains open for closed subsignatures with bodyless opaque entries. The Prop clause of " ++
    "X2(a), application generation X2(c) and substitution into a let type X5 remain assumptions. " ++
    "H6 is a reader contract. Kernel checks address typing and scoping, while proof arguments " ++
    "and instance selection require reader checks.\n"
  return "\n".intercalate sections.toList

private def grammar (n : Name) : MetaM String := do
  let info ← getConstInfoInduct n
  let mut productions := #[]
  let mut variables : Array (String × String) := #[]
  for ctor in info.ctors do
    let ci ← getConstInfoCtor ctor
    let (production, fields) ← forallTelescope ci.type fun xs _ => do
      let fields ← xs.mapM fun x => do return (← localName x, ← pretty (← inferType x))
      return (← view (mkAppN (mkConst ctor) xs), fields)
    productions := productions.push production
    for field in fields do
      unless variables.contains field do variables := variables.push field
  let params ← forallBoundedTelescope info.type (some info.numParams) fun xs _ => xs.mapM localName
  let lhs := " ".intercalate (shortName n :: params.toList)
  let indent := String.ofList (List.replicate (lhs.length + 1) ' ')
  let alternatives := ("\n" ++ indent ++ "  | ").intercalate productions.toList
  let types := (variables.toList.map Prod.snd).eraseDups
  let groups := types.map fun ty =>
    "  " ++ " ".intercalate (variables.toList.filterMap fun (n, t) => if t == ty then some n else none) ++ " : " ++ ty
  let whereVars := if groups.isEmpty then "" else "\n\n" ++ "\n".intercalate groups
  return s!"## {shortName n}\n\n{← doc n}\n\n" ++ fence (lhs ++ " ::= " ++ alternatives ++ whereVars)

/-- Follow the nonterminals reachable from Proof through constructor operands. -/
private partial def nonterminals (pending : List Name) (seen : Array Name := #[]) : MetaM (Array Name) := do
  let n :: rest := pending | return seen
  if seen.contains n then return ← nonterminals rest seen
  let env ← getEnv
  let mut more := #[]
  for ctor in (← getConstInfoInduct n).ctors do
    for child in (← getConstInfoCtor ctor).type.getUsedConstants do
      if env.getModuleIdxFor? child == env.getModuleIdxFor? ``Arta.Proof &&
          (env.find? child matches some (.inductInfo _)) then
        more := more.push child
  nonterminals (rest ++ more.toList) (seen.push n)

private def builtinName : Arta.Builtin → String
  | .note => "note" | .suffices => "suffices" | .choose => "choose" | .take => "take"
  | .exists => "Exists" | .not => "Not" | .false => "False" | .eq => "Eq" | .refl => "Eq.refl"

private def levelName : Arta.Level → String
  | .zero => "0"
  | .param 0 => "u"
  | .param n => s!"u{n}"
  | .succ u => s!"succ({levelName u})"
  | .max u v => s!"max({levelName u}, {levelName v})"
  | .imax u v => s!"imax({levelName u}, {levelName v})"

/-- Which products in a closed host type can be displayed as ordinary arrows? -/
private def usesBinder (depth : Nat) : Arta.Term → Bool
  | .bound i => i == depth
  | .app f a => usesBinder depth f || usesBinder depth a
  | .pi a b | .lam a b => usesBinder depth a || usesBinder (depth + 1) b
  | .letE a v b => usesBinder depth a || usesBinder depth v || usesBinder (depth + 1) b
  | _ => false

private def binderName (domain : Arta.Term) (names : List String) : String :=
  let choices := match domain with
    | .sort .zero => if names.contains "P" then ["G", "φ", "ψ"] else ["φ", "G", "ψ"]
    | .sort _ => ["A", "B", "C"]
    | .pi _ (.sort .zero) => ["P", "Q"]
    | _ => ["x", "y", "z"]
  (choices.find? (!names.contains ·)).getD s!"x{names.length}"

/-- Recover fresh bound names from a closed object-language term. The scope includes
anonymous products, so an outer occurrence still resolves across a nondependent arrow. -/
private def hostTerm (t : Arta.Term) (names : List String := []) (prec : Nat := 0) : MetaM String := do
  match t with
  | .bound i =>
    let some x := names[i]? | throwError "dangling index in a builtin type"
    if x.isEmpty then throwError "bound occurrence under a supposedly unused product"
    return x
  | .free x => return s!"v{x}"
  | .const c us =>
    let n := (Arta.Builtin.all.find? (·.name == c)).map builtinName |>.getD s!"c{c}"
    return if us.isEmpty then n else n ++ ".⟨" ++ ", ".intercalate (us.map levelName) ++ "⟩"
  | .sort .zero => return "Prop"
  | .sort u => return s!"Sort {levelName u}"
  | .app f a => return parens (prec > 100) s!"{← hostTerm f names 100} {← hostTerm a names 101}"
  | .pi a b =>
    if usesBinder 0 b then
      let x := binderName a names
      return parens (prec > 20) s!"Π {x} : {← hostTerm a names} · {← hostTerm b (x :: names)}"
    return parens (prec > 25) s!"{← hostTerm a names 26} → {← hostTerm b ("" :: names)}"
  | .lam a b =>
    let x := binderName a names
    return parens (prec > 20) s!"λ {x} : {← hostTerm a names} · {← hostTerm b (x :: names)}"
  | .letE a t b =>
    let x := binderName a names
    return parens (prec > 20) s!"let {x} : {← hostTerm a names} := {← hostTerm t names} in {← hostTerm b (x :: names)}"

private def builtinTypes : MetaM String := do
  let constructors := (← getConstInfoInduct ``Arta.Builtin).ctors
  unless Arta.Builtin.all.eraseDups.length == constructors.length do
    throwError "the builtin signature does not cover the constructors of Builtin"
  let rows ← Arta.Builtin.all.mapM fun b => do
    let us := if b.polymorphic then ".⟨u⟩" else ""
    return s!"{builtinName b}{us} : {← hostTerm (b.type (.param 0))}"
  return "## Rule and host constants\n\n" ++
    "These are the values of `Builtin.type` at a symbolic universe u. At a use site with U " ++
    "universe parameters, u may use any of those parameters. The host syntax erases " ++
    "binder names and visibility. Fresh names display dependencies, and the types include " ++
    "every argument. The rule constants take the goal as written, except that Split and Take " ++
    "use the form exposed by weak-head reduction. In the semantics document, ¬φ abbreviates " ++
    "Not φ and x = d abbreviates Eq A x d.\n\n" ++ fence ("\n".intercalate rows)

private def syntaxDoc : MetaM String := do
  let mut sections := #[
    "# Abstract syntax\n\n" ++
    "Each group of productions gives the types of its metavariables below the alternatives. " ++
    "Braces enclose a proof block or a list of branches. The brackets in κ[ts] belong to the " ++
    "closer syntax. A core let-definition names its equation explicitly. In Cases the for-list " ++
    "may be empty. The side field is some J or none. When it is none the stored reason R is " ++
    "unused and both the reason and by-clause disappear in surface syntax.\n\n" ++
    "Fact references have already been resolved to names. The surface form `this` selects the " ++
    "last unmarked fact, and a quoted formula selects the last fact with that reading up to " ++
    "bound names, without unfolding. A marked fact still counts for hence and can be named " ++
    "in a closer’s brackets. The parser selects J-App only for an application with a " ++
    "closer argument. Other applications enter as terms.\n\n" ++
    "Have and Suppose bind h in the continuation. Choose binds x there and in its property, " ++
    "and h in the continuation. Let binds x in its continuation, where a let-definition " ++
    "also binds its equation label. Split binds each label in " ++
    "the following parts, and each case arm binds its own names. " ++
    "[Inference rules][rules] · [Library and telescope definitions][definitions]\n"]
  for n in ← nonterminals [``Arta.Proof] do
    sections := sections.push (← grammar n)
  sections := sections.push (← builtinTypes)
  return "\n".intercalate sections.toList

private def printTo (dir : System.FilePath) : MetaM Unit := do
  IO.FS.createDirAll dir
  let (ruleText, records) ← rules
  let pages : List (String × MetaM String) := [("rules", pure ruleText), ("host", host),
    ("syntax", syntaxDoc), ("definitions", definitions records)]
  let anchors := (records.toList ++ assemblies ++ [``Arta.Language.met]).map definitionAnchor
  let references := pages.map (fun (id, _) => (id, id ++ ".md")) ++
    anchors.map (fun id => (id, "definitions.md#" ++ id)) ++
    [("reading-and-setup", "host.md#reading-and-setup")]
  for (page, render) in pages do
    let body ← render
    -- A document quoting a section can supply destinations relative to its own directory.
    let preamble := references.filterMap fun (id, url) =>
      if body.contains s!"][{id}]" then some s!"[{id}]: {url}" else none
    IO.FS.writeFile (dir / (page ++ ".md")) ("\n".intercalate preamble ++ "\n\n" ++ body)
    IO.println s!"Printed {page}.md"

private def markdownFiles (dir : System.FilePath) : IO (Array String) := do
  return ((← dir.readDir).filterMap fun e =>
    if e.path.extension == some "md" then some e.fileName else none).qsort (· < ·)

open Arta in
run_meta do
  let dir : System.FilePath := "generated"
  if (← IO.getEnv "ARTA_CHECK_GENERATED") == some "1" then
    IO.FS.withTempDir fun tmp => do
      printTo tmp
      let expected ← markdownFiles tmp
      unless expected == (← markdownFiles dir) do
        throwError "generated Markdown file names differ; regenerate with lake build printRules"
      for file in expected do
        unless (← IO.FS.readBinFile (tmp / file)) == (← IO.FS.readBinFile (dir / file)) do
          throwError "generated/{file} differs from the elaborated calculus; regenerate with lake build printRules"
      IO.println s!"All {expected.size} generated Markdown files agree byte for byte."
  else printTo dir

end ArtaPrint
