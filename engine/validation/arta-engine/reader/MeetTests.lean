import ArtaReader.Meet

open Lean ArtaReader ArtaReader.Canonical ArtaReader.Meet

/-- A closed root through the reader's one decoder, on an allowance of its own. -/
private def closedRoot (e : Lean.Expr) : ArtaReader.Read ArtaReader.ClosedExpr :=
  (ArtaReader.Search.evaluate (ArtaReader.ClosedExpr.fromWire e)).mapError toString

private def a : Binder := {name := `α}
private def one : Read (Context [a]) := (Context.empty {}).bind `α (.sort (.succ .zero))

private def head (c : Context Γ) (terms : List (Term Γ)) (us : List Level := [])
    (params : List Name := []) : Read (Head Γ) := do
  return ⟨c, ← (← Key.prepare c {} params `C us terms).unchanged, params⟩

-- Key.prepare consults the typed function telescope to distinguish instance
-- arguments. Here the product's two components are the two input slots of C.
private def overlap (xs ys : List (Term [a])) : Check Intersection := do
  let c ← one.mapError .refused
  intersection (← (head c xs).mapError .refused) (← (head c ys).mapError .refused)

private def x : Term [a] := .var 0
private def A : Term [a] := .const `A []
private def B : Term [a] := .const `B []
#guard (overlap [A,x] [x,B]).toOption.any (fun | .meet _ => true | _ => false)
#guard (overlap [A,B] [x,B]).toOption == some .leftInstance
#guard (overlap [A,x] [A,B]).toOption == some .rightInstance
#guard (overlap [x,x] [A,B]).toOption == some .disjoint
#guard (overlap [x,A] [x,A]).toOption == some .equivalent
#guard (overlap [.lit (.natVal 0)] [.lit (.natVal 1)]).toOption == some .disjoint

private def levelOverlap : Check Intersection := do
  let c ← one.mapError .refused
  intersection (← (head c [A] [.param `u, .succ (.param `u)] [`u]).mapError .refused)
    (← (head c [A] [.zero, .zero]).mapError .refused)
#guard levelOverlap.toOption == some .disjoint

private def coordinates (piLp : Bool) (domain : Term Γ) (body : Term ({name := `i} :: Γ)) : Term Γ :=
  if piLp then (.const `PiLp [] : Term Γ).apps #[.lit (.natVal 2), domain, .lam {name := `i} domain body .default]
  else .forallE {name := `i} domain body .default

private def coordinateHeads (piLp : Bool) : Read (Head [{name := `E}, a] × Head [{name := `n}]) := do
  let type := Expr.sort (.succ .zero)
  let piLpType ← closedRoot (.forallE `p (.const `Nat []) (.forallE `I type
    (.forallE `E (.forallE `i (.bvar 0) type .default) type .default) .default) .default)
  let finType ← closedRoot (.forallE `n (.const `Nat []) (.sort (.succ .zero)) .default)
  -- A binder's domain must classify as data, so `Nat` has its signature too.
  let sigs := ({} : Signatures).insert `PiLp {type := piLpType, levels := []}
    |>.insert `Fin {type := finType, levels := []}
    |>.insert `Nat {type := ← closedRoot type, levels := []}
  let family ← (← (Context.empty sigs).bind `α (.sort (.succ .zero))).bind `E
    (.forallE {name := `i} (.var 0) (.sort (.succ .zero)) .default)
  let pi : Term [{name := `E}, a] := coordinates piLp (.var 1) (.app (.var 1) (.var 0))
  let ns ← (Context.empty sigs).bind `n (.const `Nat [])
  let arrow : Term [{name := `n}] := coordinates piLp (.app (.const `Fin []) (.var 0)) (.const `Real [])
  return (← head family [pi], ← head ns [arrow])

private def compareCoordinates (piLp reverse : Bool) : Check Intersection := do
  let (l,r) ← (coordinateHeads piLp).mapError Error.refused
  if reverse then intersection r l else intersection l r

private def coordinatesNeedMatcher (piLp reverse : Bool) : Bool :=
  compareCoordinates piLp reverse matches
    .error (.noVerdict "dependent coordinate-family overlap requires the shared instance matcher")

#guard coordinatesNeedMatcher false false
#guard coordinatesNeedMatcher false true
#guard coordinatesNeedMatcher true false
#guard coordinatesNeedMatcher true true

-- The intermediate first-order representation must not erase the difference between
-- two calling conventions or pretend a local definition is a free parameter.
private def arrowHead (bi : BinderInfo) : Term [a] :=
  .forallE {name := `n} (.const `Nat []) (.const `Real []) bi
#guard (overlap [arrowHead .default] [arrowHead .implicit]).toOption == some .disjoint

private def localDefinition : Check Intersection := do
  let ctx := (Context.empty {}).underBinder a (.sort (.succ .zero)) .default (some (.const `Nat [], false))
  let l ← (head ctx [.var 0]).mapError .refused
  let r ← (head (Context.empty {}) [.const `Real []]).mapError .refused
  intersection l r
#guard localDefinition matches .error (.noVerdict "instance head refers to a telescope definition")

private def innerLet : Term [a] :=
  .forallE {name := `n} (.const `Nat [])
    (.letE {name := `T} (.sort (.succ .zero)) (.const `Real []) (.var 0) false) .default
#guard overlap [innerLet] [arrowHead .default] matches .error (.noVerdict "instance head contains a local definition")
#guard overlap [arrowHead .default] [innerLet] matches .error (.noVerdict "instance head contains a local definition")

private def C : Term [] := .const `A []
private def parent (key : Key []) (n : Name) : Candidate key := ⟨.book `Book n, .lit (.natVal 0), [], [], [], [], false⟩
private def bad (key : Key []) : Candidate key := {parent key `meet with value := .lit (.natVal 1)}
private def j (key : Key []) : Judgments key :=
  ⟨fun _ => pure (), fun p q => pure (p == q), (· == ·)⟩

/-- `elects key` on the key of `C A`, prepared at run time; false when the key does not prepare. -/
private def withKey (elects : (key : Key []) → Bool) : Bool :=
  match Key.prepare (Context.empty {}) {} [] `C [] [C] >>= KeyPlan.unchanged with
  | .ok key => elects key
  | .error _ => false

private def refusesBadParent (k : Key []) (parents : List (Candidate k)) : Bool :=
  match elect (j k) parents [] [] [] with
  | .error (.refused m) => m.contains "conflicting dictionaries from" && m.contains "meet"
  | _ => false

#guard withKey fun k => (elect (j k) [parent k `left, parent k `right, parent k `meet] [] [] []).isOk
#guard withKey fun k => refusesBadParent k [parent k `left, parent k `right, bad k]
#guard withKey fun k => refusesBadParent k [bad k, parent k `right, parent k `left]

private def exclusion : Exclusion := ⟨`Policies.separate, `Left, `Right⟩
private def siblings := [(`Left, Canonical.Source.book (Γ := []) `First `left),
  (`Right, .book `Second `right)]
private def query (rows : List (Name × Canonical.Source Γ)) (cls : Name) (_ : Term Γ) :
    Canonical.Check (List (Canonical.Source Γ)) := return (rows.filter (·.1 == cls)).map Prod.snd

private def refusedByExclusion (carrier : Term Γ) (rows : List (Name × Canonical.Source Γ)) : Bool :=
  match checkExclusions [exclusion] [carrier] (query rows) with
  | .error (.refused m) => m.startsWith "exclusion Policies.separate"
  | _ => false

#guard (checkExclusions [exclusion] [C] (query (siblings.take 1))).isOk
#guard (checkExclusions [exclusion] [C] (query (siblings.drop 1))).isOk
#guard refusedByExclusion C siblings
#guard refusedByExclusion C siblings.reverse
#guard refusedByExclusion A [(`Left, .book `First `left), (`Right, .localBinder 0)]
#guard (checkExclusions [exclusion] [A] fun _ _ => throw (.noVerdict "interrupted")) matches
  .error (.noVerdict "interrupted")
