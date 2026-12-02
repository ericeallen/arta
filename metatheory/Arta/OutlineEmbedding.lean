import Arta.Cases

namespace Arta
namespace OutlineEmbedding

/-- Host binders retain all data except the equation annotation. -/
def eraseMarks (Δ : Telescope) : Telescope :=
  Δ.map fun e => { e with equationFor := none }

/-- Insert a named context into the hole of another named context. -/
def compose : TermContext → TermContext → TermContext
  | .hole, D => D
  | .appLeft C a, D => .appLeft (compose C D) a
  | .appRight a C, D => .appRight a (compose C D)
  | .piDomain C B, D => .piDomain (compose C D) B
  | .piBody x A C, D => .piBody x A (compose C D)
  | .lamDomain C b, D => .lamDomain (compose C D) b
  | .lamBody x A C, D => .lamBody x A (compose C D)
  | .letType C v b, D => .letType (compose C D) v b
  | .letValue A C b, D => .letValue A (compose C D) b
  | .letBody x A v C, D => .letBody x A v (compose C D)

@[simp] theorem compose_fill (C D : TermContext) (a : Term) :
    (compose C D).fill a = C.fill (D.fill a) := by
  induction C <;> simp_all [compose, TermContext.fill]

@[simp] theorem compose_binders (C D : TermContext) :
    (compose C D).binders = C.binders ++ D.binders := by
  induction C <;> simp_all [compose, TermContext.binders]

/-- A spine extends the head context without crossing a binder. -/
def appsContext (C : TermContext) (as : List Term) : TermContext :=
  as.foldl TermContext.appLeft C

@[simp] theorem appsContext_fill (C : TermContext) (as : List Term) (a : Term) :
    (appsContext C as).fill a = Term.apps (C.fill a) as := by
  induction as generalizing C with
  | nil => rfl
  | cons b bs ih => exact ih (.appLeft C b)

@[simp] theorem appsContext_binders (C : TermContext) (as : List Term) :
    (appsContext C as).binders = C.binders := by
  induction as generalizing C with
  | nil => rfl
  | cons b bs ih => exact ih (.appLeft C b)

/-- The body of a telescope abstraction occurs under exactly that telescope. -/
def telescopeContext : Telescope → TermContext
  | [] => .hole
  | e :: Δ => match e.value with
    | none => .lamBody e.name e.type (telescopeContext Δ)
    | some v => .letBody e.name e.type v (telescopeContext Δ)

@[simp] theorem telescopeContext_fill (Δ : Telescope) (a : Term) :
    (telescopeContext Δ).fill a = Δ.lambda a := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih => cases hv : e.value <;>
      simp [telescopeContext, Telescope.lambda, hv, TermContext.fill, ih]

@[simp] theorem telescopeContext_binders (Δ : Telescope) :
    (telescopeContext Δ).binders = eraseMarks Δ := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih =>
    cases e with
    | mk x A v mark => cases v <;>
        simp [telescopeContext, TermContext.binders, eraseMarks, ih]

def notesContext (G final : Term) : Telescope → List Term → Nat → TermContext
  | d :: Δ, _ :: es, 0 =>
      let rest := ((Δ.zip es).foldr (fun pair acc =>
        Term.apps Builtin.note.term [pair.1.type, G, pair.2,
          Term.lambda pair.1.name pair.1.type acc]) final)
      .appLeft (.appRight (Term.apps Builtin.note.term [d.type, G]) .hole)
        (Term.lambda d.name d.type rest)
  | d :: Δ, e :: es, i + 1 =>
      .appRight (Term.apps Builtin.note.term [d.type, G, e])
        (.lamBody d.name d.type (notesContext G final Δ es i))
  | _, _, _ => .hole

theorem notesContext_fill (Δ : Telescope) (es : List Term) (G final : Term)
    (hlen : es.length = Δ.length) (i : Nat) (hi : i < es.length) :
    (notesContext G final Δ es i).fill es[i]! =
      ((Δ.zip es).foldr (fun pair acc =>
        Term.apps Builtin.note.term [pair.1.type, G, pair.2,
          Term.lambda pair.1.name pair.1.type acc]) final) := by
  induction Δ generalizing es i with
  | nil => simp_all
  | cons d Δ ih =>
    cases es with
    | nil => simp at hi
    | cons e es =>
      cases i with
      | zero => rfl
      | succ i =>
        have hn : es.length = Δ.length := by simpa using hlen
        have hi' : i < es.length := by simpa using hi
        simp only [notesContext, TermContext.fill, List.getElem!_cons_succ,
          ih es hn i hi']
        rfl

theorem notesContext_binders (Δ : Telescope) (es : List Term) (G final : Term)
    (hvalues : ∀ e ∈ Δ, e.value = none) (hlen : es.length = Δ.length)
    (i : Nat) (hi : i < es.length) :
    (notesContext G final Δ es i).binders = eraseMarks (Δ.take i) := by
  induction Δ generalizing es i with
  | nil => simp_all
  | cons d Δ ih =>
    cases es with
    | nil => simp at hi
    | cons e es =>
      have hv : d.value = none := hvalues d (by simp)
      have ht : ∀ d' ∈ Δ, d'.value = none := fun d' hd' => hvalues d' (by simp [hd'])
      have hn : es.length = Δ.length := by simpa using hlen
      cases i with
      | zero => rfl
      | succ i =>
        have hi' : i < es.length := by simpa using hi
        simp only [notesContext, TermContext.binders, ih es ht hn i hi',
          List.take_succ_cons, eraseMarks, List.map_cons]
        cases d with
        | mk x A value mark => simp_all

def splitContext (d : SplitInstance H L Sg U Γ G parts) (es : List Term)
    (i : Nat) : TermContext :=
  notesContext (H.whnf Sg U G)
    (Term.apps (.const d.unit.constructor d.unit.levels)
      (d.parameters ++ parts.map (fun part => .free part.label))) d.instantiated es i

theorem splitContext_fill (d : SplitInstance H L Sg U Γ G parts) (es : List Term)
    (hlen : es.length = parts.length) (i : Nat) (hi : i < parts.length) :
    (splitContext d es i).fill es[i]! = d.assembled es := by
  apply notesContext_fill
  · rw [d.instantiatedExact, List.length_mapIdx, ← d.labels]
    exact hlen
  · omega

theorem splitContext_binders (d : SplitInstance H L Sg U Γ G parts) (es : List Term)
    (hlen : es.length = parts.length) (i : Nat) (hi : i < parts.length) :
    (splitContext d es i).binders = eraseMarks (d.instantiated.take i) := by
  apply notesContext_binders
  · rw [d.instantiatedExact]
    intro e he
    simp only [List.mem_mapIdx] at he
    obtain ⟨j, hj, rfl⟩ := he
    rfl
  · rw [d.instantiatedExact, List.length_mapIdx, ← d.labels]
    exact hlen
  · omega

/-- Number of original declaration slots supplied by nonparameter arguments. -/
def nonparameterCount : List BinderRole → Nat
  | [] => 0
  | .parameter :: rs => nonparameterCount rs
  | _ :: rs => nonparameterCount rs + 1

def roleStep (values actual : List Term) (acc : List Term × Nat × Nat)
    (role : BinderRole) : List Term × Nat × Nat :=
  match role with
  | .parameter => (acc.1 ++ [values[acc.2.1]!], acc.2.1 + 1, acc.2.2)
  | _ => (acc.1 ++ [actual[acc.2.2]!], acc.2.1, acc.2.2 + 1)

def caseValue (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) : BinderRole → Option Term
  | .parameter => none
  | .motive => some c.motive
  | .minor i => some ((c.armBinders[i]!.substMany [(c.declaration.motiveName, c.motive)]).lambda
      (c.armDelta[i]!.lambda es[i]!))
  | .target i => some (.free xs[i]!)
  | .side => sideTerm

/-- A nonempty role class certifies the presence of that role in the declaration. -/
theorem role_mem_of_entries (D : Eliminator) (r : BinderRole)
    (hn : D.entries r ≠ []) : r ∈ D.roles := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hn
  simp only [Eliminator.entries, List.mem_filterMap] at he
  obtain ⟨p, hp, hpe⟩ := he
  split at hpe
  next hr => exact hr ▸ (List.of_mem_zip hp).2
  next hr => contradiction

/-- Deterministic argument context: the natural number selects an occurrence,
including when different arguments contain identical terms. -/
def appsAt (f : Term) : List Term → Nat → TermContext
  | [], _ => .hole
  | _ :: as, 0 => appsContext (.appRight f .hole) as
  | a :: as, n + 1 => appsAt (.app f a) as n

theorem appsAt_fill (f : Term) (as : List Term) (p : Nat) (hp : p < as.length) :
    (appsAt f as p).fill as[p]! = Term.apps f as := by
  induction as generalizing f p with
  | nil => simp at hp
  | cons a as ih =>
    cases p with
    | zero => simp [appsAt, TermContext.fill, Term.apps]
    | succ p => exact ih (.app f a) p (by simpa using hp)

@[simp] theorem appsAt_binders (f : Term) (as : List Term) (p : Nat) :
    (appsAt f as p).binders = [] := by
  induction as generalizing f p with
  | nil => rfl
  | cons a as ih => cases p <;> simp [appsAt, TermContext.binders, ih]

/-- The recursive presentation of the original declaration-order arguments. -/
def reorderArgs (values actual : List Term) : List BinderRole → Nat → Nat → List Term
  | [], _, _ => []
  | .parameter :: rs, m, n => values[m]! :: reorderArgs values actual rs (m + 1) n
  | _ :: rs, m, n => actual[n]! :: reorderArgs values actual rs m (n + 1)

theorem fold_eq_reorderArgs (values actual : List Term) (rs : List BinderRole)
    (acc : List Term × Nat × Nat) :
    (rs.foldl (roleStep values actual) acc).1 =
      acc.1 ++ reorderArgs values actual rs acc.2.1 acc.2.2 := by
  induction rs generalizing acc with
  | nil => simp [reorderArgs]
  | cons r rs ih => cases r <;>
      simp [List.foldl_cons, ih, roleStep, reorderArgs, List.append_assoc]

@[simp] theorem reorderArgs_length (values actual : List Term) (rs : List BinderRole)
    (m n : Nat) : (reorderArgs values actual rs m n).length = rs.length := by
  induction rs generalizing m n with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [reorderArgs, ih]

theorem reorderArgs_at (values actual : List Term) (rs : List BinderRole)
    (m n p : Nat) (hp : p < rs.length) (hr : rs[p]! ≠ .parameter) :
    (reorderArgs values actual rs m n)[p]! =
      actual[n + nonparameterCount (rs.take p)]! := by
  induction rs generalizing m n p with
  | nil => simp at hp
  | cons r rs ih =>
    cases p with
    | zero => cases r <;> simp_all [reorderArgs, nonparameterCount]
    | succ p =>
      have hp' : p < rs.length := by simpa using hp
      have hr' : rs[p]! ≠ .parameter := by simpa using hr
      cases r <;> simp only [reorderArgs, List.getElem!_cons_succ, List.take_succ_cons,
        nonparameterCount] <;> rw [ih _ _ p hp' hr'] <;>
        congr 1 <;> omega

/-- Filtering by roles preserves the rank of each nonparameter occurrence. -/
theorem filterMap_at_role (F : BinderRole → Option Term) (rs : List BinderRole)
    (hparameter : F .parameter = none)
    (hfull : ∀ r ∈ rs, r ≠ .parameter → ∃ a, F r = some a)
    (p : Nat) (hp : p < rs.length) (a : Term) (ha : F rs[p]! = some a) :
    (rs.filterMap F)[nonparameterCount (rs.take p)]! = a := by
  induction rs generalizing p with
  | nil => simp at hp
  | cons r rs ih =>
    cases p with
    | zero =>
      simp only [List.getElem!_cons_zero] at ha
      simp [List.take_zero, nonparameterCount, ha]
    | succ p =>
      have hp' : p < rs.length := by simpa using hp
      have ha' : F rs[p]! = some a := by simpa using ha
      have hf : ∀ r ∈ rs, r ≠ .parameter → ∃ a, F r = some a :=
        fun r hr => hfull r (by simp [hr])
      have ht := ih hf p hp' ha'
      by_cases hr : r = .parameter
      · subst r
        simpa [List.filterMap_cons, hparameter, nonparameterCount] using ht
      · obtain ⟨b, hb⟩ := hfull r (by simp) hr
        cases r <;> simp_all [nonparameterCount]

/-- A role in a complete declaration has a corresponding entry. -/
theorem entries_nonempty_of_role (D : Eliminator) (r : BinderRole) (hr : r ∈ D.roles) :
    D.entries r ≠ [] := by
  obtain ⟨p, hp, hpr⟩ := List.mem_iff_getElem.mp hr
  have hpb : p < D.binders.length := by rw [← D.roleCount]; exact hp
  have hpz : p < (D.binders.zip D.roles).length := by simp [List.length_zip]; omega
  have hz : (D.binders[p], r) ∈ D.binders.zip D.roles := by
    apply List.mem_iff_getElem.mpr
    exact ⟨p, hpz, by simp [List.getElem_zip, hpr]⟩
  have he : D.binders[p] ∈ D.entries r := by
    apply List.mem_filterMap.mpr
    exact ⟨(D.binders[p], r), hz, by simp⟩
  intro hn
  simp [hn] at he

/-- Presence matching rules out a skipped side role in a valid Cases instance. -/
theorem caseValue_full (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term)
    (hside : sideTerm.isSome = c.side.isSome) :
    ∀ r ∈ c.declaredPositions, r ≠ .parameter → ∃ a, caseValue c sideTerm es r = some a := by
  intro r hr hneq
  cases r with
  | parameter => contradiction
  | motive => exact ⟨_, rfl⟩
  | minor i => exact ⟨_, rfl⟩
  | target i => exact ⟨_, rfl⟩
  | side =>
    have hr' : BinderRole.side ∈ c.declaration.roles := c.originalOrder ▸ hr
    have hn := entries_nonempty_of_role c.declaration .side hr'
    cases hs : sideTerm with
    | some a => exact ⟨a, rfl⟩
    | none =>
      have hx := c.sideExact
      have hc : c.side = none := by cases h : c.side <;> simp_all
      rw [hc] at hx
      have he : c.declaration.entries .side = [] := by
        cases h : c.declaration.entries .side with
        | nil => rfl
        | cons e es => simp [h] at hx
      exact False.elim (hn he)

def caseArgs (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) : List Term :=
  reorderArgs c.values (c.declaredPositions.filterMap (caseValue c sideTerm es))
    c.declaredPositions 0 0

@[simp] theorem caseArgs_length (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) :
    (caseArgs c sideTerm es).length = c.declaredPositions.length := by
  simp [caseArgs]

theorem assembled_eq_caseArgs (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) :
    c.assembled sideTerm es = Term.apps (Term.apps (.const E c.declaration.levels)
      (caseArgs c sideTerm es)) c.delta.arguments := by
  unfold CasesInstance.assembled caseArgs
  change Term.apps (Term.apps (.const E c.declaration.levels)
    ((c.declaredPositions.foldl (roleStep c.values
      (c.declaredPositions.filterMap (caseValue c sideTerm es))) ([], 0, 0)).1))
      c.delta.arguments = _
  rw [fold_eq_reorderArgs]
  rfl

/-- The argument at the original role ordinal, independent of term equality. -/
theorem caseArgs_at_role (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) (hside : sideTerm.isSome = c.side.isSome)
    (p : Nat) (hp : p < c.declaredPositions.length) (a : Term)
    (ha : caseValue c sideTerm es c.declaredPositions[p]! = some a) :
    (caseArgs c sideTerm es)[p]! = a := by
  have hr : c.declaredPositions[p]! ≠ .parameter := by
    intro he
    simp [he, caseValue] at ha
  unfold caseArgs
  rw [reorderArgs_at _ _ _ _ _ p hp hr, Nat.zero_add]
  exact filterMap_at_role _ _ rfl (caseValue_full c sideTerm es hside) p hp a ha

def caseRoleContext (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) (p : Nat) : TermContext :=
  appsContext (appsAt (.const E c.declaration.levels) (caseArgs c sideTerm es) p)
    c.delta.arguments

theorem caseRoleContext_fill (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) (hside : sideTerm.isSome = c.side.isSome)
    (p : Nat) (hp : p < c.declaredPositions.length) (a : Term)
    (ha : caseValue c sideTerm es c.declaredPositions[p]! = some a) :
    (caseRoleContext c sideTerm es p).fill a = c.assembled sideTerm es := by
  rw [caseRoleContext, appsContext_fill, ← caseArgs_at_role c sideTerm es hside p hp a ha,
    appsAt_fill _ _ _ (by simpa using hp), assembled_eq_caseArgs]

@[simp] theorem caseRoleContext_binders (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) (p : Nat) :
    (caseRoleContext c sideTerm es p).binders = [] := by
  simp [caseRoleContext]

/-- The original ordinal of the role, independent of the values at other roles. -/
def roleOrdinal (c : CasesInstance H L Sg U Γ G xs vs E bs arms) (r : BinderRole) : Nat :=
  c.declaredPositions.idxOf r

theorem roleOrdinal_lt (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (r : BinderRole) (hr : r ∈ c.declaredPositions) :
    roleOrdinal c r < c.declaredPositions.length := by
  exact List.idxOf_lt_length_iff.mpr hr

theorem roleOrdinal_role (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (r : BinderRole) (hr : r ∈ c.declaredPositions) :
    c.declaredPositions[roleOrdinal c r]! = r := by
  change c.declaredPositions[c.declaredPositions.idxOf r]! = r
  have hp : c.declaredPositions.idxOf r < c.declaredPositions.length := roleOrdinal_lt c r hr
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  exact List.getElem_idxOf hp

def casesArmContext (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) (i : Nat) : TermContext :=
  compose (caseRoleContext c sideTerm es (roleOrdinal c (.minor i)))
    (compose (telescopeContext (c.armBinders[i]!.substMany [(c.declaration.motiveName, c.motive)]))
      (telescopeContext c.armDelta[i]!))

theorem casesArmContext_fill (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) (hside : sideTerm.isSome = c.side.isSome)
    (i : Nat) (hi : i < arms.length) :
    (casesArmContext c sideTerm es i).fill es[i]! = c.assembled sideTerm es := by
  have hir : i < c.declaration.caseNames.length := by rw [← c.armCount.1]; exact hi
  have hcount := c.declarationValid.2.2.2.2.2.2.1 i
  have hn : c.declaration.entries (.minor i) ≠ [] := by
    rw [if_pos hir] at hcount
    intro he
    simp [he] at hcount
  have hm : .minor i ∈ c.declaredPositions := by
    rw [c.originalOrder]
    exact role_mem_of_entries _ _ hn
  simp only [casesArmContext, compose_fill, telescopeContext_fill]
  apply caseRoleContext_fill c sideTerm es hside _ (roleOrdinal_lt c _ hm)
  simp [roleOrdinal_role c _ hm, caseValue]

@[simp] theorem casesArmContext_binders (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) (i : Nat) :
    (casesArmContext c sideTerm es i).binders = eraseMarks
      (c.armBinders[i]!.substMany [(c.declaration.motiveName, c.motive)] ++ c.armDelta[i]!) := by
  simp [casesArmContext, eraseMarks]

def casesSideContext (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) : TermContext :=
  caseRoleContext c sideTerm es (roleOrdinal c .side)

theorem casesSideContext_fill (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (es : List Term) (e₀ Q : Term) (hs : c.side = some Q) :
    (casesSideContext c (some e₀) es).fill e₀ = c.assembled (some e₀) es := by
  have hn : c.declaration.entries .side ≠ [] := by
    intro he
    have hx := c.sideExact
    rw [hs, he] at hx
    contradiction
  have hm : .side ∈ c.declaredPositions := by
    rw [c.originalOrder]
    exact role_mem_of_entries _ _ hn
  apply caseRoleContext_fill c (some e₀) es (by simp [hs]) _ (roleOrdinal_lt c _ hm)
  simp [roleOrdinal_role c _ hm, caseValue]

@[simp] theorem casesSideContext_binders (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) :
    (casesSideContext c sideTerm es).binders = [] := by
  simp [casesSideContext]

end OutlineEmbedding
end Arta
