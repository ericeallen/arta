import Arta

/-! A witness for the hypotheses of soundness and the outline theorem.

This host assigns every well-scoped term every well-scoped type and equates
all such terms. It witnesses consistency of the required clauses together
with Setup. It cannot establish any of them for Lean or distinguish a true
proposition from a false one. See ArtaHostTest.Witness for the derivations. -/
namespace Arta.ScopeModel
open Term Telescope

variable {cs cs' ns ns' : List Name} {U n m k : Nat} {x : Name}
  {a b f t A B C T T' R : Term} {us : List Level}

/-! ## Scoping -/

/-- Constants come from cs, free names from ns, bound indices are below n, levels are in U. -/
def Sc (cs : List Name) (U : Nat) (ns : List Name) : Nat → Term → Prop
  | n, .bound i => i < n
  | _, .free x => x ∈ ns
  | _, .const c us => c ∈ cs ∧ ∀ l ∈ us, l.wf U
  | _, .sort u => u.wf U
  | n, .app f a => Sc cs U ns n f ∧ Sc cs U ns n a
  | n, .pi A B => Sc cs U ns n A ∧ Sc cs U ns (n + 1) B
  | n, .lam A b => Sc cs U ns n A ∧ Sc cs U ns (n + 1) b
  | n, .letE A a b => Sc cs U ns n A ∧ Sc cs U ns n a ∧ Sc cs U ns (n + 1) b

theorem Sc.lc (h : Sc cs U ns n t) : t.locallyClosedAt n := by
  induction t generalizing n with
  | bound i => exact h
  | free | const | sort => exact trivial
  | app f a hf ha => exact ⟨hf h.1, ha h.2⟩
  | pi A B hf ha => exact ⟨hf h.1, ha h.2⟩
  | lam A B hf ha => exact ⟨hf h.1, ha h.2⟩
  | letE A a b hA ha hb => exact ⟨hA h.1, ha h.2.1, hb h.2.2⟩

theorem Sc.levels (h : Sc cs U ns n t) : t.levelsWF U := by
  induction t generalizing n with
  | bound | free => exact trivial
  | const c us => exact h.2
  | sort u => exact h
  | app f a hf ha => exact ⟨hf h.1, ha h.2⟩
  | pi A B hf ha => exact ⟨hf h.1, ha h.2⟩
  | lam A B hf ha => exact ⟨hf h.1, ha h.2⟩
  | letE A a b hA ha hb => exact ⟨hA h.1, ha h.2.1, hb h.2.2⟩

theorem Sc.free_mem (h : Sc cs U ns n t) (o : t.occurs x) : x ∈ ns := by
  induction t generalizing n with
  | bound | const | sort => exact (show False from o).elim
  | free y => have same : y = x := o; subst same; exact h
  | app f a hf ha => exact Or.elim o (hf h.1) (ha h.2)
  | pi A B hf ha => exact Or.elim o (hf h.1) (ha h.2)
  | lam A B hf ha => exact Or.elim o (hf h.1) (ha h.2)
  | letE A a b hA ha hb => exact Or.elim o (hA h.1) fun o => Or.elim o (ha h.2.1) (hb h.2.2)

theorem Sc.const_mem {c : Name} (h : Sc cs U ns n t) (o : t.constant c) : c ∈ cs := by
  induction t generalizing n with
  | bound | free | sort => exact (show False from o).elim
  | const d us => have same : d = c := o; subst same; exact h.1
  | app f a hf ha => exact Or.elim o (hf h.1) (ha h.2)
  | pi A B hf ha => exact Or.elim o (hf h.1) (ha h.2)
  | lam A B hf ha => exact Or.elim o (hf h.1) (ha h.2)
  | letE A a b hA ha hb => exact Or.elim o (hA h.1) fun o => Or.elim o (ha h.2.1) (hb h.2.2)

/-- Scoping depends only on the names and constants that occur, and grows with the depth. -/
theorem Sc.mono (h : Sc cs U ns n t) (hc : ∀ c, t.constant c → c ∈ cs')
    (hn : ∀ x, t.occurs x → x ∈ ns') (le : n ≤ m) : Sc cs' U ns' m t := by
  induction t generalizing n m with
  | bound i => exact Nat.lt_of_lt_of_le h le
  | free x => exact hn x rfl
  | const c us => exact ⟨hc c rfl, h.2⟩
  | sort u => exact h
  | app f a hf ha => exact ⟨hf h.1 (fun c o => hc c (Or.inl o)) (fun x o => hn x (Or.inl o)) le,
      ha h.2 (fun c o => hc c (Or.inr o)) (fun x o => hn x (Or.inr o)) le⟩
  | pi A B hf ha => exact ⟨hf h.1 (fun c o => hc c (Or.inl o)) (fun x o => hn x (Or.inl o)) le,
      ha h.2 (fun c o => hc c (Or.inr o)) (fun x o => hn x (Or.inr o)) (Nat.succ_le_succ le)⟩
  | lam A B hf ha => exact ⟨hf h.1 (fun c o => hc c (Or.inl o)) (fun x o => hn x (Or.inl o)) le,
      ha h.2 (fun c o => hc c (Or.inr o)) (fun x o => hn x (Or.inr o)) (Nat.succ_le_succ le)⟩
  | letE A a b hA ha hb =>
    exact ⟨hA h.1 (fun c o => hc c (Or.inl o)) (fun x o => hn x (Or.inl o)) le,
      ha h.2.1 (fun c o => hc c (Or.inr (Or.inl o))) (fun x o => hn x (Or.inr (Or.inl o))) le,
      hb h.2.2 (fun c o => hc c (Or.inr (Or.inr o))) (fun x o => hn x (Or.inr (Or.inr o)))
        (Nat.succ_le_succ le)⟩

theorem Sc.weaken (h : Sc cs U ns n t) (hn : ∀ x ∈ ns, x ∈ ns') (le : n ≤ m) : Sc cs U ns' m t :=
  h.mono (fun _ o => h.const_mem o) (fun _ o => hn _ (h.free_mem o)) le

theorem Sc.constants (h : Sc cs U ns n t) (hc : ∀ c ∈ cs, c ∈ cs') : Sc cs' U ns n t :=
  h.mono (fun _ o => hc _ (h.const_mem o)) (fun _ o => h.free_mem o) (Nat.le_refl _)

theorem Sc.drop (h : Sc cs U ns n t) (into : ∀ y ∈ ns, y ≠ x → y ∈ ns') (absent : ¬ t.occurs x) :
    Sc cs U ns' n t :=
  h.mono (fun _ o => h.const_mem o)
    (fun y o => into y (h.free_mem o) (by intro same; subst same; exact absent o)) (Nat.le_refl _)

theorem Sc.openAt (ha : Sc cs U ns 0 a) (h : Sc cs U ns (n + 1) t) :
    Sc cs U ns n (Term.openAt a n t) := by
  induction t generalizing n with
  | bound i =>
    simp only [Term.openAt]
    split
    · exact ha.weaken (fun _ p => p) (Nat.zero_le _)
    · next ne => exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne
  | free | const | sort => exact h
  | app f a hf ha => exact ⟨hf h.1, ha h.2⟩
  | pi A B hf ha => exact ⟨hf h.1, ha h.2⟩
  | lam A B hf ha => exact ⟨hf h.1, ha h.2⟩
  | letE A a b hA ha hb => exact ⟨hA h.1, ha h.2.1, hb h.2.2⟩

theorem Sc.close (h : Sc cs U ns n t) (into : ∀ y ∈ ns, y ≠ x → y ∈ ns') (lt : k < n) :
    Sc cs U ns' n (Term.close x k t) := by
  induction t generalizing n k with
  | bound i => exact h
  | free y =>
    simp only [Term.close]
    split
    · exact lt
    · next ne => exact into y h ne
  | const | sort => exact h
  | app f a hf ha => exact ⟨hf h.1 lt, ha h.2 lt⟩
  | pi A B hf ha => exact ⟨hf h.1 lt, ha h.2 (Nat.succ_lt_succ lt)⟩
  | lam A B hf ha => exact ⟨hf h.1 lt, ha h.2 (Nat.succ_lt_succ lt)⟩
  | letE A a b hA ha hb => exact ⟨hA h.1 lt, ha h.2.1 lt, hb h.2.2 (Nat.succ_lt_succ lt)⟩

/-- What closing x hides: the term is scoped once x is added. -/
theorem Sc.of_close (h : Sc cs U ns n (Term.close x k t)) : Sc cs U (ns ++ [x]) n t := by
  induction t generalizing n k with
  | bound i => exact h
  | free y =>
    simp only [Term.close] at h
    split at h
    · next same => subst same; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · exact List.mem_append_left _ h
  | const | sort => exact h
  | app f a hf ha =>
    have h : Sc cs U ns n (Term.close x k f) ∧ Sc cs U ns n (Term.close x k a) := h
    exact ⟨hf h.1, ha h.2⟩
  | pi A B hf ha =>
    have h : Sc cs U ns n (Term.close x k A) ∧ Sc cs U ns (n + 1) (Term.close x (k + 1) B) := h
    exact ⟨hf h.1, ha h.2⟩
  | lam A B hf ha =>
    have h : Sc cs U ns n (Term.close x k A) ∧ Sc cs U ns (n + 1) (Term.close x (k + 1) B) := h
    exact ⟨hf h.1, ha h.2⟩
  | letE A a b hA ha hb =>
    have h : Sc cs U ns n (Term.close x k A) ∧ Sc cs U ns n (Term.close x k a) ∧
      Sc cs U ns (n + 1) (Term.close x (k + 1) b) := h
    exact ⟨hA h.1, ha h.2.1, hb h.2.2⟩

theorem Sc.subst (h : Sc cs U ns n t) (ha : Sc cs U ns' 0 a) (into : ∀ y ∈ ns, y ≠ x → y ∈ ns') :
    Sc cs U ns' n (Term.subst x a t) := by
  induction t generalizing n with
  | bound i => exact h
  | free y =>
    simp only [Term.subst]
    split
    · exact ha.weaken (fun _ p => p) (Nat.zero_le _)
    · next ne => exact into y h ne
  | const | sort => exact h
  | app f a hf ha => exact ⟨hf h.1, ha h.2⟩
  | pi A B hf ha => exact ⟨hf h.1, ha h.2⟩
  | lam A B hf ha => exact ⟨hf h.1, ha h.2⟩
  | letE A a b hA ha hb => exact ⟨hA h.1, ha h.2.1, hb h.2.2⟩

theorem level_instantiate {l : Level} (scope : ∀ l ∈ us, l.wf U) (h : l.wf us.length) :
    (l.instantiate us).wf U := by
  induction l with
  | zero => exact trivial
  | succ u ih => exact ih h
  | max u v hu hv => exact ⟨hu h.1, hv h.2⟩
  | imax u v hu hv => exact ⟨hu h.1, hv h.2⟩
  | param i =>
    have lt : i < us.length := h
    simp only [Level.instantiate, getElem!_pos us i lt]
    exact scope _ (List.getElem_mem lt)

theorem Sc.levelsAt (h : Sc cs us.length ns n t) (scope : ∀ l ∈ us, l.wf U) :
    Sc cs U ns n (Term.instantiateLevels us t) := by
  induction t generalizing n with
  | bound | free => exact h
  | const c vs =>
    refine ⟨h.1, fun l member => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 member
    exact level_instantiate scope (h.2 v hv)
  | sort u => exact level_instantiate scope h
  | app f a hf ha => exact ⟨hf h.1, ha h.2⟩
  | pi A B hf ha => exact ⟨hf h.1, ha h.2⟩
  | lam A B hf ha => exact ⟨hf h.1, ha h.2⟩
  | letE A a b hA ha hb => exact ⟨hA h.1, ha h.2.1, hb h.2.2⟩

theorem not_last : ∀ y ∈ ns ++ [x], y ≠ x → y ∈ ns := fun _ member ne =>
  (List.mem_append.1 member).elim id fun last => absurd (List.mem_singleton.1 last) ne

theorem Sc.bindLast (h : Sc cs U (ns ++ [x]) n t) : Sc cs U ns (n + 1) (Term.close x 0 t) :=
  (h.weaken (fun _ p => p) (Nat.le_succ n)).close not_last (Nat.succ_pos n)

/-- Replacing what fills a hole by another term scoped there keeps the whole scoped. -/
theorem Sc.fill {D : TermContext} (h : Sc cs U ns n (D.fill a))
    (hb : Sc cs U (ns ++ D.binders.names) 0 b) : Sc cs U ns n (D.fill b) := by
  have under : ∀ {D : TermContext} {ns n} {e : Entry},
      (∀ {ns n}, Sc cs U ns n (D.fill a) → Sc cs U (ns ++ D.binders.names) 0 b → Sc cs U ns n (D.fill b)) →
      Sc cs U ns (n + 1) (Term.close e.name 0 (D.fill a)) →
      Sc cs U (ns ++ Telescope.names ([e] ++ D.binders)) 0 b →
      Sc cs U ns (n + 1) (Term.close e.name 0 (D.fill b)) := by
    intro D ns n e ih h hb
    exact (ih h.of_close (by simpa [Telescope.names] using hb)).close not_last (Nat.succ_pos n)
  induction D generalizing ns n with
  | hole => exact hb.weaken (by simp [TermContext.binders, Telescope.names]) (Nat.zero_le _)
  | appLeft D c ih =>
    have h : Sc cs U ns n (D.fill a) ∧ Sc cs U ns n c := h
    exact (⟨ih h.1 hb, h.2⟩ : Sc cs U ns n (D.fill b) ∧ Sc cs U ns n c)
  | appRight c D ih =>
    have h : Sc cs U ns n c ∧ Sc cs U ns n (D.fill a) := h
    exact (⟨h.1, ih h.2 hb⟩ : Sc cs U ns n c ∧ Sc cs U ns n (D.fill b))
  | piDomain D c ih =>
    have h : Sc cs U ns n (D.fill a) ∧ Sc cs U ns (n + 1) c := h
    exact (⟨ih h.1 hb, h.2⟩ : Sc cs U ns n (D.fill b) ∧ Sc cs U ns (n + 1) c)
  | lamDomain D c ih =>
    have h : Sc cs U ns n (D.fill a) ∧ Sc cs U ns (n + 1) c := h
    exact (⟨ih h.1 hb, h.2⟩ : Sc cs U ns n (D.fill b) ∧ Sc cs U ns (n + 1) c)
  | letType D c d ih =>
    have h : Sc cs U ns n (D.fill a) ∧ Sc cs U ns n c ∧ Sc cs U ns (n + 1) d := h
    exact (⟨ih h.1 hb, h.2⟩ : Sc cs U ns n (D.fill b) ∧ Sc cs U ns n c ∧ Sc cs U ns (n + 1) d)
  | letValue c D d ih =>
    have h : Sc cs U ns n c ∧ Sc cs U ns n (D.fill a) ∧ Sc cs U ns (n + 1) d := h
    exact (⟨h.1, ih h.2.1 hb, h.2.2⟩ :
      Sc cs U ns n c ∧ Sc cs U ns n (D.fill b) ∧ Sc cs U ns (n + 1) d)
  | piBody y c D ih =>
    have h : Sc cs U ns n c ∧ Sc cs U ns (n + 1) (Term.close y 0 (D.fill a)) := h
    exact (⟨h.1, under (e := ⟨y, c, none, none⟩) ih h.2 hb⟩ :
      Sc cs U ns n c ∧ Sc cs U ns (n + 1) (Term.close y 0 (D.fill b)))
  | lamBody y c D ih =>
    have h : Sc cs U ns n c ∧ Sc cs U ns (n + 1) (Term.close y 0 (D.fill a)) := h
    exact (⟨h.1, under (e := ⟨y, c, none, none⟩) ih h.2 hb⟩ :
      Sc cs U ns n c ∧ Sc cs U ns (n + 1) (Term.close y 0 (D.fill b)))
  | letBody y c d D ih =>
    have h : Sc cs U ns n c ∧ Sc cs U ns n d ∧ Sc cs U ns (n + 1) (Term.close y 0 (D.fill a)) := h
    exact (⟨h.1, h.2.1, under (e := ⟨y, c, some d, none⟩) ih h.2.2 hb⟩ :
      Sc cs U ns n c ∧ Sc cs U ns n d ∧ Sc cs U ns (n + 1) (Term.close y 0 (D.fill b)))

theorem apps_scoped {as : List Term} (h : Sc cs U ns 0 (Term.apps f as)) :
    Sc cs U ns 0 f ∧ ∀ a ∈ as, Sc cs U ns 0 a := by
  induction as generalizing f with
  | nil => exact ⟨h, by simp⟩
  | cons a as ih =>
    obtain ⟨head, rest⟩ := ih (f := .app f a) h
    refine ⟨head.1, fun b member => ?_⟩
    rcases List.mem_cons.1 member with same | member
    · subst same; exact head.2
    · exact rest b member

theorem prefix_scoped {as : List Term} (hT : Sc cs U ns 0 T) (has : ∀ a ∈ as, Sc cs U ns 0 a)
    (h : productPrefix T as = some T') : Sc cs U ns 0 T' := by
  induction as generalizing T with
  | nil =>
    have same : T = T' := by simpa [productPrefix] using h
    subst same; exact hT
  | cons a as ih =>
    cases T with
    | pi A B =>
      exact ih (Sc.openAt (has a (List.mem_cons_self ..)) hT.2)
        (fun b member => has b (List.mem_cons_of_mem _ member)) h
    | _ => simp [productPrefix] at h

/-! ## Telescopes -/

variable {Γ Γ' Δ : Telescope} {d e : Entry}

structure EntryOk (cs : List Name) (U : Nat) (ns : List Name) (e : Entry) : Prop where
  fresh : e.name ∉ ns
  type : Sc cs U ns 0 e.type
  value : ∀ a, e.value = some a → Sc cs U ns 0 a
  unmarked : e.value ≠ none → e.equationFor = none

/-- Each entry is new and scoped in the names before it. -/
def Good (cs : List Name) (U : Nat) : List Name → Telescope → Prop
  | _, [] => True
  | ns, e :: Γ => EntryOk cs U ns e ∧ Good cs U (ns ++ [e.name]) Γ

theorem names_append : Telescope.names (Γ ++ Δ) = Γ.names ++ Δ.names := by simp [Telescope.names]
theorem bind_names : (Γ.bind x A).names = Γ.names ++ [x] := by simp [Telescope.names, Telescope.bind]
theorem define_names : (Γ.define x A a).names = Γ.names ++ [x] := by
  simp [Telescope.names, Telescope.define]

theorem good_append : Good cs U ns (Γ ++ Δ) ↔ Good cs U ns Γ ∧ Good cs U (ns ++ Γ.names) Δ := by
  induction Γ generalizing ns with
  | nil => simp [Good, Telescope.names]
  | cons e Γ ih =>
    have shift : ns ++ Telescope.names (e :: Γ) = (ns ++ [e.name]) ++ Telescope.names Γ := by
      simp [Telescope.names]
    rw [shift]
    show (EntryOk cs U ns e ∧ Good cs U (ns ++ [e.name]) (Γ ++ Δ)) ↔
      (EntryOk cs U ns e ∧ Good cs U (ns ++ [e.name]) Γ) ∧
        Good cs U ((ns ++ [e.name]) ++ Telescope.names Γ) Δ
    rw [ih, and_assoc]

theorem last_ok (h : Good cs U [] (Γ ++ [d])) : Good cs U [] Γ ∧ EntryOk cs U Γ.names d :=
  ⟨(good_append.1 h).1, (good_append.1 h).2.1⟩

theorem snoc (h : Good cs U [] Γ) (ok : EntryOk cs U Γ.names d) : Good cs U [] (Γ ++ [d]) :=
  good_append.2 ⟨h, ok, trivial⟩

theorem unmark_name (e : Entry) : e.unmark.name = e.name := by
  rcases e with ⟨x, A, (_ | a), mark⟩ <;> rfl

theorem names_unmark (Γ : Telescope) : Telescope.names (Γ.map Entry.unmark) = Γ.names := by
  simp [Telescope.names, Function.comp_def, unmark_name]

theorem good_unmark : Good cs U ns (Γ.map Entry.unmark) ↔ Good cs U ns Γ := by
  induction Γ generalizing ns with
  | nil => exact Iff.rfl
  | cons e Γ ih =>
    have entry : EntryOk cs U ns e.unmark ↔ EntryOk cs U ns e := by
      rcases e with ⟨x, A, (_ | a), mark⟩
      · constructor <;> intro h <;>
          exact ⟨h.fresh, h.type, (by intro a eq; cases eq), fun ne => absurd rfl ne⟩
      · exact Iff.rfl
    show (EntryOk cs U ns e.unmark ∧ Good cs U (ns ++ [e.unmark.name]) (Γ.map Entry.unmark)) ↔
      (EntryOk cs U ns e ∧ Good cs U (ns ++ [e.name]) Γ)
    rw [unmark_name]
    exact and_congr entry ih

theorem Good.entry (h : Good cs U ns Γ) (member : e ∈ Γ) :
    Sc cs U (ns ++ Γ.names) 0 e.type ∧ ∀ a, e.value = some a → Sc cs U (ns ++ Γ.names) 0 a := by
  induction Γ generalizing ns with
  | nil => cases member
  | cons d Γ ih =>
    have shift : ns ++ Telescope.names (d :: Γ) = (ns ++ [d.name]) ++ Telescope.names Γ := by
      simp [Telescope.names]
    rw [shift]
    obtain ⟨ok, rest⟩ := h
    have more : ∀ z, ∀ y ∈ ns, y ∈ (ns ++ [z]) ++ Telescope.names Γ :=
      fun _ _ p => List.mem_append_left _ (List.mem_append_left _ p)
    rcases List.mem_cons.1 member with same | member
    · subst same
      exact ⟨ok.type.weaken (more _) (Nat.le_refl _),
        fun a eq => (ok.value a eq).weaken (more _) (Nat.le_refl _)⟩
    · exact ih rest member

theorem Good.constants (h : Good cs U ns Γ) (hc : ∀ c ∈ cs, c ∈ cs') : Good cs' U ns Γ := by
  induction Γ generalizing ns with
  | nil => exact trivial
  | cons e Γ ih =>
    obtain ⟨ok, rest⟩ := h
    exact ⟨⟨ok.fresh, ok.type.constants hc, fun a eq => (ok.value a eq).constants hc, ok.unmarked⟩,
      ih rest⟩

/-- ns' is ns without x; this relation survives a new name at the end of both. -/
theorem Without.extend {z : Name} (hn : ∀ y, y ∈ ns' ↔ y ∈ ns ∧ y ≠ x) (other : z ≠ x) :
    ∀ y, y ∈ ns' ++ [z] ↔ y ∈ ns ++ [z] ∧ y ≠ x := by
  intro y
  simp only [List.mem_append, List.mem_singleton, hn]
  constructor
  · rintro (⟨member, ne⟩ | same)
    · exact ⟨Or.inl member, ne⟩
    · subst same; exact ⟨Or.inr rfl, other⟩
  · rintro ⟨member | same, ne⟩
    · exact Or.inl ⟨member, ne⟩
    · exact Or.inr same

theorem without_last (fresh : x ∉ ns) : ∀ y, y ∈ ns ↔ y ∈ ns ++ [x] ∧ y ≠ x := fun y =>
  ⟨fun member => ⟨List.mem_append_left _ member, by intro same; subst same; exact fresh member⟩,
    fun both => not_last y both.1 both.2⟩

theorem Good.subst (h : Good cs U ns Δ) (hx : x ∈ ns) (ha : Sc cs U ns' 0 a)
    (hn : ∀ y, y ∈ ns' ↔ y ∈ ns ∧ y ≠ x) : Good cs U ns' (Telescope.subst x a Δ) := by
  induction Δ generalizing ns ns' with
  | nil => exact trivial
  | cons e Δ ih =>
    obtain ⟨ok, rest⟩ := h
    have other : e.name ≠ x := fun same => ok.fresh (by rw [same]; exact hx)
    have into : ∀ y ∈ ns, y ≠ x → y ∈ ns' := fun y member ne => (hn y).2 ⟨member, ne⟩
    refine ⟨⟨fun member => ok.fresh ((hn _).1 member).1, ok.type.subst ha into, ?_, ?_⟩, ?_⟩
    · intro b eq
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 eq
      exact (ok.value v hv).subst ha into
    · intro ne
      exact ok.unmarked fun eq => ne (by simp [eq])
    · exact ih rest (List.mem_append_left _ hx)
        (ha.weaken (fun _ p => List.mem_append_left _ p) (Nat.le_refl _)) (Without.extend hn other)

theorem Good.strengthen (h : Good cs U ns Δ) (hx : x ∈ ns) (hn : ∀ y, y ∈ ns' ↔ y ∈ ns ∧ y ≠ x)
    (absent : ∀ d ∈ Δ, ¬ Telescope.mentions d x) : Good cs U ns' Δ := by
  induction Δ generalizing ns ns' with
  | nil => exact trivial
  | cons e Δ ih =>
    obtain ⟨ok, rest⟩ := h
    have other : e.name ≠ x := fun same => ok.fresh (by rw [same]; exact hx)
    have into : ∀ y ∈ ns, y ≠ x → y ∈ ns' := fun y member ne => (hn y).2 ⟨member, ne⟩
    have here := absent e (List.mem_cons_self ..)
    exact ⟨⟨fun member => ok.fresh ((hn _).1 member).1, ok.type.drop into fun o => here (Or.inl o),
        fun a eq => (ok.value a eq).drop into fun o => here (Or.inr ⟨a, eq, o⟩), ok.unmarked⟩,
      ih rest (List.mem_append_left _ hx) (Without.extend hn other)
        fun d member => absent d (List.mem_cons_of_mem _ member)⟩

/-! ## Signatures -/

variable {S Sg : Signature}

structure DeclOk (cs : List Name) (d : Declaration) : Prop where
  fresh : d.name ∉ cs
  type : Sc cs d.universeParams [] 0 d.type
  value : ∀ a, d.value = some a → Sc cs d.universeParams [] 0 a

/-- Each declaration is new, closed and scoped in the constants before it. -/
def SigGood : List Name → Signature → Prop
  | _, [] => True
  | cs, d :: Sg => DeclOk cs d ∧ SigGood (cs ++ [d.name]) Sg

abbrev consts (Sg : Signature) : List Name := Sg.map Declaration.name

theorem contains_iff {c : Name} : SigContains Sg c ↔ c ∈ consts Sg := by simp [SigContains, consts]

theorem sigGood_append : SigGood cs (S ++ Sg) ↔ SigGood cs S ∧ SigGood (cs ++ consts S) Sg := by
  induction S generalizing cs with
  | nil => simp [SigGood, consts]
  | cons d S ih =>
    have shift : cs ++ consts (d :: S) = (cs ++ [d.name]) ++ consts S := by simp [consts]
    rw [shift]
    show (DeclOk cs d ∧ SigGood (cs ++ [d.name]) (S ++ Sg)) ↔
      (DeclOk cs d ∧ SigGood (cs ++ [d.name]) S) ∧ SigGood ((cs ++ [d.name]) ++ consts S) Sg
    rw [ih, and_assoc]

theorem SigGood.entry {d : Declaration} (h : SigGood cs Sg) (member : d ∈ Sg) :
    Sc (cs ++ consts Sg) d.universeParams [] 0 d.type ∧
      ∀ a, d.value = some a → Sc (cs ++ consts Sg) d.universeParams [] 0 a := by
  induction Sg generalizing cs with
  | nil => cases member
  | cons c Sg ih =>
    have shift : cs ++ consts (c :: Sg) = (cs ++ [c.name]) ++ consts Sg := by simp [consts]
    rw [shift]
    obtain ⟨ok, rest⟩ := h
    have more : ∀ z, ∀ y ∈ cs, y ∈ (cs ++ [z]) ++ consts Sg :=
      fun _ _ p => List.mem_append_left _ (List.mem_append_left _ p)
    rcases List.mem_cons.1 member with same | member
    · subst same
      exact ⟨ok.type.constants (more _), fun a eq => (ok.value a eq).constants (more _)⟩
    · exact ih rest member

theorem SigGood.fresh {d : Declaration} (h : SigGood cs Sg) (member : d ∈ Sg) : d.name ∉ cs := by
  induction Sg generalizing cs with
  | nil => cases member
  | cons c Sg ih =>
    obtain ⟨ok, rest⟩ := h
    rcases List.mem_cons.1 member with same | member
    · subst same; exact ok.fresh
    · exact fun p => ih rest member (List.mem_append_left _ p)

/-- A subsequence that contains every constant its own declarations mention is good. -/
theorem SigGood.sublist {final : List Name} (sub : S.Sublist Sg) :
    ∀ {seen kept : List Name}, SigGood seen Sg → (∀ c ∈ kept, c ∈ seen) →
      (∀ c ∈ seen, c ∈ final → c ∈ kept) → (∀ c, c ∈ final ↔ c ∈ kept ∨ c ∈ consts S) →
      (∀ d ∈ S, (∀ c, d.type.constant c → c ∈ final) ∧
        ∀ a, d.value = some a → ∀ c, a.constant c → c ∈ final) → SigGood kept S := by
  induction sub with
  | slnil => intros; exact trivial
  | cons d sub ih =>
    intro seen kept good inSeen back total uses
    obtain ⟨ok, rest⟩ := good
    refine ih rest (fun c member => List.mem_append_left _ (inSeen c member)) ?_ total uses
    intro c member wanted
    rcases List.mem_append.1 member with member | member
    · exact back c member wanted
    · rcases (total c).1 wanted with member' | member'
      · exact member'
      · obtain ⟨e, he, same⟩ := List.mem_map.1 member'
        have clash : e.name ∈ seen ++ [d.name] := by rw [same]; exact List.mem_append_right _ member
        exact absurd clash (rest.fresh (sub.subset he))
  | cons_cons d sub ih =>
    intro seen kept good inSeen back total uses
    obtain ⟨ok, rest⟩ := good
    have here := uses d (List.mem_cons_self ..)
    have restrict : ∀ {t : Term}, Sc seen d.universeParams [] 0 t →
        (∀ c, t.constant c → c ∈ final) → Sc kept d.universeParams [] 0 t := fun h wanted =>
      h.mono (fun c o => back c (h.const_mem o) (wanted c o)) (fun _ o => h.free_mem o) (Nat.le_refl _)
    refine ⟨⟨fun member => ok.fresh (inSeen _ member), restrict ok.type here.1,
      fun a eq => restrict (ok.value a eq) (here.2 a eq)⟩, ?_⟩
    refine ih rest ?_ ?_ ?_ fun e member => uses e (List.mem_cons_of_mem _ member)
    · intro c member
      rcases List.mem_append.1 member with member | member
      · exact List.mem_append_left _ (inSeen c member)
      · exact List.mem_append_right _ member
    · intro c member wanted
      rcases List.mem_append.1 member with member | member
      · exact List.mem_append_left _ (back c member wanted)
      · exact List.mem_append_right _ member
    · intro c
      rw [total c]
      simp [consts, or_assoc]

theorem sig_closed (good : SigGood [] Sg) : SigClosed Sg := by
  intro c
  constructor
  · intro h
    induction h with
    | seed h => exact h
    | type _ declared _ mentions _ =>
      exact contains_iff.2 ((good.entry declared).1.const_mem mentions)
    | value _ declared _ defines mentions _ =>
      exact contains_iff.2 (((good.entry declared).2 _ defines).const_mem mentions)
    | unit _ _ _ member _ _ => exact ⟨_, member, rfl⟩
  · exact fun h => Closure.seed h

/-! ## The host -/

/-- A term scoped in a good telescope over a good signature. -/
structure In (Sg : Signature) (U : Nat) (Γ : Telescope) (t : Term) : Prop where
  sig : SigGood [] Sg
  tel : Good (consts Sg) U [] Γ
  term : Sc (consts Sg) U Γ.names 0 t

/-- The host's typing and its equality: both sides are scoped. -/
def typing (Sg : Signature) (U : Nat) (Γ : Telescope) (a A : Term) : Prop := In Sg U Γ a ∧ In Sg U Γ A

theorem In.prop (h : In Sg U Γ t) : In Sg U Γ .prop := ⟨h.sig, h.tel, trivial⟩

theorem wf_good (h : WellFormed typing Sg U Γ) : Good (consts Sg) U [] Γ := by
  induction h with
  | nil => exact trivial
  | bind _ fresh typed ih =>
    exact snoc ih ⟨fresh, typed.1.term, (by intro a eq; cases eq), fun ne => absurd rfl ne⟩
  | define _ fresh typed ih =>
    exact snoc ih ⟨fresh, typed.2.term, (by intro b eq; cases eq; exact typed.1.term), fun _ => rfl⟩

theorem wf_sig (h : WellFormed typing Sg U Γ) (member : e ∈ Γ) : SigGood [] Sg := by
  cases h with
  | nil => cases member
  | bind _ _ typed => exact typed.1.sig
  | define _ _ typed => exact typed.1.sig

theorem good_wf_append (sig : SigGood [] Sg) (wf : WellFormed typing Sg U Γ)
    (h : Good (consts Sg) U Γ.names Δ) : WellFormed typing Sg U (Γ ++ Δ) := by
  induction Δ generalizing Γ with
  | nil => simpa using wf
  | cons e Δ ih =>
    obtain ⟨ok, rest⟩ := h
    have tel := wf_good wf
    have step : WellFormed typing Sg U (Γ ++ [e]) := by
      rcases e with ⟨x, A, (_ | a), mark⟩
      · exact .bind (u := 0) wf ok.fresh ⟨⟨sig, tel, ok.type⟩, ⟨sig, tel, trivial⟩⟩
      · have unmarked : mark = none := ok.unmarked (by simp)
        subst unmarked
        exact .define wf ok.fresh ⟨⟨sig, tel, ok.value a rfl⟩, ⟨sig, tel, ok.type⟩⟩
    have shift : Telescope.names (Γ ++ [e]) = Γ.names ++ [e.name] := by simp [Telescope.names]
    have whole := ih step (by rw [shift]; exact rest)
    simpa [List.append_assoc] using whole

theorem good_wf (sig : SigGood [] Sg) (h : Good (consts Sg) U [] Γ) : WellFormed typing Sg U Γ := by
  simpa using good_wf_append sig (Γ := []) .nil h

theorem sig_good (h : SigWellFormed typing Sg) : SigGood [] Sg := by
  induction h with
  | nil => exact trivial
  | «opaque» _ fresh typed ih =>
    exact sigGood_append.2 ⟨ih, ⟨fun member => fresh (contains_iff.2 member), typed.1.term,
      (by intro a eq; cases eq)⟩, trivial⟩
  | transparent _ fresh typed ih =>
    exact sigGood_append.2 ⟨ih, ⟨fun member => fresh (contains_iff.2 member), typed.2.term,
      (by intro b eq; cases eq; exact typed.1.term)⟩, trivial⟩

theorem good_sig_append (wf : SigWellFormed typing S) (h : SigGood (consts S) Sg) :
    SigWellFormed typing (S ++ Sg) := by
  induction Sg generalizing S with
  | nil => simpa using wf
  | cons d Sg ih =>
    obtain ⟨ok, rest⟩ := h
    have sig := sig_good wf
    have fresh : ¬ SigContains S d.name := fun member => ok.fresh (contains_iff.1 member)
    have step : SigWellFormed typing (S ++ [d]) := by
      rcases d with ⟨c, arity, A, (_ | a), unit⟩
      · exact SigWellFormed.«opaque» (u := 0) wf fresh
          ⟨⟨sig, trivial, ok.type⟩, ⟨sig, trivial, trivial⟩⟩
      · exact SigWellFormed.transparent wf fresh
          ⟨⟨sig, trivial, ok.value a rfl⟩, ⟨sig, trivial, ok.type⟩⟩
    have shift : consts (S ++ [d]) = consts S ++ [d.name] := by simp [consts]
    have whole := ih step (by rw [shift]; exact rest)
    simpa [List.append_assoc] using whole

theorem good_sig (h : SigGood [] Sg) : SigWellFormed typing Sg := by
  simpa using good_sig_append (S := []) .nil h

theorem In.unmark (same : Γ.map Entry.unmark = Γ'.map Entry.unmark) (h : In Sg U Γ t) :
    In Sg U Γ' t := by
  have names : Γ.names = Γ'.names := by rw [← names_unmark Γ, same, names_unmark Γ']
  refine ⟨h.sig, good_unmark.1 ?_, ?_⟩
  · rw [← same]; exact good_unmark.2 h.tel
  · rw [← names]; exact h.term

theorem marks (same : Γ.map Entry.unmark = Γ'.map Entry.unmark) :
    typing Sg U Γ a A ↔ typing Sg U Γ' a A :=
  ⟨fun h => ⟨h.1.unmark same, h.2.unmark same⟩, fun h => ⟨h.1.unmark same.symm, h.2.unmark same.symm⟩⟩

/-- A declaration used at levels in scope is scoped, and so are its type and body. -/
theorem declared_in {d : Declaration} (sig : SigGood [] Sg) (tel : Good (consts Sg) U [] Γ)
    (member : d ∈ Sg) (arity : d.universeParams = us.length) (scope : ∀ l ∈ us, l.wf U) :
    In Sg U Γ (.const d.name us) ∧ In Sg U Γ (Term.instantiateLevels us d.type) ∧
      ∀ a, d.value = some a → In Sg U Γ (Term.instantiateLevels us a) := by
  have entry := sig.entry member
  rw [arity] at entry
  have instantiated : ∀ {t}, Sc ([] ++ consts Sg) us.length [] 0 t →
      In Sg U Γ (Term.instantiateLevels us t) := fun h =>
    ⟨sig, tel, (h.levelsAt scope).weaken (by simp) (Nat.le_refl _)⟩
  exact ⟨⟨sig, tel, ⟨List.mem_map.2 ⟨d, member, rfl⟩, scope⟩⟩, instantiated entry.1,
    fun a eq => instantiated (entry.2 a eq)⟩

theorem In.here (wf : WellFormed typing Sg U Γ) (member : e ∈ Γ) :
    In Sg U Γ (.free e.name) ∧ In Sg U Γ e.type ∧ ∀ a, e.value = some a → In Sg U Γ a := by
  have sig := wf_sig wf member
  have tel := wf_good wf
  exact ⟨⟨sig, tel, List.mem_map.2 ⟨e, member, rfl⟩⟩, ⟨sig, tel, (tel.entry member).1⟩,
    fun a eq => ⟨sig, tel, (tel.entry member).2 a eq⟩⟩

theorem In.grow (h : In Sg U Γ t) (wf : WellFormed typing Sg U Γ') (sub : Γ.Sublist Γ') :
    In Sg U Γ' t :=
  ⟨h.sig, wf_good wf, h.term.weaken (fun _ member => (sub.map Entry.name).subset member) (Nat.le_refl _)⟩

theorem In.enlarge (h : In S U Γ t) (sig : SigGood [] Sg) (sub : S.Sublist Sg) : In Sg U Γ t :=
  have hc : ∀ c ∈ consts S, c ∈ consts Sg := fun _ member => (sub.map Declaration.name).subset member
  ⟨sig, h.tel.constants hc, h.term.constants hc⟩

/-- The parts of a telescope Γ, x : A, Δ. -/
theorem parts (h : Good cs U [] (Γ.bind x A ++ Δ)) :
    Good cs U [] Γ ∧ EntryOk cs U Γ.names ⟨x, A, none, none⟩ ∧ Good cs U (Γ.names ++ [x]) Δ := by
  have both := good_append.1 h
  have front := last_ok (d := ⟨x, A, none, none⟩) both.1
  have rest := both.2
  rw [List.nil_append, bind_names] at rest
  exact ⟨front.1, front.2, rest⟩

theorem middle_names : ∀ y ∈ Telescope.names (Γ.bind x A ++ Δ), y ≠ x → y ∈ Γ.names ++ Δ.names := by
  intro y member ne
  rw [names_append, bind_names] at member
  rcases List.mem_append.1 member with member | member
  · exact List.mem_append_left _ (not_last y member ne)
  · exact List.mem_append_right _ member

theorem subst_names : Telescope.names (Telescope.subst x a Δ) = Δ.names := by
  simp [Telescope.names, Telescope.subst, Function.comp_def]

theorem In.substitute (h : In Sg U (Γ.bind x A ++ Δ) t) (ha : In Sg U Γ a) :
    In Sg U (Γ ++ Telescope.subst x a Δ) (Term.subst x a t) := by
  obtain ⟨tel, ok, rest⟩ := parts h.tel
  refine ⟨h.sig, good_append.2 ⟨tel, rest.subst (by simp) ha.term (without_last ok.fresh)⟩, ?_⟩
  rw [names_append, subst_names]
  exact h.term.subst (ha.term.weaken (fun _ p => List.mem_append_left _ p) (Nat.le_refl _)) middle_names

theorem In.strengthen (h : In Sg U (Γ.bind x A ++ Δ) t) (absent : ¬ t.occurs x)
    (rest' : ∀ d ∈ Δ, ¬ Telescope.mentions d x) : In Sg U (Γ ++ Δ) t := by
  obtain ⟨tel, ok, rest⟩ := parts h.tel
  refine ⟨h.sig, good_append.2 ⟨tel, rest.strengthen (by simp) (without_last ok.fresh) rest'⟩, ?_⟩
  rw [names_append]
  exact h.term.drop middle_names absent

theorem In.bound (hA : In Sg U Γ A) (fresh : Γ.fresh x) (h : Sc (consts Sg) U Γ.names 1 B) :
    In Sg U (Γ.bind x A) (Term.openAt (.free x) 0 B) := by
  refine ⟨hA.sig, snoc hA.tel ⟨fresh, hA.term, (by intro a eq; cases eq), fun ne => absurd rfl ne⟩, ?_⟩
  rw [bind_names]
  exact Sc.openAt (a := .free x) (List.mem_append_right _ (List.mem_singleton.2 rfl))
    (h.weaken (fun _ p => List.mem_append_left _ p) (Nat.le_refl _))

theorem In.defined (hA : In Sg U Γ A) (ha : In Sg U Γ a) (fresh : Γ.fresh x)
    (h : Sc (consts Sg) U Γ.names 1 B) : In Sg U (Γ.define x A a) (Term.openAt (.free x) 0 B) := by
  refine ⟨hA.sig, snoc hA.tel ⟨fresh, hA.term, (by intro b eq; cases eq; exact ha.term), fun _ => rfl⟩, ?_⟩
  rw [define_names]
  exact Sc.openAt (a := .free x) (List.mem_append_right _ (List.mem_singleton.2 rfl))
    (h.weaken (fun _ p => List.mem_append_left _ p) (Nat.le_refl _))

theorem In.under_bind (h : In Sg U (Γ.bind x A) t) :
    In Sg U Γ A ∧ Sc (consts Sg) U Γ.names 1 (Term.close x 0 t) := by
  obtain ⟨tel, ok⟩ := last_ok h.tel
  have term := h.term
  rw [bind_names] at term
  exact ⟨⟨h.sig, tel, ok.type⟩, term.bindLast⟩

theorem In.under_define (h : In Sg U (Γ.define x A a) t) :
    In Sg U Γ A ∧ In Sg U Γ a ∧ Sc (consts Sg) U Γ.names 1 (Term.close x 0 t) := by
  obtain ⟨tel, ok⟩ := last_ok h.tel
  have term := h.term
  rw [define_names] at term
  exact ⟨⟨h.sig, tel, ok.type⟩, ⟨h.sig, tel, ok.value a rfl⟩, term.bindLast⟩

theorem generation {as : List Term} {head : Term} (known : GenerationHeadType Sg U Γ head T)
    (typed : typing Sg U Γ (Term.apps head as) R) (i : Nat) (hi : i < as.length) (A B : Term)
    (at_i : productPrefix T (as.take i) = some (.pi A B)) : typing Sg U Γ as[i] A := by
  obtain ⟨sig, tel, term⟩ := typed.1
  have args := (apps_scoped term).2
  have headType : Sc (consts Sg) U Γ.names 0 T := by
    rcases known with ⟨c, us, _, d, member, _, arity, scope, rfl⟩ | ⟨e, member, _, rfl, _⟩
    · exact (declared_in sig tel member arity scope).2.1.term
    · exact (tel.entry member).1
  have product := prefix_scoped headType (fun a member => args a (List.mem_of_mem_take member)) at_i
  exact ⟨⟨sig, tel, args _ (List.getElem_mem hi)⟩, ⟨sig, tel, product.1⟩⟩

/-- X4. A subsequence that contains its own dependencies is well formed. -/
theorem subsignature (sig : SigWellFormed typing Sg) (sub : S.Sublist Sg) (closed : ClosedIn Sg S) :
    SigWellFormed typing S := by
  refine good_sig (SigGood.sublist (final := consts S) sub (sig_good sig) (by simp) (by simp)
    (by simp) fun d member => ?_)
  have here : Closure Sg (SigContains S) d.name := Closure.seed ⟨d, member, rfl⟩
  exact ⟨fun c o => contains_iff.1 ((closed c).1 (Closure.type here (sub.subset member) rfl o)),
    fun a value c o => contains_iff.1 ((closed c).1 (Closure.value here (sub.subset member) rfl value o))⟩

/-! ## The setup -/

/-- The rule and host constants, each after the constants its type mentions. -/
def order : List Builtin := [.note, .suffices, .exists, .not, .false, .eq, .choose, .take, .refl]

/-- The named identity eliminator of CasesRepresentation has one minor, P,
with no binders of its own. Record that arity for the written arm. -/
def elim : Eliminator :=
  { CasesRepresentation.namedDeclaration with binderCounts := [0], caseCount := rfl }

def elimDecl : Declaration :=
  { name := elim.name, universeParams := 0, type := elim.binders.pi elim.codomain, unit := elim.name }

def signature : Signature := elimDecl :: order.map Builtin.declaration

local instance decideLevel (U : Nat) : (l : Level) → Decidable (l.wf U)
  | .zero => .isTrue trivial
  | .param i => inferInstanceAs (Decidable (i < U))
  | .succ u => decideLevel U u
  | .max u v => @instDecidableAnd _ _ (decideLevel U u) (decideLevel U v)
  | .imax u v => @instDecidableAnd _ _ (decideLevel U u) (decideLevel U v)

local instance decideScope (cs : List Name) (U : Nat) (ns : List Name) :
    (n : Nat) → (t : Term) → Decidable (Sc cs U ns n t)
  | n, .bound i => inferInstanceAs (Decidable (i < n))
  | _, .free x => inferInstanceAs (Decidable (x ∈ ns))
  | _, .const c us => inferInstanceAs (Decidable (c ∈ cs ∧ ∀ l ∈ us, l.wf U))
  | _, .sort u => decideLevel U u
  | n, .app f a => @instDecidableAnd _ _ (decideScope cs U ns n f) (decideScope cs U ns n a)
  | n, .pi A B => @instDecidableAnd _ _ (decideScope cs U ns n A) (decideScope cs U ns (n + 1) B)
  | n, .lam A b => @instDecidableAnd _ _ (decideScope cs U ns n A) (decideScope cs U ns (n + 1) b)
  | n, .letE A a b => @instDecidableAnd _ _ (decideScope cs U ns n A)
      (@instDecidableAnd _ _ (decideScope cs U ns n a) (decideScope cs U ns (n + 1) b))

theorem builtin_ok (cs : List Name) (b : Builtin) (fresh : b.name ∉ cs)
    (type : Sc cs (if b.polymorphic then 1 else 0) [] 0 (b.type (.param 0))) :
    DeclOk cs b.declaration := ⟨fresh, type, by intro a eq; cases eq⟩

theorem signature_good : SigGood [] signature :=
  ⟨⟨by decide +kernel, by decide +kernel, by intro a eq; cases eq⟩,
    builtin_ok _ .note (by decide +kernel) (by decide +kernel),
    builtin_ok _ .suffices (by decide +kernel) (by decide +kernel),
    builtin_ok _ .exists (by decide +kernel) (by decide +kernel),
    builtin_ok _ .not (by decide +kernel) (by decide +kernel),
    builtin_ok _ .false (by decide +kernel) (by decide +kernel),
    builtin_ok _ .eq (by decide +kernel) (by decide +kernel),
    builtin_ok _ .choose (by decide +kernel) (by decide +kernel),
    builtin_ok _ .take (by decide +kernel) (by decide +kernel),
    builtin_ok _ .refl (by decide +kernel) (by decide +kernel), trivial⟩

def F : Term := Builtin.false.term

theorem F_in : In signature 0 [] F := ⟨signature_good, trivial, by decide +kernel⟩

/-- The test reader recognizes just the closed formula False, with or without
an expected type. A reader that always failed would never exercise H6. -/
def readFalse (Sg : Signature) (U : Nat) (_ _ : Unit) (Γ : Telescope)
    (s : String) (expected : Option Term) : Option Term :=
  if Sg = signature ∧ U = 0 ∧ Γ = [] ∧ s = "False" ∧ expected.getD .prop = .prop then
    some F
  else none

theorem read_typed {s : String} {expected : Option Term}
    (read : readFalse Sg U () () Γ s expected = some t) :
    typing Sg U Γ t (expected.getD .prop) := by
  unfold readFalse at read
  split at read
  · next ok =>
    obtain ⟨rfl, rfl, rfl, _, eq⟩ := ok
    rw [eq, ← Option.some.inj read]
    exact ⟨F_in, F_in.prop⟩
  · cases read

def host : Host where
  typing := typing
  equal := typing
  marks_type := marks
  marks_equal := marks
  P0_const := fun sig wf declared => by
    obtain ⟨d, member, rfl, arity, scope, rfl⟩ := declared
    have found := declared_in (sig_good sig) (wf_good wf) member arity scope
    exact ⟨found.1, found.2.1⟩
  P0_var := fun wf member same => by
    subst same
    exact ⟨(In.here wf member).1, (In.here wf member).2.1⟩
  P0_app := fun hf ha => ⟨⟨hf.1.sig, hf.1.tel, ⟨hf.1.term, ha.1.term⟩⟩,
    ⟨hf.1.sig, hf.1.tel, Sc.openAt ha.1.term hf.2.term.2⟩⟩
  P0_lam := fun _ h =>
    have e := h.1.under_bind
    have B := h.2.under_bind
    ⟨⟨e.1.sig, e.1.tel, ⟨e.1.term, e.2⟩⟩, ⟨e.1.sig, e.1.tel, ⟨e.1.term, B.2⟩⟩⟩
  P0_let := fun _ h =>
    have e := h.1.under_define
    have B := h.2.under_define
    ⟨⟨e.1.sig, e.1.tel, ⟨e.1.term, e.2.1.term, e.2.2⟩⟩, ⟨e.1.sig, e.1.tel, ⟨e.1.term, e.2.1.term, B.2.2⟩⟩⟩
  P0_piProp := fun _ hA hB => ⟨⟨hA.1.sig, hA.1.tel, ⟨hA.1.term, hB.1.under_bind.2⟩⟩, hA.1.prop⟩
  H1_free := fun h o => h.1.term.free_mem o
  H1_const := fun h o => contains_iff.2 (h.1.term.const_mem o)
  H1_bound := fun h => ⟨h.1.term.lc, h.2.term.lc⟩
  H1_level := fun h => ⟨h.1.term.levels, h.2.term.levels⟩
  H2_type := fun h wf sub => ⟨h.1.grow wf sub, h.2.grow wf sub⟩
  H2_equal := fun h wf sub => ⟨h.1.grow wf sub, h.2.grow wf sub⟩
  H2_sigType := fun _ sig sub h => ⟨h.1.enlarge (sig_good sig) sub, h.2.enlarge (sig_good sig) sub⟩
  H3_type := fun h ha => ⟨h.1.substitute ha.1, h.2.substitute ha.1⟩
  H3_equal := fun h ha => ⟨h.1.substitute ha.1, h.2.substitute ha.1⟩
  H3_wf := fun wf ha =>
    good_wf ha.1.sig (In.substitute (t := .prop) ⟨ha.1.sig, wf_good wf, trivial⟩ ha.1).tel
  equal_typed := fun h => ⟨.prop, ⟨h.1, h.1.prop⟩, ⟨h.2, h.1.prop⟩⟩
  H4_refl := fun h => ⟨h.1, h.1⟩
  H4_symm := fun h => ⟨h.2, h.1⟩
  H4_trans := fun h h' => ⟨h.1, h'.2⟩
  H4_beta := fun h => ⟨h.1, ⟨h.1.sig, h.1.tel, Sc.openAt h.1.term.2 h.1.term.1.2⟩⟩
  H4_let := fun h => ⟨h.1, ⟨h.1.sig, h.1.tel, Sc.openAt h.1.term.2.1 h.1.term.2.2⟩⟩
  H4_local := fun wf member same value => by
    subst same
    exact ⟨(In.here wf member).1, (In.here wf member).2.2 _ value⟩
  H4_const := fun sig wf member value arity scope =>
    have found := declared_in (sig_good sig) (wf_good wf) member arity.symm scope
    ⟨found.1, found.2.2 _ value⟩
  H4_congr := fun h eq => ⟨h.1, ⟨h.1.sig, h.1.tel, h.1.term.fill (by
    have term := eq.2.term
    rw [names_append] at term
    exact term)⟩⟩
  H4a := fun h eq => ⟨h.1, eq.2⟩
  H4b := fun h eq => ⟨eq.2, h.2⟩
  whnf := fun _ _ t => t
  H5 := fun h => ⟨h.1, h.1⟩
  ReaderState := Unit
  OpenNames := Unit
  read := readFalse
  H6_expected := fun h => read_typed h
  H6_infer := fun h => ⟨.prop, read_typed h⟩
  statedTree := fun _ _ _ _ => True
  X1 := fun h => ⟨good_wf h.1.sig h.1.tel, 0, h.2, h.1.prop⟩
  X2_pi := fun h fresh _ _ =>
    have A := (⟨h.1.sig, h.1.tel, h.1.term.1⟩ : In _ _ _ _)
    have B := A.bound fresh h.1.term.2
    ⟨⟨0, A, A.prop⟩, ⟨0, B, B.prop⟩, fun _ => ⟨B, B.prop⟩⟩
  X2_let := fun h fresh _ =>
    have A := (⟨h.1.sig, h.1.tel, h.1.term.1⟩ : In _ _ _ _)
    have a := (⟨h.1.sig, h.1.tel, h.1.term.2.1⟩ : In _ _ _ _)
    have B := A.defined a fresh h.1.term.2.2
    ⟨⟨a, A⟩, ⟨B, B.prop⟩⟩
  X2_spine := fun known _ typed => generation known typed
  X3_type := fun h e B rest => ⟨h.1.strengthen e rest, h.2.strengthen B rest⟩
  X4 := subsignature
  X5 := fun h _ eq => ⟨⟨h.1.sig, h.1.tel, Sc.openAt eq.2.term h.1.term.2.2⟩,
    ⟨h.1.sig, h.1.tel, Sc.openAt eq.1.term h.1.term.2.2⟩⟩

def language : Language host where
  reader := ()
  names := ()
  raw := fun _ _ _ => True
  binderVisibility := fun _ _ => []
  units := []
  eliminators := [elim]
  core := consts signature
  closerTheory := fun _ => some []
  equations := fun _ => []

/-- The hypotheses of T1⁺ and T2 hold for this host, language and signature. -/
theorem setup (U : Nat) : Setup host language signature U where
  wellFormed := good_sig signature_good
  closed := sig_closed signature_good
  ruleConstants := fun b u inScope => by
    obtain ⟨d, member, rest⟩ := Builtin.declared_instances b u inScope
    obtain ⟨b', _, rfl⟩ := List.mem_map.1 member
    exact ⟨b'.declaration, List.mem_cons_of_mem _ (List.mem_map.2 ⟨b', by cases b' <;> decide, rfl⟩), rest⟩
  theories := by
    intro κ Θ eq
    have : Θ = [] := (Option.some.inj (show some ([] : List Name) = some Θ from eq)).symm
    simp [this]
  coreSubset := fun _ member => contains_iff.2 member

end Arta.ScopeModel
