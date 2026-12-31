import FiveMoreRays.Reduce

/-! # Four or five rays left (051h, section 2) -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FiveMoreRays

variable {Y : Type} {y : Y → E} {S M T : Set Y} {m : ℕ} {u : Y}

/-- The table of the right angles between listed rays. -/
noncomputable def tb (y : Y → E) {n : ℕ} (e : Fin n → Y) (p q : Fin n) : Bool := by classical exact decide (Orth y (e p) (e q))

lemma tb_true {n : ℕ} {e : Fin n → Y} {p q : Fin n} : tb y e p q = true ↔ Orth y (e p) (e q) := by simp [tb]
lemma tb_false {n : ℕ} {e : Fin n → Y} {p q : Fin n} : tb y e p q = false ↔ ¬Orth y (e p) (e q) := by simp [tb]
lemma tb_comm {n : ℕ} (e : Fin n → Y) (p q : Fin n) : tb y e p q = tb y e q p := by
  rw [Bool.eq_iff_iff, tb_true, tb_true]; exact ⟨osy, osy⟩
lemma tb_self (hy : IsRays y) {n : ℕ} (e : Fin n → Y) (p : Fin n) : tb y e p p = false :=
  tb_false.2 fun h => one' hy h rfl

lemma tb_ring (hy : IsRays y) {n : ℕ} {e : Fin n → Y} (he : Function.Injective e) {p q r s : Fin n} (h1 : p ≠ r) (h2 : q ≠ s) :
    ring4 (tb y e) p q r s = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [ring4, Bool.and_eq_true, tb_true] at h
  exact nr hy (he.ne h1) (he.ne h2) h.1.1.1 h.1.1.2 h.1.2 h.2

lemma two_of {n : ℕ} {A : Fin n → Fin n → Bool} {p q r : Fin n} (h : q ≠ r) (h1 : A p q = true) (h2 : A p r = true) :
    two' A p = true := by
  have : ((List.finRange n).map fun q => (A p q).toNat).sum = ∑ q, (A p q).toNat := (Fin.sum_univ_def _).symm
  simp only [two', this, decide_eq_true_eq]
  calc 2 = ∑ x ∈ ({q, r} : Finset (Fin n)), (A p x).toNat := by rw [Finset.sum_pair h, h1, h2]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma exists_list {n : ℕ} (h : (M \ T).ncard = n) (hn : n ≠ 0) : ∃ e : Fin n → Y, Function.Injective e ∧ Set.range e = M \ T := by
  have hf : (M \ T).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have := hf.fintype
  have hc : Fintype.card ↥(M \ T) = n := by rw [← h, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let f := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (f i).1, fun i j hij => f.injective (Subtype.ext hij), ?_⟩
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact (f i).2
  · intro hx; exact ⟨f.symm ⟨x, hx⟩, by simp⟩

/-- A list composed with one of the listed orders. -/
lemma reorder {n : ℕ} [NeZero n] {e : Fin n → Y} (he : Function.Injective e) (hr : Set.range e = M \ T) {p : List (Fin n)}
    (hp : ∀ i j : Fin n, p.getD i 0 = p.getD j 0 → i = j) :
    Function.Injective (fun i : Fin n => e (p.getD i 0)) ∧ Set.range (fun i : Fin n => e (p.getD i 0)) = M \ T := by
  have h1 : Function.Injective fun i : Fin n => p.getD i 0 := fun i j h => hp i j h
  refine ⟨he.comp h1, ?_⟩
  rw [← hr]
  exact (Finite.surjective_of_injective h1).range_comp e

section
variable (hL : Least y S M m u) (hy : IsRays y) (hST : S ⊆ T) (hTM : T ⊆ M)
  (hno : ∀ r ∈ M \ T, ¬Constructible y T r)
include hL hy hST hno

lemma Least.two' {n : ℕ} {e : Fin n → Y} (hr : Set.range e = M \ T) {p : Fin n} (hp : e p ≠ u) :
    FiveMoreRays.two' (tb y e) p = true := by
  obtain ⟨a, ha, b, hb, ab, o1, o2⟩ := hL.two hy hST hno (x := e p) (by rw [← hr]; exact ⟨p, rfl⟩) hp
  rw [← hr] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact two_of (fun h => ab (congrArg e h)) (tb_true.2 o1) (tb_true.2 o2)

/-- Every ray outside `T` has a right angle to another one, and the base goes on in `T` or outside. -/
lemma Least.base' {x : Y} (hx : x ∈ M \ T) :
    ∃ a ∈ M \ T, ∃ b ∈ M, Orth y x a ∧ Orth y x b ∧ Orth y a b := by
  obtain ⟨a, ha, b, hb, o1, o2, o3⟩ := hL.base ⟨hx.1, fun h => hx.2 (hST h)⟩
  by_cases aT : a ∈ T
  · have bT : b ∉ T := fun h => one' hy o3 (tn hno hx aT h o1 o2)
    exact ⟨b, ⟨hb, bT⟩, a, ha, o2, o1, osy o3⟩
  · exact ⟨a, ⟨ha, aT⟩, b, hb, o1, o2, o3⟩

/-- The normal form for four rays. -/
lemma Least.normal4 (h4 : (M \ T).ncard = 4) : ∃ w : Fin 4 → Y, Function.Injective w ∧ Set.range w = M \ T ∧ w 3 = u ∧
    Orth y (w 0) (w 1) ∧ Orth y (w 0) (w 2) ∧ Orth y (w 1) (w 2) ∧ Orth y (w 2) (w 3) ∧ ¬Orth y (w 0) (w 3) ∧
    ¬Orth y (w 1) (w 3) := by
  obtain ⟨e, he, hr⟩ := exists_list h4 (by norm_num)
  have ht : tb y e = tab4 (tb y e 0 1) (tb y e 0 2) (tb y e 0 3) (tb y e 1 2) (tb y e 1 3) (tb y e 2 3) := by
    funext p q
    fin_cases p <;> fin_cases q <;> first | rfl | exact tb_self hy e _ | exact tb_comm e _ _
  obtain ⟨v, hv⟩ : ∃ v : Fin 4, ∀ p, p ≠ v → e p ≠ u := by
    by_cases h : ∃ v, e v = u
    · obtain ⟨v, rfl⟩ := h
      exact ⟨v, fun p hp h => hp (he h)⟩
    · push Not at h
      exact ⟨0, fun p _ => h p⟩
  have hd : ∀ v, (List.finRange 4).any (tb y e v) = true := by
    intro v
    obtain ⟨a, ha, -, -, o, -, -⟩ := hL.base' hy hST hno (x := e v) (by rw [← hr]; exact ⟨v, rfl⟩)
    rw [← hr] at ha
    obtain ⟨i, rfl⟩ := ha
    exact List.any_eq_true.2 ⟨i, List.mem_finRange i, tb_true.2 o⟩
  have step : ∀ v, (∀ p, p ≠ v → e p ≠ u) → ∃ p ∈ orders4, pic4 (tb y e) v (fun i => p.getD i 0) = true := by
    intro v hv
    have := pictures4 (tb y e 0 1) (tb y e 0 2) (tb y e 0 3) (tb y e 1 2) (tb y e 1 3) (tb y e 2 3) v
    rw [← ht] at this
    refine this ?_
    rw [tb_ring hy he (by decide) (by decide), tb_ring hy he (by decide) (by decide), tb_ring hy he (by decide) (by decide), hd,
      decide_eq_true rfl, Bool.and_true]
    simp only [Bool.not_false, Bool.true_and, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro p _
    by_cases h : p = v
    · exact Or.inl h
    · exact Or.inr (hL.two' hy hST hno hr (hv p h))
  obtain ⟨p, hp, h⟩ := step v hv
  obtain ⟨i1, i2⟩ := reorder he hr (orders4_inj p hp)
  simp only [pic4, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, tb_true, tb_false] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨_, i1, i2, ?_, h1, h2, h3, h4, h5, h6⟩
  by_contra hu
  -- otherwise the end of the path has two neighbours
  obtain ⟨a, ha, b, hb, ab, o1, o2⟩ := hL.two hy hST hno (x := e (p.getD (3 : Fin 4) 0)) (by rw [← hr]; exact ⟨_, rfl⟩) hu
  rw [← i2] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have only : ∀ i : Fin 4, Orth y (e (p.getD (3 : Fin 4) 0)) (e (p.getD i 0)) → i = 2 := by
    intro i o
    fin_cases i
    · exact absurd (osy o) h5
    · exact absurd (osy o) h6
    · rfl
    · exact absurd rfl (one' hy o)
  exact ab (by rw [only i o1, only j o2])

/-- The normal forms for five rays. -/
lemma Least.normal5 (h5 : (M \ T).ncard = 5) : ∃ w : Fin 5 → Y, Function.Injective w ∧ Set.range w = M \ T ∧
    ((w 4 = u ∧ Orth y (w 0) (w 1) ∧ Orth y (w 0) (w 2) ∧ Orth y (w 1) (w 2) ∧ Orth y (w 2) (w 3) ∧ Orth y (w 3) (w 4) ∧
        ¬Orth y (w 0) (w 3) ∧ ¬Orth y (w 0) (w 4) ∧ ¬Orth y (w 1) (w 3) ∧ ¬Orth y (w 1) (w 4) ∧ ¬Orth y (w 2) (w 4)) ∨
      (Orth y (w 0) (w 1) ∧ Orth y (w 0) (w 2) ∧ Orth y (w 1) (w 2) ∧ Orth y (w 0) (w 3) ∧ Orth y (w 0) (w 4) ∧
        Orth y (w 3) (w 4) ∧ ¬Orth y (w 1) (w 3) ∧ ¬Orth y (w 1) (w 4) ∧ ¬Orth y (w 2) (w 3) ∧ ¬Orth y (w 2) (w 4)) ∨
      (Orth y (w 0) (w 1) ∧ Orth y (w 1) (w 2) ∧ Orth y (w 2) (w 3) ∧ Orth y (w 3) (w 4) ∧ Orth y (w 4) (w 0) ∧
        ¬Orth y (w 0) (w 2) ∧ ¬Orth y (w 0) (w 3) ∧ ¬Orth y (w 1) (w 3) ∧ ¬Orth y (w 1) (w 4) ∧ ¬Orth y (w 2) (w 4))) := by
  obtain ⟨e, he, hr⟩ := exists_list h5 (by norm_num)
  have ht : tb y e = tab (tb y e 0 1) (tb y e 0 2) (tb y e 0 3) (tb y e 0 4) (tb y e 1 2) (tb y e 1 3) (tb y e 1 4)
      (tb y e 2 3) (tb y e 2 4) (tb y e 3 4) := by
    funext p q
    fin_cases p <;> fin_cases q <;> first | rfl | exact tb_self hy e _ | exact tb_comm e _ _
  obtain ⟨v, hv⟩ : ∃ v : Fin 5, ∀ p, p ≠ v → e p ≠ u := by
    by_cases h : ∃ v, e v = u
    · obtain ⟨v, rfl⟩ := h
      exact ⟨v, fun p hp h => hp (he h)⟩
    · push Not at h
      exact ⟨0, fun p _ => h p⟩
  have step : ∃ p ∈ orders, ∃ k, pic5 (tb y e) v (fun i => p.getD i 0) k = true := by
    have := pictures (tb y e 0 1) (tb y e 0 2) (tb y e 0 3) (tb y e 0 4) (tb y e 1 2) (tb y e 1 3) (tb y e 1 4)
      (tb y e 2 3) (tb y e 2 4) (tb y e 3 4) v
    rw [← ht] at this
    refine this ?_
    have r : ∀ {p q r s : Fin 5}, p ≠ r → q ≠ s → ring4 (tb y e) p q r s = false := tb_ring hy he
    unfold ok5
    rw [r (by decide) (by decide), r (by decide) (by decide), r (by decide) (by decide), r (by decide) (by decide),
      r (by decide) (by decide), r (by decide) (by decide), r (by decide) (by decide), r (by decide) (by decide),
      r (by decide) (by decide), r (by decide) (by decide), r (by decide) (by decide), r (by decide) (by decide),
      r (by decide) (by decide), r (by decide) (by decide), r (by decide) (by decide)]
    simp only [Bool.not_false, Bool.true_and, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro p _
    by_cases h : p = v
    · exact Or.inl h
    · exact Or.inr (hL.two' hy hST hno hr (hv p h))
  obtain ⟨p, hp, k, h⟩ := step
  obtain ⟨i1, i2⟩ := reorder he hr (orders_inj p hp)
  refine ⟨_, i1, i2, ?_⟩
  fin_cases k
  · simp only [pic5, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, tb_true, tb_false] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    refine Or.inl ⟨?_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    by_contra hu
    obtain ⟨a, ha, b, hb, ab, o1, o2⟩ := hL.two hy hST hno (x := e (p.getD (4 : Fin 5) 0)) (by rw [← hr]; exact ⟨_, rfl⟩) hu
    rw [← i2] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    have only : ∀ i : Fin 5, Orth y (e (p.getD (4 : Fin 5) 0)) (e (p.getD i 0)) → i = 3 := by
      intro i o
      fin_cases i
      · exact absurd (osy o) h7
      · exact absurd (osy o) h9
      · exact absurd (osy o) h10
      · rfl
      · exact absurd rfl (one' hy o)
    exact ab (by rw [only i o1, only j o2])
  · simp only [pic5, Bool.and_eq_true, Bool.not_eq_true', tb_true, tb_false] at h
    exact Or.inr (Or.inl (by tauto))
  · simp only [pic5, Bool.and_eq_true, Bool.not_eq_true', tb_true, tb_false] at h
    exact Or.inr (Or.inr (by tauto))

include hTM

/-- Four rays left: impossible. -/
theorem Least.not_four (h4 : (M \ T).ncard = 4) (hf : EveryZero y T) : False := by
  obtain ⟨w, hi, hr, rfl, o01, o02, o12, o23, n03, n13⟩ := hL.normal4 hy hST hno h4
  have mw : ∀ i, w i ∈ M \ T := fun i => hr ▸ ⟨i, rfl⟩
  -- the base of the last ray
  obtain ⟨a, ha, h, hh, b1, b2, b3⟩ := hL.base' hy hST hno (mw 3)
  have only : ∀ x ∈ M \ T, Orth y (w 3) x → x = w 2 := by
    intro x hx o
    rw [← hr] at hx
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · exact absurd (osy o) n03
    · exact absurd (osy o) n13
    · rfl
    · exact absurd rfl (one' hy o)
  obtain rfl := only a ha b1
  have hT : h ∈ T := by
    by_contra hn
    exact one' hy b3 (only h ⟨hh, hn⟩ b2).symm
  obtain ⟨c, hc, hhc⟩ := hf h hT
  have hd : ∀ t ∈ c, ¬Orth y (w 2) t := fun t ht o => hhc (tn hno (mw 2) (hc.subset ht) hT o b3 ▸ ht)
  have := extendR hy hTM hno hc (I := {w 2}) (by rintro _ rfl; exact mw 2) (by rintro _ rfl; exact hd)
    (by rintro _ rfl _ rfl h; exact absurd rfl h) (by
      intro p hp q hq o
      rw [← hr] at hp hq
      obtain ⟨i, rfl⟩ := hp
      obtain ⟨j, rfl⟩ := hq
      have e := one' hy o
      have tri : (∃ x ∈ M \ T, Orth y x (w 0) ∧ Orth y x (w 1) ∧ x ∈ ({w 2} : Set Y)) := ⟨w 2, mw 2, osy o02, osy o12, rfl⟩
      fin_cases i <;> fin_cases j <;> first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact absurd rfl e
        | exact absurd o n03
        | exact absurd o n13
        | exact absurd (osy o) n03
        | exact absurd (osy o) n13
        | exact Or.inr (Or.inr (Or.inl tri))
        | exact Or.inr (Or.inr (Or.inl (by obtain ⟨x, h1, h2, h3, h4⟩ := tri; exact ⟨x, h1, h3, h2, h4⟩))))
  rcases hL.stuck _ this with h | h
  · exact (mw 3).2 (hc.subset h)
  · exact absurd (hi h) (by decide)

omit hL hy hST hTM hno in
/-- Five rays in a ring cannot be paired off along the ring. -/
lemma odd_ring {a b c d e : Prop} (b0 : a ∨ e) (b1 : a ∨ b) (b2 : b ∨ c) (b3 : c ∨ d) (b4 : d ∨ e) (c0 : a → ¬e) (c1 : a → ¬b)
    (c2 : b → ¬c) (c3 : c → ¬d) (c4 : d → ¬e) : False := by
  by_cases a <;> by_cases b <;> by_cases c <;> simp_all

/-- Five rays left: impossible. -/
theorem Least.not_five (h5 : (M \ T).ncard = 5) (hf : EveryZero y T) (hp : TwoPairs y T) (h3 : 3 ≤ T.ncard) : False := by
  have fresh : ∀ p q : Y, ∃ r ∈ T, r ≠ p ∧ r ≠ q := by
    intro p q
    have h2 : ({p, q} : Set Y).ncard < T.ncard := lt_of_le_of_lt ((Set.ncard_insert_le p {q}).trans (by rw [Set.ncard_singleton])) h3
    obtain ⟨r, hr, hn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard h2 (Set.toFinite _)
    exact ⟨r, hr, fun h => hn (by simp [h]), fun h => hn (by simp [h])⟩
  have colT : ∀ t, (∀ c, IsColouring y T c → t ∉ c → False) → t ∉ T := fun t h ht => by
    obtain ⟨c, hc, h'⟩ := hf t ht; exact h c hc h'
  obtain ⟨w, hi, hr, hform⟩ := hL.normal5 hy hST hno h5
  have mw : ∀ i, w i ∈ M \ T := fun i => hr ▸ ⟨i, rfl⟩
  have hcol : ∀ {c} i, IsColouring y T c → w i ∉ c := fun i hc h => (mw i).2 (hc.subset h)
  rcases hform with ⟨rfl, o01, o02, o12, o23, o34, n03, n04, n13, n14, n24⟩ |
      ⟨o01, o02, o12, o03, o04, o34, n13, n14, n23, n24⟩ | ⟨o01, o12, o23, o34, o40, n02, n03, n13, n14, n24⟩
  · -- a triangle with a path of two more rays
    obtain ⟨a, ha, h, hh, b1, b2, b3⟩ := hL.base' hy hST hno (mw 4)
    have only : ∀ x ∈ M \ T, Orth y (w 4) x → x = w 3 := by
      intro x hx o
      rw [← hr] at hx
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact absurd (osy o) n04
      · exact absurd (osy o) n14
      · exact absurd (osy o) n24
      · rfl
      · exact absurd rfl (one' hy o)
    obtain rfl := only a ha b1
    have hT : h ∈ T := by
      by_contra hn
      exact one' hy b3 (only h ⟨hh, hn⟩ b2).symm
    obtain ⟨c, hc, h0⟩ : ∃ c, IsColouring y T c ∧ ∀ t ∈ c, ¬Orth y (w 0) t := by
      by_cases hh : ∃ t ∈ T, Orth y (w 0) t
      · obtain ⟨t, ht, o⟩ := hh
        obtain ⟨c, hc, htc⟩ := hf t ht
        exact ⟨c, hc, fun s hs os => htc (tn hno (mw 0) (hc.subset hs) ht os o ▸ hs)⟩
      · push Not at hh
        obtain ⟨c, hc, -⟩ := hf h hT
        exact ⟨c, hc, fun s hs => hh s (hc.subset hs)⟩
    have h3T : ∀ t ∈ T, Orth y (w 3) t → t = h := fun t ht o => tn hno (mw 3) ht hT o b3
    have tri : ∃ x ∈ M \ T, Orth y x (w 1) ∧ Orth y x (w 2) ∧ x = w 0 := ⟨w 0, mw 0, o01, o02, rfl⟩
    have no23 : ∀ x ∈ M \ T, ¬(Orth y x (w 2) ∧ Orth y x (w 3)) := by
      rintro x hx ⟨p, q⟩
      rw [← hr] at hx
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact n03 q
      · exact n13 q
      · exact one' hy p rfl
      · exact one' hy q rfl
      · exact n24 (osy p)
    have no34 : ∀ x ∈ M \ T, ¬(Orth y x (w 3) ∧ Orth y x (w 4)) := by
      rintro x hx ⟨p, q⟩
      exact one' hy p (only x hx (osy q))
    by_cases hhc : h ∈ c
    · have := extendR hy hTM hno hc (I := {w 0}) (by rintro _ rfl; exact mw 0) (by rintro _ rfl; exact h0)
        (by rintro _ rfl _ rfl h; exact absurd rfl h) (by
          intro p hp q hq o
          rw [← hr] at hp hq
          obtain ⟨i, rfl⟩ := hp
          obtain ⟨j, rfl⟩ := hq
          have e := one' hy o
          obtain ⟨x, t1, t2, t3, t4⟩ := tri
          have f1 : ∀ t ∈ T, Orth y (w 3) t → t ∈ c := fun t ht o => h3T t ht o ▸ hhc
          fin_cases i <;> fin_cases j <;> first
            | exact Or.inl rfl
            | exact Or.inr (Or.inl rfl)
            | exact absurd rfl e
            | exact absurd o (by assumption)
            | exact absurd (osy o) (by assumption)
            | exact Or.inr (Or.inr (Or.inl ⟨x, t1, t2, t3, t4⟩))
            | exact Or.inr (Or.inr (Or.inl ⟨x, t1, t3, t2, t4⟩))
            | exact Or.inr (Or.inr (Or.inr ⟨no23, fun t ht _ h => f1 t ht h⟩))
            | exact Or.inr (Or.inr (Or.inr ⟨no34, fun t ht h _ => f1 t ht h⟩))
            | exact Or.inr (Or.inr (Or.inr ⟨fun z hz h => no23 z hz h.symm, fun t ht h _ => f1 t ht h⟩))
            | exact Or.inr (Or.inr (Or.inr ⟨fun z hz h => no34 z hz h.symm, fun t ht _ h => f1 t ht h⟩)))
      rcases hL.stuck _ this with h | h
      · exact hcol 4 hc h
      · exact absurd (hi h) (by decide)
    · have := extendR hy hTM hno hc (I := {w 0, w 3}) (by rintro _ (rfl | rfl); exacts [mw 0, mw 3])
        (by
          rintro _ (rfl | rfl) t ht
          · exact h0 t ht
          · exact fun o => hhc (h3T t (hc.subset ht) o ▸ ht))
        (by
          rintro _ (rfl | rfl) _ (rfl | rfl) h
          · exact absurd rfl h
          · exact n03
          · exact fun o => n03 (osy o)
          · exact absurd rfl h) (by
          intro p hp q hq o
          rw [← hr] at hp hq
          obtain ⟨i, rfl⟩ := hp
          obtain ⟨j, rfl⟩ := hq
          have e := one' hy o
          obtain ⟨x, t1, t2, t3, t4⟩ := tri
          have t4 : x ∈ ({w 0, w 3} : Set Y) := Or.inl t4
          fin_cases i <;> fin_cases j <;> first
            | exact Or.inl (Or.inl rfl)
            | exact Or.inr (Or.inl (Or.inl rfl))
            | exact Or.inl (Or.inr rfl)
            | exact Or.inr (Or.inl (Or.inr rfl))
            | exact absurd rfl e
            | exact absurd o (by assumption)
            | exact absurd (osy o) (by assumption)
            | exact Or.inr (Or.inr (Or.inl ⟨x, t1, t2, t3, t4⟩))
            | exact Or.inr (Or.inr (Or.inl ⟨x, t1, t3, t2, t4⟩)))
      rcases hL.stuck _ this with h | h | h
      · exact hcol 4 hc h
      · exact absurd (hi h) (by decide)
      · exact absurd (hi h) (by decide)
  · -- two triangles with the centre `w 0`
    have dis : ∀ x ∈ M \ T, ∀ z ∈ M \ T, ∀ v ∈ M \ T, x ≠ z → Orth y z v → Orth y v x → ∀ s ∈ T, Orth y x s → ¬Orth y z s := by
      intro x hx z hz v hv e1 a1 a2 s hs o1 o2
      exact nr hy (a := x) (b := s) (c := z) (d := v) e1 (fun h => hv.2 (h ▸ hs)) o1 (osy o2) a1 a2
    -- the neighbours in `T` of the two leaves of a triangle, off `h`
    have pairT : ∀ x ∈ M \ T, ∀ z ∈ M \ T, x ≠ z → Orth y (w 0) x → Orth y (w 0) z → ∀ h, ¬Orth y x h → ¬Orth y z h →
        ∃ a ∈ T, ∃ a' ∈ T, a ≠ a' ∧ h ≠ a ∧ h ≠ a' ∧ (∀ t ∈ T, Orth y x t → t = a) ∧ (∀ t ∈ T, Orth y z t → t = a') := by
      intro x hx z hz e1 a1 a2 h hxh hzh
      by_cases p : ∃ s ∈ T, Orth y x s
      · obtain ⟨s, hs, os⟩ := p
        have sh : h ≠ s := fun e => hxh (e ▸ os)
        by_cases q : ∃ s ∈ T, Orth y z s
        · obtain ⟨r, hr', or'⟩ := q
          exact ⟨s, hs, r, hr', fun e => dis x hx z hz _ (mw 0) e1 (osy a2) a1 s hs os (e ▸ or'), sh, fun e => hzh (e ▸ or'),
            fun t ht o => tn hno hx ht hs o os, fun t ht o => tn hno hz ht hr' o or'⟩
        · push Not at q
          obtain ⟨r, hr', r1, r2⟩ := fresh h s
          exact ⟨s, hs, r, hr', r2.symm, sh, r1.symm, fun t ht o => tn hno hx ht hs o os, fun t ht o => absurd o (q t ht)⟩
      · push Not at p
        by_cases q : ∃ s ∈ T, Orth y z s
        · obtain ⟨r, hr', or'⟩ := q
          obtain ⟨s, hs, s1, s2⟩ := fresh h r
          exact ⟨s, hs, r, hr', s2, s1.symm, fun e => hzh (e ▸ or'), fun t ht o => absurd o (p t ht),
            fun t ht o => tn hno hz ht hr' o or'⟩
        · push Not at q
          obtain ⟨s, hs, s1, -⟩ := fresh h h
          obtain ⟨r, hr', r1, r2⟩ := fresh h s
          exact ⟨s, hs, r, hr', r2.symm, s1.symm, r1.symm, fun t ht o => absurd o (p t ht), fun t ht o => absurd o (q t ht)⟩
    have n12 := hi.ne (show (1 : Fin 5) ≠ 2 by decide)
    have n34 := hi.ne (show (3 : Fin 5) ≠ 4 by decide)
    -- the centre can be 1
    have centre : ∀ c, IsColouring y T c → (∀ t ∈ c, ¬Orth y (w 0) t) → u ∈ c ∪ {w 0} := by
      intro c hc h0
      refine hL.stuck _ (extendR hy hTM hno hc (I := {w 0}) (by rintro _ rfl; exact mw 0) (by rintro _ rfl; exact h0)
        (by rintro _ rfl _ rfl h; exact absurd rfl h) ?_)
      intro p hp q hq o
      have cen : ∀ i : Fin 5, i ≠ 0 → Orth y (w 0) (w i) := by
        intro i hi0
        fin_cases i
        · exact absurd rfl hi0
        · exact o01
        · exact o02
        · exact o03
        · exact o04
      rw [← hr] at hp hq
      obtain ⟨i, rfl⟩ := hp
      obtain ⟨j, rfl⟩ := hq
      by_cases i0 : i = 0
      · exact Or.inl (by rw [i0]; rfl)
      by_cases j0 : j = 0
      · exact Or.inr (Or.inl (by rw [j0]; rfl))
      exact Or.inr (Or.inr (Or.inl ⟨w 0, mw 0, cen i i0, cen j j0, rfl⟩))
    -- one leaf of each triangle can be 1
    have leaves : ∀ i j : Fin 5, i = 1 ∨ i = 2 → j = 3 ∨ j = 4 → ∀ c, IsColouring y T c → (∀ t ∈ c, ¬Orth y (w i) t) →
        (∀ t ∈ c, ¬Orth y (w j) t) → u ∈ c ∪ {w i, w j} := by
      intro i j hi' hj' c hc h1 h2
      have nij : ¬Orth y (w i) (w j) := by rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> assumption
      refine hL.stuck _ (extendR hy hTM hno hc (I := {w i, w j}) (by rintro _ (rfl | rfl); exacts [mw i, mw j])
        (by rintro _ (rfl | rfl); exacts [h1, h2]) (by
          rintro _ (rfl | rfl) _ (rfl | rfl) h
          · exact absurd rfl h
          · exact nij
          · exact fun o => nij (osy o)
          · exact absurd rfl h) ?_)
      intro p hp q hq o
      rw [← hr] at hp hq
      obtain ⟨k, rfl⟩ := hp
      obtain ⟨l, rfl⟩ := hq
      have e := one' hy o
      have L : w i ∈ ({w i, w j} : Set Y) := Or.inl rfl
      have R : w j ∈ ({w i, w j} : Set Y) := Or.inr rfl
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> fin_cases k <;> fin_cases l <;> first
        | exact absurd rfl e
        | exact absurd o (by assumption)
        | exact absurd (osy o) (by assumption)
        | exact Or.inl L
        | exact Or.inl R
        | exact Or.inr (Or.inl L)
        | exact Or.inr (Or.inl R)
        | exact Or.inr (Or.inr (Or.inl ⟨_, mw _, by first | assumption | exact osy (by assumption),
            by first | assumption | exact osy (by assumption), L⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨_, mw _, by first | assumption | exact osy (by assumption),
            by first | assumption | exact osy (by assumption), R⟩))
    have zero : ∀ {c} {x a : Y}, IsColouring y T c → (∀ t ∈ T, Orth y x t → t = a) → a ∉ c → ∀ t ∈ c, ¬Orth y x t :=
      fun hc h ha t ht o => ha (h t (hc.subset ht) o ▸ ht)
    -- two leaves for a colouring that has a 0 in both pairs
    have pick : ∀ {c} {a a' b b' : Y}, IsColouring y T c → (∀ t ∈ T, Orth y (w 1) t → t = a) → (∀ t ∈ T, Orth y (w 2) t → t = a') →
        (∀ t ∈ T, Orth y (w 3) t → t = b) → (∀ t ∈ T, Orth y (w 4) t → t = b') → (a ∉ c ∨ a' ∉ c) → (b ∉ c ∨ b' ∉ c) →
        ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧ u ∈ c ∪ {w i, w j} := by
      intro c a a' b b' hc q1 q2 q3 q4 h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ⟨1, 3, by decide, by decide, leaves 1 3 (Or.inl rfl) (Or.inl rfl) c hc (zero hc q1 h1) (zero hc q3 h2)⟩
      · exact ⟨1, 4, by decide, by decide, leaves 1 4 (Or.inl rfl) (Or.inr rfl) c hc (zero hc q1 h1) (zero hc q4 h2)⟩
      · exact ⟨2, 3, by decide, by decide, leaves 2 3 (Or.inr rfl) (Or.inl rfl) c hc (zero hc q2 h1) (zero hc q3 h2)⟩
      · exact ⟨2, 4, by decide, by decide, leaves 2 4 (Or.inr rfl) (Or.inr rfl) c hc (zero hc q2 h1) (zero hc q4 h2)⟩
    by_cases uT : u ∈ T
    · have une : ∀ i, u ≠ w i := fun i h => (mw i).2 (h ▸ uT)
      by_cases hh : ∃ h ∈ T, Orth y (w 0) h
      · obtain ⟨h, hh, o⟩ := hh
        have off : ∀ i : Fin 5, i ≠ 0 → ∀ v, v ≠ 0 → Orth y (w v) (w i) → Orth y (w 0) (w v) → ¬Orth y (w i) h := by
          intro i hi0 v hv0 h1 h2 h3
          exact nr hy (a := w 0) (b := h) (c := w i) (d := w v) (hi.ne (Ne.symm hi0)) (fun e => (mw v).2 (e ▸ hh)) o (osy h3)
            (osy h1) (osy h2)
        obtain ⟨a, ha, a', ha', e1, e2, e3, q1, q2⟩ := pairT _ (mw 1) _ (mw 2) n12 o01 o02 h
          (off 1 (by decide) 2 (by decide) (osy o12) o02) (off 2 (by decide) 1 (by decide) o12 o01)
        obtain ⟨b, hb, b', hb', f1, f2, f3, q3, q4⟩ := pairT _ (mw 3) _ (mw 4) n34 o03 o04 h
          (off 3 (by decide) 4 (by decide) (osy o34) o04) (off 4 (by decide) 3 (by decide) o34 o03)
        obtain ⟨c, hc, huc, h'⟩ := hp.prescribed u uT h hh a ha a' ha' b hb b' hb' e1 f1 e2 e3 f2 f3
        rcases h' with h' | ⟨h1, h2⟩
        · rcases centre c hc fun t ht o' => h' (tn hno (mw 0) (hc.subset ht) hh o' o ▸ ht) with h | h
          exacts [huc h, une 0 h]
        · obtain ⟨i, j, -, -, h⟩ := pick hc q1 q2 q3 q4 h1 h2
          rcases h with h | h | h
          exacts [huc h, une i h, une j h]
      · push Not at hh
        obtain ⟨c, hc, huc⟩ := hf u uT
        rcases centre c hc fun t ht => hh t (hc.subset ht) with h | h
        exacts [huc h, une 0 h]
    · by_cases u0 : u = w 0
      · subst u0
        have self : ∀ i : Fin 5, ¬Orth y (w i) (w i) := fun i h => one' hy h rfl
        obtain ⟨a, ha, a', ha', e1, -, -, q1, q2⟩ := pairT _ (mw 1) _ (mw 2) n12 o01 o02 (w 3) n13 n23
        obtain ⟨b, hb, b', hb', f1, -, -, q3, q4⟩ := pairT _ (mw 3) _ (mw 4) n34 o03 o04 (w 1) (fun h => n13 (osy h))
          (fun h => n14 (osy h))
        obtain ⟨c, hc, h1, h2⟩ := hp.both a ha a' ha' b hb b' hb' e1 f1
        obtain ⟨i, j, i0, j0, h⟩ := pick hc q1 q2 q3 q4 h1 h2
        rcases h with h | h | h
        · exact hcol 0 hc h
        · exact i0 (hi h).symm
        · exact j0 (hi h).symm
      · obtain ⟨c, hc, h0⟩ : ∃ c, IsColouring y T c ∧ ∀ t ∈ c, ¬Orth y (w 0) t := by
          by_cases hh : ∃ t ∈ T, Orth y (w 0) t
          · obtain ⟨t, ht, o⟩ := hh
            obtain ⟨c, hc, htc⟩ := hf t ht
            exact ⟨c, hc, fun s hs os => htc (tn hno (mw 0) (hc.subset hs) ht os o ▸ hs)⟩
          · push Not at hh
            obtain ⟨h, hT, -⟩ := fresh (w 0) (w 0)
            obtain ⟨c, hc, -⟩ := hf h hT
            exact ⟨c, hc, fun s hs => hh s (hc.subset hs)⟩
        rcases centre c hc h0 with h | h
        exacts [uT (hc.subset h), u0 h]
  · -- a ring of five: the bases would pair off five rays
    have B : ∀ i : Fin 5, ∃ j, Orth y (w i) (w j) ∧ ∃ h ∈ T, Orth y (w i) h ∧ Orth y (w j) h := by
      intro i
      obtain ⟨a, ha, h, hh, b1, b2, b3⟩ := hL.base' hy hST hno (mw i)
      rw [← hr] at ha
      obtain ⟨j, rfl⟩ := ha
      refine ⟨j, b1, h, ?_, b2, b3⟩
      by_contra hn
      have : h ∈ M \ T := ⟨hh, hn⟩
      rw [← hr] at this
      obtain ⟨k, rfl⟩ := this
      have e1 := one' hy b1
      have e2 := one' hy b2
      have e3 := one' hy b3
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl e1
        | exact absurd b1 (by assumption)
        | exact absurd (osy b1) (by assumption)
        | (fin_cases k <;> first
            | exact absurd rfl e2
            | exact absurd rfl e3
            | exact absurd b2 (by assumption)
            | exact absurd (osy b2) (by assumption)
            | exact absurd b3 (by assumption)
            | exact absurd (osy b3) (by assumption))
    let Q : Fin 5 → Fin 5 → Prop := fun i j => ∃ h ∈ T, Orth y (w i) h ∧ Orth y (w j) h
    have Qs : ∀ i j, Q i j → Q j i := fun i j ⟨h, a, b, c⟩ => ⟨h, a, c, b⟩
    have Q2 : ∀ i j k, Orth y (w i) (w j) → Orth y (w i) (w k) → j ≠ k → Q i j → ¬Q i k := by
      rintro i j k a1 a2 jk ⟨h, hh, b1, b2⟩ ⟨h', hh', b3, b4⟩
      obtain rfl := tn hno (mw i) hh hh' b1 b3
      exact nr hy (a := w j) (b := h) (c := w k) (d := w i) (hi.ne jk) (fun e => (mw i).2 (e ▸ hh)) b2 (osy b4) (osy a2) a1
    have B' : ∀ i j k : Fin 5, (∀ l, Orth y (w i) (w l) → l = j ∨ l = k) → Q i j ∨ Q i k := by
      intro i j k h
      obtain ⟨l, o, q⟩ := B i
      rcases h l o with rfl | rfl
      exacts [Or.inl q, Or.inr q]
    have b0 := B' 0 1 4 (by intro l o; fin_cases l <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl (one' hy o) | exact absurd o (by assumption) | exact absurd (osy o) (by assumption))
    have b1 := B' 1 0 2 (by intro l o; fin_cases l <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl (one' hy o) | exact absurd o (by assumption) | exact absurd (osy o) (by assumption))
    have b2 := B' 2 1 3 (by intro l o; fin_cases l <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl (one' hy o) | exact absurd o (by assumption) | exact absurd (osy o) (by assumption))
    have b3 := B' 3 2 4 (by intro l o; fin_cases l <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl (one' hy o) | exact absurd o (by assumption) | exact absurd (osy o) (by assumption))
    have b4 := B' 4 3 0 (by intro l o; fin_cases l <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl (one' hy o) | exact absurd o (by assumption) | exact absurd (osy o) (by assumption))
    have c0 := Q2 0 1 4 o01 (osy o40) (by decide)
    have c1 := Q2 1 0 2 (osy o01) o12 (by decide)
    have c2 := Q2 2 1 3 (osy o12) o23 (by decide)
    have c3 := Q2 3 2 4 (osy o23) o34 (by decide)
    have c4 := Q2 4 3 0 (osy o34) o40 (by decide)
    have sw : ∀ i j, Q i j ↔ Q j i := fun i j => ⟨Qs i j, Qs j i⟩
    rw [sw 1 0] at b1 c1; rw [sw 2 1] at b2 c2; rw [sw 3 2] at b3 c3; rw [sw 4 3] at b4 c4; rw [sw 0 4] at b0 c0
    exact odd_ring b0 b1 b2 b3 b4 c0 c1 c2 c3 c4

end

end FiveMoreRays
