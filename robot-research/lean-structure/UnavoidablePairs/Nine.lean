import UnavoidablePairs.Main
import UnavoidablePairs.Ends9
import UnavoidablePairs.Trees9a
import UnavoidablePairs.Trees9b

/-! # Main theorems: nine outsiders (049zf, section 6) -/

open Classical TriangleRules EightOutsiders

namespace UnavoidablePairs

variable {V : Type} {G : SimpleGraph V} {Q : Set V}

lemma mem9 : ∀ i, i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8] ↔ i < 9 := by intro i; simp; omega

/-! ### Fewer than two triangles -/

/-- If every outsider is matched, their number is even. -/
lemma matched_even [Fintype ↥Qᶜ] (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (hm : ∀ u, ∃ w, mrel G Q u w) : 2 ∣ Fintype.card ↥Qᶜ := by
  choose f hf using hm
  have hff : ∀ u, f (f u) = u := fun u => mrel_fun h4 h1 (hf (f u)) (mrel_symm (hf u))
  let σ : Equiv.Perm ↥Qᶜ := ⟨f, f, hff, hff⟩
  have h2 : σ ^ 2 ^ 1 = 1 := by
    ext u
    simp [pow_two, σ, hff]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := (f : Function.End ↥Qᶜ)) (by
    funext u
    exact hff u)
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun u => oadj.ne (hf u).1 (show f u = u from u.2).symm⟩
  exact (Nat.modEq_zero_iff_dvd).1 (this.trans (by rw [show Fintype.card _ = 0 from h0]))

/-- One triangle `a b c` and no other: one of four case trees, by the number of matched vertices of the triangle. -/
theorem one_nine [Fintype ↥Qᶜ] (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (hP : Peeled G Q) (hc : Fintype.card ↥Qᶜ = 9) {a b c : ↥Qᶜ} (t : Tri G Q a b c)
    (ht : ∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c) : Out G Q 9 (goal9 [0, 1, 2, 3, 4, 5, 6, 7, 8]) := by
  -- everything off the triangle is matched
  have cov : ∀ u, u ≠ a → u ≠ b → u ≠ c → ∃ w, mrel G Q u w := by
    intro u ua ub uc
    obtain ⟨p, q, hp, hq, pq⟩ := hP.triangle u u.2
    by_cases qp : p ∈ Q <;> by_cases qq : q ∈ Q
    · exact absurd (h1 u u.2 p qp q qq hp hq) pq.ne
    · exact ⟨⟨q, qq⟩, hq, p, qp, hp, pq.symm⟩
    · exact ⟨⟨p, qp⟩, hp, q, qq, hq, pq⟩
    · rcases ht u ⟨p, qp⟩ ⟨q, qq⟩ ⟨hp, hq, pq⟩ with h | h | h <;> tauto
  -- mates of the triangle are off the triangle
  have off : ∀ {a b c m}, Tri G Q a b c → mrel G Q a m → m ≠ a ∧ m ≠ b ∧ m ≠ c := by
    intro a b c m t h
    refine ⟨(oadj.ne h.1).symm, ?_, ?_⟩
    · rintro rfl; exact mrel_no h4 h t.2.1 t.2.2
    · rintro rfl; exact mrel_no h4 h t.1 t.2.2.symm
  have inj : ∀ {u v m}, mrel G Q u m → mrel G Q v m → u = v := fun h h' => mrel_fun h4 h1 (mrel_symm h) (mrel_symm h')
  -- the strict table, for any numbering that starts with a permutation of the triangle
  have strict : ∀ {a b c : ↥Qᶜ}, (∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c) → ∀ e : ↥Qᶜ → ℕ, Function.Injective e → e a = 0 → e b = 1 → e c = 2 →
      ∀ u v w, Tri G Q u v w → bit 12885229574 (e u) (e v) = true := by
    intro a b c ht e he e0 e1 e2 u v w t
    rcases ht u v w t with rfl | rfl | rfl <;> rcases ht v w _ t.rot with rfl | rfl | rfl <;>
      first | exact absurd rfl t.1.ne | (simp only [e0, e1, e2]; decide)
  -- `i` is not matched, or all its matched pairs are known
  have known : ∀ {e : ↥Qᶜ → ℕ}, Function.Injective e → ∀ {u w : ↥Qᶜ} {j : ℕ}, mrel G Q u w → push e (mrel G Q) (e u) j → j = e w := by
    rintro e he u w _ h ⟨u', w', hu, rfl, h'⟩
    obtain rfl := he hu
    rw [mrel_fun h4 h1 h h']
  have unknown : ∀ {e : ↥Qᶜ → ℕ}, Function.Injective e → ∀ {u : ↥Qᶜ} {j : ℕ}, (¬∃ w, mrel G Q u w) → push e (mrel G Q) (e u) j → False := by
    rintro e he u _ h ⟨u', w', hu, rfl, h'⟩
    obtain rfl := he hu
    exact h ⟨w', h'⟩
  -- three matched vertices
  have s3 : ∀ {a b c x y z}, Tri G Q a b c → (∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c) → mrel G Q a x → mrel G Q b y → mrel G Q c z →
      Out G Q 9 (goal9 [0, 1, 2, 3, 4, 5, 6, 7, 8]) := by
    intro a b c x y z t ht ax by' cz
    obtain ⟨x1, x2, x3⟩ := off t ax
    obtain ⟨y2, y3, y1⟩ := off t.rot by'
    obtain ⟨z3, z1, z2⟩ := off t.rot.rot cz
    have xy : x ≠ y := by rintro rfl; exact oadj.ne t.1 (inj ax by')
    have xz : x ≠ z := by rintro rfl; exact oadj.ne t.2.1 (inj ax cz)
    have yz : y ≠ z := by rintro rfl; exact oadj.ne t.2.2 (inj by' cz)
    refine out_root h4 h1 hP hc le_rfl mem9 [a, b, c, x, y, z] (by simp [t.1.ne, t.2.1.ne, t.2.2.ne, x1.symm, x2.symm, x3.symm, y1.symm, y2.symm, y3.symm,
      z1.symm, z2.symm, z3.symm, xy, xz, yz]) tree_single3_9 fun e he hlt hel => ?_
    have e0 : e a = 0 := hel 0 (by simp)
    have e1 : e b = 1 := hel 1 (by simp)
    have e2 : e c = 2 := hel 2 (by simp)
    have e3 : e x = 3 := hel 3 (by simp)
    have e4 : e y = 4 := hel 4 (by simp)
    have e5 : e z = 5 := hel 5 (by simp)
    refine ⟨strict ht e he e0 e1 e2, tab_list psymm [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] (by decide) ?_, tab_zero,
      tab_list msymm [(0, 3), (1, 4), (2, 5)] (by decide) ?_, ?_⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨by norm_num, by norm_num, a, b, e0, e1, t.1⟩, ⟨by norm_num, by norm_num, a, c, e0, e2, t.2.1⟩, ⟨by norm_num, by norm_num, b, c, e1, e2, t.2.2⟩,
        ⟨by norm_num, by norm_num, a, x, e0, e3, ax.1⟩, ⟨by norm_num, by norm_num, b, y, e1, e4, by'.1⟩, ⟨by norm_num, by norm_num, c, z, e2, e5, cz.1⟩⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨by norm_num, by norm_num, a, x, e0, e3, ax⟩, ⟨by norm_num, by norm_num, b, y, e1, e4, by'⟩, ⟨by norm_num, by norm_num, c, z, e2, e5, cz⟩⟩
    · intro i j hi hij
      have hi6 : i < 6 := by
        by_contra h
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 63 < 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        cases hi
      interval_cases i
      · rw [← e0] at hij; rw [known he ax hij, e3]; decide
      · rw [← e1] at hij; rw [known he by' hij, e4]; decide
      · rw [← e2] at hij; rw [known he cz hij, e5]; decide
      · rw [← e3] at hij; rw [known he (mrel_symm ax) hij, e0]; decide
      · rw [← e4] at hij; rw [known he (mrel_symm by') hij, e1]; decide
      · rw [← e5] at hij; rw [known he (mrel_symm cz) hij, e2]; decide
  -- two
  have s2 : ∀ {a b c x y}, Tri G Q a b c → (∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c) → mrel G Q a x → mrel G Q b y → (¬∃ z, mrel G Q c z) →
      Out G Q 9 (goal9 [0, 1, 2, 3, 4, 5, 6, 7, 8]) := by
    intro a b c x y t ht ax by' cz
    obtain ⟨x1, x2, x3⟩ := off t ax
    obtain ⟨y2, y3, y1⟩ := off t.rot by'
    have xy : x ≠ y := by rintro rfl; exact oadj.ne t.1 (inj ax by')
    refine out_root h4 h1 hP hc le_rfl mem9 [a, b, c, x, y] (by simp [t.1.ne, t.2.1.ne, t.2.2.ne, x1.symm, x2.symm, x3.symm, y1.symm, y2.symm, y3.symm,
      xy]) tree_single2_9 fun e he hlt hel => ?_
    have e0 : e a = 0 := hel 0 (by simp)
    have e1 : e b = 1 := hel 1 (by simp)
    have e2 : e c = 2 := hel 2 (by simp)
    have e3 : e x = 3 := hel 3 (by simp)
    have e4 : e y = 4 := hel 4 (by simp)
    refine ⟨strict ht e he e0 e1 e2, tab_list psymm [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4)] (by decide) ?_, tab_zero,
      tab_list msymm [(0, 3), (1, 4)] (by decide) ?_, ?_⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨by norm_num, by norm_num, a, b, e0, e1, t.1⟩, ⟨by norm_num, by norm_num, a, c, e0, e2, t.2.1⟩, ⟨by norm_num, by norm_num, b, c, e1, e2, t.2.2⟩,
        ⟨by norm_num, by norm_num, a, x, e0, e3, ax.1⟩, ⟨by norm_num, by norm_num, b, y, e1, e4, by'.1⟩⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨by norm_num, by norm_num, a, x, e0, e3, ax⟩, ⟨by norm_num, by norm_num, b, y, e1, e4, by'⟩⟩
    · intro i j hi hij
      have hi6 : i < 5 := by
        by_contra h
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 31 < 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        cases hi
      interval_cases i
      · rw [← e0] at hij; rw [known he ax hij, e3]; decide
      · rw [← e1] at hij; rw [known he by' hij, e4]; decide
      · rw [← e2] at hij; exact (unknown he cz hij).elim
      · rw [← e3] at hij; rw [known he (mrel_symm ax) hij, e0]; decide
      · rw [← e4] at hij; rw [known he (mrel_symm by') hij, e1]; decide
  -- one
  have s1 : ∀ {a b c x}, Tri G Q a b c → (∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c) → mrel G Q a x → (¬∃ z, mrel G Q b z) → (¬∃ z, mrel G Q c z) →
      Out G Q 9 (goal9 [0, 1, 2, 3, 4, 5, 6, 7, 8]) := by
    intro a b c x t ht ax by' cz
    obtain ⟨x1, x2, x3⟩ := off t ax
    refine out_root h4 h1 hP hc le_rfl mem9 [a, b, c, x] (by simp [t.1.ne, t.2.1.ne, t.2.2.ne, x1.symm, x2.symm, x3.symm]) tree_single1_9 fun e he hlt hel => ?_
    have e0 : e a = 0 := hel 0 (by simp)
    have e1 : e b = 1 := hel 1 (by simp)
    have e2 : e c = 2 := hel 2 (by simp)
    have e3 : e x = 3 := hel 3 (by simp)
    refine ⟨strict ht e he e0 e1 e2, tab_list psymm [(0, 1), (0, 2), (1, 2), (0, 3)] (by decide) ?_, tab_zero,
      tab_list msymm [(0, 3)] (by decide) ?_, ?_⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨by norm_num, by norm_num, a, b, e0, e1, t.1⟩, ⟨by norm_num, by norm_num, a, c, e0, e2, t.2.1⟩, ⟨by norm_num, by norm_num, b, c, e1, e2, t.2.2⟩,
        ⟨by norm_num, by norm_num, a, x, e0, e3, ax.1⟩⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨by norm_num, by norm_num, a, x, e0, e3, ax⟩
    · intro i j hi hij
      have hi6 : i < 4 := by
        by_contra h
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        cases hi
      interval_cases i
      · rw [← e0] at hij; rw [known he ax hij, e3]; decide
      · rw [← e1] at hij; exact (unknown he by' hij).elim
      · rw [← e2] at hij; exact (unknown he cz hij).elim
      · rw [← e3] at hij; rw [known he (mrel_symm ax) hij, e0]; decide
  have p2 : ∀ {a b c : ↥Qᶜ}, (∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c) → ∀ u v w, Tri G Q u v w → u = b ∨ u = c ∨ u = a :=
    fun ht u v w t => by have := ht u v w t; tauto
  have p3 : ∀ {a b c : ↥Qᶜ}, (∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c) → ∀ u v w, Tri G Q u v w → u = b ∨ u = a ∨ u = c :=
    fun ht u v w t => by have := ht u v w t; tauto
  by_cases ma : ∃ x, mrel G Q a x <;> by_cases mb : ∃ x, mrel G Q b x <;> by_cases mc : ∃ x, mrel G Q c x
  · obtain ⟨x, hx⟩ := ma; obtain ⟨y, hy⟩ := mb; obtain ⟨z, hz⟩ := mc
    exact s3 t ht hx hy hz
  · obtain ⟨x, hx⟩ := ma; obtain ⟨y, hy⟩ := mb
    exact s2 t ht hx hy mc
  · obtain ⟨x, hx⟩ := ma; obtain ⟨z, hz⟩ := mc
    exact s2 t.rot.rot (p2 (p2 ht)) hz hx mb
  · obtain ⟨x, hx⟩ := ma
    exact s1 t ht hx mb mc
  · obtain ⟨y, hy⟩ := mb; obtain ⟨z, hz⟩ := mc
    exact s2 t.rot (p2 ht) hy hz ma
  · obtain ⟨y, hy⟩ := mb
    exact s1 t.rot (p2 ht) hy mc ma
  · obtain ⟨z, hz⟩ := mc
    exact s1 t.rot.rot (p2 (p2 ht)) hz ma mb
  · -- no matched vertex on the triangle: some matched pair off it
    obtain ⟨x, hx⟩ : ∃ x, x ∉ ({a, b, c} : Finset ↥Qᶜ) := by
      by_contra h
      push Not at h
      have h' : (Finset.univ : Finset ↥Qᶜ).card ≤ ({a, b, c} : Finset ↥Qᶜ).card := Finset.card_le_card fun x _ => h x
      rw [Finset.card_univ, hc] at h'
      exact absurd (h'.trans Finset.card_le_three) (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨y, xy⟩ := cov x hx.1 hx.2.1 hx.2.2
    have ya : y ≠ a := by rintro rfl; exact ma ⟨x, mrel_symm xy⟩
    have yb : y ≠ b := by rintro rfl; exact mb ⟨x, mrel_symm xy⟩
    have yc : y ≠ c := by rintro rfl; exact mc ⟨x, mrel_symm xy⟩
    refine out_root h4 h1 hP hc le_rfl mem9 [a, b, c, x, y] (by simp [t.1.ne, t.2.1.ne, t.2.2.ne, Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2, ya.symm, yb.symm,
      yc.symm, oadj.ne xy.1]) tree_single0_9 fun e he hlt hel => ?_
    have e0 : e a = 0 := hel 0 (by simp)
    have e1 : e b = 1 := hel 1 (by simp)
    have e2 : e c = 2 := hel 2 (by simp)
    have e3 : e x = 3 := hel 3 (by simp)
    have e4 : e y = 4 := hel 4 (by simp)
    refine ⟨strict ht e he e0 e1 e2, tab_list psymm [(0, 1), (0, 2), (1, 2), (3, 4)] (by decide) ?_, tab_zero,
      tab_list msymm [(3, 4)] (by decide) ?_, ?_⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨by norm_num, by norm_num, a, b, e0, e1, t.1⟩, ⟨by norm_num, by norm_num, a, c, e0, e2, t.2.1⟩, ⟨by norm_num, by norm_num, b, c, e1, e2, t.2.2⟩,
        ⟨by norm_num, by norm_num, x, y, e3, e4, xy.1⟩⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨by norm_num, by norm_num, x, y, e3, e4, xy⟩
    · intro i j hi hij
      have hi6 : i < 5 := by
        by_contra h
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 31 < 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        cases hi
      interval_cases i
      · rw [← e0] at hij; exact (unknown he ma hij).elim
      · rw [← e1] at hij; exact (unknown he mb hij).elim
      · rw [← e2] at hij; exact (unknown he mc hij).elim
      · rw [← e3] at hij; rw [known he xy hij, e4]; decide
      · rw [← e4] at hij; rw [known he (mrel_symm xy) hij, e3]; decide

/-- Nine peeled outsiders: some case tree applies. -/
theorem out_nine [Fintype ↥Qᶜ] (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (hP : Peeled G Q) (hc : Fintype.card ↥Qᶜ = 9) :
    Out G Q 9 (goal9 [0, 1, 2, 3, 4, 5, 6, 7, 8]) := by
  by_cases h0 : ∃ a b c, Tri G Q a b c
  · obtain ⟨a, b, c, t⟩ := h0
    by_cases h : ∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c
    · exact one_nine h4 h1 hP hc t h
    · push Not at h
      obtain ⟨u, v, w, t', h⟩ := h
      exact two_triangles h4 h1 hP hc le_rfl mem9 tree_disjoint9 tree_joined9 (fun _ => tree_star9) (fun _ => tree_path9) (fun _ => tree_split9) (fun _ => tree_three9)
        t t' fun h' => h'.1.elim h.1 fun h' => h'.elim h.2.1 h.2.2
  · push Not at h0
    have := matched_even h4 h1 fun u => by
      obtain ⟨p, q, hp, hq, pq⟩ := hP.triangle u u.2
      by_cases qp : p ∈ Q <;> by_cases qq : q ∈ Q
      · exact absurd (h1 u u.2 p qp q qq hp hq) pq.ne
      · exact ⟨⟨q, qq⟩, hq, p, qp, hp, pq.symm⟩
      · exact ⟨⟨p, qp⟩, hp, q, qq, hq, pq⟩
      · exact absurd ⟨hp, hq, pq⟩ (h0 u ⟨p, qp⟩ ⟨q, qq⟩)
    rw [hc] at this
    exact absurd this (by norm_num)

/-! ### Peeling at nine -/

/-- If `s` omissions suffice up to `n` outsiders, then `n + 1` outsiders are peeled, or `s` omissions suffice for them too. -/
theorem peeled_or_of {n s : ℕ} (hmain : ∀ (W : Type) (G' : SimpleGraph W) (Q' : Set W), NoFourCycle G' → OneNeighbour G' Q' → Q'ᶜ.encard ≤ n → Suffice G' Q' s)
    (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (h9 : Qᶜ.encard ≤ (n + 1 : ℕ)) : Peeled G Q ∨ Suffice G Q s := by
  obtain ⟨W, hQ, hP, hW⟩ := peeling V G Q (Set.finite_of_encard_le_coe h9)
  by_cases hu : W = Set.univ
  · left
    have hm : ∀ v, v ∈ W := fun v => hu ▸ Set.mem_univ v
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨a, b, c, ab, ac, bc, h⟩ := hP.degree ⟨v, hm v⟩ hv
      exact ⟨a, b, c, fun h => ab (Subtype.ext h), fun h => ac (Subtype.ext h), fun h => bc (Subtype.ext h), h⟩
    · obtain ⟨a, b, h⟩ := hP.triangle ⟨v, hm v⟩ hv
      exact ⟨a, b, h⟩
  · right
    obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem W).1 hu
    set Q' : Set W := {v | (v : V) ∈ Q} with hQ'
    have c8 : Q'ᶜ.encard ≤ n := by
      have h' : (insert v (Subtype.val '' Q'ᶜ)).encard ≤ Qᶜ.encard := by
        apply Set.encard_le_encard
        rintro w (rfl | ⟨w, hw, rfl⟩)
        · exact fun h => hv (hQ h)
        · exact hw
      rw [Set.encard_insert_of_notMem (by rintro ⟨w, _, rfl⟩; exact hv w.2), Subtype.val_injective.encard_image] at h'
      have h'' : Q'ᶜ.encard + 1 ≤ (n : ℕ∞) + 1 := (h'.trans h9).trans (by rw [Nat.cast_add, Nat.cast_one])
      exact (ENat.add_le_add_iff_right (by simp)).1 h''
    obtain ⟨S, hS, hc, hE⟩ := hmain W (G.induce W) Q'
      (fun a b c d ac bd => h4 a b c d (fun h => ac (Subtype.ext h)) (fun h => bd (Subtype.ext h)))
      (fun u hu a ha b hb ua ub => Subtype.ext (h1 u hu a ha b hb ua ub)) c8
    refine ⟨Subtype.val '' S, by rintro _ ⟨w, hw, rfl⟩; exact hS hw, by rw [Subtype.val_injective.encard_image]; exact hc, fun c hcol hd => ?_⟩
    have hcW : c ⊆ W := hcol.subset.trans hQ
    obtain ⟨d, hd1, hd2⟩ := hE {v | (v : V) ∈ c} ((colouring_induce hQ hcW).2 hcol)
      (Set.disjoint_left.2 fun w hw hwS => Set.disjoint_left.1 hd hw ⟨w, hwS, rfl⟩)
    have hd3 : IsColouring G W (Subtype.val '' d) := by
      refine (colouring_induce le_rfl (by rintro _ ⟨w, _, rfl⟩; exact w.2)).1 ?_
      have e1 : {v : W | (v : V) ∈ W} = Set.univ := by ext w; simp
      have e2 : {v : W | (v : V) ∈ Subtype.val '' d} = d := by ext w; simp
      rw [e1, e2]; exact hd1
    obtain ⟨d', h5, h6⟩ := hW _ hd3
    refine ⟨d', h5, ?_⟩
    ext w
    constructor
    · rintro ⟨h7, h8⟩
      have : w ∈ d' ∩ W := ⟨h7, hQ h8⟩
      rw [h6] at this
      obtain ⟨w', hw', rfl⟩ := this
      have : w' ∈ d ∩ Q' := ⟨hw', h8⟩
      rw [hd2] at this
      exact this
    · intro h
      have : (⟨w, hcW h⟩ : W) ∈ {v : W | (v : V) ∈ c} := h
      rw [← hd2] at this
      have h' : w ∈ (Subtype.val '' d : Set V) := ⟨_, this.1, rfl⟩
      rw [← h6] at h'
      exact ⟨h'.1, hcol.subset h⟩

/-- At most nine outsiders: peeled, or two omissions suffice. -/
theorem peeled_or (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (h9 : Qᶜ.encard ≤ 9) : Peeled G Q ∨ Suffice G Q 2 :=
  peeled_or_of (n := 8) (fun W G' Q' a b c => (EightOutsiders.main W G' Q' a b).1 (by exact_mod_cast c)) h4 h1 (by exact_mod_cast h9)

/-- The outsiders with numbers, with all conclusions of the case trees. -/
theorem good_nine (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) {F : Set (Set V)} (hF : Family G Q 2 F) (h9 : Qᶜ.encard = 9) :
    Peeled G Q ∧ ∃ e : ↥Qᶜ → ℕ, Function.Injective e ∧ (∀ u, e u < 9) ∧ (∀ i < 9, ∃ u, e u = i) ∧
      Good9 (push e (oadj G Q)) (push e (mrel G Q)) (spf G Q e) F ∧ ¬Family G Q 3 F := by
  have hP := (peeled_or h4 h1 h9.le).resolve_right fun h => no_suffice hF h
  refine ⟨hP, ?_⟩
  obtain ⟨_, hc⟩ := fintype_of (n := 9) (by exact_mod_cast h9)
  obtain ⟨e, he, hlt, hs, T0, A, N, M, SL, H, hS, hg⟩ := out_nine h4 h1 hP hc
  have hf := fam_of_family h4 h1 hF he hlt
  exact ⟨e, he, hlt, hs, goal9_sound H mem9 hS hf (by decide) hg, fun h3 => goal9_three H mem9 hS hf (fam_of_family h4 h1 h3 he hlt) hg⟩

theorem nine_outsiders : NineTheorem := by
  intro V G Q h4 h1 h9
  by_contra hn
  -- then the colourings of `Q` that do not extend omit any three vertices
  have hF : Family G Q 3 {c | IsColouring G Q c ∧ ¬∃ d, IsColouring G Set.univ d ∧ d ∩ Q = c} := by
    refine ⟨fun c hc => hc.1, fun X hX hc => ?_, fun c hc => hc.2⟩
    by_contra h
    exact hn ⟨X, hX, hc, fun c hcol hd => by_contra fun he => h ⟨c, ⟨hcol, he⟩, hd⟩⟩
  have hF2 := hF.mono (by norm_num : 2 ≤ 3)
  have h9' : Qᶜ.encard = 9 := by
    refine le_antisymm h9 (le_of_not_gt fun h => ?_)
    have : Qᶜ.encard ≤ 8 := by
      have h' : Qᶜ.encard < (8 : ℕ∞) + 1 := by norm_num; exact h
      exact (ENat.lt_add_one_iff (by simp)).1 h'
    exact no_suffice hF2 ((EightOutsiders.main V G Q h4 h1).1 this)
  obtain ⟨_, _, _, _, _, _, h⟩ := good_nine h4 h1 hF2 h9'
  exact h hF

theorem nine_family : NineFamilyTheorem := by
  intro V G Q F h4 h1 hF h9
  obtain ⟨hP, e, he, hlt, hs, hg, _⟩ := good_nine h4 h1 hF h9
  choose g hge using fun i : Fin 9 => hs i i.2
  have ge : ∀ u : ↥Qᶜ, g ⟨e u, hlt u⟩ = u := fun u => he (hge _)
  -- the triangles
  have tri : ∃ L : List (ℕ × ℕ × ℕ), (outsideTriangles G Q).encard = L.length ∧ (L.length = 3 ∨ L.length = 4) ∧
      (L.length = 3 → ∀ i < 9, ∀ j < 9, i ≠ j → ¬push e (mrel G Q) i j → Df (spf G Q e) i j) := by
    obtain ⟨L, hn, hL, h34, h3⟩ := hg.tri
    refine ⟨L, ?_, h34, h3⟩
    let g' : ℕ → V := fun i => if h : i < 9 then (g ⟨i, h⟩ : V) else g 0
    have g'e : ∀ u : ↥Qᶜ, g' (e u) = u := fun u => by simp only [g', hlt u, dite_true, ge]
    let T : ℕ × ℕ × ℕ → Finset V := fun t => {g' t.1, g' t.2.1, g' t.2.2}
    have im : outsideTriangles G Q = T '' {t | t ∈ L} := by
      ext S
      constructor
      · rintro ⟨hS, hSQ⟩
        obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := SimpleGraph.is3Clique_iff.1 hS
        have key : ∀ u v w : ↥Qᶜ, Tri G Q u v w → e u < e v → e v < e w → ({(u : V), (v : V), (w : V)} : Finset V) ∈ T '' {t | t ∈ L} := fun u v w t h1 h2 =>
          ⟨(e u, e v, e w), (hL _).2 ⟨h1, h2, (push_iff he).2 t.1, (push_iff he).2 t.2.1, (push_iff he).2 t.2.2⟩, by simp only [T, g'e]⟩
        have same : ∀ {S S' : Finset V}, S ∈ T '' {t | t ∈ L} → (∀ z, z ∈ S' ↔ z ∈ S) → S' ∈ T '' {t | t ∈ L} := fun h h' => by rwa [Finset.ext h']
        have key2 : ∀ u v w : ↥Qᶜ, Tri G Q u v w → ({(u : V), (v : V), (w : V)} : Finset V) ∈ T '' {t | t ∈ L} := by
          intro u v w t
          have n1 : e u ≠ e v := fun h => t.1.ne (he h)
          have n2 : e u ≠ e w := fun h => t.2.1.ne (he h)
          have n3 : e v ≠ e w := fun h => t.2.2.ne (he h)
          rcases lt_or_gt_of_ne n1 with a | a <;> rcases lt_or_gt_of_ne n2 with b | b <;> rcases lt_or_gt_of_ne n3 with c | c
          · exact key u v w t a c
          · exact same (key u w v t.rot.rot.swap b c) fun z => by simp only [Finset.mem_insert, Finset.mem_singleton]; exact rs
          · omega
          · exact same (key w u v t.rot.rot b a) fun z => by simp only [Finset.mem_insert, Finset.mem_singleton]; exact rr.symm
          · exact same (key v u w t.swap a b) fun z => by simp only [Finset.mem_insert, Finset.mem_singleton]; exact ss
          · omega
          · exact same (key v w u t.rot c b) fun z => by simp only [Finset.mem_insert, Finset.mem_singleton]; exact rr
          · exact same (key w v u t.rot.swap c a) fun z => by simp only [Finset.mem_insert, Finset.mem_singleton]; exact rv
        exact key2 ⟨u, hSQ u (by simp)⟩ ⟨v, hSQ v (by simp)⟩ ⟨w, hSQ w (by simp)⟩ ⟨uv, uw, vw⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨_, _, ⟨u, v, h1, h2, uv⟩, ⟨u', w, h1', h3, uw⟩, ⟨v', w', h2', h3', vw⟩⟩ := (hL t).1 ht
        obtain rfl := he (h1.trans h1'.symm)
        obtain rfl := he (h2.trans h2'.symm)
        obtain rfl := he (h3.trans h3'.symm)
        simp only [T, ← h1, ← h2, ← h3, g'e]
        refine ⟨SimpleGraph.is3Clique_iff.2 ⟨u, v, w, uv, uw, vw, rfl⟩, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact notq _
    have inj : Set.InjOn T {t | t ∈ L} := by
      rintro ⟨i, j, k⟩ ht ⟨i', j', k'⟩ ht' hT
      obtain ⟨a1, a2, a3, a4, -⟩ := (hL _).1 ht
      obtain ⟨b1, b2, b3, b4, -⟩ := (hL _).1 ht'
      have lt : ∀ {i j}, push e (oadj G Q) i j → i < 9 ∧ j < 9 := by rintro _ _ ⟨u, v, rfl, rfl, _⟩; exact ⟨hlt u, hlt v⟩
      have g'inj : ∀ i < 9, ∀ j < 9, g' i = g' j → i = j := by
        intro i hi j hj h
        obtain ⟨u, rfl⟩ := hs i hi
        obtain ⟨v, rfl⟩ := hs j hj
        rw [g'e, g'e] at h
        rw [Subtype.ext h]
      have l1 := lt a3; have l2 := lt a4; have l3 := lt b3; have l4 := lt b4
      dsimp only at a1 a2 b1 b2 l1 l2 l3 l4
      have mem : ∀ z, (z = g' i ∨ z = g' j ∨ z = g' k) ↔ (z = g' i' ∨ z = g' j' ∨ z = g' k') := fun z => by
        have := Finset.ext_iff.1 hT z
        simpa only [T, Finset.mem_insert, Finset.mem_singleton] using this
      have tt : ∀ m < 9, (m = i ∨ m = j ∨ m = k) → m = i' ∨ m = j' ∨ m = k' := by
        intro m hm h
        have := (mem (g' m)).1 (by rcases h with rfl | rfl | rfl <;> simp)
        exact this.imp (g'inj m hm _ l3.1) fun h => h.imp (g'inj m hm _ l3.2) (g'inj m hm _ l4.2)
      have c1 := tt i l1.1 (.inl rfl)
      have c2 := tt j l1.2 (.inr (.inl rfl))
      have c3 := tt k l2.2 (.inr (.inr rfl))
      have : i = i' ∧ j = j' ∧ k = k' := by omega
      obtain ⟨rfl, rfl, rfl⟩ := this
      rfl
    rw [im, inj.encard_image, ← List.toFinset_card_of_nodup hn, ← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext t; simp
  obtain ⟨L, hLc, h34, h3⟩ := tri
  refine ⟨hP, fun v hv => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, c, hc, hqc⟩ := hg.support _ (hlt ⟨v, hv⟩)
    obtain ⟨a, b⟩ := (spf_iff h1 he).1 hq
    exact ⟨q, a, b, c, hc, hqc⟩
  · obtain ⟨L6, a, b, c⟩ := hg.six
    have hq : ∀ i, ∃ q, i < 9 → spf G Q e i = some q := fun i => by
      by_cases hi : i < 9
      · obtain ⟨q, hq, _⟩ := hg.support i hi
        exact ⟨q, fun _ => hq⟩
      · exact ⟨g 0, fun h => absurd h hi⟩
    choose f hf using hq
    have hn : (L6.map f).Nodup := List.pairwise_map.2 (c.imp_of_mem fun {i j} hi hj h => h _ _ (hf i (b i hi)) (hf j (b j hj)))
    have := le_encard (S := {q | q ∈ Q ∧ ∃ v ∉ Q, G.Adj v q}) hn (by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
      obtain ⟨u, hu⟩ := hs i (b i hi)
      have h := hf i (b i hi)
      rw [← hu] at h
      obtain ⟨a, b⟩ := (spf_iff h1 he).1 h
      rw [← hu]
      exact ⟨a, u, u.2, b⟩)
    rw [List.length_map, a] at this
    exact_mod_cast this
  · rw [hLc]
    exact h34.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl
  · rintro u w q ⟨qu, qw, hq, uw, uq, wq⟩
    obtain ⟨_, _, _, ⟨a, b, rfl, rfl, ab⟩, ⟨a', c, ha, rfl, ac⟩, ⟨b', c', hb, hc, bc⟩, h⟩ :=
      hg.touch (e ⟨u, qu⟩) (e ⟨w, qw⟩) ((push_iff he).2 ⟨uw, q, hq, uq, wq⟩)
    obtain rfl := he ha; obtain rfl := he hb; obtain rfl := he hc
    refine ⟨{(a' : V), (b' : V), (c' : V)}, ⟨SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ab, ac, bc, rfl⟩, ?_⟩, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact notq _
    · exact h.imp (fun h => by rw [he h]; simp) fun h => by rw [he h]; simp
  · intro h u hu w hw ne q hq uq wq
    rw [hLc] at h
    have h : L.length = 3 := by exact_mod_cast h
    by_contra hno
    exact h3 h _ (hlt ⟨u, hu⟩) _ (hlt ⟨w, hw⟩) (fun h => ne (congrArg Subtype.val (he h)))
      (fun h => hno ((push_iff he).1 h).1) q q ((spf_iff h1 he).2 ⟨hq, uq⟩) ((spf_iff h1 he).2 ⟨hq, wq⟩) rfl

theorem nine_fields : NineFieldTheorem := by
  intro V x Q F K hx hQ hF h9 hK v
  have h4 := noFourCycle_rays hx
  have h1 := oneNeighbour_closed hQ
  obtain ⟨hP, hsup, _, _, htouch, _⟩ := nine_family V _ Q F h4 h1 hF h9
  set H := (orthGraph x).induce Qᶜ with hH
  -- the component contains a triangle
  have ht : ∃ a b c : ↥Qᶜ, H.Reachable v a ∧ Tri (orthGraph x) Q a b c := by
    have on : ∀ (t : Finset V) (a : ↥Qᶜ), t ∈ outsideTriangles (orthGraph x) Q → (a : V) ∈ t → ∃ b c : ↥Qᶜ, Tri (orthGraph x) Q a b c := by
      rintro t a ⟨h3, hQ⟩ ha
      obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 h3
      have t : Tri (orthGraph x) Q ⟨p, hQ p (by simp)⟩ ⟨q, hQ q (by simp)⟩ ⟨r, hQ r (by simp)⟩ := ⟨pq, pr, qr⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h | h
      · rw [show a = ⟨p, hQ p (by simp)⟩ from Subtype.ext h]; exact ⟨_, _, t⟩
      · rw [show a = ⟨q, hQ q (by simp)⟩ from Subtype.ext h]; exact ⟨_, _, t.rot⟩
      · rw [show a = ⟨r, hQ r (by simp)⟩ from Subtype.ext h]; exact ⟨_, _, t.rot.rot⟩
    obtain ⟨p, q, hp, hq, pq⟩ := hP.triangle v v.2
    have mate : ∀ p q : V, (orthGraph x).Adj v p → (orthGraph x).Adj v q → (orthGraph x).Adj p q → p ∈ Q → q ∉ Q →
        ∃ a b c : ↥Qᶜ, H.Reachable v a ∧ Tri (orthGraph x) Q a b c := by
      intro p q hp hq pq qp qq
      obtain ⟨t, ht, h | h⟩ := htouch v q p ⟨v.2, qq, qp, hq, hp, pq.symm⟩
      · obtain ⟨b, c, h'⟩ := on t v ht h
        exact ⟨v, b, c, SimpleGraph.Reachable.refl _, h'⟩
      · obtain ⟨b, c, h'⟩ := on t ⟨q, qq⟩ ht h
        exact ⟨⟨q, qq⟩, b, c, SimpleGraph.Adj.reachable (show H.Adj v ⟨q, qq⟩ from hq), h'⟩
    by_cases qp : p ∈ Q <;> by_cases qq : q ∈ Q
    · exact absurd (h1 v v.2 p qp q qq hp hq) pq.ne
    · exact mate p q hp hq pq qp qq
    · exact mate q p hq hp pq.symm qq qp
    · exact ⟨v, ⟨p, qp⟩, ⟨q, qq⟩, SimpleGraph.Reachable.refl _, hp, hq, pq⟩
  obtain ⟨a, b, c, va, t⟩ := ht
  obtain ⟨p, hp, ap, _⟩ := hsup a a.2
  obtain ⟨q, hq, bq, _⟩ := hsup b b.2
  obtain ⟨r, hr, cr, _⟩ := hsup c c.2
  have out : ∀ {p : V} (w : ↥Qᶜ), p ∈ Q → p ≠ w := fun w hp h => w.2 (h ▸ hp)
  obtain ⟨K₁, h01, oa, _, _⟩ := triangle_over hx t.1 t.2.1 t.2.2 ap bq cr (out c hp) (out a hq) (out c hq) (out a hr) (out b hr) (hK p hp) (hK q hq) (hK r hr)
  refine ⟨K₁, h01, fun w vw => ?_⟩
  have aw : H.Reachable a w := va.symm.trans vw
  obtain ⟨walk⟩ := aw
  clear va vw t ap bq cr
  induction walk with
  | nil => exact oa
  | @cons a m w h _ ih =>
    apply ih
    obtain ⟨p, hp, mp, _⟩ := hsup m m.2
    exact vertex_over hx (SimpleGraph.Adj.symm h) mp (out a hp).symm oa ((hK p hp).mono h01.le)

end UnavoidablePairs
