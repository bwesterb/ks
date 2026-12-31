import ExceptionalProducts.Basic
/-!
# Section 3: at minimum cardinality the homogeneous system has only the zero solution

No limits are needed: the "limit of `x v` for `t → ∞`" is the vector `top b x H v`, which keeps the coordinates of `x v` with the largest
weight and puts 0 elsewhere; that it keeps the right angles is a statement about three numbers with sum 0.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E) {H : V → Fin 3 → ℝ}

/-- `i` has the largest weight among the nonzero coordinates of `x v`. -/
def Top (x : V → E) (H : V → Fin 3 → ℝ) (v : V) (i : Fin 3) : Prop := ∀ j, co b (x v) j ≠ 0 → H v j ≤ H v i

open Classical in
/-- The limit of `x v`. -/
noncomputable def top (x : V → E) (H : V → Fin 3 → ℝ) (v : V) : E := vec b fun i => if Top b x H v i then co b (x v) i else 0

open Classical in
theorem co_top (v : V) (i : Fin 3) : co b (top b x H v) i = if Top b x H v i then co b (x v) i else 0 := by
  unfold top; rw [co_vec]

theorem top_ne (h0 : ∀ v, x v ≠ 0) (v : V) : top b x H v ≠ 0 := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, co b (x v) i ≠ 0 := by
    by_contra no; push Not at no; exact co_ne b (h0 v) (funext no)
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (Finset.univ.filter fun i => co b (x v) i ≠ 0) (H v) ⟨i0, by simpa using hi0⟩
  apply ne_of_co b
  intro e
  have := congrFun e i
  have t : Top b x H v i := fun j hj => hm j (by simpa using hj)
  rw [co_top, ite_eq_left t] at this
  exact (Finset.mem_filter.1 hi).2 this

theorem top_orth (h : Homog b x H) (v w : V) (h0 : ⟪x v, x w⟫_ℝ = 0) : ⟪top b x H v, top b x H w⟫_ℝ = 0 := by
  classical
  have h1 := (orth_iff b _ _).1 h0
  rw [orth_iff b]
  by_cases q : ∃ i, co b (x v) i * co b (x w) i ≠ 0 ∧ Top b x H v i ∧ Top b x H w i
  · obtain ⟨i, pi, tv, tw⟩ := q
    have : ∀ j, co b (top b x H v) j * co b (top b x H w) j = co b (x v) j * co b (x w) j := by
      intro j
      by_cases pj : co b (x v) j * co b (x w) j = 0
      · rw [co_top, co_top]; split_ifs <;> simp [pj]
      · have e := h v w h0 i j pi pj
        have a := tv j (left_ne_zero_of_mul pj); have c := tw j (right_ne_zero_of_mul pj)
        rw [co_top, co_top, ite_eq_left, ite_eq_left]
        · intro l hl; have := tw l hl; linarith
        · intro l hl; have := tv l hl; linarith
    unfold dot at h1 ⊢; rw [this, this, this]; exact h1
  · push Not at q
    have : ∀ j, co b (top b x H v) j * co b (top b x H w) j = 0 := by
      intro j
      rw [co_top, co_top]
      split_ifs with a c
      · by_contra n; exact q j n a c
      all_goals simp
    unfold dot; rw [this, this, this]; norm_num

theorem Homog.neg (h : Homog b x H) : Homog b x fun v i => -H v i := by
  intro v w h0 i j pi pj; have := h v w h0 i j pi pj; linarith

theorem Stiff.not_par (S : Stiff x) {v w : V} (ne : v ≠ w) (r : ℝ) : x w ≠ r • x v :=
  S.noCollapse x S.ne_zero (fun _ _ h => h) v w ne r

/-- Two rays in the coordinate plane `i`, both orthogonal to a vector that is not on axis `i`, coincide. -/
theorem plane_unique {p u w : E} (hu : u ≠ 0) {i j k : Fin 3} (d : D i j k) (hp : co b p j ≠ 0 ∨ co b p k ≠ 0)
    (pu : ⟪p, u⟫_ℝ = 0) (pw : ⟪p, w⟫_ℝ = 0) (ui : co b u i = 0) (wi : co b w i = 0) : ∃ r : ℝ, w = r • u := by
  have h1 := orth_D b d pu; have h2 := orth_D b d pw
  rw [ui] at h1; rw [wi] at h2
  have h1 : co b p j * co b u j + co b p k * co b u k = 0 := by linarith
  have h2 : co b p j * co b w j + co b p k * co b w k = 0 := by linarith
  have cr : co b u j * co b w k = co b u k * co b w j := by
    rcases hp with hp | hp
    · apply mul_left_cancel₀ hp; linear_combination co b w k * h1 - co b u k * h2
    · apply mul_left_cancel₀ hp; linear_combination co b u j * h2 - co b w j * h1
  have fin : ∀ r : ℝ, co b w j = r * co b u j → co b w k = r * co b u k → w = r • u := by
    intro r e1 e2
    apply co_eq b; ext l
    rw [co_smul]
    rcases d.cov l with rfl | rfl | rfl
    · rw [ui, wi, mul_zero]
    · exact e1
    · exact e2
  by_cases uj : co b u j = 0
  · have uk : co b u k ≠ 0 := by
      intro uk; apply hu; apply co_inj b; intro l
      rcases d.cov l with rfl | rfl | rfl <;> simpa [co] using ‹_›
    refine ⟨co b w k / co b u k, fin _ ?_ (by field_simp)⟩
    rw [uj] at cr ⊢
    have : co b w j = 0 := by simpa [uk] using cr
    rw [this, mul_zero]
  · refine ⟨co b w j / co b u j, fin _ (by field_simp) ?_⟩
    field_simp; linarith

/-- A ray that is not on axis `i` has two neighbours with a nonzero coordinate `i`. -/
theorem two_off (S : Stiff x) (v : V) {i j k : Fin 3} (d : D i j k) (hv : co b (x v) j ≠ 0 ∨ co b (x v) k ≠ 0) :
    ∃ y z, y ≠ z ∧ ⟪x v, x y⟫_ℝ = 0 ∧ ⟪x v, x z⟫_ℝ = 0 ∧ co b (x y) i ≠ 0 ∧ co b (x z) i ≠ 0 := by
  obtain ⟨u1, o1, -, -⟩ := S.third v v v
  obtain ⟨u2, o2, n2, -⟩ := S.third v u1 u1
  obtain ⟨u3, o3, n3, n3'⟩ := S.third v u1 u2
  have key : ∀ {y z}, y ≠ z → ⟪x v, x y⟫_ℝ = 0 → ⟪x v, x z⟫_ℝ = 0 → co b (x y) i = 0 → co b (x z) i ≠ 0 := by
    intro y z ne oy oz hy hz
    obtain ⟨r, hr⟩ := plane_unique b (S.ne_zero y) d hv oy oz hy hz
    exact S.not_par ne r hr
  by_cases h1 : co b (x u1) i = 0
  · exact ⟨u2, u3, n3'.symm, o2, o3, key n2.symm o1 o2 h1, key n3.symm o1 o3 h1⟩
  · by_cases h2 : co b (x u2) i = 0
    · exact ⟨u1, u3, n3.symm, o1, o3, h1, key n3'.symm o2 o3 h2⟩
    · exact ⟨u1, u2, n2.symm, o1, o2, h1, h2⟩

/-- No interior ray has a position of strictly largest weight. -/
theorem no_unique_max (S : Stiff x) (h : Homog b x H) {v : V} (hv : Interior b (x v)) {i : Fin 3} (hm : ∀ j, j ≠ i → H v j < H v i) : False := by
  classical
  obtain ⟨j, k, d⟩ := ex_D i
  obtain ⟨y, z, ne, oy, oz, hy, hz⟩ := two_off b S v d (.inl (hv j))
  -- both collapse onto axis `i` in the limit of the opposite weights
  have col : ∀ {y}, ⟪x v, x y⟫_ℝ = 0 → co b (x y) i ≠ 0 → ∀ j, co b (top b x (fun v i => -H v i) y) j = if j = i then co b (x y) i else 0 := by
    intro y oy hy j
    have low : ∀ l, l ≠ i → co b (x y) l ≠ 0 → H y i < H y l := by
      intro l hl nl
      have := h v y oy i l (mul_ne_zero (hv i) hy) (mul_ne_zero (hv l) nl)
      have := hm l hl; linarith
    rw [co_top]
    by_cases e : j = i
    · subst e
      rw [ite_eq_left rfl, ite_eq_left]
      intro l nl
      by_cases e : l = j
      · rw [e]
      · have := low l e nl; linarith
    · rw [ite_eq_right e]
      by_cases nj : co b (x y) j = 0
      · rw [nj, ite_self]
      · rw [ite_eq_right]
        intro t; have := t i hy; have := low j e nj; linarith
  refine S.noCollapse _ (top_ne b S.ne_zero) (top_orth b (h.neg b)) y z ne (co b (x z) i / co b (x y) i) (co_eq b ?_)
  ext l
  rw [co_smul, col oy hy, col oz hz]
  split_ifs
  · field_simp
  · simp

theorem three_weights (f : Fin 3 → ℝ) : (∀ i j, f i = f j) ∨ (∃ i, ∀ j, j ≠ i → f j < f i) ∨ ∃ i, ∀ j, j ≠ i → f i < f j := by
  have key : (∀ i j, f i = f j) ↔ f 0 = f 1 ∧ f 0 = f 2 := by
    refine ⟨fun h => ⟨h _ _, h _ _⟩, fun ⟨h1, h2⟩ i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [key]
  simp only [Fin.exists_fin_succ, Fin.forall_fin_succ]
  simp
  rcases lt_trichotomy (f 0) (f 1) with a | a | a <;> rcases lt_trichotomy (f 0) (f 2) with c | c | c <;>
    rcases lt_trichotomy (f 1) (f 2) with e | e | e <;> first | (exfalso; linarith) | skip
  all_goals simp [*]

/-- **Section 3: the homogeneous system cannot move a minimum.**  Every solution of the homogeneous system gives the same weight to all
nonzero coordinates of a ray; with one nonzero coordinate of each ray normalised to weight 0, the only solution is zero. -/
theorem homog_const (S : Stiff x) (h : Homog b x H) (v : V) (i j : Fin 3) (hi : co b (x v) i ≠ 0) (hj : co b (x v) j ≠ 0) : H v i = H v j := by
  have int : ∀ v, Interior b (x v) → ∀ i j, H v i = H v j := by
    intro v hv
    rcases three_weights (H v) with e | ⟨i, hm⟩ | ⟨i, hm⟩
    · exact e
    · exact (no_unique_max b S h hv hm).elim
    · exact (no_unique_max b S (h.neg b) hv (i := i) fun j hj => by show -H v j < -H v i; have := hm j hj; linarith).elim
  by_cases ij : i = j
  · rw [ij]
  obtain ⟨k, d⟩ := ex_D2 ij
  by_cases hk : co b (x v) k = 0
  · -- a plane ray has an interior neighbour
    obtain ⟨w, vw, hw⟩ : ∃ w, ⟪x v, x w⟫_ℝ = 0 ∧ Interior b (x w) := by
      obtain ⟨y, z, ne, oy, oz, hy, hz⟩ := two_off b S v d.r2 (.inl hi)
      -- one of them is not on axis `k`
      have main : ∀ {y}, ⟪x v, x y⟫_ℝ = 0 → co b (x y) k ≠ 0 → ¬Interior b (x y) → co b (x y) i = 0 ∧ co b (x y) j = 0 := by
        intro y oy hy ny
        have e := orth_D b d oy
        rw [hk, zero_mul, add_zero] at e
        by_cases yi : co b (x y) i = 0
        · refine ⟨yi, ?_⟩; rw [yi] at e; simpa [hj] using e
        · by_cases yj : co b (x y) j = 0
          · rw [yj] at e; exact absurd (by simpa [hi] using e) yi
          · exact absurd (fun l => by rcases d.cov l with rfl | rfl | rfl <;> assumption) ny
      by_contra no
      push Not at no
      obtain ⟨a1, a2⟩ := main oy hy (no y oy); obtain ⟨b1, b2⟩ := main oz hz (no z oz)
      refine S.not_par ne (co b (x z) k / co b (x y) k) (co_eq b ?_)
      ext l; rw [co_smul]
      rcases d.cov l with rfl | rfl | rfl
      · rw [a1, b1, mul_zero]
      · rw [a2, b2, mul_zero]
      · field_simp
    have := h v w vw i j (mul_ne_zero hi (hw i)) (mul_ne_zero hj (hw j))
    have := int w hw i j; linarith
  · exact int v (fun l => by rcases d.cov l with rfl | rfl | rfl <;> assumption) i j

/-- With a normalisation: the only solution is 0 (on the nonzero coordinates; the other `H v i` do not occur in the system). -/
theorem homog_zero (S : Stiff x) (h : Homog b x H) (hn : ∀ v, ∃ i, co b (x v) i ≠ 0 ∧ H v i = 0) (v : V) (i : Fin 3)
    (hi : co b (x v) i ≠ 0) : H v i = 0 := by
  obtain ⟨j, hj, e⟩ := hn v
  rw [homog_const b S h v i j hi hj, e]

end ExceptionalProducts
