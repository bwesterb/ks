import LocalAngles.Vec
import LocalAngles.Pentagon

/-! # Two planes at one edge (049f, section 1) -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField CriticalFields

namespace LocalAngles

variable {V : Type}

/-- **Distance three**: for `x ⟂ u ⟂ v ⟂ y`, `c(x,y) = (1 - c(x,v)) (1 - c(u,y))`. -/
theorem path_three {x u v y : E} (hx : x ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hy : y ≠ 0)
    (xu : ⟪x, u⟫_ℝ = 0) (uv : ⟪u, v⟫_ℝ = 0) (vy : ⟪v, y⟫_ℝ = 0) :
    cosSq x y = (1 - cosSq x v) * (1 - cosSq u y) := by
  obtain ⟨e, he, e0, e1⟩ := exists_axes hu hv uv
  have f0 : ∀ p, coord e p 0 = ⟪p, u⟫_ℝ / ‖u‖ := fun p => by rw [coord, e0]
  have f1 : ∀ p, coord e p 1 = ⟪p, v⟫_ℝ / ‖v‖ := fun p => by rw [coord, e1]
  have nu := norm_ne_zero_iff.2 hu; have nv := norm_ne_zero_iff.2 hv
  have ax : ∀ (p : E) (i : Fin 3), cosSq p (e i) = (coord e p i) ^ 2 / (coord e p ⬝ᵥ coord e p) := by
    intro p i
    rw [← coord_sq, div_pow, ← real_inner_self_eq_norm_sq, inner_coord he]
  have x0 : coord e x 0 = 0 := by rw [f0, xu, zero_div]
  have y1 : coord e y 1 = 0 := by rw [f1, real_inner_comm, vy, zero_div]
  have cu : cosSq u y = cosSq y u := by unfold cosSq; rw [real_inner_comm, mul_comm]
  have hX := self_ne (coord_ne he hx); have hY := self_ne (coord_ne he hy)
  rw [cu, ← e0, ← e1, ax, ax, cosSq_coord he, cs]
  have sx : coord e x ⬝ᵥ coord e x = coord e x 1 ^ 2 + coord e x 2 ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three, x0]; ring
  have sy : coord e y ⬝ᵥ coord e y = coord e y 0 ^ 2 + coord e y 2 ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three, y1]; ring
  have sxy : coord e x ⬝ᵥ coord e y = coord e x 2 * coord e y 2 := by
    simp only [dotProduct, Fin.sum_univ_three, x0, y1]; ring
  rw [sx] at hX ⊢; rw [sy] at hY ⊢; rw [sxy]
  field_simp
  ring

/-- Distances up to three: squared cosines in `L`. -/
theorem path_three_mem {x : V → E} (h0 : ∀ v, x v ≠ 0) {a u v b : V} (au : (orthGraph x).Adj a u)
    (uv : (orthGraph x).Adj u v) (vb : (orthGraph x).Adj v b) : cosSq (x a) (x b) ∈ localField x := by
  rw [path_three (h0 a) (h0 u) (h0 v) (h0 b) au.2 uv.2 vb.2]
  exact mul_mem (sub_mem (one_mem _) (Subfield.subset_closure ⟨u, a, v, au.symm, uv, rfl⟩))
    (sub_mem (one_mem _) (Subfield.subset_closure ⟨v, u, b, uv.symm, vb, rfl⟩))

/-- The field on the right of (1): the squares of the two first slopes and the ratios of slopes. -/
noncomputable def slopeField {I J : Type} (a : I → ℝ) (b : J → ℝ) (i₁ : I) (j₁ : J) : Subfield ℝ :=
  Subfield.closure ({a i₁ ^ 2, b j₁ ^ 2} ∪ (Set.range fun i => a i / a i₁) ∪ Set.range fun j => b j / b j₁)

/-- Vectors `r (b₁ Z₀, a₁ Z₁, Z₂)` with `Z` in `M`. -/
def InForm (M : Subfield ℝ) (a b : ℝ) (p : R3) : Prop :=
  ∃ Z : R3, In M Z ∧ ∃ r : ℝ, r ≠ 0 ∧ p = r • ![b * Z 0, a * Z 1, Z 2]

theorem InForm.cross {M : Subfield ℝ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (a2 : a ^ 2 ∈ M) (b2 : b ^ 2 ∈ M)
    {p q w : R3} (hp : InForm M a b p) (hq : InForm M a b q) {t : ℝ} (ht : t ≠ 0) (hw : w = t • (p ⨯₃ q)) :
    InForm M a b w := by
  obtain ⟨Y, hY, r, hr, rfl⟩ := hp
  obtain ⟨Z, hZ, s, hs, rfl⟩ := hq
  refine ⟨![(Y 1 * Z 2 - Y 2 * Z 1) / b ^ 2, (Y 2 * Z 0 - Y 0 * Z 2) / a ^ 2, Y 0 * Z 1 - Y 1 * Z 0], ?_,
    t * r * s * a * b, by positivity, ?_⟩
  · intro i; fin_cases i
    · exact div_mem (sub_mem (mul_mem (hY 1) (hZ 2)) (mul_mem (hY 2) (hZ 1))) b2
    · exact div_mem (sub_mem (mul_mem (hY 2) (hZ 0)) (mul_mem (hY 0) (hZ 2))) a2
    · exact sub_mem (mul_mem (hY 0) (hZ 1)) (mul_mem (hY 1) (hZ 0))
  · rw [hw]
    ext i; fin_cases i <;> simp [cross_apply] <;> field_simp

theorem InForm.cs_mem {M : Subfield ℝ} {a b : ℝ} (a2 : a ^ 2 ∈ M) (b2 : b ^ 2 ∈ M) {p q : R3}
    (hp : InForm M a b p) (hq : InForm M a b q) : cs p q ∈ M := by
  obtain ⟨Y, hY, r, hr, rfl⟩ := hp
  obtain ⟨Z, hZ, s, hs, rfl⟩ := hq
  rw [cs_smul_left hr, cs_smul_right hs]
  have key : ∀ Y Z : R3, In M Y → In M Z → (![b * Y 0, a * Y 1, Y 2] : R3) ⬝ᵥ ![b * Z 0, a * Z 1, Z 2] ∈ M := by
    intro Y Z hY hZ
    have : (![b * Y 0, a * Y 1, Y 2] : R3) ⬝ᵥ ![b * Z 0, a * Z 1, Z 2] =
        b ^ 2 * (Y 0 * Z 0) + a ^ 2 * (Y 1 * Z 1) + Y 2 * Z 2 := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [this]
    exact add_mem (add_mem (mul_mem b2 (mul_mem (hY 0) (hZ 0))) (mul_mem a2 (mul_mem (hY 1) (hZ 1))))
      (mul_mem (hY 2) (hZ 2))
  exact div_mem (pow_mem (key _ _ hY hZ) 2) (mul_mem (key _ _ hY hY) (key _ _ hZ hZ))

/-- **Section 1, equation (1).**  `u ⟂ v` are rays of `x` and the first two axes of the frame `e` (its
third axis need not be a ray of `x`).  `p i` are starts on the side of `u`, at `(0, aᵢ, 1)`, and `q j`
starts on the side of `v`, at `(bⱼ, 0, 1)`, at least one on each side.  If the closure of `u`, `v` and the
starts is everything, then `F = L = ℚ(a₁², b₁², aᵢ/a₁, bⱼ/b₁)`.  `V`, `I`, `J` may be infinite. -/
theorem edge_field {x : V → E} (hx : Rays x) {e : Fin 3 → E} (he : IsAxes e) {u v : V}
    (hu : x u = e 0) (hv : x v = e 1) {I J : Type} (p : I → V) (q : J → V) (i₁ : I) (j₁ : J)
    (hp : ∀ i, SideStart (orthGraph x) u v (p i)) (hq : ∀ j, SideStart (orthGraph x) v u (q j))
    (hg : Generates (orthGraph x) ({u, v} ∪ Set.range p ∪ Set.range q)) :
    cosField x = localField x ∧ localField x =
      slopeField (fun i => coord e (x (p i)) 1 / coord e (x (p i)) 2)
        (fun j => coord e (x (q j)) 0 / coord e (x (q j)) 2) i₁ j₁ := by
  set a : I → ℝ := fun i => coord e (x (p i)) 1 / coord e (x (p i)) 2 with ha
  set b : J → ℝ := fun j => coord e (x (q j)) 0 / coord e (x (q j)) 2 with hb
  set M := slopeField a b i₁ j₁ with hM
  have ne : ∀ i, ‖e i‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (he.ne_zero i)
  have uv : (orthGraph x).Adj u v := ⟨fun h => hx.not_parallel v (p i₁) (hp i₁).2.2.symm 0 (by
      have := he.orth 0 1 (by decide)
      rw [← hu, ← hv, h] at this
      exact absurd (inner_self_eq_zero.1 this) (hx.ne_zero v)), by rw [hu, hv]; exact he.orth 0 1 (by decide)⟩
  have ax : ∀ (y : E) (i : Fin 3), coord e y i = 0 ↔ ⟪e i, y⟫_ℝ = 0 := fun y i => by
    rw [coord, div_eq_zero_iff, or_iff_left (ne i), real_inner_comm]
  -- coordinates of the starts
  have P0 : ∀ i, coord e (x (p i)) 0 = 0 := fun i => (ax _ _).2 (hu ▸ (hp i).1.2)
  have Q1 : ∀ j, coord e (x (q j)) 1 = 0 := fun j => (ax _ _).2 (hv ▸ (hq j).1.2)
  have P1 : ∀ i, coord e (x (p i)) 1 ≠ 0 := fun i h => (hp i).2.1 ⟨(hp i).2.2.symm, by rw [hv]; exact (ax _ _).1 h⟩
  have Q0 : ∀ j, coord e (x (q j)) 0 ≠ 0 := fun j h => (hq j).2.1 ⟨(hq j).2.2.symm, by rw [hu]; exact (ax _ _).1 h⟩
  have P2 : ∀ i, coord e (x (p i)) 2 ≠ 0 := fun i h => by
    obtain ⟨r, hr⟩ := he.eq_smul (p := x (p i)) (l := 1) (by
      intro n hn; fin_cases n
      · exact P0 i
      · exact absurd rfl hn
      · exact h)
    exact hx.not_parallel v (p i) (hp i).2.2.symm r (by rw [hv]; exact hr)
  have Q2 : ∀ j, coord e (x (q j)) 2 ≠ 0 := fun j h => by
    obtain ⟨r, hr⟩ := he.eq_smul (p := x (q j)) (l := 0) (by
      intro n hn; fin_cases n
      · exact absurd rfl hn
      · exact Q1 j
      · exact h)
    exact hx.not_parallel u (q j) (hq j).2.2.symm r (by rw [hu]; exact hr)
  have a0 : ∀ i, a i ≠ 0 := fun i => div_ne_zero (P1 i) (P2 i)
  have b0 : ∀ j, b j ≠ 0 := fun j => div_ne_zero (Q0 j) (Q2 j)
  have Pe : ∀ i, coord e (x (p i)) = coord e (x (p i)) 2 • ![0, a i, 1] := fun i => by
    ext k; fin_cases k
    · simpa using P0 i
    · simp [a, mul_div_cancel₀ _ (P2 i)]
    · simp
  have Qe : ∀ j, coord e (x (q j)) = coord e (x (q j)) 2 • ![b j, 0, 1] := fun j => by
    ext k; fin_cases k
    · simp [b, mul_div_cancel₀ _ (Q2 j)]
    · simpa using Q1 j
    · simp
  have Ue : coord e (x u) = ‖e 0‖ • ![1, 0, 0] := by
    ext k; rw [hu]; fin_cases k
    · simp [coord, sq, mul_div_cancel_right₀ _ (ne 0)]
    · simp [(ax _ _).2 (he.orth 1 0 (by decide))]
    · simp [(ax _ _).2 (he.orth 2 0 (by decide))]
  have Ve : coord e (x v) = ‖e 1‖ • ![0, 1, 0] := by
    ext k; rw [hv]; fin_cases k
    · simp [(ax _ _).2 (he.orth 0 1 (by decide))]
    · simp [coord, sq, mul_div_cancel_right₀ _ (ne 1)]
    · simp [(ax _ _).2 (he.orth 2 1 (by decide))]
  -- `F ≤ M`
  have a2 : a i₁ ^ 2 ∈ M := Subfield.subset_closure (by simp)
  have b2 : b j₁ ^ 2 ∈ M := Subfield.subset_closure (by simp)
  have form : ∀ w, InForm M (a i₁) (b j₁) (coord e (x w)) := by
    refine hg.all ?_ fun w s t hs ht st ws wt => ?_
    · rintro w (((rfl | rfl) | ⟨i, rfl⟩) | ⟨j, rfl⟩)
      · refine ⟨![1, 0, 0], ?_, ‖e 0‖ / b j₁, div_ne_zero (ne 0) (b0 j₁), ?_⟩
        · intro k; fin_cases k
          · exact one_mem _
          · exact zero_mem _
          · exact zero_mem _
        · rw [Ue]; ext k; fin_cases k <;> simp [div_mul_cancel₀ _ (b0 j₁)]
      · refine ⟨![0, 1, 0], ?_, ‖e 1‖ / a i₁, div_ne_zero (ne 1) (a0 i₁), ?_⟩
        · intro k; fin_cases k
          · exact zero_mem _
          · exact one_mem _
          · exact zero_mem _
        · rw [Ve]; ext k; fin_cases k <;> simp [div_mul_cancel₀ _ (a0 i₁)]
      · refine ⟨![0, a i / a i₁, 1], ?_, _, P2 i, ?_⟩
        · intro k; fin_cases k
          · exact zero_mem _
          · exact Subfield.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
          · exact one_mem _
        · nth_rw 1 [Pe i]; congr 1; ext k; fin_cases k <;> simp [mul_div_cancel₀ _ (a0 i₁)]
      · refine ⟨![b j / b j₁, 0, 1], ?_, _, Q2 j, ?_⟩
        · intro k; fin_cases k
          · exact Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
          · exact zero_mem _
          · exact one_mem _
        · nth_rw 1 [Qe j]; congr 1; ext k; fin_cases k <;> simp [mul_div_cancel₀ _ (b0 j₁)]
    · obtain ⟨r, hr, h⟩ := perp_two (coord_cross he (hx.ne_zero s) (hx.not_parallel s t st))
        (coord_ne he (hx.ne_zero w)) (by rw [← inner_coord he]; exact ws.2) (by rw [← inner_coord he]; exact wt.2)
      exact hs.cross (a0 i₁) (b0 j₁) a2 b2 ht hr h
  have h1 : cosField x ≤ M := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [cosSq_coord he]; exact (form s).cs_mem a2 b2 (form t)
  -- `M ≤ L`
  have la : ∀ i j, a i * a j ∈ localField x := by
    have sq2 : ∀ i, a i ^ 2 ∈ localField x := fun i => by
      have m : cosSq (x v) (x (p i)) ∈ localField x := Subfield.subset_closure ⟨u, v, p i, uv, (hp i).1, rfl⟩
      rw [cosSq_coord he, Ve, Pe, cs_smul_left (ne 1), cs_smul_right (P2 i)] at m
      have h : cs ![0, 1, 0] ![0, a i, 1] = a i ^ 2 / (1 + a i ^ 2) := by
        simp [cs, dotProduct, Fin.sum_univ_three]; ring
      rw [h] at m
      have : a i ^ 2 = a i ^ 2 / (1 + a i ^ 2) / (1 - a i ^ 2 / (1 + a i ^ 2)) := by
        have : 1 + a i ^ 2 ≠ 0 := by positivity
        field_simp; ring
      rw [this]; exact div_mem m (sub_mem (one_mem _) m)
    intro i j
    have m : cosSq (x (p i)) (x (p j)) ∈ localField x :=
      Subfield.subset_closure ⟨u, p i, p j, (hp i).1, (hp j).1, rfl⟩
    rw [cosSq_coord he, Pe i, Pe j, cs_smul_left (P2 i), cs_smul_right (P2 j)] at m
    have : a i * a j = (cs ![0, a i, 1] ![0, a j, 1] * (1 + a i ^ 2) * (1 + a j ^ 2) - 1 - a i ^ 2 * a j ^ 2) / 2 := by
      have h1 : 1 + a i ^ 2 ≠ 0 := by positivity
      have h2 : 1 + a j ^ 2 ≠ 0 := by positivity
      have h : cs ![0, a i, 1] ![0, a j, 1] = (1 + a i * a j) ^ 2 / ((1 + a i ^ 2) * (1 + a j ^ 2)) := by
        simp [cs, dotProduct, Fin.sum_univ_three]; ring
      rw [h]; field_simp; ring
    rw [this]
    exact div_mem (sub_mem (sub_mem (mul_mem (mul_mem m (add_mem (one_mem _) (sq2 i))) (add_mem (one_mem _) (sq2 j)))
      (one_mem _)) (mul_mem (sq2 i) (sq2 j))) (ofNat_mem _ 2)
  have lb : ∀ i j, b i * b j ∈ localField x := by
    have sq2 : ∀ i, b i ^ 2 ∈ localField x := fun i => by
      have m : cosSq (x u) (x (q i)) ∈ localField x := Subfield.subset_closure ⟨v, u, q i, uv.symm, (hq i).1, rfl⟩
      rw [cosSq_coord he, Ue, Qe, cs_smul_left (ne 0), cs_smul_right (Q2 i)] at m
      have h : cs ![1, 0, 0] ![b i, 0, 1] = b i ^ 2 / (1 + b i ^ 2) := by
        simp [cs, dotProduct, Fin.sum_univ_three]; ring
      rw [h] at m
      have : b i ^ 2 = b i ^ 2 / (1 + b i ^ 2) / (1 - b i ^ 2 / (1 + b i ^ 2)) := by
        have : 1 + b i ^ 2 ≠ 0 := by positivity
        field_simp; ring
      rw [this]; exact div_mem m (sub_mem (one_mem _) m)
    intro i j
    have m : cosSq (x (q i)) (x (q j)) ∈ localField x :=
      Subfield.subset_closure ⟨v, q i, q j, (hq i).1, (hq j).1, rfl⟩
    rw [cosSq_coord he, Qe i, Qe j, cs_smul_left (Q2 i), cs_smul_right (Q2 j)] at m
    have : b i * b j = (cs ![b i, 0, 1] ![b j, 0, 1] * (1 + b i ^ 2) * (1 + b j ^ 2) - 1 - b i ^ 2 * b j ^ 2) / 2 := by
      have h1 : 1 + b i ^ 2 ≠ 0 := by positivity
      have h2 : 1 + b j ^ 2 ≠ 0 := by positivity
      have h : cs ![b i, 0, 1] ![b j, 0, 1] = (1 + b i * b j) ^ 2 / ((1 + b i ^ 2) * (1 + b j ^ 2)) := by
        simp [cs, dotProduct, Fin.sum_univ_three]; ring
      rw [h]; field_simp; ring
    rw [this]
    exact div_mem (sub_mem (sub_mem (mul_mem (mul_mem m (add_mem (one_mem _) (sq2 i))) (add_mem (one_mem _) (sq2 j)))
      (one_mem _)) (mul_mem (sq2 i) (sq2 j))) (ofNat_mem _ 2)
  have h2 : M ≤ localField x := by
    refine Subfield.closure_le.2 ?_
    rintro _ (((rfl | rfl) | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · rw [sq]; exact la _ _
    · rw [sq]; exact lb _ _
    · have : a i / a i₁ = a i * a i₁ / (a i₁ * a i₁) := by have := a0 i₁; field_simp
      simp only [this]; exact div_mem (la _ _) (la _ _)
    · have : b j / b j₁ = b j * b j₁ / (b j₁ * b j₁) := by have := b0 j₁; field_simp
      simp only [this]; exact div_mem (lb _ _) (lb _ _)
  have h3 := localField_le V x
  exact ⟨le_antisymm (h1.trans h2) h3, le_antisymm (h3.trans h1) h2⟩

/-- **Two starts: two local squared cosines generate `F`.** -/
theorem two_starts {x : V → E} (hx : Rays x) {u v p q : V} (uv : (orthGraph x).Adj u v)
    (hp : SideStart (orthGraph x) u v p) (hq : SideStart (orthGraph x) v u q)
    (hg : Generates (orthGraph x) {u, v, p, q}) :
    cosField x = localField x ∧
      cosField x = Subfield.closure {cosSq (x v) (x p), cosSq (x u) (x q)} := by
  obtain ⟨e, he, e0, e1⟩ := exists_axes (hx.ne_zero u) (hx.ne_zero v) uv.2
  obtain ⟨h1, h2⟩ := edge_field hx he e0.symm e1.symm (I := Unit) (J := Unit) (fun _ => p) (fun _ => q) () ()
    (fun _ => hp) (fun _ => hq) (hg.trans fun w hw => .start (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      simp only [Set.range_const, Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
  refine ⟨h1, le_antisymm ?_ (Subfield.closure_le.2 ?_)⟩
  · rw [h1, h2]
    -- `a² = c/(1-c)`
    have key : ∀ (y : E), y ≠ 0 → ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m → coord e y k = 0 → coord e y m ≠ 0 →
        (coord e y l / coord e y m) ^ 2 = cosSq y (e l) / (1 - cosSq y (e l)) := by
      intro y hy k l m kl km lm h0 hm
      have hs : ∑ i, coord e y i * coord e y i = coord e y l ^ 2 + coord e y m ^ 2 := by
        have : ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m → (Finset.univ : Finset (Fin 3)) = {k, l, m} := by decide
        rw [this k l m kl km lm, Finset.sum_insert (by simp [kl, km]), Finset.sum_pair lm, h0]; ring
      rw [← coord_sq, div_pow (coord e y l) ‖y‖, ← real_inner_self_eq_norm_sq, he.inner, hs]
      have : coord e y l ^ 2 + coord e y m ^ 2 ≠ 0 := by positivity
      field_simp
      rw [add_sub_cancel_left]
    have cc : ∀ y z : E, cosSq y z = cosSq z y := fun y z => by unfold cosSq; rw [real_inner_comm, mul_comm]
    have ne : ∀ i, ‖e i‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (he.ne_zero i)
    have p0 : coord e (x p) 0 = 0 := by rw [coord, e0, real_inner_comm, hp.1.2, zero_div]
    have q1 : coord e (x q) 1 = 0 := by rw [coord, e1, real_inner_comm, hq.1.2, zero_div]
    have p2 : coord e (x p) 2 ≠ 0 := fun h => by
      obtain ⟨r, hr⟩ := he.eq_smul (p := x p) (l := 1) (by
        intro n hn; fin_cases n
        · exact p0
        · exact absurd rfl hn
        · exact h)
      exact hx.not_parallel v p hp.2.2.symm r (by rw [← e1]; exact hr)
    have q2 : coord e (x q) 2 ≠ 0 := fun h => by
      obtain ⟨r, hr⟩ := he.eq_smul (p := x q) (l := 0) (by
        intro n hn; fin_cases n
        · exact absurd rfl hn
        · exact q1
        · exact h)
      exact hx.not_parallel u q hq.2.2.symm r (by rw [← e0]; exact hr)
    have ka := key (x p) (hx.ne_zero p) 0 1 2 (by decide) (by decide) (by decide) p0 p2
    have kb := key (x q) (hx.ne_zero q) 1 0 2 (by decide) (by decide) (by decide) q1 q2
    rw [e1, cc] at ka; rw [e0, cc] at kb
    have m1 : cosSq (x v) (x p) ∈ Subfield.closure {cosSq (x v) (x p), cosSq (x u) (x q)} :=
      Subfield.subset_closure (by simp)
    have m2 : cosSq (x u) (x q) ∈ Subfield.closure {cosSq (x v) (x p), cosSq (x u) (x q)} :=
      Subfield.subset_closure (by simp)
    refine Subfield.closure_le.2 ?_
    rintro _ (((rfl | rfl) | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · rw [ka]; exact div_mem m1 (sub_mem (one_mem _) m1)
    · rw [kb]; exact div_mem m2 (sub_mem (one_mem _) m2)
    · exact div_self_mem _ _
    · exact div_self_mem _ _
  · rintro _ (rfl | rfl)
    · exact Subfield.subset_closure ⟨_, _, rfl⟩
    · exact Subfield.subset_closure ⟨_, _, rfl⟩

end LocalAngles
