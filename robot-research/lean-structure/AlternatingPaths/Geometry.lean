import AlternatingPaths.Combi
import TriangleRules.Frame

/-! Sections 3 and 4: right angles between rays of two octants, short paths, products within one base. -/

open scoped InnerProductSpace symmDiff
open TriangleRules

namespace AlternatingPaths

variable {a b c u v w : E} {i j k l : Fin 4}

/-- The coordinates of a ray in the frame. -/
noncomputable def cd (a b c v : E) : Fin 3 → ℝ := ![⟪v, a⟫_ℝ, ⟪v, b⟫_ℝ, ⟪v, c⟫_ℝ]

theorem sum3 (f : Fin 3 → ℝ) : ∀ q s t : Fin 3, s ≠ q → t ≠ q → s ≠ t → f q + f s + f t = f 0 + f 1 + f 2 := by
  intro q s t h1 h2 h3
  fin_cases q <;> fin_cases s <;> fin_cases t <;> simp at h1 h2 h3 ⊢ <;> ring

theorem inner_cd (h : IsFrame a b c) (u v : E) {q s t : Fin 3} (h1 : s ≠ q) (h2 : t ≠ q) (h3 : s ≠ t) :
    ⟪u, v⟫_ℝ = cd a b c u q * cd a b c v q + cd a b c u s * cd a b c v s + cd a b c u t * cd a b c v t := by
  rw [h.inner, sum3 (fun r => cd a b c u r * cd a b c v r) q s t h1 h2 h3]; simp [cd]

/-- Octants `i` and `j` differ by a sign change in coordinate `col i j`, up to common reversal. -/
theorem sg_rel (i j : Fin 4) (h : i ≠ j) : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
    sg j (col i j) = -τ * sg i (col i j) ∧ ∀ r, r ≠ col i j → sg j r = τ * sg i r := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | skip
  all_goals first
    | (refine ⟨1, Or.inl rfl, ?_, fun r hr => ?_⟩
       · simp [sg, col]
       · fin_cases r <;> simp [sg, col] at hr ⊢)
    | (refine ⟨-1, Or.inr rfl, ?_, fun r hr => ?_⟩
       · simp [sg, col]
       · fin_cases r <;> simp [sg, col] at hr ⊢)

theorem class_abs (h : InClass a b c i u) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ r, |cd a b c u r| = ε * (sg i r * cd a b c u r) := by
  have ab : ∀ r, |cd a b c u r| = |sg i r * cd a b c u r| := fun r => by
    rw [abs_mul]; unfold sg; split_ifs <;> simp
  rcases (pos_iff.1 h).1 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · refine ⟨1, Or.inl rfl, fun r => ?_⟩
    rw [ab, one_mul]; apply abs_of_nonneg; fin_cases r <;> assumption
  · refine ⟨-1, Or.inr rfl, fun r => ?_⟩
    rw [ab, neg_one_mul]; apply abs_of_nonpos; fin_cases r <;> assumption

/-- **What a right angle between two octants says**: the product at the coordinate `i XOR j` is the sum of
the two other products (all in absolute value). -/
theorem edge_abs (h : IsFrame a b c) (ij : i ≠ j) (hu : InClass a b c i u) (hv : InClass a b c j v)
    (o : ⟪u, v⟫_ℝ = 0) {q s t : Fin 3} (hq : q = col i j) (h1 : s ≠ q) (h2 : t ≠ q) (h3 : s ≠ t) :
    |cd a b c u q| * |cd a b c v q| = |cd a b c u s| * |cd a b c v s| + |cd a b c u t| * |cd a b c v t| := by
  obtain ⟨ε, _, hε⟩ := class_abs hu
  obtain ⟨δ, _, hδ⟩ := class_abs hv
  obtain ⟨τ, _, t1, t2⟩ := sg_rel i j ij
  subst hq
  rw [inner_cd h u v h1 h2 h3] at o
  rw [hε, hε, hε, hδ, hδ, hδ, t1, t2 s h1, t2 t h2]
  have e0 := sg_sq i (col i j); have e1 := sg_sq i s; have e2 := sg_sq i t
  linear_combination (-ε * δ * τ) * o - ε * δ * τ * cd a b c u (col i j) * cd a b c v (col i j) * e0
    - ε * δ * τ * cd a b c u s * cd a b c v s * e1 - ε * δ * τ * cd a b c u t * cd a b c v t * e2

/-- A ray that is selected in one of the two columns only has a nonzero coordinate `i XOR j`. -/
theorem col_coord_ne (ij : i ≠ j) (hu : InClass a b c i u) (hu' : ¬InClass a b c j u) :
    cd a b c u (col i j) ≠ 0 := by
  intro h0; apply hu'
  unfold InClass Pos at hu ⊢
  have e : ∀ x : ℝ, -x = 0 ↔ x = 0 := fun x => neg_eq_zero
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | skip
  all_goals
    simp only [cd, col, sg, Matrix.cons_val, Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at h0 hu ⊢
    rw [h0] at hu ⊢
    simpa using hu

/-- An interior lies in one octant only. -/
theorem class_unique (ij : i ≠ j) (hu : InClass a b c i u) (hu' : InClass a b c j u) (o : OffPlanes a b c u) :
    False := by
  obtain ⟨ε, h1, hε⟩ := class_abs hu
  obtain ⟨δ, h2, hδ⟩ := class_abs hu'
  obtain ⟨τ, h3, t1, t2⟩ := sg_rel i j ij
  have ne : ∀ r, cd a b c u r ≠ 0 := by
    obtain ⟨x, y, z⟩ := o
    intro r; fin_cases r <;> assumption
  obtain ⟨s, hs⟩ : ∃ s, s ≠ col i j := by generalize col i j = q; revert q; decide
  have key : ∀ r ρ, sg j r = ρ * sg i r → ε = δ * ρ := by
    intro r ρ e
    have e := (hε r).symm.trans (hδ r)
    rw [‹sg j r = _›] at e
    exact mul_right_cancel₀ (mul_ne_zero (sg_ne i r) (ne r)) (by linear_combination e)
  have k1 := key _ _ t1
  have k2 := key _ _ (t2 s hs)
  rcases h1 with rfl | rfl <;> linarith

/-- The ratio `R(r, q)` for a ray whose special coordinate is `q`. -/
noncomputable def rat (a b c u : E) (q r : Fin 3) : ℝ := |cd a b c u r| / |cd a b c u q|

theorem rat_nonneg (a b c u : E) (q r : Fin 3) : 0 ≤ rat a b c u q r := by unfold rat; positivity

theorem edge_rat (h : IsFrame a b c) (ij : i ≠ j) (hu : InClass a b c i u) (hv : InClass a b c j v)
    (o : ⟪u, v⟫_ℝ = 0) {q s t : Fin 3} (hq : q = col i j) (h1 : s ≠ q) (h2 : t ≠ q) (h3 : s ≠ t)
    (hu0 : cd a b c u q ≠ 0) (hv0 : cd a b c v q ≠ 0) :
    rat a b c u q s * rat a b c v q s + rat a b c u q t * rat a b c v q t = 1 := by
  have e := edge_abs h ij hu hv o hq h1 h2 h3
  have := abs_pos.2 hu0; have := abs_pos.2 hv0
  unfold rat; field_simp; linarith

/-- **(1) of section 3** for a path `P, A, B, Q` of three edges: with `P·A = A·B = B·Q = 1` one of the products
`P₁Q₁`, `P₂Q₂` is at most one. -/
theorem three_edges {p₁ p₂ a₁ a₂ b₁ b₂ q₁ q₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (e1 : p₁ * a₁ + p₂ * a₂ = 1) (e2 : a₁ * b₁ + a₂ * b₂ = 1) (e3 : b₁ * q₁ + b₂ * q₂ = 1) :
    p₁ * q₁ ≤ 1 ∨ p₂ * q₂ ≤ 1 := by
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2⟩ := hno
  have x1 := mul_nonneg ha₁ hb₁; have x2 := mul_nonneg ha₂ hb₂
  have m1 := mul_nonneg (mul_nonneg hp₁ ha₁) (mul_nonneg hb₂ hq₂)
  have m2 := mul_nonneg (mul_nonneg hp₂ ha₂) (mul_nonneg hb₁ hq₁)
  have key : (p₁ * q₁) * (a₁ * b₁) + (p₂ * q₂) * (a₂ * b₂) ≤ 1 := by nlinarith
  have y1 := mul_nonneg (sub_nonneg.2 n1.le) x1
  have y2 := mul_nonneg (sub_nonneg.2 n2.le) x2
  rcases x1.eq_or_lt with z | z
  · have : a₂ * b₂ = 1 := by linarith
    rw [this, ← z] at key; linarith
  · have := mul_pos (sub_pos.2 n1) z
    linarith

/-- **Section 4**: three rays in the octants `(-,+,+)`, `(+,-,+)`, `(+,+,-)`, scaled to
`(-1,A,B)`, `(C,-1,D)`, `(F,G,-1)`, pairwise orthogonal. -/
theorem products {A B C D F G : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F) (hG : 0 < G)
    (e1 : B * D = A + C) (e2 : A * G = B + F) (e3 : C * F = D + G) :
    (1 < A * C ∧ 1 < B * F ∧ 1 < D * G) ∧ (2 < B * D ∧ 2 < A * G ∧ 2 < C * F) := by
  have aux : ∀ {A B C D F G : ℝ}, 0 < A → 0 < B → 0 < C → 0 < D → 0 < F → 0 < G →
      A * G = B + F → C * F = D + G → 1 < A * C := by
    intro A B C D F G hA hB hC hD hF hG e2 e3
    have : (A * C) * (F * G) = (B + F) * (D + G) := by rw [← e2, ← e3]; ring
    have : 0 < B * D + B * G + F * D := by positivity
    have : 1 * (F * G) < (A * C) * (F * G) := by linarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  have two : ∀ {x y z : ℝ}, 0 < x → 0 < y → 1 < x * y → z = x + y → 2 < z := by
    intro x y z hx hy h e; nlinarith [sq_nonneg (x - y)]
  have h1 := aux hA hB hC hD hF hG e2 e3
  have h2 := aux hB hA hF hG hC hD e1 (by linarith)
  have h3 := aux hD hC hG hF hA hB (by linarith) (by linarith : G * A = F + B)
  exact ⟨⟨h1, h2, h3⟩, two hA hC h1 e1, two hB hF h2 e2, two hD hG h3 e3⟩

/-- One ratio of each column: the product exceeds one. -/
theorem products_three {A B C D F G : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F)
    (hG : 0 < G) (e1 : B * D = A + C) (e2 : A * G = B + F) (e3 : C * F = D + G) :
    (1 < A * C * F ∧ 1 < A * C * G ∧ 1 < A * D * F ∧ 1 < A * D * G) ∧
    (1 < B * C * F ∧ 1 < B * C * G ∧ 1 < B * D * F ∧ 1 < B * D * G) := by
  obtain ⟨⟨h1, h2, h3⟩, k1, k2, k3⟩ := products hA hB hC hD hF hG e1 e2 e3
  have m : ∀ {x y z X Y Z : ℝ}, 0 < x → 0 < y → 0 < z → x < X → y < Y → z < Z → x * y * z < X * Y * Z := by
    intro x y z X Y Z hx hy hz a b c
    exact mul_lt_mul'' (mul_lt_mul'' a b hx.le hy.le) c (by positivity) hz.le
  have r1 := m hC hB hG (by linarith : C < B * D) (by linarith : B < A * G) (by linarith : G < C * F)
  have r2 := m hA hF hD (by linarith : A < B * D) (by linarith : F < A * G) (by linarith : D < C * F)
  have p := mul_pos hB hD
  have x1 : 1 < A * D * F := lt_of_mul_lt_mul_right (a := B * C * G) (by nlinarith) (by positivity)
  have x2 : 1 < B * C * G := lt_of_mul_lt_mul_right (a := A * D * F) (by nlinarith) (by positivity)
  refine ⟨⟨?_, ?_, x1, ?_⟩, ?_, x2, ?_, ?_⟩
  · have := mul_pos hA hD; have : A * C * F = A * D + A * G := by rw [mul_assoc, e3]; ring
    linarith
  · have := mul_pos hB hC; have : A * C * G = B * C + C * F := by linear_combination C * e2
    linarith
  · have := mul_pos hD hF; have : A * D * G = B * D + D * F := by linear_combination D * e2
    linarith
  · have := mul_pos hB hG; have : B * C * F = B * D + B * G := by linear_combination B * e3
    linarith
  · have := mul_pos hA hF; have : B * D * F = A * F + C * F := by linear_combination F * e1
    linarith
  · have := mul_pos hC hG; have : B * D * G = A * G + C * G := by linear_combination G * e1
    linarith

/-- The logarithms of the ratios of four interior bases. -/
noncomputable def lg {V : Type*} (x : V → E) (a b c : E) (p : Fin 4 → Fin 4 → V) (i j : Fin 4) (r : Fin 3) : ℝ :=
  Real.log (rat a b c (x (p i j)) (col i j) r)

section quad
variable {V : Type*} {x : V → E} {p : Fin 4 → Fin 4 → V}

theorem IsQuad.cd_ne (H : IsQuad x a b c p) (ij : i ≠ j) (r : Fin 3) : cd a b c (x (p i j)) r ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := H.off i j ij
  fin_cases r <;> assumption

theorem IsQuad.rat_pos (H : IsQuad x a b c p) (ij : i ≠ j) (q r : Fin 3) :
    0 < rat a b c (x (p i j)) q r :=
  div_pos (abs_pos.2 (H.cd_ne ij r)) (abs_pos.2 (H.cd_ne ij q))

theorem exists_fourth : ∀ i j k : Fin 4, ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l := by decide

/-- The three equations at one base. -/
theorem IsQuad.eqs (h : IsFrame a b c) (H : IsQuad x a b c p) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    rat a b c (x (p i j)) (col i j) (col i l) * rat a b c (x (p i k)) (col i k) (col i l) =
      rat a b c (x (p i j)) (col i j) (col i k) + rat a b c (x (p i k)) (col i k) (col i j) := by
  have n1 := col_ne i j k ij ik jk
  have n2 := col_ne i j l ij il jl
  have n3 := col_ne i k l ik il kl
  have e := edge_abs h jk (H.mem i j ij) (H.mem i k ik) (H.orth i j k ij ik jk)
    (col_opp i l j k il ij ik jl.symm kl.symm jk) n2 n3 n1
  have := abs_pos.2 (H.cd_ne ij (col i j)); have := abs_pos.2 (H.cd_ne ik (col i k))
  unfold rat; field_simp; linarith

theorem IsQuad.ratios (h : IsFrame a b c) (H : IsQuad x a b c p) : Ratios (lg x a b c p) := by
  have L2 : ∀ {y z : ℝ}, 0 < y → 0 < z → 1 < y * z → 0 < Real.log y + Real.log z := by
    intro y z hy hz h; rw [← Real.log_mul hy.ne' hz.ne']; exact Real.log_pos h
  have L3 : ∀ {y z w : ℝ}, 0 < y → 0 < z → 0 < w → 1 < y * z * w →
      0 < Real.log y + Real.log z + Real.log w := by
    intro y z w hy hz hw h
    rw [← Real.log_mul hy.ne' hz.ne', ← Real.log_mul (by positivity) hw.ne']; exact Real.log_pos h
  have pos := fun {i j} (ij : i ≠ j) q r => H.rat_pos ij q r
  have P := fun {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) =>
    products (pos ij (col i j) (col i k)) (pos ij (col i j) (col i l)) (pos ik (col i k) (col i j))
      (pos ik (col i k) (col i l)) (pos il (col i l) (col i j)) (pos il (col i l) (col i k))
      (H.eqs h ij ik il jk jl kl) (H.eqs h ij il ik jl jk kl.symm) (H.eqs h ik il ij kl jk.symm jl.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k ij ik jk
    obtain ⟨l, il, jl, kl⟩ := exists_fourth i j k
    exact L2 (pos ij _ _) (pos ik _ _) (P ij ik il jk jl kl).1.1
  · intro i j k ij ik jk
    obtain ⟨l, il, jl, kl⟩ := exists_fourth i j k
    rw [← col_opp i l j k il ij ik jl.symm kl.symm jk]
    exact L2 (pos ij _ _) (pos ik _ _) (by linarith [(P ij ik il jk jl kl).2.1])
  · intro i j k ij ik jk
    obtain ⟨l, il, jl, kl⟩ := exists_fourth i j k
    rw [← col_opp i l j k il ij ik jl.symm kl.symm jk]
    refine L3 (pos ij _ _) (pos ik _ _) (pos ij _ _) ?_
    rw [H.eqs h ij ik il jk jl kl, add_mul, mul_comm (rat a b c (x (p i k)) (col i k) (col i j))]
    have := mul_self_pos.2 (pos ij (col i j) (col i k)).ne'
    linarith [(P ij ik il jk jl kl).1.1]
  · intro i j k l ij ik il jk jl kl r s t hr hs ht
    have Q := products_three (pos ij (col i j) (col i k)) (pos ij (col i j) (col i l)) (pos ik (col i k) (col i j))
      (pos ik (col i k) (col i l)) (pos il (col i l) (col i j)) (pos il (col i l) (col i k))
      (H.eqs h ij ik il jk jl kl) (H.eqs h ij il ik jl jk kl.symm) (H.eqs h ik il ij kl jk.symm jl.symm)
    refine L3 (pos ij _ _) (pos ik _ _) (pos il _ _) ?_
    have r' := col_cases i k j ik ij jk.symm r hr
    have s' := col_cases i j k ij ik jk s hs
    have t' := col_cases i j l ij il jl t ht
    rw [col_symm k j, ← col_opp i l j k il ij ik jl.symm kl.symm jk] at r'
    rw [← col_opp i l j k il ij ik jl.symm kl.symm jk] at s'
    rw [← col_opp i k j l ik ij il jk.symm kl jl] at t'
    rcases r' with rfl | rfl <;> rcases s' with rfl | rfl <;> rcases t' with rfl | rfl <;> tauto

/-- Distance one: both products are below one. -/
theorem IsQuad.direct (h : IsFrame a b c) (H : IsQuad x a b c p) (ij : i ≠ j)
    (o : ⟪x (p i j), x (p j i)⟫_ℝ = 0) : Direct (lg x a b c p) i j := by
  intro r hr
  obtain ⟨s, hs, hrs⟩ : ∃ s, s ≠ col i j ∧ r ≠ s := by
    revert r; generalize col i j = q; revert q; decide
  have e := edge_rat h ij.symm (H.mem i j ij) (H.mem j i ij.symm) o (col_symm i j) hr hs hrs
    (H.cd_ne ij _) (H.cd_ne ij.symm _)
  have := H.rat_pos ij (col i j) r; have := H.rat_pos ij.symm (col i j) r
  have := mul_pos (H.rat_pos ij (col i j) s) (H.rat_pos ij.symm (col i j) s)
  unfold lg
  rw [col_symm j i, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_nonpos (by positivity) (by linarith)

/-- Distance three: one of the products is at most one. -/
theorem IsQuad.short (h : IsFrame a b c) (H : IsQuad x a b c p) (ij : i ≠ j) {u v : E}
    (hu : InClass a b c i u) (hu' : ¬InClass a b c j u) (hv : InClass a b c j v) (hv' : ¬InClass a b c i v)
    (o1 : ⟪x (p i j), u⟫_ℝ = 0) (o2 : ⟪u, v⟫_ℝ = 0) (o3 : ⟪v, x (p j i)⟫_ℝ = 0) :
    Short (lg x a b c p) i j := by
  obtain ⟨s, t, hs, ht, hst⟩ : ∃ s t, s ≠ col i j ∧ t ≠ col i j ∧ s ≠ t := by
    generalize col i j = q; revert q; decide
  have u0 := col_coord_ne ij hu hu'
  have v0 := col_coord_ne ij.symm hv hv'
  rw [col_symm j i] at v0
  have e1 := edge_rat h ij.symm (H.mem i j ij) hu o1 (col_symm i j) hs ht hst (H.cd_ne ij _) u0
  have e2 := edge_rat h ij hu hv o2 rfl hs ht hst u0 v0
  have e3 := edge_rat h ij.symm hv (H.mem j i ij.symm) o3 (col_symm i j) hs ht hst v0 (H.cd_ne ij.symm _)
  have fin : ∀ r, r ≠ col i j →
      rat a b c (x (p i j)) (col i j) r * rat a b c (x (p j i)) (col i j) r ≤ 1 → Short (lg x a b c p) i j := by
    intro r hr hle
    refine ⟨r, hr, ?_⟩
    have := H.rat_pos ij (col i j) r; have := H.rat_pos ij.symm (col i j) r
    unfold lg
    rw [col_symm j i, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_nonpos (by positivity) hle
  rcases three_edges (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..)
    (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) e1 e2 e3 with h | h
  exacts [fin s hs h, fin t ht h]

end quad

end AlternatingPaths
