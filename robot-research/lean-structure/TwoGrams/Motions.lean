import TwoGrams.Far

/-!
# 078c, last section: several infinitesimal motions, one bisector for each right angle

READ THIS.  `motions`: the `6 + 3d` columns are linearly independent (only connectedness of the graph is used).  `squared_speed`, `ten_columns`: for one motion the column of the squared
speeds is independent of them as well.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

variable {V B L : Type*} {G : SimpleGraph V} {t : B → Fin 3 → V} {x : V → E}

theorem six_sum (f : Fin 3 × Fin 3 → ℝ) : ∑ s : Six, f s.1 = f (0, 0) + f (0, 1) + f (0, 2) + f (1, 1) + f (1, 2) + f (2, 2) := by
  have : ∑ s : Six, f s.1 = ∑ p : Fin 3 × Fin 3, if p.1 ≤ p.2 then f p else 0 := by
    rw [← Finset.sum_filter]; exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≤ p.2) (by simp) f).symm
  rw [this, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three]; ring

/-- The symmetric matrix of six coordinates. -/
noncomputable def sym (u : Six → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if h : i ≤ j then (if i = j then u ⟨(i, j), h⟩ else u ⟨(i, j), h⟩ / 2) else u ⟨(j, i), (not_le.1 h).le⟩ / 2

theorem sym_symm (u : Six → ℝ) : (sym u).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym]

theorem sym_form (u : Six → ℝ) (p : E) : bil (sym u) 0 p p = ∑ s : Six, p s.1.1 * p s.1.2 * u s := by
  have := six_sum fun q => p q.1 * p q.2 * if h : q.1 ≤ q.2 then u ⟨q, h⟩ else 0
  rw [show ∑ s : Six, p s.1.1 * p s.1.2 * u s = ∑ s : Six, p s.1.1 * p s.1.2 * (if h : s.1.1 ≤ s.1.2 then u ⟨s.1, h⟩ else 0) from Finset.sum_congr rfl fun s _ => by rw [dite_eq_left s.2], this]
  simp only [bil, inner_zero_left, Fin.sum_univ_three]
  simp [sym]; ring

theorem sym_zero {u : Six → ℝ} (h : ∀ p, bil (sym u) 0 p p = 0) : u = 0 := by
  have e : ∀ p, _ := fun p => (sym_form u p).symm.trans (h p)
  have s := fun p : E => (six_sum fun q => p q.1 * p q.2 * if h : q.1 ≤ q.2 then u ⟨q, h⟩ else 0).symm.trans
    ((Finset.sum_congr rfl fun s _ => by rw [dite_eq_left s.2]).trans (e p))
  have a := s !₂[1, 0, 0]; have b := s !₂[0, 1, 0]; have c := s !₂[0, 0, 1]
  have d := s !₂[1, 1, 0]; have f := s !₂[1, 0, 1]; have g := s !₂[0, 1, 1]
  simp at a b c d f g
  have d' : u ⟨(0, 1), by decide⟩ = 0 := by linarith
  have f' : u ⟨(0, 2), by decide⟩ = 0 := by linarith
  have g' : u ⟨(1, 2), by decide⟩ = 0 := by linarith
  funext ⟨⟨i, j⟩, ij⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd ij (by decide) | exact a | exact b | exact c | exact d' | exact f' | exact g'

/-- The angular velocity of a base. -/
theorem angular {v : V → E} (h : ∀ b, Frame (x (t b 0)) (x (t b 1)) (x (t b 2))) (base : ∀ b k l, k ≠ l → G.Adj (t b k) (t b l)) (hv : Motion G x v) (b : B) :
    ∃ ω : E, ∀ k, v (t b k) = cr ω (x (t b k)) := by
  have u := fun k => (real_inner_comm (x (t b k)) (v (t b k))).trans (hv.unit (t b k))
  obtain ⟨ω, h0, h1, h2⟩ := skew (h b) (u 0) (u 1) (u 2) (hv.right _ _ (base b 0 1 (by decide))) (hv.right _ _ (base b 0 2 (by decide))) (hv.right _ _ (base b 1 2 (by decide)))
  exact ⟨ω, fun k => by fin_cases k; exacts [h0, h1, h2]⟩

/-- **The virtual base at a right angle**: one angular velocity for both rays. -/
theorem angular_edge {x z u v : E} (ux : ⟪x, x⟫_ℝ = 1) (uz : ⟪z, z⟫_ℝ = 1) (o : ⟪x, z⟫_ℝ = 0) (xu : ⟪x, u⟫_ℝ = 0) (zv : ⟪z, v⟫_ℝ = 0) (r : ⟪u, z⟫_ℝ + ⟪x, v⟫_ℝ = 0) :
    ∃ ω : E, u = cr ω x ∧ v = cr ω z := by
  have o' := (real_inner_comm x z).trans o
  obtain ⟨ω, h1, h2, -⟩ := skew (w := cr u z + cr x v) (frame_cr ux uz o) ((real_inner_comm x u).trans xu) ((real_inner_comm z v).trans zv) (by
      rw [inner_add_left, inner_cr_cr, inner_cr_cr, ux, uz, o', o, real_inner_comm x u, xu, real_inner_comm z v, zv, real_inner_comm x v]; linarith) r
    (by rw [inner_add_right, inner_cr_left]; simp only [inner_eq]; simp [cr]; ring) (by rw [inner_add_right, inner_cr_right]; simp only [inner_eq]; simp [cr]; ring)
  exact ⟨ω, h1, h2⟩

theorem cross_velocity (b x ω : E) : ⟪b, cr x (cr ω x)⟫_ℝ = ⟪b, ω⟫_ℝ * ⟪x, x⟫_ℝ - ⟪b, x⟫_ℝ * ⟪ω, x⟫_ℝ := by simp only [inner_eq]; simp [cr]; ring

theorem cr_comb (ω p q : E) (r s : ℝ) : cr ω (r • p + s • q) = r • cr ω p + s • cr ω q := by rw [cr_add_right, cr_smul_right, cr_smul_right]

/-- `(√2)⁻¹` drops out of quadratic tests. -/
theorem root_sq : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

section
variable {d : ℕ} {v : Fin d → V → E} {X : L → E} {W : Fin d → L → E}

/-- What one bisector says: the polar form of the test. -/
theorem edge_test {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm) {β : Fin d → E} (hl : EnlargedMotions G x v X W) (k : ∀ l, bil H 0 (X l) (X l) + ∑ j, ⟪β j, cr (X l) (W j l)⟫_ℝ = 0) :
    (∀ i, bil H 0 (x i) (x i) + ∑ j, ⟪β j, cr (x i) (v j i)⟫_ℝ = 0) ∧
    ∀ i m, G.Adj i m → 2 * bil H 0 (x i) (x m) + ∑ j, (⟪β j, cr (x i) (v j m)⟫_ℝ + ⟪β j, cr (x m) (v j i)⟫_ℝ) = 0 := by
  have ray : ∀ i, bil H 0 (x i) (x i) + ∑ j, ⟪β j, cr (x i) (v j i)⟫_ℝ = 0 := fun i => by
    obtain ⟨l, h1, h2⟩ := hl.ray i
    have := k l; simp only [h1, h2] at this; exact this
  refine ⟨ray, fun i m im => ?_⟩
  have gen : ∀ i m l, ∀ s : ℝ, (s = 1 ∨ s = -1) → X l = (√2)⁻¹ • (x i + s • x m) → (∀ j, W j l = (√2)⁻¹ • (v j i + s • v j m)) →
      2 * bil H 0 (x i) (x m) + ∑ j, (⟪β j, cr (x i) (v j m)⟫_ℝ + ⟪β j, cr (x m) (v j i)⟫_ℝ) = 0 := fun i m l s hs e1 e2 => by
    have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have s0 : s ≠ 0 := by rintro rfl; norm_num at s2
    have t := k l
    have q : ∀ β p q p' q' : E, ⟪β, cr ((√2)⁻¹ • (p + s • q)) ((√2)⁻¹ • (p' + s • q'))⟫_ℝ = 1 / 2 * (⟪β, cr p p'⟫_ℝ + s * (⟪β, cr p q'⟫_ℝ + ⟪β, cr q p'⟫_ℝ) + s ^ 2 * ⟪β, cr q q'⟫_ℝ) := fun β p q p' q' => by
      rw [← root_sq]; simp only [inner_eq]; simp [cr]; ring
    simp only [e1, e2, q] at t
    rw [smul_add, smul_smul, bil_comb hH, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at t
    refine mul_left_cancel₀ s0 ?_
    linear_combination 2 * t - ray i - s ^ 2 * ray m - 2 * (bil H 0 (x i) (x i) + 2 * s * bil H 0 (x i) (x m) + s ^ 2 * bil H 0 (x m) (x m)) * root_sq
  obtain ⟨l, s, hs, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hl.bisector i m im
  · exact gen i m l s hs e1 e2
  · have := gen m i l s hs e1 e2
    rw [bil_symm hH] at this
    rw [← this]; congr 1; exact Finset.sum_congr rfl fun j _ => add_comm _ _

/-- **The relation of the text is trivial**: `xᵀHx = Σ bⱼ·(x × vⱼ(x))` on the list only for `H = 0`, `b = 0`. -/
theorem no_relation (unit : ∀ i, ‖x i‖ = 1) (right : ∀ i m, G.Adj i m → ⟪x i, x m⟫_ℝ = 0) (base : ∀ b k l, k ≠ l → G.Adj (t b k) (t b l)) (cover : ∀ i, ∃ b k, t b k = i)
    (con : G.Connected) (hv : ∀ j, Motion G x (v j)) (ind : IndependentMotions x v) (hl : EnlargedMotions G x v X W) {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm) {β : Fin d → E}
    (k : ∀ l, bil H 0 (X l) (X l) + ∑ j, ⟪β j, cr (X l) (W j l)⟫_ℝ = 0) : β = 0 ∧ ∀ p, bil H 0 p p = 0 := by
  obtain ⟨k1, k2⟩ := edge_test hH hl k
  have u := fun i => unit_inner (unit i)
  have fr : ∀ b, Frame (x (t b 0)) (x (t b 1)) (x (t b 2)) := fun b =>
    ⟨⟨u _, u _, u _⟩, right _ _ (base b 0 1 (by decide)), right _ _ (base b 0 2 (by decide)), right _ _ (base b 1 2 (by decide))⟩
  choose ω hω using fun b => fun j => angular fr base (hv j) b
  -- the form that vanishes on every original base
  let q : (Fin d → E) → E → ℝ := fun ω p => bil H 0 p p + ∑ j, (⟪β j, ω j⟫_ℝ * ⟪p, p⟫_ℝ - ⟪β j, p⟫_ℝ * ⟪ω j, p⟫_ℝ)
  have pol : ∀ (ω : Fin d → E) (r s : ℝ) (p p' : E), q ω (r • p + s • p') = r ^ 2 * q ω p + s ^ 2 * q ω p' + r * s * (2 * bil H 0 p p' + ∑ j, (⟪β j, cr p (cr (ω j) p')⟫_ℝ + ⟪β j, cr p' (cr (ω j) p)⟫_ℝ)) :=
    fun ω r s p p' => by
      have e : ∀ j, ⟪β j, ω j⟫_ℝ * ⟪r • p + s • p', r • p + s • p'⟫_ℝ - ⟪β j, r • p + s • p'⟫_ℝ * ⟪ω j, r • p + s • p'⟫_ℝ = r ^ 2 * (⟪β j, ω j⟫_ℝ * ⟪p, p⟫_ℝ - ⟪β j, p⟫_ℝ * ⟪ω j, p⟫_ℝ) +
          s ^ 2 * (⟪β j, ω j⟫_ℝ * ⟪p', p'⟫_ℝ - ⟪β j, p'⟫_ℝ * ⟪ω j, p'⟫_ℝ) + r * s * (⟪β j, cr p (cr (ω j) p')⟫_ℝ + ⟪β j, cr p' (cr (ω j) p)⟫_ℝ) := fun j => by
        simp only [inner_eq]; simp [cr]; ring
      simp only [q, e, Finset.sum_add_distrib, ← Finset.mul_sum, bil_comb hH]; ring
  have ax : ∀ (ω : Fin d → E) i, (∀ j, v j i = cr (ω j) (x i)) → q ω (x i) = 0 := fun ω i e => by
    rw [← k1 i]; simp only [q, e, cross_velocity]
  have ed : ∀ (ω : Fin d → E) i m, G.Adj i m → (∀ j, v j i = cr (ω j) (x i)) → (∀ j, v j m = cr (ω j) (x m)) → ∀ r s : ℝ, q ω (r • x i + s • x m) = 0 := fun ω i m im e e' r s => by
    have := k2 i m im
    simp only [e, e'] at this
    rw [pol, ax ω i e, ax ω m e', this]; ring
  have zero : ∀ b p, q (ω b) p = 0 := fun b p => by
    have e01 := ed (ω b) _ _ (base b 0 1 (by decide)) (fun j => hω b j 0) fun j => hω b j 1
    have e02 := ed (ω b) _ _ (base b 0 2 (by decide)) (fun j => hω b j 0) fun j => hω b j 2
    have e12 := ed (ω b) _ _ (base b 1 2 (by decide)) (fun j => hω b j 1) fun j => hω b j 2
    -- a quadratic form that vanishes on the three planes
    have add : ∀ p p' p'' : E, q (ω b) (p + p' + p'') = q (ω b) (p + p') + q (ω b) (p + p'') + q (ω b) (p' + p'') - q (ω b) p - q (ω b) p' - q (ω b) p'' := fun p p' p'' => by
      have e : ∀ j, ⟪β j, ω b j⟫_ℝ * ⟪p + p' + p'', p + p' + p''⟫_ℝ - ⟪β j, p + p' + p''⟫_ℝ * ⟪ω b j, p + p' + p''⟫_ℝ =
          (⟪β j, ω b j⟫_ℝ * ⟪p + p', p + p'⟫_ℝ - ⟪β j, p + p'⟫_ℝ * ⟪ω b j, p + p'⟫_ℝ) + (⟪β j, ω b j⟫_ℝ * ⟪p + p'', p + p''⟫_ℝ - ⟪β j, p + p''⟫_ℝ * ⟪ω b j, p + p''⟫_ℝ) +
          (⟪β j, ω b j⟫_ℝ * ⟪p' + p'', p' + p''⟫_ℝ - ⟪β j, p' + p''⟫_ℝ * ⟪ω b j, p' + p''⟫_ℝ) - (⟪β j, ω b j⟫_ℝ * ⟪p, p⟫_ℝ - ⟪β j, p⟫_ℝ * ⟪ω b j, p⟫_ℝ) -
          (⟪β j, ω b j⟫_ℝ * ⟪p', p'⟫_ℝ - ⟪β j, p'⟫_ℝ * ⟪ω b j, p'⟫_ℝ) - (⟪β j, ω b j⟫_ℝ * ⟪p'', p''⟫_ℝ - ⟪β j, p''⟫_ℝ * ⟪ω b j, p''⟫_ℝ) := fun j => by
        simp only [inner_add_left, inner_add_right]; ring
      have eb : bil H 0 (p + p' + p'') (p + p' + p'') = bil H 0 (p + p') (p + p') + bil H 0 (p + p'') (p + p'') + bil H 0 (p' + p'') (p' + p'') - bil H 0 p p - bil H 0 p' p' - bil H 0 p'' p'' := by
        simp only [bil, inner_zero_left, Fin.sum_univ_three, PiLp.add_apply]; ring
      have e2 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => e j
      simp only [q]; rw [e2, eb]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    have z0 := fun r : ℝ => e01 r 0; have z1 := fun r : ℝ => e01 0 r; have z2 := fun r : ℝ => e02 0 r
    simp only [zero_smul, add_zero, zero_add] at z0 z1 z2
    rw [(fr b).expand p, add, e01, e02, e12, z0, z1, z2]; ring
  -- a right angle links the two bases at its ends
  have link : ∀ b n b' n', G.Adj (t b n) (t b' n') → ∀ c, ∑ j, β j c • ω b j = ∑ j, β j c • ω b' j := by
    have half : ∀ b n b' n' (τ : Fin d → E), G.Adj (t b n) (t b' n') → (∀ j, v j (t b n) = cr (τ j) (x (t b n))) → (∀ j, v j (t b' n') = cr (τ j) (x (t b' n'))) →
        ∀ c, ∑ j, β j c • ω b j = ∑ j, β j c • τ j := fun b n b' n' τ e e1 e2 c => by
      set X₀ := x (t b n) with hX
      set Z₀ := x (t b' n') with hZ
      have o : ⟪X₀, Z₀⟫_ℝ = 0 := right _ _ e
      have par : ∀ (b : B) n, (∀ j, v j (t b n) = cr (τ j) (x (t b n))) → ∀ j, τ j = ω b j + ⟪x (t b n), τ j - ω b j⟫_ℝ • x (t b n) := fun b n e j => by
        have z : cr (τ j - ω b j) (x (t b n)) = 0 := by
          have : cr (τ j - ω b j) (x (t b n)) = cr (τ j) (x (t b n)) - cr (ω b j) (x (t b n)) := by ext i; fin_cases i <;> simp [cr] <;> ring
          rw [this, ← e j, ← hω b j n, sub_self]
        have k : cr (x (t b n)) (cr (τ j - ω b j) (x (t b n))) = ⟪x (t b n), x (t b n)⟫_ℝ • (τ j - ω b j) - ⟪x (t b n), τ j - ω b j⟫_ℝ • x (t b n) := by
          simp only [inner_eq]; ext i; fin_cases i <;> simp [cr] <;> ring
        rw [z, u, one_smul] at k
        have z' : cr (x (t b n)) (0 : E) = 0 := by ext i; fin_cases i <;> simp [cr]
        rw [z'] at k
        rw [← sub_eq_zero.1 k.symm]; abel
      -- the difference of the two forms
      have dif : ∀ (b : B) n, (∀ j, v j (t b n) = cr (τ j) (x (t b n))) → ∃ δ : E, (∀ c, δ c = ∑ j, ⟪x (t b n), τ j - ω b j⟫_ℝ * β j c) ∧
          ∀ p, q τ p = ⟪δ, x (t b n)⟫_ℝ * ⟪p, p⟫_ℝ - ⟪δ, p⟫_ℝ * ⟪x (t b n), p⟫_ℝ := fun b n e => by
        refine ⟨∑ j, ⟪x (t b n), τ j - ω b j⟫_ℝ • β j, fun c => by simp, fun p => ?_⟩
        have z := zero b p
        have e' : ∀ j, ⟪β j, τ j⟫_ℝ * ⟪p, p⟫_ℝ - ⟪β j, p⟫_ℝ * ⟪τ j, p⟫_ℝ = (⟪β j, ω b j⟫_ℝ * ⟪p, p⟫_ℝ - ⟪β j, p⟫_ℝ * ⟪ω b j, p⟫_ℝ) +
            (⟪x (t b n), τ j - ω b j⟫_ℝ * ⟪β j, x (t b n)⟫_ℝ * ⟪p, p⟫_ℝ - ⟪x (t b n), τ j - ω b j⟫_ℝ * ⟪β j, p⟫_ℝ * ⟪x (t b n), p⟫_ℝ) := fun j => by
          generalize hr : ⟪x (t b n), τ j - ω b j⟫_ℝ = r
          have := par b n e j
          rw [hr] at this
          rw [this, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left]; ring
        have q' : q τ p = q (ω b) p + (∑ j, ⟪x (t b n), τ j - ω b j⟫_ℝ * ⟪β j, x (t b n)⟫_ℝ) * ⟪p, p⟫_ℝ - (∑ j, ⟪x (t b n), τ j - ω b j⟫_ℝ * ⟪β j, p⟫_ℝ) * ⟪x (t b n), p⟫_ℝ := by
          have e2 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => e' j
          simp only [q]; rw [e2]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]; ring
        rw [q', z, sum_inner, sum_inner]
        simp only [real_inner_smul_left]; ring
      obtain ⟨δ, hδ, d1⟩ := dif b n e1
      obtain ⟨δ', -, d2⟩ := dif b' n' e2
      rw [← hX] at d1; rw [← hZ] at d2
      have ux : ⟪X₀, X₀⟫_ℝ = 1 := u _
      have uz : ⟪Z₀, Z₀⟫_ℝ = 1 := u _
      have o' : ⟪Z₀, X₀⟫_ℝ = 0 := (real_inner_comm _ _).trans o
      have pl : ∀ r s : ℝ, q τ (r • X₀ + s • Z₀) = 0 := ed τ _ _ e e1 e2
      have a1 : ⟪δ, X₀⟫_ℝ = 0 := by have := pl 0 1; rw [zero_smul, zero_add, one_smul, d1, uz, o] at this; linarith
      have a2 : ⟪δ', Z₀⟫_ℝ = 0 := by have := pl 1 0; rw [zero_smul, add_zero, one_smul, d2, ux, o'] at this; linarith
      have a3 : ⟪δ, Z₀⟫_ℝ = 0 := by
        have := pl 1 1
        rw [one_smul, one_smul, d1] at this; simp only [inner_add_right, a1, ux, o] at this; linarith
      have a4 : ⟪δ, cr X₀ Z₀⟫_ℝ = 0 := by
        have e := (d1 (X₀ + cr X₀ Z₀)).symm.trans (d2 _)
        have i1 : ⟪X₀, cr X₀ Z₀⟫_ℝ = 0 := inner_cr_left _ _
        have i2 : ⟪Z₀, cr X₀ Z₀⟫_ℝ = 0 := inner_cr_right _ _
        rw [a1, a2, inner_add_right δ, inner_add_right X₀, inner_add_right Z₀, a1, ux, o', i1, i2] at e
        linarith
      have d0 : δ = 0 := by
        rw [(frame_cr ux uz o).expand δ, real_inner_comm δ X₀, real_inner_comm δ Z₀, real_inner_comm δ (cr X₀ Z₀), a1, a3, a4]; simp
      have key : ∀ j, β j c • τ j = β j c • ω b j + (⟪X₀, τ j - ω b j⟫_ℝ * β j c) • X₀ := fun j => by
        conv_lhs => rw [par b n e1 j]
        rw [smul_add, smul_smul, mul_comm (β j c)]
      rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, ← Finset.sum_smul, ← hδ, d0]; simp
    intro b n b' n' e c
    have e' := fun j => angular_edge (u _) (u _) (right _ _ e) ((hv j).unit _) ((hv j).unit _) ((hv j).right _ _ e)
    choose τ h1 h2 using e'
    rw [half b n b' n' τ e h1 h2 c, half b' n' b n τ e.symm h2 h1 c]
  obtain ⟨i₀⟩ := con.nonempty
  obtain ⟨b₀, n₀, e₀⟩ := cover i₀
  have all : ∀ b c, ∑ j, β j c • ω b₀ j = ∑ j, β j c • ω b j := fun b c => by
    have reach : ∀ i, Relation.ReflTransGen G.Adj i₀ i → ∀ b n, t b n = i → ∑ j, β j c • ω b₀ j = ∑ j, β j c • ω b j := fun i p => by
      induction p with
      | refl =>
        intro b n e
        -- a third ray links two bases with a common ray
        have m : G.Adj (t b (n + 1)) (t b n) := base b _ _ (by fin_cases n <;> decide)
        rw [link b₀ n₀ b (n + 1) (by rw [e₀, ← e]; exact m.symm) c]
      | @tail p r _ pr ih =>
        intro b n e
        obtain ⟨b', n', e'⟩ := cover p
        rw [ih b' n' e', link b' n' b n (by rw [e, e']; exact pr) c]
    exact reach _ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (con.preconnected i₀ (t b 0))) b 0 rfl
  have β0 : β = 0 := by
    have z : ∀ c, (fun j => β j c) = 0 := fun c => ind _ ⟨∑ j, β j c • ω b₀ j, fun i => by
      obtain ⟨b, n, rfl⟩ := cover i
      rw [all b c]
      have lin : ∀ (f : Fin d → E) p, cr (∑ j, f j) p = ∑ j, cr (f j) p := fun f p => by
        have : ∀ f : Fin d → E, cr (∑ j, f j) p = -cr p (∑ j, f j) := fun f => by ext i; fin_cases i <;> simp [cr] <;> ring
        rw [this]
        have m := map_sum ({ toFun := cr p, map_add' := cr_add_right _, map_smul' := fun r q => cr_smul_right _ q r } : E →ₗ[ℝ] E) f Finset.univ
        change cr p (∑ j, f j) = ∑ j, cr p (f j) at m
        rw [m, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ext i; fin_cases i <;> simp [cr] <;> ring
      rw [lin]
      exact Finset.sum_congr rfl fun j _ => by rw [hω b j n, cr_smul_left]⟩
    funext j; ext c; exact congrFun (z c) j
  exact ⟨β0, fun p => by have := zero b₀ p; simpa [q, β0] using this⟩

/-- **078c, a many-parameter consequence**: for `d` infinitesimal motions, linearly independent modulo common rotations, the `6 + 3d` columns are linearly independent: the matrix has rank
`6 + 3d`.  Only connectedness is used, and rays may coincide. -/
theorem motions [Fintype L] (unit : ∀ i, ‖x i‖ = 1) (right : ∀ i m, G.Adj i m → ⟪x i, x m⟫_ℝ = 0) (base : ∀ b k l, k ≠ l → G.Adj (t b k) (t b l)) (cover : ∀ i, ∃ b k, t b k = i)
    (con : G.Connected) (hv : ∀ j, Motion G x (v j)) (ind : IndependentMotions x v) (hl : EnlargedMotions G x v X W) :
    LinearIndependent ℝ (columns X W).col ∧ (columns X W).rank = 6 + 3 * d := by
  classical
  have ker : ∀ u, (columns X W).mulVec u = 0 → u = 0 := fun u hu => by
    let β : Fin d → E := fun j => WithLp.toLp 2 fun c => u (Sum.inr (j, c))
    obtain ⟨h1, h2⟩ := no_relation unit right base cover con hv ind hl (sym_symm fun s => u (Sum.inl s)) (β := β) fun l => by
      have := congrFun hu l
      change ∑ o, columns X W l o * u o = 0 at this
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at this
      rw [sym_form, ← this]; congr 1
    have z := sym_zero h2
    funext o
    rcases o with s | ⟨j, c⟩
    · exact congrFun z s
    · exact congrArg (fun p : E => p c) (congrFun h1 j)
  refine ⟨Matrix.mulVec_injective_iff.1 ((injective_iff_map_eq_zero (columns X W).mulVecLin).2 ker), ?_⟩
  rw [rank_of_inj _ ker, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, show Fintype.card Six = 6 from rfl]

end

end TwoGrams
