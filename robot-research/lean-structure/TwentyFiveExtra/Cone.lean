import TwentyFiveExtra.Plane
import BowtieWings.Simplex

/-!
# The part of the unit ball in a cone over a pentagon

`tight`: move the half-planes in until each of them touches the polygon, with a corner of the coordinates inside.  `cover`: then the polygon is covered by
the triangles over its five sides.  `cone_volume`: the cone over the polygon, up to height 1, has volume at most `(∑ g)² / (6 qq)`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace TwentyFiveExtra

open TriangleRules (E)
open Polygon (Frame)
open BowtieWings (Splx flip_preserving coord_null exists_basis)

variable {X Y : Fin 5 → ℝ}

theorem tight (hD : ∀ k, 0 < cr X Y k (k + 1)) (hX : ∑ k, X k = 0) (hY : ∑ k, Y k = 0) (g : Fin 5 → ℝ) (w₀ : ℝ × ℝ)
    (h₀ : ∀ k, X k * w₀.1 + Y k * w₀.2 ≤ g k) :
    ∃ (O : ℝ × ℝ) (G : Fin 5 → ℝ), (∀ k, 0 ≤ G k) ∧ ∑ k, G k ≤ ∑ k, g k ∧ (∀ k, 0 ≤ len X Y G k) ∧
      ∀ w : ℝ × ℝ, (∀ k, X k * w.1 + Y k * w.2 ≤ g k) → ∀ k, X k * (w.1 - O.1) + Y k * (w.2 - O.2) ≤ G k := by
  let P : Set (ℝ × ℝ) := {w | ∀ k, X k * w.1 + Y k * w.2 ≤ g k}
  have lo : ∀ w ∈ P, ∀ k, g k - ∑ j, g j ≤ X k * w.1 + Y k * w.2 := fun w hw k => by
    have e : ∑ j, (g j - (X j * w.1 + Y j * w.2)) = ∑ j, g j := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hX, hY]; ring
    have := Finset.single_le_sum (f := fun j => g j - (X j * w.1 + Y j * w.2)) (fun j _ => sub_nonneg.2 (hw j)) (Finset.mem_univ k)
    linarith
  have cP : IsCompact P := by
    let f : ℝ × ℝ → ℝ × ℝ := fun s => ((Y 1 * s.1 - Y 0 * s.2) / cr X Y 0 1, (X 0 * s.2 - X 1 * s.1) / cr X Y 0 1)
    have cf : Continuous f := by fun_prop
    have cK : IsCompact ((Icc (g 0 - ∑ j, g j) (g 0)) ×ˢ (Icc (g 1 - ∑ j, g j) (g 1))) := isCompact_Icc.prod isCompact_Icc
    refine (cK.image cf).of_isClosed_subset ?_ fun w hw => ?_
    · have : P = ⋂ k, {w : ℝ × ℝ | X k * w.1 + Y k * w.2 ≤ g k} := by ext w; simp [P]
      rw [this]; exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
    · refine ⟨(X 0 * w.1 + Y 0 * w.2, X 1 * w.1 + Y 1 * w.2), ⟨⟨lo w hw 0, hw 0⟩, ⟨lo w hw 1, hw 1⟩⟩, ?_⟩
      have : cr X Y 0 1 ≠ 0 := (hD 0).ne'
      ext <;> simp only [f] <;> rw [div_eq_iff this] <;> unfold cr <;> ring
  have M : ∀ k, ∃ w ∈ P, ∀ w' ∈ P, X k * w'.1 + Y k * w'.2 ≤ X k * w.1 + Y k * w.2 := fun k => by
    obtain ⟨w, hw, h⟩ := cP.exists_isMaxOn ⟨w₀, h₀⟩ (f := fun w => X k * w.1 + Y k * w.2) (by fun_prop)
    exact ⟨w, hw, fun w' hw' => h hw'⟩
  choose m hm hmax using M
  refine ⟨w₀, fun k => X k * ((m k).1 - w₀.1) + Y k * ((m k).2 - w₀.2), fun k => ?_, ?_, fun k => ?_, fun w hw k => ?_⟩
  · have := hmax k w₀ h₀; simp only; linarith
  · have e : ∑ k, (X k * ((m k).1 - w₀.1) + Y k * ((m k).2 - w₀.2)) = ∑ k, (X k * (m k).1 + Y k * (m k).2) := by
      have : ∀ k, X k * ((m k).1 - w₀.1) + Y k * ((m k).2 - w₀.2) = (X k * (m k).1 + Y k * (m k).2) - X k * w₀.1 - Y k * w₀.2 := fun k => by ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hX, hY]; ring
    rw [e]; exact Finset.sum_le_sum fun k _ => hm k k
  · have h1 := hD k
    have h2 := hD (k - 1); rw [sub_add_cancel] at h2
    refine div_nonneg ?_ (mul_pos h2 h1).le
    have a1 := hmax (k + 1) (m k) (hm k)
    have a2 := hmax (k - 1) (m k) (hm k)
    have b1 := mul_le_mul_of_nonneg_right a1 h2.le
    have b2 := mul_le_mul_of_nonneg_right a2 h1.le
    unfold cr at *
    nlinarith [b1, b2]
  · have := hmax k w hw; simp only; linarith

/-- A polygon whose sides have nonnegative lengths is covered by the triangles over its sides. -/
theorem cover (hD : ∀ k, 0 < cr X Y k (k + 1)) (hX : ∑ k, X k = 0) (hY : ∑ k, Y k = 0) {G : Fin 5 → ℝ} (h0 : ∀ k, 0 ≤ G k)
    (hl : ∀ k, 0 ≤ len X Y G k) (a b : ℝ) (h : ∀ k, X k * a + Y k * b ≤ G k) :
    ∃ (k : Fin 5) (β γ : ℝ), 0 ≤ β ∧ 0 ≤ γ ∧ β + γ ≤ 1 ∧ a = β * pX Y X G (k - 1) + γ * pX Y X G k ∧ b = β * pY Y X G (k - 1) + γ * pY Y X G k := by
  by_cases hz : ∀ k, X k * a + Y k * b ≤ 0
  · -- the point is the origin
    have s : ∑ k, (X k * a + Y k * b) = 0 := by simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hX, hY]; ring
    have z := (Finset.sum_eq_zero_iff_of_nonpos fun k _ => hz k).1 s
    have z0 := z 0 (Finset.mem_univ _)
    have z1 := z 1 (Finset.mem_univ _)
    have d : cr X Y 0 1 ≠ 0 := (hD 0).ne'
    have a0 : a = 0 := by
      have : cr X Y 0 1 * a = 0 := by unfold cr; linear_combination Y 1 * z0 - Y 0 * z1
      exact (mul_eq_zero.1 this).resolve_left d
    have b0 : b = 0 := by
      have : cr X Y 0 1 * b = 0 := by unfold cr; linear_combination X 0 * z1 - X 1 * z0
      exact (mul_eq_zero.1 this).resolve_left d
    exact ⟨0, 0, 0, le_rfl, le_rfl, by norm_num, by rw [a0]; ring, by rw [b0]; ring⟩
  push Not at hz
  obtain ⟨k₀, hk₀⟩ := hz
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => (X k * a + Y k * b) / G k) ⟨k₀, Finset.mem_univ _⟩
  have G0 : 0 < G k₀ := hk₀.trans_le (h k₀)
  have m0 : 0 < (X k * a + Y k * b) / G k := (div_pos hk₀ G0).trans_le (hk k₀ (Finset.mem_univ _))
  have Gk : 0 < G k := lt_of_le_of_ne (h0 k) fun e => by rw [← e, div_zero] at m0; exact lt_irrefl _ m0
  set m := (X k * a + Y k * b) / G k with hm
  have m1 : m ≤ 1 := (div_le_one Gk).2 (h k)
  have ek : X k * a + Y k * b = m * G k := by rw [hm]; field_simp
  have ej : ∀ j, X j * a + Y j * b ≤ m * G j := fun j => by
    rcases (h0 j).eq_or_lt with e | e
    · have := h j; rw [← e] at this ⊢; linarith
    · have := hk j (Finset.mem_univ _); rwa [div_le_iff₀ e] at this
  clear_value m
  have d1 := hD k
  have d2 := hD (k - 1); rw [sub_add_cancel] at d2
  obtain ⟨s1, s2⟩ := step hD G k
  -- the place on the side
  let σ := (m * G (k + 1) - (X (k + 1) * a + Y (k + 1) * b)) / cr X Y k (k + 1)
  have σ0 : 0 ≤ σ := div_nonneg (by linarith [ej (k + 1)]) d1.le
  have ea : a = m * pX Y X G k + σ * Y k := by
    simp only [σ, pX]; rw [← mul_div_assoc, div_mul_eq_mul_div, ← add_div, eq_div_iff d1.ne']; unfold cr; linear_combination Y (k + 1) * ek
  have eb : b = m * pY Y X G k - σ * X k := by
    simp only [σ, pY]; rw [← mul_div_assoc, div_mul_eq_mul_div, ← sub_div, eq_div_iff d1.ne']; unfold cr; linear_combination -X (k + 1) * ek
  have σ1 : σ ≤ m * len X Y G k := by
    have e : m * G (k - 1) - (X (k - 1) * a + Y (k - 1) * b) = (m * len X Y G k - σ) * cr X Y (k - 1) k := by
      have c1 : X (k - 1) * pX Y X G (k - 1) + Y (k - 1) * pY Y X G (k - 1) = G (k - 1) := by
        unfold pX pY; rw [sub_add_cancel, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff d2.ne']; unfold cr; ring
      rw [ea, eb]; unfold cr
      linear_combination (-m) * c1 - m * X (k - 1) * s1 - m * Y (k - 1) * s2
    have : 0 ≤ (m * len X Y G k - σ) * cr X Y (k - 1) k := by rw [← e]; linarith [ej (k - 1)]
    linarith [nonneg_of_mul_nonneg_left this d2]
  have ef : ∃ β, 0 ≤ β ∧ β ≤ m ∧ σ = β * len X Y G k := by
    rcases (hl k).eq_or_lt with e | e
    · exact ⟨0, le_rfl, m0.le, by rw [← e] at σ1 ⊢; linarith⟩
    · exact ⟨σ / len X Y G k, div_nonneg σ0 e.le, (div_le_iff₀ e).2 σ1, by field_simp⟩
  obtain ⟨β, b0, b1, eσ⟩ := ef
  refine ⟨k, β, m - β, b0, by linarith, by linarith, ?_, ?_⟩
  · rw [ea, eσ]; linear_combination β * s1
  · rw [eb, eσ]; linear_combination β * s2

/-- The closed simplex. -/
def Cls : Set (Fin 3 → ℝ) := {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1}

lemma vol_Cls : volume Cls ≤ ENNReal.ofReal (1 / 6) := by
  let T : Set (Fin 3 → ℝ) := {q | (∀ i, 0 < q i) ∧ ∑ i, q i ≤ 1}
  have mT : MeasurableSet T := by
    simp only [T, ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))
  have oct : volume {q : Fin 3 → ℝ | ∑ i, |q i| ≤ 1} = ENNReal.ofReal (4 / 3) := by
    have h := MeasureTheory.volume_sum_rpow_le (Fin 3) (p := 1) le_rfl 1
    simp only [Real.rpow_one, div_one, Real.rpow_natCast, ENNReal.ofReal_one, one_pow, one_mul] at h
    rw [h]; congr 1
    have g4 : Real.Gamma ((3:ℕ) + 1) = 6 := by rw [Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
    have g2 : Real.Gamma (1 + 1) = 1 := by norm_num
    rw [Fintype.card_fin, g4, g2]; norm_num
  let F : (Fin 3 → Bool) → Set (Fin 3 → ℝ) := fun σ => (fun q : Fin 3 → ℝ => fun i => if σ i then q i else -q i) ⁻¹' T
  have mF : ∀ σ, MeasurableSet (F σ) := fun σ => (flip_preserving σ).measurable mT
  have dis : Pairwise (Function.onFun Disjoint F) := fun σ τ hne => by
    rw [Function.onFun, Set.disjoint_left]
    intro q h1 h2
    refine hne (funext fun i => ?_)
    have a := h1.1 i
    have b := h2.1 i
    simp only at a b
    cases hs : σ i <;> cases ht : τ i <;> simp_all <;> linarith
  have sub : (⋃ σ, F σ) ⊆ {q : Fin 3 → ℝ | ∑ i, |q i| ≤ 1} := iUnion_subset fun σ q hq => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hq.2
    have := hq.1 i
    simp only at this ⊢
    cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ite_true, ite_false] at this ⊢
    · exact abs_of_neg (by linarith)
    · exact abs_of_pos this
  have h := measure_mono (μ := volume) sub
  rw [measure_iUnion dis mF, oct, tsum_fintype] at h
  simp only [F, fun σ => (flip_preserving σ).measure_preimage mT.nullMeasurableSet, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul] at h
  have hT : volume T ≤ ENNReal.ofReal (1 / 6) := by
    have e : ENNReal.ofReal (4 / 3) = 8 * ENNReal.ofReal (1 / 6) := by
      rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [e] at h; norm_num at h
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h
  have c : Cls ⊆ T ∪ ⋃ i : Fin 3, {q | q i = 0} := fun q hq => by
    by_cases h : ∃ i, q i = 0
    · obtain ⟨i, hi⟩ := h; exact Or.inr (mem_iUnion.2 ⟨i, hi⟩)
    · push Not at h; exact Or.inl ⟨fun i => lt_of_le_of_ne (hq.1 i) (h i).symm, hq.2⟩
  refine (measure_mono c).trans ((measure_union_le _ _).trans ?_)
  rw [measure_iUnion_null coord_null, add_zero]; exact hT

/-- The simplex with the corners `0` and three points at height 1. -/
lemma vol_tetra {e f₁ f₂ : E} (h : Frame e f₁ f₂) (y t : Fin 3 → ℝ) :
    volume {p : E | ∃ q ∈ Cls, p = ∑ i, q i • BowtieWings.pt e f₁ f₂ (y i) (t i)} ≤
      ENNReal.ofReal (|(y 1 - y 0) * (t 2 - t 0) - (y 2 - y 0) * (t 1 - t 0)| / 6) := by
  obtain ⟨B, rfl, rfl, rfl⟩ := exists_basis h
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; y 0, y 1, y 2; t 0, t 1, t 2]
  let L : E →ₗ[ℝ] E := Matrix.toLin B.toBasis B.toBasis M
  have dL : LinearMap.det L = (y 1 - y 0) * (t 2 - t 0) - (y 2 - y 0) * (t 1 - t 0) := by
    rw [LinearMap.det_toLin, Matrix.det_fin_three]; simp [M]; ring
  let S : Set E := {q | WithLp.ofLp (B.repr q) ∈ Cls}
  have LB : ∀ q, L q = ∑ i, B.repr q i • BowtieWings.pt (B 0) (B 1) (B 2) (y i) (t i) := fun q => by
    conv_lhs => rw [← B.sum_repr q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Matrix.toLin_self B.toBasis B.toBasis M j
    simp only [OrthonormalBasis.coe_toBasis] at this
    rw [map_smul, this, Fin.sum_univ_three]
    fin_cases j <;> simp [M, BowtieWings.pt]
  have mC : MeasurableSet Cls := by
    unfold Cls; rw [ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))
  have vS : volume S = volume Cls :=
    ((PiLp.volume_preserving_ofLp (Fin 3)).comp B.measurePreserving_repr).measure_preimage mC.nullMeasurableSet
  have sub : {p : E | ∃ q ∈ Cls, p = ∑ i, q i • BowtieWings.pt (B 0) (B 1) (B 2) (y i) (t i)} ⊆ L '' S := by
    rintro p ⟨q, hq, rfl⟩
    refine ⟨B.repr.symm (WithLp.toLp 2 q), ?_, ?_⟩
    · show WithLp.ofLp (B.repr (B.repr.symm _)) ∈ Cls; rw [LinearIsometryEquiv.apply_symm_apply]; exact hq
    · rw [LB, LinearIsometryEquiv.apply_symm_apply]
  refine (measure_mono sub).trans ?_
  rw [Measure.addHaar_image_linearMap, vS, dL, div_eq_mul_one_div, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right vol_Cls _

/-- **The cone over a pentagon**, up to height 1. -/
theorem cone_volume {e f₁ f₂ : E} (h : Frame e f₁ f₂) (hD : ∀ k, 0 < cr X Y k (k + 1)) (hX : ∑ k, X k = 0) (hY : ∑ k, Y k = 0)
    (hE : ∃ k, 0 ≤ cr X Y k (k + 2)) (hq : 0 < qq X Y) (g : Fin 5 → ℝ) {A : Set E}
    (hA : ∀ p ∈ A, (0 < ⟪p, e⟫_ℝ ∧ ⟪p, e⟫_ℝ ≤ 1) ∧ ∀ k, X k * ⟪p, f₁⟫_ℝ + Y k * ⟪p, f₂⟫_ℝ ≤ g k * ⟪p, e⟫_ℝ) (ne : A.Nonempty) :
    0 ≤ ∑ k, g k ∧ volume A ≤ ENNReal.ofReal ((∑ k, g k) ^ 2 / (6 * qq X Y)) := by
  have dv : ∀ p ∈ A, ∀ k, X k * (⟪p, f₁⟫_ℝ / ⟪p, e⟫_ℝ) + Y k * (⟪p, f₂⟫_ℝ / ⟪p, e⟫_ℝ) ≤ g k := fun p hp k => by
    obtain ⟨⟨p0, -⟩, hk⟩ := hA p hp
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ p0]; exact hk k
  obtain ⟨p₀, hp₀⟩ := ne
  obtain ⟨O, G, G0, Gg, lG, hG⟩ := tight hD hX hY g (_, _) (dv p₀ hp₀)
  have S0 : 0 ≤ ∑ k, G k := Finset.sum_nonneg fun k _ => G0 k
  refine ⟨S0.trans Gg, ?_⟩
  let yy : Fin 5 → Fin 3 → ℝ := fun k => ![O.1, O.1 + pX Y X G (k - 1), O.1 + pX Y X G k]
  let tt : Fin 5 → Fin 3 → ℝ := fun k => ![O.2, O.2 + pY Y X G (k - 1), O.2 + pY Y X G k]
  have sub : A ⊆ ⋃ k, {p : E | ∃ q ∈ Cls, p = ∑ i, q i • BowtieWings.pt e f₁ f₂ (yy k i) (tt k i)} := fun p hp => by
    obtain ⟨⟨p0, p1⟩, -⟩ := hA p hp
    obtain ⟨k, β, γ, b0, c0, bc, ea, eb⟩ := cover hD hX hY G0 lG _ _ (hG (_, _) (dv p hp))
    refine mem_iUnion.2 ⟨k, ![⟪p, e⟫_ℝ * (1 - β - γ), ⟪p, e⟫_ℝ * β, ⟪p, e⟫_ℝ * γ], ⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i
      · exact mul_nonneg p0.le (by linarith)
      · exact mul_nonneg p0.le b0
      · exact mul_nonneg p0.le c0
    · rw [Fin.sum_univ_three]; simp; linarith
    · obtain ⟨B, rfl, rfl, rfl⟩ := exists_basis h
      have r : p = ⟪p, B 0⟫_ℝ • B 0 + ⟪p, B 1⟫_ℝ • B 1 + ⟪p, B 2⟫_ℝ • B 2 := by
        conv_lhs => rw [← B.sum_repr p, Fin.sum_univ_three]
        simp only [B.repr_apply_apply, real_inner_comm]
      simp only at ea eb
      have e1 : ⟪p, B 1⟫_ℝ = ⟪p, B 0⟫_ℝ * (O.1 + (β * pX Y X G (k - 1) + γ * pX Y X G k)) := by rw [← ea]; field_simp; ring
      have e2 : ⟪p, B 2⟫_ℝ = ⟪p, B 0⟫_ℝ * (O.2 + (β * pY Y X G (k - 1) + γ * pY Y X G k)) := by rw [← eb]; field_simp; ring
      conv_lhs => rw [r, e1, e2]
      rw [Fin.sum_univ_three]
      simp only [BowtieWings.pt, yy, tt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module
  have area : ∀ k, |(yy k 1 - yy k 0) * (tt k 2 - tt k 0) - (yy k 2 - yy k 0) * (tt k 1 - tt k 0)| = G k * len X Y G k := fun k => by
    obtain ⟨s1, s2⟩ := step hD G k
    have c1 : X k * pX Y X G k + Y k * pY Y X G k = G k := by
      unfold pX pY; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff (hD k).ne']; unfold cr; ring
    rw [← abs_of_nonneg (mul_nonneg (G0 k) (lG k))]; congr 1
    simp only [yy, tt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination len X Y G k * c1 - pY Y X G k * s1 + pX Y X G k * s2
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ => vol_tetra h (yy k) (tt k)).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [area]
  rw [← Finset.sum_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  have mk := minkowski hD hX hY hE G
  nlinarith [pow_le_pow_left₀ S0 Gg 2]

end TwentyFiveExtra
