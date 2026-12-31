import OddTransversal.Roots
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Algebra.CharP.Two

/-! # Section 3 of 070: the pairs with the largest denominator -/

open scoped InnerProductSpace
open TriangleRules CosineField SignField IsLocalRing

namespace OddTransversal

variable {V : Type} {x : V → E} {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-! ### Extension of the valuation to the real numbers -/

/-- Every valuation of a subfield of `ℝ` is dominated by a valuation ring of `ℝ`. -/
theorem exists_place {F : Subfield ℝ} (ν : Valuation F Γ) : ∃ O : ValuationSubring ℝ, ∀ t : F, (ν t ≤ 1 → O.valuation (t : ℝ) ≤ 1) ∧ (ν t < 1 → O.valuation (t : ℝ) < 1) := by
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (R := ν.valuationSubring) (F.subtype.comp ν.valuationSubring.subtype)
  have one : ∀ t : F, ν t ≤ 1 → O.valuation (t : ℝ) ≤ 1 := fun t ht => (O.valuation_le_one_iff _).2 (h ⟨t, ht⟩)
  refine ⟨O, fun t => ⟨one t, fun ht => lt_of_le_of_ne (one t ht.le) fun e => ?_⟩⟩
  have u : IsUnit (⟨t, ht.le⟩ : ν.valuationSubring) := by
    apply loc.map_nonunit
    exact (O.valuation_eq_one_iff ⟨(t : ℝ), h ⟨t, ht.le⟩⟩).2 e
  obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.1 u
  have e : t * (s : F) = 1 := congrArg Subtype.val hs
  have : ν t * ν (s : F) = 1 := by rw [← map_mul, e, map_one]
  have l : ν t * ν (s : F) < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' s.2) ht
  exact absurd this l.ne

section Place
variable {O : ValuationSubring ℝ}

theorem res_zero {z : ℝ} (hz : z ∈ O) : residue O ⟨z, hz⟩ = 0 ↔ O.valuation z < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h; exact lt_of_le_of_ne ((O.valuation_le_one_iff z).2 hz) fun e => h ((O.valuation_eq_one_iff ⟨z, hz⟩).2 e)
  · intro h u; exact absurd ((O.valuation_eq_one_iff ⟨z, hz⟩).1 u) h.ne

/-- The determinant of a symmetric matrix of order four whose diagonal reduces to zero, in the residue field. -/
theorem det_residue {M : Matrix (Fin 4) (Fin 4) ℝ} (m : ∀ i j, M i j ∈ O) (d : M.det = 0) (sy : ∀ i j, M i j = M j i) (di : ∀ i, O.valuation (M i i) < 1) :
    let h := fun i j => residue O ⟨M i j, m i j⟩
    (h 0 1 * h 2 3) ^ 2 + (h 0 2 * h 1 3) ^ 2 + (h 0 3 * h 1 2) ^ 2 - 2 * (h 0 1 * h 2 3) * (h 0 2 * h 1 3) - 2 * (h 0 1 * h 2 3) * (h 0 3 * h 1 2)
      - 2 * (h 0 2 * h 1 3) * (h 0 3 * h 1 2) = 0 := by
  intro h
  let N : Matrix (Fin 4) (Fin 4) O := Matrix.of fun i j => ⟨M i j, m i j⟩
  have d1 : N.det = 0 := by
    apply Subtype.val_injective
    have := RingHom.map_det O.subtype N
    rw [show O.subtype.mapMatrix N = M from rfl, d] at this
    exact this
  have d2 : (Matrix.of h).det = 0 := by
    have := RingHom.map_det (residue O) N
    rw [d1, map_zero] at this
    exact this.symm
  have z : ∀ i, h i i = 0 := fun i => (res_zero _).2 (di i)
  have s : ∀ i j, h i j = h j i := fun i j => by simp only [h, sy i j]
  have e : Matrix.of h = !![0, h 0 1, h 0 2, h 0 3; h 0 1, 0, h 1 2, h 1 3; h 0 2, h 1 2, 0, h 2 3; h 0 3, h 1 3, h 2 3, 0] := by
    ext i j
    fin_cases i <;> fin_cases j
    exacts [z 0, rfl, rfl, rfl, s 1 0, z 1, rfl, rfl, s 2 0, s 2 1, z 2, rfl, s 3 0, s 3 1, s 3 2, z 3]
  rw [e] at d2
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at d2
  linear_combination d2

end Place

/-! ### The pairs -/

section Pairs
variable {ν : Valuation (cosField x) Γ}

theorem cosEl_comm (v w : V) : cosEl x v w = cosEl x w v := Subtype.ext (by show cosSq _ _ = cosSq _ _; rw [← g_sq, ← g_sq, g_comm])

theorem MaxPair.symm {v w : V} (h : MaxPair ν v w) : MaxPair ν w v := by unfold MaxPair; rw [cosEl_comm w v]; exact h

theorem self_le (v : V) : ν (cosEl x v v) ≤ 1 := by
  by_cases h : x v = 0
  · rw [show cosEl x v v = 0 from Subtype.ext (by show cosSq _ _ = (0 : ℝ); rw [h]; simp [cosSq]), map_zero]; exact zero_le_one
  · have := norm_ne_zero_iff.2 h
    rw [show cosEl x v v = 1 from Subtype.ext (by show cosSq _ _ = (1 : ℝ); rw [cosSq, real_inner_self_eq_norm_sq]; field_simp), map_one]

theorem MaxPair.ne {v w : V} (h : MaxPair ν v w) : v ≠ w := by rintro rfl; exact absurd h.1 (not_lt.2 (self_le v))

/-- Perpendicular rays are not a maximal pair. -/
theorem not_max_of_perp {v w : V} (h : ⟪x v, x w⟫_ℝ = 0) : ¬MaxPair ν v w := fun k => by
  have := k.1
  rw [show cosEl x v w = 0 from Subtype.ext (by show cosSq _ _ = (0 : ℝ); rw [cosSq, h]; simp), map_zero] at this
  exact absurd this (not_lt.2 zero_le_one)

variable (ν) in
/-- **The graph of the maximal pairs.** -/
def poleGraph : SimpleGraph V where
  Adj := MaxPair ν
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

/-- What the place gives for a maximal pair `a`, `b`: all quotients of (unsquared) products by that of `a`, `b` are integral, units exactly for maximal pairs, and the diagonal reduces to
zero. -/
theorem quotients {O : ValuationSubring ℝ} (hO : ∀ t : cosField x, (ν t ≤ 1 → O.valuation (t : ℝ) ≤ 1) ∧ (ν t < 1 → O.valuation (t : ℝ) < 1)) {a b : V} (hab : MaxPair ν a b) :
    (∀ v w, g x v w / g x a b ∈ O) ∧ (∀ v w, O.valuation (g x v w / g x a b) < 1 ↔ ¬MaxPair ν v w) ∧ ∀ v, O.valuation (g x v v / g x a b) < 1 := by
  have pos : 0 < ν (cosEl x a b) := zero_lt_one.trans hab.1
  have sq : ∀ v w, (g x v w / g x a b) ^ 2 = ((cosEl x v w / cosEl x a b : cosField x) : ℝ) := fun v w => by
    rw [div_pow, g_sq, g_sq]; rfl
  have val : ∀ v w, O.valuation (g x v w / g x a b) ^ 2 = O.valuation (((cosEl x v w / cosEl x a b : cosField x) : ℝ)) := fun v w => by rw [← map_pow, sq]
  have int : ∀ v w, O.valuation (g x v w / g x a b) ≤ 1 := fun v w => by
    rw [← pow_le_one_iff (two_ne_zero), val]
    exact (hO _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (hab.2 v w) zero_le')
  have small : ∀ v w, O.valuation (g x v w / g x a b) < 1 ↔ ¬MaxPair ν v w := fun v w => by
    rw [← pow_lt_one_iff (two_ne_zero), val]
    constructor
    · intro l m
      have e : ν (cosEl x v w / cosEl x a b) = 1 := by rw [map_div₀, le_antisymm (hab.2 v w) (m.2 a b), div_self pos.ne']
      have ne : cosEl x v w / cosEl x a b ≠ 0 := fun z => by rw [z, map_zero] at e; exact zero_ne_one e
      have := (hO (cosEl x v w / cosEl x a b)⁻¹).1 (by rw [map_inv₀, e, inv_one])
      have p : O.valuation (((cosEl x v w / cosEl x a b : cosField x) : ℝ)) * O.valuation ((((cosEl x v w / cosEl x a b)⁻¹ : cosField x) : ℝ)) = 1 := by
        rw [← map_mul, ← Subfield.coe_mul, mul_inv_cancel₀ ne, Subfield.coe_one, map_one]
      exact absurd p (lt_of_le_of_lt (mul_le_of_le_one_right' this) l).ne
    · intro m
      refine (hO _).2 ?_
      rw [map_div₀, div_lt_one₀ pos]
      refine lt_of_le_of_ne (hab.2 v w) fun e => m ⟨e ▸ hab.1, fun p q => e ▸ hab.2 p q⟩
  exact ⟨fun v w => (O.valuation_le_one_iff _).1 (int v w), small, fun v => (small v v).2 fun k => k.ne rfl⟩

/-- **The relation in the residue field for four rays**, `a`, `b` a maximal pair. -/
theorem four_rays {a b : V} (O : ValuationSubring ℝ) (m : ∀ v w, g x v w / g x a b ∈ O) (di : ∀ v, O.valuation (g x v v / g x a b) < 1) (y : Fin 4 → V) :
    let h := fun v w => residue O ⟨g x v w / g x a b, m v w⟩
    (h (y 0) (y 1) * h (y 2) (y 3)) ^ 2 + (h (y 0) (y 2) * h (y 1) (y 3)) ^ 2 + (h (y 0) (y 3) * h (y 1) (y 2)) ^ 2
      - 2 * (h (y 0) (y 1) * h (y 2) (y 3)) * (h (y 0) (y 2) * h (y 1) (y 3)) - 2 * (h (y 0) (y 1) * h (y 2) (y 3)) * (h (y 0) (y 3) * h (y 1) (y 2))
      - 2 * (h (y 0) (y 2) * h (y 1) (y 3)) * (h (y 0) (y 3) * h (y 1) (y 2)) = 0 := by
  have dep : ¬LinearIndependent ℝ fun i => ‖x (y i)‖⁻¹ • x (y i) := fun c => by
    have := c.fintype_card_le_finrank
    simp at this
  have d := gram_zero dep
  have d' : (Matrix.of fun i j => g x (y i) (y j) / g x a b).det = 0 := by
    have : (Matrix.of fun i j => g x (y i) (y j) / g x a b) = (g x a b)⁻¹ • (Matrix.of fun i j => ⟪‖x (y i)‖⁻¹ • x (y i), ‖x (y j)‖⁻¹ • x (y j)⟫_ℝ) := by
      ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, g]; ring
    rw [this, Matrix.det_smul, d, mul_zero]
  exact det_residue (O := O) (M := Matrix.of fun i j => g x (y i) (y j) / g x a b) (fun i j => m _ _) d' (fun i j => by simp only [Matrix.of_apply]; rw [g_comm]) fun i => di _

/-- **Transitivity**: if `y` has a maximal partner and neither `v, y` nor `y, w` is maximal, then `v, w` is not. -/
theorem trans_pole {v y w : V} (hy : y ∈ ends ν) (h1 : ¬MaxPair ν v y) (h2 : ¬MaxPair ν y w) : ¬MaxPair ν v w := by
  obtain ⟨z, hz⟩ := hy
  obtain ⟨O, hO⟩ := exists_place ν
  obtain ⟨m, sm, di⟩ := quotients hO hz
  have r := four_rays O m di ![y, z, v, w]
  have a : residue O ⟨g x y v / g x y z, m y v⟩ = 0 := (res_zero _).2 ((sm y v).2 fun k => h1 k.symm)
  have b : residue O ⟨g x y w / g x y z, m y w⟩ = 0 := (res_zero _).2 ((sm y w).2 h2)
  have c : residue O ⟨g x y z / g x y z, m y z⟩ ≠ 0 := fun k => (sm y z).1 ((res_zero _).1 k) hz
  change (residue O ⟨g x y z / g x y z, m y z⟩ * residue O ⟨g x v w / g x y z, m v w⟩) ^ 2 + (residue O ⟨g x y v / g x y z, m y v⟩ * residue O ⟨g x z w / g x y z, m z w⟩) ^ 2 +
    (residue O ⟨g x y w / g x y z, m y w⟩ * residue O ⟨g x z v / g x y z, m z v⟩) ^ 2 -
    2 * (residue O ⟨g x y z / g x y z, m y z⟩ * residue O ⟨g x v w / g x y z, m v w⟩) * (residue O ⟨g x y v / g x y z, m y v⟩ * residue O ⟨g x z w / g x y z, m z w⟩) -
    2 * (residue O ⟨g x y z / g x y z, m y z⟩ * residue O ⟨g x v w / g x y z, m v w⟩) * (residue O ⟨g x y w / g x y z, m y w⟩ * residue O ⟨g x z v / g x y z, m z v⟩) -
    2 * (residue O ⟨g x y v / g x y z, m y v⟩ * residue O ⟨g x z w / g x y z, m z w⟩) * (residue O ⟨g x y w / g x y z, m y w⟩ * residue O ⟨g x z v / g x y z, m z v⟩) = 0 at r
  rw [a, b] at r
  have : (residue O ⟨g x y z / g x y z, m y z⟩ * residue O ⟨g x v w / g x y z, m v w⟩) ^ 2 = 0 := by linear_combination r
  exact (sm v w).1 ((res_zero (m v w)).1 ((mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_left c))

/-- **The maximal pairs form a complete multipartite graph on their endpoints.** -/
theorem multipartite : ((poleGraph ν).induce (ends ν)).IsCompleteMultipartite := ⟨fun _ y _ h1 h2 => trans_pole y.2 h1 h2⟩

/-! ### Above two -/

/-- **At most `q + 1` rays are pairwise maximal** if `ν(2) < 1` and the residue field of `F` has `q` elements. -/
theorem clique_le [Finite (ResidueField ν.valuationSubring)] (h2 : ν 2 < 1) (K : Finset V) (hK : ∀ v ∈ K, ∀ w ∈ K, v ≠ w → MaxPair ν v w) :
    K.card ≤ Nat.card (ResidueField ν.valuationSubring) + 1 := by
  classical
  have q2 : 1 < Nat.card (ResidueField ν.valuationSubring) := Finite.one_lt_card
  by_cases c2 : K.card ≤ 2
  · omega
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 (show 1 < K.card by omega)
  have hab := hK a ha b hb ab
  obtain ⟨O, hO⟩ := exists_place ν
  obtain ⟨m, sm, di⟩ := quotients hO hab
  have k2 : (2 : ResidueField O) = 0 := by
    have := (res_zero (O := O) (z := 2) ((O.valuation_le_one_iff _).1 ((hO 2).2 h2).le)).2 ((hO 2).2 h2)
    rwa [show (⟨2, _⟩ : O) = (2 : O) from rfl, map_ofNat] at this
  let K' := (K.erase a).erase b
  have mem : ∀ v ∈ K', v ≠ b ∧ v ≠ a ∧ v ∈ K := fun v hv => by simpa [K'] using hv
  have unit : ∀ v ∈ K', ν (cosEl x v a / cosEl x v b) = 1 := fun v hv => by
    obtain ⟨vb, va, vK⟩ := mem v hv
    have e1 := hK v vK a ha va; have e2 := hK v vK b hb vb
    rw [map_div₀, le_antisymm (e2.2 v a) (e1.2 v b), div_self (zero_lt_one.trans e2.1).ne']
  let φ : V → ResidueField ν.valuationSubring := fun v => if h : ν (cosEl x v a / cosEl x v b) ≤ 1 then residue ν.valuationSubring ⟨_, h⟩ else 0
  have φe : ∀ v (hv : v ∈ K'), φ v = residue ν.valuationSubring ⟨cosEl x v a / cosEl x v b, (unit v hv).le⟩ := fun v hv => dif_pos (unit v hv).le
  have rz : ∀ {t : cosField x} (ht : ν t ≤ 1), residue ν.valuationSubring ⟨t, ht⟩ = 0 → ν t < 1 := fun {t} ht e => by
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff] at e
    refine lt_of_le_of_ne ht fun o => e ?_
    have t0 : t ≠ 0 := fun z => by rw [z, map_zero] at o; exact zero_ne_one o
    exact isUnit_iff_exists_inv.2 ⟨⟨t⁻¹, by show ν t⁻¹ ≤ 1; rw [map_inv₀, o, inv_one]⟩, Subtype.ext (mul_inv_cancel₀ t0)⟩
  have inj : Set.InjOn φ K' := fun v hv w hw e => by
    by_contra vw
    obtain ⟨vb, va, vK⟩ := mem v hv; obtain ⟨wb, wa, wK⟩ := mem w hw
    rw [φe v hv, φe w hw, ← sub_eq_zero, ← map_sub] at e
    have l := (hO _).2 (rz _ e)
    -- in the residue field of the real place
    let h := fun v w => residue O ⟨g x v w / g x a b, m v w⟩
    have nz : ∀ {v w}, MaxPair ν v w → h v w ≠ 0 := fun {v w} k z => (sm v w).1 ((res_zero _).1 z) k
    have eq : (h v a * h w b) ^ 2 = (h v b * h w a) ^ 2 := by
      have g0 : ∀ {v w}, MaxPair ν v w → g x v w ≠ 0 := fun {v w} k z => by
        have := k.1
        rw [show cosEl x v w = 0 from Subtype.ext (by show cosSq _ _ = (0 : ℝ); rw [← g_sq, z]; simp), map_zero] at this
        exact absurd this (not_lt.2 zero_le_one)
      have n1 := g0 (hK v vK b hb vb); have n2 := g0 (hK w wK b hb wb); have n3 := g0 hab
      have id : (g x v a / g x a b * (g x w b / g x a b)) ^ 2 - (g x v b / g x a b * (g x w a / g x a b)) ^ 2 =
          (((cosEl x v a / cosEl x v b - cosEl x w a / cosEl x w b : cosField x)) : ℝ) * (g x v b / g x a b * (g x w b / g x a b)) ^ 2 := by
        have : (((cosEl x v a / cosEl x v b - cosEl x w a / cosEl x w b : cosField x)) : ℝ) = g x v a ^ 2 / g x v b ^ 2 - g x w a ^ 2 / g x w b ^ 2 := by
          simp only [g_sq]; rfl
        rw [this]; field_simp
      have val : O.valuation ((g x v a / g x a b * (g x w b / g x a b)) ^ 2 - (g x v b / g x a b * (g x w a / g x a b)) ^ 2) < 1 := by
        rw [id, map_mul]
        refine lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (O.pow_mem (O.mul_mem _ _ (m _ _) (m _ _)) 2))) l
      have := (res_zero (O := O) ((O.valuation_le_one_iff _).1 val.le)).2 val
      have hom : residue O ⟨(g x v a / g x a b * (g x w b / g x a b)) ^ 2 - (g x v b / g x a b * (g x w a / g x a b)) ^ 2, (O.valuation_le_one_iff _).1 val.le⟩ =
          (h v a * h w b) ^ 2 - (h v b * h w a) ^ 2 := by
        simp only [h, ← map_mul, ← map_pow, ← map_sub]; rfl
      rw [hom] at this
      exact sub_eq_zero.1 this
    have r := four_rays O m di ![a, b, v, w]
    change (h a b * h v w) ^ 2 + (h a v * h b w) ^ 2 + (h a w * h b v) ^ 2 - 2 * (h a b * h v w) * (h a v * h b w) - 2 * (h a b * h v w) * (h a w * h b v) -
      2 * (h a v * h b w) * (h a w * h b v) = 0 at r
    have s : ∀ v w, h v w = h w v := fun v w => by simp only [h, g_comm v w]
    rw [s a v, s b w, s a w, s b v] at r
    have : (h a b * h v w) ^ 2 = 0 := by
      linear_combination r - eq + ((h a b * h v w) * (h v a * h w b) + (h a b * h v w) * (h w a * h v b) + (h v a * h w b) * (h w a * h v b) - (h w a * h v b) ^ 2) * k2
    exact mul_ne_zero (nz hab) (nz (hK v vK w wK vw)) (pow_eq_zero_iff two_ne_zero |>.1 this)
  have := Fintype.ofFinite (ResidueField ν.valuationSubring)
  have im : K'.image φ ⊆ Finset.univ.erase 0 := fun r hr => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hr
    refine Finset.mem_erase.2 ⟨fun z => ?_, Finset.mem_univ _⟩
    rw [φe v hv] at z
    exact absurd (unit v hv) (rz _ z).ne
  have c1 := Finset.card_le_card im
  rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card] at c1
  have c3 : K'.card = K.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ab.symm, hb⟩), Finset.card_erase_of_mem ha]; omega
  omega

/-! ### Bases -/

/-- The three squared cosines of a ray with a base have sum one. -/
theorem base_sum (h0 : ∀ v, x v ≠ 0) {a b d : V} (h : OneFailure.Base (orthGraph x) a b d) (y : V) : cosEl x a y + cosEl x b y + cosEl x d y = 1 := by
  apply Subtype.ext
  show cosSq (x a) (x y) + cosSq (x b) (x y) + cosSq (x d) (x y) = 1
  have hf := orthonormal_of (h0 a) (h0 b) (h0 d) h.1.2 h.2.1.2 h.2.2.2
  have one := cd_dot (x := x) hf y y
  have ny := norm_ne_zero_iff.2 (h0 y)
  rw [real_inner_self_eq_norm_sq, ← pow_two, div_self (pow_ne_zero 2 ny), Fin.sum_univ_three] at one
  have ax : ∀ u, cosSq (x u) (x y) = ⟪‖x u‖⁻¹ • x u, x y⟫_ℝ / ‖x y‖ * (⟪‖x u‖⁻¹ • x u, x y⟫_ℝ / ‖x y‖) := fun u => by
    rw [real_inner_smul_left, cosSq]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [ax, ax, ax]; exact one

/-- **If one ray of a base is an endpoint, a second one is.** -/
theorem second_end (h0 : ∀ v, x v ≠ 0) {a b d : V} (h : OneFailure.Base (orthGraph x) a b d) (ha : a ∈ ends ν) : b ∈ ends ν ∨ d ∈ ends ν := by
  obtain ⟨y, hy⟩ := ha
  by_contra k
  push Not at k
  have small : ∀ z, z ∉ ends ν → ν (cosEl x z y) < ν (cosEl x a y) := fun z hz => lt_of_le_of_ne (hy.2 z y) fun e => hz ⟨y, e ▸ hy.1, fun p q => e ▸ hy.2 p q⟩
  have s := base_sum h0 h y
  have : ν (cosEl x a y) = 1 := by
    have l : ν (cosEl x b y + cosEl x d y) < ν (cosEl x a y) := ν.map_add_lt (small b k.1) (small d k.2)
    rw [← Valuation.map_add_eq_of_lt_right ν l, add_comm, ← add_assoc, s, map_one]
  exact absurd hy.1 this.le.not_gt

/-- **Residue field with two elements: not all three.** -/
theorem not_all_ends (h0 : ∀ v, x v ≠ 0) (hb : Binary ν) {a b d : V} (h : OneFailure.Base (orthGraph x) a b d) (ha : a ∈ ends ν) (hb' : b ∈ ends ν) (hd : d ∈ ends ν) : False := by
  obtain ⟨y, hy⟩ := id ha
  have my : ∀ z, z ∈ ends ν → (orthGraph x).Adj a z → MaxPair ν z y := fun z hz az => by
    by_contra k
    exact trans_pole hz (not_max_of_perp az.2) k hy
  have m2 := my b hb' h.1; have m3 := my d hd h.2.1
  have pos : 0 < ν (cosEl x a y) := zero_lt_one.trans hy.1
  have c0 : cosEl x a y ≠ 0 := fun z => by rw [z, map_zero] at pos; exact lt_irrefl _ pos
  have near : ∀ z, MaxPair ν z y → ν (cosEl x z y / cosEl x a y - 1) < 1 := fun z hz => by
    have e : ν (cosEl x z y / cosEl x a y) = 1 := by rw [map_div₀, le_antisymm (hy.2 z y) (hz.2 a y), div_self pos.ne']
    exact (hb _ e.le).resolve_left (by rw [e]; exact lt_irrefl _)
  have two : ν (2 : cosField x) < 1 := by
    have := (hb (-1) (by rw [Valuation.map_neg, map_one])).resolve_left (by rw [Valuation.map_neg, map_one]; exact lt_irrefl _)
    rwa [show (-1 - 1 : cosField x) = -2 by ring, Valuation.map_neg] at this
  have inv : ν (cosEl x a y)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy.1
  have s := base_sum h0 h y
  have e : (1 : cosField x) = (cosEl x a y)⁻¹ - (cosEl x b y / cosEl x a y - 1) - (cosEl x d y / cosEl x a y - 1) - 2 := by
    field_simp; linear_combination s
  have := ν.map_sub_lt (ν.map_sub_lt (ν.map_sub_lt inv (near b m2)) (near d m3)) two
  rw [← e, map_one] at this
  exact lt_irrefl _ this

/-- A field with two residues. -/
theorem card_of_binary (hb : Binary ν) : Finite (ResidueField ν.valuationSubring) ∧ Nat.card (ResidueField ν.valuationSubring) = 2 := by
  have sur : Function.Surjective fun b : Bool => if b then (1 : ResidueField ν.valuationSubring) else 0 := fun r => by
    obtain ⟨⟨t, ht⟩, rfl⟩ := residue_surjective r
    have non : ∀ {t : cosField x} (ht : ν t ≤ 1), ν t < 1 → residue ν.valuationSubring ⟨t, ht⟩ = 0 := fun {t} ht l => by
      rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
      intro u
      obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.1 u
      have e : t * (s : cosField x) = 1 := congrArg Subtype.val hs
      have : ν t * ν (s : cosField x) = 1 := by rw [← map_mul, e, map_one]
      exact absurd this (lt_of_le_of_lt (mul_le_of_le_one_right' s.2) l).ne
    rcases hb t ht with l | l
    · exact ⟨false, (non ht l).symm⟩
    · refine ⟨true, ?_⟩
      have := non l.le l
      rw [show (⟨t - 1, l.le⟩ : ν.valuationSubring) = ⟨t, ht⟩ - 1 from rfl, map_sub, map_one, sub_eq_zero] at this
      exact this.symm
  have fin : Finite (ResidueField ν.valuationSubring) := Finite.of_surjective _ sur
  refine ⟨fin, le_antisymm ?_ Finite.one_lt_card⟩
  have := Nat.card_le_card_of_surjective _ sur
  simpa using this

end Pairs

end OddTransversal
