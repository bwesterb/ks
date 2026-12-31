import ExcludedRows.Chain
import ExcludedRows.BoxSound

/-!
# The angles of a chain, and the ring of five rays

`fold_exists`: the angle between the two bases of a centre, folded into `[0, π/4]`.  `chain_geo`: the probability saved at `z` with the mate `v` and the leaf `y` is `H8 / (4·10⁷)`.
`ring_rel`: the relation between three of the squared cosines of a ring of five.  `cuts_ge`: the sum over chosen pairs is at most all that is saved.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ExcludedRows

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget SharedOnce BlockedCandidates
open TwoAverages (Cand measurable_cand)
open Turns (nx nx_norm nx_zero)
open Polygon (Frame)
open Mates (at')
open Real (cos sin)

lemma fold_exists (s : ℝ) : ∃ g ε : ℝ, Fold s g ε ∧ 0 ≤ g ∧ g ≤ Real.pi / 4 ∧ cos (2 * g) = |cos (2 * s)| := by
  have hπ := Real.pi_pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = round (s / (Real.pi / 2)) := ⟨_, rfl⟩
  have h := abs_sub_round (s / (Real.pi / 2))
  rw [← hk] at h
  obtain ⟨r, hr⟩ : ∃ r, r = s - k * (Real.pi / 2) := ⟨_, rfl⟩
  have r1 : |r| ≤ Real.pi / 4 := by
    have e : r = (s / (Real.pi / 2) - k) * (Real.pi / 2) := by rw [hr]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
    have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Real.pi / 2)
    linarith
  have m1 : ∀ m : ℤ, (((-1:ℝ)) ^ m) ^ 2 = 1 := fun m => by
    rcases Int.even_or_odd m with h | h
    · rw [h.neg_one_zpow]; norm_num
    · rw [h.neg_one_zpow]; norm_num
  have c1 : ∀ (m : ℤ) φ, cos (φ + m * Real.pi) ^ 2 = cos φ ^ 2 ∧ sin (φ + m * Real.pi) ^ 2 = sin φ ^ 2 := fun m φ => by
    rw [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, mul_pow, mul_pow, m1, one_mul, one_mul]; exact ⟨rfl, rfl⟩
  obtain ⟨ε, he, er⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ r = ε * |r| := by
    rcases abs_choice r with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  refine ⟨|r|, ε, ⟨he, fun θ => ?_⟩, abs_nonneg _, r1, ?_⟩
  · have e0 : cos (r - θ) ^ 2 = cos (|r| - ε * θ) ^ 2 ∧ sin (r - θ) ^ 2 = sin (|r| - ε * θ) ^ 2 := by
      rcases he with e | e
      · rw [e, one_mul] at er; rw [← er, e, one_mul]; exact ⟨rfl, rfl⟩
      · have : r - θ = -(|r| - ε * θ) := by rw [e] at er ⊢; linarith
        rw [this, Real.cos_neg, Real.sin_neg, neg_sq]; exact ⟨rfl, rfl⟩
    rcases Int.even_or_odd' k with ⟨m, h | h⟩
    · left
      have : s - θ = (r - θ) + m * Real.pi := by rw [hr, h]; push_cast; ring
      rw [this, (c1 m _).1, (c1 m _).2]; exact e0
    · right
      have : s - θ = (r - θ) + Real.pi / 2 + m * Real.pi := by rw [hr, h]; push_cast; ring
      rw [this, (c1 m _).1, (c1 m _).2, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]; exact ⟨e0.2, e0.1⟩
  · have p : 0 ≤ cos (2 * |r|) := Real.cos_nonneg_of_mem_Icc ⟨by have := abs_nonneg r; linarith, by linarith⟩
    rw [← abs_of_nonneg p]
    refine (sq_eq_sq_iff_abs_eq_abs _ _).1 ?_
    have : 2 * s = 2 * r + k * Real.pi := by rw [hr]; ring
    rw [this, (c1 k _).1, ← Real.cos_abs (2 * r), abs_mul, abs_two]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- **The angles of a chain**: `z` a centre with the mate `v`, `y` orthogonal to `v`. -/
theorem chain_geo (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {A : Finset V} (hA : A ∈ T) {v z y : V} (vA : v ∈ A) (zA : z ∈ A) (vz : v ≠ z)
    (sz : Shared T z) (vy : G.Adj v y) : ∃ g s ε β : ℝ, Fold s g ε ∧ 0 ≤ g ∧ g ≤ Real.pi / 4 ∧ cos (2 * g) ^ 2 = SixCycles.turn T x z ∧ 0 ≤ β ∧ β ≤ Real.pi / 2 ∧
      cos β ^ 2 = ⟪nx x z, nx x y⟫_ℝ ^ 2 ∧ 4 * 10 ^ 7 * dir.real (Al T x z v ∩ {p | Cand p (nx x y)}) = H8 s β := by
  obtain ⟨u, u', f, e, D, hD, zD, DA, uD, uz⟩ := al_eq hx hT hF hA vA zA vz sz
  obtain ⟨c, h1, h2, eA⟩ := TakeOver.third (hT A hA) zA vA vz.symm
  have zv : G.Adj z v := (hT A hA).isClique zA vA vz.symm
  have fr0 : Frame (nx x z) (nx x v) (nx x c) := ReflectedRepairs.frame_of (pos_of hx) zv h1 h2
  have fr : Frame (nx x v) (nx x z) (nx x c) := ⟨fr0.nb, fr0.na, fr0.nc, by rw [real_inner_comm]; exact fr0.ab, fr0.bc, fr0.ac⟩
  obtain ⟨w', hw, β, hβ, yy⟩ := quarter fr (nx_norm hx.ne_zero y) (nx_zero (hx.orth _ _ vy))
  have fr' := frame_neg fr hw
  obtain ⟨L, k0, k1, k2⟩ := exists_iso fr'
  obtain ⟨s, e1, e2⟩ := second_base (frame_rot fr') f
  obtain ⟨g, ε, hf, g0, g1, hg⟩ := fold_exists s
  refine ⟨g, s, ε, β, hf, g0, g1, ?_, hβ.1, hβ.2, ?_, ?_⟩
  · rw [hg, sq_abs]
    rw [SixCycles.turn_eq (pos_of hx) hT (le_antisymm (hF z) (shared_iff.1 sz)) (y := v) (z := u)
      ⟨A, mem_through.2 ⟨hA, zA⟩, D, mem_through.2 ⟨hD, zD⟩, DA.symm, vA, vz, uD, uz⟩]
    have i : ⟪nx x v, nx x u⟫_ℝ = cos s := by
      rw [e1]; unfold at'
      rw [inner_add_right, inner_smul_right, inner_smul_right, fr'.ac, real_inner_self_eq_norm_sq, fr'.na]; ring
    have c : WeightedWinners.cosq (x v) (x u) = cos s ^ 2 := by
      rw [← i, Turns.nx_inner, div_pow, mul_pow]; rfl
    unfold WeightedWinners.Fd; rw [c, Real.cos_two_mul]; ring
  · have i : ⟪nx x z, at' (nx x z) w' β⟫_ℝ = cos β := by
      unfold at'; rw [inner_add_right, inner_smul_right, inner_smul_right, fr'.bc, real_inner_self_eq_norm_sq, fr'.nb]; ring
    rcases yy with h | h <;> rw [h]
    · rw [i]
    · rw [inner_neg_right, i, neg_sq]
  · unfold H8
    congr 1
    have cu : ∀ p, Cand (L p) (nx x u) ↔ Cand p (at' (BlockedCandidates.ax 0) (BlockedCandidates.ax 2) s) := fun p => by rw [e1, ← k0, ← k2, ← at_iso, cand_iso]
    have cu' : ∀ p, Cand (L p) (nx x u') ↔ Cand p (at' (BlockedCandidates.ax 0) (BlockedCandidates.ax 2) (s + Real.pi / 2)) := fun p => by
      rcases e2 with e2 | e2 <;> rw [e2] <;> (try rw [cand_neg']) <;> rw [← k0, ← k2, ← at_iso, cand_iso]
    have cy : ∀ p, Cand (L p) (nx x y) ↔ Cand p (at' (BlockedCandidates.ax 1) (BlockedCandidates.ax 2) β) := fun p => by
      rcases yy with e | e <;> rw [e] <;> (try rw [cand_neg']) <;> rw [← k1, ← k2, ← at_iso, cand_iso]
    have cz : ∀ p, Cand (L p) (nx x z) ↔ Cand p (BlockedCandidates.ax 1) := fun p => by rw [← k1, cand_iso]
    have cv : ∀ p, Cand (L p) (nx x v) ↔ Cand p (BlockedCandidates.ax 0) := fun p => by rw [← k0, cand_iso]
    rw [e, ← dir_iso L]
    congr 1; ext p; simp only [Mark, Set.mem_inter_iff, Set.mem_ofPred_eq, cu, cu', cz, cv, cy]; tauto

/-- **The relation in a ring of five**: `t = (1 - t') (1 - t'')`. -/
lemma ring_rel {a b c d e : E} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (nc : ‖c‖ = 1) (ne : ‖e‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0)
    (cd : ⟪c, d⟫_ℝ = 0) (de : ⟪d, e⟫_ℝ = 0) (ea : ⟪e, a⟫_ℝ = 0) : ⟪c, e⟫_ℝ ^ 2 = (1 - ⟪e, b⟫_ℝ ^ 2) * (1 - ⟪a, c⟫_ℝ ^ 2) := by
  obtain ⟨f, fr⟩ : ∃ f, Frame b f a := by
    obtain ⟨f, fr⟩ := Polygon.exists_third nb na (by rw [real_inner_comm]; exact ab)
    exact ⟨f, frame_rot fr⟩
  obtain ⟨c1, c2⟩ := coords_of fr nc bc
  have fr2 : Frame a f b := ⟨na, fr.nb, nb, by rw [real_inner_comm]; exact fr.bc, ab, by rw [real_inner_comm]; exact fr.ab⟩
  obtain ⟨e1, e2⟩ := coords_of fr2 ne (by rw [real_inner_comm]; exact ea)
  have i : ⟪c, e⟫_ℝ = ⟪f, c⟫_ℝ * ⟪f, e⟫_ℝ := by
    conv_lhs => rw [e1, inner_add_right, inner_smul_right, inner_smul_right, show ⟪c, b⟫_ℝ = 0 by rw [real_inner_comm]; exact bc]
    rw [real_inner_comm c f]; ring
  rw [i, mul_pow, real_inner_comm b e, ← eq_sub_iff_add_eq.2 e2, ← eq_sub_iff_add_eq.2 c2]; ring

end ExcludedRows
