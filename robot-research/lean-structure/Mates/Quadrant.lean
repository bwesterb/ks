import Mates.Statement

/-!
# The polygon of a ray, quadrant by quadrant (Lemma 4 and Theorem C)

The two mates of `v` are orthogonal.  A further line orthogonal to `v` cuts, within the quadrants
through which it does not pass, nothing that a mate does not cut already.  In a quadrant with `k` lines the
argument of `Polygon.polygon_le` (a cap, from which each line cuts the same share) gives the regular
division as the smallest.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Mates

open TriangleRules (E)
open StarBases TakeOver PatternRule Polygon

/-- The part of a quarter of a cap around `a` nearer to `a` than to `b`, `c` and all `u j`, `j ∈ J`. -/
def Quad {ι : Type} (a b c : E) (u : ι → E) (J : Finset ι) : Set E :=
  {p | (0 < ⟪p, a⟫_ℝ ∧ 0 < ⟪p, b⟫_ℝ ∧ 0 < ⟪p, c⟫_ℝ) ∧
    (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
    ∀ j ∈ J, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

lemma sh_quarter {a b c : E} (h : Frame a b c) (w : ℝ) :
    sh {p | p ∈ Cone w a ∧ 0 < ⟪p, b⟫_ℝ ∧ 0 < ⟪p, c⟫_ℝ} = 1 / 4 * sh (Cone w a) := by
  have hπ := Real.pi_pos
  have bb := inner_self_one h.nb
  have cc := inner_self_one h.nc
  have bc := h.bc
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  have r0 : (0:ℝ) < (√2)⁻¹ := by positivity
  have r2 : (√2)⁻¹ * (√2)⁻¹ = (1:ℝ) / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  set r := (√2)⁻¹
  have fr : Frame a (r • (b + c)) (r • (c - b)) := by
    refine ⟨h.na, norm_one ?_, norm_one ?_, ?_, ?_, ?_⟩
    · simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, bb, cc, bc, cb,
        conj_trivial]; linear_combination 2 * r2
    · simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, bb, cc, bc, cb,
        conj_trivial]; linear_combination 2 * r2
    · simp only [inner_smul_right, inner_add_right, h.ab, h.ac]; ring
    · simp only [inner_smul_right, inner_sub_right, h.ab, h.ac]; ring
    · simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, bb, cc, bc, cb,
        conj_trivial]; ring
  have sec := sh_sector fr (D := {x | 0 < x.1 ∧ Real.cos w ^ 2 * x.2 ^ 2 < x.1 ^ 2})
    (by
      rw [ofPred_and]
      exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))) (w := Real.pi / 4) (by positivity) (by linarith)
  have e : ∀ p : E, ((⟪p, a⟫_ℝ, √(⟪p, r • (b + c)⟫_ℝ ^ 2 + ⟪p, r • (c - b)⟫_ℝ ^ 2)) : ℝ × ℝ) ∈
      {x : ℝ × ℝ | 0 < x.1 ∧ Real.cos w ^ 2 * x.2 ^ 2 < x.1 ^ 2} ↔ p ∈ Cone w a := by
    intro p
    simp only [Cone, mem_ofPred_eq]
    rw [Real.sq_sqrt (by positivity), fr.norm_sq p, add_assoc, add_sub_cancel_left]
  simp only [e, ofPred_mem_eq] at sec
  rw [show Real.pi / 4 / Real.pi = 1 / 4 by field_simp] at sec
  rw [← sec]
  congr 1; ext p
  have k : (0:ℝ) < √2 / 2 := by positivity
  simp only [mem_ofPred_eq, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [mul_lt_mul_iff_left₀ k, abs_lt]
  simp only [inner_smul_right, inner_add_right, inner_sub_right]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩
  · nlinarith
  · nlinarith
  · have := (mul_pos_iff_of_pos_left r0).1 (show 0 < r * (2 * ⟪p, b⟫_ℝ) by linarith); linarith
  · have := (mul_pos_iff_of_pos_left r0).1 (show 0 < r * (2 * ⟪p, c⟫_ℝ) by linarith); linarith

/-- The half of a piece that lies in the quadrant. -/
lemma half_piece {a b c : E} (h : Frame a b c) {w : ℝ} (w0 : 0 < w) (w1 : w < Real.pi / 2) :
    2 * sh {p | (p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ) ∧ 0 < ⟪p, c⟫_ℝ}
      ≤ w / Real.pi * sh (Cone w a) - tt w := by
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  refine le_trans ?_ (piece h w0 w1)
  set A := {p : E | (p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ) ∧ 0 < ⟪p, c⟫_ℝ}
  set B := {p : E | (p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ) ∧ ⟪p, c⟫_ℝ < 0} with hB
  have e : sh B = sh A := by
    rw [← sh_refl c A]; congr 1; ext p
    simp only [A, B, Cone, mem_ofPred_eq, mem_preimage, inner_refl, refl_self, refl_orth ca,
      refl_orth cb, LinearIsometryEquiv.norm_map, inner_neg_right, Left.neg_pos_iff]
  have mB : MeasurableSet B := by
    rw [hB, ofPred_and, ofPred_and]
    exact ((measurable_Cone w a).inter (measurableSet_le (by fun_prop) (by fun_prop))).inter
      (measurable_side' c)
  have d : Disjoint A B := disjoint_left.2 fun p h1 h2 => lt_asymm h1.2 h2.2
  have := sh_union d mB
  rw [two_mul]; nth_rw 2 [← e]
  rw [← this]
  exact sh_mono (union_subset (fun p hp => hp.1) fun p hp => hp.1)

/-- **One quadrant** (an eighth of the sphere): with `k` lines through it, at least the share of the
regular division. -/
theorem quad_ge {ι : Type} {a b c : E} (h : Frame a b c) {u : ι → E} {J : Finset ι}
    (nu : ∀ j ∈ J, ‖u j‖ = 1) (au : ∀ j ∈ J, ⟪a, u j⟫_ℝ = 0)
    (hJ : ∀ j ∈ J, 0 ≤ ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) :
    s J.card / 4 ≤ sh (Quad a b c u J) := by
  have hπ := Real.pi_pos
  set k : ℝ := (J.card : ℝ) + 1 with hk
  have k0 : 1 ≤ k := by rw [hk]; linarith [(Nat.cast_nonneg J.card : (0:ℝ) ≤ J.card)]
  set w := Real.pi / (4 * k) with hw
  have w0 : 0 < w := by positivity
  have w1 : w < Real.pi / 2 := by
    rw [hw]; apply div_lt_div_of_pos_left hπ two_pos; linarith
  -- turn the lines into the quadrant
  have hv : ∀ j, ∃ v : E, j ∈ J → ‖v‖ = 1 ∧ ⟪a, v⟫_ℝ = 0 ∧ 0 ≤ ⟪v, b⟫_ℝ ∧ 0 ≤ ⟪v, c⟫_ℝ ∧
      ∀ p : E, ⟪p, v⟫_ℝ ^ 2 = ⟪p, u j⟫_ℝ ^ 2 := by
    intro j
    by_cases hj : j ∈ J
    · rcases mul_nonneg_iff.1 (hJ j hj) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨u j, fun _ => ⟨nu j hj, au j hj, h1, h2, fun p => rfl⟩⟩
      · refine ⟨-u j, fun _ => ⟨by rw [norm_neg]; exact nu j hj, by
          rw [inner_neg_right, au j hj, neg_zero], ?_, ?_, fun p => by rw [inner_neg_right, neg_sq]⟩⟩
        · rw [inner_neg_left]; linarith
        · rw [inner_neg_left]; linarith
    · exact ⟨0, fun h => absurd h hj⟩
  choose v hv using hv
  set P := w / Real.pi * sh (Cone w a) - tt w with hP
  have cut : ∀ j ∈ J, sh {p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, v j⟫_ℝ} ≤ P := by
    intro j hj
    obtain ⟨n1, o1, -⟩ := hv j hj
    obtain ⟨d, hd⟩ := exists_third h.na n1 o1
    exact piece (c := d) ⟨h.na, n1, hd.na, o1, by rw [real_inner_comm]; exact hd.ab,
      by rw [real_inner_comm]; exact hd.ac⟩ w0 w1
  have h1 := half_piece h w0 w1
  have h2 := half_piece (a := a) (b := c) (c := b)
    ⟨h.na, h.nc, h.nb, h.ac, h.ab, by rw [real_inner_comm]; exact h.bc⟩ w0 w1
  have m := sh_mono (A := {p | p ∈ Cone w a ∧ 0 < ⟪p, b⟫_ℝ ∧ 0 < ⟪p, c⟫_ℝ})
    (B := ((Quad a b c u J ∪ {p | (p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ) ∧ 0 < ⟪p, c⟫_ℝ}) ∪
      {p | (p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, c⟫_ℝ) ∧ 0 < ⟪p, b⟫_ℝ}) ∪
      ⋃ j ∈ J, {p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, v j⟫_ℝ}) (by
    rintro p ⟨hC, pb, pc⟩
    by_cases q1 : ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hC, q1⟩, pc⟩))
    by_cases q2 : ⟪p, a⟫_ℝ ≤ ⟪p, c⟫_ℝ
    · exact Or.inl (Or.inr ⟨⟨hC, q2⟩, pb⟩)
    by_cases q3 : ∃ j ∈ J, ⟪p, a⟫_ℝ ≤ ⟪p, v j⟫_ℝ
    · obtain ⟨j, hj, hq⟩ := q3
      exact Or.inr (mem_biUnion (Finset.mem_coe.2 hj) ⟨hC, hq⟩)
    · push Not at q1 q2 q3
      refine Or.inl (Or.inl (Or.inl ⟨⟨hC.1, pb, pc⟩,
        ⟨pow_lt_pow_left₀ q1 pb.le two_ne_zero, pow_lt_pow_left₀ q2 pc.le two_ne_zero⟩, ?_⟩))
      intro j hj
      obtain ⟨-, o1, b1, c1, e1⟩ := hv j hj
      rw [← e1]
      refine pow_lt_pow_left₀ (q3 j hj) ?_ two_ne_zero
      rw [norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p (v j),
        show ⟪v j, a⟫_ℝ = 0 by rw [real_inner_comm]; exact o1]
      nlinarith [mul_nonneg pb.le b1, mul_nonneg pc.le c1])
  rw [sh_quarter h] at m
  have u1 := sh_union_le ((Quad a b c u J ∪
      {p | (p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ) ∧ 0 < ⟪p, c⟫_ℝ}) ∪
      {p | (p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, c⟫_ℝ) ∧ 0 < ⟪p, b⟫_ℝ})
      (⋃ j ∈ J, {p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, v j⟫_ℝ})
  have u2 := sh_union_le (Quad a b c u J ∪
      {p | (p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ) ∧ 0 < ⟪p, c⟫_ℝ})
      {p | (p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, c⟫_ℝ) ∧ 0 < ⟪p, b⟫_ℝ}
  have u3 := sh_union_le (Quad a b c u J)
      {p | (p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ) ∧ 0 < ⟪p, c⟫_ℝ}
  have u4 := sh_biUnion_le J fun j => {p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, v j⟫_ℝ}
  have u5 := Finset.sum_le_sum cut
  rw [Finset.sum_const, nsmul_eq_mul] at u5
  have e : s J.card / 4 = 1 / 4 * sh (Cone w a) - k * P := by
    have kw : k * w = Real.pi / 4 := by rw [hw]; field_simp
    have hs : s J.card = k * (4 * tt w) := by
      unfold s f tt
      rw [← hk, show Real.pi / (2 * k) / 2 = w by rw [hw]; field_simp; norm_num,
        show Real.pi / (2 * k) = 2 * w by rw [hw]; field_simp; norm_num]
      ring
    rw [hs, hP]
    have : k * (w / Real.pi) = 1 / 4 := by rw [← mul_div_assoc, kw]; field_simp
    linear_combination sh (Cone w a) * this
  have hkP : k * P = J.card * P + P := by rw [hk]; ring
  linarith

lemma Qstar_le {d a b : ℕ} (h : a + b = d) : Qstar d ≤ s a + s b := by
  have := Finset.inf'_le (s := Finset.range (d + 1)) (f := fun a => s a + s (d - a)) (b := a)
    (by simp; omega)
  rwa [show d - a = b by omega] at this

/-- **Lemma 4.**  `b, c` the two mates of `a` (orthonormal), `d` further lines orthogonal to `a`: the
directions nearer to `a` than to all of them have at least the share `Q*(d)`. -/
theorem mates_le {ι : Type} [Fintype ι] {a b c : E} (h : Frame a b c) {u : ι → E}
    (nu : ∀ j, ‖u j‖ = 1) (au : ∀ j, ⟪a, u j⟫_ℝ = 0) :
    Qstar (Fintype.card ι) ≤ sh {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
      ∀ j, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
  classical
  -- the lines of the quadrants `b c > 0`, and the others
  set J : Finset ι := Finset.univ.filter fun j => 0 ≤ ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ with hJ
  let K : Bool → Finset ι := fun t => if t then J else Jᶜ
  have hK : ∀ t j, j ∈ K t → 0 ≤ sg t * (⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) := by
    intro t j hj
    cases t
    · have : j ∉ J := by simpa [K] using hj
      have : ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ < 0 := by simpa [hJ] using this
      simp only [sg]; norm_num; linarith
    · have : j ∈ J := by simpa [K] using hj
      have : 0 ≤ ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ := by simpa [hJ] using this
      simpa [sg] using this
  -- signs of `a`, of `b`, and of `b c`
  have sg0 : ∀ t, sg t ≠ 0 := fun t => by cases t <;> norm_num [sg]
  have nm : ∀ (t : Bool) (v : E), ‖v‖ = 1 → ‖sg t • v‖ = 1 := by
    intro t v hv; rw [norm_smul, hv]; cases t <;> norm_num [sg]
  let T : Bool × Bool × Bool → Set E :=
    fun e => Quad (sg e.1 • a) (sg e.2.1 • b) ((sg e.2.2 * sg e.2.1) • c) u (K e.2.2)
  have fr : ∀ e : Bool × Bool × Bool,
      Frame (sg e.1 • a) (sg e.2.1 • b) ((sg e.2.2 * sg e.2.1) • c) := by
    intro e
    refine ⟨nm _ _ h.na, nm _ _ h.nb, by rw [mul_smul]; exact nm _ _ (nm _ _ h.nc), ?_, ?_, ?_⟩ <;>
      simp [inner_smul_left, inner_smul_right, h.ab, h.ac, h.bc]
  have sqs : ∀ (t : Bool) (x : ℝ), (sg t * x) ^ 2 = x ^ 2 := fun t x => by
    linear_combination x ^ 2 * sg_sq t
  have low : ∀ e, s (K e.2.2).card / 4 ≤ sh (T e) := by
    intro e
    refine quad_ge (fr e) (fun j _ => nu j) (fun j _ => by simp [inner_smul_left, au j]) ?_
    intro j hj
    simp only [inner_smul_right]
    have := hK _ j hj
    linear_combination this + sg e.2.2 * (⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) * (- sg_sq e.2.1)
  have mT : ∀ e, MeasurableSet (T e) := by
    intro e
    have : MeasurableSet {p : E | ∀ j ∈ K e.2.2, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, sg e.1 • a⟫_ℝ ^ 2} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (by fun_prop) (by fun_prop)
    simp only [T, Quad]
    simp only [ofPred_and]
    exact ((measurable_side _).inter ((measurable_side _).inter (measurable_side _))).inter
      (((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))).inter this)
  have sgn : ∀ (s t : Bool) (x : ℝ), 0 < sg s * x → 0 < sg t * x → s = t := by
    intro s t x h1 h2
    cases s <;> cases t <;> simp only [sg] at h1 h2 ⊢ <;> norm_num at h1 h2 <;> linarith
  have dT : Pairwise (Function.onFun Disjoint T) := by
    intro e e' hne
    refine disjoint_left.2 fun p h1 h2 => hne ?_
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := h1
    obtain ⟨⟨b1, b2, b3⟩, -⟩ := h2
    simp only [inner_smul_right] at a1 a2 a3 b1 b2 b3
    have e1 := sgn _ _ _ a1 b1
    have e2 := sgn _ _ _ a2 b2
    rw [e2, mul_assoc] at a3
    rw [mul_assoc] at b3
    exact Prod.ext e1 (Prod.ext e2 (sgn _ _ _ a3 b3))
  have sub : (⋃ e, T e) ⊆ {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
      ∀ j, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
    intro p hp
    obtain ⟨e, ⟨-, a2, a3⟩, ⟨b1, b2⟩, hj⟩ := mem_iUnion.1 hp
    simp only [inner_smul_right, mul_assoc, sqs] at a2 a3 b1 b2 hj
    refine ⟨⟨b1, b2⟩, fun j => ?_⟩
    by_cases hm : j ∈ K e.2.2
    · exact hj j hm
    -- a line of the other quadrants
    · have neg : sg e.2.2 * (⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) ≤ 0 := by
        by_cases hj0 : 0 ≤ ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ
        · have : e.2.2 = false := by
            cases h' : e.2.2
            · rfl
            · rw [h'] at hm; simp [K, hJ, hj0] at hm
          rw [this]; simp only [sg]; norm_num; exact hj0
        · have : e.2.2 = true := by
            cases h' : e.2.2
            · rw [h'] at hm; simp [K, hJ, not_le.1 hj0] at hm
            · rfl
          rw [this]; simp only [sg]; norm_num; linarith
      have pos : 0 < sg e.2.2 * (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) := by
        have := mul_pos a2 a3
        linear_combination this + sg e.2.2 * (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) * sg_sq e.2.1
      have n1 : ⟪u j, b⟫_ℝ ^ 2 + ⟪u j, c⟫_ℝ ^ 2 = 1 := by
        have := h.norm_sq (u j)
        rw [nu j, show ⟪u j, a⟫_ℝ = 0 by rw [real_inner_comm]; exact au j] at this
        linarith
      rw [norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p (u j),
        show ⟪u j, a⟫_ℝ = 0 by rw [real_inner_comm]; exact au j]
      have x : (⟪p, b⟫_ℝ * ⟪u j, b⟫_ℝ) * (⟪p, c⟫_ℝ * ⟪u j, c⟫_ℝ) ≤ 0 := by
        have h3 := mul_nonpos_of_nonneg_of_nonpos pos.le neg
        have h4 := sg_sq e.2.2
        have : (⟪p, b⟫_ℝ * ⟪u j, b⟫_ℝ) * (⟪p, c⟫_ℝ * ⟪u j, c⟫_ℝ) =
          sg e.2.2 * (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) * (sg e.2.2 * (⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ)) := by
          linear_combination (-(⟪p, b⟫_ℝ * ⟪u j, b⟫_ℝ) * (⟪p, c⟫_ℝ * ⟪u j, c⟫_ℝ)) * h4
        rw [this]; exact h3
      generalize ⟪p, a⟫_ℝ = X at *
      generalize ⟪p, b⟫_ℝ = Y at *
      generalize ⟪p, c⟫_ℝ = Z at *
      generalize ⟪u j, b⟫_ℝ = β at *
      generalize ⟪u j, c⟫_ℝ = γ at *
      have k1 : (X * 0 + Y * β + Z * γ) ^ 2 ≤ Y ^ 2 * β ^ 2 + Z ^ 2 * γ ^ 2 := by nlinarith
      by_cases hβ : β = 0
      · subst hβ; have : γ ^ 2 = 1 := by linarith
        rw [this] at k1; linarith
      · have : 0 < β ^ 2 := by positivity
        nlinarith [mul_pos this (sub_pos.2 b1), mul_nonneg (sq_nonneg γ) (sub_pos.2 b2).le]
  refine le_trans ?_ (sh_mono sub)
  have hsum : sh (⋃ e, T e) = ∑ e, sh (T e) := by
    unfold sh
    rw [measureReal_iUnion_fintype dT mT, Finset.sum_div]
  rw [hsum]
  refine le_trans ?_ (Finset.sum_le_sum fun e _ => low e)
  have := Qstar_le (Finset.card_add_card_compl J)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, K, ite_true, Bool.false_eq_true, ite_false]
  linarith

/-- The bound for every position of the neighbours. -/
theorem wrong_le {d : Fin 3 → ℕ} {b : Fin 3 → E} {u : ∀ i, Fin (d i) → E} (h : Position b u) :
    dir.real (Wrong b u) ≤ 1 - ∑ i, Qstar (d i) := by
  rw [dir_real]
  let Q : Fin 3 → Set E := fun i =>
    {p | (⟪p, un (b (i + 1))⟫_ℝ ^ 2 < ⟪p, un (b i)⟫_ℝ ^ 2 ∧
      ⟪p, un (b (i + 2))⟫_ℝ ^ 2 < ⟪p, un (b i)⟫_ℝ ^ 2) ∧
      ∀ j, ⟪p, un (u i j)⟫_ℝ ^ 2 < ⟪p, un (b i)⟫_ℝ ^ 2}
  have hQ : ∀ i, Qstar (d i) ≤ sh (Q i) := by
    intro i
    have := mates_le (a := un (b i)) (b := un (b (i + 1))) (c := un (b (i + 2)))
      ⟨norm_un (h.base_ne _), norm_un (h.base_ne _), norm_un (h.base_ne _),
        inner_un (h.base_orth _ _ (by revert i; decide)),
        inner_un (h.base_orth _ _ (by revert i; decide)),
        inner_un (h.base_orth _ _ (by revert i; decide))⟩
      (u := fun j => un (u i j)) (fun j => norm_un (h.ne _ _)) (fun j => inner_un (h.orth _ _))
    rwa [Fintype.card_fin] at this
  have mQ : ∀ i, MeasurableSet (Q i) := by
    intro i
    simp only [Q]
    rw [ofPred_and, ofPred_and, ofPred_forall]
    exact ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))).inter
      (MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop))
  have base : ∀ i j, i ≠ j → ∀ p ∈ Q i, ⟪p, un (b j)⟫_ℝ ^ 2 < ⟪p, un (b i)⟫_ℝ ^ 2 := by
    intro i j hij p hp
    have : j = i + 1 ∨ j = i + 2 := by clear hp; revert i j; decide
    rcases this with rfl | rfl
    exacts [hp.1.1, hp.1.2]
  have dQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j) :=
    fun i j hij => disjoint_left.2 fun p h1 h2 =>
      lt_asymm (base i j hij p h1) (base j i hij.symm p h2)
  have dW : ∀ i, Disjoint (Wrong b u) (Q i) :=
    fun i => disjoint_left.2 fun p h1 h2 => by
      obtain ⟨-, j, hj⟩ := h1 i
      rw [share_un, share_un] at hj
      exact lt_asymm hj (h2.2 j)
  have s1 := sh_union (dW 0) (mQ 0)
  have s2 := sh_union (disjoint_union_left.2 ⟨dW 1, dQ 0 1 (by decide)⟩) (mQ 1)
  have s3 := sh_union (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dW 2, dQ 0 2 (by decide)⟩,
    dQ 1 2 (by decide)⟩) (mQ 2)
  have s4 := sh_mono (subset_univ (((Wrong b u ∪ Q 0) ∪ Q 1) ∪ Q 2))
  rw [sh_univ] at s4
  rw [Fin.sum_univ_three]
  linarith [hQ 0, hQ 1, hQ 2]

/-- **Theorem C.** -/
theorem theoremC : TheoremC := fun _ _ _ hb ho hu huo => wrong_le ⟨hb, ho, hu, huo⟩

end Mates
