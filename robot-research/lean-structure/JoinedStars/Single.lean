import JoinedStars.Statement
import TwoStars.Numbers

/-!
# A single beater of a shared winner (math-model 023b, "A sharper allowance at a shared ray")

Inside the double cap `Cone2 w a` count the part in which `u` beats `a`; outside it the part in which
`a` wins one of its bases and is beaten by `u`.  For one base that part is at most half of the part in
which `a` wins it: a quarter-turn about `a` keeps the base and moves `u` to a ray `u'` orthogonal to `u`,
and `u`, `u'` do not both beat a winner.  At `w = πk/(4(k+1))` this is `V(k)`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace JoinedStars

open Classical TriangleRules
open TakeOver PatternRule StarBases Polygon NoFourfold

lemma refl_swap {b c : E} (nb : ‖b‖ = 1) (nc : ‖c‖ = 1) (bc : ⟪b, c⟫_ℝ = 0) : refl (b - c) b = c := by
  have h1 : refl (b - c) (b - c) = -(b - c) := refl_self _
  have h2 : refl (b - c) (b + c) = b + c := refl_orth (by
    have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
    rw [inner_sub_left, inner_add_right, inner_add_right, bc, cb,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, nb, nc]; norm_num)
  rw [map_sub] at h1; rw [map_add] at h2
  have h3 : (2:ℝ) • refl (b - c) b = (2:ℝ) • c := by
    have := congrArg₂ (· + ·) h1 h2
    calc (2:ℝ) • refl (b - c) b = refl (b - c) b - refl (b - c) c + (refl (b - c) b + refl (b - c) c) := by module
      _ = -(b - c) + (b + c) := this
      _ = (2:ℝ) • c := by module
  exact smul_right_injective _ (two_ne_zero) h3

/-- Outside the double cap: `u` beats a winner of a base for at most half of the directions. -/
lemma half_base {a b c u : E} (h : Frame a b c) (nu : ‖u‖ = 1) (au : ⟪a, u⟫_ℝ = 0) (w : ℝ) :
    2 * sh {p | p ∈ Win a b c \ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2} ≤ sh (Win a b c \ Cone2 w a) := by
  set A := {p | p ∈ Win a b c \ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2} with hA
  have mA : MeasurableSet A := by
    rw [hA, ofPred_and]
    exact (MeasurableSet.diff (measurable_Win a b c) ((measurable_Cone w a).union (measurable_Cone w (-a)))).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))
  let B := StarBases.refl b ⁻¹' (StarBases.refl (b - c) ⁻¹' A)
  have mB : MeasurableSet B := (StarBases.refl b).continuous.measurable ((StarBases.refl (b - c)).continuous.measurable mA)
  have sB : sh B = sh A := by rw [sh_refl, sh_refl]
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have ra : refl (b - c) a = a := refl_orth (by rw [inner_sub_left, ba, ca, sub_zero])
  have rb := refl_swap h.nb h.nc h.bc
  have rc : refl (b - c) c = b := by
    have := refl_refl (b - c) b
    rwa [rb] at this
  have ia : ∀ p, ⟪refl (b - c) (refl b p), a⟫_ℝ = ⟪p, a⟫_ℝ := fun p => by
    rw [inner_refl, ra, inner_refl, refl_orth ba]
  have ib : ∀ p, ⟪refl (b - c) (refl b p), b⟫_ℝ = ⟪p, c⟫_ℝ := fun p => by
    rw [inner_refl, rb, inner_refl, refl_orth h.bc]
  have ic : ∀ p, ⟪refl (b - c) (refl b p), c⟫_ℝ = -⟪p, b⟫_ℝ := fun p => by
    rw [inner_refl, rc, inner_refl, refl_self, inner_neg_right]
  have no : ∀ p, ‖refl (b - c) (refl b p)‖ = ‖p‖ := fun p => by simp
  have cone : ∀ p, refl (b - c) (refl b p) ∈ Cone2 w a ↔ p ∈ Cone2 w a := fun p => by
    simp only [Cone2, Cone, mem_ofPred_eq, inner_neg_right, ia, no]
  have iu : ∀ p, ⟪p, u⟫_ℝ = ⟪p, b⟫_ℝ * ⟪u, b⟫_ℝ + ⟪p, c⟫_ℝ * ⟪u, c⟫_ℝ := fun p => by
    rw [norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p u, real_inner_comm a u, au]; ring
  have one : ⟪u, b⟫_ℝ ^ 2 + ⟪u, c⟫_ℝ ^ 2 = 1 := by
    have := iu u; rw [real_inner_self_eq_norm_sq, nu] at this; linarith
  have d : Disjoint A B := by
    refine disjoint_left.2 fun p h1 h2 => ?_
    obtain ⟨⟨⟨w1, w2⟩, -⟩, b1⟩ := h1
    obtain ⟨-, b2⟩ := h2
    rw [ia, iu, ib, ic] at b2
    rw [iu] at b1
    have e : (⟪p, b⟫_ℝ * ⟪u, b⟫_ℝ + ⟪p, c⟫_ℝ * ⟪u, c⟫_ℝ) ^ 2 +
        (⟪p, c⟫_ℝ * ⟪u, b⟫_ℝ + -⟪p, b⟫_ℝ * ⟪u, c⟫_ℝ) ^ 2 = ⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 := by
      linear_combination (⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2) * one
    linarith
  have := sh_union d mB
  rw [sB] at this
  rw [two_mul, ← this]
  refine sh_mono (union_subset (fun p hp => hp.1) fun p hp => ?_)
  obtain ⟨⟨⟨w1, w2⟩, hc⟩, -⟩ := hp
  rw [ia, ib] at w1; rw [ia, ic, neg_sq] at w2
  exact ⟨⟨w2, w1⟩, fun hh => hc ((cone p).2 hh)⟩

/-- **A single beater**, for unit vectors, at any parameter `w`. -/
theorem single_affine {ι : Type} (I : Finset ι) {a u : E} {b c : ι → E} (na : ‖a‖ = 1)
    (hI : ∀ i ∈ I, Frame a (b i) (c i)) (nu : ‖u‖ = 1) (au : ⟪a, u⟫_ℝ = 0) {w : ℝ} (w0 : 0 < w)
    (w1 : w < Real.pi / 2) :
    sh {p | (∃ i ∈ I, p ∈ Win a (b i) (c i)) ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2}
      ≤ I.card * (lossBase w / 2) + lossBeater w := by
  have m := sh_mono
    (A := {p | (∃ i ∈ I, p ∈ Win a (b i) (c i)) ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2})
    (B := (⋃ i ∈ I, {p | p ∈ Win a (b i) (c i) \ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2}) ∪
      {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2}) (by
    rintro p ⟨⟨i, hi, hp⟩, hpj⟩
    by_cases h : p ∈ Cone2 w a
    · exact Or.inr ⟨h, hpj.le⟩
    · exact Or.inl (mem_biUnion (Finset.mem_coe.2 hi) ⟨⟨hp, h⟩, hpj⟩))
  have u0 := sh_union_le (⋃ i ∈ I, {p | p ∈ Win a (b i) (c i) \ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2})
      {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2}
  have u1 := (sh_biUnion_le I fun i =>
      {p | p ∈ Win a (b i) (c i) \ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2}).trans
    (Finset.sum_le_sum fun i hi => show _ ≤ lossBase w / 2 by
      have h1 := half_base (hI i hi) nu au w
      have h2 := base_le (hI i hi) w0 w1
      linarith)
  have u2 := beater_le na nu au w0 w1
  rw [Finset.sum_const, nsmul_eq_mul] at u1
  linarith

lemma G_one : G 1 = 2 / 3 := by
  have hπ := Real.pi_pos
  have s0 := Mates.s_zero
  unfold Mates.s Mates.f at s0
  rw [Real.arccos_eq_pi_div_two_sub_arcsin] at s0
  norm_num at s0
  unfold G
  rw [show Real.pi * 1 / 4 = Real.pi / 2 / 2 by ring]
  field_simp at s0 ⊢
  linarith

/-- At `w = πk/(4(k+1))` the affine bound is `V(k)`: the cap cancels. -/
theorem affine_eq_single (k : ℕ) : k * (lossBase (Real.pi * k / (4 * (k + 1))) / 2) +
    lossBeater (Real.pi * k / (4 * (k + 1))) = single k := by
  have hπ := Real.pi_pos
  have : (0:ℝ) < k + 1 := by positivity
  unfold single lossBase lossBeater
  rw [G_one]
  have e : 2 * (Real.pi * k / (4 * (k + 1))) / Real.pi = k / (2 * ((k:ℝ) + 1)) := by
    field_simp; ring
  have f : Mates.f (2 * (Real.pi * k / (4 * (k + 1)))) = k / (2 * ((k:ℝ) + 1)) - G (k / (k + 1)) / 2 := by
    unfold Mates.f G
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, e,
      show Real.pi * (k / ((k:ℝ) + 1)) / 4 = 2 * (Real.pi * k / (4 * (k + 1))) / 2 by field_simp]
    field_simp; ring
  rw [e, f]
  field_simp; ring

/-! ### In a graph -/

section
variable {V : Type} {x : V → E} {G : SimpleGraph V}

/-- The directions at which `v` wins a base of `S` and is weaker than `u`. -/
def WinBeat (x : V → E) (S : Finset (Finset V)) (v u : V) : Set E :=
  {p | (∃ t ∈ S, ∀ z ∈ t, z ≠ v → share p (x z) < share p (x v)) ∧ share p (x v) < share p (x u)}

theorem winBeat_le (hx : TakeOver.Position G x) {S : Finset (Finset V)} {v u : V}
    (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t) (vu : G.Adj v u) {w : ℝ} (w0 : 0 < w)
    (w1 : w < Real.pi / 2) :
    dir.real (WinBeat x S v u) ≤ S.card * (lossBase w / 2) + lossBeater w := by
  obtain ⟨q, hq⟩ := mates_all (T := S) hx (fun t ht => (hS t ht).1) v
  have e : through S v = S := Finset.filter_eq_self.2 fun t ht => (hS t ht).2
  rw [e] at hq
  rw [dir_real]
  refine (sh_mono ?_).trans (single_affine S (norm_un (hx.ne_zero v))
    (fun t ht => (hq t ht).2.2.2) (norm_un (hx.ne_zero u)) (inner_un (hx.orth _ _ vu)) w0 w1)
  rintro p ⟨⟨t, ht, hw⟩, hlt⟩
  obtain ⟨e, n1, n2, -⟩ := hq t ht
  have m1 : (q t).1 ∈ t := e.symm.subset (by simp)
  have m2 : (q t).2 ∈ t := e.symm.subset (by simp)
  refine ⟨⟨t, ht, ?_, ?_⟩, ?_⟩
  · simpa only [share_un] using hw _ m1 n1.symm
  · simpa only [share_un] using hw _ m2 n2.symm
  · simpa only [share_un] using hlt

theorem singleTheorem : SingleTheorem := by
  intro V x G S v u hx hS vu
  have hπ := Real.pi_pos
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have : {p | (∃ t ∈ (∅ : Finset (Finset V)), ∀ z ∈ t, z ≠ v → share p (x z) < share p (x v)) ∧
      share p (x v) < share p (x u)} = ∅ := by ext p; simp
    rw [this, measureReal_empty]
    unfold single NoFourfold.G
    simp
  · have k0 : (0:ℝ) < S.card := by exact_mod_cast hne.card_pos
    rw [← affine_eq_single]
    refine winBeat_le hx hS vu (by positivity) ?_
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hπ k0]
end

/-! ### Numbers -/

open TwoStars SharedWinner in
lemma single_num (k : ℕ) {z s y l1 r1 l2 r2 r : ℝ} (hz : 0 < z) (hs : 0 < s) (h : s ^ 2 + 2 * z ^ 2 = 1)
    (hy : (1 - s / z) / (1 + s / z) = y) (h1 : l1 < Real.arctan s ∧ Real.arctan s < r1)
    (h2 : l2 < Real.arctan y ∧ Real.arctan y < r2)
    (hr : k / 2 * (z - 2 / 3) * Real.pi + (k + 1) * 2 * (r1 - z * (Real.pi / 4 - r2)) ≤ r * Real.pi) :
    ∃ w, 0 < w ∧ w < Real.pi / 2 ∧ k * (lossBase w / 2) + lossBeater w ≤ r := by
  have hπ := Real.pi_pos
  obtain ⟨w0, w1, e1, e2⟩ := loss_at hz hs h
  refine ⟨_, w0, w1, ?_⟩
  have h3 := arctan_refl (x := s / z) (by positivity)
  rw [hy] at h3
  rw [e2, e1, h3]
  refine le_of_mul_le_mul_right (le_trans ?_ hr) hπ
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have : Real.arctan s - z * (Real.pi / 4 - Real.arctan y) ≤ r1 - z * (Real.pi / 4 - r2) := by
    have := mul_le_mul_of_nonneg_left h2.2.le hz.le
    linarith [h1.2]
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ((k:ℝ) + 1) * 2)
  refine le_trans (le_of_eq ?_) (add_le_add_right this _)
  field_simp; ring

open TwoStars SharedWinner in
lemma single_two : ∃ w, 0 < w ∧ w < Real.pi / 2 ∧
    (2:ℕ) * (lossBase w / 2) + lossBeater w ≤ 0.02349371 := by
  have h1 : (36137410906144 / 10 ^ 14 : ℝ) < Real.arctan (49703/131499) ∧ Real.arctan (49703/131499) < 36137410906148 / 10 ^ 14 :=
    atan_bounds (l := 3779724560643 / 10000000000000) (r := 37797245606431 / 100000000000000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (26178871778022 / 10 ^ 14 : ℝ) < Real.arctan (36383/135789) ∧ Real.arctan (36383/135789) < 26178871778026 / 10 ^ 14 :=
    atan_bounds (l := 26793775637201 / 100000000000000) (r := 13396887818601 / 50000000000000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  refine single_num 2 (z := 86086/131499) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 ?_
  norm_num at p1 p2 ⊢
  linarith

open TwoStars SharedWinner in
lemma single_three : ∃ w, 0 < w ∧ w < Real.pi / 2 ∧
    (3:ℕ) * (lossBase w / 2) + lossBeater w ≤ 0.02807979 := by
  have h1 : (40373444882027 / 10 ^ 14 : ℝ) < Real.arctan (29239/68443) ∧ Real.arctan (29239/68443) < 40373444882033 / 10 ^ 14 :=
    atan_bounds (l := 42720219744897 / 100000000000000) (r := 21360109872449 / 50000000000000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (19633628287349 / 10 ^ 14 : ℝ) < Real.arctan (14519/72997) ∧ Real.arctan (14519/72997) < 19633628287353 / 10 ^ 14 :=
    atan_bounds (l := 3977971697467 / 20000000000000) (r := 2486232310917 / 12500000000000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  refine single_num 3 (z := 43758/68443) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 ?_
  norm_num at p1 p2 ⊢
  linarith

end JoinedStars
