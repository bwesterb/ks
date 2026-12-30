import SixCycles.Statement
import TwoWinners.Main
import ReflectedRepairs.Count

/-!
# One blocker of a centre, with the turn between its two bases

`one_blocker`: a ray `a` wins a base with the mate `m` and is beaten by `b`: at most `155524 - 60000 F`, `F = (1 - 2 ⟨b, m⟩²)²`; this is one end of
041.  `turn_eq`: the turn of a centre does not depend on the mates.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace SixCycles

open Classical TriangleRules ReflectedRepairs
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule
open TwoWinners (A0 gg)
open Polygon (Frame)
open StarBases (un norm_un inner_un)
open WeightedWinners (One Fd cosq)

/-- `A₀` with the last digit of 046. -/
lemma A0_le' {a m n : E} (h : Frame a m n) : A0 ≤ 155524 / 10 ^ 7 := by
  have hπ := Real.pi_pos
  have q : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have q0 : 0 < √2 := by positivity
  have sq : (√2 / 2) ^ 2 + (√2 / 2) ^ 2 = 1 := by linear_combination q / 2
  have g := TwoWinners.one_end_ge h (c := √2 / 2) (s := √2 / 2) (by positivity) (by positivity) sq
  have e : TwoWinners.ends 1 (√2 / 2) (√2 / 2) = A0 := by
    have n4 : √(2 * (1 + (1:ℝ) ^ 2)) = 2 := by
      rw [show 2 * (1 + (1:ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have a3 : TwoWinners.gf (Real.pi / 2) = Real.pi / 3 := by
      unfold TwoWinners.gf; rw [Real.cos_pi_div_two, add_zero, ← Real.cos_pi_div_three]
      exact Real.arccos_cos (by positivity) (by linarith)
    have a4 : TwoWinners.gf (Real.pi / 4) = Real.arccos ((1 + √2 / 2) / 2) := by unfold TwoWinners.gf; rw [Real.cos_pi_div_four]
    rw [A0, TwoWinners.gf_eq (by positivity) (by linarith), TwoWinners.gf_eq (by positivity) (by linarith), a3, a4]
    unfold TwoWinners.ends; rw [n4, one_mul]; field_simp; ring
  rw [e] at g
  set b := (√2 / 2) • m + (√2 / 2) • n with hb
  have ab : ⟪a, b⟫_ℝ = 0 := by rw [hb, inner_add_right, inner_smul_right, inner_smul_right, h.ab, h.ac]; ring
  have nb : b ≠ 0 := by
    intro h0
    have : ⟪b, m⟫_ℝ = √2 / 2 := by
      have nm : ⟪n, m⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
      rw [hb, inner_add_left, real_inner_smul_left, real_inner_smul_left, nm, Polygon.inner_self_one h.nb]; ring
    rw [h0, inner_zero_left] at this; linarith
  have ne : ∀ {y : E}, ‖y‖ = 1 → y ≠ 0 := fun hy h0 => by rw [h0, norm_zero] at hy; exact zero_ne_one hy
  have ar : Around (ι := Unit) (κ := Unit) a (fun _ => (m, n)) (fun _ => b) :=
    ⟨ne h.na, fun _ => ne h.nb, fun _ => ne h.nc, fun _ => h.ab, fun _ => h.ac, fun _ => h.bc, fun _ => nb, fun _ => ab⟩
  have b1 : ‖b‖ = 1 := by
    have := h.norm_sq b
    have nm : ⟪n, m⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
    have e1 : ⟪b, m⟫_ℝ = √2 / 2 := by
      rw [hb, inner_add_left, real_inner_smul_left, real_inner_smul_left, nm, Polygon.inner_self_one h.nb]; ring
    have e2 : ⟪b, n⟫_ℝ = √2 / 2 := by
      rw [hb, inner_add_left, real_inner_smul_left, real_inner_smul_left, h.bc, Polygon.inner_self_one h.nc]; ring
    rw [real_inner_comm, ab, e1, e2] at this
    have : ‖b‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg b]
  have o := FlatBudget.one_one ar (by simp)
  refine (g.trans (measureReal_mono ?_)).trans o
  rintro p ⟨p1, p2, p3⟩
  have sh : ∀ {y : E}, ‖y‖ = 1 → share p y = ⟪p, y⟫_ℝ ^ 2 := fun hy => by unfold share; rw [hy]; simp
  refine ⟨⟨(), ?_, ?_⟩, (), ?_⟩
  · show share p m < share p a; rw [sh h.nb, sh h.na]; exact p1
  · show share p n < share p a; rw [sh h.nc, sh h.na]; exact p2
  · show share p a < share p b; rw [sh h.na, sh b1]; linarith

lemma gg_gt : (0.024 : ℝ) < gg := by
  have hπ := Real.pi_pos
  have r0 := TwoWinners.rm_pos
  have g1 : (1.41421356 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have r1 : TwoWinners.rm < 1.473627 := by
    unfold TwoWinners.rm; rw [Real.sqrt_lt' (by norm_num)]; linarith
  have r3 : TwoWinners.rm ^ 3 < 1.473627 ^ 3 := pow_lt_pow_left₀ r1 r0.le (by norm_num)
  have w : Real.pi * TwoWinners.rm ^ 3 < 3.141593 * 1.473627 ^ 3 := mul_lt_mul'' Real.pi_lt_d6 r3 hπ.le (by positivity)
  have e : gg = (3 * √2 - 4) / (Real.pi * TwoWinners.rm ^ 3) := TwoWinners.gg_closed
  rw [e, lt_div_iff₀ (by positivity)]
  norm_num at w ⊢; linarith

/-- The bound for one blocker; for turns above `0.97` it is taken smaller. -/
noncomputable def ww (F : ℝ) : ℝ := if 0.97 ≤ F then 69124 else 155524 - 60000 * F

lemma ww_le {F : ℝ} (h1 : F ≤ 1) : ww F ≤ 155524 - 60000 * F := by unfold ww; split_ifs <;> linarith

/-- **One blocker.** -/
theorem one_blocker {a m n b c : E} (h : Frame a m n) (F : Frame a b c) :
    mass (One a m n b 1) ≤ ww ((1 - 2 * ⟪b, m⟫_ℝ ^ 2) ^ 2) := by
  obtain ⟨d, hd, -, e, le⟩ := TwoWinners.normal h F
  have a0 := A0_le' h
  have g := gg_gt
  have d2 := sq_nonneg d
  have s2 : Real.sin (2 * d) ^ 2 ≤ 4 * d ^ 2 := by
    have := Real.abs_sin_le_abs (x := 2 * d)
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs, sq_abs] at this; linarith
  have gd : 0.024 * d ^ 2 ≤ gg * d ^ 2 := mul_le_mul_of_nonneg_right g.le d2
  rw [e]
  unfold ww mass
  split_ifs with h97
  · have : 0.36 ≤ d ^ 2 := by
      by_contra hc; push Not at hc
      have c := Real.one_sub_sq_div_two_le_cos (x := 2 * d)
      have o := Real.sin_sq_add_cos_sq (2 * d)
      have : 0.28 ≤ Real.cos (2 * d) := by nlinarith
      nlinarith
    linarith
  · linarith

section
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma cosq_comm (a b : E) : cosq a b = cosq b a := by unfold cosq; rw [real_inner_comm, mul_comm]

lemma Fd_comm (a b : E) : Fd a b = Fd b a := by unfold Fd; rw [cosq_comm]

/-- The other mate has the complementary squared cosine. -/
lemma cosq_add (hx : Position G x) {v e f u : V} (h1 : G.Adj v e) (h2 : G.Adj v f) (h3 : G.Adj e f) (hu : G.Adj v u) :
    cosq (x u) (x e) + cosq (x u) (x f) = 1 := by
  have := (WeightedWinners.coords hx h1 h2 h3 hu).2
  rwa [WeightedWinners.cosq_un, WeightedWinners.cosq_un] at this

lemma Fd_swap (hx : Position G x) {v e f u : V} (h1 : G.Adj v e) (h2 : G.Adj v f) (h3 : G.Adj e f) (hu : G.Adj v u) :
    Fd (x u) (x e) = Fd (x u) (x f) := by
  have := cosq_add hx h1 h2 h3 hu
  have e : cosq (x u) (x e) = 1 - cosq (x u) (x f) := by linarith
  unfold Fd; rw [e]; ring

/-- Two mates in one base give the same. -/
lemma Fd_mates (hx : Position G x) {s : Finset V} (hs : G.IsNClique 3 s) {v e f u : V} (vs : v ∈ s) (es : e ∈ s) (ev : e ≠ v)
    (fs : f ∈ s) (fv : f ≠ v) (hu : G.Adj v u) : Fd (x u) (x e) = Fd (x u) (x f) := by
  rcases eq_or_ne e f with rfl | hef
  · rfl
  · exact Fd_swap hx (hs.isClique vs es ev.symm) (hs.isClique vs fs fv.symm) (hs.isClique es fs hef) hu

/-- **The turn does not depend on the mates.** -/
theorem turn_eq (hx : Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (c2 : (through T v).card = 2) {y z : V}
    (h : Opp T v y z) : turn T x v = Fd (x y) (x z) := by
  have ex : ∃ q : V × V, Opp T v q.1 q.2 := ⟨(y, z), h⟩
  unfold turn; rw [dite_eq_left ex]
  have h' := ex.choose_spec
  generalize ex.choose = q at h'
  obtain ⟨y', z'⟩ := q
  obtain ⟨s, hs, t, ht, st, ys, yv, zt, zv⟩ := h
  obtain ⟨s', hs', t', ht', st', ys', yv', zt', zv'⟩ := h'
  have m := fun {s} (hs : s ∈ through T v) => (Finset.mem_filter.1 hs)
  have a := fun {s} (hs : s ∈ through T v) {y} (ys : y ∈ s) (yv : y ≠ v) => (hT s (m hs).1).isClique (m hs).2 ys yv.symm
  have e : through T v = {s, t} := (Finset.eq_of_subset_of_card_le (by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption)
    (by rw [c2, Finset.card_pair st])).symm
  have cs : (s' = s ∧ t' = t) ∨ (s' = t ∧ t' = s) := by
    rw [e] at hs' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at hs' ht'
    rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
    exacts [absurd rfl st', Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl st']
  show Fd (x y') (x z') = Fd (x y) (x z)
  rcases cs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Fd_mates hx (hT _ (m ht).1) (m ht).2 zt' zv' zt zv (a hs ys' yv'), Fd_comm,
      Fd_mates hx (hT _ (m hs).1) (m hs).2 ys' yv' ys yv (a ht zt zv), Fd_comm]
  · rw [Fd_mates hx (hT _ (m hs).1) (m hs).2 zt' zv' ys yv (a ht ys' yv'), Fd_comm,
      Fd_mates hx (hT _ (m ht).1) (m ht).2 ys' yv' zt zv (a hs ys yv)]

lemma cosq_le (a b : E) : 0 ≤ cosq a b ∧ cosq a b ≤ 1 := by
  unfold cosq
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a b) 2

lemma Fd_mem (a b : E) : 0 ≤ Fd a b ∧ Fd a b ≤ 1 := by
  obtain ⟨h1, h2⟩ := cosq_le a b
  unfold Fd; exact ⟨sq_nonneg _, by nlinarith⟩

lemma turn_mem (v : V) : 0 ≤ turn T x v ∧ turn T x v ≤ 1 := by
  unfold turn; split_ifs
  · exact Fd_mem _ _
  · norm_num

/-- **One blocker of a centre**: it wins `t`, and a mate `y` from the other base `s` is stronger. -/
theorem blocker_turn [Fintype V] (hx : Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (c2 : (through T v).card = 2) {s t : Finset V}
    (hs : s ∈ through T v) (ht : t ∈ through T v) (st : s ≠ t) {y : V} (ys : y ∈ s) (yv : y ≠ v) :
    mass (LF x v {t} {y}) ≤ ww (turn T x v) := by
  obtain ⟨sT, vs⟩ := mem_through.1 hs
  obtain ⟨tT, vt⟩ := mem_through.1 ht
  obtain ⟨w, h1, h2, e⟩ := TakeOver.third (hT s sT) vs ys yv.symm
  obtain ⟨m, n, k1, k2, k3, e'⟩ := TakeOver.others (hT t tT) vt
  have vy : G.Adj v y := (hT s sT).isClique vs ys yv.symm
  have mt' : m ∈ t := by rw [e']; simp
  have nt : n ∈ t := by rw [e']; simp
  have b := one_blocker (WeightedWinners.frame_of hx k1 k2 k3) (WeightedWinners.frame_of hx vy h1 h2)
  rw [WeightedWinners.cosq_un] at b
  rw [turn_eq hx hT c2 ⟨s, hs, t, ht, st, ys, yv, mt', k1.ne'⟩]
  refine (mass_mono ?_).trans b
  rintro p ⟨⟨r, hr, hw⟩, u, hu, hb⟩
  rw [Finset.mem_singleton] at hr hu; subst hr; subst hu
  have a1 := hw m mt' k1.ne'
  have a2 := hw n nt k2.ne'
  rw [Polygon.share_un, Polygon.share_un] at a1 a2 hb
  exact ⟨a1, a2, by rw [one_pow, one_mul]; exact hb⟩

end

end SixCycles
