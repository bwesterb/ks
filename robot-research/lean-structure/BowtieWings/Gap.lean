import Mates.Area

/-!
# The part of a sector in which the axis is not beaten

`a, b, c` orthonormal, lines orthogonal to `a` given by their angle in the plane of `b, c`.
`Free a b c t t' J`: the directions between the lines at `t` and `t'` that are nearer to `a` than to these two
lines and to the lines at the angles in `J`.  `gap_ge`: equal gaps are the worst case.
`first_ge`: the same with a known first line.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace BowtieWings

open TriangleRules (E)
open StarBases Polygon Mates

def Free (a b c : E) (t t' : ℝ) (J : Finset ℝ) : Set E :=
  {p | p ∈ Mates.Part a b c t t' ∧ ∀ θ ∈ J, ⟪p, at' b c θ⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

lemma measurable_Free (a b c : E) (t t' : ℝ) (J : Finset ℝ) : MeasurableSet (Free a b c t t' J) := by
  unfold Free Mates.Part
  simp only [ofPred_and, ofPred_forall]
  exact ((measurable_Between b c t t').inter ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop)))).inter
    (Finset.measurableSet_biInter J fun θ _ => measurableSet_lt (by fun_prop) (by fun_prop))

/-- The side of the line at `t`. -/
noncomputable def side (b c p : E) (t : ℝ) : ℝ := -Real.sin t * ⟪p, b⟫_ℝ + Real.cos t * ⟪p, c⟫_ℝ

lemma mem_Between {b c p : E} {t t' : ℝ} : p ∈ Between b c t t' ↔ side b c p t * side b c p t' < 0 := by
  have hS : ∀ t, ⟪p, at' b c (t + Real.pi / 2)⟫_ℝ = side b c p t := fun t => by
    rw [inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; rfl
  simp only [Between, mem_ofPred_eq, hS]

lemma side_lin (b c p : E) (t m t' : ℝ) :
    Real.sin (t' - t) * side b c p m =
      Real.sin (t' - m) * side b c p t + Real.sin (m - t) * side b c p t' := by
  have h : Real.sin (t' - t) = Real.sin (t' - m) * Real.cos (m - t) + Real.cos (t' - m) * Real.sin (m - t) := by
    rw [← Real.sin_add]; ring_nf
  simp only [side, Real.sin_sub]
  have s1 := Real.sin_sq_add_cos_sq t
  have s2 := Real.sin_sq_add_cos_sq m
  have s3 := Real.sin_sq_add_cos_sq t'
  ring

/-- **Splitting a sector at one of the lines.** -/
lemma split_ge {a b c : E} {t m t' : ℝ} (h1 : t < m) (h2 : m < t') (h3 : t' < t + Real.pi)
    {J : Finset ℝ} (hJ : ∀ θ ∈ J, t < θ ∧ θ < t') :
    sh (Free a b c t m (J.filter (· < m))) + sh (Free a b c m t' (J.filter (m < ·))) ≤
      sh (Free a b c t t' J) := by
  have hπ := Real.pi_pos
  have g1 : 0 < Real.sin (m - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have g2 : 0 < Real.sin (t' - m) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have g3 : 0 < Real.sin (t' - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- the signs of the three sides
  have left : ∀ p, p ∈ Between b c t m → side b c p t * side b c p t' < 0 ∧ 0 < side b c p m * side b c p t' := by
    intro p hp
    have hp := mem_Between.1 hp
    have l := side_lin b c p t m t'
    rcases mul_neg_iff.1 hp with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · have : side b c p t' < 0 := by
        by_contra hc
        nlinarith [mul_pos g2 q1, mul_nonneg g1.le (not_lt.1 hc), mul_neg_of_pos_of_neg g3 q2]
      exact ⟨mul_neg_of_pos_of_neg q1 this, mul_pos_of_neg_of_neg q2 this⟩
    · have : 0 < side b c p t' := by
        by_contra hc
        nlinarith [mul_neg_of_pos_of_neg g2 q1, mul_nonneg g1.le (sub_nonneg.2 (not_lt.1 hc)), mul_pos g3 q2]
      exact ⟨mul_neg_of_neg_of_pos q1 this, mul_pos q2 this⟩
  have right : ∀ p, p ∈ Between b c m t' → side b c p t * side b c p t' < 0 := by
    intro p hp
    have hp := mem_Between.1 hp
    have l := side_lin b c p t m t'
    rcases mul_neg_iff.1 hp with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · refine mul_neg_of_pos_of_neg ?_ q2
      by_contra hc
      nlinarith [mul_nonneg g2.le (sub_nonneg.2 (not_lt.1 hc)), mul_neg_of_pos_of_neg g1 q2, mul_pos g3 q1]
    · refine mul_neg_of_neg_of_pos ?_ q2
      by_contra hc
      nlinarith [mul_nonneg g2.le (not_lt.1 hc), mul_pos g1 q2, mul_neg_of_pos_of_neg g3 q1]
  have back : ∀ (p : E) (v : ℝ), ⟪p, at' b c (v + Real.pi)⟫_ℝ ^ 2 = ⟪p, at' b c v⟫_ℝ ^ 2 := by
    intro p v; rw [inner_at, inner_at, Real.cos_add_pi, Real.sin_add_pi]; ring
  rw [← sh_union _ (measurable_Free _ _ _ _ _ _)]
  · refine sh_mono ?_
    rintro p (⟨⟨hb, p1, p2⟩, hp⟩ | ⟨⟨hb, p1, p2⟩, hp⟩)
    · have far : ∀ v, m ≤ v → v ≤ t + Real.pi → ⟪p, at' b c v⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 := fun v v1 v2 =>
        far_line h1 (by linarith) v1 v2 hb p1 p2
      refine ⟨⟨mem_Between.2 (left p hb).1, p1, far _ h2.le h3.le⟩, fun θ hθ => ?_⟩
      rcases lt_or_ge θ m with h | h
      · exact hp θ (Finset.mem_filter.2 ⟨hθ, h⟩)
      · exact far θ h (by linarith [(hJ θ hθ).2])
    · have far : ∀ v, t ≤ v → v ≤ m → ⟪p, at' b c v⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 := fun v v1 v2 => by
        rw [← back]
        exact far_line h2 (by linarith) (by linarith) (by linarith) hb p1 p2
      refine ⟨⟨mem_Between.2 (right p hb), far _ le_rfl h1.le, p2⟩, fun θ hθ => ?_⟩
      rcases lt_or_ge m θ with h | h
      · exact hp θ (Finset.mem_filter.2 ⟨hθ, h⟩)
      · exact far θ (hJ θ hθ).1.le h
  · refine disjoint_left.2 fun p h h' => ?_
    exact lt_asymm (left p h.1.1).2 (mem_Between.1 h'.1.1)

lemma Free_empty (a b c : E) (t t' : ℝ) : Free a b c t t' ∅ = Mates.Part a b c t t' := by
  ext p; simp [Free]

/-- **Equal gaps are the worst case.** -/
theorem gap_ge {a b c : E} (h : Frame a b c) (n : ℕ) : ∀ {t t' : ℝ}, t < t' → t' < t + Real.pi →
    ∀ J : Finset ℝ, J.card = n → (∀ θ ∈ J, t < θ ∧ θ < t') →
    ((n:ℝ) + 1) * f ((t' - t) / (n + 1)) ≤ sh (Free a b c t t' J) := by
  induction n with
  | zero =>
    intro t t' h1 h2 J hJ _
    rw [Finset.card_eq_zero.1 hJ, Free_empty, sh_part h h1 h2]; norm_num
  | succ n ih =>
    intro t t' h1 h2 J hJ hJ'
    have ne : J.Nonempty := Finset.card_pos.1 (by omega)
    set m := J.max' ne with hm
    have mJ := J.max'_mem ne
    obtain ⟨m1, m2⟩ := hJ' m mJ
    have e1 : J.filter (· < m) = J.erase m := by
      ext θ; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h'.ne, h⟩
      · rintro ⟨h, h'⟩; exact ⟨h', lt_of_le_of_ne (J.le_max' θ h') h⟩
    have e2 : J.filter (m < ·) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun θ hθ => not_lt.2 (J.le_max' θ hθ)
    have s := split_ge (a := a) (b := b) (c := c) m1 m2 h2 hJ'
    rw [e1, e2, Free_empty, sh_part h m2 (by linarith)] at s
    have i := ih m1 (by linarith) (J.erase m) (by rw [Finset.card_erase_of_mem mJ, hJ]; rfl)
      fun θ hθ => by
        have h' := Finset.mem_erase.1 hθ
        exact ⟨(hJ' θ h'.2).1, lt_of_le_of_ne (J.le_max' θ h'.2) h'.1⟩
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have j := joint (k := (n:ℝ) + 1) (l := 1) (K := m - t) (L := t' - m) (by positivity) one_pos (by linarith)
      (by linarith) (by nlinarith [Real.pi_pos]) (by linarith)
    rw [show m - t + (t' - m) = t' - t by ring, div_one, one_mul] at j
    push_cast
    linarith

/-- **The same with a known first line**: `θ` the least angle in `J`. -/
theorem first_ge {a b c : E} (h : Frame a b c) {t t' : ℝ} (h2 : t' < t + Real.pi)
    {J : Finset ℝ} {n : ℕ} (hn : J.card = n + 1) (hJ : ∀ θ ∈ J, t < θ ∧ θ < t') {m : ℝ} (hm : m ∈ J)
    (least : ∀ θ ∈ J, m ≤ θ) :
    f (m - t) + ((n:ℝ) + 1) * f ((t' - m) / (n + 1)) ≤ sh (Free a b c t t' J) := by
  obtain ⟨m1, m2⟩ := hJ m hm
  have e1 : J.filter (m < ·) = J.erase m := by
    ext θ; simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h'.ne', h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', lt_of_le_of_ne (least θ h') (Ne.symm h)⟩
  have e2 : J.filter (· < m) = ∅ := Finset.filter_eq_empty_iff.2 fun θ hθ => not_lt.2 (least θ hθ)
  have s := split_ge (a := a) (b := b) (c := c) m1 m2 h2 hJ
  rw [e1, e2, Free_empty, sh_part h m1 (by linarith)] at s
  have := gap_ge h n m2 (by linarith) (J.erase m) (by rw [Finset.card_erase_of_mem hm, hn]; rfl)
    fun θ hθ => by
      have h' := Finset.mem_erase.1 hθ
      exact ⟨lt_of_le_of_ne (least θ h'.2) (Ne.symm h'.1), (hJ θ h'.2).2⟩
  linarith

end BowtieWings
