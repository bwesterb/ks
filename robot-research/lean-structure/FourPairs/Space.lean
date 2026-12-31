import FourPairs.Count
import FourPairs.Nogood

/-!
# Section 3: coordinates of the outer rays

`p`, `q`, `h` are coordinates with `Y` on the third axis and the inner rays of one base on the first two.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting NineRequired TwoSidedRepairs

set_option linter.unusedSectionVars false

namespace FourPairs

/-- Coordinates along three vectors at right angles. -/
theorem exists_coords3 {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) :
    ∃ p q h : E → ℝ, (∀ u w, ⟪u, w⟫_ℝ = p u * p w + q u * q w + h u * h w) ∧ (p a ≠ 0 ∧ q a = 0 ∧ h a = 0) ∧ (p b = 0 ∧ q b ≠ 0 ∧ h b = 0) ∧
      (p c = 0 ∧ q c = 0 ∧ h c ≠ 0) := by
  have na := norm_pos_iff.2 ha
  have nb := norm_pos_iff.2 hb
  have nc := norm_pos_iff.2 hc
  let e : Fin 3 → E := ![‖a‖⁻¹ • a, ‖b‖⁻¹ • b, ‖c‖⁻¹ • c]
  have on : Orthonormal ℝ e := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [e, norm_smul, na.ne', nb.ne', nc.ne']
    · have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
      have hca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hac
      have hcb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact hbc
      fin_cases i <;> fin_cases j <;> simp_all [e, real_inner_smul_left, real_inner_smul_right]
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E) (ι := Fin 3) (by simp) (v := e) (s := Set.univ)
    (on.comp Subtype.val Subtype.val_injective)
  have B0 : B 0 = ‖a‖⁻¹ • a := hB 0 (Set.mem_univ _)
  have B1 : B 1 = ‖b‖⁻¹ • b := hB 1 (Set.mem_univ _)
  have B2 : B 2 = ‖c‖⁻¹ • c := hB 2 (Set.mem_univ _)
  have k : ∀ w : E, w ≠ 0 → ‖w‖⁻¹ * ⟪w, w⟫_ℝ ≠ 0 := fun w hw => mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hw)) (inner_self_ne_zero.2 hw)
  refine ⟨fun w => ⟪B 0, w⟫_ℝ, fun w => ⟪B 1, w⟫_ℝ, fun w => ⟪B 2, w⟫_ℝ, fun u w => ?_, ?_, ?_, ?_⟩
  · have := B.sum_inner_mul_inner u w
    rw [Fin.sum_univ_three] at this
    simp only [real_inner_comm (B _) u] at this
    linarith
  all_goals
    simp only [B0, B1, B2, real_inner_smul_left]
    have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
    have hca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hac
    have hcb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact hbc
  · exact ⟨k a ha, by rw [hba, mul_zero], by rw [hca, mul_zero]⟩
  · exact ⟨by rw [hab, mul_zero], k b hb, by rw [hcb, mul_zero]⟩
  · exact ⟨by rw [hac, mul_zero], by rw [hbc, mul_zero], k c hc⟩

/-- The vector `(1, m)` turned by `j` right angles. -/
def dx (j : ℕ) (m : ℝ) : ℝ := match j with | 0 => 1 | 1 => -m | 2 => -1 | _ => m
def dy (j : ℕ) (m : ℝ) : ℝ := match j with | 0 => m | 1 => 1 | 2 => -m | _ => -1

variable {V : Type} {x : V → E} {v Y : V} {F : Finset (Finset V)}

/-- Coordinates with `Y` on the third axis and `v` in the plane of the first two. -/
structure Frame (x : V → E) (v Y : V) (p q h : V → ℝ) : Prop where
  inner : ∀ a b, ⟪x a, x b⟫_ℝ = p a * p b + q a * q b + h a * h b
  pY : p Y = 0
  qY : q Y = 0
  hY : h Y ≠ 0

/-- **The outer rays at one inner pair `Y, e 0, e 1`**, for the quadrants below `J`: `e 1` has direction `(1, m)`, and the outer ray `s j` is at a right angle to
`e (j % 2)` and has the direction `(r j d, 1)`, where `d` is `(1, m)` turned by `j` right angles. -/
structure Quad (x : V → E) (v : V) (F : Finset (Finset V)) (Y : V) (p q h : V → ℝ) (J : ℕ) (t : Finset V) (m : ℝ) (e : ℕ → V) (s : ℕ → V) (r : ℕ → ℝ) : Prop where
  mem0 : e 0 ∈ act x v t
  mem1 : e 1 ∈ act x v t
  ne : e 0 ≠ e 1
  dir0 : p (e 0) + m * q (e 0) = 0
  dir1 : q (e 1) = m * p (e 1)
  out : ∀ j < J, s j ∈ outer x v F Y
  orth : ∀ j < J, ⟪x (e (j % 2)), x (s j)⟫_ℝ = 0
  pos : ∀ j < J, 0 < r j
  px : ∀ j < J, p (s j) = h (s j) * (r j * dx j m)
  py : ∀ j < J, q (s j) = h (s j) * (r j * dy j m)
  high : ∀ j < J, h (s j) ≠ 0

namespace Nine

variable (N : Nine x v F Y)
include N

theorem act_inner {t : Finset V} (ht : t ∈ through F Y) {g : V} (hg : g ∈ act x v t) : g ∈ inner' x v F Y :=
  N.mem_inner.2 ⟨t, ht, (mem_act.1 hg).1, (mem_act.1 hg).2⟩

theorem two_act {t : Finset V} (ht : t ∈ through F Y) : ∃ a b, a ≠ b ∧ act x v t = {a, b} :=
  Finset.card_eq_two.1 (by rw [N.card_act (mem_through.1 ht).1, ite_eq_left (N.through_pairs ht)])

section
variable {p q h : V → ℝ} (K : Frame x v Y p q h)
include K

theorem h_zero {a : V} (h0 : ⟪x a, x Y⟫_ℝ = 0) : h a = 0 := by
  rw [K.inner, K.pY, K.qY, mul_zero, mul_zero, zero_add, zero_add] at h0
  exact (mul_eq_zero.1 h0).resolve_right K.hY

theorem h_v : h v = 0 := N.h_zero K N.hor

theorem h_inner {g : V} (hg : g ∈ inner' x v F Y) : h g = 0 := N.h_zero K (N.inner_orth hg).1

/-- An outer ray at a right angle to an inner ray does not lie in the plane at a right angle to `Y`. -/
theorem h_outer {o g : V} (ho : o ∈ outer x v F Y) (hg : g ∈ inner' x v F Y) (k : ⟪x g, x o⟫_ℝ = 0) : h o ≠ 0 := by
  intro h0
  obtain ⟨t, ht, gt, ga⟩ := N.mem_inner.1 hg
  obtain ⟨tF, Yt⟩ := mem_through.1 ht
  have oY : ⟪x o, x Y⟫_ℝ = 0 := by rw [K.inner, h0, K.pY, K.qY]; ring
  have := mem_of_two N.rays (N.base t tF).1 gt Yt (N.inner_orth hg).2 (comm0 k) oY
  obtain ⟨⟨B, -, -, -, a⟩, n⟩ := N.mem_outer.1 ho
  exact n (N.mem_inner.2 ⟨t, ht, this, a⟩)

/-- Its projection to that plane is not zero. -/
theorem pq_outer {o : V} (ho : o ∈ outer x v F Y) {t : Finset V} (ht : t ∈ through F Y) : ¬(p o = 0 ∧ q o = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨a, b, n, e⟩ := N.two_act ht
  have ha := N.act_inner ht (show a ∈ act x v t by rw [e]; simp)
  have hb := N.act_inner ht (show b ∈ act x v t by rw [e]; simp)
  exact n (N.uniq ho ha hb (by rw [K.inner, h1, h2, N.h_inner K ha]; ring) (by rw [K.inner, h1, h2, N.h_inner K hb]; ring))

/-- An inner ray with a first coordinate zero is at a right angle to a ray on the first axis, so they lie in one base. -/
theorem same_base {s t : Finset V} (hs : s ∈ through F Y) (ht : t ∈ through F Y) {a b : V} (ha : a ∈ act x v s) (hb : b ∈ act x v t)
    (h0 : ⟪x a, x b⟫_ℝ = 0) : s = t := by
  obtain ⟨tF, Yt⟩ := mem_through.1 ht
  have ib := N.act_inner ht hb
  have ia := N.act_inner hs ha
  exact N.base_uniq hs ht (mem_act.1 ha).1 (mem_of_two N.rays (N.base t tF).1 (mem_act.1 hb).1 Yt (N.inner_orth ib).2 h0 (N.inner_orth ia).1) (N.inner_orth ia).2

/-- Two outer rays at one inner ray, on different sides, project in opposite directions. -/
theorem opposite {y z : V} {a b ρ σ : ℝ} (h1 : Side x v Y true y) (h2 : Side x v Y false z) (y1 : p y = h y * (ρ * a)) (y2 : q y = h y * (ρ * b))
    (z1 : p z = h z * (σ * a)) (z2 : q z = h z * (σ * b)) : ρ * σ < 0 := by
  simp only [Side, ite_true, Bool.false_eq_true, ite_false, K.inner, K.pY, K.qY, N.h_v K, y1, y2, z1, z2] at h1 h2
  have e1 : 0 < h y ^ 2 * (h Y * (p v * a + q v * b) * ρ) := by linarith
  have e2 : h z ^ 2 * (h Y * (p v * a + q v * b) * σ) < 0 := by linarith
  have f1 := pos_of_mul_pos_right e1 (sq_nonneg _)
  have f2 := neg_of_mul_neg_right e2 (sq_nonneg _)
  have := mul_neg_of_pos_of_neg f1 f2
  by_contra hc
  nlinarith [mul_nonneg (sq_nonneg (h Y * (p v * a + q v * b))) (not_lt.1 hc)]

/-- **An ordinary inner pair**, not the one on the axes. -/
theorem exists_quad {t0 t : Finset V} (h0 : t0 ∈ through F Y) (ht : t ∈ through F Y) (n : t ≠ t0) (hn : t ∉ exceptional x v F (Blocker x v (Rt x) F))
    {a b : V} (ha : a ∈ act x v t0) (hb : b ∈ act x v t0) (a0 : q a = 0) (b0 : p b = 0) : ∃ m e s r, 0 < m ∧ Quad x v F Y p q h 4 t m e s r := by
  -- the two inner rays, not on the axes
  obtain ⟨c, d, cd, act_t⟩ := N.two_act ht
  have hc : c ∈ act x v t := by rw [act_t]; simp
  have hd : d ∈ act x v t := by rw [act_t]; simp
  have ax : ∀ g ∈ act x v t, p g ≠ 0 ∧ q g ≠ 0 := fun g hg => by
    have := N.h_inner K (N.act_inner ht hg)
    exact ⟨fun e => n (N.same_base K ht h0 hg ha (by rw [K.inner, e, a0, this]; ring)), fun e => n (N.same_base K ht h0 hg hb (by rw [K.inner, e, b0, this]; ring))⟩
  have pr : p c * p d + q c * q d = 0 := by
    have := base_orth (N.base t (mem_through.1 ht).1).1 (mem_act.1 hc).1 (mem_act.1 hd).1 cd
    rw [K.inner, N.h_inner K (N.act_inner ht hc)] at this; linarith
  -- name them by the sign of the slope
  obtain ⟨e0, e1, m0, m1, ne, or, sl⟩ : ∃ e0 e1, e0 ∈ act x v t ∧ e1 ∈ act x v t ∧ e0 ≠ e1 ∧ p e1 * p e0 + q e1 * q e0 = 0 ∧ 0 < q e1 / p e1 := by
    obtain ⟨c1, c2⟩ := ax c hc
    obtain ⟨d1, d2⟩ := ax d hd
    rcases lt_or_gt_of_ne (div_ne_zero c2 c1) with k | k
    · refine ⟨c, d, hc, hd, cd, by linarith, ?_⟩
      have e : q c / p c * (q d / p d) = -1 := by field_simp; linarith
      by_contra hcon
      nlinarith [mul_nonneg (neg_nonneg.2 k.le) (neg_nonneg.2 (not_lt.1 hcon))]
    · exact ⟨d, c, hd, hc, cd.symm, by linarith, k⟩
  obtain ⟨p1, q1⟩ := ax e1 m1
  obtain ⟨p0, q0⟩ := ax e0 m0
  set m := q e1 / p e1 with hm
  have d1 : q e1 = m * p e1 := by rw [hm]; field_simp
  have d0 : p e0 + m * q e0 = 0 := by
    apply mul_left_cancel₀ p1
    rw [d1] at or; linear_combination or
  have i0 := N.act_inner ht m0
  have i1 := N.act_inner ht m1
  -- the blockers
  have tp := N.through_pairs ht
  have Yt := (mem_through.1 ht).2
  have blk : ∀ {g}, g ∈ act x v t → ∀ up, ∃ y, (y ∈ outer x v F Y ∧ ⟪x g, x y⟫_ℝ = 0 ∧ h y ≠ 0) ∧ Side x v Y up y := fun {g} hg up => by
    obtain ⟨y, hy, sd⟩ := both_sides tp hn (mem_act.1 hg).1 (mem_act.1 hg).2 Yt N.hor up
    obtain ⟨k1, k2⟩ := N.blocker_outer ht hg hy
    exact ⟨y, ⟨k1, k2, N.h_outer K k1 (N.act_inner ht hg) k2⟩, sd⟩
  have par0 : ∀ y, ⟪x e0, x y⟫_ℝ = 0 → h y ≠ 0 → p y = h y * (p y / h y * 1) ∧ q y = h y * (p y / h y * m) := fun y k hy => by
    rw [K.inner, N.h_inner K i0] at k
    refine ⟨by field_simp, ?_⟩
    have : q y = m * p y := by
      apply mul_left_cancel₀ q0
      linear_combination k - p y * d0
    rw [this]; field_simp
  have par1 : ∀ y, ⟪x e1, x y⟫_ℝ = 0 → h y ≠ 0 → p y = h y * (q y / h y * -m) ∧ q y = h y * (q y / h y * 1) := fun y k hy => by
    rw [K.inner, N.h_inner K i1, d1] at k
    refine ⟨?_, by field_simp⟩
    have : p y = -m * q y := by
      apply mul_left_cancel₀ p1
      linear_combination k
    rw [this]; field_simp
  -- one in each direction
  have pick : ∀ {g : V} {a b : ℝ} (f : V → ℝ), g ∈ act x v t → (∀ y, ⟪x g, x y⟫_ℝ = 0 → h y ≠ 0 → p y = h y * (f y * a) ∧ q y = h y * (f y * b)) →
      ∃ y z, (y ∈ outer x v F Y ∧ ⟪x g, x y⟫_ℝ = 0 ∧ h y ≠ 0) ∧ (z ∈ outer x v F Y ∧ ⟪x g, x z⟫_ℝ = 0 ∧ h z ≠ 0) ∧ 0 < f y ∧ f z < 0 := fun {g a b} f hg par => by
    obtain ⟨y, hy, s1⟩ := blk hg true
    obtain ⟨z, hz, s2⟩ := blk hg false
    have := N.opposite K s1 s2 (par y hy.2.1 hy.2.2).1 (par y hy.2.1 hy.2.2).2 (par z hz.2.1 hz.2.2).1 (par z hz.2.1 hz.2.2).2
    rcases mul_neg_iff.1 this with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact ⟨y, z, hy, hz, k1, k2⟩
    · exact ⟨z, y, hz, hy, k2, k1⟩
  obtain ⟨s0, s2, a0', a2, r0, r2⟩ := pick (fun y => p y / h y) m0 par0
  obtain ⟨s1, s3, a1, a3, r1, r3⟩ := pick (fun y => q y / h y) m1 par1
  refine ⟨m, fun j => if j = 0 then e0 else e1, fun j => match j with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3,
    fun j => match j with | 0 => p s0 / h s0 | 1 => q s1 / h s1 | 2 => -(p s2 / h s2) | _ => -(q s3 / h s3), sl, ?_⟩
  have P0 := par0 _ a0'.2.1 a0'.2.2
  have P2 := par0 _ a2.2.1 a2.2.2
  have P1 := par1 _ a1.2.1 a1.2.2
  have P3 := par1 _ a3.2.1 a3.2.2
  refine ⟨by simpa using m0, by simpa using m1, by simpa using ne, by simpa using d0, by simpa using d1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; interval_cases j
    exacts [a0'.1, a1.1, a2.1, a3.1]
  · intro j hj; interval_cases j
    exacts [a0'.2.1, a1.2.1, a2.2.1, a3.2.1]
  · intro j hj; interval_cases j
    exacts [r0, r1, neg_pos.2 r2, neg_pos.2 r3]
  · intro j hj; interval_cases j <;> simp only [dx]
    exacts [P0.1, P1.1, by linarith [P2.1], by linarith [P3.1]]
  · intro j hj; interval_cases j <;> simp only [dy]
    exacts [P0.2, P1.2, by linarith [P2.2], by linarith [P3.2]]
  · intro j hj; interval_cases j
    exacts [a0'.2.2, a1.2.2, a2.2.2, a3.2.2]

/-- Different inner pairs have different slopes. -/
theorem slope_ne {J J' : ℕ} {s t : Finset V} {m m' : ℝ} {e o e' o' : ℕ → V} {r r' : ℕ → ℝ} (hs : s ∈ through F Y) (ht : t ∈ through F Y)
    (Q : Quad x v F Y p q h J s m e o r) (Q' : Quad x v F Y p q h J' t m' e' o' r') (hm : m = m') : s = t := by
  subst hm
  refine N.same_base K hs ht Q.mem1 Q'.mem0 ?_
  rw [K.inner, N.h_inner K (N.act_inner hs Q.mem1), Q.dir1]
  linear_combination p (e 1) * Q'.dir0
end

/-- **The axes**: coordinates given by one inner pair, with one outer ray at each of its two rays in the positive directions. -/
theorem exists_frame {t : Finset V} (ht : t ∈ through F Y) : ∃ p q h, Frame x v Y p q h ∧ (∃ a ∈ act x v t, q a = 0) ∧ (∃ b ∈ act x v t, p b = 0) ∧
    ∃ e s r, Quad x v F Y p q h 2 t 0 e s r := by
  obtain ⟨tF, Yt⟩ := mem_through.1 ht
  obtain ⟨a, b, ab, act_t⟩ := N.two_act ht
  have ha : a ∈ act x v t := by rw [act_t]; simp
  have hb : b ∈ act x v t := by rw [act_t]; simp
  have ia := N.act_inner ht ha
  have ib := N.act_inner ht hb
  have bl : ∀ g ∈ act x v t, ∃ y ∈ outer x v F Y, ⟪x g, x y⟫_ℝ = 0 := fun g hg => by
    obtain ⟨y, hy⟩ := exists_blocker N.rays N.base rt_retained (forbids_of N.forces) N.nine tF (mem_act.1 hg).1 (mem_act.1 hg).2
    exact ⟨y, (N.blocker_outer ht hg hy).1, (N.blocker_outer ht hg hy).2⟩
  obtain ⟨y, yo, yb⟩ := bl b hb
  obtain ⟨z, zo, za⟩ := bl a ha
  obtain ⟨p, q, h, i, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := exists_coords3 (N.rays.ne_zero a) (N.rays.ne_zero b) (N.rays.ne_zero Y)
    (base_orth (N.base t tF).1 (mem_act.1 ha).1 (mem_act.1 hb).1 ab) (N.inner_orth ia).1 (N.inner_orth ib).1
  have K0 : Frame x v Y (fun a => p (x a)) (fun a => q (x a)) (fun a => h (x a)) := ⟨fun _ _ => i _ _, c1, c2, c3⟩
  have hy := N.h_outer K0 yo ib yb
  have hz := N.h_outer K0 zo ia za
  have y2 : q (x y) = 0 := by
    rw [i, b1, b3] at yb; simpa [b2] using yb
  have z1 : p (x z) = 0 := by
    rw [i, a2, a3] at za; simpa [a1] using za
  have y1 : p (x y) ≠ 0 := fun k => N.pq_outer K0 yo ht ⟨k, y2⟩
  have z2 : q (x z) ≠ 0 := fun k => N.pq_outer K0 zo ht ⟨z1, k⟩
  -- signs of the two axes
  obtain ⟨ε, εs, εp⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ 0 < ε * p (x y) / h (x y) := by
    rcases lt_or_gt_of_ne (div_ne_zero y1 hy) with k | k
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, neg_div]; linarith⟩
    · exact ⟨1, by norm_num, by rw [one_mul]; exact k⟩
  obtain ⟨δ, δs, δp⟩ : ∃ δ : ℝ, δ * δ = 1 ∧ 0 < δ * q (x z) / h (x z) := by
    rcases lt_or_gt_of_ne (div_ne_zero z2 hz) with k | k
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, neg_div]; linarith⟩
    · exact ⟨1, by norm_num, by rw [one_mul]; exact k⟩
  refine ⟨fun a => ε * p (x a), fun a => δ * q (x a), fun a => h (x a), ⟨fun u w => ?_, by simp [c1], by simp [c2], c3⟩, ⟨a, ha, by simp [a2]⟩, ⟨b, hb, by simp [b1]⟩,
    fun j => if j = 0 then b else a, fun j => if j = 0 then y else z, fun j => if j = 0 then ε * p (x y) / h (x y) else δ * q (x z) / h (x z), ?_⟩
  · rw [i]; linear_combination -(p (x u) * p (x w)) * εs - (q (x u) * q (x w)) * δs
  · refine ⟨by simpa using hb, by simpa using ha, by simpa using ab.symm, by simp [b1], by simp [a2], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro j hj <;>
      interval_cases j <;> simp only [dx, dy, ite_true, one_ne_zero, ite_false]
    exacts [yo, zo, yb, za, εp, δp, by field_simp, by rw [z1]; simp, by rw [y2]; simp, by field_simp, hy, hz]

end Nine

end FourPairs
