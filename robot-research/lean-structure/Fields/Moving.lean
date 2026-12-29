import Fields.Main

/-! # The system on 36 rays that moves

Thirty rays stand still; six depend on a parameter `s` and on `t`, a root of a quadratic equation
over `ℚ(s)` (a curve of genus 1, so no rational parametrisation).  At `s = -9/4`, `t = -3/8` all rays
have whole-number coordinates (`moving36`, the list of moving36-whole.txt). -/

namespace Fields

open TriangleRules
open scoped InnerProductSpace

/-- The 36 rays in whole numbers. -/
def moving36 : Fin 36 → Fin 3 → ℤ :=
  ![![1, 1, 2], ![1, -1, -2], ![1, 1, 0], ![1, -1, 0], ![2, 0, 1], ![1, -1, 1], ![1, -1, -1],
    ![1, 1, 1], ![1, 1, -1], ![0, 1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 0, 1], ![0, 1, 1],
    ![0, 1, -1], ![0, 2, -1], ![1, 1, -2], ![1, 0, 0], ![0, 1, 2], ![1, -2, -1], ![0, 2, 1],
    ![1, 0, -2], ![2, -1, 1], ![2, -1, -1], ![1, 2, 1], ![1, 2, -1], ![2, 1, 1], ![4, -13, 5],
    ![0, 1, -2], ![7, -4, 20], ![8, -11, -5], ![5, 10, 22], ![2, -1, 0], ![1, 2, 0], ![16, 3, -5],
    ![16, 13, -3]]

/-- Neighbours in the graph of right angles, as bit sets. -/
def nbrs : List ℕ :=
  [33032, 32820, 4202, 70021, 2163202, 34376525830, 100680708, 8472584, 4727817, 2235408, 34081600,
   16778912, 12885033484, 4342048, 75636928, 393219, 1048728, 269808128, 33718272, 268436736,
   268632064, 71303696, 8592040192, 8589951104, 4563404832, 4295230528, 1210073152, 19394461696,
   18481152, 52613349376, 34963718144, 21609054208, 10787753984, 4307554304, 2818572288, 1610612768]

/-- The 19 bases, in a good order for the search. -/
def tris : List (Fin 36 × Fin 36 × Fin 36) :=
  [(9, 12, 17), (13, 14, 17), (9, 10, 11), (6, 14, 26), (6, 10, 25), (4, 9, 21), (1, 2, 5),
   (2, 3, 12), (8, 13, 22), (12, 32, 33), (7, 14, 23), (5, 11, 24), (3, 7, 16), (17, 20, 28),
   (15, 17, 18), (0, 3, 8), (8, 10, 19), (29, 30, 35), (27, 31, 34)]

/-- `a` and `b` are joined. -/
def joined (a b : Fin 36) : Bool := (nbrs.getD a 0).testBit b

/-- Search over the bases: one ray of each has colour 1, its neighbours get 0 (`used`: bit set of
the rays with colour 0).  `true`: every branch fails. -/
def refute : List (Fin 36 × Fin 36 × Fin 36) → ℕ → Bool
  | [], _ => false
  | (a, b, c) :: T, used =>
    (used.testBit a || refute T (used ||| nbrs.getD a 0)) &&
    (used.testBit b || refute T (used ||| nbrs.getD b 0)) &&
    (used.testBit c || refute T (used ||| nbrs.getD c 0))

theorem refute_sound (c : Set (Fin 36)) (hc : ∀ v ∈ c, ∀ w ∈ c, joined v w = false) :
    ∀ (T : List (Fin 36 × Fin 36 × Fin 36)) (used : ℕ), (∀ v ∈ c, used.testBit v = false) →
      refute T used = true → ∃ t ∈ T, t.1 ∉ c ∧ t.2.1 ∉ c ∧ t.2.2 ∉ c := by
  intro T
  induction T with
  | nil => intro used _ h; simp [refute] at h
  | cons t T ih =>
    intro used hz h
    obtain ⟨p, q, r⟩ := t
    simp only [refute, Bool.and_eq_true, Bool.or_eq_true] at h
    have key : ∀ v ∈ c, (used.testBit v = true ∨ refute T (used ||| nbrs.getD v 0) = true) →
        ∃ t ∈ (p, q, r) :: T, t.1 ∉ c ∧ t.2.1 ∉ c ∧ t.2.2 ∉ c := by
      intro v hv h
      rcases h with h | h
      · rw [hz v hv] at h; simp at h
      · obtain ⟨t, ht, h⟩ := ih _ (fun w hw => by
          rw [Nat.testBit_or, hz w hw, Bool.false_or]; exact hc v hv w hw) h
        exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    by_cases hp : p ∈ c
    · exact key p hp h.1.1
    by_cases hq : q ∈ c
    · exact key q hq h.1.2
    by_cases hr : r ∈ c
    · exact key r hr h.2
    exact ⟨_, List.mem_cons_self, hp, hq, hr⟩

theorem refuted : refute tris 0 = true := by decide +kernel

theorem tris_check : (tris.all fun t => t.1 != t.2.1 && (t.1 != t.2.2 && (t.2.1 != t.2.2 &&
    (joined t.1 t.2.1 && (joined t.1 t.2.2 && joined t.2.1 t.2.2))))) = true := by decide +kernel

theorem tris_joined (t : Fin 36 × Fin 36 × Fin 36) (ht : t ∈ tris) :
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    joined t.1 t.2.1 = true ∧ joined t.1 t.2.2 = true ∧ joined t.2.1 t.2.2 = true := by
  have := List.all_eq_true.1 tris_check t ht
  simpa only [Bool.and_eq_true, bne_iff_ne] using this

/-- Vectors with these right angles, nonzero and on different lines, are a system. -/
theorem ks_of_graph (x : Fin 36 → E) (h0 : ∀ v, x v ≠ 0)
    (h1 : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (h2 : ∀ v w, joined v w = true → ⟪x v, x w⟫_ℝ = 0) :
    IsKS x := by
  refine ⟨h0, h1, fun c hc => ?_⟩
  have hirr : ∀ v, joined v v = false := by decide +kernel
  obtain ⟨t, ht, a, b, d⟩ := refute_sound c (fun v hv w hw => by
      by_cases e : v = w
      · rw [e]; exact hirr w
      · by_contra hj
        exact hc v hv w hw e (h2 v w (by simpa using hj))) tris 0 (by simp) refuted
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := tris_joined t ht
  exact ⟨t.1, t.2.1, t.2.2, e1, e2, e3, h2 _ _ e4, h2 _ _ e5, h2 _ _ e6, a, b, d⟩

/-! ### Real vectors by coordinates -/

noncomputable def toE (v : Fin 3 → ℝ) : E := WithLp.toLp 2 v

theorem inner_toE (u v : Fin 3 → ℝ) : ⟪toE u, toE v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [toE, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- Sum of squares of the coordinates of the cross product. -/
def crossSq {R : Type*} [CommRing R] (u v : Fin 3 → R) : R :=
  (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2

theorem not_parallel_of_cross {u v : Fin 3 → ℝ} (h : crossSq u v ≠ 0) (r : ℝ) :
    toE v ≠ r • toE u := by
  intro e
  have e' : ∀ i, v i = r * u i := fun i => congrFun (congrArg WithLp.ofLp e) i
  apply h; unfold crossSq; rw [e' 0, e' 1, e' 2]; ring

theorem ne_zero_of_cross {u v : Fin 3 → ℝ} (h : crossSq u v ≠ 0) : toE u ≠ 0 := by
  intro e
  have e' : ∀ i, u i = 0 := fun i => congrFun (congrArg WithLp.ofLp e) i
  apply h; unfold crossSq; rw [e' 0, e' 1, e' 2]; ring

theorem int_cross : ∀ v w : Fin 36, v ≠ w → crossSq (moving36 v) (moving36 w) ≠ 0 := by
  decide +kernel

theorem int_orth : ∀ v w : Fin 36, joined v w = true ↔ v ≠ w ∧ moving36 v 0 * moving36 w 0
    + moving36 v 1 * moving36 w 1 + moving36 v 2 * moving36 w 2 = 0 := by decide +kernel

/-- **The 36 whole-number rays are a Kochen-Specker system.** -/
theorem moving36_isKS : IsKS fun v => intRay (moving36 v) := by
  have hc : ∀ v w, v ≠ w → crossSq (fun i => (moving36 v i : ℝ)) (fun i => (moving36 w i : ℝ)) ≠ 0 := by
    intro v w h
    have := int_cross v w h
    unfold crossSq at this ⊢; beta_reduce; exact_mod_cast this
  refine ks_of_graph _ (fun v => ?_) (fun v w h => not_parallel_of_cross (hc v w h)) fun v w h => ?_
  · have : v ≠ v + 1 := by revert v; decide
    exact ne_zero_of_cross (hc v _ this)
  · have := ((int_orth v w).1 h).2
    rw [inner_intRay, Fin.sum_univ_three]; exact_mod_cast this

/-! ### The motion -/

/-- The rays at parameters `s`, `t`: rays 27, 31, 34 and 30, 35, 29 turn, the others stand still. -/
def mray (s t : ℝ) (v : Fin 36) : Fin 3 → ℝ :=
  if v = 27 then ![-1, 1 - s, 1 + s]
  else if v = 31 then ![1 + s, 2 + 2 * s, 2 * s - 1]
  else if v = 34 then ![(1 - s) * (2 * s - 1) - (1 + s) * (2 + 2 * s), (1 + s) ^ 2 + (2 * s - 1),
    -(2 + 2 * s) - (1 - s) * (1 + s)]
  else if v = 30 then ![-1, 1 - t, 1 + t]
  else if v = 35 then ![2, 2 + t, t]
  else if v = 29 then ![-2 * t ^ 2 - 2 * t - 2, 2 + 3 * t, t - 4]
  else fun i => (moving36 v i : ℝ)

/-- The equation between the parameters: the right angle between rays 29 and 34. -/
def curve (s t : ℝ) : ℝ := 8 * s ^ 2 * t ^ 2 + 12 * s ^ 2 * t + 6 * s ^ 2 + 2 * s * t ^ 2 +
  12 * s * t + 18 * s + 6 * t ^ 2 + 3 * t + 18

/-- `mray` at `s = -9/4`, `t = -3/8` in terms of the whole-number rays. -/
def scale (v : Fin 36) : ℚ :=
  if v = 27 then -1/4 else if v = 31 then -1/4 else if v = 34 then -21/16
  else if v = 30 then -1/8 else if v = 35 then 1/8 else if v = 29 then -7/32 else 1

theorem mray_start (v : Fin 36) (i : Fin 3) :
    mray (-9/4) (-3/8) v i = (scale v : ℝ) * (moving36 v i : ℝ) := by
  by_cases h : v = 27 ∨ v = 31 ∨ v = 34 ∨ v = 30 ∨ v = 35 ∨ v = 29
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [mray, scale, moving36] <;> norm_num
  · push Not at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp [mray, scale, h1, h2, h3, h4, h5, h6]

/-- Coordinates of a joined pair: all inner products vanish on the curve. -/
theorem mray_orth {s t : ℝ} (h : curve s t = 0) : ∀ v w : Fin 36, joined v w = true →
    mray s t v 0 * mray s t w 0 + mray s t v 1 * mray s t w 1 + mray s t v 2 * mray s t w 2 = 0 := by
  -- the pairs with a moving ray
  let mv : Fin 36 → Prop := fun v => v = 27 ∨ v = 31 ∨ v = 34 ∨ v = 30 ∨ v = 35 ∨ v = 29
  have still : ∀ v, ¬mv v → mray s t v = fun i => (moving36 v i : ℝ) := by
    intro v hv
    simp only [mv, not_or] at hv
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
    simp [mray, h1, h2, h3, h4, h5, h6]
  have main : ∀ v w, joined v w = true → mv v → mray s t v 0 * mray s t w 0
      + mray s t v 1 * mray s t w 1 + mray s t v 2 * mray s t w 2 = 0 := by
    intro v w hj hv
    have hl : (v, w) ∈ [((27 : Fin 36), (26 : Fin 36)), (27, 31), (27, 34), (31, 27), (31, 32),
        (31, 34), (34, 27), (34, 29), (34, 31), (30, 26), (30, 29), (30, 35), (35, 5), (35, 29),
        (35, 30), (29, 30), (29, 34), (29, 35)] := by
      have : ∀ v w, joined v w = true → (v = 27 ∨ v = 31 ∨ v = 34 ∨ v = 30 ∨ v = 35 ∨ v = 29) →
        (v, w) ∈ [((27 : Fin 36), (26 : Fin 36)), (27, 31), (27, 34), (31, 27), (31, 32),
        (31, 34), (34, 27), (34, 29), (34, 31), (30, 26), (30, 29), (30, 35), (35, 5), (35, 29),
        (35, 30), (29, 30), (29, 34), (29, 35)] := by decide +kernel
      exact this v w hj hv
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
    unfold curve at h
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [mray, moving36] <;> first | ring1 | linear_combination h
  intro v w hj
  by_cases hv : mv v
  · exact main v w hj hv
  by_cases hw : mv w
  · have hj' : joined w v = true := by
      have : ∀ v w, joined v w = joined w v := by decide +kernel
      rw [this]; exact hj
    rw [← main w v hj' hw]; ring
  · rw [still v hv, still w hw]; beta_reduce
    exact_mod_cast ((int_orth v w).1 hj).2

/-- The second parameter as a function of the first. -/
noncomputable def tOf (s : ℝ) : ℝ :=
  (-(12 * s ^ 2 + 12 * s + 3) + √(-3 * (16 * s ^ 4 + 112 * s ^ 3 + 216 * s ^ 2 + 168 * s + 141))) /
    (2 * (8 * s ^ 2 + 2 * s + 6))

theorem tOf_cont : Continuous tOf := by
  unfold tOf
  refine Continuous.div (by fun_prop) (by fun_prop) fun s => ?_
  nlinarith [sq_nonneg (s + 1), sq_nonneg s]

theorem tOf_start : tOf (-9/4) = -3/8 := by
  unfold tOf
  have : √(-3 * (16 * (-9/4 : ℝ) ^ 4 + 112 * (-9/4) ^ 3 + 216 * (-9/4) ^ 2 + 168 * (-9/4) + 141))
      = 21/4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  rw [this]; norm_num

theorem curve_tOf {s : ℝ} (h : 0 ≤ -3 * (16 * s ^ 4 + 112 * s ^ 3 + 216 * s ^ 2 + 168 * s + 141)) :
    curve s (tOf s) = 0 := by
  have hA : 8 * s ^ 2 + 2 * s + 6 ≠ 0 := by nlinarith [sq_nonneg (s + 1), sq_nonneg s]
  have hy := Real.mul_self_sqrt h
  unfold curve tOf
  generalize √(-3 * (16 * s ^ 4 + 112 * s ^ 3 + 216 * s ^ 2 + 168 * s + 141)) = y at *
  have : ∀ t, 2 * (8 * s ^ 2 + 2 * s + 6) * t = -(12 * s ^ 2 + 12 * s + 3) + y →
      (8 * s ^ 2 + 2 * s + 6) * (8 * s ^ 2 * t ^ 2 + 12 * s ^ 2 * t + 6 * s ^ 2 + 2 * s * t ^ 2 +
        12 * s * t + 18 * s + 6 * t ^ 2 + 3 * t + 18) = 0 := by
    intro t ht
    have e : y = 2 * (8 * s ^ 2 + 2 * s + 6) * t + (12 * s ^ 2 + 12 * s + 3) := by linear_combination -ht
    rw [e] at hy
    linear_combination (1 / 4 : ℝ) * hy
  exact (mul_eq_zero.1 (this _ (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hA)))).resolve_left hA

theorem mray_cont (v : Fin 36) (i : Fin 3) : Continuous fun s => mray s (tOf s) v i := by
  have ht := tOf_cont
  unfold mray
  split_ifs <;> fin_cases i <;> simp <;> fun_prop

/-- The moving system. -/
noncomputable def motion (s : ℝ) (v : Fin 36) : E := toE (mray s (tOf s) v)

/-- **The 36-ray system moves.**  Near `s = -9/4` the rays `motion s v`, continuous in `s`, are a
Kochen-Specker system for every `s`, with the same 79 right angles as the whole-number system,
whose rays they are at `s = -9/4`; and no two positions are congruent. -/
theorem moving36_moves :
    (∀ v, Continuous fun s => motion s v) ∧
    (∀ v, ∃ r : ℝ, r ≠ 0 ∧ motion (-9/4) v = r • intRay (moving36 v)) ∧
    ∃ ε > 0, (∀ s, |s - (-9/4)| < ε → IsKS (motion s) ∧
        orthGraph (motion s) = orthGraph fun v => intRay (moving36 v)) ∧
      ∀ s s', |s - (-9/4)| < ε → |s' - (-9/4)| < ε → s ≠ s' → ¬Congruent (motion s) (motion s') := by
  have hsc : ∀ v, (scale v : ℝ) ≠ 0 := by
    have : ∀ v, scale v ≠ 0 := by decide +kernel
    exact fun v => by exact_mod_cast this v
  have hst : ∀ v i, mray (-9/4) (tOf (-9/4)) v i = (scale v : ℝ) * (moving36 v i : ℝ) := by
    intro v i; rw [tOf_start]; exact mray_start v i
  refine ⟨fun v => ?_, fun v => ⟨scale v, hsc v, ?_⟩, ?_⟩
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => mray_cont v i)
  · ext i; simp [motion, toE, intRay, hst]
  -- open conditions
  have c1 : ∀ v w, v ≠ w → ∀ᶠ s in nhds (-9/4 : ℝ),
      crossSq (mray s (tOf s) v) (mray s (tOf s) w) ≠ 0 := by
    intro v w hvw
    have hc : Continuous fun s => crossSq (mray s (tOf s) v) (mray s (tOf s) w) := by
      have hv := mray_cont v; have hw := mray_cont w
      unfold crossSq
      exact ((((hv 1).mul (hw 2)).sub ((hv 2).mul (hw 1))).pow 2).add
        ((((hv 2).mul (hw 0)).sub ((hv 0).mul (hw 2))).pow 2) |>.add
        ((((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))).pow 2)
    refine hc.continuousAt.eventually_ne ?_
    have e : crossSq (mray (-9/4) (tOf (-9/4)) v) (mray (-9/4) (tOf (-9/4)) w)
        = ((scale v : ℝ) * scale w) ^ 2 * ((crossSq (moving36 v) (moving36 w) : ℤ) : ℝ) := by
      unfold crossSq; simp only [hst]; push_cast; ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (hsc v) (hsc w)))
      (by exact_mod_cast int_cross v w hvw)
  have c2 : ∀ v w, v ≠ w → joined v w = false → ∀ᶠ s in nhds (-9/4 : ℝ),
      ⟪motion s v, motion s w⟫_ℝ ≠ 0 := by
    intro v w hvw hj
    simp only [motion, inner_toE]
    have hv := mray_cont v; have hw := mray_cont w
    have hc : Continuous fun s => mray s (tOf s) v 0 * mray s (tOf s) w 0
        + mray s (tOf s) v 1 * mray s (tOf s) w 1 + mray s (tOf s) v 2 * mray s (tOf s) w 2 :=
      (((hv 0).mul (hw 0)).add ((hv 1).mul (hw 1))).add ((hv 2).mul (hw 2))
    refine hc.continuousAt.eventually_ne ?_
    have e : mray (-9/4) (tOf (-9/4)) v 0 * mray (-9/4) (tOf (-9/4)) w 0
        + mray (-9/4) (tOf (-9/4)) v 1 * mray (-9/4) (tOf (-9/4)) w 1
        + mray (-9/4) (tOf (-9/4)) v 2 * mray (-9/4) (tOf (-9/4)) w 2
        = ((scale v : ℝ) * scale w) * ((moving36 v 0 * moving36 w 0 + moving36 v 1 * moving36 w 1
          + moving36 v 2 * moving36 w 2 : ℤ) : ℝ) := by
      simp only [hst]; push_cast; ring
    rw [e]
    refine mul_ne_zero (mul_ne_zero (hsc v) (hsc w)) ?_
    have : ¬joined v w = true := by simp [hj]
    rw [int_orth] at this
    exact_mod_cast fun h => this ⟨hvw, h⟩
  have c3 : ∀ᶠ s in nhds (-9/4 : ℝ),
      0 < -3 * (16 * s ^ 4 + 112 * s ^ 3 + 216 * s ^ 2 + 168 * s + 141) := by
    refine Filter.Tendsto.eventually_const_lt (u := (0 : ℝ)) ?_
      (Continuous.tendsto (by fun_prop) (-9/4 : ℝ))
    norm_num
  have all : ∀ᶠ s in nhds (-9/4 : ℝ), (∀ v w, v ≠ w →
      crossSq (mray s (tOf s) v) (mray s (tOf s) w) ≠ 0) ∧ (∀ v w, v ≠ w → joined v w = false →
      ⟪motion s v, motion s w⟫_ℝ ≠ 0) ∧
      0 < -3 * (16 * s ^ 4 + 112 * s ^ 3 + 216 * s ^ 2 + 168 * s + 141) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ c3)
    · simp only [Filter.eventually_all]; exact c1
    · simp only [Filter.eventually_all]; exact c2
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 all
  simp only [Real.dist_eq] at hall
  have ks : ∀ s, |s - (-9/4)| < ε → IsKS (motion s) := by
    intro s hs
    obtain ⟨h1, -, h3⟩ := hall hs
    refine ks_of_graph _ (fun v => ?_) (fun v w h => not_parallel_of_cross (h1 v w h)) fun v w h => ?_
    · have : v ≠ v + 1 := by revert v; decide
      exact ne_zero_of_cross (h1 v _ this)
    · rw [motion, motion, inner_toE]; exact mray_orth (curve_tOf h3.le) v w h
  refine ⟨ε, hε, fun s hs => ⟨ks s hs, ?_⟩, ?_⟩
  · obtain ⟨-, h2, h3⟩ := hall hs
    ext v w
    rw [orthGraph_adj, orthGraph_adj, inner_intRay, Fin.sum_univ_three]
    have h4 : (v ≠ w ∧ ((moving36 v 0 * moving36 w 0 + moving36 v 1 * moving36 w 1
        + moving36 v 2 * moving36 w 2 : ℤ) : ℝ) = 0) ↔ joined v w = true := by
      rw [int_orth]; exact_mod_cast Iff.rfl
    rw [h4]
    constructor
    · rintro ⟨hvw, h⟩
      by_contra hj
      exact h2 v w hvw (by simpa using hj) h
    · intro hj
      refine ⟨((int_orth v w).1 hj).1, ?_⟩
      rw [motion, motion, inner_toE]; exact mray_orth (curve_tOf h3.le) v w hj
  · intro s s' hs hs' hne hc
    apply hne
    have i1 := invariant_congr hc (ks s' hs').ne_zero 27 [7]
    have i2 := invariant_congr hc (ks s' hs').ne_zero 27 [2, 7]
    have N : ∀ s : ℝ, 0 < 1 + (1 - s) ^ 2 + (1 + s) ^ 2 := fun s => by positivity
    have f1 : ∀ s, invariant (motion s) 27 [7] = 1 / (3 * (1 + (1 - s) ^ 2 + (1 + s) ^ 2)) := by
      intro s
      have := (N s).ne'
      simp only [invariant, List.cons_append, List.nil_append, walkProd, motion, inner_toE]
      simp [mray, moving36]
      field_simp; ring
    have f2 : ∀ s, invariant (motion s) 27 [2, 7] = -s / (3 * (1 + (1 - s) ^ 2 + (1 + s) ^ 2)) := by
      intro s
      have := (N s).ne'
      simp only [invariant, List.cons_append, List.nil_append, walkProd, motion, inner_toE]
      simp [mray, moving36]
      field_simp; ring
    rw [f1, f1] at i1
    rw [f2, f2] at i2
    have n1 := (N s).ne'; have n2 := (N s').ne'
    have e : -s * (1 / (3 * (1 + (1 - s) ^ 2 + (1 + s) ^ 2)))
        = -s' * (1 / (3 * (1 + (1 - s) ^ 2 + (1 + s) ^ 2))) := by
      nth_rw 2 [i1]; rw [mul_one_div, mul_one_div]; exact i2
    have := mul_right_cancel₀ (by positivity) e
    linarith

end Fields
