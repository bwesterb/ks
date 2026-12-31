import ThreeForced.Sector
import ThreeForced.TableData

/-!
# 055d, section 2: the table, checked in the kernel, and the area of one third

`third_shared`: at most 260000 (in units of `10⁻⁷`, both orientations of `p` counted);  `third_private`: at most 180000.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace ThreeForced

open TriangleRules (E)
open StarBases Polygon CapRule Mates PatternRule
open Independent (ht an)

/-! ### The check -/

/-- The width of a strip from the first two bounds. -/
def wS (i : ℕ) : ℕ := min (192 - 2 * tabU.getD i 0) (2 * tabV.getD i 0)

/-- The width of a strip from all three bounds. -/
def wP (k i : ℕ) : ℕ :=
  if (tabP.getD k []).getD i 0 = 999 then 0
  else min (wS i) ((tabP.getD k []).getD i 0 + (tabQ.getD k []).getD i 0 - (tabA.getD k 0 + tabB.getD k 0))

def OkS (i : ℕ) : Prop :=
  tabU.getD i 0 ≤ 192 ∧ (tabU.getD i 0 = 0 ∨ (288 + i + 1) ^ 2 * 10 ^ 30 ≤ cl (tabU.getD i 0) ^ 2 * (250000 - (288 + i + 1) ^ 2)) ∧
  tabV.getD i 0 ≤ 192 ∧ ch (tabV.getD i 0) ^ 2 * (3 * (250000 - (288 + i) ^ 2)) ≤ 250000 * 10 ^ 30

instance : DecidablePred OkS := fun _ => by unfold OkS; infer_instance

def OkK (k : ℕ) : Prop :=
  tabA.getD k 0 ≤ 192 ∧ 32 * 10 ^ 30 ≤ cl (tabA.getD k 0) ^ 2 * (32 + k) ∧
  tabB.getD k 0 ≤ 192 ∧ 32 * 10 ^ 30 ≤ cl (tabB.getD k 0) ^ 2 * (63 - k)

instance : DecidablePred OkK := fun _ => by unfold OkK; infer_instance

def OkP (k i P Q : ℕ) : Prop :=
  (P = 999 ∧ (250000 - (288 + i) ^ 2) * (33 + k) < (288 + i) ^ 2 * (31 - k)) ∨
  (P ≤ 192 ∧ Q ≤ 192 ∧ ch P ^ 2 * ((250000 - (288 + i) ^ 2) * (33 + k)) ≤ (288 + i) ^ 2 * (31 - k) * 10 ^ 30 ∧
    (Q = 192 ∨ ch Q ^ 2 * ((250000 - (288 + i) ^ 2) * (64 - k)) ≤ (288 + i) ^ 2 * k * 10 ^ 30))

instance (k i P Q : ℕ) : Decidable (OkP k i P Q) := by unfold OkP; infer_instance

set_option maxRecDepth 100000 in
theorem okS : ∀ i < 121, OkS i := by decide +kernel

set_option maxRecDepth 100000 in
theorem okK : ∀ k < 16, OkK k := by decide +kernel

set_option maxRecDepth 100000 in
theorem okP : ∀ k < 16, ∀ i < 121, OkP k i ((tabP.getD k []).getD i 0) ((tabQ.getD k []).getD i 0) := by decide +kernel

set_option maxRecDepth 100000 in
theorem sumS : ∑ i ∈ Finset.range 121, wS i ≤ 9984 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sumP : ∀ k < 16, ∑ i ∈ Finset.range 121, wP k i ≤ 6912 := by decide +kernel

/-! ### The area -/

variable {a b c : E} {φ : ℝ}

/-- The strip number `i`: heights in `[(288+i)/500, (289+i)/500]`. -/
def Strip (a : E) (i : ℕ) : Set E := {p | ((288 + i : ℕ) : ℝ) / 500 ≤ ht a p ∧ ht a p ≤ ((288 + i : ℕ) : ℝ) / 500 + 1 / 500}

theorem strips_cover (h : Frame a b c) {p : E} (h3 : Third a b c p) (hy : Up (at' b c φ) p) : ∃ i < 121, p ∈ Strip a i := by
  have C := h3.coord h
  have t0 := C.t0
  set t := ht a p
  obtain ⟨-, c1⟩ := up_cos C hy
  have r2 := C.sq
  have r0 := C.ρ0
  have hc := Real.cos_sq_le_one (an b c p - φ)
  have t1 : t ^ 2 ≤ 2 / 3 := by
    have : 0 < 1 - t ^ 2 := by rw [← r2]; positivity
    nlinarith
  have t2 : 1 / 3 ≤ t ^ 2 := by
    have np := C.np
    have k1 : √(1 - t ^ 2) * Real.cos (an b c p) ≤ t := by
      have := h3.ba; rw [C.ha, C.hb] at this; exact le_of_mul_le_mul_left this C.np
    have k2 : √(1 - t ^ 2) * Real.sin (an b c p) ≤ t := by
      have := h3.ca; rw [C.ha, C.hc] at this; exact le_of_mul_le_mul_left this C.np
    have c0 : 0 ≤ Real.cos (an b c p) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [C.η0, Real.pi_pos]) C.η1
    have z0 : 0 ≤ Real.sin (an b c p) := Real.sin_nonneg_of_nonneg_of_le_pi C.η0 (by linarith [C.η1, Real.pi_pos])
    have q1 := pow_le_pow_left₀ (by positivity) k1 2
    have q2 := pow_le_pow_left₀ (by positivity) k2 2
    rw [mul_pow, r2] at q1 q2
    nlinarith [Real.sin_sq_add_cos_sq (an b c p)]
  have l1 : 288 ≤ 500 * t := by nlinarith
  have l2 : 500 * t < 409 := by nlinarith
  have f0 : 0 ≤ 500 * t := by linarith
  have f1 := Nat.floor_le f0
  have f2 := Nat.lt_floor_add_one (500 * t)
  have f3 : 288 ≤ ⌊500 * t⌋₊ := Nat.le_floor (by exact_mod_cast l1)
  have f4 : ⌊500 * t⌋₊ < 409 := (Nat.floor_lt f0).2 (by exact_mod_cast l2)
  refine ⟨⌊500 * t⌋₊ - 288, by omega, ?_⟩
  unfold Strip
  rw [Set.mem_ofPred_eq, Nat.add_sub_cancel' f3]
  constructor <;> linarith

/-- **The sum over the strips.** -/
theorem third_le (h : Frame a b c) {A : Set E} (hA : ∀ p ∈ A, Third a b c p ∧ Up (at' b c φ) p) {w : ℕ → ℕ} {M : ℕ}
    (hw : ∑ i ∈ Finset.range 121, w i ≤ M)
    (hs : ∀ i < 121, ∃ l u : ℝ, u - l ≤ w i * st ∧ ∀ p ∈ A, p ∈ Strip a i → an b c p ∈ Icc l u) :
    dir.real A ≤ M / 768000 := by
  have hπ := Real.pi_pos
  have e1 : A ⊆ ⋃ i ∈ Finset.range 121, A ∩ Strip a i := by
    intro p hp
    obtain ⟨i, hi, hm⟩ := strips_cover h (hA p hp).1 (hA p hp).2
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨i, hi, hp, hm⟩
  have e2 := (measureReal_mono (μ := dir) e1 (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have e3 : ∀ i ∈ Finset.range 121, dir.real (A ∩ Strip a i) ≤ (w i : ℝ) / 768000 := by
    intro i hi
    obtain ⟨l, u, h1, h2⟩ := hs i (Finset.mem_range.1 hi)
    rw [dir_real]
    refine (sh_box h (s := ((288 + i : ℕ) : ℝ) / 500) (L := 1 / 500) (by norm_num) (mul_nonneg (Nat.cast_nonneg _) st_pos.le) h1
      fun p hp => ⟨(hA p hp.1).1.a0, hp.2, h2 p hp.1 hp.2⟩).trans (le_of_eq ?_)
    unfold st; field_simp; ring
  refine e2.trans ((Finset.sum_le_sum e3).trans ?_)
  rw [← Finset.sum_div]
  have : ((∑ i ∈ Finset.range 121, w i : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hw
  push_cast at this
  gcongr

theorem strip_small {i : ℕ} (hi : i < 121) : (288 + i) ^ 2 < 250000 ∧ (288 + i + 1) ^ 2 < 250000 := by
  have h1 : 288 + i ≤ 408 := by omega
  constructor
  · calc (288 + i) ^ 2 ≤ 408 ^ 2 := Nat.pow_le_pow_left h1 2
      _ < 250000 := by norm_num
  · calc (288 + i + 1) ^ 2 ≤ 409 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ < 250000 := by norm_num

/-- The first two bounds in one interval. -/
theorem shared_interval (h : Frame a b c) (f0 : 0 ≤ φ) (f1 : φ ≤ Real.pi / 2) {i : ℕ} (hi : i < 121) :
    ∃ l u : ℝ, u - l ≤ wS i * st ∧ ∀ p, Third a b c p → Up (at' b c φ) p → p ∈ Strip a i → an b c p ∈ Icc l u := by
  obtain ⟨u1, u2, v1, v2⟩ := okS i hi
  obtain ⟨s1, s2⟩ := strip_small hi
  have hs := st_pos
  unfold wS
  rcases le_total (192 - 2 * tabU.getD i 0) (2 * tabV.getD i 0) with hm | hm
  · rw [min_eq_left hm]
    refine ⟨tabU.getD i 0 * st, Real.pi / 2 - tabU.getD i 0 * st, ?_, fun p h3 _ hp => ?_⟩
    · have : (192 : ℝ) ≤ ((192 - 2 * tabU.getD i 0 : ℕ) : ℝ) + 2 * (tabU.getD i 0 : ℕ) := by
        exact_mod_cast (by omega : 192 ≤ (192 - 2 * tabU.getD i 0) + 2 * tabU.getD i 0)
      rw [st_half]; nlinarith
    · rcases u2 with u2 | u2
      · rw [u2]; simpa using ⟨(h3.coord h).η0, (h3.coord h).η1⟩
      · exact bound1 h3 (h3.coord h) hp.1 hp.2 u1 s2 u2
  · rw [min_eq_right hm]
    refine ⟨φ - tabV.getD i 0 * st, φ + tabV.getD i 0 * st, ?_, fun p h3 hy hp => bound2 (h3.coord h) hp.1 hp.2 f0 f1 hy v1 s1 v2⟩
    push_cast; linarith

/-- **A third with a shared winner**: `10⁷` times twice the share is at most 260000. -/
theorem third_shared (h : Frame a b c) (f0 : 0 ≤ φ) (f1 : φ ≤ Real.pi / 2) {A : Set E} (hA : ∀ p ∈ A, Third a b c p ∧ Up (at' b c φ) p) :
    2 * 10 ^ 7 * dir.real A ≤ 260000 := by
  have := third_le h hA sumS fun i hi => by
    obtain ⟨l, u, h1, h2⟩ := shared_interval h f0 f1 hi
    exact ⟨l, u, h1, fun p hp => h2 p (hA p hp).1 (hA p hp).2⟩
  norm_num at this; linarith

/-- **A third with a private winner**: `e`, `d` are the parts of the mates along `a`, `s` the side of the first mate.  At most 180000. -/
theorem third_private (h : Frame a b c) (f0 : 0 ≤ φ) (f1 : φ ≤ Real.pi / 2) {e d s : ℝ} (e0 : 0 ≤ e) (d0 : 0 ≤ d) (de : d ≤ e)
    (ed : e ^ 2 + d ^ 2 = 1) (hs : s = 1 ∨ s = -1) {A : Set E} (hA : ∀ p ∈ A, Third a b c p ∧ Up (at' b c φ) p ∧
      e * ht a p + d * (√(1 - ht a p ^ 2) * Real.sin (s * (an b c p - φ))) ≤ √(1 - ht a p ^ 2) * Real.cos (s * (an b c p - φ)) ∧
      d * ht a p - e * (√(1 - ht a p ^ 2) * Real.sin (s * (an b c p - φ))) ≤ √(1 - ht a p ^ 2) * Real.cos (s * (an b c p - φ))) :
    2 * 10 ^ 7 * dir.real A ≤ 180000 := by
  have hπ := Real.pi_pos
  have hst := st_pos
  -- the interval for `d²`
  obtain ⟨k, hk, k1, k2⟩ : ∃ k : ℕ, k < 16 ∧ (k : ℝ) ≤ 32 * d ^ 2 ∧ 32 * d ^ 2 ≤ k + 1 := by
    have h2 : 32 * d ^ 2 ≤ 16 := by nlinarith
    rcases h2.eq_or_lt with h2 | h2
    · exact ⟨15, by norm_num, by norm_num; linarith, by norm_num; linarith⟩
    · have q0 : 0 ≤ 32 * d ^ 2 := by positivity
      exact ⟨⌊32 * d ^ 2⌋₊, (Nat.floor_lt q0).2 (by exact_mod_cast h2), Nat.floor_le q0, (Nat.lt_floor_add_one _).le⟩
  obtain ⟨a1, a2, b1, b2⟩ := okK k hk
  have := third_le h (fun p hp => ⟨(hA p hp).1, (hA p hp).2.1⟩) (sumP k hk) fun i hi => by
    obtain ⟨s1, -⟩ := strip_small hi
    have O := okP k hk i hi
    unfold wP
    set P := (tabP.getD k []).getD i 0
    set Q := (tabQ.getD k []).getD i 0
    rcases O with ⟨hP, hlt⟩ | ⟨p1, q1, p2, q2⟩
    · refine ⟨0, 0, by rw [ite_eq_left hP]; norm_num, fun p hp hq => ?_⟩
      obtain ⟨h3, -, w1, -⟩ := hA p hp
      exact (bound3_empty (h3.coord h) hq.1 hq.2 e0 ed w1 k2 hk s1 hlt).elim
    rw [ite_eq_right (by omega)]
    rcases le_total (wS i) (P + Q - (tabA.getD k 0 + tabB.getD k 0)) with hm | hm
    · rw [min_eq_left hm]
      obtain ⟨l, u, h1, h2⟩ := shared_interval h f0 f1 hi
      exact ⟨l, u, h1, fun p hp => h2 p (hA p hp).1 (hA p hp).2.1⟩
    rw [min_eq_right hm]
    have cast : ((P : ℝ) + Q) - ((tabA.getD k 0 : ℕ) + (tabB.getD k 0 : ℕ)) ≤ ((P + Q - (tabA.getD k 0 + tabB.getD k 0) : ℕ) : ℝ) := by
      have : ((P + Q : ℕ) : ℝ) ≤ ((P + Q - (tabA.getD k 0 + tabB.getD k 0) + (tabA.getD k 0 + tabB.getD k 0) : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      push_cast at this ⊢; linarith
    -- the ends for `θ`
    have key : ∀ p ∈ A, p ∈ Strip a i → Real.arctan e - Q * st ≤ s * (an b c p - φ) ∧ s * (an b c p - φ) ≤ P * st - Real.arctan d ∧
        (tabA.getD k 0 : ℕ) * st ≤ Real.arctan d ∧ (tabB.getD k 0 : ℕ) * st ≤ Real.arctan e := by
      intro p hp hq
      obtain ⟨h3, -, w1, w2⟩ := hA p hp
      have C := h3.coord h
      refine bound3 C hq.1 hq.2 e0 d0 ed ?_ w1 w2 k1 k2 hk s1 p1 q1 a1 b1 p2 q2 a2 b2
      have : |an b c p - φ| ≤ Real.pi / 2 := abs_le.2 ⟨by linarith [C.η0], by linarith [C.η1]⟩
      rcases hs with rfl | rfl
      · rwa [one_mul]
      · rwa [neg_one_mul, abs_neg]
    by_cases hne : ∃ p ∈ A, p ∈ Strip a i
    swap
    · push Not at hne
      exact ⟨0, 0, by rw [sub_zero]; positivity, fun p hp hq => (hne p hp hq).elim⟩
    obtain ⟨p0, hp0, hq0⟩ := hne
    obtain ⟨-, -, A1, B1⟩ := key p0 hp0 hq0
    have len : (P * st - Real.arctan d) - (Real.arctan e - Q * st) ≤ ((P + Q - (tabA.getD k 0 + tabB.getD k 0) : ℕ) : ℝ) * st := by
      have := mul_le_mul_of_nonneg_right cast hst.le
      nlinarith
    rcases hs with rfl | rfl
    · refine ⟨φ + (Real.arctan e - Q * st), φ + (P * st - Real.arctan d), by linarith, fun p hp hq => ?_⟩
      obtain ⟨h1, h2, -, -⟩ := key p hp hq
      constructor <;> linarith
    · refine ⟨φ - (P * st - Real.arctan d), φ - (Real.arctan e - Q * st), by linarith, fun p hp hq => ?_⟩
      obtain ⟨h1, h2, -, -⟩ := key p hp hq
      constructor <;> linarith
  norm_num at this; linarith

end ThreeForced
