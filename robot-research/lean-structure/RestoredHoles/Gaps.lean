import RestoredHoles.Pair

/-!
# The savings of one half circle and of one ray (062h §§1-2)
-/

open Finset HoleLimits
namespace RestoredHoles

variable {U : ℝ → ℝ}

/-- The allowance of a half circle with `k` gaps. -/
noncomputable def allow (k : ℕ) : ℝ := (3 - k) * ka + (k - 2) * kb

theorem half_jensen (T : LossTable U) {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ} (h0 : ∀ i < k, 0 < u i) (hs : ∑ i ∈ range k, u i = Real.pi / 2) :
    ∑ i ∈ range k, U (u i) ≤ k * U (Real.pi / 2 / k) := by
  have := T.jensen (range k) u (by simpa using (by omega : k ≠ 0)) (fun i hi => h0 i (mem_range.1 hi)) hs.le
  rwa [card_range] at this

theorem half_le (T : LossTable U) {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ} (h0 : ∀ i < k, 0 < u i) (hs : ∑ i ∈ range k, u i = Real.pi / 2) :
    ∑ i ∈ range k, U (u i) ≤ allow k := by
  refine (half_jensen T hk h0 hs).trans ?_
  have hp := Real.pi_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have := T.line (s := Real.pi / 2 / k) (by positivity) (by
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | h3
    · right; right; push_cast; linarith
    · right; left; push_cast; ring
    · left
      rw [div_le_iff₀ hk0]
      have : (3 : ℝ) ≤ k := by exact_mod_cast h3
      nlinarith)
  have := mul_le_mul_of_nonneg_left this hk0.le
  refine this.trans (le_of_eq ?_)
  unfold allow; field_simp; ring

/-- **One gap, or at least five.** -/
theorem half_big (T : MoreLoss U) {k : ℕ} (hk : k = 1 ∨ 5 ≤ k) {u : ℕ → ℝ} (h0 : ∀ i < k, 0 < u i) (hs : ∑ i ∈ range k, u i = Real.pi / 2) :
    ∑ i ∈ range k, U (u i) ≤ allow k - 5240 * mil := by
  refine (half_jensen T.toLossTable (by omega) h0 hs).trans ?_
  have hp := Real.pi_pos
  have t90 := T.at90; have t18 := T.at18; have t22 := T.at22; have t22' := T.at22'
  unfold allow ka kb mil
  rcases hk with rfl | hk
  · push_cast; rw [div_one]; linarith
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have key : U (Real.pi / 2 / k) ≤ U (Real.pi / 10) - 40 * (U (Real.pi / 8) - U (Real.pi / 10)) * (1 / 10 - 1 / (2 * k)) := by
    rcases hk5.eq_or_lt with h5 | h5
    · rw [← h5]; norm_num; rw [show Real.pi / 2 / 5 = Real.pi / 10 by ring]
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (2 * k) := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; positivity
    have t1 : t < 1 / 10 := by rw [ht]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    rw [← ht, show Real.pi / 2 / k = t * Real.pi by rw [ht]; field_simp]
    have c := T.concave.slope_anti_adjacent (x := t * Real.pi) (y := Real.pi / 10) (z := Real.pi / 8) (Set.mem_Ici.2 (by positivity))
      (Set.mem_Ici.2 (by positivity)) (by nlinarith) (by linarith)
    rw [div_le_div_iff₀ (by linarith) (by nlinarith)] at c
    have c' : (U (Real.pi / 8) - U (Real.pi / 10)) * (1 / 10 - t) ≤ (U (Real.pi / 10) - U (t * Real.pi)) * (1 / 40) := by
      refine le_of_mul_le_mul_right ?_ hp; nlinarith
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  refine (mul_le_mul_of_nonneg_left key hk0.le).trans ?_
  have e : (k : ℝ) * (U (Real.pi / 10) - 40 * (U (Real.pi / 8) - U (Real.pi / 10)) * (1 / 10 - 1 / (2 * k))) =
      5 * U (Real.pi / 10) + (k - 5) * (5 * U (Real.pi / 10) - 4 * U (Real.pi / 8)) := by field_simp; ring
  rw [e]
  have m := mul_le_mul_of_nonneg_left (by linarith : 5 * U (Real.pi / 10) - 4 * U (Real.pi / 8) ≤ 0.0020186601) (by linarith : (0 : ℝ) ≤ k - 5)
  nlinarith

/-- **Four gaps.** -/
theorem half_four (T : MoreLoss U) {u : ℕ → ℝ} (h0 : ∀ i < 4, 0 < u i) (hs : ∑ i ∈ range 4, u i = Real.pi / 2) :
    ∑ i ∈ range 4, U (u i) ≤ allow 4 - 3776 * mil := by
  refine (half_jensen T.toLossTable (by norm_num) h0 hs).trans ?_
  have t22 := T.at22
  rw [show Real.pi / 2 / ((4 : ℕ) : ℝ) = Real.pi / 8 by push_cast; ring]
  unfold allow ka kb mil; push_cast; linarith

theorem upper (T : MoreLoss U) {a b : ℝ} (h0 : 0 ≤ a) (ab : a ≤ b) : U a ≤ U b := T.mono (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans ab)) ab

/-- Two gaps, one of them below 10°. -/
theorem two_small (T : MoreLoss U) {r s : ℝ} (r0 : 0 < r) (s0 : 0 < s) (h : r + s = Real.pi / 2) (hr : r < Real.pi / 18) :
    U r + U s ≤ ka - 5240 * mil := by
  have a := upper T r0.le hr.le
  have b := upper T s0.le (by linarith : s ≤ Real.pi / 2)
  have t10 := T.at10; have t90 := T.at90
  unfold ka mil; linarith

/-- Three gaps, two of them below 10°. -/
theorem three_small2 (T : MoreLoss U) {r s t : ℝ} (r0 : 0 < r) (s0 : 0 < s) (t0 : 0 < t) (h : r + s + t = Real.pi / 2) (hr : r < Real.pi / 18)
    (hs : s < Real.pi / 18) : U r + U s + U t ≤ kb - 5240 * mil := by
  have a := upper T r0.le hr.le
  have b := upper T s0.le hs.le
  have c := upper T t0.le (by linarith : t ≤ Real.pi / 2)
  have t10 := T.at10; have t90 := T.at90
  unfold kb mil; linarith

/-- Three gaps, one of them below 10°. -/
theorem three_small (T : MoreLoss U) {r s t : ℝ} (r0 : 0 < r) (s0 : 0 < s) (t0 : 0 < t) (h : r + s + t = Real.pi / 2) (hr : r < Real.pi / 18) :
    U r + U s + U t ≤ kb - 2530 * mil := by
  have hp := Real.pi_pos
  have j := T.jensen (univ : Finset (Fin 2)) ![s, t] (S := Real.pi / 2 - r) univ_nonempty (by
    intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_two]; linarith)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, card_univ, Fintype.card_fin] at j
  push_cast at j
  set m := (Real.pi / 2 - r) / 2 with hm
  have c1 := T.concave.slope_anti_adjacent (x := r) (y := Real.pi / 18) (z := 2 * Real.pi / 9) (Set.mem_Ici.2 r0.le) (Set.mem_Ici.2 (by positivity)) hr
    (by linarith)
  have c2 := T.concave.slope_anti_adjacent (x := Real.pi / 18) (y := 2 * Real.pi / 9) (z := m) (Set.mem_Ici.2 (by positivity))
    (Set.mem_Ici.2 (by rw [hm]; linarith)) (by linarith) (by rw [hm]; linarith)
  have c := c2.trans c1
  rw [div_le_div_iff₀ (by rw [hm]; linarith) (by linarith), show m - 2 * Real.pi / 9 = (Real.pi / 18 - r) / 2 by rw [hm]; ring] at c
  have c' : 2 * (U m - U (2 * Real.pi / 9)) ≤ U (Real.pi / 18) - U r := by
    refine le_of_mul_le_mul_right ?_ (sub_pos.2 hr); linarith
  have t10 := T.at10; have t40 := T.at40
  unfold kb mil; linarith

/-! ### One ray -/

/-- `l` of (1), in millionths. -/
def ell1 : ℕ → ℤ
  | 0 => -70
  | 1 => 205
  | _ => 345

/-- What a slot numbered `m` opposite to a slot numbered `n` earns. -/
def earn : ℕ → ℕ → ℤ
  | 0, n => 276 * n
  | 1, n => ell1 n
  | _, _ => 0

/-- Is the gap `i` one of two in its half? -/
def lng (d κ i : ℕ) : Bool := if i < κ then κ = 2 else d = κ + 2
/-- **The number of a slot**: how many of the two gaps at it are long. -/
def num (d κ j : ℕ) : ℕ := (if lng d κ (side d j true) then 1 else 0) + if lng d κ (side d j false) then 1 else 0

theorem endTable_ge {a d : ℕ} (ha : a ≤ 2) (hd : d ≤ 2) : 138 * ((a : ℝ) + d) ≤ endTable a d ∧ ((ell1 a + ell1 d : ℤ) : ℝ) ≤ endTable a d := by
  interval_cases a <;> interval_cases d <;> norm_num [endTable, ell1]

variable {F : ℝ → ℝ → ℝ} {c45 c30 : ℝ} {w : ℝ → ℝ}

/-- **The table for all inner numbers.** -/
theorem half_three (R : RestTable U F c45 c30 w) (T : MoreLoss U) {r s t : ℝ} (r0 : 0 < r) (s0 : 0 < s) (t0 : 0 < t) (h : r + s + t = Real.pi / 2)
    {a b c d : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) :
    (276 * (b + c) + endTable a d) * mil ≤ kb - (U r + U s + U t) + (a + b) * w r + (b + c) * w s + (c + d) * w t := by
  have key := R.half r s t r0 s0 t0 h a d ha hd
  have e : 3 * U (Real.pi / 6) ≤ kb := by have := T.at30; unfold kb; linarith
  have e2 : c30 * (r - Real.pi / 6) + c30 * (s - Real.pi / 6) + c30 * (t - Real.pi / 6) = 0 := by
    rw [← mul_add, ← mul_add]; rw [show r - Real.pi / 6 + (s - Real.pi / 6) + (t - Real.pi / 6) = 0 by linarith, mul_zero]
  have k00 := key 0 0 (Or.inl rfl) (Or.inl rfl)
  have k02 := key 0 2 (Or.inl rfl) (Or.inr rfl)
  have k20 := key 2 0 (Or.inr rfl) (Or.inl rfl)
  have k22 := key 2 2 (Or.inr rfl) (Or.inr rfl)
  push_cast at k00 k02 k20 k22
  interval_cases b <;> interval_cases c <;> push_cast <;> linarith

open Seq in
/-- **One ray** with halves of two or three gaps: its own saving, with the comparisons at its short gaps, and without what its long gaps
give away and what is lost at gaps below 10°. -/
theorem ray (R : RestTable U F c45 c30 w) (T : MoreLoss U) {d κ : ℕ} (hκ : κ = 2 ∨ κ = 3) (hd : d = κ + 2 ∨ d = κ + 3) {τ : ℕ → ℝ} (t0 : τ 0 = 0)
    (tk : τ κ = Real.pi / 2) (td : τ d = Real.pi) (st : ∀ i < d, τ i < τ (i + 1))
    (no : (6 - (d : ℝ)) * ka + (d - 4) * kb - ∑ i ∈ range d, U (gap τ i) < 5240 * mil) {n : ℕ → ℕ} (hn : ∀ j, n j ≤ 2) :
    (∑ j ∈ range d, ((earn (num d κ j) (n j) : ℤ) : ℝ)) * mil ≤ (6 - (d : ℝ)) * ka + (d - 4) * kb - ∑ i ∈ range d, U (gap τ i) +
      ∑ j ∈ range d, (n j : ℝ) * ∑ σ : Bool, (if lng d κ (side d j σ) then 0 else w (gap τ (side d j σ))) -
      ∑ j ∈ range d, ∑ σ : Bool, (if lng d κ (side d j σ) then (U (Real.pi / 4) + c45 * (gap τ (side d j σ) - Real.pi / 4) - U (gap τ (side d j σ))) / 2 +
        (if gap τ (side d j (!σ)) < Real.pi / 18 then 560 * mil else 0) else 0) := by
  have m0 : 0 < mil := by unfold mil; norm_num
  have g0 : ∀ i < d, 0 < gap τ i := fun i hi => by have := st i hi; unfold gap; linarith
  have wn := R.w_nonneg
  have e45 : 2 * U (Real.pi / 4) ≤ ka := by have := T.at45; unfold ka; linarith
  -- a half with two gaps
  have two : ∀ {r s}, 0 < r → 0 < s → r + s = Real.pi / 2 → ka - (U r + U s) < 5240 * mil → (¬r < Real.pi / 18 ∧ ¬s < Real.pi / 18) ∧
      (U (Real.pi / 4) + c45 * (r - Real.pi / 4) - U r) + (U (Real.pi / 4) + c45 * (s - Real.pi / 4) - U s) ≤ ka - (U r + U s) ∧ 0 ≤ ka - (U r + U s) := by
    intro r s r0 s0 h hs
    have l1 := R.line45 r r0.le
    have l2 := R.line45 s s0.le
    have e : c45 * (r - Real.pi / 4) + c45 * (s - Real.pi / 4) = 0 := by
      rw [← mul_add, show r - Real.pi / 4 + (s - Real.pi / 4) = 0 by linarith, mul_zero]
    refine ⟨⟨fun k => ?_, fun k => ?_⟩, by linarith, by linarith⟩
    · linarith [two_small T r0 s0 h k]
    · linarith [two_small T s0 r0 (by linarith) k]
  -- a half with three gaps
  have three : ∀ {r s t}, 0 < r → 0 < s → 0 < t → r + s + t = Real.pi / 2 → kb - (U r + U s + U t) < 5240 * mil → ∀ {a b c d : ℕ}, a ≤ 2 → b ≤ 2 →
      c ≤ 2 → d ≤ 2 → 0 ≤ kb - (U r + U s + U t) ∧
      (276 * (b + c) + 138 * (a + d)) * mil ≤ kb - (U r + U s + U t) + (a + b) * w r + (b + c) * w s + (c + d) * w t ∧
      (276 * (b + c) + ((ell1 a : ℝ) + ell1 d)) * mil + ((if r < Real.pi / 18 then 560 * mil else 0) + if t < Real.pi / 18 then 560 * mil else 0) ≤
        kb - (U r + U s + U t) + (a + b) * w r + (b + c) * w s + (c + d) * w t := by
    intro r s t r0 s0 t0 h hs a b c d ha hb hc hd
    have z := half_three R T r0 s0 t0 h (a := 0) (b := 0) (c := 0) (d := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have k := half_three R T r0 s0 t0 h ha hb hc hd
    obtain ⟨e1, e2⟩ := endTable_ge ha hd
    have e1 := mul_le_mul_of_nonneg_right e1 m0.le
    have e2 := mul_le_mul_of_nonneg_right e2 m0.le
    push_cast at e1 e2 z
    simp only [endTable] at z
    have W : 0 ≤ ((a : ℝ) + b) * w r + (b + c) * w s + (c + d) * w t := by
      have := wn r; have := wn s; have := wn t; positivity
    have small : 2530 * mil ≤ kb - (U r + U s + U t) → (276 * (b + c) + ((ell1 a : ℝ) + ell1 d)) * mil + 560 * mil ≤ kb - (U r + U s + U t) +
        (((a : ℝ) + b) * w r + (b + c) * w s + (c + d) * w t) := by
      intro h1
      have b1 : (b : ℝ) ≤ 2 := by exact_mod_cast hb
      have c1 : (c : ℝ) ≤ 2 := by exact_mod_cast hc
      have l : ∀ a : ℕ, a ≤ 2 → (ell1 a : ℝ) ≤ 345 := fun a ha => by interval_cases a <;> norm_num [ell1]
      have := mul_le_mul_of_nonneg_right (by linarith [l a ha, l d hd] : 276 * ((b : ℝ) + c) + ((ell1 a : ℝ) + ell1 d) ≤ 1794) m0.le
      linarith
    refine ⟨by linarith, by linarith, ?_⟩
    by_cases hr : r < Real.pi / 18
    · by_cases ht : t < Real.pi / 18
      · linarith [three_small2 T r0 t0 s0 (by linarith) hr ht]
      · rw [ite_eq_left hr, ite_eq_right ht]; linarith [small (by linarith [three_small T r0 s0 t0 h hr])]
    · by_cases ht : t < Real.pi / 18
      · rw [ite_eq_right hr, ite_eq_left ht]; linarith [small (by linarith [three_small T t0 r0 s0 (by linarith) ht])]
      · rw [ite_eq_right hr, ite_eq_right ht]; linarith
  have nn2 : ∀ {r s}, 0 < r → 0 < s → r + s = Real.pi / 2 → 0 ≤ ka - (U r + U s) := by
    intro r s r0 s0 h
    have e : c45 * (r - Real.pi / 4) + c45 * (s - Real.pi / 4) = 0 := by
      rw [← mul_add, show r - Real.pi / 4 + (s - Real.pi / 4) = 0 by linarith, mul_zero]
    linarith [R.line45 r r0.le, R.line45 s s0.le]
  have nn3 : ∀ {r s t}, 0 < r → 0 < s → 0 < t → r + s + t = Real.pi / 2 → 0 ≤ kb - (U r + U s + U t) := by
    intro r s t r0 s0 t0 h
    have z := half_three R T r0 s0 t0 h (a := 0) (b := 0) (c := 0) (d := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [endTable] at z; push_cast at z; linarith
  have Ew : ∀ P : Bool → ℝ, ∑ σ : Bool, P σ = P true + P false := fun P => by rw [Fintype.sum_bool]
  rcases hκ with rfl | rfl <;> rcases hd with rfl | rfl
  · -- two and two
    have s1 : gap τ 0 + gap τ 1 = Real.pi / 2 := by unfold gap; linarith
    have s2 : gap τ 2 + gap τ 3 = Real.pi / 2 := by unfold gap; norm_num at td ⊢; linarith
    have a0 := g0 0 (by norm_num); have a1 := g0 1 (by norm_num); have a2 := g0 2 (by norm_num); have a3 := g0 3 (by norm_num)
    simp only [Ew, sum_range_succ, sum_range_zero, num, side, prv, lng, earn] at no ⊢
    norm_num at no ⊢
    have o1 := nn2 a0 a1 s1
    have o2 := nn2 a2 a3 s2
    obtain ⟨⟨n0, n1⟩, h1, -⟩ := two a0 a1 s1 (by linarith)
    obtain ⟨⟨n2, n3⟩, h2, -⟩ := two a2 a3 s2 (by linarith)
    simp only [n0, n1, n2, n3, ite_false]
    linarith
  · -- two and three
    have s1 : gap τ 0 + gap τ 1 = Real.pi / 2 := by unfold gap; linarith
    have s2 : gap τ 2 + gap τ 3 + gap τ 4 = Real.pi / 2 := by unfold gap; norm_num at td ⊢; linarith
    have a0 := g0 0 (by norm_num); have a1 := g0 1 (by norm_num); have a2 := g0 2 (by norm_num); have a3 := g0 3 (by norm_num)
    have a4 := g0 4 (by norm_num)
    have o1 := nn2 a0 a1 s1
    have o2 := nn3 a2 a3 a4 s2
    simp only [Ew, sum_range_succ, sum_range_zero, num, side, prv, lng, earn] at no ⊢
    norm_num at no ⊢
    obtain ⟨⟨n0, n1⟩, h1, -⟩ := two a0 a1 s1 (by linarith)
    obtain ⟨-, -, h2⟩ := three a2 a3 a4 s2 (by linarith) (hn 2) (hn 3) (hn 4) (hn 0)
    simp only [n0, n1, ite_false]
    linarith
  · -- three and two
    have s1 : gap τ 0 + gap τ 1 + gap τ 2 = Real.pi / 2 := by unfold gap; linarith
    have s2 : gap τ 3 + gap τ 4 = Real.pi / 2 := by unfold gap; norm_num at td ⊢; linarith
    have a0 := g0 0 (by norm_num); have a1 := g0 1 (by norm_num); have a2 := g0 2 (by norm_num); have a3 := g0 3 (by norm_num)
    have a4 := g0 4 (by norm_num)
    have o1 := nn3 a0 a1 a2 s1
    have o2 := nn2 a3 a4 s2
    simp only [Ew, sum_range_succ, sum_range_zero, num, side, prv, lng, earn] at no ⊢
    norm_num at no ⊢
    obtain ⟨⟨n0, n1⟩, h1, -⟩ := two a3 a4 s2 (by linarith)
    obtain ⟨-, -, h2⟩ := three a0 a1 a2 s1 (by linarith) (hn 0) (hn 1) (hn 2) (hn 3)
    simp only [n0, n1, ite_false]
    linarith
  · -- three and three
    have s1 : gap τ 0 + gap τ 1 + gap τ 2 = Real.pi / 2 := by unfold gap; linarith
    have s2 : gap τ 3 + gap τ 4 + gap τ 5 = Real.pi / 2 := by unfold gap; norm_num at td ⊢; linarith
    have a0 := g0 0 (by norm_num); have a1 := g0 1 (by norm_num); have a2 := g0 2 (by norm_num); have a3 := g0 3 (by norm_num)
    have a4 := g0 4 (by norm_num); have a5 := g0 5 (by norm_num)
    have o1 := nn3 a0 a1 a2 s1
    have o2 := nn3 a3 a4 a5 s2
    simp only [Ew, sum_range_succ, sum_range_zero, num, side, prv, lng, earn] at no ⊢
    norm_num at no ⊢
    obtain ⟨-, h1, -⟩ := three a0 a1 a2 s1 (by linarith) (hn 0) (hn 1) (hn 2) (hn 3)
    obtain ⟨-, h2, -⟩ := three a3 a4 a5 s2 (by linarith) (hn 3) (hn 4) (hn 5) (hn 0)
    linarith

end RestoredHoles
