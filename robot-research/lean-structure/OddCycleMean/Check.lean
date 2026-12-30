import OddCycleMean.Approx
import OddCycleMean.Eval

/-!
# The bound in every position

`choice_bound`: a choice of rays on the 144 cells whose integer form is at most `LIM` gives the bound.  `chk_sound`: a box accepted by the checker
contains no position without the bound.  `all_positions`: the bound holds in every position.
-/

open MeasureTheory TriangleRules
open Polygon PatternRule

namespace OddCycleMean

/-! ### 1. A choice on the cells -/

/-- The value of a sum of moments. -/
def val (m : Mom) (Z W : Vec) : ℝ := m.k + qf m.b Z + qf m.c W

lemma qf_add (s t : Sym) (v : Vec) : qf (s.add t) v = qf s v + qf t v := by unfold qf Sym.add; push_cast; ring

lemma mom_sum (l : List Sym) (Z W : Vec) : ∀ n : ℕ, val (mom l n) Z W = ∑ t ∈ Finset.range l.length, qf (l.getD t ⟨0, 0, 0, 0, 0, 0⟩) (pick Z W (n / 4 ^ t % 4)) := by
  induction l with
  | nil => intro n; simp [mom, val, qf]
  | cons c l ih =>
    intro n
    have e : ∀ t, n / 4 ^ (t + 1) = n / 4 / 4 ^ t := fun t => by rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, e, pow_zero, Nat.div_one]
    rw [← ih (n / 4)]
    simp only [mom]
    generalize mom l (n / 4) = r
    unfold pick
    split_ifs <;> simp only [val, qf_add] <;> push_cast <;> simp only [qf] <;> ring

lemma sum_cells (f : ℕ → ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range 6, f i j = ∑ t ∈ Finset.range (6 * n), f (t / 6) (t % 6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have d : ∀ k < 6, (6 * n + k) / 6 = n ∧ (6 * n + k) % 6 = k := fun k hk => by omega
    rw [Finset.sum_range_succ, ih, show 6 * (n + 1) = 6 * n + 6 by ring, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [(d k (Finset.mem_range.1 hk)).1, (d k (Finset.mem_range.1 hk)).2]

lemma pick_unit {Z W : Vec} (hZ : Z.x ^ 2 + Z.y ^ 2 + Z.z ^ 2 = 1) (hW : W.x ^ 2 + W.y ^ 2 + W.z ^ 2 = 1) (d : ℕ) :
    (pick Z W d).x ^ 2 + (pick Z W d).y ^ 2 + (pick Z W d).z ^ 2 = 1 := by
  unfold pick; split_ifs <;> first | assumption | norm_num

/-- **A choice of one ray on every cell gives the bound** if its integer form is small. -/
theorem choice_bound {Z W : Vec} (hZ : Z.x ^ 2 + Z.y ^ 2 + Z.z ^ 2 = 1) (hW : W.x ^ 2 + W.y ^ 2 + W.z ^ 2 = 1) (n : ℕ)
    (h : val (mom cells n) Z W ≤ LIM) : Bound Z.x Z.y Z.z W.x W.y W.z := by
  intro X Y K fr
  have hπ := Real.pi_pos
  let s : ℕ → ℕ → ℕ := fun i j => n / 4 ^ (6 * i + j) % 4
  refine (grid_le fr Z W s).trans ?_
  let c : ℕ → ℕ → ℝ := fun i j => cell (pick Z W (s i j)) (ph i) (ph (i + 1)) (hg j) (hg (j + 1))
  have b : ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 6, NN * c i j ≤ NN * (Real.pi / 12 / 18) + 20000000000 + qf (mo i j) (pick Z W (s i j)) := by
    intro i _ j hj
    have := (abs_le.1 (cell_near i (Finset.mem_range.1 hj) (pick_unit hZ hW (s i j)))).2
    simp only [c]; linarith
  have b2 := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (b i hi)
  have e : ∑ i ∈ Finset.range 24, ∑ j ∈ Finset.range 6, qf (mo i j) (pick Z W (s i j)) = val (mom cells n) Z W := by
    rw [mom_sum, sum_cells]
    have len : cells.length = 144 := by rw [cells_eq]; simp
    rw [len]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht := Finset.mem_range.1 ht
    have : cells.getD t ⟨0, 0, 0, 0, 0, 0⟩ = mo (t / 6) (t % 6) := by
      rw [cells_eq, List.getD_eq_getElem _ _ (by simpa using ht)]; simp
    rw [this]
    simp only [s, Nat.div_add_mod]
  simp only [Finset.sum_add_distrib, e, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b2
  have r3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r3' : 1.73205 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have i3 : 1 / √3 = √3 / 3 := by field_simp; linarith
  have r4 : √3 < 1.7320509 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have r5 : 1.7320508 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have fin : ∑ i ∈ Finset.range 24, ∑ j ∈ Finset.range 6, c i j ≤ 2 * Real.pi / 3 - 4 * (1 - 1 / √3) := by
    have hL : (LIM : ℝ) = -459516580624278233 := by norm_num [LIM]
    rw [hL] at h
    rw [i3]
    unfold NN at b2
    push_cast at b2
    linarith
  calc _ ≤ 1 / (2 * Real.pi) * (2 * Real.pi / 3 - 4 * (1 - 1 / √3)) := mul_le_mul_of_nonneg_left fin (by positivity)
    _ = basisMean := by unfold basisMean; field_simp; ring

/-! ### 2. Boxes -/

lemma ab_eq (x : ℤ) : ((ab x : ℤ) : ℝ) = |(x : ℝ)| := by
  unfold ab; split_ifs with h
  · rw [abs_of_nonneg (by exact_mod_cast h)]
  · rw [abs_of_neg (by exact_mod_cast not_le.1 h)]; push_cast; ring

lemma lin_le {g d r : ℝ} (h : |d| ≤ r) : g * d ≤ |g| * r :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))

lemma quad_le {m d d' r r' : ℝ} (h : |d| ≤ r) (h' : |d'| ≤ r') : m * d * d' ≤ |m| * r * r' := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (abs_nonneg _)) h' (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans h))

lemma qt_sound {b : Sym} {l l1 h1 l2 h2 l3 h3 : ℤ} (h : qt b l l1 h1 l2 h2 l3 h3 = true) {v : Vec} (a1 : (l1:ℝ) ≤ v.x ∧ v.x ≤ h1)
    (a2 : (l2:ℝ) ≤ v.y ∧ v.y ≤ h2) (a3 : (l3:ℝ) ≤ v.z ∧ v.z ≤ h3) : qf b v ≤ l * (v.x ^ 2 + v.y ^ 2 + v.z ^ 2) := by
  unfold qt at h
  have h := of_decide_eq_true h
  have h : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 h
  push_cast [ab_eq] at h
  have d1 : |2 * v.x - (l1 + h1)| ≤ (h1:ℝ) - l1 := by rw [abs_le]; constructor <;> linarith [a1.1, a1.2]
  have d2 : |2 * v.y - (l2 + h2)| ≤ (h2:ℝ) - l2 := by rw [abs_le]; constructor <;> linarith [a2.1, a2.2]
  have d3 : |2 * v.z - (l3 + h3)| ≤ (h3:ℝ) - l3 := by rw [abs_le]; constructor <;> linarith [a3.1, a3.2]
  have g1 := lin_le (g := (b.xx - l) * (l1 + h1) + b.xy * (l2 + h2) + b.xz * (l3 + h3)) d1
  have g2 := lin_le (g := b.xy * (l1 + h1) + (b.yy - l) * (l2 + h2) + b.yz * (l3 + h3)) d2
  have g3 := lin_le (g := b.xz * (l1 + h1) + b.yz * (l2 + h2) + (b.zz - l) * (l3 + h3)) d3
  have q1 := quad_le (m := b.xx - l) d1 d1
  have q2 := quad_le (m := b.yy - l) d2 d2
  have q3 := quad_le (m := b.zz - l) d3 d3
  have q4 := quad_le (m := b.xy) d1 d2
  have q5 := quad_le (m := b.xz) d1 d3
  have q6 := quad_le (m := b.yz) d2 d3
  unfold qf
  linarith

/-- The bound in the position with `Z` along `(a, b, g)` and `W` along `(1024, d, -e)`. -/
def Good (a b g d e : ℝ) : Prop := ∀ s t : ℝ, s ^ 2 * (a ^ 2 + b ^ 2 + g ^ 2) = 1 → 0 ≤ t → t ^ 2 * (1024 ^ 2 + d ^ 2 + e ^ 2) = 1 →
  Bound (s * a) (s * b) (s * g) (t * 1024) (t * d) (t * -e)

/-- The conditions of a position, homogeneous. -/
structure Pos (a b g d e : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  g0 : 0 ≤ g
  e0 : 0 ≤ e
  ba : b ≤ a
  orth : g * e = a * 1024 + b * d
  ac : a ^ 2 * (d ^ 2 + e ^ 2) ≤ (b ^ 2 + g ^ 2) * 1024 ^ 2

lemma good_leaf {n : ℕ} {l : ℤ} {a b g d e : ℝ} (hZ : qf (mom cells n).b ⟨a, b, g⟩ ≤ l * (a ^ 2 + b ^ 2 + g ^ 2))
    (hW : qf (mom cells n).c ⟨1024, d, -e⟩ ≤ ((LIM - (mom cells n).k - l : ℤ) : ℝ) * (1024 ^ 2 + d ^ 2 + (-e) ^ 2)) : Good a b g d e := by
  intro s t hs _ ht
  refine choice_bound (Z := ⟨s * a, s * b, s * g⟩) (W := ⟨t * 1024, t * d, t * -e⟩) (by simp only []; linarith) (by simp only []; linarith) n ?_
  have e1 : qf (mom cells n).b ⟨s * a, s * b, s * g⟩ = s ^ 2 * qf (mom cells n).b ⟨a, b, g⟩ := by simp only [qf]; ring
  have e2 : qf (mom cells n).c ⟨t * 1024, t * d, t * -e⟩ = t ^ 2 * qf (mom cells n).c ⟨1024, d, -e⟩ := by simp only [qf]; ring
  have m1 := mul_le_mul_of_nonneg_left hZ (sq_nonneg s)
  have m2 := mul_le_mul_of_nonneg_left hW (sq_nonneg t)
  rw [val, e1, e2]
  have f1 : s ^ 2 * (l * (a ^ 2 + b ^ 2 + g ^ 2)) = l := by rw [mul_left_comm, hs, mul_one]
  have f2 : t ^ 2 * (((LIM - (mom cells n).k - l : ℤ) : ℝ) * (1024 ^ 2 + d ^ 2 + (-e) ^ 2)) = ((LIM - (mom cells n).k - l : ℤ) : ℝ) := by
    rw [mul_left_comm, neg_sq, ht, mul_one]
  rw [f1] at m1; rw [f2] at m2
  push_cast at m2
  linarith

lemma near_core {a b d e M : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ba : b ≤ a) (a1 : a ≤ 1 / 10) (aM : a ≤ 11 / 10 * M) (e0 : 0 ≤ e) (dM : |d| ≤ M)
    (eM : e ≤ M) (e1 : e ≤ 7 / 50) (M4 : M ≤ 2 / 5) : (a ^ 2 + b ^ 2) * (1 + d ^ 2 + e ^ 2) + (d ^ 2 + e ^ 2) / 2 ≤ M / 3 := by
  have M0 : 0 ≤ M := e0.trans eM
  have d2 : d ^ 2 ≤ M ^ 2 := by rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) dM 2
  have e2 : e ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ e0 eM 2
  have e3 : e ^ 2 ≤ (7 / 50) ^ 2 := pow_le_pow_left₀ e0 e1 2
  have b2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ b0 ba 2
  have a2 : a ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ a0 a1 2
  have a3 : a * a ≤ 1 / 10 * (11 / 10 * M) := mul_le_mul a1 aM a0 (by norm_num)
  rcases le_total M (1 / 10) with k | k
  · have M2 : M ^ 2 ≤ 1 / 10 * M := by rw [sq]; exact mul_le_mul_of_nonneg_right k M0
    have := mul_le_mul (show a ^ 2 + b ^ 2 ≤ 11 / 50 * M by linarith) (show 1 + d ^ 2 + e ^ 2 ≤ 102 / 100 by linarith) (by positivity) (by positivity)
    linarith
  · rcases le_total M (3 / 20) with k' | k'
    · have M2 := mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 k')
      have := mul_le_mul (show a ^ 2 + b ^ 2 ≤ 1 / 50 by linarith) (show 1 + d ^ 2 + e ^ 2 ≤ 1045 / 1000 by linarith) (by positivity) (by positivity)
      linarith
    · have M2 := mul_nonneg (sub_nonneg.2 k') (sub_nonneg.2 M4)
      have := mul_le_mul (show a ^ 2 + b ^ 2 ≤ 1 / 50 by linarith) (show 1 + d ^ 2 + e ^ 2 ≤ 118 / 100 by linarith) (by positivity) (by positivity)
      linarith

/-- The box `|Z - K|`, `|W - X|` small: `near` applies. -/
lemma hand_leaf {a b d e : ℝ} (p : Pos a b 1024 d e) (ha : 10 * a ≤ 1024) (hd : 5 * d ≤ 2048) (hd' : -2048 ≤ 5 * d) : Good a b 1024 d e := by
  intro s t hs t0 ht
  obtain ⟨m, hm, hm'⟩ : ∃ m, (m = |t * d| ∨ m = |t * -e|) ∧ m = t * max |d| e := by
    refine ⟨_, ?_, rfl⟩
    rcases le_total |d| e with k | k
    · right; rw [max_eq_right k, abs_mul, abs_neg, abs_of_nonneg t0, abs_of_nonneg p.e0]
    · left; rw [max_eq_left k, abs_mul, abs_of_nonneg t0]
  refine near (by linarith) (by linarith) (by linarith) hm ?_
  rw [hm']
  set M := max |d| e with hM
  have dM : |d| ≤ M := le_max_left _ _
  have eM : e ≤ M := le_max_right _ _
  have M4 : M ≤ 1024 * (2 / 5) := by
    refine max_le (abs_le.2 ⟨by linarith, by linarith⟩) ?_
    have := p.orth
    nlinarith [p.ba, p.b0, p.a0]
  have o := p.orth
  have a0 := p.a0
  have b0 := p.b0
  have ba := p.ba
  have e0 := p.e0
  have M0 : 0 ≤ M := e0.trans eM
  have dl := (abs_le.1 dM).1
  have dr := (abs_le.1 dM).2
  -- the size of `a`
  have aM : a ≤ 11 / 10 * M := by
    have h1 : -(b * M) ≤ b * d := by nlinarith
    have h2 : b * M ≤ a * M := mul_le_mul_of_nonneg_right ba M0
    have h3 : a * M ≤ 1024 / 10 * M := mul_le_mul_of_nonneg_right (by linarith) M0
    linarith
  have e14 : e ≤ 1024 * (7 / 50) := by
    have : b * d ≤ 1024 / 10 * (1024 * (2 / 5)) := by
      have := mul_le_mul_of_nonneg_left (show d ≤ 1024 * (2 / 5) by linarith) b0
      nlinarith
    linarith
  have core := near_core (a := a / 1024) (b := b / 1024) (d := d / 1024) (e := e / 1024) (M := M / 1024) (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith) (by positivity) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1024)]; linarith) (by linarith)
    (by linarith) (by linarith)
  have core : (a ^ 2 + b ^ 2) * (1024 ^ 2 + d ^ 2 + e ^ 2) + 1024 ^ 2 * ((d ^ 2 + e ^ 2) / 2) ≤ 1024 ^ 3 * M / 3 := by
    simp only [div_pow] at core
    linarith
  -- back to unit vectors
  have s2 : s ^ 2 * 1024 ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg s) (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have k1 : s ^ 2 * (a ^ 2 + b ^ 2) ≤ t ^ 2 * ((a ^ 2 + b ^ 2) * (1024 ^ 2 + d ^ 2 + e ^ 2)) / 1024 ^ 2 := by
    rw [show t ^ 2 * ((a ^ 2 + b ^ 2) * (1024 ^ 2 + d ^ 2 + e ^ 2)) = (a ^ 2 + b ^ 2) * (t ^ 2 * (1024 ^ 2 + d ^ 2 + e ^ 2)) by ring, ht, mul_one,
      le_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left s2 (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have k2 := mul_le_mul_of_nonneg_left core (sq_nonneg t)
  have e1 : (s * a) ^ 2 + (s * b) ^ 2 = s ^ 2 * (a ^ 2 + b ^ 2) := by ring
  rw [e1]
  linarith

theorem chk_sound (T : Tree) : ∀ (M : Mom), (∃ n, mom cells n = M) ∨ M = ⟨0, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩ → ∀ (a a' b b' g g' d d' e e' : ℤ), chk cells T M a a' b b' g g' d d' e e' = true →
    ∀ x y z u v : ℝ, Pos x y z u v → (a:ℝ) ≤ x ∧ x ≤ a' → (b:ℝ) ≤ y ∧ y ≤ b' → (g:ℝ) ≤ z ∧ z ≤ g' → (d:ℝ) ≤ u ∧ u ≤ d' → (e:ℝ) ≤ v ∧ v ≤ e' →
    Good x y z u v := by
  have zero : ∃ n, mom cells n = mom cells 0 := ⟨0, rfl⟩
  induction T with
  | sa m l r il ir =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, Bool.and_eq_true] at h
    rcases le_total x m with k | k
    · exact il M hM _ _ _ _ _ _ _ _ _ _ h.1 x y z u v P ⟨h1.1, k⟩ h2 h3 h4 h5
    · exact ir M hM _ _ _ _ _ _ _ _ _ _ h.2 x y z u v P ⟨k, h1.2⟩ h2 h3 h4 h5
  | sb m l r il ir =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, Bool.and_eq_true] at h
    rcases le_total y m with k | k
    · exact il M hM _ _ _ _ _ _ _ _ _ _ h.1 x y z u v P h1 ⟨h2.1, k⟩ h3 h4 h5
    · exact ir M hM _ _ _ _ _ _ _ _ _ _ h.2 x y z u v P h1 ⟨k, h2.2⟩ h3 h4 h5
  | sg m l r il ir =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, Bool.and_eq_true] at h
    rcases le_total z m with k | k
    · exact il M hM _ _ _ _ _ _ _ _ _ _ h.1 x y z u v P h1 h2 ⟨h3.1, k⟩ h4 h5
    · exact ir M hM _ _ _ _ _ _ _ _ _ _ h.2 x y z u v P h1 h2 ⟨k, h3.2⟩ h4 h5
  | sd m l r il ir =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, Bool.and_eq_true] at h
    rcases le_total u m with k | k
    · exact il M hM _ _ _ _ _ _ _ _ _ _ h.1 x y z u v P h1 h2 h3 ⟨h4.1, k⟩ h5
    · exact ir M hM _ _ _ _ _ _ _ _ _ _ h.2 x y z u v P h1 h2 h3 ⟨k, h4.2⟩ h5
  | se m l r il ir =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, Bool.and_eq_true] at h
    rcases le_total v m with k | k
    · exact il M hM _ _ _ _ _ _ _ _ _ _ h.1 x y z u v P h1 h2 h3 h4 ⟨h5.1, k⟩
    · exact ir M hM _ _ _ _ _ _ _ _ _ _ h.2 x y z u v P h1 h2 h3 h4 ⟨k, h5.2⟩
  | po =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, decide_eq_true_eq] at h
    have : (a':ℝ) < b := by exact_mod_cast h
    linarith [P.ba, h1.2, h2.1]
  | pr =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exfalso
    have o := P.orth
    rcases h with h | ⟨⟨hg0, he0⟩, h⟩
    · have h : ((g' * e' : ℤ) : ℝ) < ((a * 1024 + min (b * d) (b' * d) : ℤ) : ℝ) := Int.cast_lt.2 h
      push_cast at h
      have m1 : z * v ≤ g' * e' := mul_le_mul h3.2 h5.2 P.e0 (P.g0.trans h3.2)
      have m2 : y * d ≤ y * u := mul_le_mul_of_nonneg_left h4.1 P.b0
      have m3 : min ((b:ℝ) * d) (b' * d) ≤ y * d := by
        rcases le_total (0:ℝ) d with k | k
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h2.1 k)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2.2 k)
      linarith [h1.1]
    · have h : ((a' * 1024 + max (b * d') (b' * d') : ℤ) : ℝ) < ((g * e : ℤ) : ℝ) := Int.cast_lt.2 h
      push_cast at h
      have hg0 : (0:ℝ) ≤ g := by exact_mod_cast hg0
      have he0 : (0:ℝ) ≤ e := by exact_mod_cast he0
      have m1 : (g:ℝ) * e ≤ z * v := mul_le_mul h3.1 h5.1 he0 P.g0
      have m2 : y * u ≤ y * d' := mul_le_mul_of_nonneg_left h4.2 P.b0
      have m3 : y * d' ≤ max ((b:ℝ) * d') (b' * d') := by
        rcases le_total (0:ℝ) d' with k | k
        · exact (mul_le_mul_of_nonneg_right h2.2 k).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_right h2.1 k).trans (le_max_left _ _)
      linarith [h1.2]
  | pc =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    exfalso
    obtain ⟨⟨ha0, he0⟩, h⟩ := h
    have h : (((b' * b' + g' * g') * 1048576 : ℤ) : ℝ) < ((a * a * ((if 0 < d then d * d else if d' < 0 then d' * d' else 0) + e * e) : ℤ) : ℝ) := Int.cast_lt.2 h
    have ha0 : (0:ℝ) ≤ a := by exact_mod_cast ha0
    have he0 : (0:ℝ) ≤ e := by exact_mod_cast he0
    have m1 : (((if 0 < d then d * d else if d' < 0 then d' * d' else 0 : ℤ)) : ℝ) ≤ u ^ 2 := by
      split_ifs with k k
      · have k : (0:ℝ) < d := by exact_mod_cast k
        push_cast; nlinarith [h4.1]
      · have k : (d':ℝ) < 0 := by exact_mod_cast k
        push_cast; nlinarith [h4.2]
      · push_cast; positivity
    have m2 : (e:ℝ) * e ≤ v ^ 2 := by nlinarith [h5.1]
    have m3 : (a:ℝ) * a ≤ x ^ 2 := by nlinarith [h1.1]
    have m4 : y ^ 2 ≤ (b':ℝ) * b' := by nlinarith [h2.2, P.b0]
    have m5 : z ^ 2 ≤ (g':ℝ) * g' := by nlinarith [h3.2, P.g0]
    have m0 : (0:ℝ) ≤ ((if 0 < d then d * d else if d' < 0 then d' * d' else 0 : ℤ) : ℝ) := by
      split_ifs <;> push_cast <;> nlinarith [mul_self_nonneg (d:ℝ), mul_self_nonneg (d':ℝ)]
    have := P.ac
    rw [Int.cast_mul, Int.cast_mul, Int.cast_add (R := ℝ) (ite _ _ _)] at h
    push_cast at h m1 m0
    have m6 := mul_le_mul m3 (add_le_add m1 m2) (by nlinarith [mul_self_nonneg (e:ℝ)]) (sq_nonneg x)
    linarith
  | hd =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, ha⟩, hd⟩, hd'⟩ := h
    have hz : z = 1024 := le_antisymm (by simpa using h3.2) (by simpa using h3.1)
    subst hz
    have ha : (10:ℝ) * a' ≤ 1024 := by exact_mod_cast ha
    have hd : (5:ℝ) * d' ≤ 2048 := by exact_mod_cast hd
    have hd' : (-2048:ℝ) ≤ 5 * d := by exact_mod_cast hd'
    exact hand_leaf P (by linarith [h1.2]) (by linarith [h4.2]) (by linarith [h4.1])
  | gd l =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, Bool.and_eq_true] at h
    have q1 := qt_sound h.1 (v := ⟨x, y, z⟩) h1 h2 h3
    have q2 := qt_sound h.2 (v := ⟨1024, u, -v⟩) (by norm_num) h4 (by push_cast; constructor <;> linarith [h5.1, h5.2])
    rcases hM with ⟨n, rfl⟩ | rfl
    · exact good_leaf q1 q2
    · intro s t hs _ _
      exfalso
      norm_num [qf, LIM] at q1 q2
      have n : 0 < x ^ 2 + y ^ 2 + z ^ 2 := by
        by_contra k
        have : x ^ 2 + y ^ 2 + z ^ 2 = 0 := le_antisymm (not_lt.1 k) (by positivity)
        rw [this] at hs; norm_num at hs
      have l0 : (0:ℝ) ≤ l := nonneg_of_mul_nonneg_left q1 n
      nlinarith [sq_nonneg u, sq_nonneg v]
  | ch n M' t ih =>
    intro M hM a a' b b' g g' d d' e e' h x y z u v P h1 h2 h3 h4 h5
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ih M' (.inl ⟨n, h.1⟩) _ _ _ _ _ _ _ _ _ _ h.2 x y z u v P h1 h2 h3 h4 h5

/-! ### 3. Every position -/

theorem all_positions {a b g c d f : ℝ} (p : Position a b g c d f) : Bound a b g c d f := by
  obtain ⟨b0, ba, ac, dc, g0, nZ, nW, orth⟩ := p
  have a0 : 0 ≤ a := b0.trans ba
  have c0 : 0 < c := by
    rcases (a0.trans ac).eq_or_lt with h | h
    · exfalso
      rw [← h] at ac dc
      have h1 : a = 0 := le_antisymm ac a0
      have h2 : b = 0 := le_antisymm (h1 ▸ ba) b0
      have h3 : d = 0 := abs_eq_zero.1 (le_antisymm dc (abs_nonneg _))
      rw [h1, h2] at nZ orth
      rw [h3, ← h] at nW
      have : (g * f) ^ 2 = 1 := by rw [mul_pow]; nlinarith
      rw [show g * f = 0 by linarith] at this; norm_num at this
    · exact h
  have ab : 0 ≤ a * c + b * d := by
    have : -(b * c) ≤ b * d := by nlinarith [(abs_le.1 dc).1]
    nlinarith
  have a1 : 0 < a ^ 2 + b ^ 2 ∨ 0 < g := by
    rcases g0.eq_or_lt with h | h
    · left; rw [← h] at nZ; linarith
    · exact .inr h
  have f0 : f ≤ 0 := by
    rcases g0.eq_or_lt with h | h
    · -- `g = 0`: then `a = b`, `d = -c`, `f = 0`
      rw [← h] at nZ orth
      have a2 : 1 / 2 ≤ a ^ 2 := by nlinarith
      have ap : 0 < a := by nlinarith
      have e1 : b * d = -(a * c) := by linarith
      have h1 : a * c ≤ a * |d| := by
        have : b * -d ≤ a * |d| := mul_le_mul ba (neg_le_abs d) (by nlinarith) a0
        linarith
      have h2 : c ≤ |d| := le_of_mul_le_mul_left h1 ap
      have h3 : c ^ 2 ≤ d ^ 2 := by rw [← sq_abs d]; exact pow_le_pow_left₀ c0.le h2 2
      have h4 : a ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ a0 ac 2
      have : f ^ 2 ≤ 0 := by linarith
      nlinarith
    · nlinarith
  -- homogeneous coordinates
  have k : ∀ r : ℝ, 0 < r → Good (r * a) (r * b) (r * g) (1024 * d / c) (-(1024 * f / c)) → Bound a b g c d f := by
    intro r hr G
    have := G (1 / r) (c / 1024) (by field_simp; linarith) (by positivity) (by field_simp; linarith)
    convert this using 1 <;> field_simp
  have P : ∀ r : ℝ, 0 < r → Pos (r * a) (r * b) (r * g) (1024 * d / c) (-(1024 * f / c)) := by
    intro r hr
    refine ⟨by positivity, by positivity, by positivity, ?_, mul_le_mul_of_nonneg_left ba hr.le, ?_, ?_⟩
    · rw [← neg_div]; exact div_nonneg (by linarith) c0.le
    · field_simp; linarith
    · have : a ^ 2 * (d ^ 2 + f ^ 2) ≤ (b ^ 2 + g ^ 2) * c ^ 2 := by
        have h4 : a ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ a0 ac 2
        have e1 : d ^ 2 + f ^ 2 = 1 - c ^ 2 := by linarith
        have e2 : b ^ 2 + g ^ 2 = 1 - a ^ 2 := by linarith
        rw [e1, e2]; linarith
      have e : (r * a) ^ 2 * ((1024 * d / c) ^ 2 + (-(1024 * f / c)) ^ 2) = r ^ 2 * 1024 ^ 2 * (a ^ 2 * (d ^ 2 + f ^ 2)) / c ^ 2 := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ r ^ 2 * 1024 ^ 2)
      linarith
  have hd : -1024 ≤ 1024 * d / c ∧ 1024 * d / c ≤ 1024 := by
    obtain ⟨h1, h2⟩ := abs_le.1 dc
    constructor
    · rw [le_div_iff₀ c0]; linarith
    · rw [div_le_iff₀ c0]; linarith
  rcases le_total a g with h | h
  · -- first chart: `g = 1024`
    have gp : 0 < g := by nlinarith
    have hr : 0 < 1024 / g := by positivity
    have eg : 1024 / g * g = 1024 := by field_simp
    have p := P _ hr
    have ha : 1024 / g * a ≤ 1024 := by rw [div_mul_eq_mul_div, div_le_iff₀ gp]; linarith
    have hb := p.ba
    have o := p.orth
    refine k _ hr (chk_sound root1 _ (.inr rfl) _ _ _ _ _ _ _ _ _ _ check1 _ _ _ _ _ p ?_ ?_ ?_ ?_ ?_) <;> push_cast
    · exact ⟨p.a0, ha⟩
    · exact ⟨p.b0, by linarith⟩
    · rw [eg]; norm_num
    · exact hd
    · refine ⟨p.e0, ?_⟩
      rw [eg] at o
      have := mul_le_mul_of_nonneg_left hd.2 p.b0
      linarith
  · -- second chart: `a = 1024`
    have ap : 0 < a := by nlinarith
    have hr : 0 < 1024 / a := by positivity
    have ea : 1024 / a * a = 1024 := by field_simp
    have p := P _ hr
    have hb := p.ba
    have q := p.ac
    have hg : 1024 / a * g ≤ 1024 := by rw [div_mul_eq_mul_div, div_le_iff₀ ap]; linarith
    refine k _ hr (chk_sound root2 _ (.inr rfl) _ _ _ _ _ _ _ _ _ _ check2 _ _ _ _ _ p ?_ ?_ ?_ ?_ ?_) <;> push_cast
    · rw [ea]; norm_num
    · exact ⟨p.b0, by linarith⟩
    · exact ⟨p.g0, hg⟩
    · exact hd
    · refine ⟨p.e0, ?_⟩
      rw [ea] at q hb
      have h1 := pow_le_pow_left₀ p.b0 hb 2
      have h2 := pow_le_pow_left₀ p.g0 hg 2
      refine (pow_le_pow_iff_left₀ p.e0 (by norm_num) two_ne_zero).1 ?_
      nlinarith [sq_nonneg (1024 * d / c)]

end OddCycleMean
