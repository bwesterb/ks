import EdgeAdditions.Bound

/-!
# The local bound: 46 millionths for every comparison
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical

namespace EdgeAdditions

open TriangleRules (E)
open Independent Polygon StarBases WeightedCircle

theorem coef {k : ℕ} {s c t q : ℝ} (hk : k ≤ 60) (s0 : 0 ≤ s) (c0 : 0 ≤ c) (t0 : 0 < t)
    (h1 : s ≤ (k * 3.141592 / 360) - (k * 3.141592 / 360) ^ 3 / 6) (h2 : 1 - (k * 3.141592 / 360) ^ 2 / 2 + (k * 3.141592 / 360) ^ 4 / 24 ≤ c)
    (h3 : 1 + c ^ 2 ≤ t ^ 2) (h4 : q * ((1 + c ^ 2) * t) * (16 * 32400) ≤ 3.1415 * s)
    {u g n : ℝ} (k1 : k * Real.pi / 180 ≤ u) (k2 : k * Real.pi / 180 ≤ g) (u1 : u ≤ Real.pi) (g1 : g ≤ Real.pi) (n0 : 0 ≤ n) (hn : n * Real.pi / 540 ≤ |u - g|) :
    q * n ^ 2 / 9 ≤ charge u g / 4 := by
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d4
  have b := bend_num (u := k * Real.pi / 360) hk rfl s0 c0 h1 h2
  have c1 := charge_sq (s₀ := k * Real.pi / 180) (by positivity) k1 k2 u1 g1
  rw [show (k:ℝ) * Real.pi / 180 / 2 = k * Real.pi / 360 by ring] at c1
  have r : √(1 + c ^ 2) ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, h3⟩
  have r0 : 0 < √(1 + c ^ 2) := Real.sqrt_pos.2 (by positivity)
  have b2 : q * (16 * 32400) ≤ bend (k * Real.pi / 360) * Real.pi := by
    have e1 : s / ((1 + c ^ 2) * t) ≤ s / ((1 + c ^ 2) * √(1 + c ^ 2)) := by gcongr
    have e2 : q * (16 * 32400) ≤ s / ((1 + c ^ 2) * t) * 3.1415 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    refine e2.trans (mul_le_mul (e1.trans b) p1.le (by norm_num) ?_)
    exact le_trans (by positivity) b
  have sq : (n * Real.pi / 540) ^ 2 ≤ (u - g) ^ 2 := by rw [← sq_abs (u - g)]; gcongr
  have b0 : 0 ≤ bend (k * Real.pi / 360) := le_trans (by positivity) b
  have c2 : bend (k * Real.pi / 360) / (4 * Real.pi) * (n * Real.pi / 540) ^ 2 ≤ charge u g := le_trans (by gcongr) c1
  have e : bend (k * Real.pi / 360) / (4 * Real.pi) * (n * Real.pi / 540) ^ 2 = bend (k * Real.pi / 360) * Real.pi * n ^ 2 / (4 * 540 ^ 2) := by field_simp
  rw [e] at c2
  have : q * (16 * 32400) * n ^ 2 ≤ bend (k * Real.pi / 360) * Real.pi * n ^ 2 := by gcongr
  linarith

theorem q18 {u g n : ℝ} (k1 : Real.pi / 10 ≤ u) (k2 : Real.pi / 10 ≤ g) (u1 : u ≤ Real.pi) (g1 : g ≤ Real.pi) (n0 : 0 ≤ n) (hn : n * Real.pi / 540 ≤ |u - g|) :
    0.00000034 * n ^ 2 / 9 ≤ charge u g / 4 :=
  coef (k := 18) (s := 0.1562) (c := 0.9878) (t := 1.4057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith) u1 g1 n0 hn

theorem q30 {u g n : ℝ} (k1 : Real.pi / 6 ≤ u) (k2 : Real.pi / 6 ≤ g) (u1 : u ≤ Real.pi) (g1 : g ≤ Real.pi) (n0 : 0 ≤ n) (hn : n * Real.pi / 540 ≤ |u - g|) :
    0.000000583 * n ^ 2 / 9 ≤ charge u g / 4 :=
  coef (k := 30) (s := 0.2587) (c := 0.9661) (t := 1.3905) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith) u1 g1 n0 hn

theorem q36 {u g n : ℝ} (k1 : Real.pi / 5 ≤ u) (k2 : Real.pi / 5 ≤ g) (u1 : u ≤ Real.pi) (g1 : g ≤ Real.pi) (n0 : 0 ≤ n) (hn : n * Real.pi / 540 ≤ |u - g|) :
    0.000000711 * n ^ 2 / 9 ≤ charge u g / 4 :=
  coef (k := 36) (s := 0.3089) (c := 0.9512) (t := 1.3802) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith) u1 g1 n0 hn

theorem q45 {u g n : ℝ} (k1 : Real.pi / 4 ≤ u) (k2 : Real.pi / 4 ≤ g) (u1 : u ≤ Real.pi) (g1 : g ≤ Real.pi) (n0 : 0 ≤ n) (hn : n * Real.pi / 540 ≤ |u - g|) :
    0.000000917 * n ^ 2 / 9 ≤ charge u g / 4 :=
  coef (k := 45) (s := 0.3825) (c := 0.924) (t := 1.3616) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith) u1 g1 n0 hn

/-! ### The cells -/

/-- A quarter of the charge of the long gap in the cell `[i, i + 1]` (thirds of a degree). -/
def ca (i : ℕ) : ℚ := if i + 1 ≤ 135 then 0.000000711 * ((134 - i : ℕ) : ℚ) ^ 2 / 9 else 0.000000917 * ((i - 135 : ℕ) : ℚ) ^ 2 / 9
/-- The same for the short gap. -/
def cb (j : ℕ) : ℚ := if j + 1 ≤ 90 then 0.00000034 * ((89 - j : ℕ) : ℚ) ^ 2 / 9 else 0.000000583 * ((j - 90 : ℕ) : ℚ) ^ 2 / 9
/-- The auxiliary angles of the cell. -/
def ia (i j : ℕ) : ℕ := min (min i 129) (2 * j)
def ib (j : ℕ) : ℕ := max (j + 1) 96
/-- The share, from below. -/
def sb (a b : ℕ) : ℚ := 0.30037 * (tl a - tu b) ^ 2 / (4 * 3.1416 * ((1 - tl a ^ 2) / (2 * tl a) + (1 + tl b ^ 2) / (2 * tl b)))

def cellCheck : Bool := (List.range 54).all fun i' => (List.range 66).all fun j' =>
  let i := i' + 108
  let j := j' + 54
  decide (0.000046 ≤ ca i + cb j) || (decide (tu (ib j) < tl (ia i j)) && decide (0.000046 ≤ ca i + cb j + sb (ia i j) (ib j)) &&
    decide (tu (ia i j) - tl (ib j) ≤ 0.0363 * ((1 - tu (ia i j) ^ 2) / (2 * tu (ia i j)) + (1 + tu (ib j) ^ 2) / (2 * tu (ib j)))))

set_option maxRecDepth 100000 in
theorem cellCheck_true : cellCheck = true := by decide +kernel

attribute [local irreducible] tl tu loL hiL

theorem cot_half {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi) : Real.cos α / Real.sin α = (1 - Real.tan (α / 2) ^ 2) / (2 * Real.tan (α / 2)) := by
  have c : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e1 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have e2 : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by rw [← Real.cos_two_mul']; congr 1; ring
  rw [e1, e2, Real.tan_eq_sin_div_cos]; field_simp

theorem csc_half {β : ℝ} (h0 : 0 < β) (h1 : β < Real.pi) : 1 / Real.sin β = (1 + Real.tan (β / 2) ^ 2) / (2 * Real.tan (β / 2)) := by
  have c : 0 < Real.cos (β / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e1 : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have q := Real.sin_sq_add_cos_sq (β / 2)
  rw [e1, Real.tan_eq_sin_div_cos]; field_simp; linarith

theorem cot_anti {u v : ℝ} (h0 : 0 < u) (h : u ≤ v) : (1 - v ^ 2) / (2 * v) ≤ (1 - u ^ 2) / (2 * u) := by
  have v0 : 0 < v := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 1 + u * v by positivity)]

theorem csc_anti {u v : ℝ} (h0 : 0 < u) (h : u ≤ v) (h1 : v ≤ 1) : (1 + v ^ 2) / (2 * v) ≤ (1 + u ^ 2) / (2 * u) := by
  have v0 : 0 < v := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 1 - u * v by nlinarith)]

theorem ca_le {i : ℕ} (h : 108 ≤ i) {A : ℝ} (h1 : i * Real.pi / 540 ≤ A) (h2 : A ≤ (i + 1) * Real.pi / 540) (h3 : A ≤ Real.pi) : (ca i : ℝ) ≤ charge A (Real.pi / 4) / 4 := by
  have hπ := Real.pi_pos
  have h' : (108:ℝ) ≤ i := by exact_mod_cast h
  have a1 : Real.pi / 5 ≤ A := by nlinarith
  unfold ca
  split_ifs with k
  · have e : (((134 - i : ℕ) : ℚ) : ℝ) = 134 - i := by rw [Rat.cast_natCast, Nat.cast_sub (by omega)]; norm_num
    push_cast [-Nat.cast_sub] at e ⊢
    rw [e]
    have k' : (i:ℝ) ≤ 134 := by exact_mod_cast (by omega : i ≤ 134)
    refine q36 a1 (by linarith) h3 (by linarith) (by linarith) ?_
    rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); linarith
  · have e : (((i - 135 : ℕ) : ℚ) : ℝ) = i - 135 := by rw [Rat.cast_natCast, Nat.cast_sub (by omega)]; norm_num
    push_cast [-Nat.cast_sub] at e ⊢
    rw [e]
    have k' : (135:ℝ) ≤ i := by exact_mod_cast (by omega : 135 ≤ i)
    refine q45 (by have := mul_le_mul_of_nonneg_right k' hπ.le; linarith) le_rfl h3 (by linarith) (by linarith) ?_
    refine le_trans ?_ (le_abs_self _); linarith

theorem cb_le {j : ℕ} (h : 54 ≤ j) {B : ℝ} (h1 : j * Real.pi / 540 ≤ B) (h2 : B ≤ (j + 1) * Real.pi / 540) (h3 : B ≤ Real.pi) : (cb j : ℝ) ≤ charge B (Real.pi / 6) / 4 := by
  have hπ := Real.pi_pos
  have h' : (54:ℝ) ≤ j := by exact_mod_cast h
  have a1 : Real.pi / 10 ≤ B := by nlinarith
  unfold cb
  split_ifs with k
  · have e : (((89 - j : ℕ) : ℚ) : ℝ) = 89 - j := by rw [Rat.cast_natCast, Nat.cast_sub (by omega)]; norm_num
    push_cast [-Nat.cast_sub] at e ⊢
    rw [e]
    have k' : (j:ℝ) ≤ 89 := by exact_mod_cast (by omega : j ≤ 89)
    refine q18 a1 (by linarith) h3 (by linarith) (by linarith) ?_
    rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); linarith
  · have e : (((j - 90 : ℕ) : ℚ) : ℝ) = j - 90 := by rw [Rat.cast_natCast, Nat.cast_sub (by omega)]; norm_num
    push_cast [-Nat.cast_sub] at e ⊢
    rw [e]
    have k' : (90:ℝ) ≤ j := by exact_mod_cast (by omega : 90 ≤ j)
    refine q30 (by have := mul_le_mul_of_nonneg_right k' hπ.le; linarith) le_rfl h3 (by linarith) (by linarith) ?_
    refine le_trans ?_ (le_abs_self _); linarith

set_option maxHeartbeats 1000000 in
/-- **The local bound**: the two quarter charges and the share of the region are together at least 46 millionths (the text: 57, with the exact mean of the density
and 3,100 rectangles), or the quarter charges alone are. -/
theorem local_bound {A B : ℝ} (A0 : 0 ≤ A) (A1 : A ≤ Real.pi) (B0 : 0 ≤ B) (B1 : B ≤ Real.pi) :
    0.000046 ≤ (charge A (Real.pi / 4) + charge B (Real.pi / 6)) / 4 ∨
    ∃ α β, Adm α β ∧ α ≤ A ∧ B ≤ β ∧ α ≤ 2 * B ∧ ∀ f₁ f₂ f₃ : E, Frame f₁ f₂ f₃ →
      0.000046 ≤ (charge A (Real.pi / 4) + charge B (Real.pi / 6)) / 4 + sh (Region f₁ f₂ f₃ (Real.tan (α / 2)) (Real.tan (β / 2)) (Real.cos α / Real.sin α) (1 / Real.sin β)) := by
  have hπ := Real.pi_pos
  have p2 := Real.pi_lt_d4
  have cA := charge_nonneg A0 A1 (show 0 ≤ Real.pi / 4 by positivity) (by linarith)
  have cB := charge_nonneg B0 B1 (show 0 ≤ Real.pi / 6 by positivity) (by linarith)
  rcases lt_or_ge A (Real.pi / 5) with a | a
  · left
    have h1 := charge_anti A0 a.le (show Real.pi / 5 ≤ Real.pi / 4 by linarith) (by linarith)
    have h2 := q36 (u := Real.pi / 5) (g := Real.pi / 4) (n := 27) le_rfl (by linarith) (by linarith) (by linarith) (by norm_num)
      (by rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); linarith)
    norm_num at h2 ⊢; linarith
  rcases le_or_gt (3 * Real.pi / 10) A with a' | a'
  · left
    have h2 := q45 (u := A) (g := Real.pi / 4) (n := 27) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by refine le_trans ?_ (le_abs_self _); linarith)
    norm_num at h2 ⊢; linarith
  rcases lt_or_ge B (Real.pi / 10) with b | b
  · left
    have h1 := charge_anti B0 b.le (show Real.pi / 10 ≤ Real.pi / 6 by linarith) (by linarith)
    have h2 := q18 (u := Real.pi / 10) (g := Real.pi / 6) (n := 36) le_rfl (by linarith) (by linarith) (by linarith) (by norm_num)
      (by rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); linarith)
    norm_num at h2 ⊢; linarith
  rcases le_or_gt (2 * Real.pi / 9) B with b' | b'
  · left
    have h2 := q30 (u := B) (g := Real.pi / 6) (n := 30) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by refine le_trans ?_ (le_abs_self _); linarith)
    norm_num at h2 ⊢; linarith
  -- the cell
  have cell : ∀ y : ℝ, 0 ≤ y → ∃ i : ℕ, i * Real.pi / 540 ≤ y ∧ y < (i + 1) * Real.pi / 540 := by
    intro y y0
    refine ⟨⌊y * 540 / Real.pi⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ y * 540 / Real.pi by positivity)
      rw [le_div_iff₀ hπ] at this; linarith
    · have := Nat.lt_floor_add_one (y * 540 / Real.pi)
      rw [div_lt_iff₀ hπ] at this; linarith
  obtain ⟨i, i1, i2⟩ := cell A A0
  obtain ⟨j, j1, j2⟩ := cell B B0
  have lower : ∀ {k m : ℕ}, (m:ℝ) * Real.pi / 540 < (k + 1) * Real.pi / 540 → m ≤ k := fun {k m} h => by
    have : (m:ℝ) < k + 1 := by
      by_contra c; push Not at c
      have := mul_le_mul_of_nonneg_right c hπ.le
      linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have upper : ∀ {k m : ℕ}, (k:ℝ) * Real.pi / 540 < m * Real.pi / 540 → k < m := fun {k m} h => by
    have : (k:ℝ) < m := by
      by_contra c; push Not at c
      have := mul_le_mul_of_nonneg_right c hπ.le
      linarith
    exact_mod_cast this
  have i3 : 108 ≤ i := lower (m := 108) (by push_cast; linarith)
  have i4 : i < 162 := upper (m := 162) (by push_cast; linarith)
  have j3 : 54 ≤ j := lower (m := 54) (by push_cast; linarith)
  have j4 : j < 120 := upper (m := 120) (by push_cast; linarith)
  have qa := ca_le i3 i1 i2.le A1
  have qb := cb_le j3 j1 j2.le B1
  have ck := List.all_eq_true.1 (List.all_eq_true.1 cellCheck_true (i - 108) (List.mem_range.2 (by omega))) (j - 54) (List.mem_range.2 (by omega))
  simp only [show i - 108 + 108 = i by omega, show j - 54 + 54 = j by omega, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ck
  rcases ck with ck | ⟨⟨k1, k2⟩, k3⟩
  · left
    have := (Rat.cast_le (K := ℝ)).2 ck
    push_cast at this; linarith
  right
  set a₀ := ia i j with ha
  set b₀ := ib j with hb
  have a1 : 108 ≤ a₀ ∧ a₀ ≤ 129 ∧ a₀ ≤ i ∧ a₀ ≤ 2 * j := by rw [ha]; unfold ia; omega
  have b1 : 96 ≤ b₀ ∧ b₀ ≤ 120 ∧ j + 1 ≤ b₀ := by rw [hb]; unfold ib; omega
  obtain ⟨ta0, ta1, ta2⟩ := tan_tab (k := a₀) (by omega) (by omega)
  obtain ⟨tb0, tb1, tb2⟩ := tan_tab (k := b₀) (by omega) (by omega)
  set α := a₀ * Real.pi / 540 with hα
  set β := b₀ * Real.pi / 540 with hβ
  have ea : α / 2 = a₀ * Real.pi / 1080 := by rw [hα]; ring
  have eb : β / 2 = b₀ * Real.pi / 1080 := by rw [hβ]; ring
  rw [← ea] at ta1 ta2
  rw [← eb] at tb1 tb2
  have scale : ∀ {k m : ℕ}, k ≤ m → (k:ℝ) * Real.pi / 540 ≤ m * Real.pi / 540 := fun {k m} h => by
    have : (k:ℝ) ≤ m := by exact_mod_cast h
    gcongr
  have α1 := scale a1.1
  have α2 := scale a1.2.1
  have α3 := scale a1.2.2.1
  have α4 := scale a1.2.2.2
  have β1 := scale b1.1
  have β2 := scale b1.2.1
  have β3 := scale b1.2.2
  rw [← hα] at α1 α2 α3 α4
  rw [← hβ] at β1 β2 β3
  push_cast at α1 α2 α3 α4 β1 β2 β3
  have k1' : (tu b₀ : ℝ) < tl a₀ := by exact_mod_cast k1
  have mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ Real.pi / 4 → Real.tan s ≤ Real.tan t := fun h0 h1 h2 =>
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
  have WU : Real.tan (β / 2) < Real.tan (α / 2) := by linarith
  have W1 : 0.286 ≤ Real.tan (β / 2) := by
    have := (tan_tab (k := 96) le_rfl (by norm_num)).2.1
    have e : (0.286 : ℝ) ≤ tl 96 := by
      have : (0.286 : ℚ) ≤ tl 96 := by decide +kernel
      have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
    refine (e.trans this).trans (mono (by positivity) (by push_cast; linarith) (by linarith))
  have U1 : Real.tan (α / 2) ≤ 0.394 := by
    have := (tan_tab (k := 129) (by norm_num) (by norm_num)).2.2
    have e : (tu 129 : ℝ) ≤ 0.394 := by
      have : tu 129 ≤ (0.394 : ℚ) := by decide +kernel
      have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
    refine (mono (by linarith) (by push_cast; linarith) (by push_cast; linarith)).trans (this.trans e)
  have cα := cot_half (α := α) (by linarith) (by linarith)
  have cβ := csc_half (β := β) (by linarith) (by linarith)
  set U := Real.tan (α / 2) with hU
  set W := Real.tan (β / 2) with hW
  have W0 : 0 < W := by linarith
  have U0 : 0 < U := by linarith
  set γ := Real.cos α / Real.sin α with hγ
  set δ := 1 / Real.sin β with hδ
  have g1 : γ ≤ (1 - (tl a₀ : ℝ) ^ 2) / (2 * tl a₀) := by rw [cα]; exact cot_anti ta0 ta1
  have d1 : δ ≤ (1 + (tl b₀ : ℝ) ^ 2) / (2 * tl b₀) := by rw [cβ]; exact csc_anti tb0 tb1 (by linarith)
  have g0 : 0 < γ := by rw [cα]; exact div_pos (by nlinarith) (by positivity)
  have d0 : 0 < δ := by rw [cβ]; positivity
  have small : U - W ≤ 0.0363 * (γ + δ) := by
    have k3' := (Rat.cast_le (K := ℝ)).2 k3
    push_cast at k3'
    have tu1 : (tu b₀ : ℝ) ≤ 1 := by
      have : (tl a₀ : ℝ) ≤ 1 := by linarith
      linarith
    have g2 : (1 - (tu a₀ : ℝ) ^ 2) / (2 * tu a₀) ≤ γ := by rw [cα]; exact cot_anti U0 ta2
    have d2 : (1 + (tu b₀ : ℝ) ^ 2) / (2 * tu b₀) ≤ δ := by rw [cβ]; exact csc_anti W0 tb2 tu1
    linarith
  have ab : β < α := by
    by_contra c; push Not at c
    exact absurd (mono (by linarith) (by linarith : α / 2 ≤ β / 2) (by linarith)) (not_le.2 WU)
  refine ⟨α, β, ⟨ab, by linarith, by linarith, W1, small⟩, by linarith, by linarith, by linarith, fun f₁ f₂ f₃ F => ?_⟩
  have gd : 0 < γ + δ := by linarith
  have dd : (U - W) / (γ + δ) ≤ 0.0363 := by rw [div_le_iff₀ gd]; exact small
  have dd0 : 0 < (U - W) / (γ + δ) := div_pos (by linarith) gd
  have s := share F (r := 0.66972) (d := (U - W) / (γ + δ)) (by norm_num) W0 WU g0 d0 dd0 (by field_simp) (by
    have a1 : (1 + (U - W) / (γ + δ)) ^ 2 ≤ (1 + 0.0363) ^ 2 := by gcongr
    have a2 : U ^ 2 ≤ 0.394 ^ 2 := by gcongr
    norm_num at a1 a2 ⊢; linarith)
  refine le_trans ?_ (add_le_add le_rfl s)
  have k2' := (Rat.cast_le (K := ℝ)).2 k2
  have sq : (sb a₀ b₀ : ℝ) ≤ 0.66972 ^ 3 * ((U - W) * ((U - W) / (γ + δ))) / (4 * Real.pi) := by
    unfold sb; push_cast
    have n1 : ((tl a₀ : ℝ) - tu b₀) ^ 2 ≤ (U - W) ^ 2 := by
      have : (tl a₀ : ℝ) - tu b₀ ≤ U - W := by linarith
      have : 0 ≤ (tl a₀ : ℝ) - tu b₀ := by linarith
      gcongr
    rw [show (0.66972:ℝ) ^ 3 * ((U - W) * ((U - W) / (γ + δ))) / (4 * Real.pi) = 0.66972 ^ 3 * (U - W) ^ 2 / (4 * Real.pi * (γ + δ)) by field_simp]
    have den : 4 * Real.pi * (γ + δ) ≤ 4 * 3.1416 * ((1 - (tl a₀ : ℝ) ^ 2) / (2 * tl a₀) + (1 + (tl b₀ : ℝ) ^ 2) / (2 * tl b₀)) :=
      mul_le_mul (by linarith) (add_le_add g1 d1) gd.le (by norm_num)
    refine div_le_div₀ (by positivity) (mul_le_mul (by norm_num) n1 (by positivity) (by norm_num)) (by positivity) den
  push_cast at k2'
  linarith

end EdgeAdditions
