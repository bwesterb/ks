import NineCuts.Trees

/-!
# Trees with leaves of at most four bases: the exact optimum (027i, section 3)

`α₂, α₃, α₄` are the arcsines of the sharp constants `1/3, 1/√5, p₄` of 027f.  `Θ n` is the largest sum `a α₂ + b α₃ + c α₄` with
`3 a + 4 b + 5 c ≤ n + 1` (`Θ_max`), the largest overlap of a tree with `n ≤ 12` uses is `sin (Θ n)` (`exact_optimum`).
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open TriangleRules Exchange Cutting
open TwoTerminals (Extends absCos p4)
open Real (sin cos arcsin pi)

namespace NineCuts

noncomputable def α₂ : ℝ := arcsin (1 / 3)
noncomputable def α₃ : ℝ := arcsin (1 / √5)
noncomputable def α₄ : ℝ := arcsin p4

/-- The angle for `n` uses: the table of leaves in 027i, section 3. -/
noncomputable def Θ : ℕ → ℝ
  | 0 | 1 => 0
  | 2 => α₂
  | 3 => α₃
  | 4 => α₄
  | 5 => α₂ + α₂
  | 6 => α₂ + α₃
  | 7 => α₂ + α₄
  | 8 => α₃ + α₄
  | 9 => α₄ + α₄
  | 10 => α₂ + α₂ + α₄
  | 11 => α₂ + α₃ + α₄
  | _ => α₄ + α₄ + α₂

/-! ### Enclosures of the sines -/

/-- `x` is an angle between 0 and `π / 2` with sine between `l / 10^9` and `u / 10^9`. -/
structure Enc (x : ℝ) (l u : ℕ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ pi / 2
  low : (l : ℝ) / (10 ^ 9 : ℕ) ≤ sin x
  high : sin x ≤ (u : ℝ) / (10 ^ 9 : ℕ)

/-- `M S ≤ √(u (S² - w)) + √(w (S² - u))` for whole numbers. -/
def joinGE (S M u w : ℕ) : Bool :=
  Nat.ble (u + w) (S * S) && (Nat.ble (M * S * (M * S)) (u * (S * S - w) + w * (S * S - u)) ||
    Nat.ble ((M * S * (M * S) - (u * (S * S - w) + w * (S * S - u))) ^ 2) (4 * (u * (S * S - w)) * (w * (S * S - u))))

theorem joinGE_sound {S M u w : ℕ} (hS : 0 < S) (h : joinGE S M u w = true) : (M : ℝ) / S ≤ join (u / S ^ 2) (w / S ^ 2) := by
  simp only [joinGE, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have e1 : ((S * S - w : ℕ) : ℝ) = S ^ 2 - w := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((S * S - u : ℕ) : ℝ) = S ^ 2 - u := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h1' : (u : ℝ) + w ≤ S ^ 2 := by rw [sq]; exact_mod_cast h1
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have P0 : 0 ≤ (u : ℝ) * (S ^ 2 - w) := mul_nonneg u0 (by linarith)
  have Q0 : 0 ≤ (w : ℝ) * (S ^ 2 - u) := mul_nonneg w0 (by linarith)
  have key : (M : ℝ) * S ≤ √((u : ℝ) * (S ^ 2 - w)) + √((w : ℝ) * (S ^ 2 - u)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [add_sq, Real.sq_sqrt P0, Real.sq_sqrt Q0]
    have r0 := mul_nonneg (Real.sqrt_nonneg ((u : ℝ) * (S ^ 2 - w))) (Real.sqrt_nonneg ((w : ℝ) * (S ^ 2 - u)))
    by_cases hle : M * S * (M * S) ≤ u * (S * S - w) + w * (S * S - u)
    · have : ((M : ℝ) * S) ^ 2 ≤ u * (S ^ 2 - w) + w * (S ^ 2 - u) := by rw [← e1, ← e2, sq]; exact_mod_cast hle
      linarith
    · have h3 := h2.resolve_left hle
      have h3' : (((M : ℝ) * S) ^ 2 - (u * (S ^ 2 - w) + w * (S ^ 2 - u))) ^ 2 ≤ 4 * (u * (S ^ 2 - w)) * (w * (S ^ 2 - u)) := by
        have := (Nat.cast_le (α := ℝ)).2 h3
        rw [Nat.cast_pow, Nat.cast_sub (by omega)] at this
        push_cast [e1, e2] at this
        calc _ = _ := by ring
          _ ≤ _ := this
      have : ((M : ℝ) * S) ^ 2 - (u * (S ^ 2 - w) + w * (S ^ 2 - u)) ≤ 2 * (√((u : ℝ) * (S ^ 2 - w)) * √((w : ℝ) * (S ^ 2 - u))) := by
        refine le_of_sq_le_sq ?_ (by linarith)
        have e : (2 * (√((u : ℝ) * (S ^ 2 - w)) * √((w : ℝ) * (S ^ 2 - u)))) ^ 2 = 4 * (u * (S ^ 2 - w)) * (w * (S ^ 2 - u)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt P0, Real.sq_sqrt Q0]; ring
        rw [e]; exact h3'
      linarith
  have f : ∀ p q : ℝ, √(p / S ^ 2 * (1 - q / S ^ 2)) = √(p * (S ^ 2 - q)) / S ^ 2 := fun p q => by
    rw [show p / S ^ 2 * (1 - q / S ^ 2) = p * (S ^ 2 - q) / (S ^ 2) ^ 2 by field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  unfold join
  rw [f, f, ← add_div, div_le_div_iff₀ hS' (by positivity)]
  nlinarith

/-- `join` of two squared sines is the sine of the sum. -/
theorem join_sin {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ pi / 2) (y0 : 0 ≤ y) (y1 : y ≤ pi / 2) : join (sin x ^ 2) (sin y ^ 2) = sin (x + y) := by
  have p := Real.pi_pos
  have sx := Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith)
  have sy := Real.sin_nonneg_of_nonneg_of_le_pi y0 (by linarith)
  have cx := Real.cos_nonneg_of_mem_Icc (x := x) ⟨by linarith, x1⟩
  have cy := Real.cos_nonneg_of_mem_Icc (x := y) ⟨by linarith, y1⟩
  unfold join
  rw [← Real.cos_sq', ← Real.cos_sq', ← mul_pow, ← mul_pow, Real.sqrt_sq (mul_nonneg sx cy), Real.sqrt_sq (mul_nonneg sy cx), Real.sin_add]; ring

theorem sum_le {x y : ℝ} (x1 : x ≤ pi / 2) (y1 : y ≤ pi / 2) (h : sin x ^ 2 + sin y ^ 2 ≤ 1) : x + y ≤ pi / 2 := by
  by_contra hcon
  push Not at hcon
  have p := Real.pi_pos
  have h1 : cos x < sin y := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) y1 (by linarith)
  have h2 := Real.cos_nonneg_of_mem_Icc (x := x) ⟨by linarith, x1⟩
  have := Real.sin_sq_add_cos_sq x
  nlinarith

theorem Enc.add {x y : ℝ} {l u l' u' : ℕ} (hx : Enc x l u) (hy : Enc y l' u') (L H : ℕ) (h1 : joinGE (10 ^ 9) L (l * l) (l' * l') = true)
    (h2 : joinOK (10 ^ 9) H (u * u) (u' * u') = true) : Enc (x + y) L H := by
  have p := Real.pi_pos
  have sx := Real.sin_nonneg_of_nonneg_of_le_pi hx.nonneg (by linarith [hx.le])
  have sy := Real.sin_nonneg_of_nonneg_of_le_pi hy.nonneg (by linarith [hy.le])
  have a1 := joinGE_sound (by norm_num) h1
  obtain ⟨a2, a3⟩ := joinOK_sound (by norm_num) h2
  have e : ∀ n : ℕ, ((n * n : ℕ) : ℝ) / ((10 ^ 9 : ℕ) : ℝ) ^ 2 = ((n : ℝ) / ((10 ^ 9 : ℕ) : ℝ)) ^ 2 := fun n => by rw [div_pow]; push_cast; ring
  rw [e, e] at a1 a2 a3
  have ux := pow_le_pow_left₀ sx hx.high 2
  have uy := pow_le_pow_left₀ sy hy.high 2
  have lx := pow_le_pow_left₀ (by positivity) hx.low 2
  have ly := pow_le_pow_left₀ (by positivity) hy.low 2
  have s := join_sin hx.nonneg hx.le hy.nonneg hy.le
  refine ⟨add_nonneg hx.nonneg hy.nonneg, sum_le hx.le hy.le (by linarith), ?_, ?_⟩
  · rw [← s]; exact a1.trans (join_mono' (by positivity) (by positivity) lx ly (by linarith))
  · rw [← s]; exact (join_mono' (by positivity) (by positivity) ux uy a2.le).trans a3

/-- Two enclosures that do not meet compare the angles. -/
theorem Enc.lt {x y : ℝ} {l u l' u' : ℕ} (hx : Enc x l u) (hy : Enc y l' u') (h : u < l') : x < y := by
  by_contra hcon
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hy.nonneg, Real.pi_pos]) hx.le (not_lt.1 hcon)
  have h1 := hx.high.trans_lt ((div_lt_div_iff_of_pos_right (by positivity)).2 (Nat.cast_lt.2 h))
  linarith [hy.low]

theorem enc_arcsin {q : ℝ} {l u : ℕ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (h1 : (l : ℝ) / (10 ^ 9 : ℕ) ≤ q) (h2 : q ≤ (u : ℝ) / (10 ^ 9 : ℕ)) : Enc (arcsin q) l u :=
  ⟨Real.arcsin_nonneg.2 q0, Real.arcsin_le_pi_div_two q, by rwa [Real.sin_arcsin (by linarith) q1], by rwa [Real.sin_arcsin (by linarith) q1]⟩

theorem e2 : Enc α₂ 333333333 333333334 := enc_arcsin (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e3 : Enc α₃ 447213595 447213596 := by
  have s5 : 0 < √5 := by positivity
  have h1 : (223606797749 / 100000000000 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √5 ≤ 223606797751 / 100000000000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine enc_arcsin (by positivity) ?_ ?_ ?_
  · rw [div_le_one s5]; linarith
  · rw [le_div_iff₀ s5]; push_cast; linarith
  · rw [div_le_iff₀ s5]; push_cast; linarith

theorem e4 : Enc α₄ 557875000 557876000 := by
  have h1 := TwoTerminals.p4_low
  have h2 := TwoTerminals.p4_high
  exact enc_arcsin (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)

theorem e22 : Enc (α₂ + α₂) 628539360 628539363 := e2.add e2 _ _ (by decide +kernel) (by decide +kernel)
theorem e23 : Enc (α₂ + α₃) 719779417 719779420 := e2.add e3 _ _ (by decide +kernel) (by decide +kernel)
theorem e24 : Enc (α₂ + α₄) 802611256 802611976 := e2.add e4 _ _ (by decide +kernel) (by decide +kernel)
theorem e34 : Enc (α₃ + α₄) 870132306 870132901 := e3.add e4 _ _ (by decide +kernel) (by decide +kernel)
theorem e44 : Enc (α₄ + α₄) 925988804 925989715 := e4.add e4 _ _ (by decide +kernel) (by decide +kernel)
theorem e224 : Enc (α₂ + α₂ + α₄) 955543298 955543655 := e22.add e4 _ _ (by decide +kernel) (by decide +kernel)
theorem e234 : Enc (α₂ + α₃ + α₄) 984641335 984641548 := e23.add e4 _ _ (by decide +kernel) (by decide +kernel)
theorem e442 : Enc (α₄ + α₄ + α₂) 998880940 998881055 := e44.add e2 _ _ (by decide +kernel) (by decide +kernel)
theorem e33 : Enc (α₃ + α₃) 799999999 800000001 := e3.add e3 _ _ (by decide +kernel) (by decide +kernel)
theorem e222 : Enc (α₂ + α₂ + α₂) 851851850 851851854 := e22.add e2 _ _ (by decide +kernel) (by decide +kernel)
theorem e223 : Enc (α₂ + α₂ + α₃) 910015490 910015493 := e22.add e3 _ _ (by decide +kernel) (by decide +kernel)

/-- The numbers of the table: enclosures of `sin (Θ n)`. -/
def encs : List (ℕ × ℕ) := [(0, 0), (0, 0), (333333333, 333333334), (447213595, 447213596), (557875000, 557876000), (628539360, 628539363),
  (719779417, 719779420), (802611256, 802611976), (870132306, 870132901), (925988804, 925989715), (955543298, 955543655), (984641335, 984641548),
  (998880940, 998881055)]

theorem enc_Θ {n : ℕ} (hn : n ≤ 12) : Enc (Θ n) (encs.getD n (0, 0)).1 (encs.getD n (0, 0)).2 := by
  have z : Enc 0 0 0 := ⟨le_rfl, by positivity, by simp, by simp⟩
  interval_cases n
  exacts [z, z, e2, e3, e4, e22, e23, e24, e34, e44, e224, e234, e442]

/-- **The best multiset of leaves**: `Θ n` is the largest sum, and it is reached by one multiset only. -/
theorem Θ_max {n : ℕ} (hn : n ≤ 12) : ∀ a b c : ℕ, 3 * a + 4 * b + 5 * c ≤ n + 1 → a * α₂ + b * α₃ + c * α₄ ≤ Θ n := by
  have f0 : 0 < α₂ := by
    unfold α₂; exact Real.arcsin_pos.2 (by norm_num)
  have f1 := e2.lt e3 (by norm_num)
  have f2 := e3.lt e4 (by norm_num)
  have f3 := e4.lt e22 (by norm_num)
  have f4 := e222.lt e34 (by norm_num)
  have f5 := e223.lt e44 (by norm_num)
  have f6 := e33.lt e24 (by norm_num)
  intro a b c h
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first
    | (exfalso; omega)
    | (interval_cases n <;> first | (exfalso; omega) | (simp only [Θ]; push_cast; linarith))

/-- The counts `(a, b, c)` of the best multiset. -/
def best : ℕ → ℕ × ℕ × ℕ
  | 0 | 1 => (0, 0, 0)
  | 2 => (1, 0, 0)
  | 3 => (0, 1, 0)
  | 4 => (0, 0, 1)
  | 5 => (2, 0, 0)
  | 6 => (1, 1, 0)
  | 7 => (1, 0, 1)
  | 8 => (0, 1, 1)
  | 9 => (0, 0, 2)
  | 10 => (2, 0, 1)
  | 11 => (1, 1, 1)
  | _ => (1, 0, 2)

theorem Θ_unique {n : ℕ} (hn : n ≤ 12) : 3 * (best n).1 + 4 * (best n).2.1 + 5 * (best n).2.2 ≤ n + 1 ∧
    Θ n = (best n).1 * α₂ + (best n).2.1 * α₃ + (best n).2.2 * α₄ ∧
    ∀ a b c : ℕ, 3 * a + 4 * b + 5 * c ≤ n + 1 → (a, b, c) ≠ best n → a * α₂ + b * α₃ + c * α₄ < Θ n := by
  have f0 : 0 < α₂ := by
    unfold α₂; exact Real.arcsin_pos.2 (by norm_num)
  have f1 := e2.lt e3 (by norm_num)
  have f2 := e3.lt e4 (by norm_num)
  have f3 := e4.lt e22 (by norm_num)
  have f4 := e222.lt e34 (by norm_num)
  have f5 := e223.lt e44 (by norm_num)
  have f6 := e33.lt e24 (by norm_num)
  refine ⟨by interval_cases n <;> decide, by interval_cases n <;> simp only [Θ, best] <;> push_cast <;> ring, fun a b c h hne => ?_⟩
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first
    | (exfalso; omega)
    | (interval_cases n <;> first | (exfalso; omega) | exact absurd rfl hne | (simp only [Θ]; push_cast; linarith))

/-- `Θ` is superadditive: two trees with `i` and `l` uses joined by a node. -/
theorem Θ_add {i l : ℕ} (h : i + l + 1 ≤ 12) : Θ i + Θ l ≤ Θ (i + l + 1) := by
  obtain ⟨h1, h2, -⟩ := Θ_unique (n := i) (by omega)
  obtain ⟨h3, h4, -⟩ := Θ_unique (n := l) (by omega)
  have := Θ_max h ((best i).1 + (best l).1) ((best i).2.1 + (best l).2.1) ((best i).2.2 + (best l).2.2) (by omega)
  push_cast at this
  rw [h2, h4]; linarith

/-- **`R_i² + R_j² ≤ R_{i+j}²`** for `i + j ≤ 11`. -/
theorem squares {i j : ℕ} (h : i + j ≤ 11) : sin (Θ i) ^ 2 + sin (Θ j) ^ 2 ≤ sin (Θ (i + j)) ^ 2 := by
  have e := fun n hn => enc_Θ (n := n) hn
  have pos : ∀ n ≤ 12, 0 ≤ sin (Θ n) := fun n hn => Real.sin_nonneg_of_nonneg_of_le_pi (e n hn).nonneg (by linarith [(e n hn).le, Real.pi_pos])
  have mono : ∀ {i j}, i ≤ j → j ≤ 12 → sin (Θ i) ^ 2 ≤ sin (Θ j) ^ 2 := fun {i j} hij hj => by
    obtain ⟨h1, h2, -⟩ := Θ_unique (n := i) (by omega)
    have := Θ_max hj _ _ _ (h1.trans (by omega))
    rw [← h2] at this
    exact pow_le_pow_left₀ (pos i (by omega)) (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [(e i (by omega)).nonneg, Real.pi_pos]) (e j hj).le this) 2
  by_cases hi : i ≤ 1
  · have : Θ i = 0 := by interval_cases i <;> rfl
    rw [this, Real.sin_zero]; have := mono (show j ≤ i + j by omega) (by omega); linarith
  by_cases hj : j ≤ 1
  · have : Θ j = 0 := by interval_cases j <;> rfl
    rw [this, Real.sin_zero]; have := mono (show i ≤ i + j by omega) (by omega); linarith
  have a1 := pow_le_pow_left₀ (pos i (by omega)) (e i (by omega)).high 2
  have a2 := pow_le_pow_left₀ (pos j (by omega)) (e j (by omega)).high 2
  have a3 := pow_le_pow_left₀ (by positivity) (e (i + j) (by omega)).low 2
  have key : ((encs.getD i (0, 0)).2 : ℝ) ^ 2 + ((encs.getD j (0, 0)).2 : ℝ) ^ 2 ≤ ((encs.getD (i + j) (0, 0)).1 : ℝ) ^ 2 := by
    have : ∀ i < 12, ∀ j < 12, 2 ≤ i → 2 ≤ j → i + j ≤ 11 →
        (encs.getD i (0, 0)).2 ^ 2 + (encs.getD j (0, 0)).2 ^ 2 ≤ (encs.getD (i + j) (0, 0)).1 ^ 2 := by decide +kernel
    exact_mod_cast this i (by omega) j (by omega) (by omega) (by omega) h
  rw [div_pow] at a1 a2 a3
  refine (add_le_add a1 a2).trans (le_trans ?_ a3)
  rw [← add_div]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- (1) for the exact numbers. -/
theorem step_exact {m : ℕ} (hm : m ≤ 12) : Step (fun n => sin (Θ n)) m := by
  intro i j l h
  have ei := enc_Θ (n := i + j) (by omega)
  have el := enc_Θ (n := l) (by omega)
  have em := enc_Θ hm
  have sq := squares (i := i) (j := j) (by omega)
  have add := Θ_add (i := i + j) (l := l) (by omega)
  rw [h] at add
  -- the squares of the two sides add up to less than 1
  have strict : sin (Θ (i + j)) ^ 2 + sin (Θ l) ^ 2 < 1 := by
    have hlt : Θ (i + j) + Θ l < pi / 2 := by
      refine lt_of_le_of_lt add (lt_of_le_of_ne em.le fun h1 => ?_)
      have := em.high
      rw [h1, Real.sin_pi_div_two] at this
      have h2 : ∀ m < 13, (encs.getD m (0, 0)).2 < 10 ^ 9 := by decide
      have h3 := h2 m (by omega)
      rw [le_div_iff₀ (by positivity), one_mul] at this
      exact absurd (Nat.cast_le.1 this) (by omega)
    have h1 : sin (Θ l) < cos (Θ (i + j)) := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [el.nonneg, Real.pi_pos]) (by linarith [ei.nonneg]) (by linarith)
    have h2 := Real.sin_nonneg_of_nonneg_of_le_pi el.nonneg (by linarith [el.le, Real.pi_pos])
    have := Real.sin_sq_add_cos_sq (Θ (i + j))
    nlinarith
  refine ⟨by dsimp only; linarith, ?_⟩
  dsimp only
  refine (join_mono' (by positivity) (by positivity) sq le_rfl strict.le).trans ?_
  rw [join_sin ei.nonneg ei.le el.nonneg el.le]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ei.nonneg, el.nonneg, Real.pi_pos]) em.le add

/-- Adding angles for trees, written with angles. -/
theorem add_angles {k m n : ℕ} {x y : ℝ} (hx : TreeSuffices k m (sin x)) (hy : TreeSuffices k n (sin y)) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h : x + y ≤ pi / 2) :
    TreeSuffices k (m + n + 1) (sin (x + y)) := by
  have p := Real.pi_pos
  wlog hxy : x ≤ y generalizing x y m n
  · have := this hy hx y0 x0 (by linarith) (by linarith)
    rwa [add_comm y x, show n + m + 1 = m + n + 1 by omega] at this
  have cx := Real.cos_nonneg_of_mem_Icc (x := x) ⟨by linarith, by linarith⟩
  have cy := Real.cos_nonneg_of_mem_Icc (x := y) ⟨by linarith, by linarith⟩
  have sx := Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith)
  refine hx.add hy sx (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hxy) ?_
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (le_of_eq ?_)
  · have : sin x ≤ cos y := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h2 := Real.sin_sq_add_cos_sq y
    nlinarith
  · rw [← Real.cos_sq', ← Real.cos_sq', Real.sqrt_sq cx, Real.sqrt_sq cy, Real.sin_add]; ring

theorem reached {n : ℕ} (hn : n ≤ 12) : TreeSuffices 4 n (sin (Θ n)) := by
  have t0 : TreeSuffices 4 0 (sin 0) := by rw [Real.sin_zero]; exact leaf_of_attained TwoTerminals.sharp_zero (by norm_num)
  have t2 : TreeSuffices 4 2 (sin α₂) := by
    unfold α₂; rw [Real.sin_arcsin (by norm_num) (by norm_num)]; exact leaf_of_attained TwoTerminals.sharp_two (by norm_num)
  have t3 : TreeSuffices 4 3 (sin α₃) := by
    unfold α₃; rw [Real.sin_arcsin (le_trans (by norm_num) (show (0 : ℝ) ≤ 1 / √5 by positivity)) (by
      rw [div_le_one (by positivity)]; exact Real.le_sqrt_of_sq_le (by norm_num))]
    exact leaf_of_attained TwoTerminals.sharp_three (by norm_num)
  have t4 : TreeSuffices 4 4 (sin α₄) := by
    unfold α₄; rw [Real.sin_arcsin (by linarith [TwoTerminals.p4_low]) (by linarith [TwoTerminals.p4_high])]
    exact leaf_of_attained TwoTerminals.sharp_four le_rfl
  have t22 := add_angles t2 t2 e2.nonneg e2.nonneg e22.le
  have t23 := add_angles t2 t3 e2.nonneg e3.nonneg e23.le
  have t44 := add_angles t4 t4 e4.nonneg e4.nonneg e44.le
  interval_cases n
  · exact t0
  · exact fun a b h => by obtain ⟨n, h1, h2⟩ := t0 a b h; exact ⟨n, by omega, h2⟩
  · exact t2
  · exact t3
  · exact t4
  · exact t22
  · exact t23
  · exact add_angles t2 t4 e2.nonneg e4.nonneg e24.le
  · exact add_angles t3 t4 e3.nonneg e4.nonneg e34.le
  · exact t44
  · exact add_angles t22 t4 e22.nonneg e4.nonneg e224.le
  · exact add_angles t23 t4 e23.nonneg e4.nonneg e234.le
  · exact add_angles t44 t2 e44.nonneg e2.nonneg e442.le

/-- **027i, section 3.**  With leaves of at most four bases the largest `|cos|` of a pair excluded by a tree with at most `n ≤ 12` uses is exactly
`sin (Θ n)`. -/
theorem exact_optimum {n : ℕ} (hn : n ≤ 12) : TreeSuffices 4 n (sin (Θ n)) ∧ ∀ a b : Line, Tree 4 n a b → absCos (vec a) (vec b) ≤ sin (Θ n) := by
  refine ⟨reached hn, fun a b h => h.bound_of (k := 4) (M := 12) (T := fun n => sin (Θ n)) (fun F a b n hc hk o => ?_) (fun m _ h2 => step_exact h2) hn⟩
  have ho : ∀ q : ℝ, (q < absCos (vec a) (vec b) → Extends vec a b F) → absCos (vec a) (vec b) ≤ q := fun q hq => by
    by_contra hcon; exact o.2 (hq (not_le.1 hcon))
  have hab : a ≠ b := by
    rintro rfl
    have h1 := leaf_bound hc (by omega) o
    have h2 := bd_lt_one (n := n) (by omega)
    unfold TwoTerminals.absCos at h1
    rw [cosSq_self (vec_ne a), Real.sqrt_one] at h1
    linarith
  interval_cases n
  · refine ho _ fun h => TwoTerminals.one_base isRays_vec o.1 (by omega) (by simpa [Θ] using h)
  · refine ho _ fun h => TwoTerminals.one_base isRays_vec o.1 (by omega) (by simpa [Θ] using h)
  · refine ho _ fun h => TwoTerminals.two_bases isRays_vec o.1 hc (by
      simp only [Θ, α₂] at h; rwa [Real.sin_arcsin (by norm_num) (by norm_num)] at h)
  · refine ho _ fun h => TwoTerminals.three_bases isRays_vec o.1 hc (by
      simp only [Θ, α₃] at h
      rwa [Real.sin_arcsin (le_trans (by norm_num) (show (0 : ℝ) ≤ 1 / √5 by positivity)) (by
        rw [div_le_one (by positivity)]; exact Real.le_sqrt_of_sq_le (by norm_num))] at h)
  · refine ho _ fun h => TwoTerminals.four_bases isRays_vec o.1 hc hab (by
      simp only [Θ, α₄] at h; rwa [Real.sin_arcsin (by linarith [TwoTerminals.p4_low]) (by linarith [TwoTerminals.p4_high])] at h)

end NineCuts
