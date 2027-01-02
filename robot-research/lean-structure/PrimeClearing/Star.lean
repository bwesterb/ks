import PrimeRetraction.Step

/-!
# Descending a whole family at one prime (math-model 110e, section 1, in integers)

A rational vector of level `a` at the prime `p` is written as `w / p ^ a` with `w` integral (up to a factor prime to `p`) and, if `a > 0`, not divisible by `p`.
-/

open PrimeRetraction Matrix

namespace PrimeClearing

/-- All three entries are divisible by `p`. -/
def Dvd (p : ℤ) (x : Z3) : Prop := ∀ i, p ∣ x i

theorem dot_dp (x y : Z3) : dot x y = x ⬝ᵥ y := by rw [dot_sum]; rfl

/-- Divisible cross product, entry by entry. -/
theorem minors {p : ℤ} {x y : Z3} (h : ∀ i, p ∣ cross x y i) (i j : Fin 3) : p ∣ x i * y j - x j * y i := by
  obtain ⟨a, ha⟩ := h 0; obtain ⟨b, hb⟩ := h 1; obtain ⟨c, hc⟩ := h 2
  have ha : x 1 * y 2 - x 2 * y 1 = p * a := ha
  have hb : x 2 * y 0 - x 0 * y 2 = p * b := hb
  have hc : x 0 * y 1 - x 1 * y 0 = p * c := hc
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | (refine ⟨0, ?_⟩; ring1) | (refine ⟨a, ?_⟩; linear_combination (exp := 1) ha) | (refine ⟨b, ?_⟩; linear_combination (exp := 1) hb) | (refine ⟨c, ?_⟩; linear_combination (exp := 1) hc) | (refine ⟨-a, ?_⟩; linear_combination (exp := 1) -ha) | (refine ⟨-b, ?_⟩; linear_combination (exp := 1) -hb) | (refine ⟨-c, ?_⟩; linear_combination (exp := 1) -hc)

theorem triple (x y z : Z3) (k : Fin 3) : cross z (cross x y) k = x k * dot z y - y k * dot z x := by
  fin_cases k <;> simp [cross, dot] <;> ring

/-- **The same isotropic line**: two vectors that are isotropic and perpendicular modulo a prime are parallel modulo it. -/
theorem same_line {p : ℤ} (hp : Prime p) {x y : Z3} (hx : ¬Dvd p x) (xx : p ∣ dot x x) (yy : p ∣ dot y y) (xy : p ∣ dot x y) : ∃ l : ℤ, ∀ i, p ∣ y i - l * x i := by
  refine parallel hp hx ?_
  by_contra no
  -- the cross product is parallel to `x` and to `y`
  have hc : ¬∀ i, p ∣ cross x y i := fun h => no (minors h)
  have key : ∀ z : Z3, (∀ k, p ∣ cross z (cross x y) k) → ∀ i j, p ∣ cross x y i * z j - cross x y j * z i := fun z h i j => by
    have := minors h j i; rwa [show cross x y i * z j - cross x y j * z i = z j * cross x y i - z i * cross x y j by ring]
  obtain ⟨l, hl⟩ := parallel hp hc (key x fun k => by rw [triple]; exact dvd_sub (xy.mul_left _) (xx.mul_left _))
  obtain ⟨m, hm⟩ := parallel hp hc (key y fun k => by rw [triple, dot_comm y x]; exact dvd_sub (yy.mul_left _) (xy.mul_left _))
  refine no fun i j => ?_
  obtain ⟨a, ha⟩ := hl i; obtain ⟨b, hb⟩ := hl j; obtain ⟨c, hc⟩ := hm i; obtain ⟨d, hd⟩ := hm j
  rw [show x i = l * cross x y i + p * a by linarith, show x j = l * cross x y j + p * b by linarith, show y i = m * cross x y i + p * c by linarith, show y j = m * cross x y j + p * d by linarith]
  exact ⟨l * cross x y i * d + a * m * cross x y j + p * a * d - l * cross x y j * c - b * m * cross x y i - p * b * c, by ring⟩

/-- **The third vector** of the frame: with `g`, `h` of `PrimeRetraction.frame` it is `g × h / p`, and its dot products follow from the other two. -/
theorem frame3 {p : ℤ} (hp : Prime p) (p0 : 0 < p) {u : Z3} (uu : p ^ 2 ∣ dot u u) (hu : ¬Dvd p u) :
    ∃ f : Fin 3 → Z3, (∀ i j, dot (f i) (f j) = if i = j then p ^ 2 else 0) ∧ (∀ w ∈ Cell p u, ∀ i, p ^ 2 ∣ dot (f i) w) ∧ ∀ w, p ∣ dot w u → ∀ i, p ∣ dot (f i) w := by
  have pn := hp.ne_zero
  obtain ⟨g, h, hg, hh, gg, h2, gh⟩ := frame hp p0 uu hu
  have dv : ∀ i, p ∣ cross g h i := by
    obtain ⟨⟨l, hl⟩, -⟩ := hg; obtain ⟨⟨m, hm⟩, -⟩ := hh
    choose s hs using hl; choose t ht using hm
    have eg : ∀ i, g i = l * u i + p * s i := fun i => by linarith [hs i]
    have eh : ∀ i, h i = m * u i + p * t i := fun i => by linarith [ht i]
    intro i
    fin_cases i
    · exact ⟨l * (u 1 * t 2 - u 2 * t 1) + m * (s 1 * u 2 - s 2 * u 1) + p * (s 1 * t 2 - s 2 * t 1), by change g 1 * h 2 - g 2 * h 1 = _; rw [eg, eg, eh, eh]; ring⟩
    · exact ⟨l * (u 2 * t 0 - u 0 * t 2) + m * (s 2 * u 0 - s 0 * u 2) + p * (s 2 * t 0 - s 0 * t 2), by change g 2 * h 0 - g 0 * h 2 = _; rw [eg, eg, eh, eh]; ring⟩
    · exact ⟨l * (u 0 * t 1 - u 1 * t 0) + m * (s 0 * u 1 - s 1 * u 0) + p * (s 0 * t 1 - s 1 * t 0), by change g 0 * h 1 - g 1 * h 0 = _; rw [eg, eg, eh, eh]; ring⟩
  choose k hk using dv
  have k0 : g 1 * h 2 - g 2 * h 1 = p * k 0 := hk 0
  have k1 : g 2 * h 0 - g 0 * h 2 = p * k 1 := hk 1
  have k2 : g 0 * h 1 - g 1 * h 0 = p * k 2 := hk 2
  -- the length of `w` from the three dot products
  have len : ∀ w : Z3, dot k w ^ 2 = p ^ 2 * dot w w - dot g w ^ 2 - dot h w ^ 2 := fun w => by
    have e : p * dot k w = (g 1 * h 2 - g 2 * h 1) * w 0 + (g 2 * h 0 - g 0 * h 2) * w 1 + (g 0 * h 1 - g 1 * h 0) * w 2 := by rw [k0, k1, k2]; unfold dot; ring
    have gram : ((g 1 * h 2 - g 2 * h 1) * w 0 + (g 2 * h 0 - g 0 * h 2) * w 1 + (g 0 * h 1 - g 1 * h 0) * w 2) ^ 2 =
        dot g g * dot h h * dot w w - dot g g * dot h w ^ 2 - dot h h * dot g w ^ 2 + 2 * dot g h * dot g w * dot h w - dot g h ^ 2 * dot w w := by unfold dot; ring
    rw [gg, h2, gh, ← e] at gram
    exact mul_left_cancel₀ (pow_ne_zero 2 pn) (by linear_combination gram)
  have kg : dot k g = 0 := mul_left_cancel₀ pn (by unfold dot; linear_combination (-g 0) * k0 - g 1 * k1 - g 2 * k2)
  have kh : dot k h = 0 := mul_left_cancel₀ pn (by unfold dot; linear_combination (-h 0) * k0 - h 1 * k1 - h 2 * k2)
  have kk : dot k k = p ^ 2 := by
    have n : p ^ 2 * dot k k = p ^ 2 * p ^ 2 := by
      have a : dot g g * dot h h - dot g h ^ 2 = (g 1 * h 2 - g 2 * h 1) ^ 2 + (g 2 * h 0 - g 0 * h 2) ^ 2 + (g 0 * h 1 - g 1 * h 0) ^ 2 := by unfold dot; ring
      rw [gg, h2, gh, k0, k1, k2] at a
      unfold dot; linear_combination -a
    exact mul_left_cancel₀ (pow_ne_zero 2 pn) n
  refine ⟨![g, h, k], fun i j => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [gg, h2, kk, gh, kg, kh, dot_comm h g, dot_comm g k, dot_comm h k]
  · have a1 : p ^ 2 ∣ dot g w := integral uu hg hw
    have a2 : p ^ 2 ∣ dot h w := integral uu hh hw
    have a3 : p ^ 2 ∣ dot k w := by
      have : (p ^ 2) ^ 2 ∣ dot k w ^ 2 := by
        rw [len]; refine dvd_sub (dvd_sub ?_ (pow_dvd_pow_of_dvd a1 2)) (pow_dvd_pow_of_dvd a2 2)
        rw [pow_two (p ^ 2)]; exact mul_dvd_mul_left _ (integral uu hw hw)
      exact (Int.pow_dvd_pow_iff two_ne_zero).1 this
    intro i; fin_cases i; exacts [a1, a2, a3]
  · have f : ∀ g ∈ Cell p u, p ∣ dot g w := fun g hg => by
      obtain ⟨⟨l, hl⟩, -⟩ := hg
      obtain ⟨a, ha⟩ := hl 0; obtain ⟨b, hb⟩ := hl 1; obtain ⟨c, hc⟩ := hl 2; obtain ⟨d, hd⟩ := hw
      unfold dot at hd ⊢
      exact ⟨a * w 0 + b * w 1 + c * w 2 + l * d, by linear_combination w 0 * ha + w 1 * hb + w 2 * hc + l * hd⟩
    have a3 : p ∣ dot k w := by
      have : p ^ 2 ∣ dot k w ^ 2 := by
        rw [len]; exact dvd_sub (dvd_sub (dvd_mul_right _ _) (pow_dvd_pow_of_dvd (f g hg) 2)) (pow_dvd_pow_of_dvd (f h hh) 2)
      exact (Int.pow_dvd_pow_iff two_ne_zero).1 this
    intro i; fin_cases i; exacts [f g hg, f h hh, a3]

/-- **One step**: new coordinates for the neighbouring lattice of an isotropic line, as an integral matrix `B` with `B Bᵀ = p²`; the change of coordinates is `B / p`. -/
theorem step {p : ℤ} (hp : Prime p) (p0 : 0 < p) {u : Z3} (uu : p ^ 2 ∣ dot u u) (hu : ¬Dvd p u) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℤ, B * Bᵀ = (p ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧ (∀ w ∈ Cell p u, ∀ i, p ^ 2 ∣ (B *ᵥ w) i) ∧ ∀ w, p ∣ dot w u → ∀ i, p ∣ (B *ᵥ w) i := by
  obtain ⟨f, h1, h2, h3⟩ := frame3 hp p0 uu hu
  have e : ∀ w i, (Matrix.of f *ᵥ w) i = dot (f i) w := fun w i => by rw [dot_sum]; rfl
  refine ⟨Matrix.of f, ?_, fun w hw i => by rw [e]; exact h2 w hw i, fun w hw i => by rw [e]; exact h3 w hw i⟩
  ext i j
  have : (Matrix.of f * (Matrix.of f)ᵀ) i j = dot (f i) (f j) := by rw [dot_sum]; rfl
  rw [this, h1, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem sc (n : ℤ) (i j : Fin 3) : (n • (1 : Matrix (Fin 3) (Fin 3) ℤ)) i j = if i = j then n else 0 := by
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem dot_smul (c d : ℤ) (x y : Z3) : dot (c • x) (d • y) = c * (d * dot x y) := by
  change c * x 0 * (d * y 0) + c * x 1 * (d * y 1) + c * x 2 * (d * y 2) = c * (d * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)); ring

theorem dot_mul (B : Matrix (Fin 3) (Fin 3) ℤ) {n : ℤ} (n0 : n ≠ 0) (h : B * Bᵀ = n • (1 : Matrix (Fin 3) (Fin 3) ℤ)) : (Bᵀ * B = n • (1 : Matrix (Fin 3) (Fin 3) ℤ)) ∧ ∀ x y : Z3, dot (B *ᵥ x) (B *ᵥ y) = n * dot x y := by
  have e : Bᵀ * B = n • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    let f := Int.castRingHom ℚ
    have hf : Function.Injective f := Int.cast_injective
    have q0 : (n : ℚ) ≠ 0 := Int.cast_ne_zero.2 n0
    have h1 : (B.map f) * ((n : ℚ)⁻¹ • (B.map f)ᵀ) = 1 := by
      have := congrArg (fun M => M.map f) h
      simp only [Matrix.map_mul] at this
      rw [Matrix.mul_smul, ← Matrix.transpose_map, this]
      ext i j; rw [Matrix.smul_apply, Matrix.map_apply, sc, Matrix.one_apply]; split_ifs <;> simp [f, q0]
    have h2 := mul_eq_one_comm.1 h1
    have h3 : (Bᵀ * B).map f = (n • (1 : Matrix (Fin 3) (Fin 3) ℤ)).map f := by
      rw [Matrix.map_mul, Matrix.transpose_map]
      rw [Matrix.smul_mul] at h2
      have := congrArg (fun M => (n : ℚ) • M) h2
      simp only [smul_smul, mul_inv_cancel₀ q0, one_smul] at this
      rw [this]; ext i j; rw [Matrix.map_apply, sc]; by_cases ij : i = j <;> simp [ij, f]
    ext i j; exact hf (congrFun (congrFun h3 i) j)
  refine ⟨e, fun x y => ?_⟩
  have en : ∀ i j, B 0 i * B 0 j + B 1 i * B 1 j + B 2 i * B 2 j = if i = j then n else 0 := fun i j => by
    rw [← sc, ← e, Matrix.mul_apply, Fin.sum_univ_three]; rfl
  have mv : ∀ (x : Z3) i, (B *ᵥ x) i = B i 0 * x 0 + B i 1 * x 1 + B i 2 * x 2 := fun x i => by change B i ⬝ᵥ x = _; rw [← dot_dp]; rfl
  have a00 := en 0 0; have a01 := en 0 1; have a02 := en 0 2; have a11 := en 1 1; have a12 := en 1 2; have a22 := en 2 2
  simp only [if_true, show ¬(0 : Fin 3) = 1 by decide, show ¬(0 : Fin 3) = 2 by decide, show ¬(1 : Fin 3) = 2 by decide, if_false] at a00 a01 a02 a11 a12 a22
  unfold dot; rw [mv, mv, mv, mv, mv, mv]
  linear_combination x 0 * y 0 * a00 + (x 0 * y 1 + x 1 * y 0) * a01 + (x 0 * y 2 + x 2 * y 0) * a02 + x 1 * y 1 * a11 + (x 1 * y 2 + x 2 * y 1) * a12 + x 2 * y 2 * a22

/-- **Descending along one vector** `w o` of largest level: every vector whose dot product with `w o / p ^ a o` is integral at `p` comes to level zero together with it. -/
theorem star {p : ℤ} (hp : Prime p) (p0 : 0 < p) {ι : Type} (o : ι) : ∀ (n : ℕ) (w : ι → Z3) (a : ι → ℕ), a o = n → (∀ i, a i ≤ n) → (∀ i, 0 < a i → ¬Dvd p (w i)) →
    (∀ i, p ^ (2 * a i) ∣ dot (w i) (w i)) → (∀ i, p ^ (a i + n) ∣ dot (w i) (w o)) →
    ∃ (C : Matrix (Fin 3) (Fin 3) ℤ) (m : ℕ), C * Cᵀ = (p ^ (2 * m)) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧ ∀ i k, p ^ (m + a i) ∣ (C *ᵥ w i) k := by
  have pn := hp.ne_zero
  intro n
  induction n with
  | zero =>
    intro w a _ h _ _ _
    exact ⟨1, 0, by simp, fun i k => by rw [Nat.le_zero.1 (h i)]; simp⟩
  | succ n ih =>
    intro w a ao top prim self cross
    obtain ⟨B, BB, inCell, flat⟩ := step hp p0 (u := w o) ((pow_dvd_pow p (by omega)).trans (self o)) (prim o (by omega))
    obtain ⟨BT, bd⟩ := dot_mul B (pow_ne_zero 2 pn) BB
    -- vectors of positive level lie in the cell
    have cell : ∀ i, 0 < a i → w i ∈ Cell p (w o) := fun i hi => by
      have h1 : p ∣ dot (w i) (w i) := (dvd_pow_self p (by omega)).trans (self i)
      have h2 : p ∣ dot (w o) (w o) := (dvd_pow_self p (by omega)).trans (self o)
      have h3 : p ∣ dot (w o) (w i) := by rw [dot_comm]; exact (dvd_pow_self p (by omega)).trans (cross i)
      exact ⟨same_line hp (prim o (by omega)) h2 h1 h3, (pow_dvd_pow p (by omega)).trans (cross i)⟩
    have new : ∀ i, ∃ z : Z3, B *ᵥ w i = (p ^ (if 0 < a i then 2 else 1)) • z := fun i => by
      split_ifs with h
      · choose z hz using inCell (w i) (cell i h); exact ⟨z, by ext k; rw [hz k]; rfl⟩
      · choose z hz using flat (w i) ((dvd_pow_self p (by omega)).trans (cross i)); exact ⟨z, by ext k; rw [hz k, pow_one]; rfl⟩
    choose z hz using new
    have dz : ∀ i j, p ^ (if 0 < a i then 2 else 1) * (p ^ (if 0 < a j then 2 else 1) * dot (z i) (z j)) = p ^ 2 * dot (w i) (w j) := fun i j => by
      rw [← bd, hz, hz, dot_smul]
    have oo : 0 < a o := by omega
    have three : (∀ i, 0 < a i - 1 → ¬Dvd p (z i)) ∧ (∀ i, p ^ (2 * (a i - 1)) ∣ dot (z i) (z i)) ∧ ∀ i, p ^ (a i - 1 + n) ∣ dot (z i) (z o) := by
      refine ⟨fun i hi d => ?_, fun i => ?_, fun i => ?_⟩
      · -- still primitive
        have hi : 0 < a i := by omega
        have e := hz i; rw [if_pos hi] at e
        refine prim i hi fun k => ?_
        choose s hs using d
        have hs' : z i = p • s := by ext k; exact hs k
        have t := congrArg (fun v => Bᵀ *ᵥ v) e
        simp only [Matrix.mulVec_mulVec, BT, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hs'] at t
        have t := congrFun t k
        simp only [Pi.smul_apply, smul_eq_mul] at t
        exact ⟨_, mul_left_cancel₀ (pow_ne_zero 2 pn) t⟩
      · have e := dz i i
        have s := self i
        by_cases hi : 0 < a i
        · rw [if_pos hi] at e
          have e' : p ^ 2 * dot (z i) (z i) = dot (w i) (w i) := mul_left_cancel₀ (pow_ne_zero 2 pn) e
          rw [← e', show 2 * a i = 2 + 2 * (a i - 1) by omega, pow_add] at s
          exact (mul_dvd_mul_iff_left (pow_ne_zero 2 pn)).1 s
        · simp [show a i = 0 by omega]
      · have e := dz i o
        have s := cross i
        rw [if_pos oo] at e
        by_cases hi : 0 < a i
        · rw [if_pos hi] at e
          have e' : p ^ 2 * dot (z i) (z o) = dot (w i) (w o) := mul_left_cancel₀ (pow_ne_zero 2 pn) e
          rw [← e', show a i + (n + 1) = 2 + (a i - 1 + n) by omega, pow_add] at s
          exact (mul_dvd_mul_iff_left (pow_ne_zero 2 pn)).1 s
        · rw [if_neg hi, pow_one] at e
          have e' : p * dot (z i) (z o) = dot (w i) (w o) := mul_left_cancel₀ (pow_ne_zero 2 pn) (by linear_combination e)
          rw [← e', show a i + (n + 1) = 1 + (a i - 1 + n) by omega, pow_add, pow_one] at s
          exact (mul_dvd_mul_iff_left pn).1 s
    obtain ⟨C, m, CC, hC⟩ := ih z (fun i => a i - 1) (by simp [ao]) (fun i => by have := top i; omega) three.1 three.2.1 three.2.2
    refine ⟨C * B, m + 1, ?_, fun i k => ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, BB, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, CC, smul_smul]; congr 1 <;> ring
    · rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      obtain ⟨c, hc⟩ := hC i k
      rw [hc, ← mul_assoc, ← pow_add]
      refine (pow_dvd_pow p ?_).mul_right c
      split_ifs <;> omega

end PrimeClearing
