import FourTests.Nudge

/-! Section 6: both examples. -/

open Matrix

namespace FourTests

theorem exists_notMem {n : ℕ} {J : Finset (Fin (n + 1))} (h : J.card ≤ n) : ∃ k, k ∉ J := by
  by_contra hn; push Not at hn
  have : J = Finset.univ := Finset.eq_univ_iff_forall.2 hn
  rw [this, Finset.card_univ, Fintype.card_fin] at h; omega

/-- The direction of the small rotation when test `k` is left out. -/
noncomputable def dir (r : ℝ) (k : Fin 4) : Fin 3 → ℝ := (![![0, 2 * r, -1], ![0, -(2 * r), -1], ![-(2 * r), 0, 1], ![2 * r, 0, 1]] : Fin 4 → Fin 3 → ℝ) k

theorem square_dir {t m e : ℝ} (hm : 0 < m) (he : 0 < e) (k j : Fin 4) (h : j ≠ k) :
    (square t m e j).t ≤ (square t m e j).x (square t m e j).label ∧ 0 < cr (square t m e j).label (square t m e j).x ⬝ᵥ dir (m / e) k := by
  have : e * (2 * (m / e)) = 2 * m := by field_simp
  fin_cases k <;> fin_cases j <;> simp at h <;> simp [square, cr, dir, dotProduct, Fin.sum_univ_three, this] <;> linarith

theorem fourNeeded : FourNeeded := by
  intro t h1 h2
  have ht : 0 < t := c_pos.trans_le h1
  have hp : 0 < (1 - t ^ 2) / 2 := by nlinarith
  set h := √((1 - t ^ 2) / 2) with hh
  have h0 : 0 < h := Real.sqrt_pos.2 hp
  have hsq : h ^ 2 = (1 - t ^ 2) / 2 := Real.sq_sqrt hp.le
  have hle : h ≤ t := by
    apply le_of_sq_le_sq _ ht.le
    have := pow_le_pow_left₀ c_pos.le h1 2; rw [c_sq] at this; linarith
  refine ⟨fun j => ⟨?_, ?_, ?_⟩, fun J hJ => ?_, ?_⟩
  · fin_cases j <;> simp [square, dotProduct, Fin.sum_univ_three] <;> nlinarith
  · fin_cases j <;> simpa [square] using h1
  · fin_cases j <;> simpa [square] using h2
  · obtain ⟨k, hk⟩ := exists_notMem hJ
    obtain ⟨R, hR, hp⟩ := nudge (T := fun j : J => square t h h j) (dir (h / h) k) (fun j => .inr (square_dir h0 h0 k j (fun e => hk (e ▸ j.2))))
    exact ⟨R, hR, fun j hj => hp ⟨j, hj⟩⟩
  · apply certificate_excludes (p := fun _ => 1 / 4)
    refine (certificate_iff _ _).2 ⟨fun _ => by norm_num, by simp, fun R hR => ?_⟩
    obtain ⟨q, hq, rfl⟩ := exists_quat hR
    unfold len at hq
    simp only [Fin.sum_univ_four]
    simp [square, Test.score, rot, dotProduct, Fin.sum_univ_three]
    have hq3 : q 3 ^ 2 = 1 - q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 := by linarith
    have k : 2 * h * (q 0 * q 1) ≤ t * (q 0 ^ 2 + q 1 ^ 2) := by
      nlinarith [mul_nonneg h0.le (sq_nonneg (q 0 - q 1)), mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ q 0 ^ 2 + q 1 ^ 2)]
    rw [hq3]
    nlinarith [mul_nonneg ht.le (sq_nonneg (q 2))]

theorem half_turn : (!![0, 1, 0; 1, 0, 0; 0, 0, -1] : M3) ∈ SO3 := by
  have := rot_div (q := ![1, 1, 0, 0]) (fun e => by simpa using congrFun e 0)
  convert this using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot, len] <;> norm_num

theorem belowFails : BelowFails := by
  intro t h0 h1
  have t2 : t ^ 2 < 1 / 2 := by have := pow_lt_pow_left₀ h1 h0.le two_ne_zero; rwa [c_sq] at this
  -- the parameter `d` is `√2 δ` of the text
  obtain ⟨d, hd, ed⟩ : ∃ d : ℝ, 0 < d ∧ 3 * d ^ 2 + 2 * t * d + 2 * t ^ 2 = 1 := by
    have hs : 0 ≤ 3 - 5 * t ^ 2 := by linarith
    refine ⟨(√(3 - 5 * t ^ 2) - t) / 3, ?_, ?_⟩
    · have : t < √(3 - 5 * t ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
      linarith
    · have := Real.sq_sqrt hs; nlinarith
  have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have s1 : 1 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  have he : 0 < √2 * d := by positivity
  have ee : √2 * d * (√2 * d) = 2 * d ^ 2 := by linear_combination d ^ 2 * s2
  have t1 : t < 1 := h1.trans c_lt_one
  refine ⟨t + d, √2 * d, fun j => ⟨?_, ?_⟩, ?_, fun J hJ => ?_, ?_⟩
  · fin_cases j <;> simp [house, dotProduct, Fin.sum_univ_three] <;> nlinarith
  · fin_cases j <;> simp [house]
  · -- the average: three quarters or so of the identity, the rest the half turn
    refine ⟨((3 + t) / 4) • (1 : M3) + ((1 - t) / 4) • !![0, 1, 0; 1, 0, 0; 0, 0, -1],
      convex_convexHull ℝ _ (subset_convexHull ℝ _ one_mem) (subset_convexHull ℝ _ half_turn) (by linarith) (by linarith) (by ring), fun j => ?_⟩
    have := mul_pos hd (sub_pos.2 t1)
    fin_cases j <;> simp [house, Test.score, dotProduct, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · obtain ⟨k, hk⟩ := exists_notMem hJ
    rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
    · obtain ⟨R, hR, hp⟩ := nudge (T := fun j : J => house t (t + d) (√2 * d) j) (dir ((t + d) / (√2 * d)) k) (fun j => by
        obtain ⟨j, hj⟩ := j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · right
          have e : house t (t + d) (√2 * d) j.castSucc = square t (t + d) (√2 * d) j := by fin_cases j <;> rfl
          simp only [e]
          exact square_dir (by linarith) he k j (fun e => hk (e ▸ hj))
        · left; show t < 1; exact t1)
      exact ⟨R, hR, fun j hj => hp ⟨j, hj⟩⟩
    · refine ⟨_, half_turn, fun j hj => ?_⟩
      have : j ≠ Fin.last 4 := fun e => hk (e ▸ hj)
      fin_cases j <;> first | exact absurd rfl this | (simp [house, Test.score, dotProduct, Fin.sum_univ_three]; linarith)
  · rintro ⟨R, hR, hp⟩
    have p0 := hp 0; have p1 := hp 1; have p2 := hp 2; have p3 := hp 3; have p4 := hp 4
    have O : R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 := by
      have := congrFun (congrFun (transpose_mem hR).1 2) 2
      simp [Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
    simp [house, Test.score, dotProduct, Fin.sum_univ_three] at p0 p1 p2 p3 p4
    have W1 : R 0 0 + R 1 1 + (R 0 1 + R 1 0) ≤ 2 ∧ R 0 1 + R 1 0 ≤ 1 - R 2 2 := by
      obtain ⟨q, hq, rfl⟩ := exists_quat hR
      unfold len at hq
      constructor <;> simp [rot] <;> nlinarith [sq_nonneg (q 0 - q 1), sq_nonneg (q 0 + q 1), sq_nonneg (q 2)]
    generalize R 2 2 = a at *
    have k0 : (√2 * d) * |R 2 0| < t * R 0 0 + (t + d) * R 1 0 - t := by
      rcases abs_cases (R 2 0) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
    have k1 : (√2 * d) * |R 2 1| < (t + d) * R 0 1 + t * R 1 1 - t := by
      rcases abs_cases (R 2 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
    have a1 : a ≤ 1 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
    have big : 1 - a ≤ |R 2 0| + |R 2 1| := by
      apply le_of_sq_le_sq _ (by positivity)
      have : (|R 2 0| + |R 2 1|) ^ 2 = R 2 0 ^ 2 + R 2 1 ^ 2 + 2 * (|R 2 0| * |R 2 1|) := by rw [add_sq, sq_abs, sq_abs]; ring
      have : 0 ≤ |R 2 0| * |R 2 1| := by positivity
      nlinarith
    have k2 : d * (1 - a) ≤ (√2 * d) * (|R 2 0| + |R 2 1|) := by
      have : d ≤ √2 * d := by nlinarith
      exact mul_le_mul this big (by linarith) he.le
    obtain ⟨w1, w2⟩ := W1
    have k3 := mul_le_mul_of_nonneg_left w1 h0.le
    have k4 := mul_le_mul_of_nonneg_left w2 hd.le
    linarith

end FourTests
