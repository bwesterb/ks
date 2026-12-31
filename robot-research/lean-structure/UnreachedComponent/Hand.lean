import Mathlib

/-!
# Section 4: the three sign contradictions

Vectors are given by three coordinates in the orthonormal frame `F`.  The letters are those of the text.  `up a b` of the text's table: `a`, `b` are at a right angle.
Repeated blockers are allowed: only positive products between the blockers are used.
-/

namespace UnreachedComponent.Hand

/-- The inner product. -/
def dt (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
/-- The cross product. -/
def crs (u v : Fin 3 → ℝ) : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem ext3 {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i; fin_cases i <;> assumption

/-- A vector at a right angle to two vectors that are not parallel is a multiple of their cross product. -/
theorem next {p q p' q' r : Fin 3 → ℝ} {s t : ℝ} (hp : p = s • p') (hq : q = t • q') (h : crs p q ≠ 0) (h1 : dt r p = 0) (h2 : dt r q = 0) (h0 : r ≠ 0) :
    ∃ m : ℝ, m ≠ 0 ∧ r = m • crs p' q' := by
  subst hp hq
  have st : s ≠ 0 ∧ t ≠ 0 := by
    constructor <;> rintro rfl <;> exact h (by apply ext3 <;> simp [crs])
  simp only [dt, Pi.smul_apply, smul_eq_mul] at h1 h2
  have k1 : r 0 * p' 0 + r 1 * p' 1 + r 2 * p' 2 = 0 := (mul_eq_zero.1 (show s * _ = 0 by linear_combination h1)).resolve_left st.1
  have k2 : r 0 * q' 0 + r 1 * q' 1 + r 2 * q' 2 = 0 := (mul_eq_zero.1 (show t * _ = 0 by linear_combination h2)).resolve_left st.2
  have hc : crs p' q' ≠ 0 := fun e => h (by
    have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
    simp [crs] at e0 e1 e2
    apply ext3 <;> simp [crs]
    · linear_combination s * t * e0
    · linear_combination s * t * e1
    · linear_combination s * t * e2)
  set x := p' 1 * q' 2 - p' 2 * q' 1 with hx
  set y := p' 2 * q' 0 - p' 0 * q' 2 with hy
  set z := p' 0 * q' 1 - p' 1 * q' 0 with hz
  have N : 0 < x ^ 2 + y ^ 2 + z ^ 2 := by
    by_contra hn
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz0 : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact hc (by apply ext3 <;> simp [crs, ← hx, ← hy, ← hz, hx0, hy0, hz0])
  -- `r × (p' × q') = 0`
  have c0 : r 1 * z = r 2 * y := by rw [hz, hy]; linear_combination p' 0 * k2 - q' 0 * k1
  have c1 : r 2 * x = r 0 * z := by rw [hz, hx]; linear_combination p' 1 * k2 - q' 1 * k1
  have c2 : r 0 * y = r 1 * x := by rw [hx, hy]; linear_combination p' 2 * k2 - q' 2 * k1
  have e : r = ((r 0 * x + r 1 * y + r 2 * z) / (x ^ 2 + y ^ 2 + z ^ 2)) • crs p' q' := by
    apply ext3 <;> simp only [Pi.smul_apply, smul_eq_mul, crs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hx, ← hy, ← hz] <;> field_simp
    · linear_combination y * c2 - z * c1
    · linear_combination z * c0 - x * c2
    · linear_combination x * c1 - y * c0
  refine ⟨_, fun k => h0 ?_, e⟩
  rw [e, k, zero_smul]

/-- In a plane: two vectors at a right angle to the same one are parallel. -/
theorem par {a b u v u' v' : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : u * a + v * b = 0) (h2 : u' * a + v' * b = 0) : u * v' = v * u' := by
  rcases h with h | h
  · exact mul_left_cancel₀ h (by linear_combination v' * h1 - v * h2)
  · exact mul_left_cancel₀ h (by linear_combination u * h2 - u' * h1)

theorem ne_of {u : Fin 3 → ℝ} (h : u ≠ 0) (i j k : Fin 3) (hk : u k = 0) (hi : ∀ l, l = i ∨ l = j ∨ l = k) : u i ≠ 0 ∨ u j ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (funext fun l => by rcases hi l with rfl | rfl | rfl <;> simp_all)

/-- **Twelve vertices.**  Axes `g`, `j`, `l`; `G`, `Bj`, `Bl` the blockers of the axes `g`, `j`, `l`; `K` that of the pair `b k`. -/
theorem twelve {b d e k G Bj Bl K : Fin 3 → ℝ} (b0 : b ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0) (k0 : k ≠ 0)
    -- right angles with the axes: b g, e j, d l
    (bg : b 0 = 0) (ej : e 1 = 0) (dl : d 2 = 0) (Gg : G 0 = 0) (Bjj : Bj 1 = 0) (Bll : Bl 2 = 0)
    (dk : dt d k = 0) (ek : dt e k = 0) (bk : dt b k = 0)
    (Be : dt e Bj = 0) (Bd : dt d Bl = 0) (Kb : dt b K = 0) (Kk : dt k K = 0)
    (p1 : 0 < dt Bj Bl) (p2 : 0 < dt G Bj) (p3 : 0 < dt G Bl) (p4 : 0 < dt K G) (p5 : 0 < dt K Bj) : False := by
  have hb := ne_of b0 1 2 0 bg (by decide)
  have he := ne_of e0 0 2 1 ej (by decide)
  have hd := ne_of d0 0 1 2 dl (by decide)
  simp only [dt, bg, ej, dl, Gg, Bjj, Bll, zero_mul, mul_zero, zero_add, add_zero] at *
  have q1 : Bj 0 * k 2 = Bj 2 * k 0 := par he (by linear_combination Be) (by linear_combination ek)
  have q2 : Bl 0 * k 1 = Bl 1 * k 0 := par hd (by linear_combination Bd) (by linear_combination dk)
  have q3 : K 1 * k 2 = K 2 * k 1 := par hb (by linear_combination Kb) (by linear_combination bk)
  have n1 : Bj 0 ≠ 0 := fun h => by simp [h] at p1
  have n2 : Bj 2 ≠ 0 := fun h => by simp [h] at p2
  have n3 : Bl 0 ≠ 0 := fun h => by simp [h] at p1
  have n4 : Bl 1 ≠ 0 := fun h => by simp [h] at p3
  have n5 : k 0 ≠ 0 := fun h => by
    rw [h, mul_zero] at q1 q2
    exact k0 (ext3 h ((mul_eq_zero.1 q2).resolve_left n3) ((mul_eq_zero.1 q1).resolve_left n1))
  obtain ⟨s, hs⟩ : ∃ s, Bj 0 = s * k 0 := ⟨Bj 0 / k 0, by field_simp⟩
  obtain ⟨t, ht⟩ : ∃ t, Bl 0 = t * k 0 := ⟨Bl 0 / k 0, by field_simp⟩
  have hs' : Bj 2 = s * k 2 := mul_right_cancel₀ n5 (by linear_combination -q1 + k 2 * hs)
  have ht' : Bl 1 = t * k 1 := mul_right_cancel₀ n5 (by linear_combination -q2 + k 1 * ht)
  have n6 : k 2 ≠ 0 := fun h => n2 (by rw [hs', h, mul_zero])
  have n7 : k 1 ≠ 0 := fun h => n4 (by rw [ht', h, mul_zero])
  obtain ⟨r, hr⟩ : ∃ r, K 2 = r * k 2 := ⟨K 2 / k 2, by field_simp⟩
  have hr' : K 1 = r * k 1 := mul_right_cancel₀ n6 (by linear_combination q3 + k 1 * hr)
  rw [hs, ht] at p1
  rw [hs'] at p2; rw [ht'] at p3; rw [hr, hr'] at p4 Kk; rw [hs, hs', hr] at p5
  have st : 0 < s * t := by
    have : 0 < s * t * (k 0) ^ 2 := by linarith
    exact pos_of_mul_pos_left this (sq_nonneg _)
  -- `s (G · k) > 0`
  have a1 : 0 < s * (G 2 * k 2) := by linarith
  have a2 : 0 < s * (G 1 * k 1) := by
    have h1 : 0 < (s * t) * (G 1 * (t * k 1)) := mul_pos st p3
    have h2 : 0 < t ^ 2 * (s * (G 1 * k 1)) := by linarith
    exact pos_of_mul_pos_right h2 (sq_nonneg _)
  have a3 : 0 < r * s := by
    have h1 : 0 < (r * k 1 * G 1 + r * k 2 * G 2) * (s * (G 2 * k 2) + s * (G 1 * k 1)) := mul_pos p4 (by linarith)
    have h2 : 0 < (r * s) * (G 1 * k 1 + G 2 * k 2) ^ 2 := by linarith
    exact pos_of_mul_pos_left h2 (sq_nonneg _)
  have : 0 < (r * s) * (k 1) ^ 2 := mul_pos a3 (by positivity)
  have key : K 0 * (s * k 0) + r * k 2 * (s * k 2) = -((r * s) * (k 1) ^ 2) := by linear_combination s * Kk
  linarith

theorem eleven_signs {a d k n0 n1 n2 n3 : ℝ} (p01 : 0 < n0 * n1 * ((k * (1 + d ^ 2) - a * d) * ((1 + a ^ 2) * d - a * k) ^ 2))
    (p02 : 0 < n0 * n2 * (a * d ^ 2 * (1 + a * d * k) * ((1 + a ^ 2) * d - a * k))) (p03 : 0 < n0 * n3 * (d * k ^ 2 * (1 + a * d * k) ^ 2))
    (p12 : 0 < n1 * n2 * (a ^ 2 * (1 + a * d * k))) (p13 : 0 < n1 * n3 * (-(k * ((1 + a ^ 2) * d - a * k)))) : False := by
  set U := 1 + a * d * k with hU
  set W := (1 + a ^ 2) * d - a * k with hW
  set Q := k * (1 + d ^ 2) - a * d with hQ
  have t1 : 0 < a * W * Q := by
    have h := mul_pos (mul_pos p01 p02) p12
    have h' : 0 < (n0 * n1 * n2 * a * d * U * W) ^ 2 * (a * W * Q) := by linarith
    exact pos_of_mul_pos_right h' (sq_nonneg _)
  have t2 : 0 < -(d * k * W * Q) := by
    have h := mul_pos (mul_pos p01 p03) p13
    have h' : 0 < (n0 * n1 * n3 * k * U * W) ^ 2 * (-(d * k * W * Q)) := by linarith
    exact pos_of_mul_pos_right h' (sq_nonneg _)
  have neg : a * d * k < 0 := by
    have h := mul_pos t1 t2
    have h' : 0 < (W * Q) ^ 2 * (-(a * d * k)) := by linarith
    have := pos_of_mul_pos_right h' (sq_nonneg _); linarith
  have dW : 0 < d * W := by 
    have e : d * W = d ^ 2 + (a * d) ^ 2 + -(a * d * k) := by rw [hW]; ring
    rw [e]; have := sq_nonneg d; have := sq_nonneg (a * d); linarith
  have kQ : 0 < k * Q := by 
    have e : k * Q = k ^ 2 + (k * d) ^ 2 + -(a * d * k) := by rw [hQ]; ring
    rw [e]; have := sq_nonneg k; have := sq_nonneg (k * d); linarith
  have h := mul_pos (mul_pos t1 dW) kQ
  have h' : 0 < (W * Q) ^ 2 * (a * d * k) := by linarith
  have := pos_of_mul_pos_right h' (sq_nonneg _)
  linarith

/-- **Eleven vertices.**  Axes `c`, `g`, `h` (coordinates 0, 1, 2); `V₀`, `V₁`, `V₂`, `V₃` the blockers of the pairs `b f`, `a i`, `d j`, `e k`; `f` is called `P`. -/
theorem eleven {A D K I E J B P V₀ V₁ V₂ V₃ : Fin 3 → ℝ} (I0 : I ≠ 0) (E0 : E ≠ 0) (J0 : J ≠ 0) (B0 : B ≠ 0) (P0 : P ≠ 0)
    (ah : A 2 = 0) (dg : D 1 = 0) (ck : K 0 = 0) (A1 : A 1 ≠ 0) (D0 : D 0 ≠ 0) (K2 : K 2 ≠ 0)
    (nAD : crs A D ≠ 0) (nAK : crs A K ≠ 0) (nDE : crs D E ≠ 0) (nIK : crs I K ≠ 0) (nBJ : crs B J ≠ 0)
    (nBP : crs B P ≠ 0) (nAI : crs A I ≠ 0) (nDJ : crs D J ≠ 0) (nEK : crs E K ≠ 0)
    (ai : dt I A = 0) (di : dt I D = 0) (ae : dt E A = 0) (ek : dt E K = 0) (dj : dt J D = 0) (ej : dt J E = 0) (bi : dt B I = 0) (bk : dt B K = 0) (bf : dt P B = 0) (fj : dt P J = 0)
    (v0 : dt V₀ B = 0 ∧ dt V₀ P = 0) (v1 : dt V₁ A = 0 ∧ dt V₁ I = 0) (v2 : dt V₂ D = 0 ∧ dt V₂ J = 0) (v3 : dt V₃ E = 0 ∧ dt V₃ K = 0)
    (p01 : 0 < dt V₀ V₁) (p02 : 0 < dt V₀ V₂) (p03 : 0 < dt V₀ V₃) (p12 : 0 < dt V₁ V₂) (p13 : 0 < dt V₁ V₃) : False := by
  have ne : ∀ {u v : Fin 3 → ℝ}, 0 < dt u v → u ≠ 0 ∧ v ≠ 0 := fun h => ⟨by rintro rfl; simp [dt] at h, by rintro rfl; simp [dt] at h⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, A = A 1 • ![a, 1, 0] := ⟨A 0 / A 1, by apply ext3 <;> simp [ah]; field_simp⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, D = D 0 • ![1, 0, d] := ⟨D 2 / D 0, by apply ext3 <;> simp [dg]; field_simp⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, K = K 2 • ![0, k, 1] := ⟨K 1 / K 2, by apply ext3 <;> simp [ck]; field_simp⟩
  obtain ⟨i, -, hI⟩ := next ha hd nAD ai di I0
  obtain ⟨e, -, hE⟩ := next ha hk nAK ae ek E0
  obtain ⟨j, -, hJ⟩ := next hd hE nDE dj ej J0
  obtain ⟨b, -, hB⟩ := next hI hk nIK bi bk B0
  obtain ⟨p, -, hP⟩ := next hB hJ nBJ bf fj P0
  obtain ⟨n0, -, h0⟩ := next hB hP nBP v0.1 v0.2 (ne p01).1
  obtain ⟨n1, -, h1⟩ := next ha hI nAI v1.1 v1.2 (ne p01).2
  obtain ⟨n2, -, h2⟩ := next hd hJ nDJ v2.1 v2.2 (ne p02).2
  obtain ⟨n3, -, h3⟩ := next hE hk nEK v3.1 v3.2 (ne p03).2
  -- the five direct products
  have e01 : dt V₀ V₁ = n0 * n1 * ((k * (1 + d ^ 2) - a * d) * ((1 + a ^ 2) * d - a * k) ^ 2) := by
    rw [h0, h1]; simp [dt, crs]; ring
  have e02 : dt V₀ V₂ = n0 * n2 * (a * d ^ 2 * (1 + a * d * k) * ((1 + a ^ 2) * d - a * k)) := by
    rw [h0, h2]; simp [dt, crs]; ring
  have e03 : dt V₀ V₃ = n0 * n3 * (d * k ^ 2 * (1 + a * d * k) ^ 2) := by
    rw [h0, h3]; simp [dt, crs]; ring
  have e12 : dt V₁ V₂ = n1 * n2 * (a ^ 2 * (1 + a * d * k)) := by
    rw [h1, h2]; simp [dt, crs]; ring
  have e13 : dt V₁ V₃ = n1 * n3 * (-(k * ((1 + a ^ 2) * d - a * k))) := by
    rw [h1, h3]; simp [dt, crs]; ring
  rw [e01] at p01; rw [e02] at p02; rw [e03] at p03; rw [e12] at p12; rw [e13] at p13
  exact eleven_signs p01 p02 p03 p12 p13

theorem ten_signs {p1 p2 q0 q2 r0 t w r c j g : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (hq0 : 0 < q0) (hq2 : 0 < q2) (hr0 : 0 < r0) (tpos : 0 < t)
    (c3 : 0 < c * (r0 * t * w ^ 2)) (c1 : 0 < c * (w * p2 - p1)) (j3 : 0 < j * (r0 * r ^ 2 * w * t ^ 3)) (j2 : 0 < j * (r * t ^ 2 * q0 - (t ^ 2 + (1 - r * w * t) ^ 2) * q2))
    (j1 : 0 < j * (r * t * (r * w * t - 1) * p1 - (t ^ 2 + (1 - r * w * t) ^ 2) * p2)) (g3 : 0 < g * (r0 * (r + t * ((r ^ 2 + 1) * w))))
    (cj : 0 < c * (t * (1 + w ^ 2)) * (j * (r * t ^ 2)) - c * (j * (r * t * (r * w * t - 1))) + c * w * (j * (-t ^ 2 - (1 - r * w * t) ^ 2)))
    (cg : 0 < c * (t * (1 + w ^ 2)) * (g * r) - c * (g * ((r ^ 2 + 1) * w)) + c * w * (g * r ^ 2)) : False := by
  have cpos : 0 < c := by
    have : 0 < c * (r0 * t * w ^ 2) := by linarith
    exact pos_of_mul_pos_left this (by positivity)
  have w1 : p1 < w * p2 := by
    have : 0 < c * (w * p2 - p1) := by linarith
    have := pos_of_mul_pos_right this cpos.le; linarith
  have wpos : 0 < w := by
    have : 0 < w * p2 := by linarith
    exact pos_of_mul_pos_left this hp2.le
  have jpos : 0 < j := by
    have : 0 < j * (r0 * r ^ 2 * w * t ^ 3) := by linarith
    exact pos_of_mul_pos_left this (by positivity)
  set L := r * w * t with hL
  have rpos : 0 < r := by
    have : 0 < j * (r * t ^ 2 * q0 - (t ^ 2 + (1 - L) ^ 2) * q2) := by linarith
    have h1 := pos_of_mul_pos_right this jpos.le
    have h2 : 0 < (t ^ 2 + (1 - L) ^ 2) * q2 := by positivity
    have : 0 < r * (t ^ 2 * q0) := by linarith
    exact pos_of_mul_pos_left this (by positivity)
  have big : 1 + t ^ 2 < L := by
    have : 0 < j * (r * t * (L - 1) * p1 - (t ^ 2 + (1 - L) ^ 2) * p2) := by linarith
    have h1 := pos_of_mul_pos_right this jpos.le
    -- times `w`, and `w p2 > p1`
    have h2 : 0 < w * (r * t * (L - 1) * p1 - (t ^ 2 + (1 - L) ^ 2) * p2) := mul_pos wpos h1
    have h3 : 0 < (t ^ 2 + (1 - L) ^ 2) * (w * p2 - p1) := mul_pos (by positivity) (by linarith)
    have h4 : 0 < p1 * (L * (L - 1) - (t ^ 2 + (1 - L) ^ 2)) := by
      have e : w * (r * t * (L - 1) * p1) = p1 * (L * (L - 1)) := by rw [hL]; ring
      linarith
    have := pos_of_mul_pos_right h4 hp1.le
    have e : L * (L - 1) - (t ^ 2 + (1 - L) ^ 2) = L - 1 - t ^ 2 := by ring
    linarith
  have gpos : 0 < g := by
    have : 0 < g * (r0 * (r + t * ((r ^ 2 + 1) * w))) := by linarith
    exact pos_of_mul_pos_left this (by positivity)
  have h1 : 0 < c * j * (1 + t ^ 2 - L) * (c * (t * (1 + w ^ 2)) * (g * r) - c * (g * ((r ^ 2 + 1) * w)) + c * w * (g * r ^ 2)) := by
    have e : c * j * (1 + t ^ 2 - L) * (c * (t * (1 + w ^ 2)) * (g * r) - c * (g * ((r ^ 2 + 1) * w)) + c * w * (g * r ^ 2))
        = c * g * (c * (t * (1 + w ^ 2)) * (j * (r * t ^ 2)) - c * (j * (r * t * (L - 1))) + c * w * (j * (-t ^ 2 - (1 - L) ^ 2))) := by rw [hL]; ring
    rw [e]
    exact mul_pos (mul_pos cpos gpos) (by linarith)
  have h2 : 0 < c * (t * (1 + w ^ 2)) * (g * r) - c * (g * ((r ^ 2 + 1) * w)) + c * w * (g * r ^ 2) := by linarith
  have h3 := pos_of_mul_pos_left h1 h2.le
  have h4 := pos_of_mul_pos_right h3 (mul_pos cpos jpos).le
  linarith

/-- **Ten vertices.**  Axes `c`, `g`, `j` (coordinates 0, 1, 2) with blockers `P₁`, `P₂`, `P₃`, all coordinates off the axis positive (a choice of the signs of the axes);
`G`, `C`, `J` the blockers of the pairs `a e`, `b i`, `d h`. -/
theorem ten {a b d e f h i P₁ P₂ P₃ G C J : Fin 3 → ℝ} (b0 : b ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0) (h0 : h ≠ 0)
    (ag : a 1 = 0) (ci : i 0 = 0) (fj : f 2 = 0) (a2 : a 2 ≠ 0) (i2 : i 2 ≠ 0) (f1 : f 1 ≠ 0)
    (nfi : crs f i ≠ 0) (nab : crs a b ≠ 0) (nai : crs a i ≠ 0) (nae : crs a e ≠ 0) (nbi : crs b i ≠ 0) (nhj : crs h ![0, 0, 1] ≠ 0) (nhd : crs h d ≠ 0)
    (bf : dt b f = 0) (bi : dt b i = 0) (ah : dt h a = 0) (bh : dt h b = 0) (ae : dt e a = 0) (ei : dt e i = 0) (dh : dt d h = 0) (dj : d 2 = 0)
    (P1 : P₁ 0 = 0 ∧ 0 < P₁ 1 ∧ 0 < P₁ 2) (P2 : P₂ 1 = 0 ∧ 0 < P₂ 0 ∧ 0 < P₂ 2) (P3 : P₃ 2 = 0 ∧ 0 < P₃ 0 ∧ 0 < P₃ 1) (P3f : dt P₃ f = 0)
    (vG : dt G a = 0 ∧ dt G e = 0) (vC : dt C b = 0 ∧ dt C i = 0) (vJ : dt J h = 0 ∧ dt J d = 0)
    (c3 : 0 < dt C P₃) (c1 : 0 < dt C P₁) (j3 : 0 < dt J P₃) (j2 : 0 < dt J P₂) (j1 : 0 < dt J P₁) (g3 : 0 < dt G P₃) (cj : 0 < dt C J) (cg : 0 < dt C G) : False := by
  have ne : ∀ {u v : Fin 3 → ℝ}, 0 < dt u v → u ≠ 0 ∧ v ≠ 0 := fun h => ⟨by rintro rfl; simp [dt] at h, by rintro rfl; simp [dt] at h⟩
  obtain ⟨p0, p1, p2⟩ := P1; obtain ⟨q1, q0, q2⟩ := P2; obtain ⟨r2, r0, r1⟩ := P3
  obtain ⟨t, ht, tpos⟩ : ∃ t : ℝ, P₃ 1 = t * P₃ 0 ∧ 0 < t := ⟨P₃ 1 / P₃ 0, by field_simp, by positivity⟩
  have hf : f = (-f 1) • ![t, -1, 0] := by
    apply ext3 <;> simp [fj]
    refine mul_left_cancel₀ r0.ne' ?_
    simp only [dt, fj, r2] at P3f
    rw [ht] at P3f; linear_combination P3f
  obtain ⟨w, hi⟩ : ∃ w : ℝ, i = i 2 • ![0, w, 1] := ⟨i 1 / i 2, by apply ext3 <;> simp [ci]; field_simp⟩
  obtain ⟨r, ha⟩ : ∃ r : ℝ, a = a 2 • ![-r, 0, 1] := ⟨-(a 0 / a 2), by apply ext3 <;> simp [ag]; field_simp⟩
  have hj : (![0, 0, 1] : Fin 3 → ℝ) = (1 : ℝ) • ![0, 0, 1] := (one_smul _ _).symm
  obtain ⟨_, -, hb⟩ := next hf hi nfi bf bi b0
  obtain ⟨_, -, hh⟩ := next ha hb nab ah bh h0
  obtain ⟨_, -, he⟩ := next ha hi nai ae ei e0
  obtain ⟨_, -, hd⟩ := next hh hj nhj dh (by simp [dt, dj]) d0
  obtain ⟨g, -, hG⟩ := next ha he nae vG.1 vG.2 (ne g3).1
  obtain ⟨c, -, hC⟩ := next hb hi nbi vC.1 vC.2 (ne c3).1
  obtain ⟨j, -, hJ⟩ := next hh hd nhd vJ.1 vJ.2 (ne j3).1
  have hG' : G = (-g) • ![r, (r ^ 2 + 1) * w, r ^ 2] := by rw [hG]; apply ext3 <;> simp only [crs, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  have hC' : C = (-c) • ![t * (1 + w ^ 2), -1, w] := by rw [hC]; apply ext3 <;> simp only [crs, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  have hJ' : J = j • ![r * t ^ 2, r * t * (r * w * t - 1), -t ^ 2 - (1 - r * w * t) ^ 2] := by rw [hJ]; apply ext3 <;> simp only [crs, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  generalize -g = g at hG'
  generalize -c = c at hC'
  subst hG' hC' hJ'
  simp [dt, ht, r2, p0, q1] at c3 c1 j3 j2 j1 g3 cj cg
  exact ten_signs (c := c) (j := j) (g := g) (w := w) (r := r) p1 p2 q0 q2 r0 tpos (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

end UnreachedComponent.Hand
