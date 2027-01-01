import RepeatedNine.Checks
import RepeatedNine.Field

/-!
# The remaining graph on 25 rays (056bp41, section 5)

READ THIS.  `exceptional_frame`: in every real position of the graph `exceptional` the seven rays 24, 23, 15, 5, 6, 18, 7 have the coordinates of the text in the metric `(1, 8, 1)`; `exceptional_rigid`: so all rays are
determined up to orthogonal maps, with rational coordinates; `exceptional_exists`: these coordinates give exactly the graph.  No hypothesis.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace RepeatedNine

/-! ### The algebra of the text -/

/-- **The four equations give `b = -a`, `t² = 1`, `a² = 8` and `d a = -3 t`.** -/
theorem section5 {a b d t : ℝ} (a0 : a ≠ 0) (d0 : d ≠ 0) (h1 : 1 + b ^ 2 + d ^ 2 * a * b = 0) (h2 : 1 + a ^ 2 + d ^ 2 * a * b = 0)
    (h3 : -(t * d * b ^ 2) * (t * a) + (t * (1 + b ^ 2) + d * b) * (t * (d * a) - 1) - d * b ^ 2 * a = 0)
    (h4 : ∀ c, c = d * a → b = -a → (c - t) ^ 2 = a ^ 2 * (1 + t ^ 2)) : b = -a ∧ t ^ 2 = 1 ∧ a ^ 2 = 8 ∧ d * a = -3 * t := by
  have e : (b - a) * (b + a) = 0 := by linear_combination h1 - h2
  have ba : b = -a := by
    rcases mul_eq_zero.1 e with k | k
    · have k : b = a := by linarith
      rw [k] at h1; nlinarith [sq_nonneg a, sq_nonneg (d * a)]
    · linarith
  have g4 := h4 _ rfl ba
  rw [ba] at h2 h3
  have c2 : (d * a) ^ 2 = 1 + a ^ 2 := by linear_combination -h2
  have c0 : d * a ≠ 0 := mul_ne_zero d0 a0
  have g3 : (d * a * t - 1) ^ 2 = a ^ 2 * (1 + t ^ 2) := by
    refine mul_left_cancel₀ c0 ?_
    have : d * (d * a * t - 1) ^ 2 * a - d * a * (a ^ 2 * (1 + t ^ 2)) = (-(t * d * (-a) ^ 2) * (t * a) + (t * (1 + (-a) ^ 2) + d * -a) * (t * (d * a) - 1) - d * (-a) ^ 2 * a) + t * (t * (d * a) - 1) * ((d * a) ^ 2 - (1 + a ^ 2)) := by ring
    rw [h3, c2] at this; linear_combination this
  have p : ((d * a) ^ 2 - 1) * (t ^ 2 - 1) = 0 := by linear_combination g3 - g4
  have a2 : 0 < a ^ 2 := by positivity
  have t1 : t ^ 2 = 1 := by
    rcases mul_eq_zero.1 p with k | k
    · rw [c2] at k; linarith
    · linarith
  have q : (d * a - t) * (d * a + 3 * t) = 0 := by
    have : a ^ 2 = (d * a) ^ 2 - 1 := by linarith
    rw [this] at g4; linear_combination -g4 - (1 + (d * a) ^ 2) * t1
  have c3 : d * a = -3 * t := by
    rcases mul_eq_zero.1 q with k | k
    · have : d * a = t := by linarith
      rw [this] at c2; linarith
    · linarith
  exact ⟨ba, t1, by rw [c3] at c2; nlinarith, c3⟩

/-! ### Coordinates along three axes -/

section
variable {W : Type} {y : W → E}

/-- Unit vectors along three rays at right angles. -/
theorem unit_frame (hy : RealRays y) {u : Fin 3 → W} (o : ∀ i j, i ≠ j → ⟪y (u i), y (u j)⟫_ℝ = 0) : ∃ e : Fin 3 → E, Frame e (fun _ => 1) 1 ∧ (∀ i, ∃ r : ℝ, r ≠ 0 ∧ y (u i) = r • e i) ∧ ∀ v : E, v = ∑ k, ⟪v, e k⟫_ℝ • e k := by
  have n : ∀ i, ‖y (u i)‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (hy.1 _)
  have fr : ∀ i j, ⟪(‖y (u i)‖)⁻¹ • y (u i), (‖y (u j)‖)⁻¹ • y (u j)⟫_ℝ = if i = j then 1 * 1 else 0 := fun i j => by
    rw [real_inner_smul_left, real_inner_smul_right]
    split_ifs with h
    · subst h; rw [real_inner_self_eq_norm_sq]; field_simp [n i]
    · rw [o i j h]; simp
  refine ⟨fun i => (‖y (u i)‖)⁻¹ • y (u i), ⟨one_pos, fun _ => one_pos, fr⟩, fun i => ⟨_, n i, by rw [smul_smul, mul_inv_cancel₀ (n i), one_smul]⟩, fun v => ?_⟩
  have nz : ∀ i, (‖y (u i)‖)⁻¹ • y (u i) ≠ 0 := fun i => smul_ne_zero (inv_ne_zero (n i)) (hy.1 _)
  refine ext_inner_right ℝ fun w => ?_
  have := OneFailure.parseval (nz 0) (nz 1) (nz 2) (by rw [fr]; rfl) (by rw [fr]; rfl) (by rw [fr]; rfl) v w
  rw [this, fr, fr, fr, Fin.sum_univ_three, inner_add_left, inner_add_left]
  simp only [real_inner_smul_left, if_true, mul_one, div_one]

/-- **A ray in the plane orthogonal to one axis**, different from the two other axes. -/
theorem in_plane (hy : RealRays y) {u : Fin 3 → W} {e : Fin 3 → E} (F : Frame e (fun _ => 1) 1) (ax : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ y (u i) = r • e i) (sp : ∀ v : E, v = ∑ k, ⟪v, e k⟫_ℝ • e k)
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {w : W} (z : ⟪y w, y (u i)⟫_ℝ = 0) (wj : w ≠ u j) (wk : w ≠ u k) : ∃ a : ℝ, a ≠ 0 ∧ On e (y w) fun l => if l = j then 1 else if l = k then a else 0 := by
  have zi : ⟪y w, e i⟫_ℝ = 0 := by
    obtain ⟨r, r0, h⟩ := ax i; rw [h, real_inner_smul_right] at z; exact (mul_eq_zero.1 z).resolve_left r0
  have sum : y w = ⟪y w, e j⟫_ℝ • e j + ⟪y w, e k⟫_ℝ • e k := by
    have s := sp (y w)
    have : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → (univ : Finset (Fin 3)) = {i, j, k} := by decide
    rw [this i j k ij ik jk, sum_insert (by simp [ij, ik]), sum_pair jk, zi, zero_smul, zero_add] at s
    exact s
  have only : ∀ l (c : ℝ), y w = c • e l → w ≠ u l → False := fun l c h n => by
    obtain ⟨r, r0, h'⟩ := ax l
    exact hy.2 (u l) w n.symm (c * r⁻¹) (by rw [h, h', smul_smul, inv_mul_cancel_right₀ r0])
  have pj : ⟪y w, e j⟫_ℝ ≠ 0 := fun q => only k _ (by rw [q, zero_smul, zero_add] at sum; exact sum) wk
  have pk : ⟪y w, e k⟫_ℝ ≠ 0 := fun q => only j _ (by rw [q, zero_smul, add_zero] at sum; exact sum) wj
  refine ⟨⟪y w, e k⟫_ℝ / ⟪y w, e j⟫_ℝ, div_ne_zero pk pj, _, pj, ?_⟩
  have : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → (univ : Finset (Fin 3)) = {i, j, k} := by decide
  rw [this i j k ij ik jk, sum_insert (by simp [ij, ik]), sum_pair jk]
  simp only [ij, ik, jk.symm, if_true, if_false, zero_smul, zero_add, one_smul, smul_add, smul_smul, mul_div_cancel₀ _ pj]
  exact sum

theorem On.change {e X : Fin 3 → E} {s : Fin 3 → ℝ} (h : ∀ k, X k = s k • e k) {v : E} {c d : Fin 3 → ℝ} (o : On e v c) {r : ℝ} (r0 : r ≠ 0) (q : ∀ k, c k = r * (d k * s k)) : On X v d := by
  obtain ⟨p, p0, rfl⟩ := o
  refine ⟨p * r, mul_ne_zero p0 r0, ?_⟩
  rw [mul_smul, smul_sum (r := r)]
  simp only [q, h, mul_smul]
end

/-! ### The graph -/

theorem size555 : size exceptional = 25 := by decide +kernel
/-- The seven rays from which the graph closes. -/
def seven : Fin 7 → Fin (size exceptional) := fun i => ⟨(![24, 23, 15, 5, 6, 18, 7] : Fin 7 → ℕ) i, by rw [size555]; revert i; decide⟩
/-- Their coordinates in the metric `(1, 8, 1)`. -/
def coord7 : Fin 7 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, -8], ![0, 1, 8], ![8, -3, 0], ![1, 0, 1]]

theorem angles555 : ∀ p ∈ [((24 : ℕ), (23 : ℕ)), (24, 15), (23, 15), (6, 24), (5, 24), (18, 15), (7, 23), (21, 18), (21, 6), (22, 18), (22, 5), (13, 21), (13, 6), (14, 22), (14, 5), (16, 23), (16, 14), (16, 21), (17, 23), (17, 13), (17, 22),
    (10, 7), (10, 21), (11, 7), (11, 14), (10, 11), (8, 7), (8, 23), (9, 8), (9, 22), (12, 8), (12, 13), (9, 12)], joined exceptional p.1 p.2 = true := by decide +kernel

/-- **Section 5**: the coordinates of the seven rays. -/
theorem exceptional_frame {x : Fin 25 → E} (r : RealRays x) (h : ∀ i j : Fin 25, joined exceptional i j = true → ⟪x i, x j⟫_ℝ = 0) :
    ∃ X C, Frame X (fun i => ((![1, 8, 1] : Fin 3 → ℤ) i : ℝ)) C ∧ ∀ i : Fin 7, On X (x ⟨(![24, 23, 15, 5, 6, 18, 7] : Fin 7 → ℕ) i, by revert i; decide⟩) fun k => (coord7 i k : ℝ) := by
  have z : ∀ i j : Fin 25, (i.val, j.val) ∈ [((24 : ℕ), (23 : ℕ)), (24, 15), (23, 15), (6, 24), (5, 24), (18, 15), (7, 23), (21, 18), (21, 6), (22, 18), (22, 5), (13, 21), (13, 6), (14, 22), (14, 5), (16, 23), (16, 14), (16, 21), (17, 23), (17, 13), (17, 22),
    (10, 7), (10, 21), (11, 7), (11, 14), (10, 11), (8, 7), (8, 23), (9, 8), (9, 22), (12, 8), (12, 13), (9, 12)] → ⟪x i, x j⟫_ℝ = 0 := fun i j m => h i j (angles555 _ m)
  have sw : ∀ {i j : Fin 25}, ⟪x i, x j⟫_ℝ = 0 → ⟪x j, x i⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have a01 := z 24 23 (by decide); have a02 := z 24 15 (by decide); have a12 := z 23 15 (by decide)
  obtain ⟨e, F, ax, sp⟩ := unit_frame (u := ![24, 23, 15]) r (by
    intro i j n
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl n | exact a01 | exact a02 | exact a12 | exact sw a01 | exact sw a02 | exact sw a12)
  have pl := fun {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {w : Fin 25} => in_plane (u := ![24, 23, 15]) r F ax sp ij ik jk (w := w)
  obtain ⟨a, a0, o6⟩ := pl (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (w := 6) (z 6 24 (by decide)) (by decide) (by decide)
  obtain ⟨b, b0, o5⟩ := pl (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (w := 5) (z 5 24 (by decide)) (by decide) (by decide)
  obtain ⟨d, d0, o18⟩ := pl (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) (w := 18) (z 18 15 (by decide)) (by decide) (by decide)
  obtain ⟨t, t0, o7⟩ := pl (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (w := 7) (z 7 23 (by decide)) (by decide) (by decide)
  have o23 : On e (x 23) ![0, 1, 0] := by
    obtain ⟨s, s0, k⟩ := ax 1
    exact ⟨s, s0, by rw [Fin.sum_univ_three]; simpa using k⟩
  have N : ∀ {v p q : Fin 25} {c c' : Fin 3 → ℝ}, On e (x p) c → On e (x q) c' → p ≠ q → ⟪x v, x p⟫_ℝ = 0 → ⟪x v, x q⟫_ℝ = 0 → On e (x v) (normal (fun _ => 1) c c') := fun hp hq n h1 h2 => F.normal hp hq (r.1 _) (rays_li r n) h1 h2
  have P : ∀ {v w : Fin 25} {c c' : Fin 3 → ℝ}, On e (x v) c → On e (x w) c' → ⟪x v, x w⟫_ℝ = 0 → dot (fun _ => 1) c c' = 0 := fun hv hw k => (F.perp hv hw).1 k
  have o21 := N o18 o6 (by decide) (z 21 18 (by decide)) (z 21 6 (by decide))
  have o22 := N o18 o5 (by decide) (z 22 18 (by decide)) (z 22 5 (by decide))
  have o13 := N o6 o21 (by decide) (z 13 6 (by decide)) (z 13 21 (by decide))
  have o14 := N o5 o22 (by decide) (z 14 5 (by decide)) (z 14 22 (by decide))
  have o16 := N o23 o14 (by decide) (z 16 23 (by decide)) (z 16 14 (by decide))
  have o17 := N o23 o13 (by decide) (z 17 23 (by decide)) (z 17 13 (by decide))
  have o10 := N o7 o21 (by decide) (z 10 7 (by decide)) (z 10 21 (by decide))
  have o11 := N o7 o14 (by decide) (z 11 7 (by decide)) (z 11 14 (by decide))
  have o8 := N o7 o23 (by decide) (z 8 7 (by decide)) (z 8 23 (by decide))
  have o9 := N o8 o22 (by decide) (z 9 8 (by decide)) (z 9 22 (by decide))
  have o12 := N o8 o13 (by decide) (z 12 8 (by decide)) (z 12 13 (by decide))
  have e1 := P o16 o21 (z 16 21 (by decide)); have e2 := P o17 o22 (z 17 22 (by decide)); have e3 := P o10 o11 (z 10 11 (by decide)); have e4 := P o9 o12 (z 9 12 (by decide))
  simp [dot, normal] at e1 e2 e3 e4
  obtain ⟨ba, t1, a8, c3⟩ := section5 (a := a) (b := b) (d := d) (t := t) a0 d0 (by linear_combination -e1) (by linear_combination -e2) (by linear_combination e3) (fun c hc hb => by
    rw [hb] at e4
    refine mul_left_cancel₀ (mul_ne_zero d0 a0) ?_
    have c2 : (d * a) ^ 2 = 1 + a ^ 2 := by rw [hb] at e2; linear_combination e2
    subst hc
    linear_combination -e4 + (d * a - t) * c2)
  have tt : t * t = 1 := by rw [← t1]; ring
  refine ⟨![t • e 0, a • e 1, e 2], 1, ⟨one_pos, fun i => by fin_cases i <;> simp, fun i j => ?_⟩, fun i => ?_⟩
  · have ch : ∀ k, (![t • e 0, a • e 1, e 2] : Fin 3 → E) k = (![t, a, 1] : Fin 3 → ℝ) k • e k := fun k => by fin_cases k <;> simp
    rw [ch, ch, real_inner_smul_left, real_inner_smul_right, F.axes]
    by_cases ij : i = j
    · subst ij
      rw [if_pos rfl, if_pos rfl]
      fin_cases i
      · simpa using tt
      · simpa [← sq] using a8
      · simp
    · rw [if_neg ij, if_neg ij, mul_zero, mul_zero]
  · have ch : ∀ k, (![t • e 0, a • e 1, e 2] : Fin 3 → E) k = (![t, a, 1] : Fin 3 → ℝ) k • e k := fun k => by fin_cases k <;> simp
    have axis : ∀ (i : Fin 3) (s : ℝ), s ≠ 0 → On e (x ((![24, 23, 15] : Fin 3 → Fin 25) i)) fun k => if k = i then s else 0 := fun i s s0 => by
      obtain ⟨p, p0, k⟩ := ax i
      refine ⟨p * s⁻¹, mul_ne_zero p0 (inv_ne_zero s0), ?_⟩
      rw [k]; simp only [ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true, smul_smul, inv_mul_cancel_right₀ s0]
    have da : d = -3 * t / a := by rw [eq_div_iff a0]; exact c3
    fin_cases i
    · exact On.change ch (axis 0 t t0) one_ne_zero fun k => by fin_cases k <;> simp [coord7]
    · exact On.change ch (axis 1 a a0) one_ne_zero fun k => by fin_cases k <;> simp [coord7]
    · exact On.change ch (axis 2 1 one_ne_zero) one_ne_zero fun k => by fin_cases k <;> simp [coord7]
    · exact On.change ch o5 (r := a⁻¹) (inv_ne_zero a0) fun k => by
        fin_cases k <;> simp [coord7, a0]
        rw [ba, ← a8]; field_simp
    · exact On.change ch o6 (r := a⁻¹) (inv_ne_zero a0) fun k => by
        fin_cases k <;> simp [coord7, a0]
        rw [← a8]; field_simp
    · exact On.change ch o18 (r := t / 8) (div_ne_zero t0 (by norm_num)) fun k => by
        fin_cases k <;> simp [coord7]
        · linear_combination -tt
        · rw [da]; field_simp; rw [a8]
    · exact On.change ch o7 (r := t) t0 fun k => by
        fin_cases k <;> simp [coord7]
        exact tt.symm

/-- The graph closes from the seven rays. -/
theorem closes555 : ((List.range 25).all fun i => (close 25 (rowOf exceptional).2.2.1 18 0x2171c6e29e034c0138a2b13b5e35bc2c5754cd4a18a3aea755909916d2354f7449e4 25460960).testBit i) = true := by decide +kernel
theorem start555 : ∀ i < 40, Nat.testBit 25460960 i = true → ∃ k : Fin 7, (![24, 23, 15, 5, 6, 18, 7] : Fin 7 → ℕ) k = i := by decide +kernel

theorem closed555 (i : Fin 25) : Closed (fun a b : Fin 25 => joined exceptional a b = true) (Set.range fun k : Fin 7 => (⟨(![24, 23, 15, 5, 6, 18, 7] : Fin 7 → ℕ) k, by revert k; decide⟩ : Fin 25)) i := by
  refine (close_sound (n := 25) 18 _ 25460960 (fun j hj => ?_) i.1 (List.all_eq_true.1 closes555 i.1 (List.mem_range.2 i.2))).2
  have j40 : j < 40 := by
    by_contra k
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 25460960 < 2 ^ 40) (Nat.pow_le_pow_right (by norm_num) (not_lt.1 k)))] at hj; cases hj
  obtain ⟨k, rfl⟩ := start555 j j40 hj
  exact ⟨by revert k; decide, .start ⟨k, rfl⟩⟩

/-- **The graph of section 5 is rigid, with rational coordinates.** -/
theorem exceptional_rigid : UpToConjugacy exceptional Set.univ := by
  let f : Polynomial ℚ := Polynomial.X
  haveI F : Fact (Irreducible f) := ⟨Polynomial.irreducible_X⟩
  have key : ∀ n, n = 25 → ∀ J : ℕ → ℕ → Bool, J = joined exceptional → ∃ c : Fin n → Fin 3 → AdjoinRoot f, ∀ y : Fin n → E, RealRays y → (∀ i j : Fin n, J i j = true → ⟪y i, y j⟫_ℝ = 0) →
      ∃ σ : AdjoinRoot f →+* ℝ, Placed σ (fun i => (((![1, 8, 1] : Fin 3 → ℤ) i : ℤ) : AdjoinRoot f)) c y := by
    rintro _ rfl _ rfl
    obtain ⟨c, hc⟩ := reconstruct (fun a b : Fin 25 => joined exceptional a b = true) (fun k : Fin 7 => (⟨(![24, 23, 15, 5, 6, 18, 7] : Fin 7 → ℕ) k, by revert k; decide⟩ : Fin 25))
      (fun i => (((![1, 8, 1] : Fin 3 → ℤ) i : ℤ) : AdjoinRoot f)) fun i k => ((coord7 i k : ℤ) : AdjoinRoot f)
    refine ⟨c, fun y hy hH => ?_⟩
    obtain ⟨X, C, Fr, o⟩ := exceptional_frame hy hH
    let σ : AdjoinRoot f →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) 0 (by simp [f])
    have Fr' : Frame X (fun i => σ (((![1, 8, 1] : Fin 3 → ℤ) i : ℤ) : AdjoinRoot f)) C := by simpa only [map_intCast] using Fr
    exact ⟨σ, X, C, Fr', fun i => hc σ y hy hH X C Fr' (fun k => by simpa only [map_intCast] using o k) i (closed555 i)⟩
  obtain ⟨c, hc⟩ := key _ size555 _ rfl
  refine ⟨f, F, fun i => (((![1, 8, 1] : Fin 3 → ℤ) i : ℤ) : AdjoinRoot f), c, fun V x q r g => ?_⟩
  obtain ⟨σ, X, C, Fr, o⟩ := hc (fun i => x (q i)) ⟨fun v => r.1 _, fun v w n => r.2 _ _ (g.inj.ne n)⟩ fun i j k => (g.angle i j).2 k
  exact ⟨σ, X, C, Fr, fun i => o i⟩

/-! ### The graph occurs -/

/-- The coordinates of all 25 rays. -/
def coord25 : Fin 25 → Fin 3 → ℤ := ![![0, -1, 2], ![0, -1, -2], ![3, 0, 1], ![-3, 0, 1], ![3, 1, 0], ![0, 1, -8], ![0, 1, 8], ![1, 0, 1], ![1, 0, -1], ![-2, 1, -2], ![-2, 1, 2], ![-2, -1, 2], ![2, 1, 2], ![-3, 1, -1], ![-3, 1, 1],
  ![0, 0, 1], ![-1, 0, -3], ![-1, 0, 3], ![8, -3, 0], ![0, -1, 4], ![0, 1, 4], ![3, 1, -1], ![-3, -1, -1], ![0, 1, 0], ![1, 0, 0]]
def idot (u v : Fin 3 → ℤ) : ℤ := u 0 * v 0 + 8 * (u 1 * v 1) + u 2 * v 2

theorem angles25 : ∀ i j : Fin 25, idot (coord25 i) (coord25 j) = 0 ↔ joined exceptional i j = true := by decide +kernel
theorem self25 : ∀ i : Fin 25, 0 < idot (coord25 i) (coord25 i) := by decide +kernel
theorem apart25 : ∀ i j : Fin 25, i ≠ j → idot (coord25 i) (coord25 j) ^ 2 ≠ idot (coord25 i) (coord25 i) * idot (coord25 j) (coord25 j) := by decide +kernel

noncomputable def pos25 (i : Fin 25) : E := !₂[(coord25 i 0 : ℝ), √8 * coord25 i 1, (coord25 i 2 : ℝ)]

theorem inner25 (i j : Fin 25) : ⟪pos25 i, pos25 j⟫_ℝ = (idot (coord25 i) (coord25 j) : ℝ) := by
  have s : √8 * √8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  simp only [pos25, PiLp.inner_apply, Fin.sum_univ_three, idot]
  simp
  linear_combination ((coord25 i 1 : ℝ) * coord25 j 1) * s

/-- **The graph of section 5 is realised.** -/
theorem exceptional_exists : ∃ (V : Type) (x : V → E) (q : Fin (size exceptional) → V), RealRays x ∧ IsGraph x exceptional q := by
  refine ⟨Fin 25, pos25, Fin.cast size555, ⟨fun i k => ?_, fun i j ij s k => ?_⟩, fun i j k => by simpa using k, fun i j => ?_⟩
  · have := inner25 i i; rw [k, inner_zero_left] at this
    exact (self25 i).ne' (by exact_mod_cast this.symm)
  · have a := inner25 i j; have b := inner25 j j; have c := inner25 i i
    rw [k, real_inner_smul_right, c] at a; rw [k, real_inner_smul_left, real_inner_smul_right, c] at b
    refine apart25 i j ij ?_
    have : ((idot (coord25 i) (coord25 j) : ℤ) : ℝ) ^ 2 = idot (coord25 i) (coord25 i) * idot (coord25 j) (coord25 j) := by rw [← a, ← b]; ring
    exact_mod_cast this
  · rw [inner25, Int.cast_eq_zero, angles25]; simp only [Fin.val_cast]

end RepeatedNine
