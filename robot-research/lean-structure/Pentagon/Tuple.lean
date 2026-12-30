import Pentagon.Statement

/-! The algebra on five numbers; no geometry. -/

namespace Pentagon

/-- Five numbers in `[0, 1]` with the four-in-a-row relations. -/
structure Tup (x : Fin 5 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  le_one : ∀ i, x i ≤ 1
  four : ∀ i, x i = (1 - x (i + 2)) * (1 - x (i + 3))

def rot (k : Fin 5) (x : Fin 5 → ℝ) : Fin 5 → ℝ := fun i => x (k + i)

theorem defect_eq (x : Fin 5 → ℝ) : defect x = 2 - (x 0 + x 1 + x 2 + x 3 + x 4) := by
  simp [defect, Fin.sum_univ_five]

theorem defect_rot (k : Fin 5) (x : Fin 5 → ℝ) : defect (rot k x) = defect x := by
  unfold defect rot
  have : ∑ i, x (k + i) = ∑ i, x i := Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ => rfl
  rw [this]

theorem wt_rot (k : Fin 5) (x : Fin 5 → ℝ) (i : Fin 5) : wt (rot k x) i = wt x (k + i) := by
  simp only [wt, defect_rot, rot, add_assoc]

theorem Tup.rot {x : Fin 5 → ℝ} (h : Tup x) (k : Fin 5) : Tup (rot k x) :=
  ⟨fun _ => h.nonneg _, fun _ => h.le_one _, fun i => by
    have := h.four (k + i); simpa only [Pentagon.rot, add_assoc] using this⟩

/-- read the other way round -/
def rev (x : Fin 5 → ℝ) : Fin 5 → ℝ := ![x 0, x 4, x 3, x 2, x 1]

theorem wt0 (x : Fin 5 → ℝ) : wt x 0 = 1 - x 4 - x 1 - defect x := rfl
theorem wt1 (x : Fin 5 → ℝ) : wt x 1 = 1 - x 0 - x 2 - defect x := rfl
theorem wt2 (x : Fin 5 → ℝ) : wt x 2 = 1 - x 1 - x 3 - defect x := rfl
theorem wt3 (x : Fin 5 → ℝ) : wt x 3 = 1 - x 2 - x 4 - defect x := rfl
theorem wt4 (x : Fin 5 → ℝ) : wt x 4 = 1 - x 3 - x 0 - defect x := rfl

theorem defect_rev (x : Fin 5 → ℝ) : defect (rev x) = defect x := by
  rw [defect_eq, defect_eq]; simp [rev]; ring

theorem wt_rev (x : Fin 5 → ℝ) : wt (rev x) = rev (wt x) := by
  funext i
  fin_cases i <;> simp [wt, defect_rev] <;> simp [rev, wt] <;> ring_nf

/-- `3 D + Σ w = 1`. -/
theorem mass (x : Fin 5 → ℝ) : 3 * defect x + ∑ i, wt x i = 1 := by
  rw [Fin.sum_univ_five, wt0, wt1, wt2, wt3, wt4, defect_eq]; ring

/-- `x i = D + w (i+2) + w (i+3)`. -/
theorem inverse (x : Fin 5 → ℝ) (i : Fin 5) : x i = defect x + wt x (i + 2) + wt x (i + 3) := by
  have key : ∀ y : Fin 5 → ℝ, y 0 = defect y + wt y 2 + wt y 3 := fun y => by
    rw [wt2, wt3, defect_eq]; ring
  have := key (Pentagon.rot i x)
  simpa only [defect_rot, wt_rot, Pentagon.rot, add_zero] using this

theorem Tup.five {x : Fin 5 → ℝ} (h : Tup x) :
    x 0 = (1 - x 2) * (1 - x 3) ∧ x 1 = (1 - x 3) * (1 - x 4) ∧ x 2 = (1 - x 4) * (1 - x 0) ∧
    x 3 = (1 - x 0) * (1 - x 1) ∧ x 4 = (1 - x 1) * (1 - x 2) :=
  ⟨h.four 0, h.four 1, h.four 2, h.four 3, h.four 4⟩

theorem Tup.rev {x : Fin 5 → ℝ} (h : Tup x) : Tup (rev x) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h.five
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> exact h.nonneg _
  · fin_cases i <;> exact h.le_one _
  · fin_cases i
    · show x 0 = (1 - x 3) * (1 - x 2); linarith
    · show x 4 = (1 - x 2) * (1 - x 1); linarith
    · show x 3 = (1 - x 1) * (1 - x 0); linarith
    · show x 2 = (1 - x 0) * (1 - x 4); linarith
    · show x 1 = (1 - x 4) * (1 - x 3); linarith

theorem Tup.prod {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) :
    defect x = x i * (1 - x (i + 4) - x (i + 1)) := by
  have key : ∀ y : Fin 5 → ℝ, Tup y → defect y = y 0 * (1 - y 4 - y 1) := fun y hy => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hy.five
    rw [defect_eq]; linear_combination -h2 - h3
  have := key _ (h.rot i)
  simpa only [defect_rot, Pentagon.rot, add_zero] using this

theorem Tup.prod' {x : Fin 5 → ℝ} (h : Tup x) : defect x = ∏ i, (1 - x i) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h.five
  have := h.prod 0
  rw [show (0 + 4 : Fin 5) = 4 from rfl, show (0 + 1 : Fin 5) = 1 from rfl] at this
  rw [this, Fin.prod_univ_five]
  have e : x 1 * x 4 = (1 - x 1) * (1 - x 4) * x 0 := by
    rw [h0]; nth_rw 1 [h1]; nth_rw 2 [h4]; ring
  have : (1 - x 0) * (1 - x 1) * (1 - x 4) = 1 - x 4 - x 1 := by linear_combination e
  calc _ = (1 - x 2) * (1 - x 3) * ((1 - x 0) * (1 - x 1) * (1 - x 4)) := by rw [this, ← h0]
    _ = _ := by ring

theorem Tup.defect_nonneg {x : Fin 5 → ℝ} (h : Tup x) : 0 ≤ defect x := by
  rw [h.prod']; exact Finset.prod_nonneg fun i _ => sub_nonneg.2 (h.le_one i)

/-- `w i · x i = D (1 - x i)`. -/
theorem Tup.wt_mul {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) : wt x i * x i = defect x * (1 - x i) := by
  unfold wt; linear_combination -h.prod i

theorem Tup.edge {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) : x (i + 4) + x (i + 1) ≤ 1 := by
  have h4 : x (i + 4) = (1 - x (i + 1)) * (1 - x (i + 2)) := by
    have := h.four (i + 4)
    rwa [show i + 4 + 2 = i + 1 by rw [add_assoc]; rfl, show i + 4 + 3 = i + 2 by rw [add_assoc]; rfl] at this
  nlinarith [mul_nonneg (sub_nonneg.2 (h.le_one (i + 1))) (h.nonneg (i + 2))]

theorem Tup.wt_nonneg {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) : 0 ≤ wt x i := by
  rcases (h.nonneg i).eq_or_lt with e | e
  · have : defect x = 0 := by rw [h.prod i, ← e, zero_mul]
    have := h.edge i
    unfold wt; linarith
  · have := h.wt_mul i
    have := mul_nonneg h.defect_nonneg (sub_nonneg.2 (h.le_one i))
    by_contra hc
    nlinarith [mul_pos (neg_pos.2 (not_le.1 hc)) e]

/-- `w i · w (i+2) = D (D + w (i+1))`. -/
theorem Tup.ww {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) :
    wt x i * wt x (i + 2) = defect x * (defect x + wt x (i + 1)) := by
  have key : ∀ y : Fin 5 → ℝ, Tup y → wt y 0 * wt y 2 = defect y * (defect y + wt y 1) := fun y hy => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hy.five
    rw [wt0, wt1, wt2, defect_eq]; linear_combination -h1 + h3 + h4
  have := key _ (h.rot i)
  simpa only [defect_rot, wt_rot, add_zero] using this

theorem Tup.pos {x : Fin 5 → ℝ} (h : Tup x) (hD : 0 < defect x) (i : Fin 5) : 0 < x i := by
  refine (h.nonneg i).lt_of_ne fun e => ?_
  rw [h.prod i, ← e, zero_mul] at hD; exact lt_irrefl _ hD

theorem Tup.lt_one {x : Fin 5 → ℝ} (h : Tup x) (hD : 0 < defect x) (i : Fin 5) : x i < 1 := by
  refine (h.le_one i).lt_of_ne fun e => ?_
  rw [h.prod', Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e, sub_self])] at hD
  exact lt_irrefl _ hD

theorem Tup.wt_pos {x : Fin 5 → ℝ} (h : Tup x) (hD : 0 < defect x) (i : Fin 5) : 0 < wt x i := by
  have := h.wt_mul i
  have := mul_pos hD (sub_pos.2 (h.lt_one hD i))
  exact pos_of_mul_pos_left (by linarith) (h.pos hD i).le

/-- `w i w (i+2) w (i+3) = D² (D + w (i+2) + w (i+3))`. -/
theorem Tup.www {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) :
    wt x i * wt x (i + 2) * wt x (i + 3) = defect x ^ 2 * (defect x + wt x (i + 2) + wt x (i + 3)) := by
  rcases h.defect_nonneg.eq_or_lt with e | e
  · have a := h.ww i
    rw [← e] at a ⊢; rw [a]; ring
  · have hx := h.pos e i
    have a := h.ww i
    have b := h.ww (i + 1)
    rw [add_assoc, add_assoc] at b
    change wt x (i + 1) * wt x (i + 3) = defect x * (defect x + wt x (i + 2)) at b
    rw [a]; linear_combination defect x * b

/-! ### 001 -/

theorem Tup.core {x : Fin 5 → ℝ} (h : Tup x) :
    1 - x 4 - x 1 = (1 - x 0) * ((1 - x 1) * (1 - x 4)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h.five
  have e : x 1 * x 4 = (1 - x 1) * (1 - x 4) * x 0 := by
    rw [h0]; nth_rw 1 [h1]; nth_rw 2 [h4]; ring
  linear_combination -e

/-- `D (1 - x) = x · x (i-2) x (i+2)`. -/
theorem Tup.uv {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) :
    defect x * (1 - x i) = x i * (x (i + 2) * x (i + 3)) := by
  have key : ∀ y : Fin 5 → ℝ, Tup y → defect y * (1 - y 0) = y 0 * (y 2 * y 3) := fun y hy => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hy.five
    have a := hy.prod 0
    rw [show (0 + 4 : Fin 5) = 4 from rfl, show (0 + 1 : Fin 5) = 1 from rfl] at a
    rw [a, h2, h3]
    linear_combination y 0 * (1 - y 0) * hy.core
  have := key _ (h.rot i)
  simpa only [defect_rot, Pentagon.rot, add_zero] using this

theorem Tup.defect_le {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) : defect x ≤ H (x i) := by
  have hs := Real.sq_sqrt (h.nonneg i)
  have s0 := Real.sqrt_nonneg (x i)
  have s1 : √(x i) ≤ 1 := Real.sqrt_le_one.2 (h.le_one i)
  have f := h.four i
  have a := h.uv i
  unfold H
  set s := √(x i)
  rw [le_div_iff₀ (by linarith)]
  rcases s1.eq_or_lt with e | e
  · have : x i = 1 := by rw [← hs, e]; norm_num
    have : defect x = 0 := by
      rw [h.prod']; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [this, sub_self])
    rw [this, e]; simp
  · have u0 := sub_nonneg.2 (h.le_one (i + 2))
    have v0 := sub_nonneg.2 (h.le_one (i + 3))
    have k : x (i + 2) * x (i + 3) ≤ (1 - s) ^ 2 := by
      have : 2 * s ≤ (1 - x (i + 2)) + (1 - x (i + 3)) :=
        abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x (i + 2) - x (i + 3))]) (by linarith) |>.2
      nlinarith
    have k2 := mul_le_mul_of_nonneg_left k (h.nonneg i)
    have : (defect x * (1 + s)) * (1 - s) ≤ (x i * (1 - s)) * (1 - s) := by
      have : defect x * (1 + s) * (1 - s) = defect x * (1 - x i) := by
        linear_combination -defect x * hs
      rw [this, a]; linarith
    exact le_of_mul_le_mul_right this (by linarith)

theorem Tup.defect_eq_iff {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) (h0 : 0 < x i) (h1 : x i < 1) :
    defect x = H (x i) ↔ x (i + 3) = x (i + 2) := by
  have hs := Real.sq_sqrt h0.le
  have s0 := Real.sqrt_pos.2 h0
  have s1 : √(x i) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  have f := h.four i
  have a := h.uv i
  unfold H
  set s := √(x i)
  have u0 := sub_nonneg.2 (h.le_one (i + 2))
  have v0 := sub_nonneg.2 (h.le_one (i + 3))
  rw [eq_div_iff (by positivity)]
  have e1 : (defect x * (1 + s) - x i * (1 - s)) * (1 - s)
      = x i * (2 * s - (1 - x (i + 2)) - (1 - x (i + 3))) := by
    linear_combination a - (defect x + x i) * hs - x i * f
  constructor
  · intro e
    rw [e, sub_self, zero_mul] at e1
    have e2 : 2 * s - (1 - x (i + 2)) - (1 - x (i + 3)) = 0 := by
      rcases mul_eq_zero.1 e1.symm with c | c
      · exact absurd c h0.ne'
      · exact c
    have : (x (i + 2) - x (i + 3)) ^ 2 = 0 := by nlinarith
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · intro e
    rw [e] at f
    have : 1 - x (i + 2) = s := by
      rw [← abs_of_nonneg u0, ← abs_of_pos s0]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)
    rw [e, this] at e1
    have e2 : (defect x * (1 + s) - x i * (1 - s)) * (1 - s) = 0 := by rw [e1]; ring
    rcases mul_eq_zero.1 e2 with c | c <;> linarith

theorem tangentH_real {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ^ 2 * (1 - s) / (1 + s) ≤
      t ^ 2 * (1 - t) / (1 + t) + (1 - t - t ^ 2) / (1 + t) ^ 2 * (s ^ 2 - t ^ 2) := by
  have : t ^ 2 * (1 - t) / (1 + t) + (1 - t - t ^ 2) / (1 + t) ^ 2 * (s ^ 2 - t ^ 2)
      - s ^ 2 * (1 - s) / (1 + s) = (s - t) ^ 2 * (2 * s + t + s * t) / ((1 + t) ^ 2 * (1 + s)) := by
    field_simp; ring
  have : 0 ≤ (s - t) ^ 2 * (2 * s + t + s * t) / ((1 + t) ^ 2 * (1 + s)) := by positivity
  linarith

theorem Tup.tangentH {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) {t : ℝ} (ht : 0 ≤ t) :
    2 - t ^ 2 * (1 - t) / (1 + t) - (1 - t - t ^ 2) / (1 + t) ^ 2 * (x i - t ^ 2) ≤ ∑ j, x j := by
  have a := h.defect_le i
  have b := tangentH_real (Real.sqrt_nonneg (x i)) ht
  rw [Real.sq_sqrt (h.nonneg i)] at b
  unfold H at a; unfold defect at a; linarith

theorem Tup.sum_ge {x : Fin 5 → ℝ} (h : Tup x) : 5 * ((3 - √5) / 2) ≤ ∑ j, x j := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have g : 1 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have := h.tangentH 0 (t := (√5 - 1) / 2) (by linarith)
  have e : 1 - (√5 - 1) / 2 - ((√5 - 1) / 2) ^ 2 = 0 := by linear_combination -h5 / 4
  rw [e, zero_div, zero_mul, sub_zero] at this
  refine le_trans (le_of_eq ?_) this
  have p : 0 < 1 + (√5 - 1) / 2 := by linarith
  have : ((√5 - 1) / 2) ^ 2 * (1 - (√5 - 1) / 2) / (1 + (√5 - 1) / 2) = 2 - 5 * ((3 - √5) / 2) := by
    rw [div_eq_iff p.ne']; linear_combination ((√5 - 1) / 2 + 3) * e
  linarith

/-! ### 005: the tangent -/

theorem amgm3 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ 1 + u ^ 2 * v + u * v ^ 2 - 3 * (u * v) ∧
      (1 + u ^ 2 * v + u * v ^ 2 - 3 * (u * v) = 0 → u = 1 ∧ v = 1) := by
  have hp := mul_pos hu hv
  have hr := Real.sq_sqrt hp.le
  have r0 := Real.sqrt_pos.2 hp
  set r := √(u * v)
  have m : 2 * r ≤ u + v :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (u - v)]) (by linarith) |>.2
  have e : 1 + u ^ 2 * v + u * v ^ 2 - 3 * (u * v)
      = (r - 1) ^ 2 * (2 * r + 1) + u * v * (u + v - 2 * r) := by
    linear_combination (3 - 2 * r) * hr
  have a : 0 ≤ (r - 1) ^ 2 * (2 * r + 1) := by positivity
  have b : 0 ≤ u * v * (u + v - 2 * r) := mul_nonneg hp.le (by linarith)
  refine ⟨by linarith, fun h => ?_⟩
  have a0 : (r - 1) ^ 2 * (2 * r + 1) = 0 := by linarith
  have b0 : u * v * (u + v - 2 * r) = 0 := by linarith
  have r1 : r = 1 := by
    rcases mul_eq_zero.1 a0 with c | c
    · linarith [pow_eq_zero_iff (two_ne_zero) |>.1 c]
    · linarith
  have s : u + v = 2 := by
    rcases mul_eq_zero.1 b0 with c | c
    · exact absurd c hp.ne'
    · linarith
  have : (u - v) ^ 2 = 0 := by rw [r1] at hr; nlinarith
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  constructor <;> linarith

/-- The tangent plane of `F` at `(p, q)` lies below, and touches only there. -/
theorem F_tangent {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    2 / p + 2 / q + 3 / (p * q) ≤ F a b + (1 + 1 / q) * a / p ^ 2 + (1 + 1 / p) * b / q ^ 2 ∧
    (2 / p + 2 / q + 3 / (p * q) = F a b + (1 + 1 / q) * a / p ^ 2 + (1 + 1 / p) * b / q ^ 2 →
      a = p ∧ b = q) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ a = p * u := ⟨a / p, by positivity, by field_simp⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 < v ∧ b = q * v := ⟨b / q, by positivity, by field_simp⟩
  obtain ⟨h1, h2⟩ := amgm3 hu hv
  have e : F (p * u) (q * v) + (1 + 1 / q) * (p * u) / p ^ 2 + (1 + 1 / p) * (q * v) / q ^ 2
      - (2 / p + 2 / q + 3 / (p * q)) = (u - 1) ^ 2 / (p * u) + (v - 1) ^ 2 / (q * v)
        + (1 + u ^ 2 * v + u * v ^ 2 - 3 * (u * v)) / (p * q * u * v) := by
    unfold F; field_simp; ring
  have a1 : 0 ≤ (u - 1) ^ 2 / (p * u) := by positivity
  have a2 : 0 ≤ (v - 1) ^ 2 / (q * v) := by positivity
  have hd : 0 < p * q * u * v := by positivity
  have a3 := div_nonneg h1 hd.le
  refine ⟨by linarith, fun h => ?_⟩
  have := h2 ((div_eq_zero_iff.1 (by linarith : (1 + u ^ 2 * v + u * v ^ 2 - 3 * (u * v)) / (p * q * u * v) = 0)).resolve_right hd.ne')
  rw [this.1, this.2]; simp

/-- the tangent inequality of 005 -/
def Tan (x : Fin 5 → ℝ) (i : Fin 5) (p q : ℝ) : Prop :=
  (2 / p + 2 / q + 3 / (p * q)) * defect x ≤
    wt x i + (1 + 1 / q) * wt x (i + 2) / p ^ 2 + (1 + 1 / p) * wt x (i + 3) / q ^ 2

/-- `w i / D = F (w (i+2) / D) (w (i+3) / D)`. -/
theorem Tup.F_eq {x : Fin 5 → ℝ} (h : Tup x) (hD : 0 < defect x) (i : Fin 5) :
    wt x i / defect x = F (wt x (i + 2) / defect x) (wt x (i + 3) / defect x) := by
  have a := h.wt_pos hD (i + 2)
  have b := h.wt_pos hD (i + 3)
  have c := h.www i
  unfold F; field_simp; linear_combination c

theorem Tup.tan {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tan x i p q := by
  have w := h.wt_nonneg
  unfold Tan
  rcases h.defect_nonneg.eq_or_lt with e | hD
  · have := w i; have := w (i + 2); have := w (i + 3)
    rw [← e, mul_zero]; positivity
  · have a := div_pos (h.wt_pos hD (i + 2)) hD
    have b := div_pos (h.wt_pos hD (i + 3)) hD
    have k := (F_tangent hp hq a b).1
    rw [← h.F_eq hD i] at k
    have := mul_le_mul_of_nonneg_right k hD.le
    refine this.trans (le_of_eq ?_)
    field_simp

/-- the second family: `z i · z (i+2) ≥ 1` -/
theorem Tup.tan2 {x : Fin 5 → ℝ} (h : Tup x) (i : Fin 5) {t : ℝ} (ht : 0 < t) :
    2 * t * defect x ≤ wt x i + t ^ 2 * wt x (i + 2) := by
  have a := h.ww i
  have w := h.wt_nonneg
  have hD := h.defect_nonneg
  have : defect x ^ 2 ≤ wt x i * wt x (i + 2) := by nlinarith [mul_nonneg hD (w (i + 1))]
  have w0 := w i
  have w2 := w (i + 2)
  have k1 := mul_le_mul_of_nonneg_left this (sq_nonneg t)
  have k2 := sq_nonneg (wt x i - t ^ 2 * wt x (i + 2))
  exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2

/-! ### 005: the surface -/

noncomputable def pt (p q : ℝ) : Fin 5 → ℝ := fun i => 1 / (1 + surf p q i)

theorem surf_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (i : Fin 5) : 0 < surf p q i := by
  fin_cases i <;> simp [surf] <;> positivity

theorem pt_tup {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : Tup (pt p q) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := surf_pos hp hq i; unfold pt; positivity
  · have := surf_pos hp hq i; unfold pt; rw [div_le_one (by linarith)]; linarith
  · fin_cases i <;> simp [pt, surf] <;> field_simp <;> ring

theorem Tup.defect_pos {x : Fin 5 → ℝ} (h : Tup x) (h1 : ∀ i, x i < 1) : 0 < defect x := by
  rw [h.prod']; exact Finset.prod_pos fun i _ => sub_pos.2 (h1 i)

theorem pt_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (i : Fin 5) : pt p q i < 1 := by
  have := surf_pos hp hq i; unfold pt; rw [div_lt_one (by linarith)]; linarith

theorem Tup.wt_div {x : Fin 5 → ℝ} (h : Tup x) (hD : 0 < defect x) (i : Fin 5) :
    x i = 1 / (1 + wt x i / defect x) := by
  have := h.wt_mul i
  have := h.wt_pos hD i
  field_simp; linarith

theorem pt_wt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (i : Fin 5) :
    wt (pt p q) i = surf p q i * defect (pt p q) := by
  have h := pt_tup hp hq
  have a := h.wt_mul i
  have s := surf_pos hp hq i
  have : pt p q i = 1 / (1 + surf p q i) := rfl
  rw [this] at a
  field_simp at a; linarith

theorem pt_defect {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    defect (pt p q) * (3 + ∑ i, surf p q i) = 1 := by
  have m := mass (pt p q)
  simp only [pt_wt hp hq, ← Finset.sum_mul] at m
  linarith

/-- A tuple is determined by two of its numbers. -/
theorem Tup.eq_pt {x : Fin 5 → ℝ} (h : Tup x) (hD : 0 < defect x) :
    x = pt (wt x 0 / defect x) (wt x 1 / defect x) := by
  have w := h.wt_pos hD
  have z : ∀ i, wt x i / defect x * (wt x (i + 2) / defect x) = 1 + wt x (i + 1) / defect x := fun i => by
    have := h.ww i; field_simp; linear_combination this
  have z0 := z 0
  have z4 := z 4
  have z3 := z 3
  change wt x 0 / defect x * (wt x 2 / defect x) = 1 + wt x 1 / defect x at z0
  change wt x 4 / defect x * (wt x 1 / defect x) = 1 + wt x 0 / defect x at z4
  change wt x 3 / defect x * (wt x 0 / defect x) = 1 + wt x 4 / defect x at z3
  have p0 := div_pos (w 0) hD
  have p1 := div_pos (w 1) hD
  have k2 : wt x 2 / defect x = (1 + wt x 1 / defect x) / (wt x 0 / defect x) := by
    rw [eq_div_iff p0.ne']; linarith
  have k4 : wt x 4 / defect x = (1 + wt x 0 / defect x) / (wt x 1 / defect x) := by
    rw [eq_div_iff p1.ne']; linarith
  have k3 : wt x 3 / defect x = (1 + wt x 0 / defect x + wt x 1 / defect x) /
      (wt x 0 / defect x * (wt x 1 / defect x)) := by
    rw [k4] at z3
    rw [eq_div_iff (mul_pos p0 p1).ne', ← mul_assoc, z3, add_mul, div_mul_cancel₀ _ p1.ne']; ring
  have key : ∀ i, wt x i / defect x = surf (wt x 0 / defect x) (wt x 1 / defect x) i := by
    intro i
    fin_cases i
    · rfl
    · rfl
    · exact k2
    · exact k3
    · exact k4
  funext i
  rw [h.wt_div hD i, key i]; rfl

end Pentagon
