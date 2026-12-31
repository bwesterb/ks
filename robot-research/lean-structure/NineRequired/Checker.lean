import NineRequired.Grid

/-!
# The checker for the grid edges, in natural numbers

On an edge `c = i / 48`, `d = (j + τ) / 48` the interval of `τ` is cut into halves; on each piece a straight line below `D` is given
by its values at the two ends (in units of `1 / MM`), and the overlap bound is compared at the two ends only.
`D ≥ u / MM` is tested by `sin² (π (u / MM - 1/2)) ≤ c d / ((1 - c) (1 - d))` with a Taylor sum; no root and no arctangent is computed.
-/

open Real Set

namespace NineRequired

/-- The unit for values of `D`. -/
def MM : ℕ := 4294967296
/-- `π` lies between `PD / 2 ^ 40` and `PU / 2 ^ 40`. -/
def PD : ℕ := 3454217652357
def PU : ℕ := 3454217652358
/-- `2 ^ 40`. -/
def PQ : ℕ := 1099511627776

def rr : ℕ := 9444732965739290427392
/-- The denominator `17! * 2 ^ (73 * 17)`. -/
def DN : ℕ := 355687428096000 * rr ^ 17

/-- Numerator of the Taylor sum of `sin (A / 2 ^ 73)` with 9 terms, divided by `A`; the denominator is `17! * 2 ^ (73 * 17)`. -/
def sn (q : ℕ) : ℕ :=
  (355687428096000 * rr ^ 16 + q * q * (2964061900800 * rr ^ 12 + q * q * (980179200 * rr ^ 8 + q * q * (57120 * rr ^ 4 + q * q)))) -
    q * (59281238016000 * rr ^ 14 + q * q * (70572902400 * rr ^ 10 + q * q * (8910720 * rr ^ 6 + q * q * (272 * rr ^ 2))))

/-- Is `u / MM ≤ D (X / T) (Y / T)`? -/
def dlo (X Y T u : ℕ) : Bool :=
  Nat.ble (PU * (2 * u - MM)) (PD * MM) &&
    Nat.ble ((PU * (2 * u - MM) * sn (PU * (2 * u - MM) * (PU * (2 * u - MM)))) ^ 2 * ((T - X) * (T - Y)))
      (X * Y * DN ^ 2)

/-- The same; `D ≥ 1/2` always. -/
def pt (X Y T u : ℕ) : Bool := Nat.ble (2 * u) MM || dlo X Y T u

/-- One row at the point `τ = a / R`: `2 MM R` times the bound (1) for `D = d / MM`. -/
def row1 (p v R d : ℕ) : ℕ := (MM * v - p * R * d) + ((2 * MM * v - 2 * MM * p * R) - (MM * v - p * R * d))

/-- All rows. -/
def rows (a R d : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | h :: hs => row1 h.1 ((R - a) * h.2.1 + a * h.2.2) R d + rows a R d hs

/-- The bound at the point `τ = a / R`. -/
def endOK (h : List (ℕ × ℕ × ℕ)) (Q₁ Q₂ a R d : ℕ) : Bool := Nat.ble (rows a R d h) (2 * MM * ((R - a) * Q₁ + a * Q₂))

/-- The certificate of an edge: `c`: constant, `h`: chord, `t`: tangent at the middle, `n`: cut into halves. -/
inductive Tree
  | c (u : ℕ)
  | h (u v : ℕ)
  | t (d u v : ℕ)
  | n (l r : Tree)

/-- `1 / T²`-fold of the second derivative test: `cv (X / T) (y / T) ≤ 0`. -/
def cvNeg (X y T : ℕ) : Bool := Nat.ble (5 * T * y + X * T) (T * T + 4 * y * y + 3 * X * y)
def cvPos (X y T : ℕ) : Bool := Nat.ble (T * T + 4 * y * y + 3 * X * y) (5 * T * y + X * T)

/-- The tangent has slope at most `k₁` and at least `k₂` (per half interval, in units `1 / MM`); arguments for the middle point. -/
def slopeOK (X Y T k₁ k₂ : ℕ) : Bool :=
  Nat.ble (X * T * (MM * PQ) ^ 2) (4 * PD ^ 2 * (Y * (T - X - Y) * (T - Y) ^ 2) * k₁ ^ 2) &&
    Nat.ble (4 * PU ^ 2 * (Y * (T - X - Y) * (T - Y) ^ 2) * k₂ ^ 2) (X * T * (MM * PQ) ^ 2)

/-- The check on `τ ∈ [a / R, (a + 1) / R]`. -/
def ck (h : List (ℕ × ℕ × ℕ)) (i j Q₁ Q₂ : ℕ) : Tree → ℕ → ℕ → Bool
  | .c u, a, R => pt (i * R) (j * R + a) (48 * R) u && (endOK h Q₁ Q₂ a R u && endOK h Q₁ Q₂ (a + 1) R u)
  | .h u v, a, R => Nat.ble 1 i && (Nat.ble (i * R + (j * R + a + 1) + 1) (48 * R) && (cvNeg (i * R) (j * R + a + 1) (48 * R) &&
      (pt (i * R) (j * R + a) (48 * R) u && (pt (i * R) (j * R + a + 1) (48 * R) v &&
        (endOK h Q₁ Q₂ a R u && endOK h Q₁ Q₂ (a + 1) R v)))))
  | .t d u v, a, R => Nat.ble 1 i && (Nat.ble 1 (j * R + a) && (cvPos (i * R) (j * R + a) (48 * R) &&
      (Nat.ble u d && (Nat.ble d v && (Nat.ble v MM && (pt (2 * (i * R)) (2 * (j * R + a) + 1) (2 * (48 * R)) d &&
        (slopeOK (2 * (i * R)) (2 * (j * R + a) + 1) (2 * (48 * R)) (d - u) (v - d) &&
          (endOK h Q₁ Q₂ a R u && endOK h Q₁ Q₂ (a + 1) R v))))))))
  | .n l r, a, R => ck h i j Q₁ Q₂ l (2 * a) (2 * R) && ck h i j Q₁ Q₂ r (2 * a + 1) (2 * R)

/-! ### Soundness -/

-- only for the elaborator: it must not count down from these numbers
attribute [irreducible] MM PD PU PQ rr DN

theorem MM_pos : (0 : ℝ) < MM := by unfold MM; norm_num

theorem pi_lo : (PD : ℝ) / PQ ≤ π := by
  have := pi_gt_d20; unfold PD PQ; rw [div_le_iff₀ (by norm_num)]; norm_num at this ⊢; linarith

theorem pi_hi : π ≤ (PU : ℝ) / PQ := by
  have := pi_lt_d20; unfold PU PQ; rw [le_div_iff₀ (by norm_num)]; norm_num at this ⊢; linarith

theorem cast_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  have h : a ≤ a - b + b := le_tsub_add
  have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast h
  linarith

theorem DN_pos : (0 : ℝ) < (DN : ℕ) := by unfold DN rr; positivity

theorem sin_taylor (t : ℝ) (ht : 0 ≤ t) : sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800
    + t ^ 13 / 6227020800 - t ^ 15 / 1307674368000 + t ^ 17 / 355687428096000 := by
  have h := (CapCircles.taylor 8).2 t ht
  simp only [CapCircles.sinSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

theorem sin_poly (y r : ℝ) (hy : 0 ≤ y) (hr : 0 < r) : sin (y / r) * (355687428096000 * r ^ 17) ≤
    y * ((355687428096000 * r ^ 16 + (y * y) * (y * y) * (2964061900800 * r ^ 12 +
      (y * y) * (y * y) * (980179200 * r ^ 8 + (y * y) * (y * y) * (57120 * r ^ 4 + (y * y) * (y * y))))) -
      (y * y) * (59281238016000 * r ^ 14 + (y * y) * (y * y) * (70572902400 * r ^ 10 + (y * y) * (y * y) *
        (8910720 * r ^ 6 + (y * y) * (y * y) * (272 * r ^ 2))))) := by
  refine (mul_le_mul_of_nonneg_right (sin_taylor (y / r) (by positivity)) (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

theorem sin_le (A : ℕ) : sin ((A : ℝ) / 2 ^ 73) ≤ ((A * sn (A * A) : ℕ) : ℝ) / ((DN : ℕ) : ℝ) := by
  have h := sin_poly (A : ℝ) (2 ^ 73) (Nat.cast_nonneg A) (by positivity)
  have hr : (rr : ℝ) = 2 ^ 73 := by unfold rr; norm_num
  have hc : ((DN : ℕ) : ℝ) = 355687428096000 * (2 ^ 73) ^ 17 := by
    unfold DN; rw [Nat.cast_mul, Nat.cast_pow, hr]; norm_num only [Nat.cast_ofNat]
  rw [hc, le_div_iff₀ (by positivity)]
  refine h.trans ?_
  rw [Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg A)
  have := cast_sub_ge (355687428096000 * rr ^ 16 + (A * A) * (A * A) * (2964061900800 * rr ^ 12 +
      (A * A) * (A * A) * (980179200 * rr ^ 8 + (A * A) * (A * A) * (57120 * rr ^ 4 + (A * A) * (A * A)))))
      ((A * A) * (59281238016000 * rr ^ 14 + (A * A) * (A * A) * (70572902400 * rr ^ 10 + (A * A) * (A * A) *
        (8910720 * rr ^ 6 + (A * A) * (A * A) * (272 * rr ^ 2)))))
  refine le_trans (le_of_eq ?_) this
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, hr, Nat.cast_ofNat]

theorem dlo_sound {X Y T u : ℕ} (hX : 0 < X) (hY : 0 < Y) (hT : X + Y < T) (h : dlo X Y T u = true) :
    (u : ℝ) / MM ≤ D (X / T) (Y / T) := by
  unfold dlo at h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hM := MM_pos
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hT' : (X : ℝ) + Y < T := by exact_mod_cast hT
  set A := PU * (2 * u - MM) with hA
  have half : (1 : ℝ) / 2 ≤ D (X / T) (Y / T) := D_ge_half _ _
  by_contra hcon
  push Not at hcon
  -- `h = u / MM - 1/2`, `e = D - 1/2`
  set δ := D (X / T) (Y / T) with hδ
  have q40 : (PQ : ℝ) = 2 ^ 40 := by unfold PQ; norm_num
  have qM : (MM : ℝ) = 2 ^ 32 := by unfold MM; norm_num
  have a1 : π * ((u : ℝ) / MM - 1 / 2) ≤ (A : ℝ) / 2 ^ 73 := by
    have e1 : (2 * u : ℝ) - MM ≤ ((2 * u - MM : ℕ) : ℝ) := by have := cast_sub_ge (2 * u) MM; push_cast at this ⊢; linarith
    have e2 : (A : ℝ) / 2 ^ 73 = (PU : ℝ) / PQ * (((2 * u - MM : ℕ) : ℝ) / (2 * MM)) := by
      rw [hA, q40, qM]; push_cast; field_simp
    rw [e2]
    have e3 : (u : ℝ) / MM - 1 / 2 ≤ ((2 * u - MM : ℕ) : ℝ) / (2 * MM) := by
      rw [le_div_iff₀ (by positivity)]
      have : ((u : ℝ) / MM - 1 / 2) * (2 * MM) = 2 * u - MM := by field_simp
      rw [this]; exact e1
    exact mul_le_mul pi_hi e3 (by linarith) (by positivity)
  have a2 : (A : ℝ) / 2 ^ 73 ≤ π / 2 := by
    have e1 : (A : ℝ) ≤ PD * MM := by exact_mod_cast h1
    refine le_trans ?_ (div_le_div_of_nonneg_right pi_lo zero_le_two)
    rw [q40, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [qM] at e1
    nlinarith
  have s1 : sin (π * (δ - 1 / 2)) < sin ((A : ℝ) / 2 ^ 73) := by
    refine sin_lt_sin_of_lt_of_le_pi_div_two ?_ a2 ?_
    · have := mul_nonneg pi_pos.le (sub_nonneg.2 half)
      linarith [pi_pos]
    · refine lt_of_lt_of_le ?_ a1
      exact mul_lt_mul_of_pos_left (by linarith) pi_pos
  have s0 : 0 ≤ sin (π * (δ - 1 / 2)) := by
    refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (by linarith)) ?_
    have := D_le_one (X / T : ℝ) (Y / T)
    nlinarith [pi_pos]
  have s2 := s1.trans_le (sin_le A)
  -- the exact value
  have x1 : (0 : ℝ) < 1 - X / T := by rw [sub_pos, div_lt_one hT0]; linarith
  have y1 : (0 : ℝ) < 1 - Y / T := by rw [sub_pos, div_lt_one hT0]; linarith
  have c1 := cos_D (c := X / T) (d := Y / T) (by positivity) (by positivity) (by rw [← add_div, div_le_one hT0]; linarith)
  have c2 : cos (π * δ) = -sin (π * (δ - 1 / 2)) := by
    rw [← cos_add_pi_div_two]; congr 1; ring
  rw [← hδ, c2] at c1
  have c3 : sin (π * (δ - 1 / 2)) ^ 2 * ((1 - X / T) * (1 - Y / T)) = X / T * (Y / T) := by
    have := congrArg (fun z => z ^ 2) c1
    simp only [neg_mul, neg_sq, mul_pow] at this
    rwa [sq_sqrt x1.le, sq_sqrt y1.le, sq_sqrt (by positivity), sq_sqrt (by positivity)] at this
  have c4 := pow_lt_pow_left₀ s2 s0 two_ne_zero
  have c5 := mul_lt_mul_of_pos_right c4 (mul_pos x1 y1)
  have hDN := DN_pos
  rw [c3, div_pow] at c5
  have c5 := mul_lt_mul_of_pos_right c5 (pow_pos hDN 2)
  rw [show ∀ a b : ℝ, a / ((DN : ℕ) : ℝ) ^ 2 * b * ((DN : ℕ) : ℝ) ^ 2 = a * b from fun a b => by field_simp] at c5
  have tx : ((T - X : ℕ) : ℝ) = T - X := by rw [Nat.cast_sub (by omega)]
  have ty : ((T - Y : ℕ) : ℝ) = T - Y := by rw [Nat.cast_sub (by omega)]
  have h3 : (((A * sn (A * A)) ^ 2 : ℕ) : ℝ) * (((T : ℝ) - X) * (T - Y)) ≤ X * Y * ((DN : ℕ) : ℝ) ^ 2 := by
    rw [← tx, ← ty]; exact_mod_cast h2
  have h4 : (T : ℝ) ^ 2 * (X / T * (Y / T) * ((DN : ℕ) : ℝ) ^ 2) =
      X * Y * ((DN : ℕ) : ℝ) ^ 2 := by field_simp
  have h5 : (T : ℝ) ^ 2 * (((A * sn (A * A) : ℕ) : ℝ) ^ 2 * ((1 - X / T) * (1 - Y / T))) =
      (((A * sn (A * A)) ^ 2 : ℕ) : ℝ) * (((T : ℝ) - X) * (T - Y)) := by push_cast; field_simp
  have h6 := mul_lt_mul_of_pos_left c5 (show (0 : ℝ) < (T : ℝ) ^ 2 by positivity)
  rw [h4, h5] at h6
  linarith

theorem pt_sound {X Y T u : ℕ} (hT : X + Y < T) (h : pt X Y T u = true) : (u : ℝ) / MM ≤ D (X / T) (Y / T) := by
  have hM := MM_pos
  have low : 2 * u ≤ MM → (u : ℝ) / MM ≤ D (X / T) (Y / T) := by
    intro h
    refine le_trans ?_ (D_ge_half _ _)
    have : (2 : ℝ) * u ≤ MM := by exact_mod_cast h
    rw [div_le_iff₀ hM]; linarith
  unfold pt at h
  rw [Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with h | h
  · exact low h
  · by_cases h2 : 2 * u ≤ MM
    · exact low h2
    · -- then `X`, `Y` are positive
      have h' := h
      unfold dlo at h'
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h'
      have key : 0 < X * Y := by
        by_contra hcon
        have hz : X * Y = 0 := by omega
        have h3 := h'.2
        rw [hz, zero_mul] at h3
        have hA : 0 < PU * (2 * u - MM) := Nat.mul_pos (by unfold PU; norm_num) (by omega)
        have hs := sin_le (PU * (2 * u - MM))
        have hp : 0 < sin (((PU * (2 * u - MM) : ℕ) : ℝ) / 2 ^ 73) := by
          refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
          have e1 : ((PU * (2 * u - MM) : ℕ) : ℝ) ≤ PD * MM := by exact_mod_cast h'.1
          have e2 := pi_lo
          have q40 : (PQ : ℝ) = 2 ^ 40 := by unfold PQ; norm_num
          have qM : (MM : ℝ) = 2 ^ 32 := by unfold MM; norm_num
          rw [q40, div_le_iff₀ (by positivity)] at e2
          rw [qM] at e1
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [pi_pos]
        have hn : 0 < PU * (2 * u - MM) * sn (PU * (2 * u - MM) * (PU * (2 * u - MM))) := by
          by_contra hc
          rw [Nat.eq_zero_of_not_pos hc] at hs
          simp only [Nat.cast_zero, zero_div] at hs
          linarith
        have h4 : 0 < (PU * (2 * u - MM) * sn (PU * (2 * u - MM) * (PU * (2 * u - MM)))) ^ 2 * ((T - X) * (T - Y)) :=
          Nat.mul_pos (pow_pos hn 2) (Nat.mul_pos (by omega) (by omega))
        omega
      exact dlo_sound (Nat.pos_of_mul_pos_right key |> fun _ => Nat.pos_of_ne_zero (by rintro rfl; simp at key))
        (Nat.pos_of_ne_zero (by rintro rfl; simp at key)) hT h

/-- The sum of the bounds (1) over a list of rows. -/
noncomputable def lsum (h : List (ℕ × ℕ × ℕ)) (τ δ : ℝ) : ℝ :=
  (h.map fun q => ovl q.1 ((1 - τ) * q.2.1 + τ * q.2.2) δ).sum

theorem row1_ge {p v R d : ℕ} (hR : 0 < R) : 2 * MM * R * ovl p ((v : ℝ) / R) ((d : ℝ) / MM) ≤ (row1 p v R d : ℝ) := by
  have hM := MM_pos
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have b1 : (MM * v : ℝ) - p * R * d ≤ (row1 p v R d : ℝ) := by
    have := cast_sub_ge (MM * v) (p * R * d)
    have h2 : MM * v - p * R * d ≤ row1 p v R d := Nat.le_add_right _ _
    have h2 : ((MM * v - p * R * d : ℕ) : ℝ) ≤ (row1 p v R d : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith
  have b2 : (2 * MM * v : ℝ) - 2 * MM * p * R ≤ (row1 p v R d : ℝ) := by
    have := cast_sub_ge (2 * MM * v) (2 * MM * p * R)
    have h2 : 2 * MM * v - 2 * MM * p * R ≤ row1 p v R d := by unfold row1; omega
    have h2 : ((2 * MM * v - 2 * MM * p * R : ℕ) : ℝ) ≤ (row1 p v R d : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith
  unfold ovl
  rw [mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity)]
  refine max_le (by simp) (max_le (le_trans (le_of_eq ?_) b1) (le_trans (le_of_eq ?_) b2)) <;> field_simp

theorem rows_ge {a R d : ℕ} (hR : 0 < R) (ha : a ≤ R) (h : List (ℕ × ℕ × ℕ)) :
    2 * MM * R * lsum h ((a : ℝ) / R) ((d : ℝ) / MM) ≤ (rows a R d h : ℝ) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  induction h with
  | nil => simp [lsum, rows]
  | cons q h ih =>
    have := row1_ge (p := q.1) (v := (R - a) * q.2.1 + a * q.2.2) (d := d) hR
    have e : (((R - a) * q.2.1 + a * q.2.2 : ℕ) : ℝ) / R = (1 - (a : ℝ) / R) * q.2.1 + (a : ℝ) / R * q.2.2 := by
      push_cast [Nat.cast_sub ha]; field_simp
    rw [e] at this
    unfold lsum at ih ⊢
    rw [List.map_cons, List.sum_cons, mul_add]
    simp only [rows, Nat.cast_add]
    exact add_le_add this ih

theorem endOK_sound {h : List (ℕ × ℕ × ℕ)} {Q₁ Q₂ a R d : ℕ} (hR : 0 < R) (ha : a ≤ R) (hk : endOK h Q₁ Q₂ a R d = true) :
    lsum h ((a : ℝ) / R) ((d : ℝ) / MM) ≤ (1 - (a : ℝ) / R) * Q₁ + (a : ℝ) / R * Q₂ := by
  have hM := MM_pos
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  unfold endOK at hk
  rw [Nat.ble_eq] at hk
  have h1 : (rows a R d h : ℝ) ≤ ((2 * MM * ((R - a) * Q₁ + a * Q₂) : ℕ) : ℝ) := by exact_mod_cast hk
  have h2 := (rows_ge hR ha h).trans h1
  have e : ((2 * MM * ((R - a) * Q₁ + a * Q₂) : ℕ) : ℝ) = 2 * MM * R * ((1 - (a : ℝ) / R) * Q₁ + (a : ℝ) / R * Q₂) := by
    push_cast [Nat.cast_sub ha]; field_simp
  rw [e] at h2
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- Two ends and a straight line below `D` suffice. -/
theorem line_sound {h : List (ℕ × ℕ × ℕ)} {Q₁ Q₂ a R u v : ℕ} (ha : a < R) (hu : endOK h Q₁ Q₂ a R u = true)
    (hv : endOK h Q₁ Q₂ (a + 1) R v = true) {μ δ : ℝ} (m0 : 0 ≤ μ) (m1 : μ ≤ 1)
    (hδ : (1 - μ) * ((u : ℝ) / MM) + μ * ((v : ℝ) / MM) ≤ δ) :
    lsum h ((a + μ) / R) δ ≤ (1 - (a + μ) / R) * Q₁ + (a + μ) / R * Q₂ := by
  have hR : 0 < R := by omega
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 := endOK_sound hR ha.le hu
  have h2 := endOK_sound hR (by omega : a + 1 ≤ R) hv
  have key : lsum h ((a + μ) / R) δ ≤ (1 - μ) * lsum h ((a : ℝ) / R) ((u : ℝ) / MM) + μ * lsum h (((a + 1 : ℕ) : ℝ) / R) ((v : ℝ) / MM) := by
    clear h1 h2 hu hv
    induction h with
    | nil => simp [lsum]
    | cons q h ih =>
      unfold lsum at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      have := ovl_comb (p := q.1) (s₁ := (1 - (a : ℝ) / R) * q.2.1 + (a : ℝ) / R * q.2.2)
        (s₂ := (1 - ((a + 1 : ℕ) : ℝ) / R) * q.2.1 + ((a + 1 : ℕ) : ℝ) / R * q.2.2) (Nat.cast_nonneg _) (sub_nonneg.2 m1) m0 (by ring) hδ
      have e : (1 - μ) * ((1 - (a : ℝ) / R) * q.2.1 + (a : ℝ) / R * q.2.2) +
          μ * ((1 - ((a + 1 : ℕ) : ℝ) / R) * q.2.1 + ((a + 1 : ℕ) : ℝ) / R * q.2.2) =
          (1 - (a + μ) / R) * q.2.1 + (a + μ) / R * q.2.2 := by push_cast; field_simp; ring
      rw [e] at this
      linarith
  refine key.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 m1)) (mul_le_mul_of_nonneg_left h2 m0)).trans (le_of_eq ?_))
  push_cast; field_simp; ring

theorem cv_eq {X y T : ℕ} (hT : 0 < T) : (T : ℝ) ^ 2 * cv (X / T) (y / T) =
    ((5 * T * y + X * T : ℕ) : ℝ) - ((T * T + 4 * y * y + 3 * X * y : ℕ) : ℝ) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  unfold cv; push_cast; field_simp; ring

theorem slope_sound {X Y T k₁ k₂ : ℕ} (hX : 0 < X) (hY : 0 < Y) (hT : X + Y < T) (h : slopeOK X Y T k₁ k₂ = true) :
    DK (X / T) (Y / T) / T ≤ (k₁ : ℝ) / MM ∧ (k₂ : ℝ) / MM ≤ DK (X / T) (Y / T) / T := by
  have hM := MM_pos
  have hP : (0 : ℝ) < PQ := by unfold PQ; norm_num
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hT' : (X : ℝ) + Y < T := by exact_mod_cast hT
  unfold slopeOK at h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  have t1 : ((T - X - Y : ℕ) : ℝ) = T - X - Y := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have t2 : ((T - Y : ℕ) : ℝ) = T - Y := by rw [Nat.cast_sub (by omega)]
  set Z : ℝ := Y * (T - X - Y) * (T - Y) ^ 2 with hZ
  have Zpos : 0 < Z := mul_pos (mul_pos hY' (by linarith)) (pow_pos (by linarith) 2)
  have h1 : (X : ℝ) * T * (MM * PQ) ^ 2 ≤ 4 * PD ^ 2 * Z * k₁ ^ 2 := by rw [hZ, ← t1, ← t2]; exact_mod_cast h.1
  have h2 : 4 * PU ^ 2 * Z * k₂ ^ 2 ≤ (X : ℝ) * T * (MM * PQ) ^ 2 := by rw [hZ, ← t1, ← t2]; exact_mod_cast h.2
  have e : (DK (X / T) (Y / T) / T) ^ 2 * (4 * π ^ 2 * Z) = X * T := by
    rw [DK_eq (by positivity) (by positivity) (by rw [← add_div, div_lt_one hT0]; linarith)]
    have hh0 : 0 < hh (X / T : ℝ) (Y / T) := by
      have : hh (X / T : ℝ) (Y / T) = Z / T ^ 4 := by unfold hh; rw [hZ]; field_simp
      rw [this]; positivity
    rw [div_pow, div_pow, sq_sqrt (by positivity)]
    have : hh (X / T : ℝ) (Y / T) = Z / T ^ 4 := by unfold hh; rw [hZ]; field_simp
    rw [this]
    have := pi_pos
    field_simp
    try norm_num
  have K0 : 0 ≤ DK (X / T : ℝ) (Y / T) / T := by
    refine div_nonneg ?_ hT0.le
    unfold DK
    exact div_nonneg (sqrt_nonneg _) (mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one hT0]; linarith))
  set K := DK (X / T : ℝ) (Y / T) / T
  have p1 := pi_lo
  have p2 := pi_hi
  have hπ := pi_pos
  rw [div_le_iff₀ hP] at p1
  rw [le_div_iff₀ hP] at p2
  have p1' : (PD : ℝ) ^ 2 ≤ π ^ 2 * PQ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) p1 2
  have p2' : π ^ 2 * PQ ^ 2 ≤ (PU : ℝ) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) p2 2
  constructor
  · rw [le_div_iff₀ hM]
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    have h3 : (K * MM) ^ 2 * (4 * π ^ 2 * PQ ^ 2 * Z) ≤ (k₁ : ℝ) ^ 2 * (4 * π ^ 2 * PQ ^ 2 * Z) := by
      calc (K * MM) ^ 2 * (4 * π ^ 2 * PQ ^ 2 * Z) = K ^ 2 * (4 * π ^ 2 * Z) * (MM * PQ) ^ 2 := by ring
        _ = (X : ℝ) * T * (MM * PQ) ^ 2 := by rw [e]
        _ ≤ _ := h1
        _ = (PD : ℝ) ^ 2 * (4 * Z * k₁ ^ 2) := by ring
        _ ≤ π ^ 2 * PQ ^ 2 * (4 * Z * k₁ ^ 2) := mul_le_mul_of_nonneg_right p1' (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  · rw [div_le_iff₀ hM]
    refine le_of_sq_le_sq ?_ (mul_nonneg K0 hM.le)
    have h3 : (k₂ : ℝ) ^ 2 * (4 * π ^ 2 * PQ ^ 2 * Z) ≤ (K * MM) ^ 2 * (4 * π ^ 2 * PQ ^ 2 * Z) := by
      calc (k₂ : ℝ) ^ 2 * (4 * π ^ 2 * PQ ^ 2 * Z) = π ^ 2 * PQ ^ 2 * (4 * Z * k₂ ^ 2) := by ring
        _ ≤ (PU : ℝ) ^ 2 * (4 * Z * k₂ ^ 2) := mul_le_mul_of_nonneg_right p2' (by positivity)
        _ = 4 * PU ^ 2 * Z * k₂ ^ 2 := by ring
        _ ≤ _ := h2
        _ = K ^ 2 * (4 * π ^ 2 * Z) * (MM * PQ) ^ 2 := by rw [e]
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 (by positivity)

/-- **The checker is right.** -/
theorem ck_sound {h : List (ℕ × ℕ × ℕ)} {i j Q₁ Q₂ : ℕ} (hij : i + j + 1 ≤ 48) (T : Tree) :
    ∀ a R : ℕ, a < R → ck h i j Q₁ Q₂ T a R = true → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      lsum h ((a + μ) / R) (D ((i : ℝ) / 48) ((j + (a + μ) / R) / 48)) ≤ (1 - (a + μ) / R) * Q₁ + (a + μ) / R * Q₂ := by
  have hM := MM_pos
  induction T with
  | n l r ihl ihr =>
    intro a R ha hk μ m0 m1
    have hR' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    simp only [ck, Bool.and_eq_true] at hk
    rcases le_total μ (1 / 2) with h | h
    · have := ihl (2 * a) (2 * R) (by omega) hk.1 (2 * μ) (by linarith) (by linarith)
      have e : (((2 * a : ℕ) : ℝ) + 2 * μ) / ((2 * R : ℕ) : ℝ) = (a + μ) / R := by push_cast; field_simp
      rwa [e] at this
    · have := ihr (2 * a + 1) (2 * R) (by omega) hk.2 (2 * μ - 1) (by linarith) (by linarith)
      have e : (((2 * a + 1 : ℕ) : ℝ) + (2 * μ - 1)) / ((2 * R : ℕ) : ℝ) = (a + μ) / R := by push_cast; field_simp; ring
      rwa [e] at this
  | c u =>
    intro a R ha hk μ m0 m1
    have hR' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    simp only [ck, Bool.and_eq_true] at hk
    have b : i * R + (j * R + a) < 48 * R := by nlinarith
    have p := pt_sound b hk.1
    have ar : ((a : ℝ) + μ) / R ≤ 1 := by
      rw [div_le_one hR']; have : (a : ℝ) + 1 ≤ R := by exact_mod_cast ha
      linarith
    refine line_sound ha hk.2.1 hk.2.2 m0 m1 ?_
    have e1 : ((i * R : ℕ) : ℝ) / ((48 * R : ℕ) : ℝ) = i / 48 := by push_cast; field_simp
    have e2 : ((j * R + a : ℕ) : ℝ) / ((48 * R : ℕ) : ℝ) = (j + (a : ℝ) / R) / 48 := by push_cast; field_simp
    rw [e1, e2] at p
    have q := D_mono (c := (i : ℝ) / 48) (d₁ := (j + (a : ℝ) / R) / 48) (d₂ := (j + (a + μ) / R) / 48) (by positivity) (by positivity)
      (by gcongr; linarith) (by
        have : (i : ℝ) + j + 1 ≤ 48 := by exact_mod_cast hij
        rw [← add_div, div_le_one (by norm_num)]; linarith)
    linarith
  | h u v =>
    intro a R ha hk μ m0 m1
    have hR' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    simp only [ck, Bool.and_eq_true, Nat.ble_eq] at hk
    obtain ⟨hi, hs, hc, hu, hv, k1, k2⟩ := hk
    refine line_sound ha k1 k2 m0 m1 ?_
    have hTT : 0 < 48 * R := by omega
    have hTr : (0 : ℝ) < ((48 * R : ℕ) : ℝ) := by exact_mod_cast hTT
    have p1 := pt_sound (by omega) hu
    have p2 := pt_sound (by omega) hv
    have e1 : ((i * R : ℕ) : ℝ) / ((48 * R : ℕ) : ℝ) = i / 48 := by push_cast; field_simp
    have cvn : cv ((i * R : ℕ) / (48 * R : ℕ) : ℝ) ((j * R + a + 1 : ℕ) / (48 * R : ℕ) : ℝ) ≤ 0 := by
      have := cv_eq (X := i * R) (y := j * R + a + 1) hTT
      unfold cvNeg at hc
      rw [Nat.ble_eq] at hc
      have hc : ((5 * (48 * R) * (j * R + a + 1) + i * R * (48 * R) : ℕ) : ℝ) ≤
        ((48 * R * (48 * R) + 4 * (j * R + a + 1) * (j * R + a + 1) + 3 * (i * R) * (j * R + a + 1) : ℕ) : ℝ) := by exact_mod_cast hc
      by_contra hcon
      push Not at hcon
      have := mul_pos (pow_pos hTr 2) hcon
      linarith
    have hip : (0 : ℝ) < i := by exact_mod_cast hi
    have := D_chord (c := ((i * R : ℕ) : ℝ) / (48 * R : ℕ)) (a := ((j * R + a : ℕ) : ℝ) / (48 * R : ℕ))
      (b := ((j * R + a + 1 : ℕ) : ℝ) / (48 * R : ℕ)) (by rw [e1]; positivity) (by positivity)
      (div_le_div_of_nonneg_right (by push_cast; linarith) hTr.le) (by
        rw [← add_div, div_lt_one hTr]; exact_mod_cast hs) cvn (sub_nonneg.2 m1) m0 (by ring)
    refine le_trans ?_ (this.trans (le_of_eq ?_))
    · exact add_le_add (mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 m1)) (mul_le_mul_of_nonneg_left p2 m0)
    · rw [e1]; congr 1; push_cast; field_simp; ring
  | t d u v =>
    intro a R ha hk μ m0 m1
    have hR' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    simp only [ck, Bool.and_eq_true, Nat.ble_eq] at hk
    obtain ⟨hi, hj, hc, hud, hdv, hvM, hd, hs, k1, k2⟩ := hk
    refine line_sound ha k1 k2 m0 m1 ?_
    have hTT : 0 < 48 * R := by omega
    have hTr : (0 : ℝ) < ((48 * R : ℕ) : ℝ) := by exact_mod_cast hTT
    have b : i * R + (j * R + a) + 1 ≤ 48 * R := by nlinarith
    have pd := pt_sound (by omega) hd
    have hip : (0 : ℝ) < i := by exact_mod_cast hi
    have hiR : 0 < i * R := Nat.mul_pos hi (by omega)
    have ⟨s1, s2⟩ := slope_sound (by omega) (by omega) (by omega) hs
    have e1 : ((2 * (i * R) : ℕ) : ℝ) / ((2 * (48 * R) : ℕ) : ℝ) = i / 48 := by push_cast; field_simp
    have e2 : ((2 * (j * R + a) + 1 : ℕ) : ℝ) / ((2 * (48 * R) : ℕ) : ℝ) = (j + (a + 1 / 2) / R) / 48 := by push_cast; field_simp; ring
    have e3 : ((i * R : ℕ) : ℝ) / ((48 * R : ℕ) : ℝ) = i / 48 := by push_cast; field_simp
    have e4 : ((j * R + a : ℕ) : ℝ) / ((48 * R : ℕ) : ℝ) = (j + a / R) / 48 := by push_cast; field_simp
    rw [e1, e2] at pd s1 s2
    have cvp : 0 ≤ cv ((i : ℝ) / 48) ((j + a / R) / 48) := by
      have := cv_eq (X := i * R) (y := j * R + a) hTT
      rw [e3, e4] at this
      unfold cvPos at hc
      rw [Nat.ble_eq] at hc
      have hc : ((48 * R * (48 * R) + 4 * (j * R + a) * (j * R + a) + 3 * (i * R) * (j * R + a) : ℕ) : ℝ) ≤
        ((5 * (48 * R) * (j * R + a) + i * R * (48 * R) : ℕ) : ℝ) := by exact_mod_cast hc
      by_contra hcon
      push Not at hcon
      have := mul_neg_of_pos_of_neg (pow_pos hTr 2) hcon
      linarith
    have ku : ((d - u : ℕ) : ℝ) = d - u := by rw [Nat.cast_sub hud]
    have kv : ((v - d : ℕ) : ℝ) = v - d := by rw [Nat.cast_sub hdv]
    rw [ku, sub_div] at s1
    rw [kv, sub_div] at s2
    have b' : (i : ℝ) + (j + (a + 1) / R) ≤ 48 := by
      have h0 : (i : ℝ) * R + (j * R + a) + 1 ≤ 48 * R := by exact_mod_cast b
      have h2 : ((i : ℝ) + (j + (a + 1) / R)) * R ≤ 48 * R := by
        have : ((i : ℝ) + (j + (a + 1) / R)) * R = i * R + (j * R + a) + 1 := by field_simp; ring
        rw [this]; exact h0
      exact le_of_mul_le_mul_right h2 hR'
    have mono : ∀ s t : ℝ, s < t → (j + (a + s) / R) / 48 < (j + (a + t) / R) / 48 := fun s t h => by gcongr
    have aR : 0 < (j + (a : ℝ) / R) / 48 := by rw [← e4]; exact div_pos (by exact_mod_cast hj) hTr
    have m2 := mono (1 / 2) 1 (by norm_num)
    rcases lt_or_ge ((i : ℝ) / 48 + (j + (a + μ) / R) / 48) 1 with hlt | hge
    · have T := D_tangent (c := (i : ℝ) / 48) (a := (j + a / R) / 48) (m := (j + (a + 1 / 2) / R) / 48) (y := (j + (a + μ) / R) / 48)
        (by positivity) aR (by gcongr; linarith) (by linarith) (by gcongr; linarith) hlt cvp
      refine le_trans ?_ T
      have e5 : (j + (a + μ) / R) / 48 - (j + (a + 1 / 2) / R) / 48 = (2 * μ - 1) / ((2 * (48 * R) : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [e5, mul_div_left_comm (DK _ _)]
      generalize DK ((i : ℝ) / 48) ((j + (a + 1 / 2) / R) / 48) / ((2 * (48 * R) : ℕ) : ℝ) = K at s1 s2
      generalize D ((i : ℝ) / 48) ((j + (a + 1 / 2) / R) / 48) = δ at pd
      nlinarith [mul_nonneg m0 (sub_nonneg.2 s2), mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 s1)]
    · -- the end `c + d = 1`
      have hμ : μ = 1 := by
        by_contra hne
        have := mono μ 1 (lt_of_le_of_ne m1 hne)
        linarith
      subst hμ
      have := D_one (c := (i : ℝ) / 48) (d := (j + (a + 1) / R) / 48) (by linarith) (by positivity) (by positivity)
      rw [this, sub_self, zero_mul, zero_add, one_mul, div_le_one hM]
      exact_mod_cast hvM

end NineRequired
