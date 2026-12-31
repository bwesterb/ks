import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Minkowski's inequality for two pentagons with the same directions of the sides

Five vectors `(X k, Y k)` with sum zero, in convex order (`0 < cr k (k+1)`, one turn round the origin).  They are the outer normals of a pentagon `Q` with
sides of the same lengths; `qq` is twice its area.  `g` gives the half-planes `X k * a + Y k * b ≤ g k`; `len g k` is the length of the side number `k` of
the polygon that they cut out, divided by the length of `(X k, Y k)`; twice the area is `∑ g k * len g k`.
`minkowski`: `(∑ g k * len g k) * qq ≤ (∑ g k)²`.  Proof: up to a translation and a multiple of `Q`, three of the five numbers `g` are `0`.
-/

namespace TwentyFiveExtra

/-- The determinant of the vectors `i`, `j`. -/
def cr (X Y : Fin 5 → ℝ) (i j : Fin 5) : ℝ := X i * Y j - Y i * X j

/-- The length of the side `k`, divided by the length of its normal. -/
noncomputable def len (X Y g : Fin 5 → ℝ) (k : Fin 5) : ℝ :=
  (g (k + 1) * cr X Y (k - 1) k + g (k - 1) * cr X Y k (k + 1) - g k * cr X Y (k - 1) (k + 1)) / (cr X Y (k - 1) k * cr X Y k (k + 1))

/-- Twice the area of the pentagon with the sides `(X k, Y k)`. -/
def qq (X Y : Fin 5 → ℝ) : ℝ := cr X Y 0 1 + cr X Y 0 2 + cr X Y 0 3 + cr X Y 1 2 + cr X Y 1 3 + cr X Y 2 3

variable {X Y : Fin 5 → ℝ}

lemma sum_shift (f : Fin 5 → ℝ) (j : Fin 5) : ∑ k, f (k + j) = ∑ k, f k := Equiv.sum_comp (Equiv.addRight j) f

/-- The value of an atom identity: three zeros. -/
lemma atoms {D0 D1 D3 D4 E0 E1 E4 q q0 a b c : ℝ} (d0 : 0 < D0) (d1 : 0 < D1) (d3 : 0 < D3) (d4 : 0 < D4) (e1 : 0 ≤ E1) (e4 : 0 ≤ E4)
    (h1 : q = q0 + D1 + D3) (h2 : q0 = D0 + E1) (h3 : q0 = D4 + E4)
    (h4 : q0 ^ 2 * E0 + D0 * D4 * (q0 - D1 - D3) = D1 * E1 * D4 + D3 * E4 * D0) :
    (-(a ^ 2 * E0 / (D4 * D0)) - b ^ 2 * E1 / (D0 * D1) - c ^ 2 * E4 / (D3 * D4) + 2 * a * b / D0 + 2 * a * c / D4) * q ≤ (a + b + c) ^ 2 := by
  have p0 : 0 < q0 := by linarith
  have pq : 0 < q := by linarith
  have key : (a + b + c) ^ 2 - (-(a ^ 2 * E0 / (D4 * D0)) - b ^ 2 * E1 / (D0 * D1) - c ^ 2 * E4 / (D3 * D4) + 2 * a * b / D0 + 2 * a * c / D4) * q =
      ((b - a / q0 * D1) + (c - a / q0 * D3)) ^ 2 + q * ((b - a / q0 * D1) ^ 2 * E1 / (D0 * D1) + (c - a / q0 * D3) ^ 2 * E4 / (D3 * D4)) := by
    have e0 : E0 = (D1 * E1 * D4 + D3 * E4 * D0 - D0 * D4 * (q0 - D1 - D3)) / q0 ^ 2 := by field_simp; linarith
    have e1' : E1 = q0 - D0 := by linarith
    have e4' : E4 = q0 - D4 := by linarith
    rw [e0, e1', e4', h1]; field_simp; ring
  have : 0 ≤ ((b - a / q0 * D1) + (c - a / q0 * D3)) ^ 2 + q * ((b - a / q0 * D1) ^ 2 * E1 / (D0 * D1) + (c - a / q0 * D3) ^ 2 * E4 / (D3 * D4)) := by positivity
  linarith

/-- The corner between the sides `k` and `k + 1`. -/
noncomputable def pX (Y : Fin 5 → ℝ) (X g : Fin 5 → ℝ) (k : Fin 5) : ℝ := (Y (k + 1) * g k - Y k * g (k + 1)) / cr X Y k (k + 1)
noncomputable def pY (Y : Fin 5 → ℝ) (X g : Fin 5 → ℝ) (k : Fin 5) : ℝ := (X k * g (k + 1) - X (k + 1) * g k) / cr X Y k (k + 1)

lemma step (hD : ∀ k, 0 < cr X Y k (k + 1)) (g : Fin 5 → ℝ) (k : Fin 5) :
    pX Y X g k - pX Y X g (k - 1) = -(Y k * len X Y g k) ∧ pY Y X g k - pY Y X g (k - 1) = X k * len X Y g k := by
  have h1 := (hD k).ne'
  have h2 := (hD (k - 1)).ne'
  unfold pX pY len
  rw [sub_add_cancel] at *
  unfold cr at *
  generalize X (k - 1) = x0 at *; generalize Y (k - 1) = y0 at *; generalize X (k + 1) = x2 at *; generalize Y (k + 1) = y2 at *
  generalize X k = x1 at *; generalize Y k = y1 at *; generalize g (k - 1) = g0; generalize g k = g1; generalize g (k + 1) = g2
  constructor
  · rw [div_sub_div _ _ h1 h2, ← mul_div_assoc, ← neg_div, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h2 h1)]; ring
  · rw [div_sub_div _ _ h1 h2, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h2 h1)]; ring

lemma closed (hD : ∀ k, 0 < cr X Y k (k + 1)) (g : Fin 5 → ℝ) : ∑ k, X k * len X Y g k = 0 ∧ ∑ k, Y k * len X Y g k = 0 := by
  have h := step hD g
  constructor
  · rw [← Finset.sum_congr rfl fun k _ => (h k).2, Finset.sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.subRight (1 : Fin 5)) _).symm
  · have := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => (h k).1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at this
    have e : ∑ k, pX Y X g (k - 1) = ∑ k, pX Y X g k := Equiv.sum_comp (Equiv.subRight (1 : Fin 5)) _
    linarith

lemma len_shift (g : Fin 5 → ℝ) (s t : ℝ) (k : Fin 5) : len X Y (fun k => g k - (X k * s + Y k * t)) k = len X Y g k := by
  unfold len cr; congr 1; ring

lemma area_shift (hD : ∀ k, 0 < cr X Y k (k + 1)) (g : Fin 5 → ℝ) (s t : ℝ) :
    ∑ k, (g k - (X k * s + Y k * t)) * len X Y (fun k => g k - (X k * s + Y k * t)) k = ∑ k, g k * len X Y g k := by
  obtain ⟨h1, h2⟩ := closed hD g
  simp only [len_shift]
  have : ∀ k, (g k - (X k * s + Y k * t)) * len X Y g k = g k * len X Y g k - s * (X k * len X Y g k) - t * (Y k * len X Y g k) := fun k => by ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]; ring

lemma core (hD : ∀ k, 0 < cr X Y k (k + 1)) (hX : ∑ k, X k = 0) (hY : ∑ k, Y k = 0) (h30 : 0 ≤ cr X Y 3 0) (h02 : 0 ≤ cr X Y 0 2) (g : Fin 5 → ℝ) :
    (∑ k, g k * len X Y g k) * qq X Y ≤ (∑ k, g k) ^ 2 := by
  have d2 := hD 2
  let s := (g 2 * Y 3 - g 3 * Y 2) / cr X Y 2 3
  let t := (X 2 * g 3 - X 3 * g 2) / cr X Y 2 3
  have es : ∑ k, (g k - (X k * s + Y k * t)) = ∑ k, g k := by
    have : ∀ k, (g k - (X k * s + Y k * t)) = g k - s * X k - t * Y k := fun k => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hX, hY]; ring
  rw [← area_shift hD g s t, ← es]
  generalize ha : (fun k => g k - (X k * s + Y k * t)) = a
  have ha' : ∀ k, g k - (X k * s + Y k * t) = a k := fun k => congrFun ha k
  simp only [ha']
  have a2 : a 2 = 0 := by
    rw [← ha' 2]; simp only [s, t]
    have : cr X Y 2 3 ≠ 0 := d2.ne'
    field_simp; unfold cr; ring
  have a3 : a 3 = 0 := by
    rw [← ha' 3]; simp only [s, t]
    have : cr X Y 2 3 ≠ 0 := d2.ne'
    field_simp; unfold cr; ring
  have D0 : 0 < cr X Y 0 1 := hD 0
  have D1 : 0 < cr X Y 1 2 := hD 1
  have D3 : 0 < cr X Y 3 4 := hD 3
  have D4 : 0 < cr X Y 4 0 := hD 4
  rw [Fin.sum_univ_five] at hX hY
  have x4 : X 4 = -(X 0 + X 1 + X 2 + X 3) := by linarith
  have y4 : Y 4 = -(Y 0 + Y 1 + Y 2 + Y 3) := by linarith
  have e4 : cr X Y 3 0 = cr X Y 3 0 := rfl
  have := atoms (E0 := cr X Y 4 1) (q := qq X Y) (q0 := cr X Y 0 1 + cr X Y 0 2) (a := a 0) (b := a 1) (c := a 4) D0 D1 D3 D4 h02 h30
    (by unfold qq cr; rw [x4, y4]; ring) rfl (by unfold cr; rw [x4, y4]; ring) (by unfold cr; rw [x4, y4]; ring)
  rw [Fin.sum_univ_five, Fin.sum_univ_five, a2, a3]
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  congr 1
  simp only [len, show (0:Fin 5) + 1 = 1 from rfl, show (0:Fin 5) - 1 = 4 from rfl, show (1:Fin 5) + 1 = 2 from rfl, show (1:Fin 5) - 1 = 0 from rfl,
    show (4:Fin 5) + 1 = 0 from rfl, show (4:Fin 5) - 1 = 3 from rfl, a2, a3]
  have := D0.ne'; have := D1.ne'; have := D3.ne'; have := D4.ne'
  field_simp; ring

/-- Plücker's relation, with the sum zero. -/
lemma pluecker (hX : ∑ k, X k = 0) (hY : ∑ k, Y k = 0) (k : Fin 5) :
    cr X Y (k - 1) (k + 1) * cr X Y k (k + 2) = cr X Y (k - 1) k * cr X Y (k + 1) (k + 2) - cr X Y k (k + 1) * cr X Y (k + 2) (k + 4) := by
  rw [show k + 4 = k - 1 by revert k; decide]; unfold cr; ring

lemma pick (hD : ∀ k, 0 < cr X Y k (k + 1)) (hX : ∑ k, X k = 0) (hY : ∑ k, Y k = 0) (hE : ∃ k, 0 ≤ cr X Y k (k + 2)) :
    ∃ j, 0 ≤ cr X Y (j + 3) j ∧ 0 ≤ cr X Y j (j + 2) := by
  have P := pluecker hX hY
  by_contra hc
  push Not at hc
  -- a negative one makes its two neighbours of the same sign
  have N : ∀ k, cr X Y (k + 2) (k + 4) < 0 → 0 < cr X Y (k - 1) (k + 1) * cr X Y k (k + 2) := fun k hk => by
    rw [P k]
    have h1 := hD (k - 1); rw [sub_add_cancel] at h1
    have h2 := hD (k + 1); rw [show k + 1 + 1 = k + 2 from add_assoc _ _ _] at h2
    nlinarith [mul_pos h1 h2, mul_pos (hD k) (neg_pos.2 hk)]
  have n0 : cr X Y 2 4 < 0 → 0 < cr X Y 4 1 * cr X Y 0 2 := N 0
  have n1 : cr X Y 3 0 < 0 → 0 < cr X Y 0 2 * cr X Y 1 3 := N 1
  have n2 : cr X Y 4 1 < 0 → 0 < cr X Y 1 3 * cr X Y 2 4 := N 2
  have n3 : cr X Y 0 2 < 0 → 0 < cr X Y 2 4 * cr X Y 3 0 := N 3
  have n4 : cr X Y 1 3 < 0 → 0 < cr X Y 3 0 * cr X Y 4 1 := N 4
  have c0 : 0 ≤ cr X Y 3 0 → cr X Y 0 2 < 0 := hc 0
  have c1 : 0 ≤ cr X Y 4 1 → cr X Y 1 3 < 0 := hc 1
  have c2 : 0 ≤ cr X Y 0 2 → cr X Y 2 4 < 0 := hc 2
  have c3 : 0 ≤ cr X Y 1 3 → cr X Y 3 0 < 0 := hc 3
  have c4 : 0 ≤ cr X Y 2 4 → cr X Y 4 1 < 0 := hc 4
  have e : 0 ≤ cr X Y 0 2 ∨ 0 ≤ cr X Y 1 3 ∨ 0 ≤ cr X Y 2 4 ∨ 0 ≤ cr X Y 3 0 ∨ 0 ≤ cr X Y 4 1 := by
    obtain ⟨k, hk⟩ := hE
    fin_cases k
    exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr (Or.inl hk)), Or.inr (Or.inr (Or.inr (Or.inl hk))), Or.inr (Or.inr (Or.inr (Or.inr hk)))]
  generalize cr X Y 0 2 = a at *
  generalize cr X Y 1 3 = b at *
  generalize cr X Y 2 4 = c at *
  generalize cr X Y 3 0 = d at *
  generalize cr X Y 4 1 = f at *
  have M : ∀ u v : ℝ, 0 < u * v → 0 ≤ u → 0 < v := fun u v h h' => pos_of_mul_pos_right h h'
  have M' : ∀ u v : ℝ, 0 < u * v → 0 ≤ v → 0 < u := fun u v h h' => pos_of_mul_pos_left h h'
  have F : ∀ u v : ℝ, 0 < u * v → (0 ≤ u → v < 0) → (0 ≤ v → u < 0) → u < 0 ∧ v < 0 := fun u v h h1 h2 => by
    rcases lt_or_ge u 0 with hu | hu
    · rcases lt_or_ge v 0 with hv | hv
      · exact ⟨hu, hv⟩
      · exact absurd (M' _ _ h hv) (by linarith)
    · exact absurd (M _ _ h hu) (by linarith [h1 hu])
  rcases e with h | h | h | h | h
  · have u := M' _ _ (n0 (c2 h)) h; have v := M' _ _ (n4 (c1 u.le)) u.le; exact absurd (c0 v.le) (by linarith)
  · have u := M' _ _ (n1 (c3 h)) h; have v := M' _ _ (n0 (c2 u.le)) u.le; exact absurd (c1 v.le) (by linarith)
  · have u := M' _ _ (n2 (c4 h)) h; have v := M' _ _ (n1 (c3 u.le)) u.le; exact absurd (c2 v.le) (by linarith)
  · have u := M' _ _ (n3 (c0 h)) h; have v := M' _ _ (n2 (c4 u.le)) u.le; exact absurd (c3 v.le) (by linarith)
  · have u := M' _ _ (n4 (c1 h)) h; have v := M' _ _ (n3 (c0 u.le)) u.le; exact absurd (c4 v.le) (by linarith)

/-- **Minkowski's inequality**, for a pentagon with nonnegative or negative "lengths" of the sides alike. -/
theorem minkowski (hD : ∀ k, 0 < cr X Y k (k + 1)) (hX : ∑ k, X k = 0) (hY : ∑ k, Y k = 0) (hE : ∃ k, 0 ≤ cr X Y k (k + 2)) (g : Fin 5 → ℝ) :
    (∑ k, g k * len X Y g k) * qq X Y ≤ (∑ k, g k) ^ 2 := by
  obtain ⟨j, h1, h2⟩ := pick hD hX hY hE
  have h := core (X := fun k => X (k + j)) (Y := fun k => Y (k + j)) (fun k => by
      have := hD (k + j); rw [show k + j + 1 = k + 1 + j from add_right_comm _ _ _] at this; exact this)
    (by rw [sum_shift X j]; exact hX) (by rw [sum_shift Y j]; exact hY)
    (by show 0 ≤ cr X Y (3 + j) (0 + j); rw [zero_add, add_comm]; exact h1) (by show 0 ≤ cr X Y (0 + j) (2 + j); rw [zero_add, add_comm 2]; exact h2)
    (fun k => g (k + j))
  rw [sum_shift g j] at h
  have e1 : ∑ k, g (k + j) * len (fun k => X (k + j)) (fun k => Y (k + j)) (fun k => g (k + j)) k = ∑ k, g k * len X Y g k := by
    rw [← sum_shift (fun k => g k * len X Y g k) j]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [len, cr, show k + j + 1 = k + 1 + j from add_right_comm _ _ _, show k + j - 1 = k - 1 + j from add_sub_right_comm _ _ _]
  have e2 : qq (fun k => X (k + j)) (fun k => Y (k + j)) = qq X Y := by
    rw [Fin.sum_univ_five] at hX hY
    have x4 : X 4 = -(X 0 + X 1 + X 2 + X 3) := by linarith
    have y4 : Y 4 = -(Y 0 + Y 1 + Y 2 + Y 3) := by linarith
    fin_cases j <;> simp only [qq, cr] <;> norm_num [Fin.ext_iff] <;> simp only [Fin.reduceAdd, x4, y4] <;> ring
  rwa [e1, e2] at h

end TwentyFiveExtra
