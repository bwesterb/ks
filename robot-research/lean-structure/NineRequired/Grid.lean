import NineRequired.Average
import NineRequired.Shape

/-!
# From grid edges to all heights (027b, "Verifying all heights")

The widths are straight between the knots `k / N`; the bound `Q` for the overlaps is given at the knots.  If the overlap bound is
below the straight line between two values of `Q` on every grid edge `c = i / N`, then all conditions on a table follow from
finitely many inequalities at the knots.
-/

open Real Set

namespace NineRequired

theorem ovl_nonneg (p s δ : ℝ) : 0 ≤ ovl p s δ := le_max_left _ _

/-- (1) is convex, and falls when `δ` grows. -/
theorem ovl_comb {p s₁ s₂ δ₁ δ₂ δ α β : ℝ} (hp : 0 ≤ p) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h1 : α + β = 1) (hδ : α * δ₁ + β * δ₂ ≤ δ) :
    ovl p (α * s₁ + β * s₂) δ ≤ α * ovl p s₁ δ₁ + β * ovl p s₂ δ₂ := by
  have a0 := le_max_left (0 : ℝ) (max ((s₁ - p * δ₁) / 2) (s₁ - p))
  have a1 := (le_max_left ((s₁ - p * δ₁) / 2) (s₁ - p)).trans (le_max_right 0 _)
  have a2 := (le_max_right ((s₁ - p * δ₁) / 2) (s₁ - p)).trans (le_max_right 0 _)
  have b0 := le_max_left (0 : ℝ) (max ((s₂ - p * δ₂) / 2) (s₂ - p))
  have b1 := (le_max_left ((s₂ - p * δ₂) / 2) (s₂ - p)).trans (le_max_right 0 _)
  have b2 := (le_max_right ((s₂ - p * δ₂) / 2) (s₂ - p)).trans (le_max_right 0 _)
  unfold ovl
  set A := max (0 : ℝ) (max ((s₁ - p * δ₁) / 2) (s₁ - p))
  set B := max (0 : ℝ) (max ((s₂ - p * δ₂) / 2) (s₂ - p))
  have h2 : β = 1 - α := by linarith
  refine max_le (by positivity) (max_le ?_ ?_)
  · have e1 := mul_le_mul_of_nonneg_left a1 hα
    have e2 := mul_le_mul_of_nonneg_left b1 hβ
    have e3 := mul_le_mul_of_nonneg_left hδ hp
    nlinarith
  · have e1 := mul_le_mul_of_nonneg_left a2 hα
    have e2 := mul_le_mul_of_nonneg_left b2 hβ
    have e3 : α * p + β * p = p := by rw [← add_mul, h1, one_mul]
    nlinarith

variable {ι : Type} [Fintype ι]

/-- **The finite conditions**, except that `edge` still speaks about all points of a grid edge. -/
structure IsGrid (N : ℕ) (p : ι → ℝ) (W : ι → ℕ → ℝ) (e : ι → ℕ) (Q : ℕ → ℕ → ℝ) (L B C : ℝ) : Prop where
  N_pos : 0 < N
  p_nonneg : ∀ t, 0 ≤ p t
  W_nonneg : ∀ t k, 0 ≤ W t k
  W_le : ∀ t k, W t k ≤ p t
  W_zero : ∀ t k, k ≤ e t → 0 < e t → W t k = 0
  symm : ∀ i j, Q i j = Q j i
  edge : ∀ i j, i + j + 1 ≤ N → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
    ∑ t, (if e t ≤ i ∧ e t ≤ j then ovl (p t) (W t i + ((1 - τ) * W t j + τ * W t (j + 1))) (D (i / N) ((j + τ) / N)) else 0) ≤
      (1 - τ) * Q i j + τ * Q i (j + 1)
  triple : ∀ i j k, i + j + k = N →
    L ≤ ∑ t, W t i + ∑ t, W t j + ∑ t, W t k - Q i j - Q i k - Q j k
  pair : ∀ i j, i + j = N → B ≤ ∑ t, W t i + ∑ t, W t j - Q i j
  contact : ∀ i j, i + j ≤ N → Q i j ≤ C

open Classical in
/-- The width function: straight between the knots. -/
noncomputable def wid (N : ℕ) (W : ι → ℕ → ℝ) (t : ι) (c : ℝ) : ℝ :=
  if 0 ≤ c ∧ c ≤ 1 then (1 - (N * c - ⌊N * c⌋₊)) * W t ⌊N * c⌋₊ + (N * c - ⌊N * c⌋₊) * W t (⌊N * c⌋₊ + 1) else 0

variable {N : ℕ} {p : ι → ℝ} {W : ι → ℕ → ℝ} {e : ι → ℕ} {Q : ℕ → ℕ → ℝ} {L B C : ℝ}

omit [Fintype ι] in
theorem wid_eq (hN : 0 < N) (t : ι) {i : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (h : i + x ≤ N) :
    wid N W t ((i + x) / N) = (1 - x) * W t i + x * W t (i + 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : (N : ℝ) * ((i + x) / N) = i + x := by field_simp
  have e2 : ⌊(i : ℝ) + x⌋₊ = i := by rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
  unfold wid
  rw [ite_eq_left ⟨by positivity, by rw [div_le_one hN']; exact h⟩, e1, e2]
  ring

/-- The general step: a point between two points on grid edges. -/
theorem cell_step (G : IsGrid N p W e Q L B C) {i j i₁ j₁ i₂ j₂ : ℕ} {x y τ α β : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y < 1)
    (hs : (i + x) + (j + y) ≤ N) (hc : 0 < i + x) (hd : 0 < j + y) (hi₁ : i ≤ i₁) (hj₁ : j ≤ j₁) (hi₂ : i ≤ i₂) (hj₂ : j ≤ j₂)
    (h₁ : i₁ + j₁ + 1 ≤ N) (h₂ : j₂ + i₂ + 1 ≤ N) (t0 : 0 ≤ τ) (t1 : τ ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (ex : (i : ℝ) + x = α * i₁ + β * (i₂ + τ)) (ey : (j : ℝ) + y = α * (j₁ + τ) + β * j₂) (es : (i₁ : ℝ) + (j₁ + τ) = i₂ + τ + j₂)
    (ew : ∀ t, (1 - x) * W t i + x * W t (i + 1) + ((1 - y) * W t j + y * W t (j + 1)) =
      α * (W t i₁ + ((1 - τ) * W t j₁ + τ * W t (j₁ + 1))) + β * (W t j₂ + ((1 - τ) * W t i₂ + τ * W t (i₂ + 1)))) :
    ov p (wid N W) ((i + x) / N) ((j + y) / N) ≤
      α * ((1 - τ) * Q i₁ j₁ + τ * Q i₁ (j₁ + 1)) + β * ((1 - τ) * Q j₂ i₂ + τ * Q j₂ (i₂ + 1)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast G.N_pos
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (G.edge i₁ j₁ h₁ τ t0 t1) hα)
    (mul_le_mul_of_nonneg_left (G.edge j₂ i₂ h₂ τ t0 t1) hβ))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [wid_eq G.N_pos t x0 x1 (by linarith), wid_eq G.N_pos t y0 y1 (by linarith)]
  by_cases h : 0 < (1 - x) * W t i + x * W t (i + 1) ∧ 0 < (1 - y) * W t j + y * W t (j + 1)
  swap
  · rw [ite_eq_right h]
    refine add_nonneg (mul_nonneg hα ?_) (mul_nonneg hβ ?_) <;> split_ifs <;> first | exact ovl_nonneg _ _ _ | exact le_rfl
  have act : ∀ (k : ℕ) (z : ℝ), 0 < (1 - z) * W t k + z * W t (k + 1) → e t ≤ k := by
    intro k z hz
    by_contra hcon
    rw [G.W_zero t k (by omega) (by omega), G.W_zero t (k + 1) (by omega) (by omega)] at hz
    simp at hz
  have ei := act _ _ h.1
  have ej := act _ _ h.2
  rw [ite_eq_left h, ite_eq_left ⟨ei.trans hi₁, ej.trans hj₁⟩, ite_eq_left ⟨ej.trans hj₂, ei.trans hi₂⟩, ew]
  refine ovl_comb (G.p_nonneg t) hα hβ hαβ ?_
  have i1 : (i₁ : ℝ) + j₁ + 1 ≤ N := by exact_mod_cast h₁
  have key := D_concave (c₁ := i₁ / N) (d₁ := (j₁ + τ) / N) (c₂ := (i₂ + τ) / N) (d₂ := j₂ / N) (by positivity) (by positivity)
    (by positivity) (by positivity) hα hβ hαβ (by rw [← add_div, ← add_div, es])
    (by rw [← add_div, div_le_one hN']; linarith)
    (by rw [show α * (i₁ / N) + β * ((i₂ + τ) / N) = (α * i₁ + β * (i₂ + τ)) / N by ring, ← ex]; positivity)
    (by rw [show α * ((j₁ + τ) / N) + β * (j₂ / N) = (α * (j₁ + τ) + β * j₂) / N by ring, ← ey]; positivity)
  rw [show α * (i₁ / N) + β * ((i₂ + τ) / N) = (α * i₁ + β * (i₂ + τ)) / N by ring, ← ex,
    show α * ((j₁ + τ) / N) + β * (j₂ / N) = (α * (j₁ + τ) + β * j₂) / N by ring, ← ey] at key
  rw [D_comm (j₂ / N)]
  exact key

theorem cell_lower (G : IsGrid N p W e Q L B C) {i j : ℕ} {x y : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y < 1)
    (hs : (i + x) + (j + y) ≤ N) (hc : 0 < i + x) (hd : 0 < j + y) (hxy : x + y ≤ 1) :
    ov p (wid N W) ((i + x) / N) ((j + y) / N) ≤ (1 - x - y) * Q i j + x * Q (i + 1) j + y * Q i (j + 1) := by
  rcases (add_nonneg x0 y0).eq_or_lt with h | h
  · have hx : x = 0 := by linarith
    have hy : y = 0 := by linarith
    subst hx; subst hy
    simp only [add_zero] at hs hc hd
    have hj : 0 < j := by exact_mod_cast hd
    have hij : i + j ≤ N := by exact_mod_cast hs
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rcases hij.eq_or_lt with h' | h'
    · -- the end of the edge before; the row conditions are weaker there
      have hN' : (0 : ℝ) < N := by exact_mod_cast G.N_pos
      have E := G.edge i j (by omega) 1 zero_le_one le_rfl
      have hi : 0 < i := by exact_mod_cast hc
      refine le_trans ?_ (E.trans (le_of_eq (by ring)))
      refine Finset.sum_le_sum fun t _ => ?_
      have r1 : (i : ℝ) + 0 ≤ N := by push_cast at hs; have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith
      have r2 : ((j + 1 : ℕ) : ℝ) + 0 ≤ N := by linarith
      rw [wid_eq G.N_pos t le_rfl zero_lt_one r1, wid_eq G.N_pos t le_rfl zero_lt_one r2]
      simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
      split_ifs with h1 h2 h2
      · push_cast; exact le_rfl
      · exfalso; apply h2
        constructor
        · by_contra hcon; exact h1.1.ne' (G.W_zero t i (by omega) (by omega))
        · by_contra hcon; exact h1.2.ne' (G.W_zero t (j + 1) (by omega) (by omega))
      · exact ovl_nonneg _ _ _
      · exact le_rfl
    · refine (cell_step G (i₁ := i) (j₁ := j + 1) (i₂ := i) (j₂ := j + 1) (τ := 0) (α := 1) (β := 0) le_rfl zero_lt_one le_rfl zero_lt_one
        (by simpa using hs) (by simpa using hc) (by simpa using hd) le_rfl le_rfl le_rfl le_rfl (by omega) (by omega) le_rfl zero_le_one
        zero_le_one le_rfl (by ring) (by ring) (by ring) (by ring) (fun t => by ring)).trans (le_of_eq (by ring))
  · have hij : i + j + 1 ≤ N := by
      have : (i : ℝ) + j < N := by linarith
      have : i + j < N := by exact_mod_cast this
      omega
    refine (cell_step G (i₁ := i) (j₁ := j) (i₂ := i) (j₂ := j) (τ := x + y) (α := y / (x + y)) (β := x / (x + y)) x0 x1 y0 y1
      hs hc hd le_rfl le_rfl le_rfl le_rfl (by omega) (by omega) h.le hxy (by positivity) (by positivity) (by field_simp; ring)
      (by field_simp; ring) (by field_simp; ring) (by ring) (fun t => by field_simp; ring)).trans (le_of_eq ?_)
    rw [G.symm j i, G.symm j (i + 1)]
    field_simp; ring

theorem cell_upper (G : IsGrid N p W e Q L B C) {i j : ℕ} {x y : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y < 1)
    (hs : (i + x) + (j + y) ≤ N) (hxy : 1 < x + y) :
    i + j + 2 ≤ N ∧ ov p (wid N W) ((i + x) / N) ((j + y) / N) ≤
      (1 - y) * Q (i + 1) j + (1 - x) * Q i (j + 1) + (x + y - 1) * Q (i + 1) (j + 1) := by
  have hij : i + j + 2 ≤ N := by
    have : (i : ℝ) + j + 1 < N := by linarith
    have : i + j + 1 < N := by exact_mod_cast this
    omega
  refine ⟨hij, ?_⟩
  have h2 : 0 < 2 - x - y := by linarith
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine (cell_step G (i₁ := i + 1) (j₁ := j) (i₂ := i) (j₂ := j + 1) (τ := x + y - 1) (α := (1 - y) / (2 - x - y))
    (β := (1 - x) / (2 - x - y)) x0 x1 y0 y1 hs (by linarith) (by linarith) (by omega) le_rfl le_rfl (by omega) (by omega) (by omega)
    (by linarith) (by linarith) (div_nonneg (by linarith) h2.le) (div_nonneg (by linarith) h2.le) (by field_simp; ring)
    (by push_cast; field_simp; ring) (by push_cast; field_simp; ring) (by push_cast; ring) (fun t => by field_simp; ring)).trans (le_of_eq ?_)
  rw [G.symm (j + 1) i, G.symm (j + 1) (i + 1)]
  field_simp; ring

theorem exists_place (hN : 0 < N) {c : ℝ} (hc : 0 < c) : ∃ (i : ℕ) (x : ℝ), 0 ≤ x ∧ x < 1 ∧ 0 < i + x ∧ c = (i + x) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨⌊N * c⌋₊, N * c - ⌊N * c⌋₊, ?_, ?_, ?_, ?_⟩
  · linarith [Nat.floor_le (show 0 ≤ N * c by positivity)]
  · linarith [Nat.lt_floor_add_one (N * c)]
  · have : 0 < N * c := by positivity
    linarith
  · field_simp; ring

theorem U_eq (hN : 0 < N) {i : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (h : i + x ≤ N) :
    U (wid N W) ((i + x) / N) = (1 - x) * ∑ t, W t i + x * ∑ t, W t (i + 1) := by
  unfold U
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => wid_eq hN t h0 h1 h

/-- **The finite conditions suffice.** -/
theorem IsGrid.isTable (G : IsGrid N p W e Q L B C) : IsTable p (wid N W) L B C := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast G.N_pos
  refine ⟨G.p_nonneg, fun t c => ?_, fun t c => ?_, ?_, ?_, ?_⟩
  · unfold wid; split_ifs with h
    · have h1 := Nat.floor_le (show 0 ≤ N * c from mul_nonneg hN'.le h.1)
      have h2 := (Nat.lt_floor_add_one (N * c)).le
      exact add_nonneg (mul_nonneg (by linarith) (G.W_nonneg _ _)) (mul_nonneg (by linarith) (G.W_nonneg _ _))
    · exact le_rfl
  · unfold wid; split_ifs with h
    · have h1 := Nat.floor_le (show 0 ≤ N * c from mul_nonneg hN'.le h.1)
      have h2 := (Nat.lt_floor_add_one (N * c)).le
      have h3 := mul_le_mul_of_nonneg_left (G.W_le t ⌊N * c⌋₊) (show 0 ≤ 1 - (N * c - ⌊N * c⌋₊) by linarith)
      have h4 := mul_le_mul_of_nonneg_left (G.W_le t (⌊N * c⌋₊ + 1)) (show 0 ≤ N * c - ⌊N * c⌋₊ by linarith)
      linarith
    · exact G.p_nonneg t
  · intro c d f hc hd hf hs
    obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos hc
    obtain ⟨j, y, y0, y1, hj, rfl⟩ := exists_place G.N_pos hd
    obtain ⟨k, z, z0, z1, hk, rfl⟩ := exists_place G.N_pos hf
    have hs' : (i + x) + (j + y) + (k + z) = N := by field_simp at hs; exact hs
    rw [U_eq G.N_pos x0 x1 (by linarith), U_eq G.N_pos y0 y1 (by linarith), U_eq G.N_pos z0 z1 (by linarith)]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, x + y + z = m := ⟨(N : ℤ) - i - j - k, by push_cast; linarith⟩
    have m0 : (-1 : ℝ) < m := by linarith
    have m1 : (m : ℝ) < 3 := by linarith
    have m0' : -1 < m := by exact_mod_cast m0
    have m1' : m < 3 := by exact_mod_cast m1
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    · push_cast at hm
      have hx : x = 0 := by linarith
      have hy : y = 0 := by linarith
      have hz : z = 0 := by linarith
      subst hx; subst hy; subst hz
      have a := cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hi hj (by linarith)
      have b := cell_lower G (i := i) (j := k) x0 x1 z0 z1 (by linarith) hi hk (by linarith)
      have c := cell_lower G (i := j) (j := k) y0 y1 z0 z1 (by linarith) hj hk (by linarith)
      have := G.triple i j k (by have : ((i + j + k : ℕ) : ℝ) = N := by push_cast; linarith
                                 exact_mod_cast this)
      linarith
    · push_cast at hm
      have a := cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hi hj (by linarith)
      have b := cell_lower G (i := i) (j := k) x0 x1 z0 z1 (by linarith) hi hk (by linarith)
      have c := cell_lower G (i := j) (j := k) y0 y1 z0 z1 (by linarith) hj hk (by linarith)
      have n : i + j + k + 1 = N := by
        have : ((i + j + k + 1 : ℕ) : ℝ) = N := by push_cast; linarith
        exact_mod_cast this
      have v1 := mul_le_mul_of_nonneg_left (G.triple (i + 1) j k (by omega)) x0
      have v2 := mul_le_mul_of_nonneg_left (G.triple i (j + 1) k (by omega)) y0
      have v3 := mul_le_mul_of_nonneg_left (G.triple i j (k + 1) (by omega)) z0
      have hz : z = 1 - x - y := by linarith
      subst hz
      nlinarith
    · push_cast at hm
      have a := (cell_upper G (i := i) (j := j) x0 x1 y0 y1 (by linarith) (by linarith)).2
      have b := (cell_upper G (i := i) (j := k) x0 x1 z0 z1 (by linarith) (by linarith)).2
      have c := (cell_upper G (i := j) (j := k) y0 y1 z0 z1 (by linarith) (by linarith)).2
      have n : i + j + k + 2 = N := by
        have : ((i + j + k + 2 : ℕ) : ℝ) = N := by push_cast; linarith
        exact_mod_cast this
      have v1 := mul_le_mul_of_nonneg_left (G.triple i (j + 1) (k + 1) (by omega)) (show 0 ≤ 1 - x by linarith)
      have v2 := mul_le_mul_of_nonneg_left (G.triple (i + 1) j (k + 1) (by omega)) (show 0 ≤ 1 - y by linarith)
      have v3 := mul_le_mul_of_nonneg_left (G.triple (i + 1) (j + 1) k (by omega)) (show 0 ≤ 1 - z by linarith)
      have hz : z = 2 - x - y := by linarith
      subst hz
      nlinarith
  · intro c d hc hd hs
    obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos hc
    obtain ⟨j, y, y0, y1, hj, rfl⟩ := exists_place G.N_pos hd
    have hs' : (i + x) + (j + y) = N := by field_simp at hs; exact hs
    rw [U_eq G.N_pos x0 x1 (by linarith), U_eq G.N_pos y0 y1 (by linarith)]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, x + y = m := ⟨(N : ℤ) - i - j, by push_cast; linarith⟩
    have m0 : (-1 : ℝ) < m := by linarith
    have m1 : (m : ℝ) < 2 := by linarith
    have m0' : -1 < m := by exact_mod_cast m0
    have m1' : m < 2 := by exact_mod_cast m1
    have a := cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hi hj
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · push_cast at hm
      have hx : x = 0 := by linarith
      have hy : y = 0 := by linarith
      subst hx; subst hy
      have a := a (by linarith)
      have := G.pair i j (by have : ((i + j : ℕ) : ℝ) = N := by push_cast; linarith
                             exact_mod_cast this)
      linarith
    · push_cast at hm
      have a := a (by linarith)
      have n : i + j + 1 = N := by
        have : ((i + j + 1 : ℕ) : ℝ) = N := by push_cast; linarith
        exact_mod_cast this
      have v1 := mul_le_mul_of_nonneg_left (G.pair (i + 1) j (by omega)) x0
      have v2 := mul_le_mul_of_nonneg_left (G.pair i (j + 1) (by omega)) y0
      have hy : y = 1 - x := by linarith
      subst hy
      nlinarith
  · intro c d hc hd hs
    obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos hc
    obtain ⟨j, y, y0, y1, hj, rfl⟩ := exists_place G.N_pos hd
    have hs' : (i + x) + (j + y) ≤ N := by rw [← add_div, div_le_one hN'] at hs; exact hs
    have hij : i + j ≤ N := by
      have : ((i + j : ℕ) : ℝ) ≤ N := by push_cast; linarith
      exact_mod_cast this
    rcases le_or_gt (x + y) 1 with h | h
    · refine (cell_lower G x0 x1 y0 y1 hs' hi hj h).trans ?_
      have h0 := G.contact i j hij
      rcases (add_nonneg x0 y0).eq_or_lt with h' | h'
      · have hx : x = 0 := by linarith
        have hy : y = 0 := by linarith
        subst hx; subst hy; linarith
      · have n : i + j + 1 ≤ N := by
          have : ((i + j : ℕ) : ℝ) < N := by push_cast; linarith
          have : i + j < N := by exact_mod_cast this
          omega
        have v1 := mul_le_mul_of_nonneg_left (G.contact (i + 1) j (by omega)) x0
        have v2 := mul_le_mul_of_nonneg_left (G.contact i (j + 1) (by omega)) y0
        have v3 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1 - x - y by linarith)
        linarith
    · obtain ⟨n, a⟩ := cell_upper G x0 x1 y0 y1 hs' h
      refine a.trans ?_
      have v1 := mul_le_mul_of_nonneg_left (G.contact (i + 1) j (by omega)) (show 0 ≤ 1 - y by linarith)
      have v2 := mul_le_mul_of_nonneg_left (G.contact i (j + 1) (by omega)) (show 0 ≤ 1 - x by linarith)
      have v3 := mul_le_mul_of_nonneg_left (G.contact (i + 1) (j + 1) (by omega)) (show 0 ≤ x + y - 1 by linarith)
      linarith

end NineRequired
