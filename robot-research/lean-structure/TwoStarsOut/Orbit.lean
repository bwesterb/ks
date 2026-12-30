import NoFourfold.Count
import BowTies.Space
import TwoStarsOut.Statement

/-!
# Quarter-turns and the orbit lemma (math-model 023, "A rigid orbit around a centre")

`turn v` is the quarter-turn about the unit vector `v`, `half v` the half-turn; `turn (-v)` is the quarter-turn
in the other sense.  Vectors only; no graphs here.
-/

open scoped InnerProductSpace

namespace TwoStarsOut

open TriangleRules (E)
open BowTies (cross)

/-! ### Rules for the cross product -/

lemma ic (x y : E) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [BowTies.inner_coord]

lemma cr0 (u v : E) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := by simp [cross]
lemma cr1 (u v : E) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := by simp [cross]
lemma cr2 (u v : E) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := by simp [cross]

lemma ext3 {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

lemma cross_left (v x : E) : ⟪v, cross v x⟫_ℝ = 0 := by simp only [ic, cr0, cr1, cr2]; ring
lemma cross_right (v x : E) : ⟪x, cross v x⟫_ℝ = 0 := by simp only [ic, cr0, cr1, cr2]; ring
lemma cross_swap (v x y : E) : ⟪x, cross v y⟫_ℝ = -⟪y, cross v x⟫_ℝ := by
  simp only [ic, cr0, cr1, cr2]; ring
lemma cross_cyc (v x y : E) : ⟪x, cross v y⟫_ℝ = ⟪y, cross x v⟫_ℝ := by
  simp only [ic, cr0, cr1, cr2]; ring
lemma cross_smul (v x : E) (r : ℝ) : cross v (r • x) = r • cross v x := by
  apply ext3 <;> simp [cross] <;> ring
lemma cross_add (v x y : E) : cross v (x + y) = cross v x + cross v y := by
  apply ext3 <;> simp [cross] <;> ring
lemma cross_self (v : E) : cross v v = 0 := by
  apply ext3 <;> simp [cross] <;> ring
lemma cross_neg (v x : E) : cross (-v) x = -cross v x := by
  apply ext3 <;> simp [cross] <;> ring

/-- Gram determinant. -/
lemma gram (v z x y : E) : ⟪cross v z, x⟫_ℝ * ⟪cross v z, y⟫_ℝ =
    ⟪v, v⟫_ℝ * (⟪z, z⟫_ℝ * ⟪x, y⟫_ℝ - ⟪z, y⟫_ℝ * ⟪x, z⟫_ℝ)
    - ⟪v, z⟫_ℝ * (⟪z, v⟫_ℝ * ⟪x, y⟫_ℝ - ⟪z, y⟫_ℝ * ⟪x, v⟫_ℝ)
    + ⟪v, y⟫_ℝ * (⟪z, v⟫_ℝ * ⟪x, z⟫_ℝ - ⟪z, z⟫_ℝ * ⟪x, v⟫_ℝ) := by
  simp only [ic, cr0, cr1, cr2]; ring

/-- Lagrange. -/
lemma cross_cross_inner (v w x y : E) : ⟪cross v x, cross w y⟫_ℝ =
    ⟪v, w⟫_ℝ * ⟪x, y⟫_ℝ - ⟪v, y⟫_ℝ * ⟪x, w⟫_ℝ := by
  simp only [ic, cr0, cr1, cr2]; ring

lemma cross_twice (v x : E) : cross v (cross v x) = ⟪v, x⟫_ℝ • v - ⟪v, v⟫_ℝ • x := by
  apply ext3 <;> simp only [cr0, cr1, cr2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ic] <;> ring

/-! ### Turns -/

section
variable {v : E} (hv : ⟪v, v⟫_ℝ = 1)
include hv

lemma half_inner (x y : E) : ⟪half v x, half v y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [half, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hv,
    conj_trivial, real_inner_comm v x]
  ring

lemma turn_inner (x y : E) : ⟪turn v x, turn v y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [turn, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hv,
    conj_trivial, cross_cross_inner, cross_left, real_inner_comm v x,
    real_inner_comm v (cross v x)]
  ring

lemma turn_turn (x : E) : turn v (turn v x) = half v x := by
  unfold turn half
  simp only [inner_add_right, inner_smul_right, hv, cross_left, cross_add, cross_smul, cross_self,
    cross_twice]
  module

lemma half_half (x : E) : half v (half v x) = x := by
  unfold half
  simp only [inner_sub_right, inner_smul_right, hv]
  module

lemma turn_neg_turn (x : E) : turn (-v) (turn v x) = x := by
  unfold turn
  simp only [inner_add_right, inner_smul_right, inner_neg_left, hv, cross_left, cross_neg, cross_add,
    cross_smul, cross_self, cross_twice]
  module

lemma turn_turn_neg (x : E) : turn v (turn (-v) x) = x := by
  have := turn_neg_turn (v := -v) (by simpa using hv) x
  rwa [neg_neg] at this

lemma half_turn (x : E) : half v (turn v x) = turn (-v) x := by
  unfold turn half
  simp only [inner_add_right, inner_smul_right, inner_neg_left, hv, cross_left, cross_neg]
  module
end

lemma half_neg (v x : E) : half (-v) x = half v x := by
  unfold half; simp

lemma half_smul (v x : E) (r : ℝ) : half v (r • x) = r • half v x := by
  unfold half; rw [inner_smul_right]; module

lemma turn_smul (v x : E) (r : ℝ) : turn v (r • x) = r • turn v x := by
  unfold turn; rw [inner_smul_right, cross_smul]; module

lemma turn_ne {v x : E} (hv : ⟪v, v⟫_ℝ = 1) (hx : x ≠ 0) : turn v x ≠ 0 := by
  intro h
  have := turn_inner hv x x
  rw [h, inner_zero_left] at this
  exact hx (inner_self_eq_zero.1 this.symm)

lemma half_ne {v x : E} (hv : ⟪v, v⟫_ℝ = 1) (hx : x ≠ 0) : half v x ≠ 0 := by
  intro h
  have := half_inner hv x x
  rw [h, inner_zero_left] at this
  exact hx (inner_self_eq_zero.1 this.symm)

/-! ### The plane orthogonal to `v` -/

/-- In the plane orthogonal to `v`: orthogonal to `z` means parallel to the turned `z`. -/
lemma plane {v z x : E} (hv : ⟪v, v⟫_ℝ = 1) (hz : ⟪v, z⟫_ℝ = 0) (hx : ⟪v, x⟫_ℝ = 0) (z0 : z ≠ 0)
    (h : ⟪x, z⟫_ℝ = 0) : ∃ s : ℝ, x = s • cross v z := by
  have zz : ⟪z, z⟫_ℝ ≠ 0 := fun h => z0 (inner_self_eq_zero.1 h)
  refine ⟨⟪x, cross v z⟫_ℝ / ⟪z, z⟫_ℝ, ?_⟩
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have g := gram v z x x
  have e := real_inner_comm x (cross v z)
  rw [hv, hz, hx, h, e] at g
  have c : ⟪cross v z, cross v z⟫_ℝ = ⟪z, z⟫_ℝ := by
    rw [cross_cross_inner, hv, hz]; ring
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, c, e]
  field_simp
  linear_combination (-1 : ℝ) * g

/-! ### The orbit lemma -/

/-- One projection of another kind than the two others: impossible. -/
lemma mixed {v p q q' : E} {t r r' : ℝ} (hv : ⟪v, v⟫_ℝ = 1) (vp : ⟪v, p⟫_ℝ = 0)
    (vq' : ⟪v, q'⟫_ℝ = 0) (h1 : ⟪p, q⟫_ℝ = -1) (h2 : ⟪p, q'⟫_ℝ = -1) (h3 : ⟪q, q'⟫_ℝ = -1)
    (h4 : ⟪t • cross v p, r • q⟫_ℝ = -1) (h5 : ⟪t • cross v p, r' • q'⟫_ℝ = -1)
    (h6 : ⟪r • q, r' • q'⟫_ℝ = -1) : False := by
  have g := gram v p q q'
  rw [hv, vp, vq', h2, h3, real_inner_comm, real_inner_comm p q, h1] at g
  simp only [inner_smul_left, inner_smul_right, conj_trivial, h3] at h4 h5 h6
  have pp : 0 ≤ ⟪p, p⟫_ℝ := real_inner_self_nonneg
  rw [real_inner_comm] at g
  have a : (t * (r * ⟪cross v p, q⟫_ℝ)) * (t * (r' * ⟪cross v p, q'⟫_ℝ)) = 1 := by
    rw [show t * (r * ⟪cross v p, q⟫_ℝ) = -1 by linarith, show t * (r' * ⟪cross v p, q'⟫_ℝ) = -1 by linarith]; ring
  have b : (t * (r * ⟪cross v p, q⟫_ℝ)) * (t * (r' * ⟪cross v p, q'⟫_ℝ)) =
      t ^ 2 * (r * r') * (⟪cross v p, q⟫_ℝ * ⟪cross v p, q'⟫_ℝ) := by ring
  rw [b, g, show r * r' = 1 by linarith] at a
  nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) pp]

/-- The same with the kinds exchanged. -/
lemma mixed' {v p q q' : E} {t r r' : ℝ} (hv : ⟪v, v⟫_ℝ = 1) (vp : ⟪v, p⟫_ℝ = 0)
    (vq' : ⟪v, q'⟫_ℝ = 0) (h1 : ⟪p, q⟫_ℝ = -1) (h2 : ⟪p, q'⟫_ℝ = -1) (h3 : ⟪q, q'⟫_ℝ = -1)
    (h4 : ⟪t • p, r • cross v q⟫_ℝ = -1) (h5 : ⟪t • p, r' • cross v q'⟫_ℝ = -1)
    (h6 : ⟪r • cross v q, r' • cross v q'⟫_ℝ = -1) : False := by
  refine mixed (t := -t) (r := r) (r' := r') hv vp vq' h1 h2 h3 ?_ ?_ ?_
  · rw [← h4]; simp only [inner_smul_left, inner_smul_right, conj_trivial]
    rw [cross_swap v p q, real_inner_comm]; ring
  · rw [← h5]; simp only [inner_smul_left, inner_smul_right, conj_trivial]
    rw [cross_swap v p q', real_inner_comm]; ring
  · rw [← h6]; simp only [inner_smul_left, inner_smul_right, conj_trivial, cross_cross_inner, hv,
      vq']; ring

/-- **Orbit lemma** (vectors).  `v` a unit vector; three pairs of orthogonal lines `l i, l' i` in the plane
orthogonal to `v`; two bases `e`, `f`, no ray of them orthogonal to `v`, with `e i` and `f i` each
orthogonal to `l i` or to `l' i`.  Then `f` is the image of `e` under one of the four quarter-turns about
`v` (including the identity), with the same numbering. -/
theorem orbit {v : E} (hv : ⟪v, v⟫_ℝ = 1) {l l' e f : Fin 3 → E} (l0 : ∀ i, l i ≠ 0)
    (l0' : ∀ i, l' i ≠ 0) (vl : ∀ i, ⟪v, l i⟫_ℝ = 0) (vl' : ∀ i, ⟪v, l' i⟫_ℝ = 0)
    (ll : ∀ i, ⟪l i, l' i⟫_ℝ = 0) (he : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0)
    (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) (ve : ∀ i, ⟪v, e i⟫_ℝ ≠ 0) (vf : ∀ i, ⟪v, f i⟫_ℝ ≠ 0)
    (el : ∀ i, ⟪e i, l i⟫_ℝ = 0 ∨ ⟪e i, l' i⟫_ℝ = 0) (fl : ∀ i, ⟪f i, l i⟫_ℝ = 0 ∨ ⟪f i, l' i⟫_ℝ = 0) :
    (∀ i, Par (f i) (e i)) ∨ (∀ i, Par (f i) (half v (e i))) ∨ (∀ i, Par (f i) (turn v (e i))) ∨
      ∀ i, Par (f i) (turn (-v) (e i)) := by
  set P : Fin 3 → E := fun i => (⟪v, e i⟫_ℝ)⁻¹ • e i - v with hP
  set Q : Fin 3 → E := fun i => (⟪v, f i⟫_ℝ)⁻¹ • f i - v with hQ
  have eP : ∀ i, e i = ⟪v, e i⟫_ℝ • (v + P i) := fun i => by
    rw [hP]; simp only [add_sub_cancel]; rw [smul_smul, mul_inv_cancel₀ (ve i), one_smul]
  have fQ : ∀ i, f i = ⟪v, f i⟫_ℝ • (v + Q i) := fun i => by
    rw [hQ]; simp only [add_sub_cancel]; rw [smul_smul, mul_inv_cancel₀ (vf i), one_smul]
  have vP : ∀ i, ⟪v, P i⟫_ℝ = 0 := fun i => by
    simp only [hP, inner_sub_right, inner_smul_right, hv, inv_mul_cancel₀ (ve i), sub_self]
  have vQ : ∀ i, ⟪v, Q i⟫_ℝ = 0 := fun i => by
    simp only [hQ, inner_sub_right, inner_smul_right, hv, inv_mul_cancel₀ (vf i), sub_self]
  have PP : ∀ i j, i ≠ j → ⟪P i, P j⟫_ℝ = -1 := fun i j hij => by
    simp only [hP, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, hv, he i j hij,
      conj_trivial, real_inner_comm v (e i), inv_mul_cancel₀ (ve i)]
    linear_combination (-1 : ℝ) * mul_inv_cancel₀ (ve j)
  have QQ : ∀ i j, i ≠ j → ⟪Q i, Q j⟫_ℝ = -1 := fun i j hij => by
    simp only [hQ, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, hv, hf i j hij,
      conj_trivial, real_inner_comm v (f i), inv_mul_cancel₀ (vf i)]
    linear_combination (-1 : ℝ) * mul_inv_cancel₀ (vf j)
  have oP : ∀ i m, ⟪v, m⟫_ℝ = 0 → ⟪e i, m⟫_ℝ = 0 → ⟪P i, m⟫_ℝ = 0 := fun i m h1 h2 => by
    simp only [hP, inner_sub_left, inner_smul_left, h1, h2, mul_zero, sub_zero]
  have oQ : ∀ i m, ⟪v, m⟫_ℝ = 0 → ⟪f i, m⟫_ℝ = 0 → ⟪Q i, m⟫_ℝ = 0 := fun i m h1 h2 => by
    simp only [hQ, inner_sub_left, inner_smul_left, h1, h2, mul_zero, sub_zero]
  have P0 : ∀ i, P i ≠ 0 := fun i h => by
    have := PP i (i + 1) (by fin_cases i <;> decide)
    rw [h, inner_zero_left] at this; norm_num at this
  -- the two kinds
  have same : ∀ i m, m ≠ 0 → ⟪v, m⟫_ℝ = 0 → ⟪P i, m⟫_ℝ = 0 → ⟪Q i, m⟫_ℝ = 0 → ∃ t : ℝ, Q i = t • P i := by
    intro i m m0 vm h1 h2
    obtain ⟨s, hs⟩ := plane hv vm (vP i) m0 h1
    obtain ⟨s', hs'⟩ := plane hv vm (vQ i) m0 h2
    have s0 : s ≠ 0 := by rintro rfl; exact P0 i (by rw [hs, zero_smul])
    exact ⟨s' / s, by rw [hs, hs', smul_smul, div_mul_cancel₀ _ s0]⟩
  have diff : ∀ i m m', m ≠ 0 → m' ≠ 0 → ⟪v, m⟫_ℝ = 0 → ⟪v, m'⟫_ℝ = 0 → ⟪m, m'⟫_ℝ = 0 → ⟪P i, m⟫_ℝ = 0 →
      ⟪Q i, m'⟫_ℝ = 0 → ∃ t : ℝ, Q i = t • cross v (P i) := by
    intro i m m' m0 m0' vm vm' mm h1 h2
    obtain ⟨s, hs⟩ := plane hv vm' vm m0' mm
    obtain ⟨k, hk⟩ := plane hv vm (vP i) m0 h1
    have qp : ⟪Q i, P i⟫_ℝ = 0 := by
      obtain ⟨n, hn⟩ := plane hv vm (by exact vm') m0 (by rw [real_inner_comm]; exact mm)
      have n0 : n ≠ 0 := by rintro rfl; exact m0' (by rw [hn, zero_smul])
      have : cross v m = n⁻¹ • m' := by rw [hn, smul_smul, inv_mul_cancel₀ n0, one_smul]
      rw [hk, this, inner_smul_right, inner_smul_right, h2]; ring
    exact plane hv (vP i) (vQ i) (P0 i) qp
  have kind : ∀ i, (∃ t : ℝ, Q i = t • P i) ∨ ∃ t : ℝ, Q i = t • cross v (P i) := by
    intro i
    have ll' : ⟪l' i, l i⟫_ℝ = 0 := by rw [real_inner_comm]; exact ll i
    rcases el i with h1 | h1 <;> rcases fl i with h2 | h2
    · exact Or.inl (same i _ (l0 i) (vl i) (oP i _ (vl i) h1) (oQ i _ (vl i) h2))
    · exact Or.inr (diff i _ _ (l0 i) (l0' i) (vl i) (vl' i) (ll i) (oP i _ (vl i) h1) (oQ i _ (vl' i) h2))
    · exact Or.inr (diff i _ _ (l0' i) (l0 i) (vl' i) (vl i) ll' (oP i _ (vl' i) h1) (oQ i _ (vl i) h2))
    · exact Or.inl (same i _ (l0' i) (vl' i) (oP i _ (vl' i) h1) (oQ i _ (vl' i) h2))
  have mix : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (∃ t : ℝ, Q i = t • cross v (P i)) →
      (∃ t : ℝ, Q j = t • P j) → (∃ t : ℝ, Q k = t • P k) → False := by
    rintro i j k ij ik jk ⟨t, ht⟩ ⟨r, hr⟩ ⟨r', hr'⟩
    have a := QQ i j ij; have b := QQ i k ik; have c := QQ j k jk
    rw [ht, hr] at a; rw [ht, hr'] at b; rw [hr, hr'] at c
    exact mixed hv (vP i) (vP k) (PP i j ij) (PP i k ik) (PP j k jk) a b c
  have mix' : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (∃ t : ℝ, Q i = t • P i) →
      (∃ t : ℝ, Q j = t • cross v (P j)) → (∃ t : ℝ, Q k = t • cross v (P k)) → False := by
    rintro i j k ij ik jk ⟨t, ht⟩ ⟨r, hr⟩ ⟨r', hr'⟩
    have a := QQ i j ij; have b := QQ i k ik; have c := QQ j k jk
    rw [ht, hr] at a; rw [ht, hr'] at b; rw [hr, hr'] at c
    exact mixed' hv (vP i) (vP k) (PP i j ij) (PP i k ik) (PP j k jk) a b c
  have signs : ∀ t : Fin 3 → ℝ, t 0 * t 1 = 1 → t 0 * t 2 = 1 → t 1 * t 2 = 1 →
      (∀ i, t i = 1) ∨ ∀ i, t i = -1 := by
    intro t a b c
    have t0 : t 0 ≠ 0 := by rintro h; rw [h] at a; norm_num at a
    have h12 : t 1 = t 2 := mul_left_cancel₀ t0 (by rw [a, b])
    have t1 : t 1 ≠ 0 := by rintro h; rw [h] at a; norm_num at a
    have h02 : t 0 = t 1 := mul_right_cancel₀ (b := t 2) (by rw [← h12]; exact t1) (by rw [b, c])
    have sq : t 0 * t 0 = 1 := by rw [← h02] at a; exact a
    rcases mul_self_eq_one_iff.1 sq with h | h
    · refine Or.inl fun i => ?_
      fin_cases i
      · exact h
      · show t 1 = 1; rw [← h02]; exact h
      · show t 2 = 1; rw [← h12, ← h02]; exact h
    · refine Or.inr fun i => ?_
      fin_cases i
      · exact h
      · show t 1 = -1; rw [← h02]; exact h
      · show t 2 = -1; rw [← h12, ← h02]; exact h
  have fin : ∀ i (z : E), v + Q i = z → ∀ y, y = ⟪v, e i⟫_ℝ • z → Par (f i) y := by
    intro i z hz y hy
    refine ⟨⟪v, f i⟫_ℝ / ⟪v, e i⟫_ℝ, div_ne_zero (vf i) (ve i), ?_⟩
    rw [hy, smul_smul, div_mul_cancel₀ _ (ve i), ← hz]; exact fQ i
  have hh : ∀ i, half v (e i) = ⟪v, e i⟫_ℝ • (v - P i) := fun i => by
    unfold half; nth_rw 2 [eP i]; module
  have ht : ∀ i, turn v (e i) = ⟪v, e i⟫_ℝ • (v + cross v (P i)) := fun i => by
    unfold turn; nth_rw 2 [eP i]; rw [cross_smul, cross_add, cross_self]; module
  have ht' : ∀ i, turn (-v) (e i) = ⟪v, e i⟫_ℝ • (v - cross v (P i)) := fun i => by
    unfold turn; nth_rw 2 [eP i]; rw [cross_smul, cross_add, cross_neg, cross_neg, cross_self, inner_neg_left]
    module
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have allsame : (∀ i, ∃ t : ℝ, Q i = t • P i) ∨ ∀ i, ∃ t : ℝ, Q i = t • cross v (P i) := by
    rcases kind 0 with a | a <;> rcases kind 1 with b | b <;> rcases kind 2 with c | c
    · exact Or.inl fun i => by fin_cases i <;> assumption
    · exact (mix 2 0 1 d02.symm d12.symm d01 c a b).elim
    · exact (mix 1 0 2 d01.symm d12 d02 b a c).elim
    · exact (mix' 0 1 2 d01 d02 d12 a b c).elim
    · exact (mix 0 1 2 d01 d02 d12 a b c).elim
    · exact (mix' 1 0 2 d01.symm d12 d02 b a c).elim
    · exact (mix' 2 0 1 d02.symm d12.symm d01 c a b).elim
    · exact Or.inr fun i => by fin_cases i <;> assumption
  rcases allsame with h | h
  · choose t ht0 using h
    have pr : ∀ i j, i ≠ j → t i * t j = 1 := fun i j hij => by
      have := QQ i j hij
      rw [ht0, ht0, inner_smul_left, inner_smul_right, PP i j hij, conj_trivial] at this
      linarith
    rcases signs t (pr 0 1 d01) (pr 0 2 d02) (pr 1 2 d12) with s | s
    · exact Or.inl fun i => fin i (v + P i) (by rw [ht0, s, one_smul]) _ (eP i)
    · exact Or.inr (Or.inl fun i => fin i (v - P i) (by rw [ht0, s]; module) _ (hh i))
  · choose t ht0 using h
    have pr : ∀ i j, i ≠ j → t i * t j = 1 := fun i j hij => by
      have := QQ i j hij
      rw [ht0, ht0, inner_smul_left, inner_smul_right, cross_cross_inner, hv, vP, PP i j hij,
        conj_trivial] at this
      linarith
    rcases signs t (pr 0 1 d01) (pr 0 2 d02) (pr 1 2 d12) with s | s
    · exact Or.inr (Or.inr (Or.inl fun i => fin i (v + cross v (P i)) (by rw [ht0, s, one_smul]) _ (ht i)))
    · exact Or.inr (Or.inr (Or.inr fun i => fin i (v - cross v (P i)) (by rw [ht0, s]; module) _ (ht' i)))

end TwoStarsOut
