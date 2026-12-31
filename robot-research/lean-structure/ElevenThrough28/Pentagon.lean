import TwoMoreLines.Contacts

/-!
# Five centres in a pentagon (section 5)

* `gram_test`: three unit vectors, each at a right angle to a different ray of one base.
* `local_min`: a base that meets `X i` and `X (i+2)` and the pentagon base opposite to them forces a strict local minimum.
* `common_perp`: a base that meets the pentagon only in `X i`, `C (i+1)`, `C (i+2)`, `C (i+3)` contains the common perpendicular of `X i`, `C (i+2)`.
* `pentagon`: the conclusion, for any number of further bases.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28

open EndPrices TwoMoreLines

set_option linter.unusedSectionVars false

/-- Identities modulo 5. -/
macro "five" : tactic => `(tactic| (clear * -; decide +revert))

/-! ### Three rays, each at a right angle to a different ray of one base -/

/-- **The test of section 5.**  Unit vectors `X ⟂ a`, `Y ⟂ b`, `Z ⟂ c` for an orthonormal base `a, b, c`: the squares of their inner products
and twice the absolute product of the three add up to at most 1. -/
theorem gram_test {a b c X Y Z : E} (h : IsFrame a b c) (hX : ⟪X, X⟫_ℝ = 1) (hY : ⟪Y, Y⟫_ℝ = 1) (hZ : ⟪Z, Z⟫_ℝ = 1)
    (Xa : ⟪X, a⟫_ℝ = 0) (Yb : ⟪Y, b⟫_ℝ = 0) (Zc : ⟪Z, c⟫_ℝ = 0) :
    ⟪X, Y⟫_ℝ ^ 2 + ⟪X, Z⟫_ℝ ^ 2 + ⟪Y, Z⟫_ℝ ^ 2 + 2 * |⟪X, Y⟫_ℝ * ⟪X, Z⟫_ℝ * ⟪Y, Z⟫_ℝ| ≤ 1 := by
  rw [h.inner] at hX hY hZ
  rw [h.inner X Y, h.inner X Z, h.inner Y Z, Xa, Yb, Zc]
  rw [Xa] at hX; rw [Yb] at hY; rw [Zc] at hZ
  generalize ⟪X, b⟫_ℝ = p at *
  generalize ⟪X, c⟫_ℝ = q at *
  generalize ⟪Y, a⟫_ℝ = r at *
  generalize ⟪Y, c⟫_ℝ = s at *
  generalize ⟪Z, a⟫_ℝ = t at *
  generalize ⟪Z, b⟫_ℝ = u at *
  have hq : q ^ 2 = 1 - p ^ 2 := by linarith
  have hs : s ^ 2 = 1 - r ^ 2 := by linarith
  have hu : u ^ 2 = 1 - t ^ 2 := by linarith
  have e1 : (q * s) ^ 2 = (1 - p ^ 2) * (1 - r ^ 2) := by rw [mul_pow, hq, hs]
  have e2 : (p * u) ^ 2 = p ^ 2 * (1 - t ^ 2) := by rw [mul_pow, hu]
  have e3 : (p * s * t) ^ 2 = p ^ 2 * (1 - r ^ 2) * t ^ 2 := by rw [mul_pow, mul_pow, hs]
  have e4 : (q * r * u) ^ 2 = (1 - p ^ 2) * r ^ 2 * (1 - t ^ 2) := by rw [mul_pow, mul_pow, hq, hu]
  have h1 := sq_nonneg (p * s * t - q * r * u)
  have h2 := sq_nonneg (p * s * t + q * r * u)
  have k : ∀ P : ℝ, P = q * s * (p * u) * (r * t) → |P| ≤ (1 - ((q * s) ^ 2 + (p * u) ^ 2 + (r * t) ^ 2)) / 2 := by
    rintro P rfl
    rw [abs_le]
    constructor <;> nlinarith
  have := k ((0 * r + p * 0 + q * s) * (0 * t + p * u + q * 0) * (r * t + 0 * u + s * 0)) (by ring)
  simp only [zero_mul, mul_zero, zero_add, add_zero] at this ⊢
  linarith

/-- **A strict local minimum.**  `p, q, c` is a base with `X ⟂ q` and `Y ⟂ p`; a further base has a ray at a right angle to `X`, another one to `Y`,
and the third one to `c`.  Then `1 + 3 (X·Y)² ≤ (X·p)² + (Y·q)²`. -/
theorem local_min {p q c a b d X Y : E} (h : IsFrame p q c) (h' : IsFrame a b d) (hX : ⟪X, X⟫_ℝ = 1) (hY : ⟪Y, Y⟫_ℝ = 1)
    (Xq : ⟪X, q⟫_ℝ = 0) (Yp : ⟪Y, p⟫_ℝ = 0) (Xa : ⟪X, a⟫_ℝ = 0) (Yb : ⟪Y, b⟫_ℝ = 0) (cd : ⟪c, d⟫_ℝ = 0) :
    1 + 3 * ⟪X, Y⟫_ℝ ^ 2 ≤ ⟪X, p⟫_ℝ ^ 2 + ⟪Y, q⟫_ℝ ^ 2 := by
  have hc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.2.2.1]; norm_num
  have h1 := gram_test h' hX hY hc Xa Yb cd
  have e := h.inner X Y
  rw [Xq, Yp] at e
  have e' : ⟪X, Y⟫_ℝ = ⟪X, c⟫_ℝ * ⟪Y, c⟫_ℝ := by linarith
  rw [h.inner] at hX hY
  rw [Xq] at hX; rw [Yp] at hY
  have e2 : ⟪X, Y⟫_ℝ * ⟪X, c⟫_ℝ * ⟪Y, c⟫_ℝ = ⟪X, Y⟫_ℝ ^ 2 := by rw [mul_assoc, ← e', sq]
  rw [e2, abs_of_nonneg (sq_nonneg _)] at h1
  nlinarith

/-- **The sign argument.**  `x₂, x₃, c₂` is a base, `x₁ ⟂ x₂`, `x₄ ⟂ x₃`, `x₀ ⟂ x₁, x₄`, `c₁ ⟂ x₁, x₂`, `c₃ ⟂ x₃, x₄`, `v ⟂ c₁, c₃`.  Then
`(x₀·c₂)(v·v) = (x₀·v)(c₂·v)` is impossible. -/
theorem sign_false {x₀ x₁ x₂ x₃ x₄ c₁ c₂ c₃ v : E} (h : IsFrame x₂ x₃ c₂) (h12 : ⟪x₁, x₂⟫_ℝ = 0) (h43 : ⟪x₄, x₃⟫_ℝ = 0)
    (h01 : ⟪x₀, x₁⟫_ℝ = 0) (h04 : ⟪x₀, x₄⟫_ℝ = 0) (c11 : ⟪c₁, x₁⟫_ℝ = 0) (c12 : ⟪c₁, x₂⟫_ℝ = 0) (c33 : ⟪c₃, x₃⟫_ℝ = 0)
    (c34 : ⟪c₃, x₄⟫_ℝ = 0) (vc1 : ⟪v, c₁⟫_ℝ = 0) (vc3 : ⟪v, c₃⟫_ℝ = 0) (n0 : x₀ ≠ 0) (n1 : c₁ ≠ 0) (n3 : c₃ ≠ 0) (nv : v ≠ 0)
    (a0 : ⟪x₁, x₃⟫_ℝ ≠ 0) (b0 : ⟪x₁, c₂⟫_ℝ ≠ 0) (c0 : ⟪x₄, x₂⟫_ℝ ≠ 0) (d0 : ⟪x₄, c₂⟫_ℝ ≠ 0)
    (H : ⟪x₀, c₂⟫_ℝ * ⟪v, v⟫_ℝ = ⟪x₀, v⟫_ℝ * ⟪c₂, v⟫_ℝ) : False := by
  have pos : ∀ {u : E}, u ≠ 0 → 0 < ⟪u, x₂⟫_ℝ * ⟪u, x₂⟫_ℝ + ⟪u, x₃⟫_ℝ * ⟪u, x₃⟫_ℝ + ⟪u, c₂⟫_ℝ * ⟪u, c₂⟫_ℝ := fun {u} hu => by
    rw [← h.inner]; exact real_inner_self_pos.2 hu
  have p0 := pos n0
  have p1 := pos n1
  have p3 := pos n3
  have pv := pos nv
  rw [h.inner v v, h.inner x₀ v, real_inner_comm v c₂] at H
  rw [h.inner] at h01 h04 c11 c34 vc1 vc3
  rw [h12] at h01 c11; rw [h43] at h04 c34; rw [c12] at c11 vc1 p1; rw [c33] at c34 vc3 p3
  generalize ⟪x₁, x₃⟫_ℝ = a at *
  generalize ⟪x₁, c₂⟫_ℝ = b at *
  generalize ⟪x₄, x₂⟫_ℝ = c at *
  generalize ⟪x₄, c₂⟫_ℝ = d at *
  generalize ⟪c₁, x₃⟫_ℝ = p at *
  generalize ⟪c₁, c₂⟫_ℝ = q at *
  generalize ⟪c₃, x₂⟫_ℝ = r at *
  generalize ⟪c₃, c₂⟫_ℝ = s at *
  generalize ⟪x₀, x₂⟫_ℝ = e at *
  generalize ⟪x₀, x₃⟫_ℝ = f at *
  generalize ⟪x₀, c₂⟫_ℝ = g at *
  generalize ⟪v, x₂⟫_ℝ = h' at *
  generalize ⟪v, x₃⟫_ℝ = k at *
  generalize ⟪v, c₂⟫_ℝ = l at *
  have q0 : q ≠ 0 := by
    rintro rfl
    have : p * a = 0 := by linarith
    rcases mul_eq_zero.1 this with rfl | h
    · simp at p1
    · exact a0 h
  have s0 : s ≠ 0 := by
    rintro rfl
    have : r * c = 0 := by linarith
    rcases mul_eq_zero.1 this with rfl | h
    · simp at p3
    · exact c0 h
  have k1 : l * a = b * k := mul_left_cancel₀ q0 (by linear_combination a * vc1 - k * c11)
  have k2 : l * c = d * h' := mul_left_cancel₀ s0 (by linear_combination c * vc3 - h' * c34)
  have k3 : f * k = -(g * l) := mul_left_cancel₀ (mul_ne_zero a0 b0) (by linear_combination b * k * h01 + b * g * k1)
  have k4 : e * h' = -(g * l) := mul_left_cancel₀ (mul_ne_zero c0 d0) (by linear_combination d * h' * h04 + d * g * k2)
  have k5 : g * (h' * h' + k * k + 2 * (l * l)) = 0 := by linear_combination H + l * k3 + l * k4
  have g0 : g = 0 := by
    rcases mul_eq_zero.1 k5 with h | h
    · exact h
    · nlinarith [mul_self_nonneg l]
  subst g0
  have f0 : f = 0 := by
    have : f * a = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right a0
  have e0 : e = 0 := by
    have : e * c = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right c0
  subst f0 e0
  simp at p0

/-! ### The pentagon -/

/-- Five bases `{X i, X (i+1), C i}` (`i` modulo 5) in a ring. -/
structure Pent {V : Type} [Fintype V] (G : SimpleGraph V) (X C : Fin 5 → V) : Prop where
  base : ∀ i, ({X i, X (i + 1), C i} : Finset V) ∈ bases G
  inj : Function.Injective X
  ne : ∀ i j, X i ≠ C j

/-- The unit vector of a ray. -/
noncomputable def un {V : Type} (x : V → E) (v : V) : E := (‖x v‖⁻¹ : ℝ) • x v

section
variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem un_inner (hx : Cutting.IsRays x) (v : V) : ⟪un x v, un x v⟫_ℝ = 1 := by
  have := norm_smul_inv_norm (𝕜 := ℝ) (hx.ne_zero v)
  rw [real_inner_self_eq_norm_sq, show ‖un x v‖ = 1 from this]; norm_num

theorem un_orth {u v : V} (h : (𝔾).Adj u v) : ⟪un x u, un x v⟫_ℝ = 0 := by
  simp [un, real_inner_smul_left, real_inner_smul_right, h.2]

theorem un_ne (hx : Cutting.IsRays x) {u v : V} (huv : u ≠ v) (h : ¬(𝔾).Adj u v) : ⟪un x u, un x v⟫_ℝ ≠ 0 := by
  have : ⟪x u, x v⟫_ℝ ≠ 0 := fun k => h ⟨huv, k⟩
  simp [un, real_inner_smul_left, real_inner_smul_right, this, hx.ne_zero]

theorem un_ne_zero (hx : Cutting.IsRays x) (v : V) : un x v ≠ 0 := by simp [un, hx.ne_zero]

theorem un_frame (hx : Cutting.IsRays x) {a b c : V} (h : ({a, b, c} : Finset V) ∈ bases 𝔾) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    IsFrame (un x a) (un x b) (un x c) :=
  ⟨norm_smul_inv_norm (𝕜 := ℝ) (hx.ne_zero a), norm_smul_inv_norm (𝕜 := ℝ) (hx.ne_zero b), norm_smul_inv_norm (𝕜 := ℝ) (hx.ne_zero c),
    un_orth (adj_of h (by simp) (by simp) ab), un_orth (adj_of h (by simp) (by simp) ac), un_orth (adj_of h (by simp) (by simp) bc)⟩

/-- Two different rays: the squared cosine is less than 1. -/
theorem un_lt (hx : Cutting.IsRays x) {u v : V} (huv : u ≠ v) : ⟪un x u, un x v⟫_ℝ ^ 2 < 1 := by
  have e : ⟪un x u, un x v⟫_ℝ = ⟪x u, x v⟫_ℝ / (‖x u‖ * ‖x v‖) := by
    simp only [un, real_inner_smul_left, real_inner_smul_right]
    have := norm_ne_zero_iff.2 (hx.ne_zero u)
    have := norm_ne_zero_iff.2 (hx.ne_zero v)
    field_simp
  rw [e, ← sq_abs, sq_lt_one_iff₀ (abs_nonneg _)]
  refine lt_of_le_of_ne (abs_real_inner_div_norm_mul_norm_le_one _ _) fun h => ?_
  obtain ⟨-, r, -, h2⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff _ _).1 h
  exact hx.not_parallel u v huv r h2

namespace Pent

variable {X C : Fin 5 → V}

theorem adj_succ (P : Pent 𝔾 X C) (i : Fin 5) : (𝔾).Adj (X i) (X (i + 1)) :=
  adj_of (P.base i) (by simp) (by simp) fun e => absurd (P.inj e) (by five)

theorem adj_c (P : Pent 𝔾 X C) (i : Fin 5) : (𝔾).Adj (X i) (C i) := adj_of (P.base i) (by simp) (by simp) (P.ne _ _)
theorem adj_c' (P : Pent 𝔾 X C) (i : Fin 5) : (𝔾).Adj (X (i + 1)) (C i) := adj_of (P.base i) (by simp) (by simp) (P.ne _ _)

theorem frame (P : Pent 𝔾 X C) (hx : Cutting.IsRays x) (i : Fin 5) : IsFrame (un x (X i)) (un x (X (i + 1))) (un x (C i)) :=
  un_frame hx (P.base i) (P.adj_succ i).ne (P.adj_c i).ne (P.adj_c' i).ne

/-- A base *meets* the ray `v`: one of its rays is at a right angle to `v`. -/
def Hits (G : SimpleGraph V) (D : Finset V) (v : V) : Prop := ∃ d ∈ D, G.Adj v d

/-- The squared cosine of the two centres `X i` and `X (i+2)`. -/
noncomputable def tt (x : V → E) (X : Fin 5 → V) (i : Fin 5) : ℝ := ⟪un x (X i), un x (X (i + 2))⟫_ℝ ^ 2

variable (P : Pent (orthGraph x) X C) (hx : Cutting.IsRays x) (hN : NoSquare (orthGraph x)) {D : Finset V} (hD : D ∈ bases (orthGraph x))
  (hd : ∀ i, Disjoint ({X i, X (i + 1), C i} : Finset V) D)
include P hx hN hD hd

/-- A base in contact with the base `i` of the pentagon meets exactly one of its rays. -/
theorem one (i : Fin 5) {u v : V} (hu : u ∈ ({X i, X (i + 1), C i} : Finset V)) (hv : v ∈ ({X i, X (i + 1), C i} : Finset V))
    (h1 : Hits 𝔾 D u) (h2 : Hits 𝔾 D v) : u = v := by
  obtain ⟨d, d1, d2⟩ := h1
  obtain ⟨e, e1, e2⟩ := h2
  exact (one_contact hN (P.base i) hD (hd i) hu hv d1 e1 d2 e2).1

/-- One ray of `D` does not meet both of two rays with a common neighbour in the pentagon. -/
theorem apart (i : Fin 5) {u v p : V} (hp : p ∈ ({X i, X (i + 1), C i} : Finset V)) (huv : u ≠ v) (pu : (𝔾).Adj u p) (pv : (𝔾).Adj v p)
    {d : V} (h : d ∈ D) (h1 : (𝔾).Adj u d) (h2 : (𝔾).Adj v d) : False :=
  hN u v p d huv (fun e => Finset.disjoint_left.1 (hd i) hp (e ▸ h)) pu h1 pv h2

/-- The third ray of a base. -/
theorem third_ray {d e : V} (h1 : d ∈ D) (h2 : e ∈ D) (hde : d ≠ e) {f : V} (h3 : f ∈ D) (h4 : d ≠ f) (h5 : e ≠ f) :
    IsFrame (un x d) (un x e) (un x f) := by
  have : ({d, e, f} : Finset V) = D := by
    refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [(mem_bases.1 hD).card_eq, Finset.card_eq_three.2 ⟨d, e, f, hde, h4, h5, rfl⟩])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  exact un_frame hx (this ▸ hD) hde h4 h5

/-- **Two centre hits**: a base in contact with all five bases of the pentagon that meets `X i` and `X (i+2)`: both other diagonals at these
centres have a larger squared cosine. -/
theorem two_hits (hc : ∀ i, ∃ u ∈ ({X i, X (i + 1), C i} : Finset V), Hits 𝔾 D u) {i : Fin 5} (h1 : Hits 𝔾 D (X i)) (h2 : Hits 𝔾 D (X (i + 2))) :
    tt x X i < tt x X (i + 2) ∧ tt x X i < tt x X (i + 3) := by
  have e1 : i + 3 + 1 = i + 4 := by five
  have e2 : i + 4 + 1 = i := by five
  have e3 : i + 2 + 1 = i + 3 := by five
  have e4 : i + 2 + 2 = i + 4 := by five
  have e5 : i + 3 + 2 = i := by five
  -- the base opposite to the two centres is met in `C (i+3)`
  have h3 : Hits 𝔾 D (C (i + 3)) := by
    obtain ⟨u, hu, hh⟩ := hc (i + 3)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · have := P.one hx hN hD hd (i + 2) (by simp) (by simp [e3]) h2 hh
      exact absurd (P.inj this) (by five)
    · rw [e1] at hh
      have := P.one hx hN hD hd (i + 4) (by simp) (by simp [e2]) hh h1
      exact absurd (P.inj this) (by five)
    · exact hh
  obtain ⟨a, a1, a2⟩ := h1
  obtain ⟨b, b1, b2⟩ := h2
  obtain ⟨d, d1, d2⟩ := h3
  have n1 : X i ≠ X (i + 2) := fun e => absurd (P.inj e) (by five)
  have p1 := P.adj_succ i
  have p2 := P.adj_succ (i + 1)
  rw [show i + 1 + 1 = i + 2 by five] at p2
  have p3 := P.adj_succ (i + 2)
  rw [e3] at p3
  have p4 := P.adj_succ (i + 4)
  rw [e2] at p4
  have p5 := P.adj_c (i + 3)
  have p6 := P.adj_c' (i + 3)
  rw [e1] at p6
  have ab : a ≠ b := fun e => P.apart hx hN hD hd i (p := X (i + 1)) (by simp) n1 p1 p2.symm a1 a2 (e ▸ b2)
  have bd : b ≠ d := fun e => P.apart hx hN hD hd (i + 3) (p := X (i + 3)) (by simp) (P.ne _ _) p3 p5.symm b1 b2 (e ▸ d2)
  have ad : a ≠ d := fun e => P.apart hx hN hD hd (i + 4) (p := X (i + 4)) (by simp) (P.ne _ _) p4.symm p6.symm a1 a2 (e ▸ d2)
  have F := P.frame hx (i + 3)
  rw [e1] at F
  have key := local_min F (P.third_ray hx hN hD hd a1 b1 ab d1 ad bd) (un_inner hx (X i)) (un_inner hx (X (i + 2))) (un_orth p4.symm) (un_orth p3)
    (un_orth a2) (un_orth b2) (un_orth d2)
  have l1 := un_lt hx (u := X i) (v := X (i + 3)) fun e => absurd (P.inj e) (by five)
  have l2 := un_lt hx (u := X (i + 2)) (v := X (i + 4)) fun e => absurd (P.inj e) (by five)
  have t0 : tt x X i = ⟪un x (X i), un x (X (i + 2))⟫_ℝ ^ 2 := rfl
  have t2 : tt x X (i + 2) = ⟪un x (X (i + 2)), un x (X (i + 4))⟫_ℝ ^ 2 := by rw [tt, e4]
  have t3 : tt x X (i + 3) = ⟪un x (X i), un x (X (i + 3))⟫_ℝ ^ 2 := by rw [tt, e5, real_inner_comm]
  have := sq_nonneg ⟪un x (X i), un x (X (i + 2))⟫_ℝ
  rw [t0, t2, t3]
  constructor <;> linarith

/-- **One centre hit**: a base in contact with all five bases of the pentagon that meets only the centre `X i` contains the common perpendicular of
`X i` and `C (i+2)`. -/
theorem one_hit (hc : ∀ i, ∃ u ∈ ({X i, X (i + 1), C i} : Finset V), Hits 𝔾 D u) {i : Fin 5} (h1 : Hits 𝔾 D (X i))
    (h2 : ∀ j ≠ i, ¬Hits 𝔾 D (X j)) : ∃ d ∈ D, (𝔾).Adj (X i) d ∧ (𝔾).Adj (C (i + 2)) d := by
  have q1 : i + 1 ≠ i := by five
  have q2 : i + 2 ≠ i := by five
  have q3 : i + 3 ≠ i := by five
  have q4 : i + 4 ≠ i := by five
  have e1 : i + 3 + 1 = i + 4 := by five
  have e2 : i + 4 + 1 = i := by five
  have e3 : i + 2 + 1 = i + 3 := by five
  have e4 : i + 1 + 1 = i + 2 := by five
  have hC : ∀ j, j ≠ i → j + 1 ≠ i → Hits 𝔾 D (C j) := fun j j1 j2 => by
    obtain ⟨u, hu, hh⟩ := hc j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [absurd hh (h2 _ j1), absurd hh (h2 _ j2), hh]
  obtain ⟨a, a1, a2⟩ := h1
  obtain ⟨b, b1, b2⟩ := hC (i + 1) q1 (e4 ▸ q2)
  obtain ⟨c, c1, c2⟩ := hC (i + 2) q2 (e3 ▸ q3)
  obtain ⟨d, d1, d2⟩ := hC (i + 3) q3 (e1 ▸ q4)
  by_cases ac : a = c
  · exact ⟨a, a1, a2, ac ▸ c2⟩
  exfalso
  have x01 := P.adj_succ i
  have x12 := P.adj_succ (i + 1); rw [e4] at x12
  have x23 := P.adj_succ (i + 2); rw [e3] at x23
  have x34 := P.adj_succ (i + 3); rw [e1] at x34
  have x40 := P.adj_succ (i + 4); rw [e2] at x40
  have c11 := P.adj_c (i + 1)
  have c12 := P.adj_c' (i + 1); rw [e4] at c12
  have c22 := P.adj_c (i + 2)
  have c23 := P.adj_c' (i + 2); rw [e3] at c23
  have c33 := P.adj_c (i + 3)
  have c34 := P.adj_c' (i + 3); rw [e1] at c34
  -- no two neighbours in the ring are met by the same ray
  have n12 : C (i + 1) ≠ C (i + 2) := fun e => by
    have h3 := P.base (i + 1); rw [e4] at h3
    have h4 := P.base (i + 2); rw [e3] at h4
    have := base_unique hN h3 h4 (a := X (i + 2)) (b := C (i + 1)) (P.ne _ _) (by simp) (by simp) (by simp) (by simp [e])
    have h5 : X (i + 1) ∈ ({X (i + 2), X (i + 3), C (i + 2)} : Finset V) := this ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, P.inj.eq_iff, P.ne, or_false] at h5
    revert h5; five
  have n23 : C (i + 2) ≠ C (i + 3) := fun e => by
    have h3 := P.base (i + 2); rw [e3] at h3
    have h4 := P.base (i + 3); rw [e1] at h4
    have := base_unique hN h3 h4 (a := X (i + 3)) (b := C (i + 2)) (P.ne _ _) (by simp) (by simp) (by simp) (by simp [e])
    have h5 : X (i + 2) ∈ ({X (i + 3), X (i + 4), C (i + 3)} : Finset V) := this ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, P.inj.eq_iff, P.ne, or_false] at h5
    revert h5; five
  have ab : a ≠ b := fun e => P.apart hx hN hD hd i (p := X (i + 1)) (by simp) (P.ne _ _) x01 c11.symm a1 a2 (e ▸ b2)
  have bc : b ≠ c := fun e => P.apart hx hN hD hd (i + 2) (p := X (i + 2)) (by simp) n12 c12.symm c22.symm b1 b2 (e ▸ c2)
  have cd : c ≠ d := fun e => P.apart hx hN hD hd (i + 3) (p := X (i + 3)) (by simp) n23 c23.symm c33.symm c1 c2 (e ▸ d2)
  have ad : a ≠ d := fun e => P.apart hx hN hD hd (i + 4) (p := X (i + 4)) (by simp) (P.ne _ _) x40.symm c34.symm a1 a2 (e ▸ d2)
  -- so `b = d`
  have bd : b = d := by
    by_contra bd
    have : ({a, b, c, d} : Finset V) ⊆ D := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [(mem_bases.1 hD).card_eq, Finset.card_insert_of_notMem (by simp [ab, ac, ad]), Finset.card_eq_three.2 ⟨b, c, d, bc, bd, cd, rfl⟩] at this
    omega
  subst bd
  have F := P.frame hx (i + 2); rw [e3] at F
  have F' := P.third_ray hx hN hD hd a1 c1 ac b1 ab bc.symm
  have na : ∀ j k, j ≠ k → j + 1 ≠ k → k + 1 ≠ j → ¬(𝔾).Adj (X j) (X k) := fun j k h1 h2 h3 h => by
    have : j + 2 = k ∨ k + 2 = j := by revert h1 h2 h3; five
    rcases this with rfl | rfl
    · have := base_of (P.adj_succ j) h (by have := P.adj_succ (j + 1); rwa [add_assoc] at this)
      have := base_unique hN this (P.base j) (P.adj_succ j).ne (by simp) (by simp) (by simp) (by simp)
      have h5 : X (j + 2) ∈ ({X j, X (j + 1), C j} : Finset V) := this ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, P.inj.eq_iff, P.ne, or_false] at h5
      revert h5; five
    · have := base_of (P.adj_succ k) h.symm (by have := P.adj_succ (k + 1); rwa [add_assoc] at this)
      have := base_unique hN this (P.base k) (P.adj_succ k).ne (by simp) (by simp) (by simp) (by simp)
      have h5 : X (k + 2) ∈ ({X k, X (k + 1), C k} : Finset V) := this ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, P.inj.eq_iff, P.ne, or_false] at h5
      revert h5; five
  have nac : ∀ j, j = i + 1 ∨ j = i + 4 → ¬(𝔾).Adj (X j) (C (i + 2)) := fun j hj h => by
    have hb := P.base (i + 2); rw [e3] at hb
    rcases hj with rfl | rfl
    · have := mem_of_two hN hb (v := X (i + 1)) (a := X (i + 2)) (b := C (i + 2)) (by simp) (by simp) (P.ne _ _) x12 h
      simp only [Finset.mem_insert, Finset.mem_singleton, P.inj.eq_iff, P.ne, or_false] at this
      revert this; five
    · have := mem_of_two hN hb (v := X (i + 4)) (a := X (i + 3)) (b := C (i + 2)) (by simp) (by simp) (P.ne _ _) x34.symm h
      simp only [Finset.mem_insert, Finset.mem_singleton, P.inj.eq_iff, P.ne, or_false] at this
      revert this; five
  refine sign_false (x₀ := un x (X i)) (x₁ := un x (X (i + 1))) (x₄ := un x (X (i + 4))) (c₁ := un x (C (i + 1))) (c₃ := un x (C (i + 3)))
    (v := un x b) F (un_orth x12) (un_orth x34.symm) (un_orth x01) (un_orth x40.symm) (un_orth c11.symm) (un_orth c12.symm) (un_orth c33.symm)
    (un_orth c34.symm) (un_orth b2.symm) (un_orth d2.symm) (un_ne_zero hx _) (un_ne_zero hx _) (un_ne_zero hx _) (un_ne_zero hx _)
    (un_ne hx (fun e => absurd (P.inj e) (by five)) (na _ _ (by five) (by five) (by five)))
    (un_ne hx (P.ne _ _) (nac _ (Or.inl rfl)))
    (un_ne hx (fun e => absurd (P.inj e) (by five)) (na _ _ (by five) (by five) (by five)))
    (un_ne hx (P.ne _ _) (nac _ (Or.inr rfl))) ?_
  rw [F'.inner (un x (X i)) (un x (C (i + 2))), un_orth a2, un_orth c2, un_inner hx b]
  ring

end Pent

/-- **Section 5, for any number of further bases.**  Bases `𝓛`, disjoint from the pentagon and from each other, each with a right angle to each of
the five bases of the pentagon: at some centre `X i` of the pentagon at most one of them has a neighbour. -/
theorem pentagon {X C : Fin 5 → V} (P : Pent 𝔾 X C) (hx : Cutting.IsRays x) {L : Finset (Finset V)} (hL : L ⊆ bases 𝔾)
    (hd : ∀ D ∈ L, ∀ i, Disjoint ({X i, X (i + 1), C i} : Finset V) D) (hdd : ∀ D ∈ L, ∀ D' ∈ L, D ≠ D' → Disjoint D D')
    (hc : ∀ D ∈ L, ∀ i, ∃ u ∈ ({X i, X (i + 1), C i} : Finset V), ∃ d ∈ D, (𝔾).Adj u d) :
    ∃ i, ({D ∈ L | ∃ d ∈ D, (𝔾).Adj (X i) d} : Finset (Finset V)).card ≤ 1 := by
  by_contra hn
  push Not at hn
  have hN : NoSquare 𝔾 := noSquare_of ⟨hx.ne_zero, hx.not_parallel, fun _ _ h => h.2⟩
  let U : Fin 5 → Prop := fun i => ∃ D ∈ L, Pent.Hits 𝔾 D (X i) ∧ Pent.Hits 𝔾 D (X (i + 2))
  have hU : ∀ i, U i → Pent.tt x X i < Pent.tt x X (i + 2) ∧ Pent.tt x X i < Pent.tt x X (i + 3) := fun i ⟨D, h, h1, h2⟩ =>
    P.two_hits hx hN (hL h) (hd D h) (hc D h) h1 h2
  have h1 : ∀ i, ¬(U i ∧ U (i + 2)) := fun i ⟨a, b⟩ => by
    have h1 := (hU i a).1
    have h2 := (hU _ b).2
    rw [show i + 2 + 3 = i by five] at h2
    exact lt_asymm h1 h2
  have h2 : ∀ i, U i ∨ U (i + 3) := fun i => by
    by_contra hu
    push Not at hu
    obtain ⟨D, hD, D', hD', hne⟩ := Finset.one_lt_card.1 (hn i)
    have key : ∀ D ∈ ({D ∈ L | ∃ d ∈ D, (𝔾).Adj (X i) d} : Finset (Finset V)), ∃ d ∈ D, (𝔾).Adj (X i) d ∧ (𝔾).Adj (C (i + 2)) d := fun D hD => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hD
      refine P.one_hit hx hN (hL h1) (hd D h1) (hc D h1) h2 fun j hj hh => ?_
      have : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j + 1 = i := by revert hj; five
      rcases this with rfl | rfl | rfl | rfl
      · exact absurd (P.inj (P.one hx hN (hL h1) (hd D h1) i (by simp) (by simp) h2 hh)) (by five)
      · exact hu.1 ⟨D, h1, h2, hh⟩
      · exact hu.2 ⟨D, h1, hh, by rwa [show i + 3 + 2 = i by five]⟩
      · exact absurd (P.inj (P.one hx hN (hL h1) (hd D h1) j (by simp) (by simp) h2 hh)) (by five)
    obtain ⟨d, d1, d2, d3⟩ := key D hD
    obtain ⟨e, e1, e2, e3⟩ := key D' hD'
    have : d = e := by
      by_contra hde
      exact hN (X i) (C (i + 2)) d e (P.ne _ _) hde d2 e2 d3 e3
    subst this
    exact Finset.disjoint_left.1 (hdd D (Finset.mem_filter.1 hD).1 D' (Finset.mem_filter.1 hD').1 hne) d1 e1
  have odd : ∀ u : Fin 5 → Bool, ¬((∀ i, ¬(u i = true ∧ u (i + 2) = true)) ∧ ∀ i, u i = true ∨ u (i + 3) = true) := by decide +kernel
  exact odd (fun i => decide (U i)) ⟨fun i h => h1 i (by simpa using h), fun i => by simpa using h2 i⟩

end

end ElevenThrough28
