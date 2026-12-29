import FourGraphs.Statement

/-!
# One ray at the pole, the others as cross products

Reusable lemmas.  `P3` is ℝ³ with plain coordinates.  `On v K`: `v` is a nonzero multiple of `K`.

* `exists_coords`: orthogonal nonzero `e`, `u` can be put at `(0,0,*)` and `(*,0,0)`.
* `reference`: a base through the pole's plane whose two other rays are not the pole:
  `(1,0,0), (0,t,1), (0,1,-t)` with `t ≠ 0`.
* `satellite`: another base `u, m, n` with `u` in the pole's plane and `m` orthogonal to
  `(0,1,-k)`, `k ≠ 0`: `(1,s,0), (-ks,k,1), (-s,1,-k(1+s²))`.
* `On.cross`: a ray orthogonal to two different rays.   `On.lin`: a ray in the plane of two rays.
* `On.dot`, `On.last`: the last right angle is a polynomial equation in the parameters.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourGraphs

/-- ℝ³ with plain coordinates. -/
@[ext] structure P3 where
  x : ℝ
  y : ℝ
  z : ℝ

namespace P3
/-- Inner product. -/
def dot (v w : P3) : ℝ := v.x * w.x + v.y * w.y + v.z * w.z
/-- Multiple of a vector. -/
def sc (r : ℝ) (v : P3) : P3 := ⟨r * v.x, r * v.y, r * v.z⟩
/-- Cross product. -/
def cross (v w : P3) : P3 :=
  ⟨v.y * w.z - v.z * w.y, v.z * w.x - v.x * w.z, v.x * w.y - v.y * w.x⟩
end P3
open P3

/-- `v` is a nonzero multiple of `K`. -/
def On (v K : P3) : Prop := ∃ c : ℝ, c ≠ 0 ∧ v = sc c K

theorem dot_comm (v w : P3) : dot v w = dot w v := by simp only [dot]; ring

theorem eq_zero_of_dot {v : P3} (h : dot v v = 0) : v = ⟨0, 0, 0⟩ := by
  simp only [dot] at h
  ext <;> simp only <;> nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]

/-- **Coordinates.**  For orthogonal nonzero vectors `e`, `u` there are coordinates of ℝ³ (inner
products are kept) with `e` on the third axis (the pole) and `u` on the first. -/
theorem exists_coords {e u : E} (he : e ≠ 0) (hu : u ≠ 0) (h : ⟪e, u⟫_ℝ = 0) :
    ∃ φ : E → P3, (∀ v w, dot (φ v) (φ w) = ⟪v, w⟫_ℝ) ∧ (φ e).x = 0 ∧ (φ e).y = 0 ∧
      (φ u).y = 0 ∧ (φ u).z = 0 := by
  let f : Fin 3 → E := ![‖u‖⁻¹ • u, 0, ‖e‖⁻¹ • e]
  have h' : ⟪u, e⟫_ℝ = 0 := by rwa [real_inner_comm]
  have nu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have ne : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  have hf : Orthonormal ℝ (({0, 2} : Set (Fin 3)).domRestrict f) := by
    have f0 : f 0 = ‖u‖⁻¹ • u := rfl
    have f2 : f 2 = ‖e‖⁻¹ • e := rfl
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · show ‖f 0‖ = 1
        rw [f0, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nu]
      · show ‖f 2‖ = 1
        rw [f2, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ne]
    · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
      · exact absurd rfl hij
      · show ⟪f 0, f 2⟫_ℝ = 0
        rw [f0, f2, real_inner_smul_left, real_inner_smul_right, h', mul_zero, mul_zero]
      · show ⟪f 2, f 0⟫_ℝ = 0
        rw [f0, f2, real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 : b 0 = ‖u‖⁻¹ • u := hb 0 (by simp)
  have b2 : b 2 = ‖e‖⁻¹ • e := hb 2 (by simp)
  have eu : e = ‖e‖ • b 2 := by rw [b2, smul_smul, mul_inv_cancel₀ ne, one_smul]
  have uu : u = ‖u‖ • b 0 := by rw [b0, smul_smul, mul_inv_cancel₀ nu, one_smul]
  have o : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0 := fun i j hij => b.orthonormal.2 hij
  refine ⟨fun v => ⟨⟪v, b 0⟫_ℝ, ⟪v, b 1⟫_ℝ, ⟪v, b 2⟫_ℝ⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    rw [← b.sum_inner_mul_inner v w, Fin.sum_univ_three]
    simp only [dot, real_inner_comm]
  · show ⟪e, b 0⟫_ℝ = 0
    rw [eu, real_inner_smul_left, o 2 0 (by decide), mul_zero]
  · show ⟪e, b 1⟫_ℝ = 0
    rw [eu, real_inner_smul_left, o 2 1 (by decide), mul_zero]
  · show ⟪u, b 1⟫_ℝ = 0
    rw [uu, real_inner_smul_left, o 0 1 (by decide), mul_zero]
  · show ⟪u, b 2⟫_ℝ = 0
    rw [uu, real_inner_smul_left, o 0 2 (by decide), mul_zero]

/-- The graph problem in plain coordinates, with the pole and one more ray put on the axes. -/
theorem to_coords {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → E} (h : IsSolution G x)
    {D : List (Fin n × Fin n)} (hD : DifferentOn x D) {e u : Fin n} (eu : G.Adj e u) :
    ∃ v : Fin n → P3, (∀ i, v i ≠ ⟨0, 0, 0⟩) ∧ (∀ i j, G.Adj i j → dot (v i) (v j) = 0) ∧
      (∀ p ∈ D, ∀ r : ℝ, v p.2 ≠ sc r (v p.1)) ∧
      (v e).x = 0 ∧ (v e).y = 0 ∧ (v u).y = 0 ∧ (v u).z = 0 := by
  obtain ⟨φ, hφ, h1, h2, h3, h4⟩ := exists_coords (h.ne_zero e) (h.ne_zero u) (h.orth e u eu)
  refine ⟨fun i => φ (x i), ?_, ?_, ?_, h1, h2, h3, h4⟩
  · intro i hi
    have := hφ (x i) (x i)
    simp only [hi, dot] at this
    exact h.ne_zero i (inner_self_eq_zero.1 (this.symm.trans (by ring)))
  · intro i j hij; rw [hφ]; exact h.orth i j hij
  · intro p hp r hr
    refine hD p hp r (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
    have a1 := hφ (x p.2) (x p.2)
    have a2 := hφ (x p.2) (x p.1)
    have a3 := hφ (x p.1) (x p.1)
    simp only at hr
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (x p.2) (x p.1)]
    rw [← a1, ← a3, ← a2, hr]
    simp only [dot, sc]; ring

/-- Orthogonal rays are different. -/
theorem ne_of_orth {v w : P3} (hw : w ≠ ⟨0, 0, 0⟩) (h : dot v w = 0) (r : ℝ) : w ≠ sc r v := by
  intro e
  apply hw
  apply eq_zero_of_dot
  have : dot w w = r * dot v w := by nth_rw 1 [e]; simp only [dot, sc]; ring
  rw [this, h, mul_zero]

theorem On.rescale {v K K' : P3} (h : On v K) (d : ℝ) (hd : d ≠ 0) (e : K = sc d K') : On v K' := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c * d, mul_ne_zero hc hd, by subst e; ext <;> simp only [sc] <;> ring⟩

/-- **The last right angle**, both rays known. -/
theorem On.dot {v w P Q : P3} (hv : On v P) (hw : On w Q) (h : dot v w = 0) : P3.dot P Q = 0 := by
  obtain ⟨c, hc, rfl⟩ := hv
  obtain ⟨d, hd, rfl⟩ := hw
  have : c * d * P3.dot P Q = 0 := by rw [← h]; simp only [P3.dot, sc]; ring
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hc hd)

/-- **Cross product.**  A ray orthogonal to two rays on different lines is on their cross product.
`g` is a common factor that may be taken out. -/
theorem On.cross {p q w P Q K : P3} (hp : On p P) (hq : On q Q) (hne : ∀ r : ℝ, q ≠ sc r p)
    (p0 : p ≠ ⟨0, 0, 0⟩) (w0 : w ≠ ⟨0, 0, 0⟩) (pw : P3.dot p w = 0) (qw : P3.dot q w = 0)
    (g : ℝ) (hK : P3.cross P Q = sc g K) : On w K := by
  have key : ∃ c, w = sc c (P3.cross p q) := by
    have hN : P3.dot (P3.cross p q) (P3.cross p q) ≠ 0 := by
      intro h0
      have h1 := eq_zero_of_dot h0
      have hpp : P3.dot p p ≠ 0 := fun h => p0 (eq_zero_of_dot h)
      apply hne (P3.dot p q / P3.dot p p)
      simp only [P3.cross, P3.mk.injEq] at h1
      obtain ⟨a, b, c⟩ := h1
      ext <;> simp only [sc] <;> rw [div_mul_eq_mul_div, eq_div_iff hpp] <;> simp only [P3.dot]
      · linear_combination p.z * b - p.y * c
      · linear_combination p.x * c - p.z * a
      · linear_combination p.y * a - p.x * b
    refine ⟨P3.dot w (P3.cross p q) / P3.dot (P3.cross p q) (P3.cross p q), ?_⟩
    ext <;> simp only [sc] <;> rw [div_mul_eq_mul_div, eq_div_iff hN] <;>
      simp only [P3.dot, P3.cross] at pw qw ⊢
    · linear_combination (q.y * (p.x * q.y - p.y * q.x) - q.z * (p.z * q.x - p.x * q.z)) * pw -
        (p.y * (p.x * q.y - p.y * q.x) - p.z * (p.z * q.x - p.x * q.z)) * qw
    · linear_combination (q.z * (p.y * q.z - p.z * q.y) - q.x * (p.x * q.y - p.y * q.x)) * pw -
        (p.z * (p.y * q.z - p.z * q.y) - p.x * (p.x * q.y - p.y * q.x)) * qw
    · linear_combination (q.x * (p.z * q.x - p.x * q.z) - q.y * (p.y * q.z - p.z * q.y)) * pw -
        (p.x * (p.z * q.x - p.x * q.z) - p.y * (p.y * q.z - p.z * q.y)) * qw
  obtain ⟨c, hc⟩ := key
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  have hw : w = sc (c * a * b * g) K := by
    simp only [P3.cross, sc, P3.mk.injEq] at hK
    obtain ⟨k1, k2, k3⟩ := hK
    rw [hc]; ext <;> simp only [sc, P3.cross]
    · linear_combination c * a * b * k1
    · linear_combination c * a * b * k2
    · linear_combination c * a * b * k3
  exact ⟨_, fun h => w0 (by rw [hw, h]; ext <;> simp [sc]), hw⟩

/-- The same with the cross product written out. -/
theorem On.cross' {p q w P Q : P3} (hp : On p P) (hq : On q Q) (hne : ∀ r : ℝ, q ≠ sc r p)
    (p0 : p ≠ ⟨0, 0, 0⟩) (w0 : w ≠ ⟨0, 0, 0⟩) (pw : P3.dot p w = 0) (qw : P3.dot q w = 0) :
    On w (P3.cross P Q) := On.cross hp hq hne p0 w0 pw qw 1 (by ext <;> simp [sc])

/-- **The last right angle**, one ray `w` known only as orthogonal to `p` and `q`. -/
theorem On.last {p q w z P Q Z : P3} (hp : On p P) (hq : On q Q) (hz : On z Z)
    (hne : ∀ r : ℝ, q ≠ sc r p) (p0 : p ≠ ⟨0, 0, 0⟩) (w0 : w ≠ ⟨0, 0, 0⟩)
    (pw : P3.dot p w = 0) (qw : P3.dot q w = 0) (wz : P3.dot w z = 0) :
    P3.dot (P3.cross P Q) Z = 0 :=
  (On.cross' hp hq hne p0 w0 pw qw).dot hz wz

/-- **A ray in the plane of `p` and `q`** (all three orthogonal to `z`), not equal to `q`: on
`P + f Q` for some `f`. -/
theorem On.lin {p q w z P Q : P3} (hp : On p P) (hq : On q Q) (hne : ∀ r : ℝ, q ≠ sc r p)
    (p0 : p ≠ ⟨0, 0, 0⟩) (z0 : z ≠ ⟨0, 0, 0⟩) (wq : ∀ r : ℝ, w ≠ sc r q)
    (zp : P3.dot z p = 0) (zq : P3.dot z q = 0) (zw : P3.dot z w = 0) :
    ∃ f : ℝ, On w ⟨P.x + f * Q.x, P.y + f * Q.y, P.z + f * Q.z⟩ := by
  have hz : On z (P3.cross p q) :=
    On.cross (P := p) (Q := q) ⟨1, one_ne_zero, by ext <;> simp [sc]⟩
      ⟨1, one_ne_zero, by ext <;> simp [sc]⟩ hne p0 z0 (by rwa [dot_comm]) (by rwa [dot_comm]) 1
      (by ext <;> simp [sc])
  obtain ⟨c, hc, rfl⟩ := hz
  have hN : P3.dot (P3.cross p q) (P3.cross p q) ≠ 0 := by
    intro h; apply z0; rw [eq_zero_of_dot h]; ext <;> simp [sc]
  have hw : P3.dot (P3.cross p q) w = 0 := by
    refine (mul_eq_zero.1 (?_ : c * P3.dot (P3.cross p q) w = 0)).resolve_left hc
    rw [← zw]; simp only [P3.dot, sc]; ring
  have key : ∃ α β : ℝ, w = ⟨α * p.x + β * q.x, α * p.y + β * q.y, α * p.z + β * q.z⟩ := by
    refine ⟨P3.dot (P3.cross w q) (P3.cross p q) / P3.dot (P3.cross p q) (P3.cross p q),
      P3.dot (P3.cross p w) (P3.cross p q) / P3.dot (P3.cross p q) (P3.cross p q), ?_⟩
    ext <;> simp only <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hN] <;>
      simp only [P3.dot, P3.cross] at hw ⊢
    · linear_combination (p.y * q.z - p.z * q.y) * hw
    · linear_combination (p.z * q.x - p.x * q.z) * hw
    · linear_combination (p.x * q.y - p.y * q.x) * hw
  obtain ⟨α, β, h⟩ := key
  have hα : α ≠ 0 := by
    rintro rfl
    exact wq β (by rw [h]; ext <;> simp [sc])
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  refine ⟨β * b / (α * a), α * a, mul_ne_zero hα ha, ?_⟩
  rw [h]; ext <;> simp only [sc] <;> field_simp

/-- **The reference base** `u, m, n`: `e` at the pole, `u` on the first axis, `m` and `n` not the
pole. -/
theorem reference {e u m n : P3} (ex : e.x = 0) (ey : e.y = 0) (uy : u.y = 0) (uz : u.z = 0)
    (e0 : e ≠ ⟨0, 0, 0⟩) (u0 : u ≠ ⟨0, 0, 0⟩) (m0 : m ≠ ⟨0, 0, 0⟩) (n0 : n ≠ ⟨0, 0, 0⟩)
    (um : dot u m = 0) (un : dot u n = 0) (mn : dot m n = 0)
    (me : ∀ r : ℝ, m ≠ sc r e) (ne : ∀ r : ℝ, n ≠ sc r e) :
    On u ⟨1, 0, 0⟩ ∧ ∃ t : ℝ, t ≠ 0 ∧ On m ⟨0, t, 1⟩ ∧ On n ⟨0, 1, -t⟩ := by
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨m1, m2, m3⟩ := m
  obtain ⟨n1, n2, n3⟩ := n
  simp only at ex ey uy uz
  subst ex ey uy uz
  have he : e3 ≠ 0 := by rintro rfl; exact e0 rfl
  have hu : u1 ≠ 0 := by rintro rfl; exact u0 rfl
  simp only [dot, zero_mul, add_zero, mul_eq_zero, hu, false_or] at um un mn
  subst um un
  have hm2 : m2 ≠ 0 := by
    rintro rfl; exact me (m3 / e3) (by ext <;> simp [sc, he])
  have hn2 : n2 ≠ 0 := by
    rintro rfl; exact ne (n3 / e3) (by ext <;> simp [sc, he])
  have hm3 : m3 ≠ 0 := by
    rintro rfl; simp [hm2, hn2] at mn
  refine ⟨⟨u1, hu, by ext <;> simp [sc]⟩, m2 / m3, div_ne_zero hm2 hm3,
    ⟨m3, hm3, by ext <;> simp [sc]; field_simp⟩, ⟨n2, hn2, ?_⟩⟩
  ext <;> simp [sc]
  field_simp
  linarith

/-- **Another base** `u, m, n` with `u` orthogonal to the pole `e` and `m` orthogonal to a ray
`w` on `(0, 1, -k)`; `n` is not the pole.  (`m` is not the pole because `k ≠ 0`.) -/
theorem satellite {e u m n w : P3} {k : ℝ} (hk : k ≠ 0) (hw : On w ⟨0, 1, -k⟩)
    (ex : e.x = 0) (ey : e.y = 0)
    (e0 : e ≠ ⟨0, 0, 0⟩) (u0 : u ≠ ⟨0, 0, 0⟩) (m0 : m ≠ ⟨0, 0, 0⟩) (n0 : n ≠ ⟨0, 0, 0⟩)
    (eu : dot e u = 0) (um : dot u m = 0) (un : dot u n = 0) (mn : dot m n = 0)
    (mw : dot m w = 0) (ne : ∀ r : ℝ, n ≠ sc r e) :
    ∃ s : ℝ, On u ⟨1, s, 0⟩ ∧ On m ⟨-(k * s), k, 1⟩ ∧ On n ⟨-s, 1, -(k * (1 + s ^ 2))⟩ := by
  obtain ⟨c, hc, rfl⟩ := hw
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨m1, m2, m3⟩ := m
  obtain ⟨n1, n2, n3⟩ := n
  simp only at ex ey
  subst ex ey
  have he : e3 ≠ 0 := by rintro rfl; exact e0 rfl
  simp only [dot, sc] at eu um un mn mw
  have hu3 : u3 = 0 := by simpa [he] using eu
  subst hu3
  have hm2 : m2 = k * m3 := by
    have : c * (m2 - k * m3) = 0 := by linear_combination mw
    linarith [(mul_eq_zero.1 this).resolve_left hc]
  subst hm2
  have hm3 : m3 ≠ 0 := by
    rintro rfl
    have hm1 : m1 ≠ 0 := by rintro rfl; exact m0 (by simp)
    have hu1 : u1 = 0 := by simpa [hm1] using um
    have hn1 : n1 = 0 := by simpa [hm1] using mn
    subst hu1 hn1
    have hu2 : u2 ≠ 0 := by rintro rfl; exact u0 rfl
    have hn2 : n2 = 0 := by simpa [hu2] using un
    subst hn2
    exact ne (n3 / e3) (by ext <;> simp [sc, he])
  have hu1 : u1 ≠ 0 := by
    rintro rfl
    have hu2 : u2 = 0 := by simpa [hk, hm3] using um
    exact u0 (by rw [hu2])
  have h1 : m1 = -(k * (u2 / u1)) * m3 := by field_simp; linear_combination um
  have h2 : n1 = -(u2 / u1) * n2 := by field_simp; linear_combination un
  have h3 : n3 = -(k * (1 + (u2 / u1) ^ 2)) * n2 := by
    apply mul_left_cancel₀ hm3
    rw [h1, h2] at mn
    linear_combination mn
  have hn2 : n2 ≠ 0 := by
    rintro rfl; exact n0 (by rw [h2, h3]; simp)
  refine ⟨u2 / u1, ⟨u1, hu1, ?_⟩, ⟨m3, hm3, ?_⟩, ⟨n2, hn2, ?_⟩⟩
  · ext <;> simp [sc]; field_simp
  · ext <;> simp only [sc] <;> linarith
  · ext <;> simp only [sc] <;> linarith

/-- **Any base** `u, m, n` with `u` orthogonal to the pole `e` and `m`, `n` not the pole (Lemma 1 of
the text): `u = (a, b, 0)`, `m` on `(-τb, τa, 1)`, `n` on `(-b, a, -τ(a² + b²))`, `τ ≠ 0`.  Not used
for the four graphs; for later graphs in which a base has no right angle to the reference base. -/
theorem pole_base {e u m n : P3} (ex : e.x = 0) (ey : e.y = 0)
    (e0 : e ≠ ⟨0, 0, 0⟩) (u0 : u ≠ ⟨0, 0, 0⟩)
    (eu : dot e u = 0) (um : dot u m = 0) (un : dot u n = 0) (mn : dot m n = 0)
    (me : ∀ r : ℝ, m ≠ sc r e) (ne : ∀ r : ℝ, n ≠ sc r e) :
    ∃ a b τ : ℝ, a ^ 2 + b ^ 2 ≠ 0 ∧ τ ≠ 0 ∧ u = ⟨a, b, 0⟩ ∧ On m ⟨-(τ * b), τ * a, 1⟩ ∧
      On n ⟨-b, a, -(τ * (a ^ 2 + b ^ 2))⟩ := by
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨a, b, u3⟩ := u
  simp only at ex ey
  subst ex ey
  have he : e3 ≠ 0 := by rintro rfl; exact e0 rfl
  have hu3 : u3 = 0 := by simpa [dot, he] using eu
  subst hu3
  have hN : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact u0 (by rw [ha, hb])
  -- a vector orthogonal to `u` is `(-βb, βa, z)`
  have key : ∀ w : P3, dot ⟨a, b, 0⟩ w = 0 → ∃ β : ℝ, w = ⟨-(β * b), β * a, w.z⟩ := by
    rintro ⟨x, y, z⟩ h
    simp only [dot] at h
    refine ⟨(a * y - b * x) / (a ^ 2 + b ^ 2), ?_⟩
    ext
    · simp only; field_simp; linear_combination a * h
    · simp only; field_simp; linear_combination b * h
    · rfl
  obtain ⟨β, hm⟩ := key m um
  obtain ⟨γ, hn⟩ := key n un
  have hβ : β ≠ 0 := by
    rintro rfl; exact me (m.z / e3) (by rw [hm]; ext <;> simp [sc, he])
  have hγ : γ ≠ 0 := by
    rintro rfl; exact ne (n.z / e3) (by rw [hn]; ext <;> simp [sc, he])
  rw [hm, hn] at mn
  simp only [dot] at mn
  have mn' : m.z * n.z = -(β * γ * (a ^ 2 + b ^ 2)) := by linear_combination mn
  have hz : m.z ≠ 0 := by
    intro h; rw [h, zero_mul] at mn'
    exact mul_ne_zero (mul_ne_zero hβ hγ) hN (by linarith)
  refine ⟨a, b, β / m.z, hN, div_ne_zero hβ hz, rfl, ⟨m.z, hz, ?_⟩, ⟨γ, hγ, ?_⟩⟩
  · rw [hm]; ext <;> simp only [sc] <;> field_simp
  · rw [hn]; ext <;> simp only [sc]
    · ring
    · field_simp
      linear_combination mn'

/-- The parameter `s` of a ray `u` in the pole's plane is not 0 if `u` is not the reference ray. -/
theorem slope_ne {u u' : P3} {s : ℝ} (h : On u ⟨1, s, 0⟩) (h' : On u' ⟨1, 0, 0⟩)
    (hne : ∀ r : ℝ, u ≠ sc r u') : s ≠ 0 := by
  rintro rfl
  obtain ⟨c, -, rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := h'
  exact hne (c / d) (by ext <;> simp [sc, hd])

end FourGraphs
