import OneSide.Board

/-! # From rays to boards, and the three geometric facts

`Turn` writes an active ray as `α v + β (v × h)`, `h` its horizontal neighbour. -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide

variable {V : Type} {x : V → E} {v : V}

/-! ### The order of the shares -/

/-- `a`-`a'` a right angle completed by the horizontal ray `h`, and `b ≠ a` at a right angle to `a'`: the share of `v`
on `b` is less than on `a`. -/
theorem share_lt (hx : IsRays x) {a a' b h : V} (va : a' ≠ v) (vh : Orth x v h) (o : Orth x a a') (ah : Orth x a h)
    (ah' : Orth x a' h) (hb : Orth x a' b) (hab : b ≠ a) : share x v b < share x v a := by
  have h1 := share_add hx vh o ah ah'
  obtain ⟨h2, h3⟩ := share_le (v := v) hx hb
  rcases lt_or_eq_of_le (show share x v b ≤ share x v a by linarith) with k | k
  · exact k
  · obtain ⟨r, s, e⟩ := h3 (by linarith)
    refine absurd ?_ hab
    have hs : s ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at e
      exact hx.not_parallel a' v va r e
    have bh : Orth x b h := by
      have h0 : ⟪x v, x h⟫_ℝ = 0 := vh
      have ah' : ⟪x a', x h⟫_ℝ = 0 := ah'
      rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, ah', mul_zero, zero_add] at h0
      exact (mul_eq_zero.1 h0).resolve_left hs
    exact third_unique hx ah' (orth_symm hb) bh o ah

/-! ### The sign test -/

/-- An active ray in the frame of its horizontal neighbour. -/
theorem turn (hx : IsRays x) {a h : V} (ha : a ∈ active x v) (vh : Orth x v h) (ah : Orth x a h) :
    ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧ x a = α • x v + β • ForcedOne.cr (x v) (x h) := by
  have hv0 := hx.ne_zero v
  have hh0 := hx.ne_zero h
  have vh' : ⟪x v, x h⟫_ℝ = 0 := vh
  have c0 : ForcedOne.cr (x v) (x h) ≠ 0 := by
    intro e
    obtain ⟨r, hr⟩ := ForcedOne.par_of_cr hv0 e
    rw [hr, real_inner_smul_right] at vh'
    rcases mul_eq_zero.1 vh' with h | h
    · rw [h, zero_smul] at hr; exact hh0 hr
    · exact hv0 (inner_self_eq_zero.1 h)
  obtain ⟨α, β, e⟩ := mem_span_pair (p := x a) hv0 c0 hh0 (symm0 (ForcedOne.cr_left _ _)) (symm0 vh)
    (symm0 (ForcedOne.cr_right _ _)) (symm0 ah)
  refine ⟨α, β, ?_, ?_, e⟩
  · rintro rfl
    refine ha.2 ?_
    rw [Orth, e, zero_smul, zero_add, real_inner_smul_right, symm0 (ForcedOne.cr_left _ _), mul_zero]
  · rintro rfl
    rw [zero_smul, add_zero] at e
    exact hx.not_parallel v a ha.1.symm α e

/-- A right angle between two active rays in these frames. -/
theorem turn_orth {p h k a b : E} {α β α' β' : ℝ} (hh : ⟪p, h⟫_ℝ = 0)
    (ea : a = α • p + β • ForcedOne.cr p h) (eb : b = α' • p + β' • ForcedOne.cr p k) (o : ⟪a, b⟫_ℝ = 0) (hp : p ≠ 0) :
    α * α' + β * β' * ⟪h, k⟫_ℝ = 0 := by
  have pp : ⟪p, p⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hp
  have h1 : ⟪p, ForcedOne.cr p k⟫_ℝ = 0 := symm0 (ForcedOne.cr_left _ _)
  have h2 : ⟪ForcedOne.cr p h, p⟫_ℝ = 0 := ForcedOne.cr_left _ _
  have h3 := ForcedOne.cr_cr p h p k
  have h4 : ⟪h, p⟫_ℝ = 0 := symm0 hh
  rw [ea, eb] at o
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2, h3, h4] at o
  have : ⟪p, p⟫_ℝ * (α * α' + β * β' * ⟪h, k⟫_ℝ) = 0 := by linear_combination o
  exact (mul_eq_zero.1 this).resolve_left pp

/-- **A triangle of active rays**: the products of its horizontal neighbours are negative together. -/
theorem triangle_sign (hx : IsRays x) {a b c p q r : V} (ha : a ∈ active x v) (hb : b ∈ active x v)
    (hc : c ∈ active x v) (ab : Orth x a b) (bc : Orth x b c) (ac : Orth x a c) (vp : Orth x v p) (vq : Orth x v q)
    (vr : Orth x v r) (ap : Orth x a p) (bq : Orth x b q) (cr' : Orth x c r) :
    ⟪x p, x q⟫_ℝ * ⟪x q, x r⟫_ℝ * ⟪x p, x r⟫_ℝ < 0 := by
  obtain ⟨α, β, h1, h2, ea⟩ := turn hx ha vp ap
  obtain ⟨α', β', h3, h4, eb⟩ := turn hx hb vq bq
  obtain ⟨α'', β'', h5, h6, ec⟩ := turn hx hc vr cr'
  have e1 := turn_orth vp ea eb ab (hx.ne_zero v)
  have e2 := turn_orth vq eb ec bc (hx.ne_zero v)
  have e3 := turn_orth vp ea ec ac (hx.ne_zero v)
  set X := ⟪x p, x q⟫_ℝ
  set Y := ⟪x q, x r⟫_ℝ
  set Z := ⟪x p, x r⟫_ℝ
  have key : (β * β' * β'') ^ 2 * (X * Y * Z) = -(α * α' * α'') ^ 2 := by
    have a1 : β * β' * X = -(α * α') := by linarith
    have a2 : β' * β'' * Y = -(α' * α'') := by linarith
    have a3 : β * β'' * Z = -(α * α'') := by linarith
    calc _ = (β * β' * X) * (β' * β'' * Y) * (β * β'' * Z) := by ring
      _ = _ := by rw [a1, a2, a3]; ring
  have p1 : 0 < (β * β' * β'') ^ 2 := by positivity
  have p2 : 0 < (α * α' * α'') ^ 2 := by positivity
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg p1.le hn]

/-- **The sign test**: horizontal triples `h, u, w` and `k, u, w` with `h ⟂ k` do not both occur in triangles. -/
theorem sign_test (hx : IsRays x) {h k u w : V} (vh : Orth x v h) (vk : Orth x v k) (vu : Orth x v u)
    (hk : Orth x h k) (h1 : ⟪x h, x u⟫_ℝ * ⟪x u, x w⟫_ℝ * ⟪x h, x w⟫_ℝ < 0)
    (h2 : ⟪x k, x u⟫_ℝ * ⟪x u, x w⟫_ℝ * ⟪x k, x w⟫_ℝ < 0) : False := by
  obtain ⟨r, s, eu⟩ := mem_span_pair (p := x u) (hx.ne_zero h) (hx.ne_zero k) (hx.ne_zero v) hk vh vk vu
  have hh : 0 < ⟪x h, x h⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero h)
  have kk : 0 < ⟪x k, x k⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero k)
  have e1 : ⟪x h, x u⟫_ℝ = r * ⟪x h, x h⟫_ℝ := by
    rw [eu, inner_add_right, real_inner_smul_right, real_inner_smul_right, show ⟪x h, x k⟫_ℝ = 0 from hk]; ring
  have e2 : ⟪x k, x u⟫_ℝ = s * ⟪x k, x k⟫_ℝ := by
    rw [eu, inner_add_right, real_inner_smul_right, real_inner_smul_right, show ⟪x k, x h⟫_ℝ = 0 from orth_symm hk]
    ring
  have e3 : ⟪x u, x w⟫_ℝ = r * ⟪x h, x w⟫_ℝ + s * ⟪x k, x w⟫_ℝ := by
    rw [eu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [e1] at h1; rw [e2] at h2
  set P := ⟪x u, x w⟫_ℝ
  set A := ⟪x h, x w⟫_ℝ
  set B := ⟪x k, x w⟫_ℝ
  have q1 : r * A * P < 0 := by
    by_contra hn; push Not at hn; nlinarith [mul_nonneg hh.le hn]
  have q2 : s * B * P < 0 := by
    by_contra hn; push Not at hn; nlinarith [mul_nonneg kk.le hn]
  have q3 : P * P = r * A * P + s * B * P := by linear_combination P * e3
  nlinarith [mul_self_nonneg P]

/-! ### The last graph -/

/-- The slope of an active ray in its frame. -/
theorem slope (hx : IsRays x) {a h : V} (ha : a ∈ active x v) (vh : Orth x v h) (ah : Orth x a h) :
    ∃ t β : ℝ, t ≠ 0 ∧ β ≠ 0 ∧ x a = β • (t • x v + ForcedOne.cr (x v) (x h)) := by
  obtain ⟨α, β, h1, h2, e⟩ := turn hx ha vh ah
  refine ⟨α / β, β, div_ne_zero h1 h2, h2, ?_⟩
  rw [e, smul_add, smul_smul, mul_div_cancel₀ _ h2]

theorem slope_orth {p h k a b : E} {t β t' β' : ℝ} (hh : ⟪p, h⟫_ℝ = 0) (hβ : β ≠ 0) (hβ' : β' ≠ 0)
    (ea : a = β • (t • p + ForcedOne.cr p h)) (eb : b = β' • (t' • p + ForcedOne.cr p k)) (o : ⟪a, b⟫_ℝ = 0)
    (hp : p ≠ 0) : t * t' = -⟪h, k⟫_ℝ := by
  have := turn_orth (α := β * t) (α' := β' * t') hh (by rw [ea, smul_add, smul_smul]) (by rw [eb, smul_add, smul_smul]) o hp
  have h2 : β * β' * (t * t' + ⟪h, k⟫_ℝ) = 0 := by linear_combination this
  linarith [(mul_eq_zero.1 h2).resolve_left (mul_ne_zero hβ hβ')]

/-- The algebra of the last graph: no interval test. -/
theorem last_algebra {A A' B B' C N m n t0 t1 t2 t3 t4 t6 t7 t8 : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hC : C * (m * n) = A * B * n + A' * B' * m) (hN : N * (m * n) = A ^ 2 * n + A' ^ 2 * m)
    (z0 : t0 ≠ 0) (z3 : t3 ≠ 0) (z6 : t6 ≠ 0) (z7 : t7 ≠ 0) (e03 : t0 * t3 = -B) (e07 : t0 * t7 = -A)
    (e37 : t3 * t7 = -C) (e14 : t1 * t4 = -A) (e18 : t1 * t8 = -C) (e48 : t4 * t8 = -B) (e17 : t1 * t7 = -N)
    (e26 : t2 * t6 = -n) (e36 : t3 * t6 = -B') (e28 : t2 * t8 = -B') (h04 : t0 ≠ t4) : False := by
  have C0 : C ≠ 0 := fun h => mul_ne_zero z3 z7 (by rw [e37, h, neg_zero])
  have A0 : A ≠ 0 := fun h => mul_ne_zero z0 z7 (by rw [e07, h, neg_zero])
  have B0 : B' ≠ 0 := fun h => mul_ne_zero z3 z6 (by rw [e36, h, neg_zero])
  have s4 : t4 = -t0 := by
    have : C * ((t0 - t4) * (t0 + t4)) = 0 := by
      have h1 : t0 ^ 2 * C = -(A * B) := by
        rw [show C = -(t3 * t7) by linarith, show A = -(t0 * t7) by linarith, show B = -(t0 * t3) by linarith]; ring
      have h2 : t4 ^ 2 * C = -(A * B) := by
        rw [show C = -(t1 * t8) by linarith, show A = -(t1 * t4) by linarith, show B = -(t4 * t8) by linarith]; ring
      linear_combination h1 - h2
    have := (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left C0)).resolve_left (sub_ne_zero.2 h04)
    linarith
  have s1 : t1 = -t7 := by
    have : t0 * (t1 + t7) = 0 := by rw [s4] at e14; linear_combination e07 - e14
    linarith [(mul_eq_zero.1 this).resolve_left z0]
  have s8 : t8 = -t3 := by
    have : t0 * (t8 + t3) = 0 := by rw [s4] at e48; linear_combination e03 - e48
    linarith [(mul_eq_zero.1 this).resolve_left z0]
  have s2 : t2 = -t6 := by
    have : t3 * (t2 + t6) = 0 := by rw [s8] at e28; linear_combination e36 - e28
    linarith [(mul_eq_zero.1 this).resolve_left z3]
  rw [s1] at e17; rw [s2] at e26
  have i1 : A * C = -(N * B) := by
    rw [show C = -(t3 * t7) by linarith, show A = -(t0 * t7) by linarith, show B = -(t0 * t3) by linarith,
      show N = t7 * t7 by linarith]; ring
  have i2 : B * C * n = -(B' ^ 2 * A) := by
    rw [show C = -(t3 * t7) by linarith, show A = -(t0 * t7) by linarith, show B = -(t0 * t3) by linarith,
      show B' = -(t3 * t6) by linarith, show n = t6 * t6 by linarith]; ring
  set D := 2 * A ^ 2 * n + A' ^ 2 * m with hD
  have D0 : 0 < D := by positivity
  have j1 : B * D = -(A * A' * B' * m) := by linear_combination (m * n) * i1 - A * hC - B * hN
  have j2 : B * (A * B * n + A' * B' * m) = -(B' ^ 2 * A * m) := by linear_combination m * i2 - B * hC
  have j3 : A * B' ^ 2 * m * (n * A ^ 2 * A' ^ 2 * m + 2 * A ^ 2 * n * D) = 0 := by
    linear_combination D ^ 2 * j2 - (A * n * (B * D - A * A' * B' * m) + A' * B' * m * D) * j1 +
      (A * B' ^ 2 * m * D) * hD
  have p : 0 < n * A ^ 2 * A' ^ 2 * m + 2 * A ^ 2 * n * D := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero A0 (pow_ne_zero 2 B0)) hm.ne') p.ne' j3

/-- **The last graph has no placement.**  `h ⟂ k` have the labels 1 and 2; `b`, `c` are the two others. -/
theorem no_last (hx : IsRays x) {h k b c p0 p1 p2 p3 p4 p6 p7 p8 : V} (vh : Orth x v h) (vk : Orth x v k)
    (vb : Orth x v b) (vc : Orth x v c) (hk : Orth x h k) (a0 : p0 ∈ active x v) (a1 : p1 ∈ active x v)
    (a2 : p2 ∈ active x v) (a3 : p3 ∈ active x v) (a4 : p4 ∈ active x v) (a6 : p6 ∈ active x v)
    (a7 : p7 ∈ active x v) (a8 : p8 ∈ active x v) (l0 : Orth x p0 h) (l4 : Orth x p4 h) (l2 : Orth x p2 k)
    (l6 : Orth x p6 k) (l1 : Orth x p1 b) (l7 : Orth x p7 b) (l3 : Orth x p3 c) (l8 : Orth x p8 c)
    (e03 : Orth x p0 p3) (e07 : Orth x p0 p7) (e37 : Orth x p3 p7) (e14 : Orth x p1 p4) (e18 : Orth x p1 p8)
    (e48 : Orth x p4 p8) (e17 : Orth x p1 p7) (e26 : Orth x p2 p6) (e36 : Orth x p3 p6) (e28 : Orth x p2 p8)
    (n04 : p0 ≠ p4) : False := by
  have hv := hx.ne_zero v
  obtain ⟨t0, β0, z0, n0, f0⟩ := slope hx a0 vh l0
  obtain ⟨t1, β1, z1, n1, f1⟩ := slope hx a1 vb l1
  obtain ⟨t2, β2, z2, n2, f2⟩ := slope hx a2 vk l2
  obtain ⟨t3, β3, z3, n3, f3⟩ := slope hx a3 vc l3
  obtain ⟨t4, β4, z4, n4, f4⟩ := slope hx a4 vh l4
  obtain ⟨t6, β6, z6, n6, f6⟩ := slope hx a6 vk l6
  obtain ⟨t7, β7, z7, n7, f7⟩ := slope hx a7 vb l7
  obtain ⟨t8, β8, z8, n8, f8⟩ := slope hx a8 vc l8
  have hh : 0 < ⟪x h, x h⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero h)
  have kk : 0 < ⟪x k, x k⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero k)
  have h0 : ⟪x h, x k⟫_ℝ = 0 := hk
  have k0 : ⟪x k, x h⟫_ℝ = 0 := orth_symm hk
  obtain ⟨r, s, eb⟩ := mem_span_pair (p := x b) (hx.ne_zero h) (hx.ne_zero k) hv hk vh vk vb
  have A1 : ⟪x h, x b⟫_ℝ = r * ⟪x h, x h⟫_ℝ := by
    rw [eb, inner_add_right, real_inner_smul_right, real_inner_smul_right, h0]; ring
  have A2 : ⟪x k, x b⟫_ℝ = s * ⟪x k, x k⟫_ℝ := by
    rw [eb, inner_add_right, real_inner_smul_right, real_inner_smul_right, k0]; ring
  have eC : ⟪x b, x c⟫_ℝ = r * ⟪x h, x c⟫_ℝ + s * ⟪x k, x c⟫_ℝ := by
    rw [eb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have eN : ⟪x b, x b⟫_ℝ = r * ⟪x h, x b⟫_ℝ + s * ⟪x k, x b⟫_ℝ := by
    conv_lhs => rw [eb, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← eb]
  refine last_algebra (A := ⟪x h, x b⟫_ℝ) (A' := ⟪x k, x b⟫_ℝ) (B := ⟪x h, x c⟫_ℝ) (B' := ⟪x k, x c⟫_ℝ)
    (C := ⟪x b, x c⟫_ℝ) (N := ⟪x b, x b⟫_ℝ) hh kk ?_ ?_ z0 z3 z6 z7
    (slope_orth vh n0 n3 f0 f3 e03 hv) (slope_orth vh n0 n7 f0 f7 e07 hv)
    (by rw [real_inner_comm]; exact slope_orth vc n3 n7 f3 f7 e37 hv)
    (by rw [real_inner_comm]; exact slope_orth vb n1 n4 f1 f4 e14 hv)
    (slope_orth vb n1 n8 f1 f8 e18 hv) (slope_orth vh n4 n8 f4 f8 e48 hv) (slope_orth vb n1 n7 f1 f7 e17 hv)
    (slope_orth vk n2 n6 f2 f6 e26 hv) (by rw [real_inner_comm]; exact slope_orth vc n3 n6 f3 f6 e36 hv)
    (slope_orth vk n2 n8 f2 f8 e28 hv) ?_
  · rw [eC, A1, A2]; ring
  · rw [eN, A1, A2]; ring
  · rintro rfl
    refine hx.not_parallel p0 p4 n04 (β4 * β0⁻¹) ?_
    rw [f4, f0, smul_smul, mul_assoc, inv_mul_cancel₀ n0, mul_one]

/-! ### The board of a set of active rays -/

/-- A numbering of the horizontal rays by the labels of `c`: right angles are exactly the listed pairs. -/
structure Numbering (x : V → E) (v : V) (c : Cfg) (η : V → ℕ) : Prop where
  pos : ∀ h, Orth x v h → η h ≠ 0
  le : ∀ h, Orth x v h → η h ≤ c.k
  inj : ∀ h k, Orth x v h → Orth x v k → η h = η k → h = k
  mate : ∀ h k, Orth x v h → Orth x v k → (Orth x h k ↔ c.mate (η h) (η k))
  real : ∀ i j, c.mate i j → i ≠ 0 ∧ j ≠ 0

/-- The horizontal 1s of a list of labels. -/
def ones (x : V → E) (v : V) (η : V → ℕ) (S : List ℕ) : Set V := {h | Orth x v h ∧ η h ∈ S}

/-- **From boards to rays**: if all boards for `c` with at most `N` points are good, some set of the family extends over
every set of at most `N` active rays. -/
theorem extends_of_boards [Finite V] (hx : IsRays x) {c : Cfg} {N : ℕ} (hc : Boards c N) {η : V → ℕ}
    (hη : Numbering x v c η) (hm : c.geo = true → c.mate 1 2) {B : Set V} (hB : B ⊆ active x v) (hN : B.ncard ≤ N) :
    ∃ S ∈ c.fam, Extends x v B (ones x v η S) := by
  classical
  have : Fintype B := Fintype.ofFinite _
  let G : SimpleGraph B := (orthGraph x).comap Subtype.val
  have adj : ∀ {a b : B}, G.Adj a b ↔ Orth x a.1 b.1 := fun {a b} =>
    ⟨fun h => h.2, fun h => ⟨hx.ne_of_orth h, h⟩⟩
  let l : B → ℕ := fun b => if h : ∃ h, Orth x v h ∧ Orth x b.1 h then η h.choose else 0
  have uniq : ∀ (b : B) {h k}, Orth x v h → Orth x b.1 h → Orth x v k → Orth x b.1 k → h = k := fun b h k h1 h2 h3 h4 =>
    common_unique hx (hB b.2).1.symm (orth_symm h1) (orth_symm h2) (orth_symm h3) (orth_symm h4)
  have l1 : ∀ (b : B) {h}, Orth x v h → Orth x b.1 h → l b = η h := by
    intro b h h1 h2
    have hex : ∃ h, Orth x v h ∧ Orth x b.1 h := ⟨h, h1, h2⟩
    simp only [l, dif_pos hex]
    rw [uniq b hex.choose_spec.1 hex.choose_spec.2 h1 h2]
  have l2 : ∀ b : B, l b ≠ 0 → ∃ h, Orth x v h ∧ Orth x b.1 h ∧ l b = η h := by
    intro b hb
    by_cases hex : ∃ h, Orth x v h ∧ Orth x b.1 h
    · obtain ⟨h, h1, h2⟩ := hex; exact ⟨h, h1, h2, l1 b h1 h2⟩
    · exact absurd (by simp only [l, dif_neg hex]) hb
  have l3 : ∀ a b : B, l a = l b → l a ≠ 0 → ∃ h, Orth x v h ∧ Orth x a.1 h ∧ Orth x b.1 h ∧ l a = η h := by
    intro a b e h0
    obtain ⟨h, h1, h2, h3⟩ := l2 a h0
    obtain ⟨k, k1, k2, k3⟩ := l2 b (e ▸ h0)
    obtain rfl := hη.inj h k h1 k1 (by rw [← h3, ← k3, e])
    exact ⟨h, h1, h2, k2, h3⟩
  have pairI : ∀ a b : B, IsPair G l a b → ∃ h, Orth x v h ∧ Orth x a.1 h ∧ Orth x b.1 h ∧ l a = η h ∧ Orth x a.1 b.1 := by
    rintro a b ⟨h1, h2, h3⟩
    obtain ⟨h, k1, k2, k3, k4⟩ := l3 a b h2 h3
    exact ⟨h, k1, k2, k3, k4, adj.1 h1⟩
  have board : IsBoard G l c := by
    refine ⟨?_, ?_, ?_, ?_, fun hg => ?_⟩
    · intro a b d e h1 h2 h3 h4 h5 h6
      exact no_ring_of_four hx (fun k => h1 (Subtype.ext k)) (fun k => h2 (Subtype.ext k)) (adj.1 h3) (adj.1 h4)
        (adj.1 h5) (adj.1 h6)
    · intro a
      by_cases h : l a = 0
      · omega
      · obtain ⟨h, h1, -, h3⟩ := l2 a h
        rw [h3]; exact hη.le h h1
    · intro a b d hab e h0 h1 h2
      obtain ⟨h, vh, ah, bh, -⟩ := l3 a b e h0
      have : h = d.1 := common_unique hx (fun k => hab (Subtype.ext k)) (orth_symm ah) (orth_symm bh)
        (orth_symm (adj.1 h1)) (orth_symm (adj.1 h2))
      exact (hB d.2).2 (this ▸ vh)
    · intro a b h1 h2
      obtain ⟨h, vh, ah, eh⟩ := l2 a (hη.real _ _ h2).1
      obtain ⟨k, vk, bk, ek⟩ := l2 b (hη.real _ _ h2).2
      have hk := (hη.mate h k vh vk).2 (by rw [← eh, ← ek]; exact h2)
      have : h = b.1 := common_unique hx (a := a.1) (b := k) (by
        rintro e; exact (hB a.2).2 (e ▸ vk)) (orth_symm ah) hk (orth_symm (adj.1 h1)) bk
      exact (hB b.2).2 (this ▸ vh)
    · have h12 := hm hg
      have use : ∀ {i} {a : B}, l a = i → i ≠ 0 → ∃ h, Orth x v h ∧ Orth x a.1 h ∧ η h = i := by
        intro i a e hi
        obtain ⟨h, h1, h2, h3⟩ := l2 a (e ▸ hi)
        exact ⟨h, h1, h2, by rw [← h3, e]⟩
      have same : ∀ {i} {a : B} {h}, l a = i → i ≠ 0 → Orth x v h → η h = i → Orth x a.1 h := by
        intro i a h e hi vh eh
        obtain ⟨k, h1, h2, h3⟩ := use e hi
        rwa [hη.inj h k vh h1 (by rw [eh, h3])]
      have last : ∀ i j, i ≠ 0 → j ≠ 0 → ¬Last G l i j := by
        rintro i j hi hj ⟨p0, p1, p2, p3, p4, p6, p7, p8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, f0, f4, f2, f6, f1, f7,
          f3, f8, hne⟩
        obtain ⟨h, vh, o0, eh⟩ := use f0 one_ne_zero
        obtain ⟨k, vk, o2, ek⟩ := use f2 two_ne_zero
        obtain ⟨b, vb, o1, eb⟩ := use f1 hi
        obtain ⟨d, vd, o3, ed⟩ := use f3 hj
        exact no_last hx vh vk vb vd ((hη.mate h k vh vk).2 (by rw [eh, ek]; exact h12)) (hB p0.2) (hB p1.2) (hB p2.2)
          (hB p3.2) (hB p4.2) (hB p6.2) (hB p7.2) (hB p8.2) o0 (same f4 one_ne_zero vh eh) o2 (same f6 two_ne_zero vk ek)
          o1 (same f7 hi vb eb) o3 (same f8 hj vd ed) (adj.1 e1) (adj.1 e2) (adj.1 e3) (adj.1 e4) (adj.1 e5) (adj.1 e6)
          (adj.1 e7) (adj.1 e8) (adj.1 e9) (adj.1 e10) fun k => hne (Subtype.ext k)
      refine ⟨?_, ?_, last 3 4 (by norm_num) (by norm_num), last 4 3 (by norm_num) (by norm_num)⟩
      · rintro ⟨⟨a, b, d, e1, e2, e3, f1, f2, f3⟩, ⟨a', b', d', g1, g2, g3, k1, k2, k3⟩⟩
        obtain ⟨h, vh, o1, eh⟩ := use f1 (by norm_num)
        obtain ⟨u, vu, o2, eu⟩ := use f2 (by norm_num)
        obtain ⟨w, vw, o3, ew⟩ := use f3 (by norm_num)
        obtain ⟨k, vk, o4, ek⟩ := use k1 (by norm_num)
        exact sign_test hx vh vk vu ((hη.mate h k vh vk).2 (by rw [eh, ek]; exact h12))
          (triangle_sign hx (hB a.2) (hB b.2) (hB d.2) (adj.1 e1) (adj.1 e2) (adj.1 e3) vh vu vw o1 o2 o3)
          (triangle_sign hx (hB a'.2) (hB b'.2) (hB d'.2) (adj.1 g1) (adj.1 g2) (adj.1 g3) vk vu vw o4
            (same k2 (by norm_num) vu eu) (same k3 (by norm_num) vw ew))
      · rintro ⟨a, a', b, b', d, d', p1, p2, p3, n1, n2, n3, e1, e2, e3⟩
        have lt : ∀ {a a' b : B}, IsPair G l a a' → G.Adj a' b → b ≠ a → share x v b.1 < share x v a.1 := by
          intro a a' b hp h1 h2
          obtain ⟨h, vh, ah, ah', -, o⟩ := pairI a a' hp
          exact share_lt hx (hB a'.2).1 vh o ah ah' (adj.1 h1) fun k => h2 (Subtype.ext k)
        have := lt p1 e1 n1
        have := lt p2 e2 n2
        have := lt p3 e3 n3
        linarith
  obtain ⟨S, hS, I, hI⟩ := hc B G l (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hN) board
  refine ⟨S, hS, Subtype.val '' I, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩; exact a.2
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ o; exact hI.indep a ha b hb (adj.2 o)
  · rintro _ ⟨a, ha, rfl⟩ h ⟨vh, hh⟩ o
    have e := l1 a vh o
    exact hI.free a ha (e ▸ hη.pos h vh) (e ▸ hh)
  · intro a ha b hb d hd h1 h2 h3
    rcases hI.tri ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩ (adj.2 h1) (adj.2 h2) (adj.2 h3) with h | h | h
    exacts [Or.inl ⟨_, h, rfl⟩, Or.inr (Or.inl ⟨_, h, rfl⟩), Or.inr (Or.inr ⟨_, h, rfl⟩)]
  · intro a ha b hb h vh ab ah bh hS
    have ea := l1 ⟨a, ha⟩ vh ah
    have eb := l1 ⟨b, hb⟩ vh bh
    rcases hI.pair ⟨a, ha⟩ ⟨b, hb⟩ ⟨adj.2 ab, by rw [ea, eb], ea ▸ hη.pos h vh⟩ (fun k => hS ⟨vh, ea ▸ k⟩) with k | k
    exacts [Or.inl ⟨_, k, rfl⟩, Or.inr ⟨_, k, rfl⟩]

end OneSide
