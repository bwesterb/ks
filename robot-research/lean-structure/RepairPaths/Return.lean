import RepairPaths.Short

/-! # Paths that come back to the same kept ray (075, section 3) -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace RepairPaths

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Set V} {a : V}

/-! ### Vectors -/

/-- The part of `s` orthogonal to `a`. -/
noncomputable def off (a s : E) : E := s - (⟪a, s⟫_ℝ / ⟪a, a⟫_ℝ) • a

lemma off_inner {a s z : E} (h : ⟪a, z⟫_ℝ = 0) : ⟪off a s, z⟫_ℝ = ⟪s, z⟫_ℝ := by
  simp only [off, inner_sub_left, inner_smul_left, h, mul_zero, sub_zero]

lemma off_self {a : E} (h : a ≠ 0) (s : E) : ⟪off a s, off a s⟫_ℝ = ⟪s, s⟫_ℝ - ⟪a, s⟫_ℝ ^ 2 / ⟪a, a⟫_ℝ := by
  have := ip_pos h
  simp only [off, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ip_comm s a]
  field_simp; ring

lemma cs (u v : E) : ⟪u, v⟫_ℝ ^ 2 ≤ ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ := by
  rw [sq]; exact real_inner_mul_inner_self_le u v

/-- For unit vectors `z`, `z'`: `-(e·z)(e·z') ≤ |e|² (1 - z·z') / 2`. -/
lemma between {e z z' : E} (h : ⟪z, z⟫_ℝ = 1) (h' : ⟪z', z'⟫_ℝ = 1) :
    -(⟪e, z⟫_ℝ * ⟪e, z'⟫_ℝ) ≤ ⟪e, e⟫_ℝ * ((1 - ⟪z, z'⟫_ℝ) / 2) := by
  have := cs e (z - z')
  simp only [inner_sub_left, inner_sub_right, h, h', ip_comm z' z] at this
  nlinarith [sq_nonneg (⟪e, z⟫_ℝ + ⟪e, z'⟫_ℝ)]

/-- For unit vectors `z`, `z'`: `-(e·z)(z·z')(z'·e) ≤ |e|² / 8`. -/
lemma eighth {e z z' : E} (h : ⟪z, z⟫_ℝ = 1) (h' : ⟪z', z'⟫_ℝ = 1) :
    -(⟪e, z⟫_ℝ * ⟪z, z'⟫_ℝ * ⟪z', e⟫_ℝ) ≤ ⟪e, e⟫_ℝ / 8 := by
  have ee : 0 ≤ ⟪e, e⟫_ℝ := real_inner_self_nonneg
  rw [ip_comm z' e]
  have h1 := between (e := e) h h'
  have h2 := between (e := e) (z' := -z') h (by simpa using h')
  simp only [inner_neg_right] at h2
  set c := ⟪z, z'⟫_ℝ
  set A := ⟪e, z⟫_ℝ
  set B := ⟪e, z'⟫_ℝ
  set N := ⟪e, e⟫_ℝ
  rcases le_total 0 c with hc | hc
  · have := mul_le_mul_of_nonneg_left h1 hc
    nlinarith [mul_nonneg ee (sq_nonneg (2 * c - 1))]
  · have := mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 hc)
    nlinarith [mul_nonneg ee (sq_nonneg (2 * c + 1))]

/-! ### Two steps -/

/-- A unit normal of `a` and `y`. -/
noncomputable def nz (a y : E) : E := ‖cr a y‖⁻¹ • cr a y

lemma nz_spec {a y : E} (ha : a ≠ 0) (hy : y ≠ 0) (h : ⟪a, y⟫_ℝ = 0) : ‖nz a y‖ = 1 ∧ ⟪a, nz a y⟫_ℝ = 0 ∧ ⟪y, nz a y⟫_ℝ = 0 := by
  have : cr a y ≠ 0 := by
    intro e
    have := cr_cr a y y
    rw [e, h, inner_zero_left, zero_mul, sub_zero] at this
    exact (mul_pos (ip_pos ha) (ip_pos hy)).ne this
  refine ⟨?_, ?_, ?_⟩
  · rw [nz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 this)]
  · rw [nz, inner_smul_right, cr_left, mul_zero]
  · rw [nz, inner_smul_right, cr_right, mul_zero]

/-- **Two steps back to the same ray**: `cos² ≤ 1/9` for the angle between the kept ray and the axis.  No cap and no orientation is needed,
and the path need not be a shortest one. -/
theorem Path.returning_two (p : Path x T S a) (hx : IsRays x) (hT : Realizes x T) (h2 : p.len = 2) (hst : p.s = p.t) :
    cosSq (x p.s) (x a) ≤ 1 / 9 := by
  have a0 := hx.ne_zero a
  have hz : ∀ i < p.len, _ := fun i hi => nz_spec a0 (hx.ne_zero (p.y i)) (p.step i hi).blocker.2
  have eq := p.equation hx hT (fun i => nz (x a) (x (p.y i))) hz
  have n1 : ∀ i < p.len, ⟪nz (x a) (x (p.y i)), nz (x a) (x (p.y i))⟫_ℝ = 1 := fun i hi => by
    rw [real_inner_self_eq_norm_sq, (hz i hi).1, one_pow]
  rw [← hst, h2] at eq
  simp only [show 2 - 1 = 1 from rfl, Finset.prod_range_one, zero_add] at eq
  have b := eighth (e := off (x a) (x p.s)) (n1 0 (by omega)) (n1 1 (by omega))
  rw [ip_comm _ (off _ _), off_inner (hz 0 (by omega)).2.1, off_inner (hz 1 (by omega)).2.1, off_self a0] at b
  rw [ip_comm (x a) (x p.s), ip_comm _ (x p.s)] at eq
  rw [ip_comm (x a) (x p.s)] at b
  have aa := ip_pos a0; have ss := ip_pos (hx.ne_zero p.s)
  have e : ⟪x p.s, x a⟫_ℝ * ⟪x p.s, x a⟫_ℝ / ⟪x a, x a⟫_ℝ = ⟪x p.s, x a⟫_ℝ ^ 2 / ⟪x a, x a⟫_ℝ := by rw [sq]
  rw [e] at eq
  have : ⟪x p.s, x a⟫_ℝ ^ 2 / ⟪x a, x a⟫_ℝ ≤ ⟪x p.s, x p.s⟫_ℝ / 9 := by linarith
  rw [cosSq, div_le_iff₀ (mul_pos ss aa)]
  rw [div_le_iff₀ aa] at this
  linarith

/-! ### Caps -/

lemma mem_cap (hx : IsRays x) {p : E} (hp : p ≠ 0) {v : V} : v ∈ cap x p ↔ ⟪p, p⟫_ℝ * ⟪x v, x v⟫_ℝ < 2 * ⟪p, x v⟫_ℝ ^ 2 := by
  have := mul_pos (ip_pos hp) (ip_pos (hx.ne_zero v))
  rw [cap, Set.mem_ofPred_eq, cosSq, lt_div_iff₀ this]
  constructor <;> intro h <;> linarith

lemma cap_pos_pair (hx : IsRays x) {p : E} (hp : p ≠ 0) {u v : V} (hu : u ∈ cap x p) (hv : v ∈ cap x p) :
    0 < ⟪p, x u⟫_ℝ * ⟪p, x v⟫_ℝ * ⟪x u, x v⟫_ℝ := by
  have pp := ip_pos hp
  rw [mem_cap hx hp] at hu hv
  have h := cs (off p (x u)) (off p (x v))
  rw [off_self hp, off_self hp, off_inner (by rw [off, inner_sub_right, inner_smul_right]; field_simp; ring)] at h
  have uv : ⟪x u, off p (x v)⟫_ℝ = ⟪x u, x v⟫_ℝ - ⟪p, x v⟫_ℝ * ⟪p, x u⟫_ℝ / ⟪p, p⟫_ℝ := by
    simp only [off, inner_sub_right, inner_smul_right, ip_comm (x u) p]; ring
  rw [uv] at h
  have uu := ip_pos (hx.ne_zero u); have vv := ip_pos (hx.ne_zero v)
  set P := ⟪p, p⟫_ℝ
  set A := ⟪p, x u⟫_ℝ
  set B := ⟪p, x v⟫_ℝ
  set C := ⟪x u, x v⟫_ℝ
  have h1 : (P * C - B * A) ^ 2 < (A * B) ^ 2 := by
    have e1 : (P * C - B * A) ^ 2 = P ^ 2 * (C - B * A / P) ^ 2 := by field_simp
    have e2 : P ^ 2 * ((⟪x u, x u⟫_ℝ - A ^ 2 / P) * (⟪x v, x v⟫_ℝ - B ^ 2 / P)) =
      (P * ⟪x u, x u⟫_ℝ - A ^ 2) * (P * ⟪x v, x v⟫_ℝ - B ^ 2) := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h (sq_nonneg P)
    rw [e2] at h3
    rw [e1]
    have c1 := cs p (x u); have c2 := cs p (x v)
    refine lt_of_le_of_lt h3 ?_
    have A2 : 0 < A ^ 2 := by have := mul_pos pp uu; linarith
    calc (P * ⟪x u, x u⟫_ℝ - A ^ 2) * (P * ⟪x v, x v⟫_ℝ - B ^ 2) ≤ A ^ 2 * (P * ⟪x v, x v⟫_ℝ - B ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ < A ^ 2 * B ^ 2 := mul_lt_mul_of_pos_left (by linarith) A2
      _ = _ := by ring
  have : 0 < P * (2 * (A * B * C) - P * C ^ 2) := by linarith [show (A * B) ^ 2 - (P * C - B * A) ^ 2 = P * (2 * (A * B * C) - P * C ^ 2) by ring]
  have := pos_of_mul_pos_right this pp.le
  nlinarith [mul_nonneg pp.le (sq_nonneg C)]

/-- **An island has a positive orientation**: orient every ray of the open 45 degree cap towards the pole. -/
theorem cap_positive (hx : IsRays x) {p : E} (hp : p ≠ 0) : Positive x (cap x p) :=
  ⟨fun v => ⟪p, x v⟫_ℝ, fun _ hu _ hv => cap_pos_pair hx hp hu hv⟩

/-- What a path that comes back gives in a cap: unit vectors `n i` on the blockers, on the side of the pole. -/
lemma Path.returning (q : Path x T S a) (hx : IsRays x) (hT : Realizes x T) {p : E} (hp : p ≠ 0) (hS : S = cap x p) (hst : q.s = q.t) :
    ∃ n : ℕ → E, (∀ i < q.len, ⟪n i, n i⟫_ℝ = 1 ∧ ⟪x a, n i⟫_ℝ = 0 ∧ 0 < ⟪p, n i⟫_ℝ ∧ ⟪p, p⟫_ℝ < 2 * ⟪p, n i⟫_ℝ ^ 2) ∧
      (∀ i < q.len, ∃ r : ℝ, r ≠ 0 ∧ n i = r • x (q.y i)) ∧ (∀ i < q.len, ∀ j < q.len, 0 < ⟪n i, n j⟫_ℝ) ∧
      ⟪x q.s, x a⟫_ℝ ^ 2 / ⟪x a, x a⟫_ℝ ≤ (∏ i ∈ Finset.range (q.len - 1), ⟪n i, n (i + 1)⟫_ℝ) *
        ((⟪x q.s, x q.s⟫_ℝ - ⟪x q.s, x a⟫_ℝ ^ 2 / ⟪x a, x a⟫_ℝ) * ((1 - ⟪n 0, n (q.len - 1)⟫_ℝ) / 2)) := by
  subst hS
  have a0 := hx.ne_zero a
  have aa := ip_pos a0
  let c : V → ℝ := fun v => ⟪p, x v⟫_ℝ * (|⟪p, x v⟫_ℝ| * ‖x v‖)⁻¹
  let n : ℕ → E := fun i => c (q.y i) • x (q.y i)
  have prop : ∀ v ∈ cap x p, ⟪c v • x v, c v • x v⟫_ℝ = 1 ∧ ⟪p, c v • x v⟫_ℝ = |⟪p, x v⟫_ℝ| / ‖x v‖ ∧ 0 < c v * ⟪p, x v⟫_ℝ := by
    intro v hv
    have hc := (mem_cap hx hp).1 hv
    have vv := ip_pos (hx.ne_zero v)
    have n0 : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero v)
    have p0 : ⟪p, x v⟫_ℝ ≠ 0 := fun e => by
      rw [e] at hc; have := mul_pos (ip_pos hp) vv; linarith
    have ab := abs_pos.2 p0
    have sqa := sq_abs ⟪p, x v⟫_ℝ
    refine ⟨?_, ?_, ?_⟩
    · simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, c]
      field_simp; linarith
    · simp only [inner_smul_right, c]
      field_simp; linarith
    · have np := norm_pos_iff.2 (hx.ne_zero v)
      have : c v * ⟪p, x v⟫_ℝ = ⟪p, x v⟫_ℝ ^ 2 * (|⟪p, x v⟫_ℝ| * ‖x v‖)⁻¹ := by simp only [c]; ring
      rw [this]; positivity
  have bl : ∀ i < q.len, q.y i ∈ blockers x (cap x p) a := fun i hi => (q.step i hi).blocker
  have n1 : ∀ i < q.len, ⟪n i, n i⟫_ℝ = 1 := fun i hi => (prop _ (bl i hi).1).1
  have an : ∀ i < q.len, ⟪x a, n i⟫_ℝ = 0 := fun i hi => by simp only [n, inner_smul_right, (bl i hi).2, mul_zero]
  have pos : ∀ i < q.len, ∀ j < q.len, 0 < ⟪n i, n j⟫_ℝ := by
    intro i hi j hj
    obtain ⟨-, -, ci⟩ := prop _ (bl i hi).1
    obtain ⟨-, -, cj⟩ := prop _ (bl j hj).1
    -- the factors have the signs of the products with the pole
    have h := cap_pos_pair hx hp (bl i hi).1 (bl j hj).1
    have e : ⟪n i, n j⟫_ℝ * (⟪p, x (q.y i)⟫_ℝ ^ 2 * ⟪p, x (q.y j)⟫_ℝ ^ 2) = (c (q.y i) * ⟪p, x (q.y i)⟫_ℝ) * (c (q.y j) * ⟪p, x (q.y j)⟫_ℝ) *
        (⟪p, x (q.y i)⟫_ℝ * ⟪p, x (q.y j)⟫_ℝ * ⟪x (q.y i), x (q.y j)⟫_ℝ) := by
      simp only [n, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    refine pos_of_mul_pos_left (b := ⟪p, x (q.y i)⟫_ℝ ^ 2 * ⟪p, x (q.y j)⟫_ℝ ^ 2) ?_ (by positivity)
    rw [e]; exact mul_pos (mul_pos ci cj) h
  refine ⟨n, fun i hi => ⟨n1 i hi, an i hi, ?_, ?_⟩, fun i hi => ⟨_, left_ne_zero_of_mul (prop _ (bl i hi).1).2.2.ne', rfl⟩, pos, ?_⟩
  · have := (prop _ (bl i hi).1).2
    have h0 : 0 < ⟪p, n i⟫_ℝ := by simp only [n, inner_smul_right]; exact this.2
    exact h0
  · have := (prop _ (bl i hi).1).2.1
    change ⟪p, n i⟫_ℝ = _ at this
    have hc := (mem_cap hx hp).1 (bl i hi).1
    have vv := ip_pos (hx.ne_zero (q.y i))
    rw [this, div_pow, sq_abs, ← real_inner_self_eq_norm_sq, mul_div_assoc', lt_div_iff₀ vv]; exact hc
  -- the turned normals
  let z : ℕ → E := fun i => ‖x a‖⁻¹ • cr (x a) (n i)
  have na : ‖x a‖ ≠ 0 := norm_ne_zero_iff.2 a0
  have zz : ∀ i < q.len, ∀ j, ⟪z i, z j⟫_ℝ = ⟪n i, n j⟫_ℝ := by
    intro i hi j
    simp only [z, inner_smul_left, inner_smul_right, RCLike.conj_to_real, cr_cr, an i hi, real_inner_self_eq_norm_sq]
    field_simp; ring
  have za : ∀ i, ⟪x a, z i⟫_ℝ = 0 := fun i => by simp only [z, inner_smul_right, cr_left, mul_zero]
  have z1 : ∀ i < q.len, ⟪z i, z i⟫_ℝ = 1 := fun i hi => by rw [zz i hi, n1 i hi]
  have eq := q.equation hx hT z fun i hi => ⟨by
      have := z1 i hi
      rw [real_inner_self_eq_norm_sq] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this, za i, by
      simp only [z, n, inner_smul_right]
      have : cr (x a) (c (q.y i) • x (q.y i)) = c (q.y i) • cr (x a) (x (q.y i)) := by
        ext j; fin_cases j <;> simp [cr] <;> ring
      rw [this, inner_smul_right, cr_right, mul_zero, mul_zero]⟩
  have hl : q.len - 1 < q.len := Nat.sub_lt q.pos one_pos
  have b := between (e := off (x a) (x q.s)) (z1 0 q.pos) (z1 _ hl)
  rw [off_inner (za _), off_inner (za _), off_self a0, zz 0 q.pos] at b
  have pr : ∏ i ∈ Finset.range (q.len - 1), ⟪z i, z (i + 1)⟫_ℝ = ∏ i ∈ Finset.range (q.len - 1), ⟪n i, n (i + 1)⟫_ℝ :=
    Finset.prod_congr rfl fun i hi => zz i (by have := Finset.mem_range.1 hi; omega) _
  have pp : 0 ≤ ∏ i ∈ Finset.range (q.len - 1), ⟪n i, n (i + 1)⟫_ℝ :=
    Finset.prod_nonneg fun i hi => (pos i (by have := Finset.mem_range.1 hi; omega) _ (by have := Finset.mem_range.1 hi; omega)).le
  rw [← hst, pr, ip_comm (z _) (x q.s)] at eq
  have m := mul_le_mul_of_nonneg_left b pp
  rw [ip_comm (x a) (x q.s)] at m eq
  rw [sq]
  rw [sq] at m
  linarith

end RepairPaths
