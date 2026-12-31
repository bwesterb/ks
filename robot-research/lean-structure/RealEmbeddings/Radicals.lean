import RealEmbeddings.Plane

/-! # Exactly which radicals are needed over one row (049e, section 2) -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField CriticalFields LocalAngles BowTies OneSide OneCut

namespace RealEmbeddings

variable {V : Type} {x : V → E} {v : V}

/-- A frame with first axis `v`. -/
structure FrameAt (x : V → E) (v : V) (e : Fin 3 → E) : Prop where
  axes : IsAxes e
  first : e 0 = x v

theorem exists_frame (h : IsKS x) (v : V) : ∃ e, FrameAt x v e := by
  obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
    by_contra hn
    push Not at hn
    obtain ⟨p, q, -, hpq, -⟩ := h.uncolourable ∅ (by simp)
    exact hpq ((hn p).trans (hn q).symm)
  obtain ⟨e, he, e0, -⟩ := vertical_frame (h.ne_zero v) (h.not_parallel v w hw.symm)
  exact ⟨e, he, e0⟩

namespace FrameAt
variable {e : Fin 3 → E} (he : FrameAt x v e) (h0 : ∀ w, x w ≠ 0)
include he h0

theorem inner_v (p : E) : ⟪x v, p⟫_ℝ = ‖x v‖ * coord e p 0 := by
  have a := coord_axis he.axes 0
  rw [he.first] at a
  rw [he.axes.inner, Fin.sum_univ_three, a, a, a]
  simp

theorem ne {a : V} (h : a ∈ active x v) : coord e (x a) 0 ≠ 0 := fun g =>
  h.2 (by unfold Orth; rw [he.inner_v h0, g, mul_zero])

theorem zero {h : V} (o : ⟪x v, x h⟫_ℝ = 0) : coord e (x h) 0 = 0 := by
  rw [he.inner_v h0] at o
  exact (mul_eq_zero.1 o).resolve_left (norm_ne_zero_iff.2 (h0 v))

theorem inn (a b : V) : ⟪x a, x b⟫_ℝ = coord e (x a) 0 * coord e (x b) 0 + coord e (x a) 1 * coord e (x b) 1 +
    coord e (x a) 2 * coord e (x b) 2 := by
  rw [he.axes.inner, Fin.sum_univ_three]

theorem flat_ne {h : V} (o : ⟪x v, x h⟫_ℝ = 0) : coord e (x h) 1 ^ 2 + coord e (x h) 2 ^ 2 ≠ 0 := fun g => by
  have := he.inn h0 h h
  rw [he.zero h0 o] at this
  exact h0 h (inner_self_eq_zero.1 (by rw [this]; linear_combination g))

/-- `g_a = 1/(1 + L_a)`. -/
theorem row {a : V} (ha : a ∈ active x v) : cosSq (x v) (x a) = 1 / (1 + dotU e (x a) (x a)) := by
  have n := he.ne h0 ha
  have nv := norm_ne_zero_iff.2 (h0 v)
  have s : ⟪x a, x a⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (h0 a)
  rw [he.inn h0] at s
  have t : 1 + dotU e (x a) (x a) = (coord e (x a) 0 * coord e (x a) 0 + coord e (x a) 1 * coord e (x a) 1 +
    coord e (x a) 2 * coord e (x a) 2) / coord e (x a) 0 ^ 2 := by unfold dotU; field_simp; ring
  rw [t, cosSq, ← real_inner_self_eq_norm_sq (x a), he.inner_v h0, he.inn h0]
  field_simp

/-- `L_a = |u_a|² = (1 - g_a)/g_a`. -/
theorem length {a : V} (ha : a ∈ active x v) : dotU e (x a) (x a) = (1 - cosSq (x v) (x a)) / cosSq (x v) (x a) := by
  have p : 0 ≤ dotU e (x a) (x a) := by unfold dotU; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [he.row h0 ha]
  have : 1 + dotU e (x a) (x a) ≠ 0 := by linarith
  field_simp; ring

theorem length_mem {a : V} (ha : a ∈ active x v) : dotU e (x a) (x a) ∈ rowField x v := by
  have g : cosSq (x v) (x a) ∈ rowField x v := Subfield.subset_closure ⟨a, rfl⟩
  rw [he.length h0 ha]; exact div_mem (sub_mem (one_mem _) g) g

theorem length_ne (hp : ∀ p q, p ≠ q → ∀ r : ℝ, x q ≠ r • x p) {a : V} (ha : a ∈ active x v) :
    dotU e (x a) (x a) ≠ 0 := fun g => by
  have n := he.ne h0 ha
  have cr := coord_cross he.axes (h0 v) (hp v a ha.1.symm)
  have c := coord_axis he.axes 0
  rw [he.first] at c
  have a1 : coord e (x a) 1 / coord e (x a) 0 = 0 := by
    unfold dotU at g; nlinarith [mul_self_nonneg (coord e (x a) 1 / coord e (x a) 0), mul_self_nonneg (coord e (x a) 2 / coord e (x a) 0)]
  have a2 : coord e (x a) 2 / coord e (x a) 0 = 0 := by
    unfold dotU at g; nlinarith [mul_self_nonneg (coord e (x a) 1 / coord e (x a) 0), mul_self_nonneg (coord e (x a) 2 / coord e (x a) 0)]
  have a1' := (div_eq_zero_iff.1 a1).resolve_right n
  have a2' := (div_eq_zero_iff.1 a2).resolve_right n
  apply cr
  ext i
  fin_cases i <;> simp [cross_apply, a1', a2', c]

/-- `B_ab = tr(Q_v Q_a Q_b)/(g_a g_b) - 1`, here in inner products. -/
theorem dot_eq {a b : V} (ha : a ∈ active x v) (hb : b ∈ active x v) :
    dotU e (x a) (x b) = ⟪x a, x b⟫_ℝ * ⟪x v, x v⟫_ℝ / (⟪x v, x a⟫_ℝ * ⟪x v, x b⟫_ℝ) - 1 := by
  have n := he.ne h0 ha; have m := he.ne h0 hb
  have nv := norm_ne_zero_iff.2 (h0 v)
  rw [real_inner_self_eq_norm_sq, he.inner_v h0, he.inner_v h0, he.inn h0, dotU]
  field_simp; ring

theorem dot_mem (hx : IsKS x) {a b : V} (ha : a ∈ active x v) (hb : b ∈ active x v) :
    dotU e (x a) (x b) ∈ cosField x := by
  obtain ⟨l, hl, hF⟩ := scaled hx
  have := hl v; have := hl a; have := hl b
  have h1 : ⟪x v, x a⟫_ℝ ≠ 0 := ha.2
  have h2 : ⟪x v, x b⟫_ℝ ≠ 0 := hb.2
  rw [he.dot_eq h0 ha hb, show ⟪x a, x b⟫_ℝ * ⟪x v, x v⟫_ℝ / (⟪x v, x a⟫_ℝ * ⟪x v, x b⟫_ℝ) =
    (l a * l b * ⟪x a, x b⟫_ℝ) * (l v * l v * ⟪x v, x v⟫_ℝ) / ((l v * l a * ⟪x v, x a⟫_ℝ) * (l v * l b * ⟪x v, x b⟫_ℝ)) by
      field_simp]
  exact sub_mem (div_mem (mul_mem (hF _ _) (hF _ _)) (mul_mem (hF _ _) (hF _ _))) (one_mem _)

/-- `c(a,b) = g_a g_b (1 + B_ab)²`. -/
theorem cos_active {a b : V} (ha : a ∈ active x v) (hb : b ∈ active x v) : cosSq (x a) (x b) =
    cosSq (x v) (x a) * cosSq (x v) (x b) * (1 + dotU e (x a) (x b)) ^ 2 := by
  have h1 : ⟪x v, x a⟫_ℝ ≠ 0 := ha.2
  have h2 : ⟪x v, x b⟫_ℝ ≠ 0 := hb.2
  have nv := norm_ne_zero_iff.2 (h0 v); have na := norm_ne_zero_iff.2 (h0 a); have nb := norm_ne_zero_iff.2 (h0 b)
  rw [he.dot_eq h0 ha hb, real_inner_self_eq_norm_sq]
  simp only [cosSq]
  field_simp; ring

/-- A perpendicular horizontal ray is the quarter-turn of `u_a`. -/
theorem turn {a h : V} (ha : a ∈ active x v) (o : ⟪x v, x h⟫_ℝ = 0) (p : ⟪x a, x h⟫_ℝ = 0) : ∃ s : ℝ,
    coord e (x a) 1 / coord e (x a) 0 = -(s * coord e (x h) 2) ∧ coord e (x a) 2 / coord e (x a) 0 = s * coord e (x h) 1 := by
  have n := he.ne h0 ha
  have f := he.flat_ne h0 o
  rw [he.inn h0, he.zero h0 o] at p
  refine ⟨(-(coord e (x h) 2 * (coord e (x a) 1 / coord e (x a) 0)) + coord e (x h) 1 * (coord e (x a) 2 / coord e (x a) 0)) /
    (coord e (x h) 1 ^ 2 + coord e (x h) 2 ^ 2), ?_, ?_⟩
  · field_simp; linear_combination coord e (x h) 1 * p
  · field_simp; linear_combination coord e (x h) 2 * p

/-- `c(h,b) = g_b (L_b - B_ab²/L_a)` for a horizontal ray `h` and an active neighbour `a` of it. -/
theorem cos_flat (hp : ∀ p q, p ≠ q → ∀ r : ℝ, x q ≠ r • x p) {a b h : V} (ha : a ∈ active x v) (hb : b ∈ active x v)
    (o : ⟪x v, x h⟫_ℝ = 0) (p : ⟪x a, x h⟫_ℝ = 0) : cosSq (x h) (x b) =
    cosSq (x v) (x b) * (dotU e (x b) (x b) - dotU e (x a) (x b) ^ 2 / dotU e (x a) (x a)) := by
  obtain ⟨s, s1, s2⟩ := he.turn h0 ha o p
  have L := he.length_ne h0 hp ha
  have f := he.flat_ne h0 o
  have nb := he.ne h0 hb
  have bb : ⟪x b, x b⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (h0 b)
  have nv := norm_ne_zero_iff.2 (h0 v)
  have La : dotU e (x a) (x a) = s ^ 2 * (coord e (x h) 1 ^ 2 + coord e (x h) 2 ^ 2) := by rw [dotU, s1, s2]; ring
  have s0 : s ≠ 0 := by rintro rfl; exact L (by rw [La]; ring)
  rw [La, cosSq, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (x b), he.inner_v h0]
  have hh : ⟪x h, x h⟫_ℝ = coord e (x h) 1 ^ 2 + coord e (x h) 2 ^ 2 := by
    rw [he.inn h0, he.zero h0 o]; ring
  rw [hh, he.inn h0 h b, he.zero h0 o]
  simp only [dotU, s1, s2]
  field_simp
  ring

/-- `c(h,k) = B_ab²/(L_a L_b)` for two horizontal rays with active neighbours `a`, `b`. -/
theorem cos_flats (hp : ∀ p q, p ≠ q → ∀ r : ℝ, x q ≠ r • x p) {a b h k : V} (ha : a ∈ active x v) (hb : b ∈ active x v)
    (o : ⟪x v, x h⟫_ℝ = 0) (p : ⟪x a, x h⟫_ℝ = 0) (o' : ⟪x v, x k⟫_ℝ = 0) (p' : ⟪x b, x k⟫_ℝ = 0) : cosSq (x h) (x k) =
    dotU e (x a) (x b) ^ 2 / (dotU e (x a) (x a) * dotU e (x b) (x b)) := by
  obtain ⟨s, s1, s2⟩ := he.turn h0 ha o p
  obtain ⟨t, t1, t2⟩ := he.turn h0 hb o' p'
  have L := he.length_ne h0 hp ha; have L' := he.length_ne h0 hp hb
  have f := he.flat_ne h0 o; have f' := he.flat_ne h0 o'
  have La : dotU e (x a) (x a) = s ^ 2 * (coord e (x h) 1 ^ 2 + coord e (x h) 2 ^ 2) := by rw [dotU, s1, s2]; ring
  have Lb : dotU e (x b) (x b) = t ^ 2 * (coord e (x k) 1 ^ 2 + coord e (x k) 2 ^ 2) := by rw [dotU, t1, t2]; ring
  have s0 : s ≠ 0 := by rintro rfl; exact L (by rw [La]; ring)
  have t0 : t ≠ 0 := by rintro rfl; exact L' (by rw [Lb]; ring)
  have hh : ⟪x h, x h⟫_ℝ = coord e (x h) 1 ^ 2 + coord e (x h) 2 ^ 2 := by rw [he.inn h0, he.zero h0 o]; ring
  have kk : ⟪x k, x k⟫_ℝ = coord e (x k) 1 ^ 2 + coord e (x k) 2 ^ 2 := by rw [he.inn h0, he.zero h0 o']; ring
  rw [La, Lb, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (x k), hh, kk, he.inn h0 h k, he.zero h0 o]
  simp only [dotU, s1, s2, t1, t2]
  field_simp
  ring

/-! ### The table of steps -/

theorem edge {a b : V} (ha : a ∈ active x v) (hb : b ∈ active x v) (o : ⟪x a, x b⟫_ℝ = 0) :
    dotU e (x a) (x b) = -1 ∧ detU e (x a) (x b) ^ 2 =
      (1 - cosSq (x v) (x a) - cosSq (x v) (x b)) / (cosSq (x v) (x a) * cosSq (x v) (x b)) := by
  have d : dotU e (x a) (x b) = -1 := by rw [he.dot_eq h0 ha hb, o]; ring
  refine ⟨d, ?_⟩
  have g1 : cosSq (x v) (x a) ≠ 0 := by
    have := he.row h0 ha; intro g; have l := he.length h0 ha; rw [g] at l this
    simp at l; rw [l] at this; norm_num at this
  have g2 : cosSq (x v) (x b) ≠ 0 := by
    have := he.row h0 hb; intro g; have l := he.length h0 hb; rw [g] at l this
    simp at l; rw [l] at this; norm_num at this
  have id : detU e (x a) (x b) ^ 2 = dotU e (x a) (x a) * dotU e (x b) (x b) - dotU e (x a) (x b) ^ 2 := by
    unfold detU dotU; ring
  rw [id, d, he.length h0 ha, he.length h0 hb]
  field_simp; ring

theorem link_one {a b h : V} (ha : a ∈ active x v) (hb : b ∈ active x v) (o : ⟪x v, x h⟫_ℝ = 0) (p : ⟪x a, x h⟫_ℝ = 0)
    (q : ⟪x h, x b⟫_ℝ = 0) : dotU e (x a) (x b) ^ 2 = dotU e (x a) (x a) * dotU e (x b) (x b) ∧ detU e (x a) (x b) = 0 := by
  obtain ⟨s, s1, s2⟩ := he.turn h0 ha o p
  obtain ⟨t, t1, t2⟩ := he.turn h0 hb o (by rw [real_inner_comm]; exact q)
  simp only [dotU, detU, s1, s2, t1, t2]
  constructor <;> ring

theorem link_two {a b h k : V} (ha : a ∈ active x v) (hb : b ∈ active x v) (o : ⟪x v, x h⟫_ℝ = 0) (o' : ⟪x v, x k⟫_ℝ = 0)
    (p : ⟪x a, x h⟫_ℝ = 0) (hk : ⟪x h, x k⟫_ℝ = 0) (q : ⟪x k, x b⟫_ℝ = 0) :
    dotU e (x a) (x b) = 0 ∧ detU e (x a) (x b) ^ 2 = dotU e (x a) (x a) * dotU e (x b) (x b) := by
  obtain ⟨s, s1, s2⟩ := he.turn h0 ha o p
  obtain ⟨t, t1, t2⟩ := he.turn h0 hb o' (by rw [real_inner_comm]; exact q)
  rw [he.inn h0, he.zero h0 o] at hk
  have d : dotU e (x a) (x b) = 0 := by simp only [dotU, s1, s2, t1, t2]; linear_combination s * t * hk
  refine ⟨d, ?_⟩
  have id : detU e (x a) (x b) ^ 2 = dotU e (x a) (x a) * dotU e (x b) (x b) - dotU e (x a) (x b) ^ 2 := by
    unfold detU dotU; ring
  rw [id, d]; ring

/-- On every step `B²` and `D²` are in `R_v`. -/
theorem step_sq {a b : V} (ha : a ∈ active x v) (hb : b ∈ active x v) (h : Step x v a b) :
    dotU e (x a) (x b) ^ 2 ∈ rowField x v ∧ detU e (x a) (x b) ^ 2 ∈ rowField x v := by
  have g : ∀ w, cosSq (x v) (x w) ∈ rowField x v := fun w => Subfield.subset_closure ⟨w, rfl⟩
  have LL := mul_mem (he.length_mem h0 ha) (he.length_mem h0 hb)
  rcases h with o | ⟨h, o, p, q⟩ | ⟨h, k, o, o', p, hk, q⟩
  · obtain ⟨h1, h2⟩ := he.edge h0 ha hb o
    rw [h1, h2]
    exact ⟨pow_mem (neg_mem (one_mem _)) 2, div_mem (sub_mem (sub_mem (one_mem _) (g a)) (g b)) (mul_mem (g a) (g b))⟩
  · obtain ⟨h1, h2⟩ := he.link_one h0 ha hb o p q
    rw [h1, h2]; exact ⟨LL, pow_mem (zero_mem _) 2⟩
  · obtain ⟨h1, h2⟩ := he.link_two h0 ha hb o o' p hk q
    rw [h1, h2]; exact ⟨pow_mem (zero_mem _) 2, LL⟩

end FrameAt

theorem det_mul_det (e : Fin 3 → E) (a b c d : E) :
    detU e a b * detU e c d = dotU e a c * dotU e b d - dotU e a d * dotU e b c := by
  unfold detU dotU; ring

/-! ### Formula (1) -/

/-- **(1), for any connecting set of pairs.**  `S` is any relation between active rays that connects all of them (all
right angles between active rays and `k - 1` links, for instance), and `f = (p, q)` a pair in `S` with
`det(u_p, u_q) ≠ 0`. -/
theorem radicals (hx : IsKS x) {e : Fin 3 → E} (he : FrameAt x v e) (S : active x v → active x v → Prop)
    (con : ∀ a b, Relation.EqvGen S a b) {p q : active x v} (hf : S p q)
    (hd : detU e (x p) (x q) ≠ 0) (nb : ∀ h, ⟪x v, x h⟫_ℝ = 0 → ∃ a ∈ active x v, ⟪x a, x h⟫_ℝ = 0) :
    cosField x = Subfield.closure (rowField x v ∪ {r | ∃ a b, S a b ∧ (r = dotU e (x a) (x b) ∨
      r = detU e (x a) (x b) * detU e (x p) (x q))}) := by
  have h0 := hx.ne_zero
  have hpar := hx.not_parallel
  set K := Subfield.closure ((rowField x v : Set ℝ) ∪ {r | ∃ a b, S a b ∧ (r = dotU e (x a) (x b) ∨
      r = detU e (x a) (x b) * detU e (x p) (x q))})
  have RK : ∀ r ∈ rowField x v, r ∈ K := fun r hr => Subfield.subset_closure (Or.inl hr)
  have gK : ∀ w, cosSq (x v) (x w) ∈ K := fun w => RK _ (Subfield.subset_closure ⟨w, rfl⟩)
  have LK : ∀ a : active x v, dotU e (x a) (x a) ∈ K := fun a => RK _ (he.length_mem h0 a.2)
  set D := detU e (x p) (x q) with hD
  apply le_antisymm
  · -- all pairs
    have key : ∀ a b : active x v, Relation.EqvGen S a b → dotU e (x a) (x b) ∈ K ∧ detU e (x a) (x b) * D ∈ K := by
      intro a b h
      induction h with
      | rel a b h => exact ⟨Subfield.subset_closure (Or.inr ⟨a, b, h, Or.inl rfl⟩),
          Subfield.subset_closure (Or.inr ⟨a, b, h, Or.inr rfl⟩)⟩
      | refl a => exact ⟨LK a, by rw [show detU e (x a) (x a) = 0 by unfold detU; ring, zero_mul]; exact zero_mem _⟩
      | symm a b _ ih =>
        rw [show dotU e (x b) (x a) = dotU e (x a) (x b) by unfold dotU; ring,
          show detU e (x b) (x a) * D = -(detU e (x a) (x b) * D) by unfold detU; ring]
        exact ⟨ih.1, neg_mem ih.2⟩
      | trans a b c _ _ h1 h2 =>
        have L := he.length_ne h0 hpar b.2
        have D2 : D * D ∈ K := Subfield.subset_closure (Or.inr ⟨p, q, hf, Or.inr rfl⟩)
        have e1 : dotU e (x a) (x c) = (dotU e (x a) (x b) * dotU e (x b) (x c) -
            detU e (x a) (x b) * D * (detU e (x b) (x c) * D) / (D * D)) / dotU e (x b) (x b) := by
          rw [show detU e (x a) (x b) * D * (detU e (x b) (x c) * D) / (D * D) = detU e (x a) (x b) * detU e (x b) (x c) by
            field_simp, det_mul_det, eq_div_iff L]
          unfold dotU; ring
        have e2 : detU e (x a) (x c) * D = (dotU e (x a) (x b) * (detU e (x b) (x c) * D) +
            detU e (x a) (x b) * D * dotU e (x b) (x c)) / dotU e (x b) (x b) := by
          rw [eq_div_iff L]; unfold dotU detU; ring
        rw [e1, e2]
        exact ⟨div_mem (sub_mem (mul_mem h1.1 h2.1) (div_mem (mul_mem h1.2 h2.2) D2)) (LK b),
          div_mem (add_mem (mul_mem h1.1 h2.2) (mul_mem h1.2 h2.1)) (LK b)⟩
    have B : ∀ a b, (ha : a ∈ active x v) → (hb : b ∈ active x v) → dotU e (x a) (x b) ∈ K := fun a b ha hb =>
      (key ⟨a, ha⟩ ⟨b, hb⟩ (con _ _)).1
    have comm : ∀ a b, cosSq (x a) (x b) = cosSq (x b) (x a) := fun a b => by unfold cosSq; rw [real_inner_comm]; ring
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨a, b, rfl⟩
    show cosSq (x a) (x b) ∈ K
    by_cases av : a = v
    · rw [av]; exact gK b
    by_cases bv : b = v
    · rw [bv, comm]; exact gK a
    by_cases oa : ⟪x v, x a⟫_ℝ = 0 <;> by_cases ob : ⟪x v, x b⟫_ℝ = 0
    · obtain ⟨a', ha, pa⟩ := nb a oa
      obtain ⟨b', hb, pb⟩ := nb b ob
      rw [he.cos_flats h0 hpar ha hb oa pa ob pb]
      exact div_mem (pow_mem (B _ _ ha hb) 2) (mul_mem (B _ _ ha ha) (B _ _ hb hb))
    · obtain ⟨a', ha, pa⟩ := nb a oa
      rw [he.cos_flat h0 hpar ha ⟨bv, ob⟩ oa pa]
      exact mul_mem (gK b) (sub_mem (LK ⟨b, bv, ob⟩) (div_mem (pow_mem (B _ _ ha ⟨bv, ob⟩) 2) (LK ⟨a', ha⟩)))
    · obtain ⟨b', hb, pb⟩ := nb b ob
      rw [comm, he.cos_flat h0 hpar hb ⟨av, oa⟩ ob pb]
      exact mul_mem (gK a) (sub_mem (LK ⟨a, av, oa⟩) (div_mem (pow_mem (B _ _ hb ⟨av, oa⟩) 2) (LK ⟨b', hb⟩)))
    · rw [he.cos_active h0 ⟨av, oa⟩ ⟨bv, ob⟩]
      exact mul_mem (mul_mem (gK a) (gK b)) (pow_mem (add_mem (one_mem _) (B _ _ ⟨av, oa⟩ ⟨bv, ob⟩)) 2)
  · refine Subfield.closure_le.2 ?_
    rintro r (hr | ⟨a, b, -, rfl | rfl⟩)
    · exact rowField_le x v hr
    · exact he.dot_mem h0 hx a.2 b.2
    · rw [det_mul_det]
      exact sub_mem (mul_mem (he.dot_mem h0 hx a.2 p.2) (he.dot_mem h0 hx b.2 q.2))
        (mul_mem (he.dot_mem h0 hx a.2 q.2) (he.dot_mem h0 hx b.2 p.2))

/-- **(1), degree**: the generators are square roots over `R_v`, so `[F : R_v] = 2^m` with `m` at most their number. -/
theorem radicals_degree [Finite V] (hx : IsKS x) {e : Fin 3 → E} (he : FrameAt x v e) (S : active x v → active x v → Prop)
    (hS : ∀ a b, S a b → Step x v a b) (con : ∀ a b, Relation.EqvGen S a b) {p q : active x v} (hf : S p q)
    (hd : detU e (x p) (x q) ≠ 0) (nb : ∀ h, ⟪x v, x h⟫_ℝ = 0 → ∃ a ∈ active x v, ⟪x a, x h⟫_ℝ = 0) :
    let T := {r | ∃ a b, S a b ∧ (r = dotU e (x a) (x b) ∨ r = detU e (x a) (x b) * detU e (x p) (x q))}
    (∀ t ∈ T, t ^ 2 ∈ rowField x v) ∧ ∃ m ≤ T.ncard, (rowField x v).relfinrank (cosField x) = 2 ^ m := by
  intro T
  have sq : ∀ t ∈ T, t ^ 2 ∈ rowField x v := by
    rintro _ ⟨a, b, h, rfl | rfl⟩
    · exact (he.step_sq hx.ne_zero a.2 b.2 (hS _ _ h)).1
    · rw [mul_pow]
      exact mul_mem (he.step_sq hx.ne_zero a.2 b.2 (hS _ _ h)).2 (he.step_sq hx.ne_zero p.2 q.2 (hS _ _ hf)).2
  have fin : T.Finite := by
    refine ((Set.finite_range fun q : V × V => dotU e (x q.1) (x q.2)).union
      (Set.finite_range fun r : V × V => detU e (x r.1) (x r.2) * detU e (x p) (x q))).subset ?_
    rintro _ ⟨a, b, -, rfl | rfl⟩
    exacts [Or.inl ⟨(a, b), rfl⟩, Or.inr ⟨(a, b), rfl⟩]
  exact ⟨sq, roots_degree (rowField_le x v) fin sq (radicals hx he S con hf hd nb)⟩

/-! ### The hypotheses hold in a critical system -/

/-- An active triangle has a right angle with `d > 0`. -/
theorem exists_positive (hx : Above x v) {e : Fin 3 → E} (he : FrameAt x v e) :
    ∃ p q : active x v, ⟪x p, x q⟫_ℝ = 0 ∧ detU e (x p) (x q) ≠ 0 := by
  obtain ⟨u, hu⟩ := hx.exists_active
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac⟩ := hx.tri ((outside x v).connectedComponentMk ⟨u, hu⟩)
  have h0 := hx.ks.ne_zero
  have a1 := (mem_part.1 ha).1; have b1 := (mem_part.1 hb).1; have c1 := (mem_part.1 hc).1
  by_contra hn
  push Not at hn
  have d1 := hn ⟨a, a1⟩ ⟨b, b1⟩ ab
  have e1 := (he.edge h0 a1 b1 ab).1; have e2 := (he.edge h0 a1 c1 ac).1; have e3 := (he.edge h0 b1 c1 bc).1
  have k := det_mul_det e (x a) (x b) (x a) (x c)
  rw [show detU e (x a) (x b) = 0 from d1, e2, e3, zero_mul, show dotU e (x b) (x a) = dotU e (x a) (x b) by unfold dotU; ring,
    e1] at k
  have p : 0 ≤ dotU e (x a) (x a) := by unfold dotU; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  linarith

/-- **Every horizontal ray has an active neighbour**, if it has three neighbours. -/
theorem active_neighbour (hx : IsKS x) {h a b c : V} (vh : ⟪x v, x h⟫_ℝ = 0) (ha : ⟪x h, x a⟫_ℝ = 0) (hb : ⟪x h, x b⟫_ℝ = 0)
    (hc : ⟪x h, x c⟫_ℝ = 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ∃ w ∈ active x v, ⟪x w, x h⟫_ℝ = 0 := by
  by_contra hn
  push Not at hn
  have dich : ∀ w, ⟪x h, x w⟫_ℝ = 0 → w = v ∨ ⟪x v, x w⟫_ℝ = 0 := fun w o => by
    by_contra g
    push Not at g
    exact hn w g (by rw [real_inner_comm]; exact o)
  have uni : ∀ w w', ⟪x h, x w⟫_ℝ = 0 → ⟪x h, x w'⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → ⟪x v, x w'⟫_ℝ = 0 → w = w' :=
    fun w w' o o' p p' => third_unique hx.isRays vh (orth_symm p) (orth_symm o) (orth_symm p') (orth_symm o')
  rcases dich a ha with e1 | e1 <;> rcases dich b hb with e2 | e2 <;> rcases dich c hc with e3 | e3
  · exact ab (e1.trans e2.symm)
  · exact ab (e1.trans e2.symm)
  · exact ac (e1.trans e3.symm)
  · exact bc (uni _ _ hb hc e2 e3)
  · exact bc (e2.trans e3.symm)
  · exact ac (uni _ _ ha hc e1 e3)
  · exact ab (uni _ _ ha hb e1 e2)
  · exact ab (uni _ _ ha hb e1 e2)

theorem active_neighbours [Fintype V] (h : RayCritical x) (v : V) :
    ∀ k, ⟪x v, x k⟫_ℝ = 0 → ∃ a ∈ active x v, ⟪x a, x k⟫_ℝ = 0 := fun k vk => by
  have cr : Critical (orthGraph x) := ⟨h.ks.uncol, h.needed⟩
  obtain ⟨a, b, ka, kb, ab⟩ := cr.in_triangle k
  obtain ⟨c, kc, ca, cb⟩ := cr.third ka kb ab
  exact active_neighbour h.ks vk ka.2 kb.2 kc.2 ab.ne ca.symm cb.symm

/-- **If `G - v` is connected, the right angles and the links connect all active rays.** -/
theorem steps_connect (hx : IsRays x) (hG : ((orthGraph x).induce {w | w ≠ v}).Preconnected) (a b : active x v) :
    Relation.EqvGen (fun a b : active x v => Step x v a b) a b := by
  let Q : V → Prop := fun w => (∀ hw : w ∈ active x v, Relation.EqvGen (fun a b : active x v => Step x v a b) a ⟨w, hw⟩) ∧
    (⟪x v, x w⟫_ℝ = 0 → ∃ c : active x v, Relation.EqvGen (fun a b : active x v => Step x v a b) a c ∧
      (⟪x c, x w⟫_ℝ = 0 ∨ ∃ h, ⟪x v, x h⟫_ℝ = 0 ∧ ⟪x c, x h⟫_ℝ = 0 ∧ ⟪x h, x w⟫_ℝ = 0))
  have all : ∀ w : {w | w ≠ v}, Q w := by
    intro w
    have rch := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hG ⟨a, a.2.1⟩ w)
    induction rch with
    | refl => exact ⟨fun _ => Relation.EqvGen.refl _, fun o => (a.2.2 o).elim⟩
    | @tail p q _ pq ih =>
      have o : ⟪x p, x q⟫_ℝ = 0 := (show (orthGraph x).Adj p q from pq).2
      by_cases hp : ⟪x v, x p⟫_ℝ = 0
      · obtain ⟨c, hc, near⟩ := ih.2 hp
        refine ⟨fun hq => hc.trans _ _ _ (Relation.EqvGen.rel _ _ ?_), fun hq => ⟨c, hc, ?_⟩⟩
        · rcases near with g | ⟨h, g1, g2, g3⟩
          · exact Or.inr (Or.inl ⟨p, hp, g, o⟩)
          · exact Or.inr (Or.inr ⟨h, p, g1, hp, g2, g3, o⟩)
        · rcases near with g | ⟨h, g1, g2, g3⟩
          · exact Or.inr ⟨p, hp, g, o⟩
          · -- both `h` and `q` are the third axis at `v`, `p`
            have : h = q := third_unique hx (a := v) (b := p) hp (orth_symm g1) g3 (orth_symm hq) (orth_symm o)
            rw [← this]; exact Or.inl g2
      · have hc := ih.1 ⟨p.2, hp⟩
        exact ⟨fun hq => hc.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl o)), fun _ => ⟨⟨p, p.2, hp⟩, hc, Or.inl o⟩⟩
  exact (all ⟨b, b.2.1⟩).1 b.2

/-- **(1) at every ray of a ray-critical system with `G - v` connected**, with all steps. -/
theorem radicals_critical [Fintype V] (h : RayCritical x) (hG : ((orthGraph x).induce {w | w ≠ v}).Preconnected) :
    ∃ (e : Fin 3 → E) (p q : active x v), FrameAt x v e ∧ ⟪x p, x q⟫_ℝ = 0 ∧ detU e (x p) (x q) ≠ 0 ∧
      cosField x = Subfield.closure (rowField x v ∪ {r | ∃ a b : active x v, Step x v a b ∧ (r = dotU e (x a) (x b) ∨
        r = detU e (x a) (x b) * detU e (x p) (x q))}) := by
  obtain ⟨e, he⟩ := exists_frame h.ks v
  obtain ⟨p, q, o, d⟩ := exists_positive (above_of_critical h v) he
  exact ⟨e, p, q, he, o, d, radicals h.ks he _ (steps_connect h.ks.isRays hG) (Or.inl o) d (active_neighbours h v)⟩

/-- **`G - N[v]` connected: the whole obstruction to `R_v = F` is different square classes of the slacks
`1 - g_a - g_b`** on the right angles between active rays; `f = (p, q)` is one of them with positive slack. -/
theorem row_eq_iff [Fintype V] (h : RayCritical x) (hG : (outside x v).Preconnected) {p q : active x v}
    (o : ⟪x p, x q⟫_ℝ = 0) (d : 1 - cosSq (x v) (x p) - cosSq (x v) (x q) ≠ 0) :
    rowField x v = cosField x ↔ ∀ a b : active x v, ⟪x a, x b⟫_ℝ = 0 → ∃ s ∈ rowField x v,
      (1 - cosSq (x v) (x a) - cosSq (x v) (x b)) / (cosSq (x v) (x a) * cosSq (x v) (x b)) *
        ((1 - cosSq (x v) (x p) - cosSq (x v) (x q)) / (cosSq (x v) (x p) * cosSq (x v) (x q))) = s ^ 2 := by
  obtain ⟨e, he⟩ := exists_frame h.ks v
  have h0 := h.ks.ne_zero
  have hr := h.ks.isRays
  have ed := fun (a b : active x v) (o : ⟪x a, x b⟫_ℝ = 0) => he.edge h0 a.2 b.2 o
  have g0 : ∀ a : active x v, cosSq (x v) (x a) ≠ 0 := fun a g => a.2.2 ((cosSq_eq_zero (h0 _) (h0 _)).1 g)
  have d0 : detU e (x p) (x q) ≠ 0 := fun g => by
    have := (ed p q o).2
    rw [g, zero_pow two_ne_zero] at this
    exact div_ne_zero d (mul_ne_zero (g0 p) (g0 q)) this.symm
  have con : ∀ a b : active x v, Relation.EqvGen (fun a b : active x v => ⟪x a, x b⟫_ℝ = 0) a b := fun a b => by
    have rch := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hG a b)
    induction rch with
    | refl => exact Relation.EqvGen.refl _
    | tail _ pq ih => exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ ((outside_adj hr).1 pq))
  have rad := radicals h.ks he _ con (p := p) (q := q) o d0 (active_neighbours h v)
  constructor
  · intro eq a b ab
    refine ⟨detU e (x a) (x b) * detU e (x p) (x q), ?_, by rw [mul_pow, (ed a b ab).2, (ed p q o).2]⟩
    rw [eq, rad]; exact Subfield.subset_closure (Or.inr ⟨a, b, ab, Or.inr rfl⟩)
  · intro sq
    refine le_antisymm (rowField_le x v) ?_
    rw [rad]
    refine Subfield.closure_le.2 ?_
    rintro r (hr | ⟨a, b, ab, rfl | rfl⟩)
    · exact hr
    · rw [(ed a b ab).1]; exact neg_mem (one_mem _)
    · obtain ⟨s, hs, e1⟩ := sq a b ab
      rw [← (ed a b ab).2, ← (ed p q o).2, ← mul_pow] at e1
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with g | g <;> rw [g]
      exacts [hs, neg_mem hs]

end RealEmbeddings
