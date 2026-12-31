import FourPairs.Space

/-!
# Section 3: a label without exceptions needs many other bases (math-model 056by)

`A`, `B` are two rays at right angles to `v`.  Coordinates: `p` along `v`, `h` along `A`, `q` along the third direction, turned so that `q B * h B ≥ 0`.
A ray `y` with `q y * h y > 0` has a *slope* `p y / q y`; this replaces the angle of the text in the open semicircle `U · y > 0`.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting NineRequired TwoSidedRepairs FourPairs

set_option linter.unusedSectionVars false

namespace SixPairs

variable {V : Type} {x : V → E} {v A B : V} {F : Finset (Finset V)}

/-- The coordinates of section 3. -/
structure Axes (x : V → E) (v A B : V) (p q h : V → ℝ) : Prop where
  inner : ∀ a b, ⟪x a, x b⟫_ℝ = p a * p b + q a * q b + h a * h b
  pv : p v ≠ 0
  qv : q v = 0
  hv : h v = 0
  pA : p A = 0
  qA : q A = 0
  hA : h A ≠ 0
  pB : p B = 0
  qB : q B ≠ 0
  sign : 0 ≤ q B * h B

theorem exists_axes (hx : IsRays x) (hA : ⟪x v, x A⟫_ℝ = 0) (hB : ⟪x v, x B⟫_ℝ = 0) (hAB : A ≠ B) : ∃ p q h, Axes x v A B p q h := by
  let U : E := ⟪x A, x A⟫_ℝ • x B - ⟪x A, x B⟫_ℝ • x A
  have A0 : ⟪x A, x A⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (hx.ne_zero A)
  have U0 : U ≠ 0 := fun e => by
    refine hx.not_parallel A B hAB ((⟪x A, x A⟫_ℝ)⁻¹ * ⟪x A, x B⟫_ℝ) ?_
    rw [mul_smul, ← sub_eq_zero.1 e, smul_smul, inv_mul_cancel₀ A0, one_smul]
  have vU : ⟪x v, U⟫_ℝ = 0 := by simp only [U, inner_sub_right, real_inner_smul_right, hA, hB]; ring
  have AU : ⟪x A, U⟫_ℝ = 0 := by simp only [U, inner_sub_right, real_inner_smul_right]; ring
  have BU : ⟪x B, U⟫_ℝ ≠ 0 := fun e => by
    apply U0
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    conv_lhs => rw [show U = ⟪x A, x A⟫_ℝ • x B - ⟪x A, x B⟫_ℝ • x A from rfl]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    change _ * ⟪x B, U⟫_ℝ - _ * ⟪x A, U⟫_ℝ = 0
    rw [e, AU]; ring
  obtain ⟨p, q, h, K, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := exists_coords3 (hx.ne_zero v) U0 (hx.ne_zero A) vU hA (comm0 (x := id) AU)
  have pB : p (x B) = 0 := by
    rw [K, a2, a3, zero_mul, zero_mul, add_zero, add_zero] at hB
    exact (mul_eq_zero.1 hB).resolve_left a1
  have qB : q (x B) ≠ 0 := fun e => BU (by rw [K, b1, b3, e]; ring)
  rcases le_total 0 (q (x B) * h (x B)) with s | s
  · exact ⟨fun a => p (x a), fun a => q (x a), fun a => h (x a), fun a b => K _ _, a1, a2, a3, c1, c2, c3, pB, qB, s⟩
  · exact ⟨fun a => p (x a), fun a => -q (x a), fun a => h (x a), fun a b => by rw [K]; ring, a1, by rw [a2, neg_zero], a3, c1, by rw [c2, neg_zero], c3, pB,
      neg_ne_zero.2 qB, by linarith⟩

section
variable {p q h : V → ℝ} (K : Axes x v A B p q h)
include K

theorem Axes.act {y : V} (hy : ⟪x v, x y⟫_ℝ ≠ 0) : p y ≠ 0 := fun e => hy (by rw [K.inner, e, K.qv, K.hv]; ring)

theorem Axes.low {y : V} (hy : ⟪x y, x A⟫_ℝ = 0) : h y = 0 := by
  rw [K.inner, K.pA, K.qA, mul_zero, mul_zero, zero_add, zero_add] at hy
  exact (mul_eq_zero.1 hy).resolve_right K.hA

/-- **No ray at a right angle to `B` lies in the open semicircle.** -/
theorem Axes.not_B {y : V} (hy : ⟪x y, x B⟫_ℝ = 0) : ¬0 < q y * h y := by
  intro s
  rw [K.inner, K.pB, mul_zero, zero_add] at hy
  have h1 : (q y * h y) * q B ^ 2 = -(h y ^ 2 * (q B * h B)) := by linear_combination (h y * q B) * hy
  have h2 := mul_pos s (pow_pos (abs_pos.2 K.qB) 2)
  rw [sq_abs] at h2
  have h3 := mul_nonneg (sq_nonneg (h y)) K.sign
  linarith

/-- **Two rays at a right angle in the open semicircle** are more than 90 degrees apart after projection. -/
theorem Axes.apart {y z : V} (hyz : ⟪x y, x z⟫_ℝ = 0) (hy : 0 < q y * h y) (hz : 0 < q z * h z) : p y / q y * (p z / q z) < -1 := by
  have qy : q y ≠ 0 := left_ne_zero_of_mul hy.ne'
  have qz : q z ≠ 0 := left_ne_zero_of_mul hz.ne'
  rw [K.inner] at hyz
  have e : p y / q y * (p z / q z) = -1 - (q y * h y) * (q z * h z) / (q y ^ 2 * q z ^ 2) := by
    field_simp
    linear_combination hyz
  have : 0 < (q y * h y) * (q z * h z) / (q y ^ 2 * q z ^ 2) := div_pos (mul_pos hy hz) (by positivity)
  linarith
end

section
variable (N : Nine x v F A) {p q h : V → ℝ} (K : Axes x v A B p q h)
include N K

/-- The two active rays of a base through `A` have slopes `s` and `-1/s`. -/
theorem ends {t : Finset V} (ht : t ∈ through F A) : ∃ w u, w ∈ act x v t ∧ u ∈ act x v t ∧ w ≠ u ∧ 0 < p w / q w ∧ p u / q u = -(p w / q w)⁻¹ ∧
    q w ≠ 0 ∧ q u ≠ 0 := by
  obtain ⟨a, b, ab, e⟩ := N.two_act ht
  have ha : a ∈ act x v t := by rw [e]; simp
  have hb : b ∈ act x v t := by rw [e]; simp
  have tF := (mem_through.1 ht).1
  have o := FourPairs.base_orth (N.base t tF).1 (mem_act.1 ha).1 (mem_act.1 hb).1 ab
  have pa := K.act (mem_act.1 ha).2
  have pb := K.act (mem_act.1 hb).2
  rw [K.inner, K.low (N.inner_orth (N.act_inner ht ha)).1, zero_mul, add_zero] at o
  have qa : q a ≠ 0 := fun e => by rw [e, zero_mul, add_zero] at o; exact mul_ne_zero pa pb o
  have qb : q b ≠ 0 := fun e => by rw [e, mul_zero, add_zero] at o; exact mul_ne_zero pa pb o
  have k : p a / q a * (p b / q b) = -1 := by field_simp; linarith
  have k1 : p b / q b = -(p a / q a)⁻¹ := by
    have : p a / q a ≠ 0 := div_ne_zero pa qa
    field_simp at k ⊢; linarith
  have k2 : p a / q a = -(p b / q b)⁻¹ := by
    have : p b / q b ≠ 0 := div_ne_zero pb qb
    field_simp at k ⊢; linarith
  rcases lt_or_gt_of_ne (div_ne_zero pa qa) with s | s
  · exact ⟨b, a, hb, ha, ab.symm, by rw [k1]; exact neg_pos.2 (inv_lt_zero.2 s), k2, qb, qa⟩
  · exact ⟨a, b, ha, hb, ab, s, k1, qa, qb⟩

/-- **Both directions along the mate line are supplied by bases that miss `A`, and the one in the semicircle by a base that misses `B` too.** -/
theorem supply {t : Finset V} (ht : t ∈ through F A) (hn : t ∉ exceptional x v F (Blocker x v (Rt x) F)) {g m : V} (hg : g ∈ act x v t) (hm : m ∈ act x v t)
    (gm : g ≠ m) : ∃ C ∈ F.filter (fun s => A ∉ s ∧ B ∉ s), ∃ y ∈ C, 0 < q y * h y ∧ p y / q y = p g / q g := by
  obtain ⟨tF, At⟩ := mem_through.1 ht
  have o := FourPairs.base_orth (N.base t tF).1 (mem_act.1 hg).1 (mem_act.1 hm).1 gm
  have pg := K.act (mem_act.1 hg).2
  have pm := K.act (mem_act.1 hm).2
  rw [K.inner, K.low (N.inner_orth (N.act_inner ht hg)).1, zero_mul, add_zero] at o
  have qg : q g ≠ 0 := fun e => by rw [e, zero_mul, add_zero] at o; exact mul_ne_zero pg pm o
  have qm : q m ≠ 0 := fun e => by rw [e, mul_zero, add_zero] at o; exact mul_ne_zero pg pm o
  have key : ∀ up, ∃ y, Blocker x v (Rt x) F t m y ∧ Side x v A up y ∧ q y ≠ 0 ∧ p y / q y = p g / q g := fun up => by
    obtain ⟨y, b, s⟩ := both_sides (N.through_pairs ht) hn (mem_act.1 hm).1 (mem_act.1 hm).2 At N.hor up
    have o' : ⟪x m, x y⟫_ℝ = 0 := b.2.1
    rw [K.inner, K.low (N.inner_orth (N.act_inner ht hm)).1, zero_mul, add_zero] at o'
    have py := K.act b.1
    have qy : q y ≠ 0 := fun e => by rw [e, mul_zero, add_zero] at o'; exact mul_ne_zero pm py o'
    refine ⟨y, b, s, qy, ?_⟩
    rw [div_eq_div_iff qy qg]
    apply mul_left_cancel₀ (mul_ne_zero pm qm)
    linear_combination (q m * q g) * o' - (q m * q y) * o
  -- the right side
  have pick : ∃ y, Blocker x v (Rt x) F t m y ∧ 0 < q y * h y ∧ p y / q y = p g / q g := by
    have c0 : h A * p v * (p g / q g) ≠ 0 := mul_ne_zero (mul_ne_zero K.hA K.pv) (div_ne_zero pg qg)
    have ex : ∀ y, q y ≠ 0 → p y / q y = p g / q g → ⟪x A, x y⟫_ℝ * ⟪x v, x y⟫_ℝ = (h A * p v * (p g / q g)) * (q y * h y) := fun y qy e => by
      have : p y = p g / q g * q y := by rw [← e]; field_simp
      rw [K.inner, K.inner, K.pA, K.qA, K.qv, K.hv, this]; ring
    rcases lt_or_gt_of_ne c0 with c | c
    · obtain ⟨y, b, s, qy, e⟩ := key false
      simp only [Side, Bool.false_eq_true, ite_false] at s
      rw [ex y qy e] at s
      exact ⟨y, b, pos_of_mul_neg_right s c.le, e⟩
    · obtain ⟨y, b, s, qy, e⟩ := key true
      simp only [Side, ite_true] at s
      rw [ex y qy e] at s
      exact ⟨y, b, (mul_pos_iff_of_pos_left c).1 s, e⟩
  obtain ⟨y, ⟨ay, -, C, CF, d, yC⟩, s, e⟩ := pick
  refine ⟨C, Finset.mem_filter.2 ⟨CF, Finset.disjoint_left.1 d At, fun BC => ?_⟩, y, yC, s, e⟩
  have yB : y ≠ B := fun e => ay (by rw [e, K.inner, K.pB, K.qv, K.hv]; ring)
  exact K.not_B (FourPairs.base_orth (N.base C CF).1 yC BC yB) s
end

/-- **Section 3, in general.**  Nine bases that miss `v` and forbid it; `A ≠ B` two rays at right angles to `v` (`B` need not occur in the list).  If `T` is a
nonempty set of bases through `A`, none of them exceptional, then more than `|T|` bases of the list contain neither `A` nor `B`. -/
theorem group_bound (N : Nine x v F A) (hB : ⟪x v, x B⟫_ℝ = 0) (hAB : A ≠ B) {T : Finset (Finset V)} (hT : T ⊆ through F A)
    (hn : ∀ t ∈ T, t ∉ exceptional x v F (Blocker x v (Rt x) F)) (hne : T.Nonempty) : T.card + 1 ≤ (F.filter fun s => A ∉ s ∧ B ∉ s).card := by
  obtain ⟨p, q, h, K⟩ := exists_axes N.rays N.hor hB hAB
  have key : ∀ t ∈ T, ∃ (s : ℝ) (C D : Finset V), 0 < s ∧ (∃ w ∈ act x v t, p w / q w = s ∧ q w ≠ 0) ∧ (∃ u ∈ act x v t, p u / q u = -s⁻¹ ∧ q u ≠ 0) ∧
      (C ∈ F.filter (fun s => A ∉ s ∧ B ∉ s) ∧ ∃ y ∈ C, 0 < q y * h y ∧ p y / q y = s) ∧
      (D ∈ F.filter (fun s => A ∉ s ∧ B ∉ s) ∧ ∃ y ∈ D, 0 < q y * h y ∧ p y / q y = -s⁻¹) := fun t ht => by
    obtain ⟨w, u, hw, hu, wu, s, e, q1, q2⟩ := ends N K (hT ht)
    obtain ⟨C, hC, y, yC, y1, y2⟩ := supply N K (hT ht) (hn t ht) hw hu wu
    obtain ⟨D, hD, z, zD, z1, z2⟩ := supply N K (hT ht) (hn t ht) hu hw wu.symm
    exact ⟨_, C, D, s, ⟨w, hw, rfl, q1⟩, ⟨u, hu, e, q2⟩, ⟨hC, y, yC, y1, y2⟩, hD, z, zD, z1, z2.trans e⟩
  choose! s C D s0 hw hu hC hD using key
  -- different bases have different slopes
  have inj : ∀ t ∈ T, ∀ t' ∈ T, s t = s t' → t = t' := fun t ht t' ht' e => by
    obtain ⟨w, w1, w2, w3⟩ := hw t ht
    obtain ⟨u, u1, u2, u3⟩ := hu t' ht'
    have iw := N.act_inner (hT ht) w1
    have iu := N.act_inner (hT ht') u1
    have t'F := mem_through.1 (hT ht')
    have o : ⟪x w, x u⟫_ℝ = 0 := by
      have p1 : p w = s t * q w := by rw [← w2]; field_simp
      have p2 : p u = -(s t)⁻¹ * q u := by rw [e, ← u2]; field_simp
      have := (s0 t ht).ne'
      rw [K.inner, K.low (N.inner_orth iw).1, p1, p2]; field_simp; ring
    exact N.base_uniq (hT ht) (hT ht') (mem_act.1 w1).1 (mem_of_two N.rays (N.base t' t'F.1).1 (mem_act.1 u1).1 t'F.2 (N.inner_orth iu).2 o (N.inner_orth iw).1)
      (N.inner_orth iw).2
  have apart : ∀ {C : Finset V}, C ∈ F.filter (fun s => A ∉ s ∧ B ∉ s) → ∀ {y z}, y ∈ C → z ∈ C → 0 < q y * h y → 0 < q z * h z → p y / q y ≠ p z / q z →
      p y / q y * (p z / q z) < -1 := fun hC _ _ hy hz y1 z1 n =>
    K.apart (FourPairs.base_orth (N.base _ (Finset.mem_filter.1 hC).1).1 hy hz fun e => n (by rw [e])) y1 z1
  have injC : Set.InjOn C T := fun t ht t' ht' e => by
    obtain ⟨c1, y, y1, y2, y3⟩ := hC t ht
    obtain ⟨-, z, z1, z2, z3⟩ := hC t' ht'
    by_contra n
    have := apart c1 y1 (e ▸ z1) y2 z2 (by rw [y3, z3]; exact fun e => n (inj t ht t' ht' e))
    rw [y3, z3] at this
    have := mul_pos (s0 t ht) (s0 t' ht')
    linarith
  obtain ⟨m, hm, mx⟩ := Finset.exists_max_image T s hne
  have new : D m ∉ T.image C := fun k => by
    obtain ⟨t, ht, e⟩ := Finset.mem_image.1 k
    obtain ⟨c1, y, y1, y2, y3⟩ := hC t ht
    obtain ⟨-, z, z1, z2, z3⟩ := hD m hm
    have p1 := s0 t ht
    have p2 := s0 m hm
    have i2 := inv_pos.2 p2
    have := apart c1 y1 (e ▸ z1) y2 z2 (by rw [y3, z3]; intro k; linarith)
    rw [y3, z3] at this
    have le : s t * (s m)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ p2, one_mul]; exact mx t ht
    linarith
  rw [← Finset.card_image_of_injOn injC, ← Finset.card_insert_of_notMem new]
  refine Finset.card_le_card fun s hs => ?_
  rcases Finset.mem_insert.1 hs with rfl | hs
  · exact (hD m hm).1
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    exact (hC t ht).1

end SixPairs
