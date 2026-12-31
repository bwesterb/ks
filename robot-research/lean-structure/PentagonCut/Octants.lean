import PentagonCut.StatementPair
import PentagonCut.Eleven
import CapCircles.Cover

/-!
# The octant argument for forced ones (055c, inequality (2))

`octants`: for a ray `v` and any list `F` of bases, at least three bases of `F` neither contain `v` nor meet a ray at a right angle to `v`, if two
different rays are 1 in every colouring of `F`; at least four, if `v` is one of the two.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {v : V}

/-- Coordinates with `v` on the first axis and no other ray in one of the two other coordinate planes. -/
structure Coords (x : V → E) (v : V) (A B C : V → ℝ) (N : ℝ) : Prop where
  pos : 0 < N
  ip : ∀ a b, N * ⟪x a, x b⟫_ℝ = N * (A a * A b) + B a * B b + C a * C b
  first : A v ≠ 0
  second : B v = 0
  third : C v = 0
  gen : ∀ a, a ≠ v → B a ≠ 0 ∧ C a ≠ 0

/-- The sign of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

/-- The rays in the closed octants `k` and `-k`, without the axis `v`. -/
def Sel (v : V) (A B C : V → ℝ) (k : Bool × Bool) : Set V :=
  {a | a ≠ v ∧ 0 ≤ sgn k.1 * (A a * B a) ∧ 0 ≤ sgn k.2 * (A a * C a) ∧ 0 < sgn k.1 * sgn k.2 * (B a * C a)}

namespace Coords
variable {A B C : V → ℝ} {N : ℝ} (H : Coords x v A B C N)
include H

theorem orth {a b : V} (h : ⟪x a, x b⟫_ℝ = 0) : N * (A a * A b) + B a * B b + C a * C b = 0 := by rw [← H.ip, h, mul_zero]

theorem perp_iff (a : V) : ⟪x v, x a⟫_ℝ = 0 ↔ A a = 0 := by
  have h := H.ip v a
  rw [H.second, H.third, zero_mul, zero_mul, add_zero, add_zero] at h
  have := H.pos.ne'
  have := H.first
  constructor
  · intro h0; rw [h0, mul_zero] at h
    have := mul_eq_zero.1 h.symm
    simp_all
  · intro h0; rw [h0, mul_zero, mul_zero] at h; simp_all

/-- No right angle in a selection. -/
theorem indep (k : Bool × Bool) : NoRightAngle x (Sel v A B C k) := by
  intro a ⟨ha, a1, a2, a3⟩ b ⟨hb, b1, b2, b3⟩ _ h
  have e := H.orth h
  have p1 : 0 ≤ (A a * A b) * (B a * B b) := by
    have := mul_nonneg a1 b1
    have e' : sgn k.1 * (A a * B a) * (sgn k.1 * (A b * B b)) = (sgn k.1 * sgn k.1) * ((A a * A b) * (B a * B b)) := by ring
    rwa [e', sgn_sq, one_mul] at this
  have p2 : 0 < (B a * B b) * (C a * C b) := by
    have := mul_pos a3 b3
    have e' : sgn k.1 * sgn k.2 * (B a * C a) * (sgn k.1 * sgn k.2 * (B b * C b)) =
      (sgn k.1 * sgn k.1) * (sgn k.2 * sgn k.2) * ((B a * B b) * (C a * C b)) := by ring
    rwa [e', sgn_sq, sgn_sq, one_mul, one_mul] at this
  have p3 := mul_nonneg H.pos.le p1
  have : (B a * B b) * (N * (A a * A b) + B a * B b + C a * C b) = N * ((A a * A b) * (B a * B b)) + (B a * B b) ^ 2 + (B a * B b) * (C a * C b) := by
    ring
  rw [e, mul_zero] at this
  have := sq_nonneg (B a * B b)
  linarith

theorem bc_ne {a : V} (ha : a ≠ v) (k : Bool × Bool) : sgn k.1 * sgn k.2 * (B a * C a) ≠ 0 := by
  have h1 : ∀ b, sgn b ≠ 0 := fun b h => by have := sgn_sq b; rw [h] at this; norm_num at this
  exact mul_ne_zero (mul_ne_zero (h1 _) (h1 _)) (mul_ne_zero (H.gen a ha).1 (H.gen a ha).2)

/-- Two rays at a right angle to `v` and to each other: one of them is selected. -/
theorem level {p q : V} (hp : p ≠ v) (hq : q ≠ v) (Ap : A p = 0) (Aq : A q = 0) (h : ⟪x p, x q⟫_ℝ = 0) (k : Bool × Bool) :
    p ∈ Sel v A B C k ∨ q ∈ Sel v A B C k := by
  have e := H.orth h
  rw [Ap, zero_mul, mul_zero, zero_add] at e
  have key : (sgn k.1 * sgn k.2 * (B p * C p)) * (sgn k.1 * sgn k.2 * (B q * C q)) < 0 := by
    have e' : (sgn k.1 * sgn k.2 * (B p * C p)) * (sgn k.1 * sgn k.2 * (B q * C q)) =
      (sgn k.1 * sgn k.1) * (sgn k.2 * sgn k.2) * ((B p * B q) * (C p * C q)) := by ring
    rw [e', sgn_sq, sgn_sq, show C p * C q = -(B p * B q) by linarith]
    have := mul_self_pos.2 (mul_ne_zero (H.gen p hp).1 (H.gen q hq).1)
    linarith
  rcases mul_neg_iff.1 key with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact Or.inl ⟨hp, by rw [Ap]; simp, by rw [Ap]; simp, h1⟩
  · exact Or.inr ⟨hq, by rw [Aq]; simp, by rw [Aq]; simp, h1⟩

/-- A base with exactly one ray `h` at a right angle to `v`: one of its rays is selected. -/
theorem tilted {h p q : V} (hh : h ≠ v) (hp : p ≠ v) (hq : q ≠ v) (Ah : A h = 0) (o1 : ⟪x h, x p⟫_ℝ = 0) (o2 : ⟪x h, x q⟫_ℝ = 0)
    (o3 : ⟪x p, x q⟫_ℝ = 0) (k : Bool × Bool) : h ∈ Sel v A B C k ∨ p ∈ Sel v A B C k ∨ q ∈ Sel v A B C k := by
  rcases lt_or_gt_of_ne (H.bc_ne hh k) with neg | pos
  swap
  · exact Or.inl ⟨hh, by rw [Ah]; simp, by rw [Ah]; simp, pos⟩
  right
  have flip : ∀ {r : V}, r ≠ v → ⟪x h, x r⟫_ℝ = 0 → 0 < sgn k.1 * sgn k.2 * (B r * C r) := fun {r} hr o => by
    have e := H.orth o
    rw [Ah, zero_mul, mul_zero, zero_add] at e
    have key : (sgn k.1 * sgn k.2 * (B h * C h)) * (sgn k.1 * sgn k.2 * (B r * C r)) < 0 := by
      have e' : (sgn k.1 * sgn k.2 * (B h * C h)) * (sgn k.1 * sgn k.2 * (B r * C r)) =
        (sgn k.1 * sgn k.1) * (sgn k.2 * sgn k.2) * ((B h * B r) * (C h * C r)) := by ring
      rw [e', sgn_sq, sgn_sq, show C h * C r = -(B h * B r) by linarith]
      have := mul_self_pos.2 (mul_ne_zero (H.gen h hh).1 (H.gen r hr).1)
      linarith
    exact (pos_iff_of_neg_left' key neg)
  have p1 := flip hp o1
  have q1 := flip hq o2
  -- the two first products have opposite signs
  have e := H.orth o3
  have s1 := sgn_sq k.1
  have s2 := sgn_sq k.2
  have m := mul_pos p1 q1
  have e1 : sgn k.1 * sgn k.2 * (B p * C p) * (sgn k.1 * sgn k.2 * (B q * C q)) = (sgn k.1 * sgn k.1) * (sgn k.2 * sgn k.2) * ((B p * B q) * (C p * C q)) := by
    ring
  rw [e1, s1, s2, one_mul, one_mul] at m
  have key : (sgn k.1 * (A p * B p)) * (sgn k.1 * (A q * B q)) < 0 := by
    have e2 : (sgn k.1 * (A p * B p)) * (sgn k.1 * (A q * B q)) = (sgn k.1 * sgn k.1) * ((A p * A q) * (B p * B q)) := by ring
    rw [e2, s1, one_mul]
    have e3 : N * ((A p * A q) * (B p * B q)) = -(B p * B q) ^ 2 - (B p * B q) * (C p * C q) := by
      have : N * (A p * A q) = -(B p * B q) - C p * C q := by linarith
      calc _ = N * (A p * A q) * (B p * B q) := by ring
        _ = _ := by rw [this]; ring
    have := sq_nonneg (B p * B q)
    by_contra hcon
    have := mul_nonneg H.pos.le (not_lt.1 hcon)
    linarith
  -- the second product has the sign of the first one
  have up : ∀ r, 0 < sgn k.1 * sgn k.2 * (B r * C r) → 0 < sgn k.1 * (A r * B r) → 0 ≤ sgn k.2 * (A r * C r) := fun r h1 h2 => by
    have h3 := mul_pos h1 h2
    have e4 : sgn k.1 * sgn k.2 * (B r * C r) * (sgn k.1 * (A r * B r)) = (sgn k.1 * sgn k.1) * (B r ^ 2 * (sgn k.2 * (A r * C r))) := by ring
    rw [e4, s1, one_mul] at h3
    exact (pos_of_mul_pos_right h3 (sq_nonneg _)).le
  rcases mul_neg_iff.1 key with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact Or.inl ⟨hp, h1.le, up p p1 h1, p1⟩
  · exact Or.inr ⟨hq, h1.le, up q q1 h1, q1⟩
where
  pos_iff_of_neg_left' {a b : ℝ} (h : a * b < 0) (ha : a < 0) : 0 < b := by
    by_contra hb
    exact absurd (mul_nonneg_of_nonpos_of_nonpos ha.le (not_lt.1 hb)) (not_le.2 h)

/-- A ray that is not at a right angle to `v` is in one selection only. -/
theorem one_class {a : V} (hA : A a ≠ 0) {k l : Bool × Bool} (h1 : a ∈ Sel v A B C k) (h2 : a ∈ Sel v A B C l) : k = l := by
  have u : ∀ (s t : Bool) (r : ℝ), r ≠ 0 → 0 ≤ sgn s * r → 0 ≤ sgn t * r → s = t := by
    intro s t r hr hs ht
    cases s <;> cases t <;> simp only [sgn, ite_true, ite_false, Bool.false_eq_true] at hs ht ⊢ <;> exact (hr (by linarith)).elim
  obtain ⟨hne, a1, a2, -⟩ := h1
  obtain ⟨-, b1, b2, -⟩ := h2
  exact Prod.ext (u _ _ _ (mul_ne_zero hA (H.gen a hne).1) a1 b1) (u _ _ _ (mul_ne_zero hA (H.gen a hne).2) a2 b2)

theorem some_class {a : V} (ha : a ≠ v) (hA : A a ≠ 0) : ∃ k, a ∈ Sel v A B C k := by
  have u : ∀ r : ℝ, r ≠ 0 → ∃ s, 0 < sgn s * r := fun r hr => by
    rcases lt_or_gt_of_ne hr with h | h
    · exact ⟨false, by simp [sgn]; exact h⟩
    · exact ⟨true, by simp [sgn]; exact h⟩
  obtain ⟨s, hs⟩ := u _ (mul_ne_zero hA (H.gen a ha).1)
  obtain ⟨t, ht⟩ := u _ (mul_ne_zero hA (H.gen a ha).2)
  refine ⟨(s, t), ha, hs.le, ht.le, ?_⟩
  have := mul_pos hs ht
  have e : sgn s * (A a * B a) * (sgn t * (A a * C a)) = A a ^ 2 * (sgn s * sgn t * (B a * C a)) := by ring
  rw [e] at this
  exact pos_of_mul_pos_right this (sq_nonneg _)

open Classical in
/-- **The octant argument**: the number of selections that miss a base of `F` is at most the number of bases of `F` that avoid `v` and all rays at a
right angle to `v`. -/
theorem failing (hF : ∀ t ∈ F, IsBase x t) :
    (Finset.univ.filter fun k => ¬∀ t ∈ F, ∃ a ∈ t, a ∈ Sel v A B C k).card ≤ {t ∈ F | v ∉ t ∧ ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0}.card := by
  have ex : ∀ k ∈ Finset.univ.filter (fun k => ¬∀ t ∈ F, ∃ a ∈ t, a ∈ Sel v A B C k),
      ∃ t ∈ F, (v ∉ t ∧ ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0) ∧ ∀ a ∈ t, a ∉ Sel v A B C k := by
    intro k hk
    have hk := (Finset.mem_filter.1 hk).2
    push Not at hk
    obtain ⟨t, ht, hn⟩ := hk
    have hv : v ∉ t := fun hv => by
      obtain ⟨p, q, h1, h2, h3, rfl⟩ := tri_mem (hF t ht) hv
      rcases H.level h1.ne.symm h2.ne.symm ((H.perp_iff p).1 h1.2) ((H.perp_iff q).1 h2.2) h3.2 k with h | h
      · exact hn p (by simp) h
      · exact hn q (by simp) h
    refine ⟨t, ht, ⟨hv, fun h hh h0 => ?_⟩, hn⟩
    obtain ⟨p, q, h1, h2, h3, rfl⟩ := tri_mem (hF t ht) hh
    have n : ∀ r ∈ ({h, p, q} : Finset V), r ≠ v := fun r hr e => hv (e ▸ hr)
    rcases H.tilted (n h (by simp)) (n p (by simp)) (n q (by simp)) ((H.perp_iff h).1 h0) h1.2 h2.2 h3.2 k with h | h | h
    · exact hn _ (by simp) h
    · exact hn _ (by simp) h
    · exact hn _ (by simp) h
  choose! T hT hT' hT'' using ex
  refine Finset.card_le_card_of_injOn T (fun k hk => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hT k hk, hT' k hk⟩)) fun k hk l hl e => ?_
  by_contra hne
  -- three rays of one base in the two other classes
  have hb := hF _ (hT k hk)
  have a0 : ∀ a ∈ T k, A a ≠ 0 := fun a ha h => (hT' k hk).2 a ha ((H.perp_iff a).2 h)
  have av : ∀ a ∈ T k, a ≠ v := fun a ha h => (hT' k hk).1 (h ▸ ha)
  have cl : ∀ a ∈ T k, ∃ m, a ∈ Sel v A B C m := fun a ha => H.some_class (av a ha) (a0 a ha)
  choose! f hf using cl
  have inj : Set.InjOn f (T k : Set V) := fun a ha b hb' h => by
    by_contra hab
    have h1 := hf a ha
    rw [h] at h1
    exact H.indep _ a h1 b (hf b hb') hab (hb.isClique ha hb' hab).2
  have hc := Finset.card_le_card_of_injOn (t := (Finset.univ.erase k).erase l) f (fun a ha => by
    have h1 : f a ≠ k := fun h => hT'' k hk a ha (h ▸ hf a ha)
    have h2 : f a ≠ l := fun h => hT'' l hl a (e ▸ ha) (h ▸ hf a ha)
    simp [h1, h2]) inj
  rw [hb.card_eq, Finset.card_erase_of_mem (by simp [Ne.symm hne]), Finset.card_erase_of_mem (by simp), Finset.card_univ] at hc
  norm_num at hc

end Coords

/-! ### Generic axes -/

/-- Coordinates exist; and two given rays at a right angle to `v` can be placed in different pairs of opposite quadrants. -/
theorem exists_coords [Fintype V] (hx : IsRays x) (v : V) (a b : V) :
    ∃ A B C N, Coords x v A B C N ∧ (a ≠ v → b ≠ v → a ≠ b → A a = 0 → A b = 0 → (B a * C a) * (B b * C b) < 0) := by
  classical
  obtain ⟨e, he⟩ := CapCircles.exists_frame (hx.ne_zero v)
  let X := fun r => ⟪x r, e 0⟫_ℝ
  let Y := fun r => ⟪x r, e 1⟫_ℝ
  let Z := fun r => ⟪x r, e 2⟫_ℝ
  have ip : ∀ r s, ⟪x r, x s⟫_ℝ = X r * X s + Y r * Y s + Z r * Z s := fun r s => by
    rw [← e.sum_inner_mul_inner (x r) (x s), Fin.sum_univ_three]
    simp only [X, Y, Z, real_inner_comm (x s)]
  have o : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j h => e.orthonormal.2 h
  have nv : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero v)
  have xv : x v = ‖x v‖ • e 0 := by rw [he, smul_smul, mul_inv_cancel₀ nv, one_smul]
  have Xv : X v ≠ 0 := by
    change ⟪x v, e 0⟫_ℝ ≠ 0
    rw [xv, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1]
    simpa using hx.ne_zero v
  have Yv : Y v = 0 := by change ⟪x v, e 1⟫_ℝ = 0; rw [xv, real_inner_smul_left, o 0 1 (by decide), mul_zero]
  have Zv : Z v = 0 := by change ⟪x v, e 2⟫_ℝ = 0; rw [xv, real_inner_smul_left, o 0 2 (by decide), mul_zero]
  -- no other ray has both coordinates zero
  have off : ∀ r, r ≠ v → Y r ≠ 0 ∨ Z r ≠ 0 := fun r hr => by
    by_contra hcon
    push Not at hcon
    refine hx.not_parallel v r hr.symm (X r / X v) ?_
    refine ext_inner_right ℝ fun w => ?_
    rw [real_inner_smul_left, ← e.sum_inner_mul_inner (x r) w, ← e.sum_inner_mul_inner (x v) w, Fin.sum_univ_three, Fin.sum_univ_three]
    change X r * _ + Y r * _ + Z r * _ = X r / X v * (X v * _ + Y v * _ + Z v * _)
    rw [hcon.1, hcon.2, Yv, Zv]
    field_simp
    ring
  -- two independent directions in the plane, at an angle of at most ninety degrees
  obtain ⟨p, q, p', q', det, acute, good⟩ : ∃ p q p' q' : ℝ, p * q' - q * p' ≠ 0 ∧ 0 ≤ p * p' + q * q' ∧
      (a ≠ v → b ≠ v → a ≠ b → X a = 0 → X b = 0 → (p = Y a ∧ q = Z a) ∧ ∃ s : ℝ, s * s = 1 ∧ p' = s * Y b ∧ q' = s * Z b) := by
    by_cases h : a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ X a = 0 ∧ X b = 0
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have det : Y a * Z b - Z a * Y b ≠ 0 := fun h0 => by
        rcases off a h1 with h | h
        · refine hx.not_parallel a b h3 (Y b / Y a) (ext_inner_right ℝ fun w => ?_)
          rw [real_inner_smul_left, ← e.sum_inner_mul_inner (x b) w, ← e.sum_inner_mul_inner (x a) w, Fin.sum_univ_three, Fin.sum_univ_three]
          change X b * _ + Y b * _ + Z b * _ = Y b / Y a * (X a * _ + Y a * _ + Z a * _)
          rw [h4, h5, show Z b = Y b / Y a * Z a by field_simp; linarith]
          field_simp
          ring
        · refine hx.not_parallel a b h3 (Z b / Z a) (ext_inner_right ℝ fun w => ?_)
          rw [real_inner_smul_left, ← e.sum_inner_mul_inner (x b) w, ← e.sum_inner_mul_inner (x a) w, Fin.sum_univ_three, Fin.sum_univ_three]
          change X b * _ + Y b * _ + Z b * _ = Z b / Z a * (X a * _ + Y a * _ + Z a * _)
          rw [h4, h5, show Y b = Z b / Z a * Y a by field_simp; linarith]
          field_simp
          ring
      rcases le_total 0 (Y a * Y b + Z a * Z b) with h0 | h0
      · exact ⟨Y a, Z a, Y b, Z b, det, h0, fun _ _ _ _ _ => ⟨⟨rfl, rfl⟩, 1, by norm_num, by ring, by ring⟩⟩
      · exact ⟨Y a, Z a, -Y b, -Z b, fun h => det (by linarith), by linarith, fun _ _ _ _ _ => ⟨⟨rfl, rfl⟩, -1, by norm_num, by ring, by ring⟩⟩
    · exact ⟨1, 0, 0, 1, by norm_num, by norm_num, fun h1 h2 h3 h4 h5 => absurd ⟨h1, h2, h3, h4, h5⟩ h⟩
  -- a parameter without coincidences
  let bad : Finset ℝ := Finset.univ.image (fun r => -(p * Y r + q * Z r) / (p' * Y r + q' * Z r)) ∪
    Finset.univ.image (fun r => -(-q * Y r + p * Z r) / (-q' * Y r + p' * Z r))
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 < m ∧ m ∉ bad := by
    obtain ⟨m, h1, h2⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset bad
    exact ⟨m, h1, h2⟩
  have lin : ∀ r, r ≠ v → ∀ g h : ℝ, (g = 0 → h ≠ 0) → m ≠ -g / h → g + m * h ≠ 0 := fun r _ g h h1 h2 h3 => by
    by_cases h0 : h = 0
    · rw [h0, mul_zero, add_zero] at h3; exact h1 h3 h0
    · exact h2 (by field_simp; linarith)
  have pq : 0 < (p + m * p') ^ 2 + (q + m * q') ^ 2 := by
    have h1 : 0 < p ^ 2 + q ^ 2 := by
      by_contra h
      have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      exact det (by rw [hp, hq]; ring)
    have h2 := mul_nonneg m0.le acute
    nlinarith [sq_nonneg (m * p'), sq_nonneg (m * q')]
  refine ⟨X, fun r => (p + m * p') * Y r + (q + m * q') * Z r, fun r => -(q + m * q') * Y r + (p + m * p') * Z r, (p + m * p') ^ 2 + (q + m * q') ^ 2,
    ⟨pq, fun r s => by rw [ip]; ring, Xv, by simp [Yv, Zv], by simp [Yv, Zv], fun r hr => ?_⟩, fun h1 h2 h3 h4 h5 => ?_⟩
  · -- the determinant excludes that both coefficients vanish
    have k1 : p * Y r + q * Z r = 0 → p' * Y r + q' * Z r ≠ 0 := fun u w => by
      rcases off r hr with h | h
      · exact det ((mul_eq_zero.1 (show (p * q' - q * p') * Y r = 0 by linear_combination q' * u - q * w)).resolve_right h)
      · exact det ((mul_eq_zero.1 (show (p * q' - q * p') * Z r = 0 by linear_combination p * w - p' * u)).resolve_right h)
    have k2 : -q * Y r + p * Z r = 0 → -q' * Y r + p' * Z r ≠ 0 := fun u w => by
      rcases off r hr with h | h
      · exact det ((mul_eq_zero.1 (show (p * q' - q * p') * Y r = 0 by linear_combination p' * u - p * w)).resolve_right h)
      · exact det ((mul_eq_zero.1 (show (p * q' - q * p') * Z r = 0 by linear_combination q' * u - q * w)).resolve_right h)
    constructor
    · have := lin r hr _ _ k1 fun h => hm (Finset.mem_union_left _ (Finset.mem_image.2 ⟨r, Finset.mem_univ _, h.symm⟩))
      intro h; exact this (by linarith)
    · have := lin r hr _ _ k2 fun h => hm (Finset.mem_union_right _ (Finset.mem_image.2 ⟨r, Finset.mem_univ _, h.symm⟩))
      intro h; exact this (by linarith)
  · obtain ⟨⟨rfl, rfl⟩, s, hs, rfl, rfl⟩ := good h1 h2 h3 h4 h5
    set D := Y a * Z b - Z a * Y b with hD
    have hD0 : D ≠ 0 := fun h => det (by linear_combination s * h)
    have na : 0 < Y a ^ 2 + Z a ^ 2 := by
      rcases off a h1 with h | h <;> positivity
    have nb : 0 < Y b ^ 2 + Z b ^ 2 := by
      rcases off b h2 with h | h <;> positivity
    have sD : 0 < s * s * D ^ 2 := by rw [hs, one_mul]; positivity
    have g1 : 0 < Y a ^ 2 + Z a ^ 2 + m * (Y a * (s * Y b) + Z a * (s * Z b)) := by have := mul_nonneg m0.le acute; linarith
    have g2 : 0 < Y a * (s * Y b) + Z a * (s * Z b) + m * (Y b ^ 2 + Z b ^ 2) := by have := mul_pos m0 nb; linarith
    have e : ((Y a + m * (s * Y b)) * Y a + (Z a + m * (s * Z b)) * Z a) * (-(Z a + m * (s * Z b)) * Y a + (Y a + m * (s * Y b)) * Z a) *
        (((Y a + m * (s * Y b)) * Y b + (Z a + m * (s * Z b)) * Z b) * (-(Z a + m * (s * Z b)) * Y b + (Y a + m * (s * Y b)) * Z b)) =
        -(m * (Y a ^ 2 + Z a ^ 2 + m * (Y a * (s * Y b) + Z a * (s * Z b))) * ((Y a * (s * Y b) + Z a * (s * Z b)) + m * (s * s) * (Y b ^ 2 + Z b ^ 2)) * D ^ 2) := by
      rw [hD]; ring
    rw [e, hs, mul_one]
    have := mul_pos (mul_pos (mul_pos m0 g1) g2) (pow_pos (abs_pos.2 hD0) 2)
    rw [sq_abs] at this
    linarith

open Classical in
/-- **055c, inequality (2)**, for any list of bases: two different rays `a`, `b` that are 1 in every colouring of `F`.  For every ray `v` at least three
bases of `F` avoid `v` and all rays at a right angle to `v`; at least four if `v` is `a` or `b`. -/
theorem octants [Fintype V] (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {a b : V} (hab : a ≠ b) (ha : ForcedAt x F a) (hb : ForcedAt x F b) (v : V) :
    3 ≤ {t ∈ F | v ∉ t ∧ ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0}.card ∧ (v = a ∨ v = b → 4 ≤ {t ∈ F | v ∉ t ∧ ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0}.card) := by
  obtain ⟨A, B, C, N, H, sep⟩ := exists_coords hx v a b
  have hf : (Finset.univ.filter fun k => ¬∀ t ∈ F, ∃ a ∈ t, a ∈ Sel v A B C k).card ≤ {t ∈ F | v ∉ t ∧ ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0}.card := by
    convert H.failing hF
  set W : Finset (Bool × Bool) := Finset.univ.filter fun k => ∀ t ∈ F, ∃ a ∈ t, a ∈ Sel v A B C k with hW
  have sum : W.card + (Finset.univ.filter fun k => ¬∀ t ∈ F, ∃ a ∈ t, a ∈ Sel v A B C k).card = 4 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Bool × Bool))) (fun k => ∀ t ∈ F, ∃ a ∈ t, a ∈ Sel v A B C k)
    rw [Finset.card_univ, show Fintype.card (Bool × Bool) = 4 from rfl] at this
    rw [hW]; convert this
  have mem : ∀ k ∈ W, a ∈ Sel v A B C k ∧ b ∈ Sel v A B C k := fun k hk =>
    ⟨ha _ ⟨H.indep k, (Finset.mem_filter.1 hk).2⟩, hb _ ⟨H.indep k, (Finset.mem_filter.1 hk).2⟩⟩
  have none : v = a ∨ v = b → W.card = 0 := fun h => by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rcases h with rfl | rfl
    · exact (mem k hk).1.1 rfl
    · exact (mem k hk).2.1 rfl
  have one : W.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk l hl
    by_cases h1 : A a = 0
    · by_cases h2 : A b = 0
      · have := sep (mem k hk).1.1 (mem k hk).2.1 hab h1 h2
        have h3 := mul_pos (mem k hk).1.2.2.2 (mem k hk).2.2.2.2
        have e : sgn k.1 * sgn k.2 * (B a * C a) * (sgn k.1 * sgn k.2 * (B b * C b)) =
          (sgn k.1 * sgn k.1) * (sgn k.2 * sgn k.2) * ((B a * C a) * (B b * C b)) := by ring
        rw [e, sgn_sq, sgn_sq, one_mul, one_mul] at h3
        exact absurd h3 (not_lt.2 this.le)
      · exact H.one_class h2 (mem k hk).2 (mem l hl).2
    · exact H.one_class h1 (mem k hk).1 (mem l hl).1
  exact ⟨by omega, fun h => by have := none h; omega⟩

/-- Inequality (2) in the form of the text. -/
theorem room [Fintype V] (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {a b : V} (hab : a ≠ b) (ha : ForcedAt x F a) (hb : ForcedAt x F b) (v : V) :
    mult F v + near x F v + 3 ≤ F.card ∧ (v = a ∨ v = b → mult F v + near x F v + 4 ≤ F.card) := by
  classical
  have h := octants hx hF hab ha hb v
  have e1 := Finset.card_filter_add_card_filter_not (s := F) (fun t => v ∈ t)
  have e2 := Finset.card_filter_add_card_filter_not (s := {t ∈ F | v ∉ t}) (fun t => ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at e2
  have e3 : {t ∈ F | v ∉ t ∧ ¬∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0} = {t ∈ F | v ∉ t ∧ ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0} := by
    refine Finset.filter_congr fun t _ => ?_
    push Not; rfl
  rw [e3] at e2
  unfold mult near
  exact ⟨by have := h.1; omega, fun h' => by have := h.2 h'; omega⟩

end PentagonCut
