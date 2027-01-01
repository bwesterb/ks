import FourteenContacts.Exception
import FourteenContacts.Real

/-! Section 5: the arrangement in coordinates. -/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace FourteenContacts

variable {V : Type} {x : V → E} {e : Fin 9 → Fin 3 → V} {X Y Z : V} {a b n : E}

/-- The ray `v` has the direction `(c0, c1, c2)` in the frame `a, b, n`. -/
def Co (x : V → E) (a b n : E) (v : V) (c0 c1 c2 : ℝ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ ⟪x v, a⟫_ℝ = r * c0 ∧ ⟪x v, b⟫_ℝ = r * c1 ∧ ⟪x v, n⟫_ℝ = r * c2

theorem Co.swap {v : V} {c0 c1 c2 : ℝ} (h : Co x a b n v c0 c1 c2) : Co x a n b v c0 c2 c1 := by obtain ⟨r, h0, h1, h2, h3⟩ := h; exact ⟨r, h0, h1, h3, h2⟩

theorem Co.scale {v : V} {c0 c1 c2 d0 d1 d2 : ℝ} (h : Co x a b n v c0 c1 c2) {t : ℝ} (t0 : t ≠ 0) (h0 : c0 = t * d0) (h1 : c1 = t * d1) (h2 : c2 = t * d2) : Co x a b n v d0 d1 d2 := by
  obtain ⟨r, r0, k0, k1, k2⟩ := h
  exact ⟨r * t, mul_ne_zero r0 t0, by rw [k0, h0]; ring, by rw [k1, h1]; ring, by rw [k2, h2]; ring⟩

theorem Co.adj (F : IsFrame a b n) {v w : V} {c0 c1 c2 d0 d1 d2 : ℝ} (h : Co x a b n v c0 c1 c2) (k : Co x a b n w d0 d1 d2) (o : ⟪x v, x w⟫_ℝ = 0) : c0 * d0 + c1 * d1 + c2 * d2 = 0 := by
  obtain ⟨r, r0, h0, h1, h2⟩ := h; obtain ⟨s, s0, k0, k1, k2⟩ := k
  rw [F.inner, h0, h1, h2, k0, k1, k2] at o
  exact (mul_eq_zero.1 (show (r * s) * (c0 * d0 + c1 * d1 + c2 * d2) = 0 by linarith)).resolve_left (mul_ne_zero r0 s0)

theorem Co.same (F : IsFrame a b n) (hx : RealRays x) {v w : V} {c0 c1 c2 : ℝ} (h : Co x a b n v c0 c1 c2) (k : Co x a b n w c0 c1 c2) : v = w := by
  obtain ⟨r, r0, h0, h1, h2⟩ := h; obtain ⟨s, s0, k0, k1, k2⟩ := k
  by_contra ne
  exact hx.2 w v (Ne.symm ne) (r / s) (smul_of F _ (by rw [h0, k0]; field_simp) (by rw [h1, k1]; field_simp) (by rw [h2, k2]; field_simp))

theorem frame_swap (F : IsFrame a b n) : IsFrame a n b := ⟨F.1, F.2.2.1, F.2.1, F.2.2.2.2.1, F.2.2.2.1, by rw [real_inner_comm]; exact F.2.2.2.2.2⟩

/-- The frame is the triangle. -/
structure Axes (x : V → E) (X Y Z : V) (a b n : E) : Prop where
  F : IsFrame a b n
  X : ∀ u, ⟪u, a⟫_ℝ = 0 ↔ ⟪x X, u⟫_ℝ = 0
  Y : ∀ u, ⟪u, b⟫_ℝ = 0 ↔ ⟪x Y, u⟫_ℝ = 0
  Z : ∀ u, ⟪u, n⟫_ℝ = 0 ↔ ⟪x Z, u⟫_ℝ = 0

theorem Axes.swap (A : Axes x X Y Z a b n) : Axes x X Z Y a n b := ⟨frame_swap A.F, A.X, A.Z, A.Y⟩

theorem axes (h : RealRays x) (XY : (orthGraph x).Adj X Y) (XZ : (orthGraph x).Adj X Z) (YZ : (orthGraph x).Adj Y Z) : Axes x X Y Z (‖x X‖⁻¹ • x X) (‖x Y‖⁻¹ • x Y) (‖x Z‖⁻¹ • x Z) := by
  have k : ∀ v u, ⟪u, ‖x v‖⁻¹ • x v⟫_ℝ = 0 ↔ ⟪x v, u⟫_ℝ = 0 := fun v u => by
    rw [real_inner_smul_right, real_inner_comm, mul_eq_zero, inv_eq_zero, norm_eq_zero]; exact or_iff_right (h.1 v)
  exact ⟨⟨unit (h.1 _), unit (h.1 _), unit (h.1 _), unit_inner XY.2, unit_inner XZ.2, unit_inner YZ.2⟩, k X, k Y, k Z⟩

theorem three_of {T : Finset V} (hT : (orthGraph x).IsNClique 3 T) {h : V} (hh : h ∈ T) : ∃ p q, T = {h, p, q} ∧ p ∈ T ∧ q ∈ T ∧ (orthGraph x).Adj h p ∧ (orthGraph x).Adj h q ∧ (orthGraph x).Adj p q := by
  have c2 : (T.erase h).card = 2 := by rw [card_erase_of_mem hh, hT.card_eq]
  obtain ⟨p, q, pq, e1⟩ := card_eq_two.1 c2
  have hp : p ∈ T.erase h := by rw [e1]; simp
  have hq : q ∈ T.erase h := by rw [e1]; simp
  rw [mem_erase] at hp hq
  exact ⟨p, q, by rw [← e1, insert_erase hh], hp.2, hq.2, hT.isClique hh hp.2 hp.1.symm, hT.isClique hh hq.2 hq.1.symm, hT.isClique hp.2 hq.2 pq⟩

/-- **A loose base** that uses `X` and neither `Y` nor `Z`. -/
theorem loose_form (hx : RealRays x) (A : Axes x X Y Z a b n) {T : Finset V} (hT : (orthGraph x).IsNClique 3 T) (outX : X ∉ T) (useX : ∃ p ∈ T, (orthGraph x).Adj X p) (noY : ∀ p ∈ T, ¬(orthGraph x).Adj Y p) (noZ : ∀ p ∈ T, ¬(orthGraph x).Adj Z p) :
    ∃ h p q p1 p2 q1 q2, T = {h, p, q} ∧ Oblique p1 p2 q1 q2 ∧ Co x a b n h 0 p2 (-p1) ∧ Co x a b n p 1 p1 p2 ∧ Co x a b n q 1 q1 q2 := by
  obtain ⟨h, hh, Xh⟩ := useX
  obtain ⟨p, q, e1, hp, hq, a1, a2, a3⟩ := three_of hT hh
  have S := SevenAndThree.noSquare hx.1 hx.2
  have h0 : ⟪x h, a⟫_ℝ = 0 := (A.X _).2 Xh.2
  have nX : ∀ {u}, u ∈ T → (orthGraph x).Adj h u → ⟪x u, a⟫_ℝ ≠ 0 := fun {u} hu hu' k => outX (third S hT hh hu hu'.ne Xh.symm (StrongLinks.adj_of hx ((A.X _).1 k)).symm)
  have nY : ∀ {u}, u ∈ T → ⟪x u, b⟫_ℝ ≠ 0 := fun hu k => noY _ hu (StrongLinks.adj_of hx ((A.Y _).1 k))
  have nZ : ∀ {u}, u ∈ T → ⟪x u, n⟫_ℝ ≠ 0 := fun hu k => noZ _ hu (StrongLinks.adj_of hx ((A.Z _).1 k))
  have p0 := nX hp a1; have q0 := nX hq a2; have p1 := nY hp; have q1 := nY hq; have p2 := nZ hp; have q2 := nZ hq; have h1 := nY hh; have h2 := nZ hh
  have o1 := a1.2; have o2 := a2.2; have o3 := a3.2
  rw [A.F.inner, h0] at o1 o2; rw [A.F.inner] at o3
  have ex : ∀ {P0 P1 : ℝ}, P0 ≠ 0 → ∃ r, P1 = P0 * r := fun {P0 P1} h => ⟨P1 / P0, by field_simp⟩
  obtain ⟨r1, e11⟩ := ex (P1 := ⟪x p, b⟫_ℝ) p0; obtain ⟨r2, e12⟩ := ex (P1 := ⟪x p, n⟫_ℝ) p0
  obtain ⟨s1, e21⟩ := ex (P1 := ⟪x q, b⟫_ℝ) q0; obtain ⟨s2, e22⟩ := ex (P1 := ⟪x q, n⟫_ℝ) q0
  have r10 : r1 ≠ 0 := fun k => p1 (by rw [e11, k, mul_zero])
  have r20 : r2 ≠ 0 := fun k => p2 (by rw [e12, k, mul_zero])
  have s20 : s2 ≠ 0 := fun k => q2 (by rw [e22, k, mul_zero])
  rw [e11, e12] at o1 o3; rw [e21, e22] at o2 o3
  have k1 : ⟪x h, b⟫_ℝ * r1 + ⟪x h, n⟫_ℝ * r2 = 0 := mul_left_cancel₀ p0 (by linarith)
  have k2 : ⟪x h, b⟫_ℝ * s1 + ⟪x h, n⟫_ℝ * s2 = 0 := mul_left_cancel₀ q0 (by linarith)
  have k3 : 1 + r1 * s1 + r2 * s2 = 0 := mul_left_cancel₀ (mul_ne_zero p0 q0) (by linarith)
  have flat : r1 * s2 = s1 * r2 := mul_left_cancel₀ h2 (by linear_combination r1 * k2 - s1 * k1)
  have pos : 0 < (r1 * s1) * (r2 * s2) := by
    have : (r1 * s1) * (r2 * s2) = (r1 * s2) ^ 2 := by linear_combination -(r1 * s2) * flat
    rw [this]; have := mul_ne_zero r10 s20; positivity
  have neg : r1 * s1 < 0 ∧ r2 * s2 < 0 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos pos with k | k
    · linarith [k.1, k.2]
    · exact k
  refine ⟨h, p, q, r1, r2, s1, s2, e1, ⟨neg.1, neg.2, by linarith, flat⟩, ⟨-⟪x h, n⟫_ℝ / r1, div_ne_zero (neg_ne_zero.2 h2) r10, by rw [h0]; ring, ?_, by field_simp⟩, ⟨_, p0, by ring, e11, e12⟩, ⟨_, q0, by ring, e21, e22⟩⟩
  field_simp; linarith

/-- **A base through `Y`** in the coordinates `X, Z`. -/
theorem twofold_form (hx : RealRays x) (A : Axes x X Y Z a b n) {T : Finset V} (hT : (orthGraph x).IsNClique 3 T) (inY : Y ∈ T) (outX : X ∉ T) (outZ : Z ∉ T) (XY : (orthGraph x).Adj X Y) (YZ : (orthGraph x).Adj Y Z) :
    ∃ v w g, T = {Y, v, w} ∧ g ≠ 0 ∧ Co x a b n v 1 0 g ∧ Co x a b n w g 0 (-1) := by
  obtain ⟨v, w, e1, hv, hw, a1, a2, a3⟩ := three_of hT inY
  have S := SevenAndThree.noSquare hx.1 hx.2
  have v1 := (A.Y _).2 a1.2; have w1 := (A.Y _).2 a2.2
  have v0 : ⟪x v, a⟫_ℝ ≠ 0 := fun k => outX (third S hT inY hv a1.ne XY.symm (StrongLinks.adj_of hx ((A.X _).1 k)).symm)
  have w0 : ⟪x w, a⟫_ℝ ≠ 0 := fun k => outX (third S hT inY hw a2.ne XY.symm (StrongLinks.adj_of hx ((A.X _).1 k)).symm)
  have v2 : ⟪x v, n⟫_ℝ ≠ 0 := fun k => outZ (third S hT inY hv a1.ne YZ (StrongLinks.adj_of hx ((A.Z _).1 k)).symm)
  have w2 : ⟪x w, n⟫_ℝ ≠ 0 := fun k => outZ (third S hT inY hw a2.ne YZ (StrongLinks.adj_of hx ((A.Z _).1 k)).symm)
  have o := a3.2; rw [A.F.inner, v1] at o
  refine ⟨v, w, ⟪x v, n⟫_ℝ / ⟪x v, a⟫_ℝ, e1, div_ne_zero v2 v0, ⟨⟪x v, a⟫_ℝ, v0, by ring, by rw [v1]; ring, by field_simp⟩, ⟨-⟪x w, n⟫_ℝ, neg_ne_zero.2 w2, ?_, by rw [w1]; ring, by ring⟩⟩
  field_simp; linarith

/-- **A contact of a loose base with a base through `Y`**: one of the oblique slots, by its slope. -/
theorem slope_hit (F : IsFrame a b n) {h p q v w : V} {p1 p2 q1 q2 g h1 h2 : ℝ} (h20 : h2 ≠ 0) (g0 : g ≠ 0) (ch : Co x a b n h 0 h1 h2) (cp : Co x a b n p 1 p1 p2) (cq : Co x a b n q 1 q1 q2) (cv : Co x a b n v 1 0 g) (cw : Co x a b n w g 0 (-1))
    {u z : V} (hu : u ∈ ({h, p, q} : Finset V)) (hz : z ∈ ({Y, v, w} : Finset V)) (noY : ¬(orthGraph x).Adj Y u) (o : (orthGraph x).Adj u z) : Slope p2 g ∨ Slope q2 g := by
  simp only [mem_insert, mem_singleton] at hu hz
  rcases hz with rfl | rfl | rfl
  · exact (noY o.symm).elim
  · rcases hu with rfl | rfl | rfl
    · exact absurd (ch.adj F cv o.2) (by simp [h20, g0])
    · exact .inl (.inr (by linarith [cp.adj F cv o.2]))
    · exact .inr (.inr (by linarith [cq.adj F cv o.2]))
  · rcases hu with rfl | rfl | rfl
    · exact absurd (ch.adj F cw o.2) (by simp [h20])
    · exact .inl (.inl (by linarith [cp.adj F cw o.2]))
    · exact .inr (.inl (by linarith [cq.adj F cw o.2]))

end FourteenContacts
