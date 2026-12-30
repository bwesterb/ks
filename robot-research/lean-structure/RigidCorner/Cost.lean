import RigidCorner.Table
import RigidCorner.Numbers

/-! # The cost of the pairs, from the coordinates -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace RigidCorner

variable {V : Type} {x : V → E} {X Y Z : Fin 5 → V}

lemma cs_symm (v w : V) : cs x v w = cs x w v := by
  unfold cs; rw [real_inner_comm, mul_comm ⟪x v, x v⟫_ℝ]

/-- `cos²` with the two other rays of a base sum to 1, for a ray at a right angle to the first. -/
lemma cs_sum {a b c w : V} (ha : x a ≠ 0) (hb : x b ≠ 0) (hc : x c ≠ 0) (hw : x w ≠ 0)
    (ab : Orth x a b) (ac : Orth x a c) (bc : Orth x b c) (wa : Orth x w a) :
    cs x w b + cs x w c = 1 := by
  obtain ⟨p, q, e⟩ := expand ha hb hc ab ac bc wa
  have b0 := inner_self_pos hb
  have c0 := inner_self_pos hc
  have w0 := inner_self_pos hw
  have bc' : ⟪x b, x c⟫_ℝ = 0 := bc
  have cb : ⟪x c, x b⟫_ℝ = 0 := sym0 bc
  have e1 : ⟪x w, x b⟫_ℝ = p * ⟪x b, x b⟫_ℝ := by
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, cb]; ring
  have e2 : ⟪x w, x c⟫_ℝ = q * ⟪x c, x c⟫_ℝ := by
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, bc']; ring
  have e3 : ⟪x w, x w⟫_ℝ = p ^ 2 * ⟪x b, x b⟫_ℝ + q ^ 2 * ⟪x c, x c⟫_ℝ := by
    conv_lhs => rw [e]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, cb, bc']; ring
  unfold cs
  rw [e1, e2]
  field_simp
  rw [e3]

/-- **The two base mates give the same number**: the centre in place of the other wing. -/
theorem endCost_centre (hx : IsRays x) {W : Fin 5 → V} (hW : IsBowTie x W) {i : Fin 5} (hi : i ≠ 0)
    {w : V} (h : Orth x w (W i)) : endCost x W i w = F (cs x w (W 0)) := by
  have m : ∀ i : Fin 5, i ≠ 0 → mate i ≠ 0 ∧ i ≠ mate i := by decide
  obtain ⟨m0, mi⟩ := m i hi
  have := cs_sum (hx.ne_zero (W i)) (hx.ne_zero (W (mate i))) (hx.ne_zero (W 0)) (hx.ne_zero w)
    (mate_orth hW mi (.inr (.inr rfl))) (mate_orth hW hi (.inr (.inl rfl)))
    (mate_orth hW m0 (.inr (.inl rfl))) h
  unfold endCost F
  rw [ite_eq_right hi]
  have e : cs x w (W (mate i)) = 1 - cs x w (W 0) := by linarith
  rw [e]; ring

lemma endCost_zero {W : Fin 5 → V} {w : V} : endCost x W 0 w = 0 := by simp [endCost]

/-- `cos²` of the model. -/
noncomputable def cm (u v : E) : ℝ := ⟪u, v⟫_ℝ ^ 2 / (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ)

lemma cm_le_one {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) : cm u v ≤ 1 := by
  have := inner_self_pos hu
  have := inner_self_pos hv
  unfold cm
  rw [div_le_one (by positivity), sq]
  exact real_inner_mul_inner_self_le u v

lemma Shows.cs {h g t s : ℝ} (H : Shows x X Y Z h g t s) (k l i j) :
    cs x (![X, Y, Z] k i) (![X, Y, Z] l j) = cm (ray h g t s k i) (ray h g t s l j) := by
  obtain ⟨φ, hφ⟩ := H
  obtain ⟨p, p0, ep⟩ := hφ k i
  obtain ⟨q, q0, eq⟩ := hφ l j
  unfold RigidCorner.cs cm
  rw [← φ.inner_map_map, ← φ.inner_map_map (x (![X, Y, Z] k i)) (x (![X, Y, Z] k i)),
    ← φ.inner_map_map (x (![X, Y, Z] l j)) (x (![X, Y, Z] l j)), ep, eq]
  simp only [real_inner_smul_left, real_inner_smul_right]
  field_simp

section model
variable {h g t s : ℝ} (one : h ^ 2 + g ^ 2 = 1)
include one

lemma sqr : g ^ 2 = 1 - h ^ 2 := by linarith

lemma nX (i) : ⟪ray h g t s 0 i, ray h g t s 0 i⟫_ℝ = 1 := by
  rw [inner_coord]; fin_cases i <;> simp [ray] <;> linear_combination one

lemma nY (i) : ⟪ray h g t s 1 i, ray h g t s 1 i⟫_ℝ =
    ![1 + t ^ 2, t ^ 2 + h ^ 2, (1 + t ^ 2) * (t ^ 2 + h ^ 2), t ^ 2 + (1 - h ^ 2),
      (1 + t ^ 2) * (t ^ 2 + (1 - h ^ 2))] i := by
  rw [← sqr one, inner_coord]; fin_cases i <;> simp [ray]
  · ring
  · linear_combination t ^ 2 * one
  · linear_combination (t ^ 2 + t ^ 4) * one
  · linear_combination t ^ 2 * one
  · linear_combination (t ^ 2 + t ^ 4) * one

lemma nZ (i) : ⟪ray h g t s 2 i, ray h g t s 2 i⟫_ℝ =
    ![1 + s ^ 2, s ^ 2 + h ^ 2, (1 + s ^ 2) * (s ^ 2 + h ^ 2), s ^ 2 + (1 - h ^ 2),
      (1 + s ^ 2) * (s ^ 2 + (1 - h ^ 2))] i := by
  rw [← sqr one, inner_coord]; fin_cases i <;> simp [ray]
  · linear_combination one
  · ring
  · linear_combination (s ^ 2 + h ^ 2) * one
  · ring
  · linear_combination (s ^ 2 + g ^ 2) * one

end model

/-- The four ends of pairs between `Y` and `Z` as functions of the parameters. -/
theorem cost_yz (L : Labelled x X Y Z) {h g t s : ℝ} (P : Params h g t s) (S : Shows x X Y Z h g t s) :
    (Orth x (Y 2) (Z 2) → pairCost x Y Z (2, 2) = F (uu h (t * s) (t ^ 2) (s ^ 2)) + F (uu h (t * s) (s ^ 2) (t ^ 2))) ∧
    (Orth x (Y 2) (Z 3) → pairCost x Y Z (2, 3) = F (uu h (t * s) (t ^ 2) (s ^ 2)) + F (vv h (s ^ 2) (t ^ 2))) ∧
    (Orth x (Y 3) (Z 2) → pairCost x Y Z (3, 2) = F (vv h (t ^ 2) (s ^ 2)) + F (uu h (t * s) (s ^ 2) (t ^ 2))) ∧
    (Orth x (Y 4) (Z 4) → pairCost x Y Z (4, 4) = F (ww h (t * s) (t ^ 2) (s ^ 2)) + F (ww h (t * s) (s ^ 2) (t ^ 2))) ∧
    uu h (t * s) (t ^ 2) (s ^ 2) ≤ 1 ∧ uu h (t * s) (s ^ 2) (t ^ 2) ≤ 1 ∧
    ww h (t * s) (t ^ 2) (s ^ 2) ≤ 1 ∧ ww h (t * s) (s ^ 2) (t ^ 2) ≤ 1 := by
  have hx := L.rays
  have G := sqr P.one
  have T : ∀ i j, ⟪ray h g t s 1 i, ray h g t s 2 j⟫_ℝ = tab h g t s i j := table P.one
  have y : ∀ i, cs x (Y i) (Z 0) = _ := fun i => S.cs 1 2 i 0
  have z : ∀ j, cs x (Z j) (Y 0) = _ := fun j => (cs_symm _ _).trans (S.cs 1 2 0 j)
  have le1 : ∀ v w, cs x v w ≤ 1 := fun v w => cm_le_one (hx.ne_zero v) (hx.ne_zero w)
  have y2 : cs x (Y 2) (Z 0) = uu h (t * s) (t ^ 2) (s ^ 2) := by
    rw [y, cm, T, nY P.one, nZ P.one]; simp [tab, uu]; rw [← G]; ring
  have y3 : cs x (Y 3) (Z 0) = vv h (t ^ 2) (s ^ 2) := by
    rw [y, cm, T, nY P.one, nZ P.one]; simp [tab, vv]; rw [← G]; ring
  have y4 : cs x (Y 4) (Z 0) = ww h (t * s) (t ^ 2) (s ^ 2) := by
    rw [y, cm, T, nY P.one, nZ P.one]; simp [tab, ww]; rw [← G]; ring
  have z2 : cs x (Z 2) (Y 0) = uu h (t * s) (s ^ 2) (t ^ 2) := by
    rw [z, cm, T, nY P.one, nZ P.one]; simp [tab, uu]; rw [← G]; ring
  have z3 : cs x (Z 3) (Y 0) = vv h (s ^ 2) (t ^ 2) := by
    rw [z, cm, T, nY P.one, nZ P.one]; simp [tab, vv]; rw [← G]; ring
  have z4 : cs x (Z 4) (Y 0) = ww h (t * s) (s ^ 2) (t ^ 2) := by
    rw [z, cm, T, nY P.one, nZ P.one]; simp [tab, ww]; rw [← G]; ring
  have pc : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → Orth x (Y i) (Z j) →
      pairCost x Y Z (i, j) = F (cs x (Z j) (Y 0)) + F (cs x (Y i) (Z 0)) := fun i j hi hj o => by
    simp only [pairCost]
    rw [endCost_centre hx L.bY hi o.symm, endCost_centre hx L.bZ hj o]
  refine ⟨fun o => ?_, fun o => ?_, fun o => ?_, fun o => ?_, y2 ▸ le1 _ _, z2 ▸ le1 _ _, y4 ▸ le1 _ _,
    z4 ▸ le1 _ _⟩
  · rw [pc _ _ (by decide) (by decide) o, y2, z2, add_comm]
  · rw [pc _ _ (by decide) (by decide) o, y2, z3, add_comm]
  · rw [pc _ _ (by decide) (by decide) o, y3, z2, add_comm]
  · rw [pc _ _ (by decide) (by decide) o, y4, z4, add_comm]

theorem cost_x (L : Labelled x X Y Z) {h g t s : ℝ} (P : Params h g t s) (S : Shows x X Y Z h g t s) :
    ∑ e ∈ extraPairs x X Y, pairCost x X Y e = five h (t ^ 2) ∧
    ∑ e ∈ extraPairs x X Z, pairCost x X Z e = five h (s ^ 2) := by
  have hx := L.rays
  have G := sqr P.one
  have xy : ∀ i j, cs x (X i) (Y j) = _ := fun i j => S.cs 0 1 i j
  have xz : ∀ i j, cs x (X i) (Z j) = _ := fun i j => S.cs 0 2 i j
  have F1 : ∀ T : ℝ, 0 ≤ T → F (T / (1 + T)) = F (1 / (1 + T)) := fun T hT => by
    have : T / (1 + T) = 1 - 1 / (1 + T) := by field_simp; ring
    rw [this]; unfold F; ring
  constructor
  · have a1 : cs x (X 0) (Y 0) = t ^ 2 / (1 + t ^ 2) := by
      rw [xy, cm, nX P.one, nY P.one, inner_coord]; simp [ray]
    have a2 : cs x (X 0) (Y 1) = h ^ 2 / (t ^ 2 + h ^ 2) := by
      rw [xy, cm, nX P.one, nY P.one, inner_coord]; simp [ray]
    have a3 : cs x (X 0) (Y 3) = (1 - h ^ 2) / (t ^ 2 + (1 - h ^ 2)) := by
      rw [xy, cm, nX P.one, nY P.one, inner_coord]; simp [ray, G]
    have a4 : cs x (X 3) (Y 0) = (1 - h ^ 2) / (1 + t ^ 2) := by
      rw [xy, cm, nX P.one, nY P.one, inner_coord]; simp [ray, G]
    have a5 : cs x (X 4) (Y 0) = h ^ 2 / (1 + t ^ 2) := by
      rw [xy, cm, nX P.one, nY P.one, inner_coord]; simp [ray]
    rw [L.setXY, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [pairCost]
    rw [endCost_centre hx L.bX (by decide) L.ya.1, endCost_zero,
      endCost_centre hx L.bX (by decide) L.cU.1.symm, endCost_centre hx L.bY (by decide) L.cU.1,
      endCost_centre hx L.bX (by decide) L.dV.1.symm, endCost_centre hx L.bY (by decide) L.dV.1,
      cs_symm (Y 0), cs_symm (Y 1), cs_symm (Y 3), a1, a2, a3, a4, a5, F1 _ (sq_nonneg _)]
    unfold five; ring
  · have a1 : cs x (X 0) (Z 0) = s ^ 2 / (1 + s ^ 2) := by
      rw [xz, cm, nX P.one, nZ P.one, inner_coord]; simp [ray]
    have a2 : cs x (X 0) (Z 1) = h ^ 2 / (s ^ 2 + h ^ 2) := by
      rw [xz, cm, nX P.one, nZ P.one, inner_coord]; simp [ray]
    have a3 : cs x (X 0) (Z 3) = (1 - h ^ 2) / (s ^ 2 + (1 - h ^ 2)) := by
      rw [xz, cm, nX P.one, nZ P.one, inner_coord]; simp [ray, G]
    have a4 : cs x (X 1) (Z 0) = (1 - h ^ 2) / (1 + s ^ 2) := by
      rw [xz, cm, nX P.one, nZ P.one, inner_coord]; simp [ray, G]
    have a5 : cs x (X 2) (Z 0) = h ^ 2 / (1 + s ^ 2) := by
      rw [xz, cm, nX P.one, nZ P.one, inner_coord]; simp [ray]
    rw [L.setXZ, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [pairCost]
    rw [endCost_centre hx L.bX (by decide) L.zc.1, endCost_zero,
      endCost_centre hx L.bX (by decide) L.aP.1.symm, endCost_centre hx L.bZ (by decide) L.aP.1,
      endCost_centre hx L.bX (by decide) L.bQ.1.symm, endCost_centre hx L.bZ (by decide) L.bQ.1,
      cs_symm (Z 0), cs_symm (Z 1), cs_symm (Z 3), a1, a2, a3, a4, a5, F1 _ (sq_nonneg _)]
    unfold five; ring

/-- The bound for a labelled corner; right angles between `Y` and `Z` are enough. -/
theorem Labelled.cost (L : Labelled x X Y Z) {p q : Fin 5 × Fin 5} (hp : Orth x (Y p.1) (Z p.2))
    (hq : Orth x (Y q.1) (Z q.2)) (hpq : p ≠ q) :
    2.12 ≤ ∑ e ∈ extraPairs x X Y, pairCost x X Y e + ∑ e ∈ extraPairs x X Z, pairCost x X Z e +
      pairCost x Y Z p + pairCost x Y Z q := by
  obtain ⟨h, g, t, s, P, S⟩ := L.normal
  obtain ⟨x1, x2⟩ := cost_x L P S
  obtain ⟨cA, cB, cC, cG, u1, u2, w1, w2⟩ := cost_yz L P S
  have z : ∀ i j, Orth x (Y i) (Z j) → tab h g t s i j = 0 := fun i j o => by
    rw [← table P.one]; exact (S.orth 1 2 i j).1 o
  have h0 := P.h0
  have t0 := P.t0
  have G := sqr P.one
  have T0 : 0 < t ^ 2 := by positivity
  have S0 : 0 < s ^ 2 := by have := P.s0; positivity
  rw [x1, x2]
  have AG : Orth x (Y 2) (Z 2) → Orth x (Y 4) (Z 4) → 2.12 ≤ five h (t ^ 2) + five h (s ^ 2) +
      pairCost x Y Z (2, 2) + pairCost x Y Z (4, 4) := fun a b => by
    have s0 := pos_of P (z _ _ a) (by simp)
    have e := solveG P (z _ _ b)
    have e' := solveAG P (z _ _ a) (z _ _ b)
    rw [cA a, cG b]
    have := numAG h0 (mul_pos t0 s0) (by rw [e, G]) T0 S0 (by ring) (by rw [e']; field_simp; ring) u1 u2 w1 w2
    linarith
  have BG : Orth x (Y 2) (Z 3) → Orth x (Y 4) (Z 4) → 2.12 ≤ five h (t ^ 2) + five h (s ^ 2) +
      pairCost x Y Z (2, 3) + pairCost x Y Z (4, 4) := fun a b => by
    have s0 := pos_of P (z _ _ a) (by simp)
    have r0 := mul_pos t0 s0
    have e := solveG P (z _ _ b)
    obtain ⟨e1, e2⟩ := solveBG P (z _ _ a) (z _ _ b)
    rw [cB a, cG b]
    have := numBG h0 r0 (by rw [e, G]) T0 S0 (by rw [e1]; field_simp) (by rw [e2]; field_simp) u1 w1 w2
    linarith
  have CG : Orth x (Y 3) (Z 2) → Orth x (Y 4) (Z 4) → 2.12 ≤ five h (t ^ 2) + five h (s ^ 2) +
      pairCost x Y Z (3, 2) + pairCost x Y Z (4, 4) := fun a b => by
    have s0 := pos_of P (z _ _ a) (by simp)
    have r0 := mul_pos t0 s0
    have e := solveG P (z _ _ b)
    obtain ⟨e1, e2⟩ := solveCG P (z _ _ a) (z _ _ b)
    rw [cC a, cG b]
    have := numBG h0 r0 (by rw [e, G]) S0 T0 (by rw [e1]; field_simp) (by rw [e2]; field_simp) u2 w2 w1
    linarith
  have BC : Orth x (Y 2) (Z 3) → Orth x (Y 3) (Z 2) → 2.12 ≤ five h (t ^ 2) + five h (s ^ 2) +
      pairCost x Y Z (2, 3) + pairCost x Y Z (3, 2) := fun a b => by
    obtain ⟨e1, e2⟩ := solveBC P (z _ _ a) (z _ _ b)
    rw [cB a, cC b]
    subst e1
    have er : t * t = t ^ 2 := by ring
    rw [er] at u1 ⊢
    have := numBC h0 T0 (by rw [e2, G]) u1
    linarith
  have := L.compat P S hp hq hpq
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  simp only [ok, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ |
    ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ |
    ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · exact AG hp hq
  · linarith [AG hq hp]
  · exact BC hp hq
  · linarith [BC hq hp]
  · exact BG hp hq
  · linarith [BG hq hp]
  · exact CG hp hq
  · linarith [CG hq hp]

end RigidCorner
