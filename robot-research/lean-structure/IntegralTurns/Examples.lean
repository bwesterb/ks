import IntegralTurns.Table
import IntegralTurns.Tables
import SixResidual.Peres
import Exchange.Examples

/-!
# Controls

* `ck_table`, `peres_table`: the first two rows of the table of section 5, for every valuation ring over 2, and both systems have no colouring.
* `ck_ring`: a ring of five frames in Conway and Kochen's system, so `IsRing` can be met and "at least five" is sharp; with `ring_two_turns` it has
  two separated integral turns at every valuation ring.
* `one_base`: for the three rays of one base `D = 0`, `t = 1`: the bound `2 T + E - n + 3` and `t ≥ 3` fail without "no colouring".
* `all_integral`: for the trivial valuation ring (all real numbers) all turns are integral, also those by rational multiples of `π`: section 4 needs
  a place over 2.
* `twelve_controls`: the two systems have more than twelve bases, so they are no examples for the last theorems (none is known).
-/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies FrameRings DyadicAngles

namespace IntegralTurns.Examples

def bit {n : ℕ} (t : List ℕ) (a b : Fin n) : Bool := (t.getD a 0).testBit b

/-- The tables `P`, `T` belong to the rays `R`. -/
def tablesOK {n : ℕ} (R : Fin n → HalfTurn.Vec) (P T : List ℕ) : Bool :=
  (List.finRange n).all fun a => (List.finRange n).all fun b =>
    (bit P a b == (decide (HalfTurn.dot2 (R a) (R b) = (0, 0)) && decide (a ≠ b))) &&
      decide (tst (HalfTurn.dot2 (R a) (R b)) (HalfTurn.dot2 (R a) (R a)) (HalfTurn.dot2 (R b) (R b)) = some (bit T a b))

theorem tables {n : ℕ} {R : Fin n → HalfTurn.Vec} {P T : List ℕ} (h : tablesOK R P T = true) {x : Fin n → E} (hR : ∀ a, x a = HalfTurn.toE (R a)) :
    (∀ a b, bit P a b = true ↔ (orthGraph x).Adj a b) ∧
    ∀ O : ValuationSubring ℝ, OverTwo O → ∀ a b, sqCos (x a) (x b) ∈ O ↔ bit T a b = true := by
  simp only [tablesOK, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨fun a b => ?_, fun O hO a b => ?_⟩
  · rw [(h a b).1, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, orthGraph_adj, hR, hR, HalfTurn.inner_toE, HalfTurn.toR_zero, and_comm]
  · rw [hR, hR]; exact tst_ok hO (h a b).2

/-- The whole row of the table for one system: `T`, `E`, `D`, `t`, the number of integral turns, the number of rays with `δ = 0, 1, 2, 3`. -/
structure Row {n : ℕ} (x : Fin n → E) (O : ValuationSubring ℝ) (T E' D t turns : ℕ) (d : Fin 4 → ℕ) : Prop where
  bases : numBases x = T
  extra : numExtra x = E'
  total : total x O = D
  trees : ∀ K, Selection (fun v (F : Frame (orthGraph x)) => v ∈ F) (Integral x O) K → trees K = t
  turns : (integralTurns x O).card = turns
  rays : ∀ k : Fin 4, (Finset.univ.filter fun v => del x O v = k).card = d k
  most : ∀ v, del x O v ≤ 3

theorem row {n : ℕ} {R : Fin n → HalfTurn.Vec} {P T : List ℕ} (h : tablesOK R P T = true) {x : Fin n → E} (hR : ∀ a, x a = HalfTurn.toE (R a))
    (hx : IsRays x) {O : ValuationSubring ℝ} (hO : OverTwo O) {T' E' D t turns : ℕ} {d : Fin 4 → ℕ}
    (h1 : ∑ v, ecount (n := n) (bit P) v = 2 * E') (h2 : ∑ v, fcount (n := n) (bit P) v = 3 * T' + 2 * E')
    (h3 : ∑ v, dcount (n := n) (bit P) (bit T) v = D) (h4 : D + n = 2 * T' + E' + t) (h5 : ∑ v, icount (n := n) (bit P) (bit T) v = turns)
    (h6 : ∀ k : Fin 4, (Finset.univ.filter fun v => dcount (n := n) (bit P) (bit T) v = k).card = d k)
    (h7 : ∀ v, dcount (n := n) (bit P) (bit T) v ≤ 3) : Row x O T' E' D t turns d := by
  obtain ⟨hp, ht⟩ := tables h hR
  have ht := ht O hO
  obtain ⟨n1, n2⟩ := numbers_table hx hp
  have hD : IntegralTurns.total x O = D := by
    unfold IntegralTurns.total; rw [← h3]; exact Finset.sum_congr rfl fun v _ => del_table hx hp ht v
  have b1 : numExtra x = E' := by omega
  have b2 : numBases x = T' := by omega
  refine ⟨b2, b1, hD, fun K hK => ?_, (turns_table hx hp ht).trans h5, fun k => ?_, fun v => (del_table hx hp ht v).trans_le (h7 v)⟩
  · have := formula_one hx hK
    rw [hD, b1, b2, Fintype.card_fin] at this; omega
  · simp only [del_table hx hp ht]; exact h6 k

/-! ### Conway and Kochen -/

def ckR (i : Fin 31) : HalfTurn.Vec := (((Exchange.Examples.z i).1, 0), ((Exchange.Examples.z i).2.1, 0), ((Exchange.Examples.z i).2.2, 0))

theorem ck_eq (i : Fin 31) : Exchange.Examples.ck i = HalfTurn.toE (ckR i) := by
  simp [Exchange.Examples.ck, Exchange.Examples.vec, HalfTurn.toE, ckR, HalfTurn.toR]

theorem ck_rays : IsRays Exchange.Examples.ck := ⟨Exchange.Examples.ck_isKS.ne_zero, Exchange.Examples.ck_isKS.not_parallel⟩

theorem ck_ok : tablesOK ckR ckP ckT = true := by decide +kernel

/-- **First row**: `n = 31, T = 17, E = 20, D = 39, t = 16`, 55 integral turns, and 8, 7, 16, 0 rays with `δ = 0, 1, 2, 3`. -/
theorem ck_table {O : ValuationSubring ℝ} (hO : OverTwo O) : IsKS Exchange.Examples.ck ∧
    Row Exchange.Examples.ck O 17 20 39 16 55 ![8, 7, 16, 0] :=
  ⟨Exchange.Examples.ck_isKS, row ck_ok ck_eq ck_rays hO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

/-! ### Peres -/

def peresR (i : Fin 33) : HalfTurn.Vec := (SixResidual.Peres.z i 0, SixResidual.Peres.z i 1, SixResidual.Peres.z i 2)

theorem peres_eq (i : Fin 33) : SixResidual.Peres.ray i = HalfTurn.toE (peresR i) := by
  ext k; fin_cases k <;> simp [SixResidual.Peres.ray, HalfTurn.toE, peresR, HalfTurn.toR]

theorem peres_rays : IsRays SixResidual.Peres.ray := ⟨SixResidual.Peres.isKS.ne_zero, SixResidual.Peres.isKS.not_parallel⟩

theorem peres_ok : tablesOK peresR peresP peresT = true := by decide +kernel

/-- **Second row**: `n = 33, T = 16, E = 24, D = 30, t = 7`, 45 integral turns, and 18, 0, 15, 0 rays with `δ = 0, 1, 2, 3`. -/
theorem peres_table {O : ValuationSubring ℝ} (hO : OverTwo O) : IsKS SixResidual.Peres.ray ∧
    Row SixResidual.Peres.ray O 16 24 30 7 45 ![18, 0, 15, 0] :=
  ⟨SixResidual.Peres.isKS, row peres_ok peres_eq peres_rays hO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ### One base: "no colouring" is needed -/

def axR (i : Fin 3) : HalfTurn.Vec := ![((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))] i
noncomputable def ax (i : Fin 3) : E := HalfTurn.toE (axR i)

theorem ax_rays : IsRays ax := by
  have h : ∀ i j : Fin 3, HalfTurn.dot2 (axR i) (axR j) = if i = j then (1, 0) else (0, 0) := by decide
  have h' : ∀ i j : Fin 3, ⟪ax i, ax j⟫_ℝ = if i = j then 1 else 0 := fun i j => by
    unfold ax; rw [HalfTurn.inner_toE, h]; split_ifs <;> simp [HalfTurn.toR]
  refine ⟨fun i e => ?_, fun i j hij r e => ?_⟩
  · have := h' i i; rw [e] at this; simp at this
  · have a := h' j j
    have b := h' i j
    rw [e, inner_smul_right] at b
    nth_rw 1 [e] at a
    rw [inner_smul_left, h' i j] at a
    simp [hij] at a

/-- **One base**: `D = 0` and `t = 1` for every valuation ring over 2, while `2 T + E + 3 - n = 2`. -/
theorem one_base {O : ValuationSubring ℝ} (hO : OverTwo O) : Row ax O 1 0 0 1 0 ![3, 0, 0, 0] ∧ integralTurns ax O = ∅ ∧
    ¬2 * numBases ax + numExtra ax + 3 ≤ (integralTurns ax O).card + Fintype.card (Fin 3) := by
  have h : Row ax O 1 0 0 1 0 ![3, 0, 0, 0] := row (R := axR) (P := [6, 5, 3]) (T := [7, 7, 7]) (by decide +kernel) (fun _ => rfl) ax_rays hO (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨h, Finset.card_eq_zero.1 h.turns, ?_⟩
  rw [h.bases, h.extra, h.turns, Fintype.card_fin]; norm_num

/-! ### A ring of five frames -/

/-- Five rays, each at a right angle to the next, not to the next but one, give a ring of five frames. -/
theorem ring_of_five {V : Type} {G : SimpleGraph V} {v : ZMod 5 → V} (h1 : ∀ k, G.Adj (v k) (v (k + 1))) (h2 : ∀ k, ¬G.Adj (v k) (v (k + 2)))
    (h3 : Function.Injective v) : ∃ F : ZMod 5 → Frame G, IsRing (fun v F => v ∈ F) 5 F v := by
  have h : ∀ k : ZMod 5, ∃ F : Frame G, v (k - 1) ∈ F ∧ v k ∈ F := fun k => by
    have := h1 (k - 1); rw [sub_add_cancel] at this; exact exists_frame this
  choose F f1 f2 using h
  have f3 : ∀ k, v k ∈ F (k + 1) := fun k => by have := f1 (k + 1); rwa [add_sub_cancel_right] at this
  have ne2 : ∀ k : ZMod 5, k ≠ k + 2 := by decide
  -- a frame does not contain two rays that are two steps apart
  have no : ∀ (k : ZMod 5) (B : Frame G), v k ∈ B → v (k + 2) ∉ B := fun k B a b => h2 k (B.adj a b fun e => ne2 k (h3 e))
  refine ⟨F, by norm_num, fun k l e => ?_, h3, f2, f3⟩
  have c : ∀ k l : ZMod 5, k = l ∨ l = k + 1 ∨ l = k + 2 ∨ k = l + 1 ∨ k = l + 2 := by decide
  rcases c k l with rfl | rfl | rfl | rfl | rfl
  · rfl
  · refine absurd (e ▸ f2 (k + 1)) (?_ : v (k + 1) ∉ F k)
    have := no (k - 1) (F k) (f1 k); rwa [show k - 1 + 2 = k + 1 by ring] at this
  · exact absurd (e ▸ f2 (k + 2)) (no k (F k) (f2 k))
  · refine absurd (e ▸ f2 (l + 1)) (?_ : v (l + 1) ∉ F l)
    have := no (l - 1) (F l) (f1 l); rwa [show l - 1 + 2 = l + 1 by ring] at this
  · exact absurd (e ▸ f2 (l + 2)) (no l (F l) (f2 l))

def five (k : ZMod 5) : Fin 31 := (![30, 18, 21, 14, 3] : Fin 5 → Fin 31) k

/-- **A ring of five frames in Conway and Kochen's system**, with two separated integral turns at every valuation ring of `ℝ`. -/
theorem ck_ring : ∃ F : ZMod 5 → Frame (orthGraph Exchange.Examples.ck), IsRing (fun v F => v ∈ F) 5 F five ∧
    ∀ O : ValuationSubring ℝ, ∃ j k, Separated j k ∧ Integral Exchange.Examples.ck O (five j) (F j) (F (j + 1)) ∧
      Integral Exchange.Examples.ck O (five k) (F k) (F (k + 1)) := by
  obtain ⟨hp, -⟩ := tables ck_ok ck_eq
  have a : ∀ k, bit ckP (five k) (five (k + 1)) = true := by decide +kernel
  have b : ∀ k, ¬bit ckP (five k) (five (k + 2)) = true := by decide +kernel
  have c : Function.Injective five := by unfold Function.Injective; decide +kernel
  obtain ⟨F, hF⟩ := ring_of_five (fun k => (hp _ _).1 (a k)) (fun k h => b k ((hp _ _).2 h)) c
  exact ⟨F, hF, fun O => ring_two_turns ck_rays O hF⟩

/-! ### Section 4 needs a place over 2 -/

/-- At the trivial valuation ring all turns are integral, also the turn by 45 degrees in `(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,-1,0)`: an integral
turn between different frames that is a rational multiple of `π`. -/
theorem all_integral : ∃ (V : Type) (x : V → E) (F G : Frame (orthGraph x)) (v a b : V), IsRays x ∧ F ≠ G ∧ Integral x ⊤ v F G ∧ a ∈ F ∧ a ≠ v ∧
    b ∈ G ∧ b ≠ v ∧ RationalAngle (InnerProductGeometry.angle (x a) (x b)) := by
  obtain ⟨hp, -⟩ := tables ck_ok ck_eq
  -- rays 0 = (0,0,1), 15 = (1,0,0), 20 = (1,1,0) of Conway and Kochen
  obtain ⟨F, f1, f2⟩ := exists_frame ((hp 0 15).1 (by decide +kernel))
  obtain ⟨G, g1, g2⟩ := exists_frame ((hp 0 20).1 (by decide +kernel))
  have hn : ¬(orthGraph Exchange.Examples.ck).Adj 15 20 := fun h => absurd ((hp 15 20).2 h) (by decide +kernel)
  refine ⟨_, Exchange.Examples.ck, F, G, 0, 15, 20, ck_rays, fun e => hn (F.adj f2 (e ▸ g2) (by decide)),
    ⟨f1, g1, fun _ _ _ _ _ _ => ValuationSubring.mem_top _⟩, f2, by decide, g2, by decide, 1 / 4, ?_⟩
  have e : InnerProductGeometry.angle (Exchange.Examples.ck 15) (Exchange.Examples.ck 20) = Real.pi / 4 := by
    have h1 : sqCos (Exchange.Examples.ck 15) (Exchange.Examples.ck 20) = 1 / 2 := by
      unfold sqCos Exchange.Examples.ck
      rw [Exchange.Examples.inner_vec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, Exchange.Examples.inner_vec,
        Exchange.Examples.inner_vec, show Exchange.Examples.dot (Exchange.Examples.z 15) (Exchange.Examples.z 20) = 1 by decide +kernel,
        show Exchange.Examples.dot (Exchange.Examples.z 15) (Exchange.Examples.z 15) = 1 by decide +kernel,
        show Exchange.Examples.dot (Exchange.Examples.z 20) (Exchange.Examples.z 20) = 2 by decide +kernel]
      norm_num
    rw [sqCos_eq] at h1
    have h2 : 0 < Real.cos (InnerProductGeometry.angle (Exchange.Examples.ck 15) (Exchange.Examples.ck 20)) := by
      rw [InnerProductGeometry.cos_angle]
      refine div_pos ?_ (mul_pos (norm_pos_iff.2 (ck_rays.ne_zero _)) (norm_pos_iff.2 (ck_rays.ne_zero _)))
      unfold Exchange.Examples.ck
      rw [Exchange.Examples.inner_vec, show Exchange.Examples.dot (Exchange.Examples.z 15) (Exchange.Examples.z 20) = 1 by decide +kernel]
      norm_num
    refine Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    rw [Real.cos_pi_div_four]
    refine (pow_left_inj₀ h2.le (by positivity) two_ne_zero).1 ?_
    rw [h1, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [e]; push_cast; ring

/-- Both systems have more than twelve bases. -/
theorem twelve_controls : numBases Exchange.Examples.ck = 17 ∧ numBases SixResidual.Peres.ray = 16 := by
  obtain ⟨O, hO⟩ := exists_overTwo
  exact ⟨(ck_table hO).2.bases, (peres_table hO).2.bases⟩

end IntegralTurns.Examples
