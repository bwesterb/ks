import EightHinges.Statement
import Hinges.Main
import ForcedOne24.Cuts

/-! # From a critical system with unit coordinates in `L` to the setting of the library `Hinges` -/

open Matrix Hinges
open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace EightHinges

variable {V : Type} {y : V → E} {L : Subfield ℝ} {x : V → Fin 3 → L} {D : Derivation ℤ L L}

theorem coe_dot (h : ∀ v i, ((x v i : L) : ℝ) = y v i) (u w : V) : ((x u ⬝ᵥ x w : L) : ℝ) = ⟪y u, y w⟫_ℝ := by
  simp [dotProduct, Fin.sum_univ_three, h, PiLp.inner_apply, mul_comm]

theorem orth_iff (h : ∀ v i, ((x v i : L) : ℝ) = y v i) {u w : V} : x u ⬝ᵥ x w = 0 ↔ Orth y u w := by
  rw [Orth, ← coe_dot h]; exact (ZeroMemClass.coe_eq_zero).symm

theorem perp_eq (h : ∀ v i, ((x v i : L) : ℝ) = y v i) : perp x = orthGraph y := by
  ext u w
  change (u ≠ w ∧ _) ↔ (u ≠ w ∧ _)
  rw [orth_iff h]; rfl

theorem perp_adj (hr : IsRays y) (h : ∀ v i, ((x v i : L) : ℝ) = y v i) {u w : V} : (perp x).Adj u w ↔ Orth y u w := by
  rw [perp_eq h]; exact SmallCuts.adj_iff hr

theorem unitRays (h : ∀ v i, ((x v i : L) : ℝ) = y v i) (hu : ∀ v, ‖y v‖ = 1) : UnitRays x := fun v => by
  apply Subtype.coe_injective
  change ((x v ⬝ᵥ x v : L) : ℝ) = ((1 : L) : ℝ)
  rw [coe_dot h, real_inner_self_eq_norm_sq, hu v]; simp

theorem distinct (hr : IsRays y) (h : ∀ v i, ((x v i : L) : ℝ) = y v i) (hu : UnitRays x) : Distinct x := fun v w ne e => by
  have := eq_smul_of_cross (hu v) e
  refine hr.not_parallel v w ne ((x v ⬝ᵥ x w : L) : ℝ) ?_
  ext i
  have := congrArg (fun t : Fin 3 → L => ((t i : L) : ℝ)) this
  simpa [h] using this

variable [Fintype V]

theorem critical_of (hc : RayCritical y) : Critical (orthGraph y) := ⟨hc.ks.uncol, hc.needed⟩

/-- **The hypotheses of the library `Hinges` hold** (051: through 31 rays the graph stays connected without any one ray). -/
theorem moving (hc : RayCritical y) (h20 : ThreeLoose.ZeroNeeds 20) (h24 : ForcedOne.OneNeeds 24) (hn : Fintype.card V ≤ 31)
    (P : Position y L x D) : Moving x D := by
  have hr := hc.ks.isRays
  have hu := unitRays P.coord P.unit
  have two : TwoConnected (perp x) := fun h => by
    rw [perp_eq P.coord]
    exact connected_41 hc h20 (LowMates.oneNeeds_mono (by norm_num) h24) (by omega) h
  have deg : ∀ a b : V, ∃ h, h ≠ a ∧ h ≠ b := fun a b => by
    obtain ⟨u, w, h1, h2, h3⟩ := (critical_of hc).in_triangle a
    by_cases e : u = b
    · exact ⟨w, h2.ne', fun e' => h3.ne (e.trans e'.symm)⟩
    · exact ⟨u, h1.ne', e⟩
  obtain ⟨u₀, w₀, h0⟩ := P.moves
  haveI : Nonempty V := ⟨u₀⟩
  refine ⟨hu, distinct hr P.coord hu, ⟨fun a b => ?_⟩, two, fun v => ?_, P.moves⟩
  · obtain ⟨h, ha, hb⟩ := deg a b
    exact ((two h).preconnected ⟨a, fun e => ha e.symm⟩ ⟨b, fun e => hb e.symm⟩).map (SimpleGraph.Embedding.induce _).toHom
  · obtain ⟨u, w, h1, -⟩ := (critical_of hc).in_triangle v
    exact ⟨u, by rw [perp_eq P.coord]; exact h1⟩

/-! ### Edges and bases lie in blocks -/

omit [Fintype V] in
theorem edge_block (hr : IsRays y) (hu : UnitRays x) (h : ∀ v i, ((x v i : L) : ℝ) = y v i) {a b : V} (o : Orth y a b) :
    a ∈ Block x D (vel x D a b) ∧ b ∈ Block x D (vel x D a b) := by
  have k := (perp_adj hr h).2 o
  exact ⟨⟨b, k, rfl⟩, ⟨a, k.symm, (vel_symm hu k).symm⟩⟩

omit [Fintype V] in
theorem base_block (hr : IsRays y) (hu : UnitRays x) (h : ∀ v i, ((x v i : L) : ℝ) = y v i) {T : Fin 3 → V} (hT : BowTies.IsBase y T) :
    ∀ i, T i ∈ Block x D (vel x D (T 0) (T 1)) := by
  have a01 := (perp_adj hr h).2 (hT 0 1 (by decide))
  have a02 := (perp_adj hr h).2 (hT 0 2 (by decide))
  have a12 := (perp_adj hr h).2 (hT 1 2 (by decide))
  have e := (base_theorem x D hu _ _ _ a01 a12 a02).1
  have k := edge_block (D := D) hr hu h (hT 0 1 (by decide))
  intro i
  fin_cases i
  · exact k.1
  · exact k.2
  · exact ⟨T 1, a12.symm, by rw [e, vel_symm hu a12]; rfl⟩

/-- Every ray lies in a base. -/
theorem in_base (hc : RayCritical y) (v : V) : ∃ T : Fin 3 → V, BowTies.IsBase y T ∧ T 0 = v := by
  obtain ⟨u, w, h1, h2, h3⟩ := (critical_of hc).in_triangle v
  refine ⟨![v, u, w], ?_, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h1.2 | exact h2.2 | exact h3.2 | exact h1.symm.2 | exact h2.symm.2 | exact h3.symm.2

omit [Fintype V] in
/-- **Gluing any number of pieces.**  Pieces that contain all right angles and all bases have no colourings that agree on the common rays. -/
theorem glue_all (hx : IsKS y) {ι : Type*} (S c : ι → Set V) (hc : ∀ i, IsColouring y (S i) (c i))
    (agree : ∀ i j, ∀ w ∈ S i, w ∈ S j → w ∈ c i → w ∈ c j) (edges : ∀ u w, Orth y u w → ∃ i, u ∈ S i ∧ w ∈ S i)
    (bases : ∀ T, BowTies.IsBase y T → ∃ i, ∀ j, T j ∈ S i) : False := by
  refine (isKS_iff.1 hx).2 ⟨⋃ i, c i, fun _ _ => trivial, ?_, ?_⟩
  · intro v hv w hw ne o
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hw
    obtain ⟨k, h1, h2⟩ := edges v w o
    exact (hc k).not_orth v (agree i k v ((hc i).subset hi) h1 hi) w (agree j k w ((hc j).subset hj) h2 hj) ne o
  · intro T hT _
    obtain ⟨i, hi⟩ := bases T hT
    obtain ⟨j, hj⟩ := (hc i).meets T hT hi
    exact ⟨j, Set.mem_iUnion.2 ⟨i, hj⟩⟩

end EightHinges
