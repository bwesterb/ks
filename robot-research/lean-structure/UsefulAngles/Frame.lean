import UsefulAngles.Count
import AlternatingPaths.Main
import HigherCounts.Facts
import ModularRank.Planes

/-!
# Section 2: the frame on an extra pair

READ THIS.  `fourInterior`, `twelveBases`, `sixPaths`, `types`; `exists_frame`: there is a frame on every extra pair.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open EndPrices hiding PairTheorem
open AlternatingPaths (interiorBases)
open ThreeLoose (numExtra extraGraph)

namespace UsefulAngles

variable {V : Type} [Fintype V] {x : V → E} {v u : V} {a b c : E}

theorem exists_frame (hx : BowTies.IsRays x) (h : Partner (orthGraph x) v u) : ∃ a b c, FrameOn (x v) (x u) a b c := by
  obtain ⟨n, n1, n2, n3⟩ := ModularRank.exists_normal (x v) (x u)
  have v0 := hx.ne_zero v; have u0 := hx.ne_zero u
  have o : ⟪x v, x u⟫_ℝ = 0 := h.1.2
  refine ⟨‖x v‖⁻¹ • x v, ‖x u‖⁻¹ • x u, n, ⟨?_, ?_, n1, ?_, ?_, ?_⟩, ⟨‖x v‖, norm_ne_zero_iff.2 v0, ?_⟩, ⟨‖x u‖, norm_ne_zero_iff.2 u0, ?_⟩⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v0)]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 u0)]
  · rw [real_inner_smul_left, real_inner_smul_right, o]; ring
  · rw [real_inner_smul_left, real_inner_comm, n2, mul_zero]
  · rw [real_inner_smul_left, real_inner_comm, n3, mul_zero]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 v0), one_smul]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 u0), one_smul]

theorem realizes (hx : BowTies.IsRays x) : Realizes x (bases (orthGraph x)) := fun t ht =>
  ⟨(mem_bases.1 ht).card_eq, fun v _ => hx.ne_zero v, fun _ hv _ hw vw => (adj_of ht hv hw vw).2⟩

theorem uncol (h : IsKS x) : VectorUncolourable x (bases (orthGraph x)) := fun s hs => by
  obtain ⟨p, q, r, pq, pr, qr, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable s hs
  refine ⟨{p, q, r}, mem_bases.2 (SimpleGraph.is3Clique_iff.2 ⟨p, q, r, ⟨pq, o1⟩, ⟨pr, o2⟩, ⟨qr, o3⟩, rfl⟩), fun w hw => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption

namespace FrameOn

variable (F : FrameOn (x v) (x u) a b c)
include F

theorem zero1 {w : E} : ⟪w, a⟫_ℝ = 0 ↔ ⟪x v, w⟫_ℝ = 0 := by
  obtain ⟨r, r0, e⟩ := F.first
  rw [e, real_inner_smul_left, mul_eq_zero, real_inner_comm]; simp [r0]

theorem zero2 {w : E} : ⟪w, b⟫_ℝ = 0 ↔ ⟪x u, w⟫_ℝ = 0 := by
  obtain ⟨r, r0, e⟩ := F.second
  rw [e, real_inner_smul_left, mul_eq_zero, real_inner_comm]; simp [r0]

/-- No ray is at a right angle to both ends. -/
theorem third (hx : BowTies.IsRays x) (h : Partner (orthGraph x) v u) (w : V) : ¬(⟪x w, a⟫_ℝ = 0 ∧ ⟪x w, b⟫_ℝ = 0) := fun ⟨k, l⟩ => by
  rw [F.zero1] at k; rw [F.zero2] at l
  have ne : ∀ y : V, ⟪x y, x w⟫_ℝ = 0 → y ≠ w := fun y o e => by rw [e, inner_self_eq_zero] at o; exact hx.ne_zero w o
  exact h.2 ⟨w, ⟨ne v k, k⟩, ⟨ne u l, l⟩⟩

/-- Rays on the first axis, on the second axis. -/
theorem on1 (hx : BowTies.IsRays x) {w : V} (k : ⟪x w, b⟫_ℝ = 0) (l : ⟪x w, c⟫_ℝ = 0) : w = v := by
  by_contra n
  obtain ⟨r, r0, e⟩ := F.first
  have := F.frame.repr (x w)
  rw [k, l, zero_smul, zero_smul, add_zero, add_zero] at this
  refine hx.not_parallel v w (Ne.symm n) (⟪x w, a⟫_ℝ * r⁻¹) ?_
  rw [e, smul_smul, inv_mul_cancel_right₀ r0]; exact this

theorem on2 (hx : BowTies.IsRays x) {w : V} (k : ⟪x w, a⟫_ℝ = 0) (l : ⟪x w, c⟫_ℝ = 0) : w = u := by
  by_contra n
  obtain ⟨r, r0, e⟩ := F.second
  have := F.frame.repr (x w)
  rw [k, l, zero_smul, zero_smul, add_zero, zero_add] at this
  refine hx.not_parallel u w (Ne.symm n) (⟪x w, b⟫_ℝ * r⁻¹) ?_
  rw [e, smul_smul, inv_mul_cancel_right₀ r0]; exact this

/-- The frame is not a base: every base has a ray on no axis. -/
theorem off (hx : BowTies.IsRays x) (h : Partner (orthGraph x) v u) : ∀ t ∈ bases (orthGraph x), ∃ w ∈ t, ¬OnAxis a b c (x w) := fun t ht => by
  by_contra k; push Not at k
  have : t ⊆ {v, u} := fun w hw => by
    rcases k w hw with ⟨k, l⟩ | ⟨k, l⟩ | k
    · simp [F.on1 hx k l]
    · simp [F.on2 hx k l]
    · exact absurd k (F.third hx h w)
  have := (Finset.card_le_card this).trans Finset.card_le_two
  rw [(mem_bases.1 ht).card_eq] at this; omega

/-- **At least four interior bases.** -/
theorem four (h : IsKS x) (p : Partner (orthGraph x) v u) : 4 ≤ (interiorBases x (bases (orthGraph x)) a b c).ncard := by
  have hx : BowTies.IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  obtain ⟨D, inj, hD⟩ := frameLemma x _ a b c (realizes hx) (uncol h) F.frame (F.off hx p)
  have fin : (interiorBases x (bases (orthGraph x)) a b c).Finite := (Finset.finite_toSet _).subset fun t ht => ht.1
  have : (Set.range D).ncard = 4 := by rw [← Set.image_univ, Set.ncard_image_of_injective _ inj]; simp
  rw [← this]
  exact Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact ⟨(hD i).1, (hD i).2.1⟩) fin

theorem sub : interiorBases x (bases (orthGraph x)) a b c ⊆ avoid (orthGraph x) v u := fun t ht =>
  Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ht.1, fun w hw => ⟨fun k => (ht.2 w hw).1 (F.zero1.2 k.2), fun k => (ht.2 w hw).2.1 (F.zero2.2 k.2)⟩⟩)

theorem le : (interiorBases x (bases (orthGraph x)) a b c).ncard ≤ (avoid (orthGraph x) v u).card := by
  rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard F.sub (Finset.finite_toSet _)

/-- A base that avoids the neighbours of both ends and is not interior has a ray in the plane of both ends. -/
theorem plane {t : Finset V} (ht : t ∈ avoid (orthGraph x) v u) (n : t ∉ interiorBases x (bases (orthGraph x)) a b c) : ∃ w ∈ t, ⟪c, x w⟫_ℝ = 0 := by
  by_contra k; push Not at k
  obtain ⟨n1, n2⟩ := avoid_ends ht
  obtain ⟨tb, hf⟩ := Finset.mem_filter.1 ht
  refine n ⟨tb, fun w hw => ⟨fun o => (hf w hw).1 ⟨fun e => n1 (e ▸ hw), F.zero1.1 o⟩, fun o => (hf w hw).2 ⟨fun e => n2 (e ▸ hw), F.zero2.1 o⟩, fun o => k w hw (by rw [real_inner_comm]; exact o)⟩⟩

end FrameOn

theorem fourInterior : FourInterior := fun x h hF v u p a b c F => by
  have hx : BowTies.IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  have f := F.four h p; have l := F.le; have t := card_avoid (square_of hx) hF p
  refine ⟨fun w ⟨r, e⟩ => F.third hx p w ?_, f, F.sub, by omega⟩
  obtain ⟨_, _, _, _, o1, o2⟩ := F.frame
  rw [e, real_inner_smul_left, real_inner_smul_left, real_inner_comm, o1, real_inner_comm, o2]; simp

theorem twelveBases : TwelveBases := fun {V} _ x S v u p w => by
  have hx := S.rays
  have t := card_avoid (square_of hx) S.flat p
  have t12 := S.twelve
  have key : ∀ a b c, FrameOn (x v) (x u) a b c → 4 ≤ (interiorBases x (bases (orthGraph x)) a b c).ncard ∧ (interiorBases x (bases (orthGraph x)) a b c).ncard ≤ (avoid (orthGraph x) v u).card := fun a b c F => ⟨F.four S.ks p, F.le⟩
  have a4 : 4 ≤ (avoid (orthGraph x) v u).card := by
    obtain ⟨a, b, c, F⟩ := exists_frame hx p
    have := key a b c F; omega
  unfold weight at w ⊢
  refine ⟨⟨p, fun a b c F => ?_⟩, by omega, fun a b c F => ⟨fun h => ?_, fun h i4 => ?_⟩⟩
  · have := key a b c F; omega
  · have := key a b c F; omega
  · have five : (avoid (orthGraph x) v u).card = 5 := by omega
    have fin : (interiorBases x (bases (orthGraph x)) a b c).Finite := (Finset.finite_toSet _).subset F.sub
    have : ((avoid (orthGraph x) v u : Set (Finset V)) \ interiorBases x (bases (orthGraph x)) a b c).ncard = 1 := by
      rw [Set.ncard_sdiff F.sub fin, Set.ncard_coe_finset]; omega
    obtain ⟨s, hs⟩ := Set.ncard_eq_one.1 this
    have ms : s ∈ (avoid (orthGraph x) v u : Set (Finset V)) \ interiorBases x (bases (orthGraph x)) a b c := by rw [hs]; rfl
    exact ⟨s, hs, F.plane (Finset.mem_coe.1 ms.1) ms.2⟩

theorem sixPaths : SixPaths := fun {V} _ x S v u p w a b c F => by
  have i4 := ((twelveBases x S v u p (by rw [w]; norm_num)).2.2 a b c F).1 w
  obtain ⟨D, q, h1, h2, h3, h4, h5, h6, h7, -⟩ := AlternatingPaths.six_alternating_paths (realizes S.rays) (uncol S.ks) F.frame (F.off S.rays p) i4
  refine ⟨D, q, h1, h2, fun i => (h3 (D i) ?_ i).2 rfl, fun i j ij => ⟨h5 i j ij, h4 i j ij⟩, h6, h7⟩
  have : D i ∈ interiorBases x (bases (orthGraph x)) a b c := by rw [← h2]; exact ⟨i, rfl⟩
  exact this.1

/-! ### The types -/

/-- The table of types, for numbers. -/
theorem type_table : ∀ k l : Fin 6, 1 ≤ k.1 → 1 ≤ l.1 → k.1 + l.1 ≤ 8 →
    (charge false false k + charge false false l = 1 ↔ (k.1 = 3 ∧ (l.1 = 4 ∨ l.1 = 5)) ∨ (l.1 = 3 ∧ (k.1 = 4 ∨ k.1 = 5))) ∧
    (charge false false k + charge false false l = 2 ↔ k.1 = 4 ∧ l.1 = 4) ∧ charge false false k + charge false false l ≤ 2 ∧
    (k.1 ≤ 4 → 2 ≤ l.1 → (charge true false k + charge false true l = 1 ↔ (k.1 = 2 ∧ l.1 = 5 ∨ k.1 = 3 ∧ l.1 = 4 ∨ k.1 = 4 ∧ l.1 = 4)) ∧
      (charge true false k + charge false true l = 2 ↔ k.1 = 3 ∧ l.1 = 5) ∧ charge true false k + charge false true l ≤ 2) := by
  intro k l; fin_cases k <;> fin_cases l <;> simp [charge]

theorem types (L : SixUntouched.LoadBound) (O : OrdinaryPairs) : Types := fun x S v u p => by
  have hF := S.flat12.flat
  have bd : ∀ w, kk (orthGraph x) w ≤ if IsShared (orthGraph x) w then 4 else 5 := fun w => by
    have h1 := HigherCounts.load_eq S.flat12 L (by rw [S.order]; norm_num) w
    rw [numBases_eq hF] at h1; split_ifs at h1 ⊢ <;> omega
  have sum : kk (orthGraph x) v + kk (orthGraph x) u ≤ 8 := by
    obtain ⟨a, b, c, F⟩ := exists_frame S.flat12.rays p
    have := (fourInterior x S.flat12.ks hF v u p a b c F).2.2.2
    have := S.flat12.twelve; omega
  have k1 := kk_ge p; have k2 := kk_ge (partner_symm p)
  have b1 := bd v; have b2 := bd u
  by_cases s : IsShared (orthGraph x) v <;> by_cases r : IsShared (orthGraph x) u
  · have o := O x S
    have e1 : kk (orthGraph x) v = 3 := by rcases o.2 v u s r p with h | h <;> unfold kk <;> omega
    have e2 : kk (orthGraph x) u = 3 := by rcases o.2 u v r s (partner_symm p) with h | h <;> unfold kk <;> omega
    simp [give, OneUnit, TwoUnits, s, r, e1, e2, charge]
  · simp only [s, r, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true] at k1 k2 b1 b2
    have t := (type_table ⟨kk (orthGraph x) v, by omega⟩ ⟨kk (orthGraph x) u, by omega⟩ k1 (by simp only; omega) sum).2.2.2 b1 k2
    simp only [give, OneUnit, TwoUnits, s, r, decide_true, decide_false, not_true, not_false_eq_true, true_and, false_and, or_false, false_or]
    exact t
  · simp only [s, r, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true] at k1 k2 b1 b2
    have t := (type_table ⟨kk (orthGraph x) u, by omega⟩ ⟨kk (orthGraph x) v, by omega⟩ k2 (by simp only; omega) (by simp only; omega)).2.2.2 b2 k1
    simp only [give, OneUnit, TwoUnits, s, r, decide_true, decide_false, not_true, not_false_eq_true, true_and, false_and, or_false, false_or]
    rw [add_comm]; exact t
  · simp only [s, r, ite_false, decide_false, Bool.false_eq_true] at k1 k2 b1 b2
    have t := type_table ⟨kk (orthGraph x) v, by omega⟩ ⟨kk (orthGraph x) u, by omega⟩ k1 k2 sum
    simp only [give, OneUnit, TwoUnits, s, r, decide_false, not_false_eq_true, true_and, false_and, or_false]
    exact ⟨t.1, t.2.1.trans ⟨fun h => Or.inl h, fun h => h.elim id fun h => ⟨h.2, h.1⟩⟩, t.2.2.1⟩

end UsefulAngles
