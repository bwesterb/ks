import TwelveUnknown.Angles
import CriticalFields.Motion

/-! # Controls

* `table_values`: the bounds in the table of 072g, and 32 for thirteen;
* `six_passes`: the exceptional six passes the conditions and the tests, so it cannot be left out of the table;
* `loose_pair_exists`: a system of 36 rays that contains a pair of loose bases joined by one right angle (the six rays that turn in 049c), with all four contacts forced
  to one: the exceptional case is a real pattern, though not one on at most 31 rays;
* `outgoing_projection`, `incoming_not_projection`: 072h section 1 says "incoming" where it must be "outgoing". -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace TwelveUnknown.Examples

theorem table_values : (List.range 14).map cost = [1, 1, 1, 2, 2, 4, 4, 4, 8, 16, 16, 16, 32, 32] := by decide

/-! ### The six passes the tests -/

/-- The marked graph of the six. -/
def sixM : Marked (Fin 6) where
  G := SimpleGraph.fromRel fun i j => (i, j) ∈ [((4 : Fin 6), (1 : Fin 6)), (4, 2), (1, 2), (5, 0), (5, 3), (0, 3), (4, 5)]
  mark i := i ∈ [(0 : Fin 6), 1, 2, 3]
  cross _ _ := False

theorem six_adj (i j : Fin 6) : sixM.G.Adj i j ↔ edge six i j = true := by
  have : ∀ i j : Fin 6, (i ≠ j ∧ ((i, j) ∈ [((4 : Fin 6), (1 : Fin 6)), (4, 2), (1, 2), (5, 0), (5, 3), (0, 3), (4, 5)] ∨
    (j, i) ∈ [((4 : Fin 6), (1 : Fin 6)), (4, 2), (1, 2), (5, 0), (5, 3), (0, 3), (4, 5)])) ↔ edge six i j = true := by decide
  exact (SimpleGraph.fromRel_adj _ _ _).trans (this i j)

theorem six_is : IsSix sixM :=
  ⟨Equiv.refl _, fun i j => (six_adj i j).trans edge_iff, fun _ => Iff.rfl, fun _ _ => by simp [sixM]⟩

theorem six_passes : sixM.Shape ∧ sixM.Tests 6 ∧ IsSix sixM := by
  have T : ∀ a b c, sixM.Tri a b c ↔ edge six a b = true ∧ edge six a c = true ∧ edge six b c = true := fun a b c => by
    unfold Marked.Tri; rw [six_adj, six_adj, six_adj]
  have M : ∀ i, sixM.mark i ↔ i ∈ [(0 : Fin 6), 1, 2, 3] := fun _ => Iff.rfl
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun v => Or.inl ?_, ?_, ?_⟩,
    ⟨fun v => ⟨{i | i ∈ [(0 : Fin 6), 1, 2, 3]}, ⟨fun _ h => h, fun _ _ h => h.elim, ?_⟩, ?_⟩, by omega, by omega, by omega, by omega, by omega⟩, six_is⟩
  · -- connected: everything is joined to 4 by a path of length at most 2
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨4, fun w => ?_⟩
    have : ∀ w : Fin 6, w = 4 ∨ edge six 4 w = true ∨ (edge six 4 5 = true ∧ edge six 5 w = true) := by decide
    rcases this w with rfl | h | ⟨h, h'⟩
    · rfl
    · exact ((six_adj _ _).2 h).reachable
    · exact ((six_adj _ _).2 h).reachable.trans ((six_adj _ _).2 h').reachable
  · simp only [six_adj]; decide
  · simp only [six_adj]; decide
  · simp only [six_adj, M]; decide
  · simp only [T]; revert v; decide
  · simp only [T, M]; decide
  · simp only [M]; decide
  · rintro ⟨S, hS⟩
    have h4 : (4 : Fin 6) ∈ S := by
      rcases hS.bases 4 1 2 ((T _ _ _).2 (by decide)) (Set.notMem_empty _) (Set.notMem_empty _) (Set.notMem_empty _) with h | h | h
      exacts [h, absurd (show (1 : Fin 6) ∈ [(0 : Fin 6), 1, 2, 3] by decide) (hS.avoid _ h).1, absurd (show (2 : Fin 6) ∈ [(0 : Fin 6), 1, 2, 3] by decide) (hS.avoid _ h).1]
    have h5 : (5 : Fin 6) ∈ S := by
      rcases hS.bases 5 0 3 ((T _ _ _).2 (by decide)) (Set.notMem_empty _) (Set.notMem_empty _) (Set.notMem_empty _) with h | h | h
      exacts [h, absurd (show (0 : Fin 6) ∈ [(0 : Fin 6), 1, 2, 3] by decide) (hS.avoid _ h).1, absurd (show (3 : Fin 6) ∈ [(0 : Fin 6), 1, 2, 3] by decide) (hS.avoid _ h).1]
    exact hS.indep 4 h4 5 h5 ((six_adj _ _).2 (by decide))
  · -- without a vertex of one base, take the axis of the other
    have key : ∀ (v k : Fin 6), k ∉ [(0 : Fin 6), 1, 2, 3] → k ≠ v → (∀ a b c : Fin 6, (edge six a b = true ∧ edge six a c = true ∧ edge six b c = true) → a ≠ v → b ≠ v → c ≠ v →
        a = k ∨ b = k ∨ c = k) → ∃ S, sixM.Fits {i | i ∈ [(0 : Fin 6), 1, 2, 3]} {v} S := fun v k h1 h2 h3 =>
      ⟨{k}, by rintro _ rfl; exact ⟨h1, h2⟩, by rintro _ rfl _ rfl a; exact a.ne rfl, fun a b c t => h3 a b c ((T _ _ _).1 t), fun _ _ h => h.elim⟩
    by_cases h : v = 4 ∨ v = 1 ∨ v = 2
    · exact key v 5 (by decide) (by rintro rfl; revert h; decide) (by revert v; decide)
    · exact key v 4 (by decide) (fun e => h (Or.inl e.symm)) (by revert v; decide)

/-! ### A pair of loose bases in a system of 36 rays -/

/-- In an uncolourable system the condition that the contacts are forced to one follows from the pattern. -/
theorem forced_of_pattern {V : Type} {x : V → E} {f g : Fin 3 → V} {p q s t : V} (hx : IsKS x)
    (h : (∀ c, IsColouring x (sixSet f g)ᶜ c → p ∈ c ∧ q ∈ c ∧ s ∈ c ∧ t ∈ c) → LoosePair x f g p q s t)
    (F : LooseBase x f ![g 0, p, q]) (G : LooseBase x g ![f 0, s, t]) (ap : ∀ i j, f i ≠ g j) : LoosePair x f g p q s t := by
  refine h fun c hc => ?_
  have hr := hx.isRays
  -- `u 1` or `u 2` of one base and the axis of the other
  have key : ∀ {u w z z' : Fin 3 → V}, LooseBase x u z → LooseBase x w z' → (∀ i j, u i ≠ w j) → sixSet u w = sixSet f g → z' 0 = u 0 → ∀ k : Fin 3, k ≠ 0 → z k ∈ c := by
    intro u w z z' U W ap eq z0 k k0
    by_contra hz
    rw [← eq] at hc
    have out : ∀ v ∈ sixSet u w, v ∉ c := fun v hv h => hc.subset h hv
    have n0 : ¬(orthGraph x).Adj (u k) (w 0) := fun a => by
      rcases W.only 0 _ a.symm with ⟨j, hj⟩ | hj
      exacts [ap k j hj, k0 (U.inj (hj.trans z0))]
    have C := extend (B := sixSet u w) (S := {u k, w 0}) hr hc (by rintro _ (rfl | rfl); exacts [Or.inl ⟨k, rfl⟩, Or.inr ⟨0, rfl⟩])
      (by rintro _ (rfl | rfl) _ (rfl | rfl) a; exacts [a.1 rfl, n0 a, n0 a.symm, a.1 rfl])
      (by
        rintro _ (rfl | rfl) d hd a
        · rcases U.only k d a with ⟨j, rfl⟩ | rfl
          exacts [out _ (Or.inl ⟨j, rfl⟩) hd, hz hd]
        · rcases W.only 0 d a with ⟨j, rfl⟩ | rfl
          exacts [out _ (Or.inr ⟨j, rfl⟩) hd, out _ (Or.inl ⟨0, z0.symm⟩) hd])
      (by
        rintro T hT i (⟨m, hm⟩ | ⟨m, hm⟩) -
        · obtain ⟨l, hl⟩ := U.base hr hT hm.symm k; exact ⟨l, Or.inl hl⟩
        · obtain ⟨l, hl⟩ := W.base hr hT hm.symm 0; exact ⟨l, Or.inr hl⟩)
    rw [Set.compl_union_self] at C
    exact (isKS_iff.1 hx).2 ⟨_, C⟩
  exact ⟨key F G ap rfl rfl 1 (by decide), key F G ap rfl rfl 2 (by decide), key G F (fun i j k => ap j i k.symm) (Set.union_comm _ _) rfl 1 (by decide),
    key G F (fun i j k => ap j i k.symm) (Set.union_comm _ _) rfl 2 (by decide)⟩

open CriticalFields in
/-- The rays 34, 27, 31 and 29, 30, 35 of the 36 rays of 049c. -/
theorem loose_pair_exists : OneCut.RayCritical start36 ∧ LoosePair start36 ![34, 27, 31] ![29, 30, 35] 26 32 26 5 := by
  have J := start36_joined
  have fa : ∀ i j : Fin 3, i ≠ j → Fields.joined ((![34, 27, 31] : Fin 3 → Fin 36) i) ((![34, 27, 31] : Fin 3 → Fin 36) j) = true := by decide +kernel
  have ga : ∀ i j : Fin 3, i ≠ j → Fields.joined ((![29, 30, 35] : Fin 3 → Fin 36) i) ((![29, 30, 35] : Fin 3 → Fin 36) j) = true := by decide +kernel
  have fo : ∀ (i : Fin 3) (v : Fin 36), Fields.joined ((![34, 27, 31] : Fin 3 → Fin 36) i) v = true → (∃ j, v = (![34, 27, 31] : Fin 3 → Fin 36) j) ∨ (i = 0 ∧ v = 29) ∨
    (i = 1 ∧ v = 26) ∨ (i = 2 ∧ v = 32) := by decide +kernel
  have go : ∀ (i : Fin 3) (v : Fin 36), Fields.joined ((![29, 30, 35] : Fin 3 → Fin 36) i) v = true → (∃ j, v = (![29, 30, 35] : Fin 3 → Fin 36) j) ∨ (i = 0 ∧ v = 34) ∨
    (i = 1 ∧ v = 26) ∨ (i = 2 ∧ v = 5) := by decide +kernel
  have fi : Function.Injective (![34, 27, 31] : Fin 3 → Fin 36) := by decide
  have gi : Function.Injective (![29, 30, 35] : Fin 3 → Fin 36) := by decide
  have ap : ∀ i j, (![34, 27, 31] : Fin 3 → Fin 36) i ≠ (![29, 30, 35] : Fin 3 → Fin 36) j := by decide
  have no : ∀ v : Fin 36, v = 26 ∨ v = 32 ∨ v = 5 → v ∉ sixSet (![34, 27, 31] : Fin 3 → Fin 36) ![29, 30, 35] := by
    rintro v hv (⟨i, hi⟩ | ⟨i, hi⟩) <;> revert hv hi <;> revert i v <;> decide
  have mk := fun fc => (⟨fi, gi, ap, fun i j ij => (J _ _).2 (fa i j ij), fun i j ij => (J _ _).2 (ga i j ij), (J _ _).2 (by decide +kernel),
    ⟨no _ (by decide), (J _ _).2 (by decide +kernel)⟩, ⟨no _ (by decide), (J _ _).2 (by decide +kernel)⟩, ⟨no _ (by decide), (J _ _).2 (by decide +kernel)⟩,
    ⟨no _ (by decide), (J _ _).2 (by decide +kernel)⟩, fun i v a => fo i v ((J _ _).1 a), fun i v a => go i v ((J _ _).1 a), fc⟩ :
      LoosePair start36 ![34, 27, 31] ![29, 30, 35] 26 32 26 5)
  refine ⟨⟨start36_isCriticalKS.ks, start36_isCriticalKS.critical.needed⟩, forced_of_pattern start36_isCriticalKS.ks mk ⟨fi, fun i j ij => (J _ _).2 (fa i j ij), ?_, ?_, ?_⟩
    ⟨gi, fun i j ij => (J _ _).2 (ga i j ij), ?_, ?_, ?_⟩ ap⟩
  · intro i ⟨j, hj⟩; revert hj; revert i j; decide
  · intro i; rw [J]; revert i; decide +kernel
  · intro i v a
    rcases fo i v ((J _ _).1 a) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl h, Or.inr rfl, Or.inr rfl, Or.inr rfl]
  · intro i ⟨j, hj⟩; revert hj; revert i j; decide
  · intro i; rw [J]; revert i; decide +kernel
  · intro i v a
    rcases go i v ((J _ _).1 a) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl h, Or.inr rfl, Or.inr rfl, Or.inr rfl]

/-! ### The projections in 072h, section 1

At a group with perpendicular pair `a`, `b` the walk comes in on `a`, changes the slot, and goes out on `b`; the next plane has normal `n`; `a'` is the ray there at a right
angle to `b`, and the walk goes out again on the mate `b'` of `a'`. -/

theorem comp3 (r s t r' s' t' : ℝ) : ⟪(!₂[r, s, t] : E), !₂[r', s', t']⟫_ℝ = r * r' + s * s' + t * t' := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- **Corrected statement**: the next outgoing ray is the projection onto the next plane of the present **outgoing** ray. -/
theorem outgoing_projection {n b a' b' : E} (hn : n ≠ 0) (ha : a' ≠ 0) (h1 : ⟪b, a'⟫_ℝ = 0) (h2 : ⟪n, a'⟫_ℝ = 0) (h3 : ⟪n, b'⟫_ℝ = 0) (h4 : ⟪a', b'⟫_ℝ = 0) (hb : b' ≠ 0) :
    ∃ r : ℝ, b - (⟪n, b⟫_ℝ / ⟪n, n⟫_ℝ) • n = r • b' := by
  have nn : ⟪n, n⟫_ℝ ≠ 0 := fun h => hn (inner_self_eq_zero.1 h)
  have B : CosineField.IsAxes ![n, a', b'] := by
    refine ⟨fun i => by fin_cases i; exacts [hn, ha, hb], fun i j ij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact h2 | exact h3 | exact h4 | exact (real_inner_comm _ _).trans h2 | exact (real_inner_comm _ _).trans h3 |
      exact (real_inner_comm _ _).trans h4
  have li : LinearIndependent ℝ ![n, a', b'] := linearIndependent_of_ne_zero_of_inner_eq_zero B.ne_zero fun i j ij => B.orth i j ij
  obtain ⟨β, hβ⟩ : ∃ β : Module.Basis (Fin 3) ℝ E, ∀ i, β i = ![n, a', b'] i := ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp), fun i => by simp⟩
  set v := b - (⟪n, b⟫_ℝ / ⟪n, n⟫_ℝ) • n with hv
  have e := β.sum_repr v
  rw [Fin.sum_univ_three, hβ, hβ, hβ] at e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at e
  have v1 : ⟪n, v⟫_ℝ = 0 := by rw [hv, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ nn, sub_self]
  have v2 : ⟪a', v⟫_ℝ = 0 := by rw [hv, inner_sub_right, real_inner_smul_right, real_inner_comm b a', h1, real_inner_comm n a', h2]; ring
  have c0 : β.repr v 0 = 0 := by
    rw [← e, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, h2, h3] at v1
    simpa [hn] using v1
  have c1 : β.repr v 1 = 0 := by
    rw [← e, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm n a', h2, h4] at v2
    simpa [ha] using v2
  exact ⟨β.repr v 2, by rw [c0, c1, zero_smul, zero_smul, zero_add, zero_add] at e; exact e.symm⟩

/-- **The printed statement is false**: `a = (1,1,0)`, `b = (1,-1,0)`, `n = (1,0,1)`, `a' = (1,1,-1)`; `a'` is not a multiple of the projection of `a`. -/
theorem incoming_not_projection : ∃ a b n a' : E, ⟪a, b⟫_ℝ = 0 ∧ ⟪b, a'⟫_ℝ = 0 ∧ ⟪n, a'⟫_ℝ = 0 ∧ ⟪n, a⟫_ℝ ≠ 0 ∧ ⟪n, b⟫_ℝ ≠ 0 ∧ a' ≠ 0 ∧
    ∀ r : ℝ, a' ≠ r • (a - (⟪n, a⟫_ℝ / ⟪n, n⟫_ℝ) • n) := by
  refine ⟨!₂[1, 1, 0], !₂[1, -1, 0], !₂[1, 0, 1], !₂[1, 1, -1], ?_, ?_, ?_, ?_, ?_, fun h => ?_, fun r h => ?_⟩
  · rw [comp3]; norm_num
  · rw [comp3]; norm_num
  · rw [comp3]; norm_num
  · rw [comp3]; norm_num
  · rw [comp3]; norm_num
  · simpa using congrArg (fun p : E => p 0) h
  · have h0 := congrArg (fun p : E => p 0) h
    have h1 := congrArg (fun p : E => p 1) h
    rw [comp3, comp3] at h0 h1
    simp at h0 h1
    rw [← h1] at h0; norm_num at h0

end TwelveUnknown.Examples
