import OneCut.Rotate
import ForcedOne.Main

/-! # Deleting one ray and one edge: main theorems (math-model 051)

`x : V → E` is a ray-critical system of `n = Fintype.card V` rays, `without x v` its graph of right angles without `v`.
The numbers enter only as the hypotheses `ZeroNeeds Z`, `OneNeeds O`, `ZeroZeroNeeds P`, `OneZeroNeeds Q`. -/

open scoped InnerProductSpace
open TriangleRules BowTies ThreeLoose ForcedOne FifteenActive SeventeenActive

namespace OneCut

variable {V : Type} [Fintype V] {x : V → E} {Z O P Q : ℕ}

/-! ### Any numbers -/

/-- **A ray that cuts the graph costs `n ≥ Z + O - 1` rays.** -/
theorem cut_count (hx : RayCritical x) (hZ : ZeroNeeds Z) (hO : OneNeeds O) {v : V} (h : ¬(without x v).Connected) :
    Z + O ≤ Fintype.card V + 1 := by
  obtain ⟨A, B, S⟩ := sides_of_not_connected hx.ks h
  have hr := hx.ks.isRays
  have hc := S.card
  rcases S.cut_types hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := h1.card hr hZ S.left; have := h2.card hr hO S.right; omega
  · have := h1.card hr hO S.left; have := h2.card hr hZ S.right; omega

/-- **A bridge `p`-`q` of `G - v` in the base `v p q`** costs `2Z - 1`, `O + P - 1` or `O + Z - 1` rays. -/
theorem bridge_count_base (hx : RayCritical x) (hZ : ZeroNeeds Z) (hO : OneNeeds O) (hP : ZeroZeroNeeds P) {v : V}
    {p q : {w // w ≠ v}} (hpq : (without x v).Adj p q) (h : (without x v).IsBridge s(p, q))
    (vp : Orth x v p) (vq : Orth x v q) :
    2 * Z ≤ Fintype.card V + 1 ∨ O + P ≤ Fintype.card V + 1 ∨ O + Z ≤ Fintype.card V + 1 := by
  obtain ⟨A, B, S, pA, qB⟩ := sides_of_bridge h
  have hr := hx.ks.isRays
  have key : ∀ {A B : Set V} {p q : V}, v ∈ A → v ∈ B → p ∈ A → q ∈ B → q ≠ v →
      A.ncard + B.ncard = Fintype.card V + 1 → BasePart x v A B p q →
      2 * Z ≤ Fintype.card V + 1 ∨ O + P ≤ Fintype.card V + 1 ∨ O + Z ≤ Fintype.card V + 1 := by
    rintro A B p q vA vB pA qB qv hc ⟨h0, h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have := h0.card hr hZ vA; have := h1.card hr hO vB; omega
    · have := h1.card hr hO pA; have := h2.card hr hP vB qB qv.symm; omega
    · have := h0.card hr hZ vA; have := h2.card hr hZ qB; omega
  have hc := S.card
  rcases S.base_types hx hpq.2 vq vp with h | h
  · exact key S.left S.right pA qB q.2 hc h
  · exact key S.right S.left qB pA p.2 (by omega) h

/-- **A bridge `p`-`q` of `G - v` that is not in a base with `v`** costs `2P - 1`, `O + Q - 1` or `O + Z - 1` rays. -/
theorem bridge_count_apart (hx : RayCritical x) (hZ : ZeroNeeds Z) (hO : OneNeeds O) (hP : ZeroZeroNeeds P)
    (hQ : OneZeroNeeds Q) {v : V} {p q : {w // w ≠ v}} (h : (without x v).IsBridge s(p, q))
    (hv : ¬(Orth x v p ∧ Orth x v q)) :
    2 * P ≤ Fintype.card V + 1 ∨ O + Q ≤ Fintype.card V + 1 ∨ O + Z ≤ Fintype.card V + 1 := by
  obtain ⟨A, B, S, pA, qB⟩ := sides_of_bridge h
  have hr := hx.ks.isRays
  have hc := S.card
  rcases S.apart_types hx hv with ⟨h1, h2⟩ | ⟨h1, h2 | ⟨-, h2⟩⟩ | ⟨h1, h2 | ⟨-, h2⟩⟩
  · have := h1.card hr hP S.left pA p.2.symm; have := h2.card hr hP S.right qB q.2.symm; omega
  · have := h1.card hr hO S.left; have := h2.card hr hZ S.right; omega
  · have := h1.card hr hO S.left; have := h2.card hr hQ S.right qB q.2.symm; omega
  · have := h1.card hr hO S.right; have := h2.card hr hZ S.left; omega
  · have := h1.card hr hO S.right; have := h2.card hr hQ S.left pA p.2.symm; omega

/-- **Deleting a ray `v` and then any one edge `e` leaves a connected graph**, as long as `n + 1` is below each of
`2Z`, `2P`, `O + P`, `O + Q`, `O + Z`.  (`e` need not be an edge: then nothing is deleted.) -/
theorem connected_of_counts (hx : RayCritical x) (hZ : ZeroNeeds Z) (hO : OneNeeds O) (hP : ZeroZeroNeeds P)
    (hQ : OneZeroNeeds Q) (h1 : Fintype.card V + 1 < 2 * Z) (h2 : Fintype.card V + 1 < 2 * P)
    (h3 : Fintype.card V + 1 < O + P) (h4 : Fintype.card V + 1 < O + Q) (h5 : Fintype.card V + 1 < O + Z)
    (v : V) (e : Sym2 {w // w ≠ v}) : ((without x v).deleteEdges {e}).Connected := by
  have hc : (without x v).Connected := by
    by_contra h
    have := cut_count hx hZ hO h
    omega
  refine hc.preconnected.connected_deleteEdges_of_not_isBridge fun h => ?_
  induction e with | h p q =>
  have hpq : (without x v).Adj p q := h.reachable_iff_adj.1 (hc.preconnected p q)
  by_cases hv : Orth x v p ∧ Orth x v q
  · rcases bridge_count_base hx hZ hO hP hpq h hv.1 hv.2 with h | h | h <;> omega
  · rcases bridge_count_apart hx hZ hO hP hQ h hv with h | h | h <;> omega

omit [Fintype V] in
/-- The same as cycles: every right angle `p`-`q` that avoids `v` is in a cycle that avoids `v`. -/
theorem cycle_of_connected {v : V} (h : ∀ e, ((without x v).deleteEdges {e}).Connected) {p q : {w // w ≠ v}}
    (hpq : (without x v).Adj p q) :
    ∃ (u : {w // w ≠ v}) (c : (without x v).Walk u u), c.IsCycle ∧ s(p, q) ∈ c.edges := by
  by_contra hn
  push Not at hn
  exact ((SimpleGraph.isBridge_iff_forall_cycle_notMem ((without x v).mem_edgeSet.2 hpq)).2 fun u c hc => hn u c hc)
    ((h s(p, q)).preconnected p q)

/-! ### The numbers of the text, items 1 and 2 as hypotheses -/

/-- **051, section 1.**  A forced 0 needs 20 rays and a forced 1 needs 23: with at most 41 rays, deleting any ray leaves
a connected graph. -/
theorem connected_41 (hx : RayCritical x) (h20 : ZeroNeeds 20) (h23 : OneNeeds 23) (hn : Fintype.card V ≤ 41) (v : V) :
    (without x v).Connected := by
  by_contra h
  have := cut_count hx h20 h23 h
  omega

/-- **051, section 2.**  With at most 31 rays, deleting any ray and then any one edge leaves a connected graph.  Items 3
and 4 of the text are proved, not assumed. -/
theorem connected_31 (hx : RayCritical x) (h20 : ZeroNeeds 20) (h23 : OneNeeds 23) (hn : Fintype.card V ≤ 31) (v : V)
    (e : Sym2 {w // w ≠ v}) : ((without x v).deleteEdges {e}).Connected :=
  connected_of_counts hx h20 h23 (zeroZeroNeeds_of (N := 19) h20) oneZeroNeeds_ten (by omega) (by omega) (by omega)
    (by omega) (by omega) v e

/-- With at most 31 rays, every right angle that avoids `v` is in a cycle that avoids `v`. -/
theorem cycle_31 (hx : RayCritical x) (h20 : ZeroNeeds 20) (h23 : OneNeeds 23) (hn : Fintype.card V ≤ 31) {v : V}
    {p q : {w // w ≠ v}} (hpq : (without x v).Adj p q) :
    ∃ (u : {w // w ≠ v}) (c : (without x v).Walk u u), c.IsCycle ∧ s(p, q) ∈ c.edges :=
  cycle_of_connected (connected_31 hx h20 h23 hn v) hpq

/-- Through 38 rays a bridge of `G - v` is never in a base with `v` (not in the text). -/
theorem no_base_bridge_38 (hx : RayCritical x) (h20 : ZeroNeeds 20) (h23 : OneNeeds 23) (hn : Fintype.card V ≤ 38)
    {v : V} {p q : {w // w ≠ v}} (hpq : (without x v).Adj p q) (h : (without x v).IsBridge s(p, q)) :
    ¬(Orth x v p ∧ Orth x v q) := fun hv => by
  rcases bridge_count_base hx h20 h23 (zeroZeroNeeds_of (N := 19) h20) hpq h hv.1 hv.2 with h | h | h <;> omega

/-- **What is left at 32 rays** (not in the text): a bridge splits `G - v` so that one side has 23 rays with `v` and
forces 11 on `v` and its end of the bridge, and the other has 10 rays with `v` and forbids 10 there. -/
theorem bridge_32 (hx : RayCritical x) (h20 : ZeroNeeds 20) (h23 : OneNeeds 23) (hn : Fintype.card V = 32) {v : V}
    {p q : {w // w ≠ v}} (hpq : (without x v).Adj p q) (h : (without x v).IsBridge s(p, q)) :
    ∃ A B : Set V, ∃ a b : V, Sides x v A B (oneEdge a b) ∧ (a = p ∧ b = q ∨ a = q ∧ b = p) ∧
      A.ncard = 23 ∧ B.ncard = 10 ∧ AllOne x A v ∧ AllOne x A a ∧ No10 x B v b := by
  have hv := no_base_bridge_38 hx h20 h23 (by omega) hpq h
  obtain ⟨A, B, S, pA, qB⟩ := sides_of_bridge h
  have hr := hx.ks.isRays
  have hP := zeroZeroNeeds_of (N := 19) h20
  have hc := S.card
  rcases S.apart_types hx hv with ⟨h1, h2⟩ | ⟨h1, h2 | ⟨h3, h2⟩⟩ | ⟨h1, h2 | ⟨h3, h2⟩⟩
  · have := h1.card hr hP S.left pA p.2.symm; have := h2.card hr hP S.right qB q.2.symm; omega
  · have := h1.card hr h23 S.left; have := h2.card hr h20 S.right; omega
  · have := h1.card hr h23 S.left; have := h2.card hr oneZeroNeeds_ten S.right qB q.2.symm
    exact ⟨A, B, p, q, S, Or.inl ⟨rfl, rfl⟩, by omega, by omega, h1, h3, h2⟩
  · have := h1.card hr h23 S.right; have := h2.card hr h20 S.left; omega
  · have := h1.card hr h23 S.right; have := h2.card hr oneZeroNeeds_ten S.left pA p.2.symm
    exact ⟨B, A, q, p, S.symm_one, Or.inr ⟨rfl, rfl⟩, by omega, by omega, h1, h3, h2⟩

/-! ### With the searches as the only hypotheses -/

/-- Both statements from the searches at 15 and 16 active rays and `PrescribedAt17`. -/
theorem from_three_searches (hx : RayCritical x) (h : Enumeration) (h16 : OnlyOne16) (h17 : PrescribedAt17) :
    (Fintype.card V ≤ 41 → ∀ v, (without x v).Connected) ∧
      (Fintype.card V ≤ 31 → ∀ v e, ((without x v).deleteEdges {e}).Connected) :=
  ⟨connected_41 hx (zeroNeeds_twenty h h16) (oneNeeds_23 h h16 h17),
    connected_31 hx (zeroNeeds_twenty h h16) (oneNeeds_23 h h16 h17)⟩

/-- From the searches at 15 and 16 active rays: 40 and 30 rays. -/
theorem from_two_searches (hx : RayCritical x) (h : Enumeration) (h16 : OnlyOne16) :
    (Fintype.card V ≤ 40 → ∀ v, (without x v).Connected) ∧
      (Fintype.card V ≤ 30 → ∀ v e, ((without x v).deleteEdges {e}).Connected) := by
  have hZ := zeroNeeds_twenty h h16
  have hO := oneNeeds_22 h h16
  refine ⟨fun hn v => by_contra fun k => ?_, fun hn => ?_⟩
  · have := cut_count hx hZ hO k; omega
  · exact connected_of_counts hx hZ hO (zeroZeroNeeds_of (N := 19) hZ) oneZeroNeeds_ten (by omega) (by omega) (by omega)
      (by omega) (by omega)

/-- **From the search at 15 active rays alone: 38 and 29 rays.** -/
theorem from_one_search (hx : RayCritical x) (h : Enumeration) :
    (Fintype.card V ≤ 38 → ∀ v, (without x v).Connected) ∧
      (Fintype.card V ≤ 29 → ∀ v e, ((without x v).deleteEdges {e}).Connected) := by
  have hZ := zeroNeeds_19 h
  have hO := oneNeeds_21 h
  refine ⟨fun hn v => by_contra fun k => ?_, fun hn => ?_⟩
  · have := cut_count hx hZ hO k; omega
  · exact connected_of_counts hx hZ hO (zeroZeroNeeds_of (N := 18) hZ) oneZeroNeeds_ten (by omega) (by omega) (by omega)
      (by omega) (by omega)

/-- **Smallest systems, without any hypothesis**: deleting any ray leaves a connected graph. -/
theorem smallest_connected (hx : IsSmallestKS x) (v : V) : (without x v).Connected := connected_of_smallest hx v

end OneCut
