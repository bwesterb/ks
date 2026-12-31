import NineTransfer.Statement
import ActiveProblem.Reduction
import TypeCosts.Costs

/-!
# Section 1 of 056ar: counting only in the bases that miss `X`

Every theorem here holds for any Kochen-Specker system, any number `T` of bases and any ray `o`; for `T = R(o) + 9` they are the statements of the text
(`Main.lean`).
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away mem_away
open TwoThreefold CommonMate HeightSupports
open ActiveProblem (mem_away)
open QuadrantSwitches (ks_cannotBeZero)

namespace NineTransfer

variable {V : Type} [Fintype V] {x : V → E} {o u v w : V}

local notation "𝔾" => orthGraph x

/-- The bases through an active ray miss `X`. -/
lemma act_away (h : Act 𝔾 o v) {t : Finset V} (ht : t ∈ bases 𝔾) (hv : v ∈ t) : t ∈ away 𝔾 o :=
  mem_away.2 ⟨ht, fun ho => h.2 ((mem_bases.1 ht).1 _ ho _ hv h.1.symm)⟩

lemma away_card : (away 𝔾 o).card + mul 𝔾 o = (bases 𝔾).card := by
  rw [add_comm]; unfold mul SixResidual.times away
  exact Finset.card_filter_add_card_filter_not _

/-- An active ray has its full multiplicity among the bases that miss `X`. -/
lemma mulAway_act (h : Act 𝔾 o v) : mulAway 𝔾 o v = mul 𝔾 v := by
  unfold mulAway mul SixResidual.times
  congr 1; ext t
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(mem_away.1 h1).1, h2⟩, fun ⟨h1, h2⟩ => ⟨act_away h h1 h2, h2⟩⟩

/-- **Two inactive rays are never in a common base that misses `X`**: uniqueness of the common perpendicular. -/
lemma one_inactive (hK : IsKS x) {t : Finset V} (ht : t ∈ away 𝔾 o) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (oa : (𝔾).Adj o a) (ob : (𝔾).Adj o b) : a = b := by
  by_contra n
  exact (mem_away.1 ht).2 (close (noSquare hK) (mem_away.1 ht).1 ha hb n oa ob)

/-- "All `R(v)` bases through `v` belong, since every context has at least two active rays": the first words of the definition of `L(v)` can be left out. -/
theorem mem_reach_text (hK : IsKS x) {P : SimpleGraph V} (_ : Act 𝔾 o v) {t : Finset V} :
    t ∈ reach 𝔾 o P v ↔ t ∈ away 𝔾 o ∧ ∃ w ∈ t, (Mate 𝔾 v w ∧ Act 𝔾 o w) ∨ P.Adj v w := by
  unfold reach
  rw [Finset.mem_filter]
  refine and_congr_right fun ht => ⟨?_, Or.inr⟩
  rintro (hv | h1)
  · have hb := (mem_away.1 ht).1
    obtain ⟨a, ha, a1, -⟩ := third hb v v
    obtain ⟨b, hb', b1, b2⟩ := third hb v a
    have no : ∀ {c}, c ∈ t → c ≠ o := fun hc e => (mem_away.1 ht).2 (e ▸ hc)
    by_cases oa : (𝔾).Adj o a
    · exact ⟨b, hb', Or.inl ⟨⟨(mem_bases.1 hb).1 _ hv _ hb' b1.symm, t, hb, hv, hb'⟩, no hb', fun ob => b2 (one_inactive hK ht hb' ha ob oa)⟩⟩
    · exact ⟨a, ha, Or.inl ⟨⟨(mem_bases.1 hb).1 _ hv _ ha a1.symm, t, hb, hv, ha⟩, no ha, oa⟩⟩
  · exact h1

lemma kF_cost {P : SimpleGraph V} (hP : Retained 𝔾 o P) (v : V) :
    kF 𝔾 o P v = ∑ w with (Mate 𝔾 v w ∧ Act 𝔾 o w) ∨ P.Adj v w, TwoThreefold.cost 𝔾 v w := by
  rw [Finset.filter_or, Finset.sum_union]
  · unfold kF
    congr 1
    · exact Finset.sum_congr rfl fun w hw => by
        unfold TwoThreefold.cost; exact (ite_eq_left (Finset.mem_filter.1 hw).2.1.2).symm
    · exact Finset.sum_congr rfl fun w hw => by
        unfold TwoThreefold.cost; exact (ite_eq_right (hP _ _ (Finset.mem_filter.1 hw).2).1.2).symm
  · rw [Finset.disjoint_left]
    exact fun w h1 h2 => (hP _ _ (Finset.mem_filter.1 h2).2).1.2 (Finset.mem_filter.1 h1).2.1.2

/-- **`|L(v)| = R(v) + k_F(v)`** for every active `v`. -/
theorem reach_card (hK : IsKS x) {P : SimpleGraph V} (hP : Retained 𝔾 o P) (h : Act 𝔾 o v) : (reach 𝔾 o P v).card = mul 𝔾 v + kF 𝔾 o P v := by
  have sq := noSquare hK
  let W : Finset V := Finset.univ.filter fun w => (Mate 𝔾 v w ∧ Act 𝔾 o w) ∨ P.Adj v w
  have hW : ∀ {w}, w ∈ W ↔ (Mate 𝔾 v w ∧ Act 𝔾 o w) ∨ P.Adj v w := by simp [W]
  have adj : ∀ {w}, w ∈ W → (𝔾).Adj v w ∧ Act 𝔾 o w := fun hw => (hW.1 hw).elim (fun h => ⟨h.1.1, h.2⟩) fun h => ⟨(hP _ _ h).1.1, (hP _ _ h).2.2⟩
  rw [kF_cost hP, ← Finset.card_filter_add_card_filter_not (s := reach 𝔾 o P v) fun t => v ∈ t]
  congr 1
  · unfold mul SixResidual.times
    congr 1; ext t
    simp only [reach, Finset.mem_filter]
    exact ⟨fun h1 => ⟨(mem_away.1 h1.1.1).1, h1.2⟩, fun h1 => ⟨⟨act_away h h1.1 h1.2, Or.inl h1.2⟩, h1.2⟩⟩
  · have e : (reach 𝔾 o P v).filter (fun t => ¬v ∈ t) = W.biUnion fun w => {t ∈ bases 𝔾 | w ∈ t ∧ v ∉ t} := by
      ext t
      simp only [reach, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨w, hw, h2⟩ := h2.resolve_left h3
        exact ⟨w, hW.2 h2, (mem_away.1 h1).1, hw, h3⟩
      · rintro ⟨w, hw, h1, h2, h3⟩
        exact ⟨⟨act_away (adj hw).2 h1 h2, Or.inr ⟨w, h2, hW.1 hw⟩⟩, h3⟩
    rw [e, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun w hw => (cost_eq sq (adj hw).1).symm
    · intro a ha b hb hab
      rw [Function.onFun, Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨ht, h1, h3⟩ := Finset.mem_filter.1 h1
      obtain ⟨-, h2, -⟩ := Finset.mem_filter.1 h2
      exact h3 (close sq ht h1 h2 hab (adj ha).1 (adj hb).1)

/-- **"The intersection `L(u) ∩ L(v)` consists exactly of the bases through `u` or `v`"**, for a pair of `F`. -/
theorem mem_reach_inter (hK : IsKS x) {P : SimpleGraph V} (hP : Retained 𝔾 o P) (h : P.Adj u v) {t : Finset V} :
    t ∈ reach 𝔾 o P u ∩ reach 𝔾 o P v ↔ t ∈ bases 𝔾 ∧ (u ∈ t ∨ v ∈ t) := by
  have sq := noSquare hK
  obtain ⟨⟨uv, nt⟩, au, av⟩ := hP _ _ h
  simp only [Finset.mem_inter, reach, Finset.mem_filter]
  constructor
  · rintro ⟨⟨ht, h1⟩, -, h2⟩
    have hb := (mem_away.1 ht).1
    refine ⟨hb, ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨a, ha, h1⟩ := h1.resolve_left hc.1
    obtain ⟨b, hb', h2⟩ := h2.resolve_left hc.2
    have ua : (𝔾).Adj u a := h1.elim (fun h => h.1.1) fun h => (hP _ _ h).1.1
    have vb : (𝔾).Adj v b := h2.elim (fun h => h.1.1) fun h => (hP _ _ h).1.1
    by_cases e : a = b
    · subst e; exact nt ⟨_, triangle uv ua vb, by simp, by simp⟩
    · exact sq u a b v (fun e => hc.1 (e ▸ hb')) (fun e => hc.2 (e ▸ ha)) ua ((mem_bases.1 hb).1 a ha b hb' e) vb.symm uv.symm
  · rintro ⟨hb, hu | hv⟩
    · have := act_away au hb hu
      exact ⟨⟨this, Or.inl hu⟩, this, Or.inr ⟨u, hu, Or.inr h.symm⟩⟩
    · have := act_away av hb hv
      exact ⟨⟨this, Or.inr ⟨v, hv, Or.inr h⟩⟩, this, Or.inl hv⟩

/-- **"Thus the sum in (1) is the union size."** -/
theorem reach_union (hK : IsKS x) {P : SimpleGraph V} (hP : Retained 𝔾 o P) (h : P.Adj u v) :
    (reach 𝔾 o P u ∪ reach 𝔾 o P v).card = kF 𝔾 o P u + kF 𝔾 o P v := by
  obtain ⟨⟨uv, nt⟩, au, av⟩ := hP _ _ h
  have inter : (reach 𝔾 o P u ∩ reach 𝔾 o P v).card = mul 𝔾 u + mul 𝔾 v := by
    unfold mul SixResidual.times
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t
      rw [mem_reach_inter hK hP h]; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]
      exact fun t h1 h2 => nt ⟨t, (Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
  have := Finset.card_union_add_card_inter (reach 𝔾 o P u) (reach 𝔾 o P v)
  rw [inter, reach_card hK hP au, reach_card hK hP av] at this
  omega

/-! ### The frame lemma for the frame of an extra pair -/

/-- The bases with no ray at a right angle to `u` or to `v`.  (Then they do not contain `u` or `v`.) -/
noncomputable def off (x : V → E) (u v : V) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => ∀ w ∈ t, ¬(orthGraph x).Adj u w ∧ ¬(orthGraph x).Adj v w

/-- **The frame lemma for an extra pair `u`, `v`**: at least four bases avoid the three planes of the frame.  If `X` is in one of these planes all of them miss `X`; in any
case at least one of them misses `X`. -/
theorem off_miss (hK : IsKS x) (uv : (𝔾).Adj u v) (nt : ¬Together 𝔾 u v) (o : V) :
    (∃ t ∈ off x u v, o ∉ t) ∧ ((⟪x o, x u⟫_ℝ = 0 ∨ ⟪x o, x v⟫_ℝ = 0 ∨ ∃ r s : ℝ, x o = r • x u + s • x v) → 4 ≤ ((off x u v).filter fun t => o ∉ t).card) := by
  have hs := SixResidual.ks_system hK
  obtain ⟨a, b, c, hf, ⟨r, hr, ea⟩, ⟨s, hs', eb⟩⟩ := exists_frame (hK.ne_zero u) (hK.ne_zero v) uv.2
  obtain ⟨g, hi, hg⟩ := frameLemma x (bases 𝔾) a b c hs.1 hs.2 hf (by
    intro w hw
    by_contra hc
    push Not at hc
    apply nt
    refine ⟨w, hw, ?_⟩
    obtain ⟨h3, h0, ho⟩ := hs.1 w hw
    obtain ⟨p, q, z, hpq, hpz, hqz, rfl⟩ := Finset.card_eq_three.1 h3
    have o1 := ho p (by simp) q (by simp) hpq
    have o2 := ho p (by simp) z (by simp) hpz
    have o3 := ho q (by simp) z (by simp) hqz
    rw [hf.inner] at o1 o2 o3
    have := axes_all (hf.ne (h0 p (by simp))) (hf.ne (h0 q (by simp))) (hf.ne (h0 z (by simp)))
      o1 o2 o3 (hc p (by simp)) (hc q (by simp)) (hc z (by simp))
    have A : ∀ m : V, ⟪x m, b⟫_ℝ = 0 ∧ ⟪x m, c⟫_ℝ = 0 → u = m := by
      rintro m ⟨h1, h2⟩
      by_contra n
      refine hK.not_parallel u m n (⟪x m, a⟫_ℝ * r) ?_
      conv_lhs => rw [hf.repr (x m), h1, h2]
      rw [zero_smul, zero_smul, add_zero, add_zero, mul_smul, ← ea]
    have B : ∀ m : V, ⟪x m, a⟫_ℝ = 0 ∧ ⟪x m, c⟫_ℝ = 0 → v = m := by
      rintro m ⟨h1, h2⟩
      by_contra n
      refine hK.not_parallel v m n (⟪x m, b⟫_ℝ * s) ?_
      conv_lhs => rw [hf.repr (x m), h1, h2]
      rw [zero_smul, zero_smul, zero_add, add_zero, mul_smul, ← eb]
    obtain ⟨h1, h2⟩ := this
    constructor
    · rcases h1 with h | h | h <;> rw [A _ h] <;> simp
    · rcases h2 with h | h | h <;> rw [B _ h] <;> simp)
  have miss : ∀ k, g k ∈ off x u v := fun k => by
    refine Finset.mem_filter.2 ⟨(hg k).1, fun w hw => ?_⟩
    obtain ⟨h1, h2, -⟩ := (hg k).2.1 w hw
    refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
    · rw [ea, real_inner_smul_right, h.symm.2, mul_zero]
    · rw [eb, real_inner_smul_right, h.symm.2, mul_zero]
  have plane : (⟪x o, a⟫_ℝ = 0 ∨ ⟪x o, b⟫_ℝ = 0 ∨ ⟪x o, c⟫_ℝ = 0) → ∀ k, o ∉ g k := fun h k ho => by
    obtain ⟨h1, h2, h3⟩ := (hg k).2.1 o ho
    tauto
  constructor
  · by_cases h : ⟪x o, a⟫_ℝ = 0 ∨ ⟪x o, b⟫_ℝ = 0 ∨ ⟪x o, c⟫_ℝ = 0
    · exact ⟨g 0, miss 0, plane h 0⟩
    · push Not at h
      obtain ⟨k, hk⟩ := exists_class h.1 h.2.1 h.2.2
      exact ⟨g k, miss k, fun ho => (hg k).2.2.1 o ho hk⟩
  · intro h
    have h' : ⟪x o, a⟫_ℝ = 0 ∨ ⟪x o, b⟫_ℝ = 0 ∨ ⟪x o, c⟫_ℝ = 0 := by
      rcases h with h | h | ⟨p, q, h⟩
      · left; rw [ea, real_inner_smul_right, h, mul_zero]
      · right; left; rw [eb, real_inner_smul_right, h, mul_zero]
      · right; right
        obtain ⟨-, -, -, -, e1, e2⟩ := hf
        rw [ea, real_inner_smul_left] at e1
        rw [eb, real_inner_smul_left] at e2
        rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left, (mul_eq_zero.1 e1).resolve_left hr, (mul_eq_zero.1 e2).resolve_left hs']
        simp
    calc 4 = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hi]; rfl
      _ ≤ _ := Finset.card_le_card fun t ht => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
        exact Finset.mem_filter.2 ⟨miss k, plane h' k⟩

/-- A base that avoids the planes and misses `X` is one of the bases outside `L(u) ∪ L(v)`. -/
theorem off_reach {P : SimpleGraph V} (hP : Retained 𝔾 o P) (h : P.Adj u v) {t : Finset V} (ht : t ∈ off x u v) (ho : o ∉ t) :
    t ∈ away 𝔾 o \ (reach 𝔾 o P u ∪ reach 𝔾 o P v) := by
  obtain ⟨hb, h1⟩ := Finset.mem_filter.1 ht
  have uv := (hP _ _ h).1.1
  have key : ∀ {a}, (∀ w ∈ t, ¬(𝔾).Adj a w) → t ∉ reach 𝔾 o P a := fun {a} h2 h3 => by
    rcases (Finset.mem_filter.1 h3).2 with ha | ⟨w, hw, h4 | h4⟩
    · obtain ⟨c, hc, c1, -⟩ := third hb a a
      exact h2 c hc ((mem_bases.1 hb).1 _ ha _ hc c1.symm)
    · exact h2 w hw h4.1.1
    · exact h2 w hw (hP _ _ h4).1.1
  refine Finset.mem_sdiff.2 ⟨mem_away.2 ⟨hb, ho⟩, fun h3 => ?_⟩
  exact (Finset.mem_union.1 h3).elim (key fun w hw => (h1 w hw).1) (key fun w hw => (h1 w hw).2)

/-- **Inequality (1), any number of bases**: `k_F(u) + k_F(v) + R(X) + 1 ≤ T` for every pair of `F`. -/
theorem pair_general (hK : IsKS x) {P : SimpleGraph V} (hP : Retained 𝔾 o P) (h : P.Adj u v) :
    kF 𝔾 o P u + kF 𝔾 o P v + mul 𝔾 o + 1 ≤ (bases 𝔾).card := by
  obtain ⟨t, h1, h2⟩ := (off_miss hK (hP _ _ h).1.1 (hP _ _ h).1.2 o).1
  have c := Finset.card_pos.2 ⟨t, off_reach hP h h1 h2⟩
  have s : reach 𝔾 o P u ∪ reach 𝔾 o P v ⊆ away 𝔾 o := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_sdiff_of_subset s, reach_union hK hP h] at c
  have := away_card (x := x) (o := o)
  omega

/-- **"If `X` lies in a coordinate plane"** (it is then in the plane of `u` and `v`, as it is at a right angle to neither): three less. -/
theorem pair_plane (hK : IsKS x) {P : SimpleGraph V} (hP : Retained 𝔾 o P) (h : P.Adj u v)
    (hX : ⟪x o, x u⟫_ℝ = 0 ∨ ⟪x o, x v⟫_ℝ = 0 ∨ ∃ r s : ℝ, x o = r • x u + s • x v) : kF 𝔾 o P u + kF 𝔾 o P v + mul 𝔾 o + 4 ≤ (bases 𝔾).card := by
  have h4 := (off_miss hK (hP _ _ h).1.1 (hP _ _ h).1.2 o).2 hX
  have s : reach 𝔾 o P u ∪ reach 𝔾 o P v ⊆ away 𝔾 o := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have c := Finset.card_le_card (show (off x u v).filter (fun t => o ∉ t) ⊆ away 𝔾 o \ (reach 𝔾 o P u ∪ reach 𝔾 o P v) from fun t ht =>
    off_reach hP h (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2)
  rw [Finset.card_sdiff_of_subset s, reach_union hK hP h] at c
  have := away_card (x := x) (o := o)
  omega

/-! ### Inequalities (2) and (3) -/

lemma kF_le_loadF {P : SimpleGraph V} (hP : Retained 𝔾 o P) (v : V) : kF 𝔾 o P v ≤ loadF 𝔾 o P v := by
  rw [kF_cost hP]
  unfold loadF
  have sub : (Finset.univ.filter fun w => (Mate 𝔾 v w ∧ Act 𝔾 o w) ∨ P.Adj v w) ⊆ Finset.univ.filter fun w => (𝔾).Adj v w := fun w hw => by
    rcases (Finset.mem_filter.1 hw).2 with h | h
    exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hP _ _ h).1.1⟩]
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (Finset.sum_le_sum_of_subset sub)
  unfold TwoThreefold.cost
  rcases (Finset.mem_filter.1 hw).2 with h | h
  · rw [ite_eq_left h.1.2, ite_eq_left h.1.2, mulAway_act h.2]
  · rw [ite_eq_right (hP _ _ h).1.2, ite_eq_right (hP _ _ h).1.2, ite_eq_left h, mulAway_act (hP _ _ h).2.2]

/-- An inactive mate `h` of `v` is counted by `loadF` with its other bases among the nine, and not by `k_F`. -/
lemma kF_drop {P : SimpleGraph V} (hP : Retained 𝔾 o P) {v h : V} (m : Mate 𝔾 v h) (oh : (𝔾).Adj o h) :
    kF 𝔾 o P v + (mulAway 𝔾 o h - 1) ≤ loadF 𝔾 o P v := by
  have e : kF 𝔾 o P v = ∑ w with (𝔾).Adj v w, if (Mate 𝔾 v w ∧ Act 𝔾 o w) ∨ P.Adj v w then TwoThreefold.cost 𝔾 v w else 0 := by
    rw [kF_cost hP, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun w _ => ⟨fun h => ⟨h.elim (fun h => h.1.1) fun h => (hP _ _ h).1.1, h⟩, fun h => h.2⟩) fun _ _ => rfl
  have hm : h ∈ Finset.univ.filter fun w => (𝔾).Adj v w := Finset.mem_filter.2 ⟨Finset.mem_univ _, m.1⟩
  have n : ¬((Mate 𝔾 v h ∧ Act 𝔾 o h) ∨ P.Adj v h) := by
    rintro (a | a)
    exacts [a.2.2 oh, (hP _ _ a).2.2.2 oh]
  rw [e]
  unfold loadF
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm, ite_eq_right n, ite_eq_left m.2]
  have : ∀ w ∈ (Finset.univ.filter fun w => (𝔾).Adj v w).erase h, (if (Mate 𝔾 v w ∧ Act 𝔾 o w) ∨ P.Adj v w then TwoThreefold.cost 𝔾 v w else 0) ≤
      if Together 𝔾 v w then mulAway 𝔾 o w - 1 else if P.Adj v w then mulAway 𝔾 o w else 0 := fun w _ => by
    unfold TwoThreefold.cost
    split_ifs with h1 h2 h3 <;> try exact Nat.zero_le _
    · rw [mulAway_act (h1.elim (fun h => h.2) fun h => (hP _ _ h).2.2)]
    · rw [mulAway_act (hP _ _ h3).2.2]
    · exact absurd (h1.resolve_right h3).1.2 h2
  have := Finset.sum_le_sum this
  omega

/-- **Inequality (2), any number of bases**: `R(v) + k_F(v) + R(X) + 4 ≤ T + ε(v)`. -/
theorem one_general (hK : IsKS x) {P : SimpleGraph V} (hP : Retained 𝔾 o P) (h : Act 𝔾 o v) :
    mul 𝔾 v + kF 𝔾 o P v + mul 𝔾 o + 4 ≤ (bases 𝔾).card + eps 𝔾 o v := by
  have a := reduced_bound hK P (fun a b h => ⟨(hP a b h).1.1, (hP a b h).2⟩) (act_symm h)
  have b := kF_le_loadF hP v
  omega

/-- **Inequality (3), any number of bases, with the last remark of section 1**: let `{v, h, w}` be a base with `h` at a right angle to `X`, `v` and `w` not, and let (2)
be an equality at `v`.  Then `h` is in just one of the bases that miss `X`, and `k_F(w) ≤ R(v) + 1`. -/
theorem slot_general (hK : IsKS x) {h : V} {P : SimpleGraph V} (hP : Retained 𝔾 o P) (hB : {v, h, w} ∈ bases 𝔾) (oh : (𝔾).Adj o h) (av : Act 𝔾 o v)
    (e : mul 𝔾 v + kF 𝔾 o P v + mul 𝔾 o + 4 = (bases 𝔾).card + 1) : mulAway 𝔾 o h = 1 ∧ kF 𝔾 o P w ≤ mul 𝔾 v + 1 := by
  have hP' : ActivePairs 𝔾 o P := fun a b h => ⟨(hP a b h).1.1, (hP a b h).2⟩
  have a := reduced_bound hK P hP' (act_symm av)
  have m : Mate 𝔾 v h := ⟨(triad hB).1, tog hB (by simp) (by simp)⟩
  have d := kF_drop hP m oh
  have e1 : eps 𝔾 o v ≤ 1 := by unfold eps; split_ifs <;> omega
  have h1 : 1 ≤ mulAway 𝔾 o h := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨act_away av hB (by simp), by simp⟩⟩
  have := ActiveProblem.load_pair_general hK P hB oh av (by omega)
  have := kF_le_loadF hP w
  exact ⟨by omega, by omega⟩

end NineTransfer
