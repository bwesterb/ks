import TwoSidedRepairs.Thin
import TwoSidedRepairs.Tab
import NineRequired.Conf
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# The graph bound of 056ae section 1, and the two inequalities in whole numbers
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting NineRequired

namespace TwoSidedRepairs

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)} {κ : Type}

/-! ### The graph bound -/

/-- The graph on the bases: joined if they are in contact. -/
def conGraph (x : V → E) (v : V) (F : Finset (Finset V)) : SimpleGraph {t // t ∈ ActivePairs.pairs x v F} where
  Adj A B := InC x v A.1 B.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun A h => by obtain ⟨a, b, h⟩ := h; exact Finset.disjoint_left.1 h.disj h.memA h.memA⟩

/-- **No four pair contexts are pairwise in contact** (027b). -/
theorem conGraph_free (H : Conf x v F) : (conGraph x v F).CliqueFree 4 := by
  classical
  intro S hS
  refine H.no_4 (S := S.map (Function.Embedding.subtype _)) (fun t ht => ?_) (by rw [Finset.card_map]; exact hS.card_eq) fun A hA B hB hAB => ?_
  · obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
    have := t.2
    unfold ActivePairs.pairs at this
    unfold tou
    exact this
  · obtain ⟨A, mA, rfl⟩ := Finset.mem_map.1 hA
    obtain ⟨B, mB, rfl⟩ := Finset.mem_map.1 hB
    exact hS.isClique mA mB fun e => hAB (by rw [e])

open Classical in
/-- **The graph bound** (056ae section 1), in the form `m + b (b - 1) / 2 ≤ n (n - 1) / 2 + ⌊b² / 3⌋`, for any contacts that are determined by the
two bases they join. -/
theorem graph_bound (H : Conf x v F) {K : Finset κ} (g : κ → Finset (Finset V))
    (hg : ∀ k ∈ K, ∃ A ∈ F, ∃ B ∈ F, g k = {A, B} ∧ InC x v A B) (inj : Set.InjOn g K) :
    K.card + (ActivePairs.pairs x v F).card.choose 2 ≤ F.card.choose 2 + (ActivePairs.pairs x v F).card ^ 2 / 3 := by
  set Q := ActivePairs.pairs x v F
  have hQ : Q ⊆ F := Finset.filter_subset _ _
  let G := conGraph x v F
  have t1 := (conGraph_free H).card_edgeFinset_le
  rw [SimpleGraph.turanNumber_three, Fintype.card_coe] at t1
  -- contacts inside the pair contexts
  have k1 : (K.filter fun k => g k ⊆ Q).card ≤ G.edgeFinset.card := by
    have key : ∀ k ∈ K.filter fun k => g k ⊆ Q, ∃ e ∈ G.edgeFinset, g k = (e.toFinset.map (Function.Embedding.subtype _)) := by
      intro k hk
      obtain ⟨hk, sub⟩ := Finset.mem_filter.1 hk
      obtain ⟨A, hA, B, hB, e, c⟩ := hg k hk
      rw [e] at sub
      have a1 : A ∈ Q := sub (by simp)
      have b1 : B ∈ Q := sub (by simp)
      refine ⟨s(⟨A, a1⟩, ⟨B, b1⟩), SimpleGraph.mem_edgeFinset.2 c, ?_⟩
      rw [e]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Sym2.mem_toFinset, Sym2.mem_iff]
      constructor
      · rintro (rfl | rfl)
        exacts [⟨⟨_, a1⟩, Or.inl rfl, rfl⟩, ⟨⟨_, b1⟩, Or.inr rfl, rfl⟩]
      · rintro ⟨_, rfl | rfl, rfl⟩
        exacts [Or.inl rfl, Or.inr rfl]
    rw [← Finset.card_image_of_injOn (inj.mono fun k hk => (Finset.mem_filter.1 hk).1)]
    refine (Finset.card_le_card (t := G.edgeFinset.image fun e => e.toFinset.map (Function.Embedding.subtype _)) fun P hP => ?_).trans Finset.card_image_le
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨e, e1, e2⟩ := key k hk
    exact Finset.mem_image.2 ⟨e, e1, e2.symm⟩
  -- the others
  have k2 : (K.filter fun k => ¬g k ⊆ Q).card + Q.card.choose 2 ≤ F.card.choose 2 := by
    rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_image_of_injOn
      (inj.mono fun k hk => (Finset.mem_filter.1 hk).1), ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset (fun P hP => ?_) (Finset.powersetCard_mono hQ))
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨A, hA, B, hB, e, a, b, c⟩ := hg k (Finset.mem_filter.1 hk).1
      have ne : A ≠ B := by rintro rfl; exact Finset.disjoint_left.1 c.disj c.memA c.memA
      rw [e, Finset.mem_powersetCard]
      exact ⟨by simp [Finset.insert_subset_iff, hA, hB], Finset.card_pair ne⟩
    · rw [Finset.disjoint_left]
      intro P hP hP'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hP
      exact (Finset.mem_filter.1 hk).2 (Finset.mem_powersetCard.1 hP').1
  have := Finset.card_filter_add_card_filter_not (s := K) fun k => g k ⊆ Q
  have t2 : (K.filter fun k => g k ⊆ Q).card ≤ Q.card ^ 2 / 3 := k1.trans (by convert t1)
  omega

/-- A contact determines the bases it joins, and two different contacts join different pairs of bases. -/
theorem pair_unique (H : Conf x v F) {A B A' B' : Finset V} {a b a' b' : V} (hA : A ∈ F) (hB : B ∈ F)
    (c : Contact x v A B a b) (c' : Contact x v A' B' a' b') (h : ({A, B} : Set (Finset V)) = {A', B'}) :
    (A = A' ∧ B = B' ∧ a = a' ∧ b = b') ∨ (A = B' ∧ B = A' ∧ a = b' ∧ b = a') := by
  have bA := (H.base A hA).1
  have bB := (H.base B hB).1
  rcases Set.pair_eq_pair_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := contact_unique H.rays bA bB c c'
    exact Or.inl ⟨rfl, rfl, h1, h2⟩
  · obtain ⟨h1, h2⟩ := contact_unique H.rays bA bB c ⟨c'.disj.symm, c'.memB, c'.memA, c'.actB, c'.actA, by
      rw [real_inner_comm]; exact c'.orth⟩
    exact Or.inr ⟨rfl, rfl, h1, h2⟩

/-! ### The inequalities in whole numbers -/

section
variable {Bl : Finset V → V → V → Prop} {K : Finset κ} {a b : κ → V} {A B : κ → Finset V → Prop} {M : Finset (Finset V)}

theorem pairs_sub : ActivePairs.pairs x v F ⊆ F := by classical exact Finset.filter_subset _ _

theorem exceptional_sub : exceptional x v F Bl ⊆ ActivePairs.pairs x v F := by classical exact Finset.filter_subset _ _

theorem mem_exceptional {t : Finset V} : t ∈ exceptional x v F Bl ↔
    t ∈ F ∧ Touched x v t ∧ ∃ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 ∧ ∃ up, Lacks x v Bl t u up := by
  classical
  unfold exceptional ActivePairs.pairs
  rw [Finset.mem_filter, Finset.mem_filter, and_assoc]

/-- Repairs for exceptional pair contexts. -/
theorem exists_repairs (hM : M ⊆ exceptional x v F Bl) : ∃ u up h, Repairs x v F Bl M u up h := by
  classical
  have key : ∀ t ∈ M, ∃ q : V × Bool × V, q.1 ∈ t ∧ ⟪x v, x q.1⟫_ℝ ≠ 0 ∧ q.2.2 ∈ t ∧ ⟪x v, x q.2.2⟫_ℝ = 0 ∧
      ∀ y, Bl t q.1 y → ¬Side x v q.2.2 q.2.1 y := by
    intro t ht
    obtain ⟨-, u, hu, au, up, h, hh, h0, l⟩ := Finset.mem_filter.1 (hM ht)
    exact ⟨(u, up, h), hu, au, hh, h0, l⟩
  have : Nonempty V := ⟨v⟩
  choose! q q1 q2 q3 q4 q5 using key
  exact ⟨fun t => (q t).1, fun t => (q t).2.1, fun t => (q t).2.2,
    fun t ht => (Finset.mem_filter.1 (Finset.mem_filter.1 (hM ht)).1).1, q1, q2, q3, q4, q5⟩

open Classical in
/-- The sums over the bases: `b` pair contexts, `f` of them in `M`, `n` bases. -/
theorem cost_sum (P L B : ℝ) (hM : M ⊆ ActivePairs.pairs x v F) : ∑ t ∈ F \ M, (P - if Touched x v t then B else L) =
    (F.card - M.card) * P - (((ActivePairs.pairs x v F).card - M.card) * B + (F.card - (ActivePairs.pairs x v F).card) * L) := by
  have s2 : ActivePairs.pairs x v F ⊆ F := Finset.filter_subset _ _
  have e1 : (F \ M).filter (Touched x v) = ActivePairs.pairs x v F \ M := by
    ext t; simp only [Finset.mem_filter, Finset.mem_sdiff, ActivePairs.pairs]; tauto
  have e2 : (F \ M).filter (fun t => ¬Touched x v t) = F \ ActivePairs.pairs x v F := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, fun k => h.2 (Finset.mem_filter.1 k).2⟩,
      fun h => ⟨⟨h.1, fun k => h.2 (hM k)⟩, fun k => h.2 (Finset.mem_filter.2 ⟨h.1, k⟩)⟩⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, e1, e2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Finset.card_sdiff_of_subset hM, Finset.card_sdiff_of_subset s2, Finset.card_sdiff_of_subset (hM.trans s2),
    Nat.cast_sub (Finset.card_le_card hM), Nat.cast_sub (Finset.card_le_card s2), Nat.cast_sub (Finset.card_le_card (hM.trans s2))]

/-- **Inequality with repairs, for one table in whole numbers** (doubled): `n` bases, `b` pair contexts, `f` repairs in different ones,
`m` contacts, `E` the sum of the corrections. -/
theorem one_nat (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (N : Net x v F Bl K a b A B) (hM : M ⊆ exceptional x v F Bl)
    (h3 : M.card ≤ 3) {d : Data} {L B' C Er : ℕ} (hd : d.OK L B' C) {Γ : Fin d.m → ℝ} (hS : IsSided (fun t : Fin d.m => (d.p t : ℝ))
      (ActivePairs.width d) (ActivePairs.thr d) Γ) (hΓ : ∑ t, Γ t = Er) :
    2 * d.P + (2 * (ActivePairs.pairs x v F).card - M.card) * B' + 2 * (F.card - (ActivePairs.pairs x v F).card) * L ≤
      (2 * F.card - M.card) * d.P + 2 * K.card * C + (M.card - 1) * Er := by
  classical
  obtain ⟨u, up, h, HM⟩ := exists_repairs hM
  have sM : M ⊆ ActivePairs.pairs x v F := hM.trans (Finset.filter_subset _ _)
  have s2 : ActivePairs.pairs x v F ⊆ F := Finset.filter_subset _ _
  have c1 := Finset.card_le_card sM
  have c2 := Finset.card_le_card s2
  have := repair_one hx hF (ActivePairs.isTable hd) hS N HM (thin_three hx hF N HM h3)
  rw [cost_sum _ _ _ sM, Data.P_eq, hΓ] at this
  have : ((2 * d.P + (2 * (ActivePairs.pairs x v F).card - M.card) * B' + 2 * (F.card - (ActivePairs.pairs x v F).card) * L : ℕ) : ℝ) ≤
      (((2 * F.card - M.card) * d.P + 2 * K.card * C + (M.card - 1) * Er : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact_mod_cast this

/-- **Both gaps of one pair context repaired**, one table in whole numbers. -/
theorem both_nat (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (N : Net x v F Bl K a b A B) {t : Finset V} (ht : t ∈ ActivePairs.pairs x v F)
    (ho : Opposite x v Bl t) {d : Data} {L B' C : ℕ} (hd : d.OK L B' C) {Γ : Fin d.m → ℝ} (hS : IsSided (fun t : Fin d.m => (d.p t : ℝ))
      (ActivePairs.width d) (ActivePairs.thr d) Γ) :
    d.P + ((ActivePairs.pairs x v F).card - 1) * B' + (F.card - (ActivePairs.pairs x v F).card) * L ≤ (F.card - 1) * d.P + K.card * C := by
  classical
  have s2 : ActivePairs.pairs x v F ⊆ F := Finset.filter_subset _ _
  have tF := s2 ht
  obtain ⟨⟨u, hu, au, h, hh, h0, l1⟩, w, hw, aw, h', hh', h0', l2⟩ := ho
  have e : h' = h := separate hx (hF t tF).1 (hF t tF).2 hh' hh h0' h0
  subst e
  have := repair_both hx hF (ActivePairs.isTable hd) hS N tF hh h0 (u := fun c => if c then u else w) (fun c => by cases c <;> simp [hu, hw])
    (fun c => by cases c <;> simp [au, aw]) (fun c => by cases c; exacts [l2, l1])
  have sM : ({t} : Finset (Finset V)) ⊆ ActivePairs.pairs x v F := by simpa using ht
  rw [← Finset.sdiff_singleton_eq_erase, cost_sum _ _ _ sM, Data.P_eq, Finset.card_singleton] at this
  have c1 : 1 ≤ (ActivePairs.pairs x v F).card := Finset.card_pos.2 ⟨t, ht⟩
  have c2 := Finset.card_le_card s2
  have : ((d.P + ((ActivePairs.pairs x v F).card - 1) * B' + (F.card - (ActivePairs.pairs x v F).card) * L : ℕ) : ℝ) ≤
      (((F.card - 1) * d.P + K.card * C : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast at this ⊢
    linarith
  exact_mod_cast this
end

end TwoSidedRepairs
