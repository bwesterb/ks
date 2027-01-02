import TwoForests.Forests

/-! # The number of mixed frames (section 3, first half) -/

open IntegralTurns SimpleGraph

namespace TwoForests

variable {V Φ : Type} {mem : V → Φ → Prop} {σ : V → Bool}

/-- The rows (`b = true`) or the columns (`b = false`): the blocks of the rays of this side. -/
def blocks (mem : V → Φ → Prop) (σ : V → Bool) (b : Bool) : Set (Set Φ) := {B | ∃ v, σ v = b ∧ B = blockOf mem σ b v}

/-- A frame is **mixed** if it has a ray on each side. -/
def Mixed (mem : V → Φ → Prop) (σ : V → Bool) (F : Φ) : Prop := ∀ b, ∃ v, σ v = b ∧ mem v F

theorem isolated_ray {b : Bool} {v : V} (h : σ v ≠ b) {w : V ⊕ Φ} (r : (sideGraph mem σ b).Reachable (.inl v) w) : w = .inl v := by
  obtain ⟨p⟩ := r
  cases p with
  | nil => rfl
  | @cons _ u _ a _ => rcases u with u | u; exacts [a.elim, (h a.1).elim]

theorem isolated_frame {b : Bool} {F : Φ} (h : ∀ v, mem v F → σ v ≠ b) {w : V ⊕ Φ} (r : (sideGraph mem σ b).Reachable (.inr F) w) : w = .inr F := by
  obtain ⟨p⟩ := r
  cases p with
  | nil => rfl
  | @cons _ u _ a _ => rcases u with u | u; exacts [(h u a.2 a.1).elim, a.elim]

section
variable [Fintype V] [Fintype Φ] (cover : ∀ v, ∃ F, mem v F)
include cover

/-- The components of the graph of one side: its blocks, the rays of the other side, and the frames without a ray on this side. -/
theorem trees_eq (b : Bool) : trees (inc mem σ b) = (blocks mem σ b).ncard + Nat.card {v // σ v ≠ b} + Nat.card {F // ∀ v, mem v F → σ v ≠ b} := by
  classical
  have key : ∀ B : blocks mem σ b, ∃ v, σ v = b ∧ B.1 = blockOf mem σ b v := fun B => B.2
  choose r r1 r2 using key
  let f : (blocks mem σ b ⊕ {v // σ v ≠ b}) ⊕ {F // ∀ v, mem v F → σ v ≠ b} → (keptGraph (inc mem σ b)).ConnectedComponent := fun
    | .inl (.inl B) => (sideGraph mem σ b).connectedComponentMk (.inl (r B))
    | .inl (.inr v) => (sideGraph mem σ b).connectedComponentMk (.inl v.1)
    | .inr F => (sideGraph mem σ b).connectedComponentMk (.inr F.1)
  have same : ∀ v w : V, σ v = b → (sideGraph mem σ b).Reachable (.inl v) (.inl w) → blockOf mem σ b v = blockOf mem σ b w := fun v w _ h => by
    ext H; exact ⟨fun k => h.symm.trans k, fun k => h.trans k⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ((B | v) | F) ((B' | v') | F') h <;> have h := ConnectedComponent.exact h
      · have := same _ _ (r1 B) h
        rw [← r2, ← r2] at this; rw [Subtype.ext this]
      · have := isolated_ray v'.2 h.symm; exact (v'.2 (by rw [← Sum.inl.inj this]; exact r1 B)).elim
      · have := isolated_frame F'.2 h.symm; cases this
      · have := isolated_ray v.2 h; exact (v.2 (by rw [← Sum.inl.inj this]; exact r1 B')).elim
      · have := isolated_ray v.2 h; rw [Subtype.ext (Sum.inl.inj this)]
      · have := isolated_ray v.2 h; cases this
      · have := isolated_frame F.2 h; cases this
      · have := isolated_frame F.2 h; cases this
      · have := isolated_frame F.2 h; rw [Subtype.ext (Sum.inr.inj this)]
    · intro c
      have ray : ∀ v, σ v = b → ∃ x, f x = (sideGraph mem σ b).connectedComponentMk (.inl v) := fun v hv => by
        refine ⟨.inl (.inl ⟨_, v, hv, rfl⟩), ConnectedComponent.sound ?_⟩
        obtain ⟨F, hF⟩ := cover v
        have e := r2 ⟨_, v, hv, rfl⟩
        have m : F ∈ blockOf mem σ b v := (adj_side hv hF).reachable
        change blockOf mem σ b v = _ at e
        rw [e] at m
        exact Reachable.trans m (adj_side hv hF).symm.reachable
      induction c using ConnectedComponent.ind with
      | h w =>
        rcases w with v | F
        · by_cases hv : σ v = b
          · exact ray v hv
          · exact ⟨.inl (.inr ⟨v, hv⟩), rfl⟩
        · by_cases hF : ∀ v, mem v F → σ v ≠ b
          · exact ⟨.inr ⟨F, hF⟩, rfl⟩
          · push Not at hF
            obtain ⟨v, h1, h2⟩ := hF
            obtain ⟨x, hx⟩ := ray v h2
            exact ⟨x, hx.trans (ConnectedComponent.sound (adj_side h2 h1).reachable)⟩
  unfold trees
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sum, Nat.card_sum, Nat.card_coe_set_eq]

/-- **The number `M` of mixed frames**: `M + N + (number of frames) = (number of incidences) + R + S`. -/
theorem Sides.count (S : Sides mem σ) (full : ∀ F, ∃ v, mem v F) :
    Nat.card {F // Mixed mem σ F} + Fintype.card V + Fintype.card Φ = ∑ v, (framesAt mem v).card + (blocks mem σ true).ncard + (blocks mem σ false).ncard := by
  classical
  have e := fun b => euler (S.acyclic b)
  have t := fun b => trees_eq (mem := mem) (σ := σ) cover b
  have deg : ∑ v, (framesAt (inc mem σ true) v).card + ∑ v, (framesAt (inc mem σ false) v).card = ∑ v, (framesAt mem v).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases h : σ v <;> simp [framesAt, inc, h]
  have rays : Nat.card {v // σ v ≠ true} + Nat.card {v // σ v ≠ false} = Fintype.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (fun v => σ v ≠ true)]
    congr 2; ext v; simp
  have fr : Nat.card {F // ∀ v, mem v F → σ v ≠ true} + Nat.card {F // ∀ v, mem v F → σ v ≠ false} + Nat.card {F // Mixed mem σ F} = Fintype.card Φ := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_univ,
      ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1; ext F
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : ∀ v, mem v F → σ v ≠ true
      · exact Or.inl (Or.inl h1)
      by_cases h2 : ∀ v, mem v F → σ v ≠ false
      · exact Or.inl (Or.inr h2)
      push Not at h1 h2
      obtain ⟨v, a, b⟩ := h1; obtain ⟨w, c, d⟩ := h2
      exact Or.inr fun b' => by cases b'; exacts [⟨w, d, c⟩, ⟨v, b, a⟩]
    · rw [Finset.disjoint_left]
      intro F h k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h k
      rcases h with h | h
      · obtain ⟨v, a, b⟩ := k true; exact h v b a
      · obtain ⟨v, a, b⟩ := k false; exact h v b a
    · rw [Finset.disjoint_left]
      intro F h k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h k
      obtain ⟨v, a⟩ := full F
      have := h v a; have := k v a; revert this; cases σ v <;> simp_all
  have e1 := e true; have e2 := e false; have t1 := t true; have t2 := t false
  omega

omit [Fintype V] cover in
/-- **Different mixed frames are in different cells**, so `M ≤ R S`. -/
theorem Sides.le_mul [Finite V] (S : Sides mem σ) : Nat.card {F // Mixed mem σ F} ≤ (blocks mem σ true).ncard * (blocks mem σ false).ncard := by
  classical
  have fin : ∀ b, (blocks mem σ b).Finite := fun b => Set.toFinite _
  have : Finite (blocks mem σ true) := fin true
  have : Finite (blocks mem σ false) := fin false
  have m : ∀ (F : {F // Mixed mem σ F}) b, block mem σ b F.1 ∈ blocks mem σ b := fun F b => by
    obtain ⟨v, h, k⟩ := F.2 b; exact ⟨v, h, (blockOf_eq h k).symm⟩
  let f : {F // Mixed mem σ F} → blocks mem σ true × blocks mem σ false := fun F => (⟨_, m F true⟩, ⟨_, m F false⟩)
  have inj : Function.Injective f := fun F G h => by
    have h1 := congrArg (fun p => p.1.1) h; have h2 := congrArg (fun p => p.2.1) h
    exact Subtype.ext (S.cell (b := true) h1 h2)
  have := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_prod] at this

end

end TwoForests
