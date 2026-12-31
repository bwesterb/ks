import FourPairs.Count

/-!
# Section 1: at most 26 contacts (math-model 056by)

The text shows that the contacts between six pairs with labels `A`, `B` form a forest.  Here a shorter argument with the same effect: the squared cosines of the
two active rays of a pair with `v` add up to 1, those of a contact between the two groups to less than 1.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting ThreeSquares NineRequired TwoSidedRepairs FourPairs
open Exchange (IsBase)

set_option linter.unusedSectionVars false

namespace SixPairs

variable {V : Type} {x : V → E} {v A B : V} {F : Finset (Finset V)}

/-- If two vectors at a right angle to each other reach the bound 1, then `u` lies in their plane. -/
theorem in_plane {a b u : E} (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (h : ⟪a, b⟫_ℝ = 0) (h1 : 1 ≤ cosSq u a + cosSq u b) :
    u = (⟪u, a⟫_ℝ / ‖a‖ ^ 2) • a + (⟪u, b⟫_ℝ / ‖b‖ ^ 2) • b := by
  have na := norm_pos_iff.2 ha
  have nb := norm_pos_iff.2 hb
  have nu := norm_pos_iff.2 hu
  have h' : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  have key : ⟪u - ((⟪u, a⟫_ℝ / ‖a‖ ^ 2) • a + (⟪u, b⟫_ℝ / ‖b‖ ^ 2) • b), u - ((⟪u, a⟫_ℝ / ‖a‖ ^ 2) • a + (⟪u, b⟫_ℝ / ‖b‖ ^ 2) • b)⟫_ℝ =
      ‖u‖ ^ 2 * (1 - (cosSq u a + cosSq u b)) := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h, h', real_inner_comm u]
    simp only [real_inner_self_eq_norm_sq]
    unfold cosSq
    field_simp
    ring
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  refine le_antisymm ?_ real_inner_self_nonneg
  rw [key]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- **A contact between the two groups**: the squared cosines add up to less than 1. -/
theorem cos_lt (N : Nine x v F A) (N' : Nine x v F B) (hAB : A ≠ B) {a b : V} (ha : a ∈ inner' x v F A) (hb : b ∈ inner' x v F B) (h : ⟪x a, x b⟫_ℝ = 0) :
    cosSq (x v) (x a) + cosSq (x v) (x b) < 1 := by
  by_contra hc
  have e := in_plane (N.rays.ne_zero a) (N.rays.ne_zero b) (N.rays.ne_zero v) h (not_lt.1 hc)
  obtain ⟨t, ht, bt, ab⟩ := N'.mem_inner.1 hb
  have k := congrArg (fun z => ⟪z, x A⟫_ℝ) e
  simp only [inner_add_left, real_inner_smul_left, N.hor, (N.inner_orth ha).1, mul_zero, zero_add] at k
  have c0 : ⟪x v, x b⟫_ℝ / ‖x b‖ ^ 2 ≠ 0 := div_ne_zero ab (pow_ne_zero _ (norm_ne_zero_iff.2 (N.rays.ne_zero b)))
  have bA : ⟪x b, x A⟫_ℝ = 0 := (mul_eq_zero.1 k.symm).resolve_left c0
  have vb : v ≠ b := fun e => (N.base t (mem_through.1 ht).1).2 (e ▸ bt)
  exact BowTies.no_ring_of_four (bowRays N.rays) (a := v) (b := A) (c := b) (d := B) vb hAB N.hor (FourPairs.comm0 bA) (N'.inner_orth hb).1 (FourPairs.comm0 N'.hor)

theorem card_inner (N : Nine x v F A) : (inner' x v F A).card = 2 * (through F A).card := by
  rw [inner', Finset.card_biUnion N.act_disj, Finset.sum_congr rfl fun t ht => by rw [N.card_act (mem_through.1 ht).1, ite_eq_left (N.through_pairs ht)],
    Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_inner (N : Nine x v F A) : ∑ a ∈ inner' x v F A, cosSq (x v) (x a) = (through F A).card := by
  rw [inner', Finset.sum_biUnion N.act_disj]
  have : ∀ t ∈ through F A, ∑ a ∈ act x v t, cosSq (x v) (x a) = 1 := fun t ht => by
    rw [← CapCircles.base_cosSq N.rays.ne_zero (N.rays.ne_zero v) (N.base t (mem_through.1 ht).1).1, act]
    refine Finset.sum_filter_of_ne fun a _ h k => h ?_
    unfold cosSq; rw [k]; simp
  rw [Finset.sum_congr rfl this]; simp

/-- **Contacts between the pairs at `A` and the pairs at `B`**: fewer than there are pairs. -/
theorem cross_lt (N : Nine x v F A) (N' : Nine x v F B) (hAB : A ≠ B) {K : Finset (Sym2 V)}
    (hK : ∀ s ∈ K, ∃ a ∈ inner' x v F A, ∃ b ∈ inner' x v F B, s = s(a, b) ∧ ⟪x a, x b⟫_ℝ = 0) (h0 : 0 < (through F A).card + (through F B).card) :
    K.card < (through F A).card + (through F B).card := by
  have : Nonempty V := ⟨v⟩
  choose! a ha b hb e o using hK
  have ia : Set.InjOn a K := fun s hs t ht k => by
    have : b s = b t := by
      by_contra n
      have o2 := o t ht; rw [← k] at o2
      exact BowTies.no_ring_of_four (bowRays N.rays) (a := a s) (b := b s) (c := B) (d := b t) (fun e => by
        obtain ⟨-, -, -, q⟩ := N.mem_inner.1 (ha s hs); exact q (e ▸ N'.hor)) n (o s hs) (N'.inner_orth (hb s hs)).1 (FourPairs.comm0 (N'.inner_orth (hb t ht)).1) (FourPairs.comm0 o2)
    rw [e s hs, e t ht, k, this]
  have ib : Set.InjOn b K := fun s hs t ht k => by
    have : a s = a t := by
      by_contra n
      have o2 := o t ht; rw [← k] at o2
      exact BowTies.no_ring_of_four (bowRays N.rays) (a := b s) (b := a s) (c := A) (d := a t) (fun e => by
        obtain ⟨-, -, -, q⟩ := N'.mem_inner.1 (hb s hs); exact q (e ▸ N.hor)) n (FourPairs.comm0 (o s hs)) (N.inner_orth (ha s hs)).1 (FourPairs.comm0 (N.inner_orth (ha t ht)).1) o2
    rw [e s hs, e t ht, k, this]
  have sa : K.image a ⊆ inner' x v F A := Finset.image_subset_iff.2 ha
  have sb : K.image b ⊆ inner' x v F B := Finset.image_subset_iff.2 hb
  have c1 := Finset.card_le_card sa
  have c2 := Finset.card_le_card sb
  rw [Finset.card_image_of_injOn ia, card_inner N] at c1
  rw [Finset.card_image_of_injOn ib, card_inner N'] at c2
  by_contra hc
  have ea : K.image a = inner' x v F A := Finset.eq_of_subset_of_card_le sa (by rw [Finset.card_image_of_injOn ia, card_inner N]; omega)
  have eb : K.image b = inner' x v F B := Finset.eq_of_subset_of_card_le sb (by rw [Finset.card_image_of_injOn ib, card_inner N']; omega)
  have s1 := sum_inner N
  have s2 := sum_inner N'
  rw [← ea, Finset.sum_image ia] at s1
  rw [← eb, Finset.sum_image ib] at s2
  have ne : K.Nonempty := Finset.card_pos.1 (by omega)
  have lt := Finset.sum_lt_sum_of_nonempty ne fun s hs => cos_lt N N' hAB (ha s hs) (hb s hs) (o s hs)
  rw [Finset.sum_add_distrib, s1, s2, Finset.sum_const, nsmul_eq_mul, mul_one] at lt
  have : (through F A).card + (through F B).card < K.card := by exact_mod_cast lt
  omega

theorem through_disj (N : Nine x v F A) (N' : Nine x v F B) (hAB : A ≠ B) : Disjoint (through F A) (through F B) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  obtain ⟨tF, At⟩ := mem_through.1 ht
  exact hAB (separate N.rays (N.base t tF).1 (N.base t tF).2 At (mem_through.1 ht').2 N.hor N'.hor)

/-- **Section 1.**  With `s ≥ 1` pairs at `A` or `B`, the number of different contacts is less than `36 - s (s - 1) / 2 + s`; for `s = 6` at most 26.
Other pair contexts are allowed. -/
theorem contacts_lt (N : Nine x v F A) (N' : Nine x v F B) (hAB : A ≠ B) (h0 : 0 < (through F A).card + (through F B).card) :
    (kept x v (Rt x) F).card + ((through F A).card + (through F B).card).choose 2 < 36 + ((through F A).card + (through F B).card) := by
  set S := through F A ∪ through F B with hS
  have cS : S.card = (through F A).card + (through F B).card := Finset.card_union_of_disjoint (through_disj N N' hAB)
  have SF : S ⊆ F := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let C : Sym2 V → Prop := fun s => ∃ a ∈ inner' x v F A, ∃ b ∈ inner' x v F B, s = s(a, b) ∧ ⟪x a, x b⟫_ℝ = 0
  have c1 : ((kept x v (Rt x) F).filter C).card < (through F A).card + (through F B).card :=
    cross_lt N N' hAB (fun s hs => (Finset.mem_filter.1 hs).2) h0
  -- the others have a witness with a base outside the two groups
  have key : ∀ s ∈ (kept x v (Rt x) F).filter fun s => ¬C s, ∃ P ∈ Finset.powersetCard 2 F \ Finset.powersetCard 2 S, ∃ X ∈ F, ∃ Y ∈ F, ∃ a b,
      P = {X, Y} ∧ s = s(a, b) ∧ Contact x v X Y a b := by
    intro s hs
    obtain ⟨hs, nC⟩ := Finset.mem_filter.1 hs
    obtain ⟨hs, -⟩ := Finset.mem_filter.1 hs
    obtain ⟨-, a, b, rfl, X, hX, Y, hY, c⟩ := Finset.mem_filter.1 hs
    have ne : X ≠ Y := by rintro rfl; exact Finset.disjoint_left.1 c.disj c.memA c.memA
    refine ⟨{X, Y}, Finset.mem_sdiff.2 ⟨Finset.mem_powersetCard.2 ⟨by simp [Finset.insert_subset_iff, hX, hY], Finset.card_pair ne⟩, fun h => ?_⟩, X, hX, Y, hY,
      a, b, rfl, rfl, c⟩
    have sub := (Finset.mem_powersetCard.1 h).1
    have XS : X ∈ S := sub (by simp)
    have YS : Y ∈ S := sub (by simp)
    rcases Finset.mem_union.1 XS with h1 | h1 <;> rcases Finset.mem_union.1 YS with h2 | h2
    · exact Finset.disjoint_left.1 c.disj (mem_through.1 h1).2 (mem_through.1 h2).2
    · exact nC ⟨a, N.mem_inner.2 ⟨X, h1, c.memA, c.actA⟩, b, N'.mem_inner.2 ⟨Y, h2, c.memB, c.actB⟩, rfl, c.orth⟩
    · exact nC ⟨b, N.mem_inner.2 ⟨Y, h2, c.memB, c.actB⟩, a, N'.mem_inner.2 ⟨X, h1, c.memA, c.actA⟩, Sym2.eq_swap, FourPairs.comm0 c.orth⟩
    · exact Finset.disjoint_left.1 c.disj (mem_through.1 h1).2 (mem_through.1 h2).2
  choose! g g1 g2 using key
  have inj : Set.InjOn g ((kept x v (Rt x) F).filter fun s => ¬C s) := fun s hs l hl e => by
    obtain ⟨X, hX, Y, hY, a, b, e1, r1, c⟩ := g2 s hs
    obtain ⟨X', hX', Y', hY', a', b', e2, r2, c'⟩ := g2 l hl
    have : ({X, Y} : Set (Finset V)) = {X', Y'} := by
      have := congrArg (fun P : Finset (Finset V) => (P : Set (Finset V))) (e1.symm.trans (e.trans e2))
      simpa using this
    rw [r1, r2]
    rcases pair_unique ⟨N.rays, N.base⟩ hX hY c c' this with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  have c2 := Finset.card_le_card (Finset.image_subset_iff.2 g1)
  rw [Finset.card_image_of_injOn inj, Finset.card_sdiff_of_subset (Finset.powersetCard_mono SF), Finset.card_powersetCard, Finset.card_powersetCard, N.nine, cS] at c2
  have c3 : ((through F A).card + (through F B).card).choose 2 ≤ Nat.choose 9 2 := by
    rw [← cS, ← N.nine]; exact Nat.choose_le_choose 2 (Finset.card_le_card SF)
  have c4 := Finset.card_filter_add_card_filter_not (s := kept x v (Rt x) F) C
  have : Nat.choose 9 2 = 36 := rfl
  omega

end SixPairs
