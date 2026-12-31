import SixPairs.Slopes
import SixPairs.Contacts
import OneFullTriple.Compare

/-!
# Six pairs in two planes always extend: main theorems (math-model 056by)

No hypothesis is left.  Used: 027c (`NineRequired`) and 056ae with table 5 of 027b (`TwoSidedRepairs`).  Neither 056am nor 056bo is needed.

* `Cutting.IsRays x`: `x : V → E` gives nonzero vectors on different lines of ℝ³; `V` may be infinite;
* `Exchange.IsBase x t`: `t` consists of three different rays, pairwise at right angles;
* `Cutting.NoRightAngle x c`: no two different members of the set `c` are at a right angle (ALL right angles count);
* `Cutting.Forces x F v`: every set that contains `v` and has no right angle misses some base of `F` completely: `v` cannot be 1;
* `FourPairs.through F y`: the bases of `F` that contain `y`.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange NineRequired
open Cutting hiding through mem_through base_orth
open TwoSidedRepairs FourPairs

namespace SixPairs

variable {V : Type} {x : V → E} {v A B : V} {F : Finset (Finset V)}

/-- **Section 2.**  Six pairs at `A` or `B`: at most one pair context is exceptional.  Any number of other pair contexts is allowed. -/
theorem one_exceptional (N : Nine x v F A) (N' : Nine x v F B) (hAB : A ≠ B) (h6 : 6 ≤ (through F A).card + (through F B).card) :
    (exceptional x v F (Blocker x v (Rt x) F)).card ≤ 1 := by
  have R := rt_retained (x := x)
  have f := forbids_of N.forces
  have sub : (through F A).card + (through F B).card ≤ (ActivePairs.pairs x v F).card := by
    rw [← Finset.card_union_of_disjoint (through_disj N N' hAB)]
    exact Finset.card_le_card (Finset.union_subset N.through_pairs N'.through_pairs)
  by_cases h7 : 7 ≤ (ActivePairs.pairs x v F).card
  · exact (one_exceptional_of_seven N.rays N.base R f N.nine h7).1
  have e6 : (through F A).card + (through F B).card = 6 := by omega
  have k6 : (ActivePairs.pairs x v F).card = 6 := by omega
  have m := contacts_lt N N' hAB (by omega)
  rw [e6] at m
  have c6 : Nat.choose 6 2 = 15 := rfl
  have two := exceptional_le_two N.rays N.base R f N.nine
  by_contra h
  have s := (table_le_kept N.rays N.base R f N.nine subset_rfl (by omega)).2
  rw [k6, show (exceptional x v F (Blocker x v (Rt x) F)).card = 2 by omega] at s
  change 27 ≤ _ at s
  omega

/-- **The balance of section 3**, without a bound for the total: `p` bases through `A`, `q` through `B`, `e` of those through `A` exceptional; if `p > e` then
`2 p + q ≤ 8 + e`. -/
theorem balance (N : Nine x v F A) (N' : Nine x v F B) (hAB : A ≠ B)
    (h : ((through F A).filter fun t => t ∈ exceptional x v F (Blocker x v (Rt x) F)).card < (through F A).card) :
    2 * (through F A).card + (through F B).card ≤ 8 + ((through F A).filter fun t => t ∈ exceptional x v F (Blocker x v (Rt x) F)).card := by
  have c := Finset.card_filter_add_card_filter_not (s := through F A) fun t => t ∈ exceptional x v F (Blocker x v (Rt x) F)
  have g := group_bound N N'.hor hAB (T := (through F A).filter fun t => t ∉ exceptional x v F (Blocker x v (Rt x) F)) (Finset.filter_subset _ _)
    (fun t ht => (Finset.mem_filter.1 ht).2) (Finset.card_pos.1 (by omega))
  have r : F.filter (fun s => A ∉ s ∧ B ∉ s) = F \ (through F A ∪ through F B) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, mem_through]; tauto
  have sub : through F A ∪ through F B ⊆ F := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have k := Finset.card_le_card sub
  rw [r, Finset.card_sdiff_of_subset sub, Finset.card_union_of_disjoint (through_disj N N' hAB), N.nine] at g
  rw [Finset.card_union_of_disjoint (through_disj N N' hAB), N.nine] at k
  omega

theorem not_six (N : Nine x v F A) (N' : Nine x v F B) (hAB : A ≠ B) : (through F A).card + (through F B).card ≤ 5 := by
  by_contra h
  have e := one_exceptional N N' hAB (by omega)
  have b1 := balance N N' hAB
  have b2 := balance N' N hAB.symm
  have d : ((through F A).filter fun t => t ∈ exceptional x v F (Blocker x v (Rt x) F)).card +
      ((through F B).filter fun t => t ∈ exceptional x v F (Blocker x v (Rt x) F)).card ≤ 1 := by
    rw [← Finset.card_union_of_disjoint ((through_disj N N' hAB).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    refine (Finset.card_le_card fun t ht => ?_).trans e
    rcases Finset.mem_union.1 ht with h | h <;> exact (Finset.mem_filter.1 h).2
  omega

/-- **Theorem of 056by**, for a ray `v` of the system.  `x` gives different rays of ℝ³ (any number), `F` is a list of at most nine bases, `v` is a ray that cannot
be 1.  Then two different rays `A`, `B` at right angles to `v` occur at most five times together in the bases of the list. -/
theorem at_most_five (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (hf : Forces x F v) (hA : ⟪x v, x A⟫_ℝ = 0) (hB : ⟪x v, x B⟫_ℝ = 0)
    (hAB : A ≠ B) : (through F A).card + (through F B).card ≤ 5 := by
  obtain ⟨n, m⟩ := nine_miss hx hF rt_retained (forbids_of hf) h9
  exact not_six ⟨hx, fun t ht => ⟨hF t ht, m t ht⟩, hf, n, hA⟩ ⟨hx, fun t ht => ⟨hF t ht, m t ht⟩, hf, n, hB⟩ hAB

/-! ### A ray `v` that need not belong to the system -/

/-- The line of a ray. -/
noncomputable def line (hx : IsRays x) (a : V) : Projectivization ℝ E := Projectivization.mk ℝ (x a) (hx.ne_zero a)

theorem line_inj (hx : IsRays x) : Function.Injective (line hx) := fun a b h => by
  by_contra n
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
  exact hx.not_parallel b a (Ne.symm n) r hr.symm

theorem line_orth {y z : E} (hy : y ≠ 0) (hz : z ≠ 0) :
    ⟪OneFullTriple.lineVec (Projectivization.mk ℝ y hy), OneFullTriple.lineVec (Projectivization.mk ℝ z hz)⟫_ℝ = 0 ↔ ⟪y, z⟫_ℝ = 0 := by
  obtain ⟨r, r0, hr⟩ := OneFullTriple.lineVec_mk hy
  obtain ⟨s, s0, hs⟩ := OneFullTriple.lineVec_mk hz
  rw [hr, hs, real_inner_smul_left, real_inner_smul_right]
  simp [r0, s0]

/-- **Theorem of 056by.**  `v` is any nonzero vector, its ray may belong to the system or not.  "`v` cannot be 1": every set of rays without a right angle, and
without a member at a right angle to `v`, misses some base of `F` completely.  Then `A` and `B` occur at most five times together. -/
theorem at_most_five_external (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) {v : E} (hv : v ≠ 0)
    (hf : ∀ c : Set V, NoRightAngle x c → (∀ a ∈ c, ⟪v, x a⟫_ℝ ≠ 0) → ∃ t ∈ F, ∀ a ∈ t, a ∉ c) (hA : ⟪v, x A⟫_ℝ = 0) (hB : ⟪v, x B⟫_ℝ = 0) (hAB : A ≠ B) :
    (through F A).card + (through F B).card ≤ 5 := by
  let f : V ↪ Projectivization ℝ E := ⟨line hx, line_inj hx⟩
  have ort : ∀ a b, ⟪OneFullTriple.lineVec (f a), OneFullTriple.lineVec (f b)⟫_ℝ = 0 ↔ ⟪x a, x b⟫_ℝ = 0 := fun a b => line_orth _ _
  have orv : ∀ a, ⟪OneFullTriple.lineVec (Projectivization.mk ℝ v hv), OneFullTriple.lineVec (f a)⟫_ℝ = 0 ↔ ⟪v, x a⟫_ℝ = 0 := fun a => line_orth _ _
  have thr : ∀ a, (through (F.map (Finset.mapEmbedding f).toEmbedding) (f a)).card = (through F a).card := fun a => by
    have : through (F.map (Finset.mapEmbedding f).toEmbedding) (f a) = (through F a).map (Finset.mapEmbedding f).toEmbedding := by
      ext t
      simp only [mem_through, Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, h⟩; exact ⟨s, ⟨hs, (Finset.mem_map' f).1 h⟩, rfl⟩
      · rintro ⟨s, ⟨hs, h⟩, rfl⟩; exact ⟨⟨s, hs, rfl⟩, (Finset.mem_map' f).2 h⟩
    rw [this, Finset.card_map]
  rw [← thr A, ← thr B]
  refine at_most_five (v := Projectivization.mk ℝ v hv) OneFullTriple.lineVec_rays (fun t ht => ?_) (by rw [Finset.card_map]; exact h9) (fun c c1 c2 => ?_)
    ((orv A).2 hA) ((orv B).2 hB) (f.injective.ne hAB)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
    have b := hF s hs
    refine ⟨fun l hl m hm ne => ⟨ne, ?_⟩, (Finset.card_map f).trans b.card_eq⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hl)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hm)
    exact (ort _ _).2 (FourPairs.base_orth b ha hb' fun e => ne (by rw [e]))
  · obtain ⟨t, ht, m⟩ := hf {a | f a ∈ c} (fun a ha b hb n h => c1 _ ha _ hb (f.injective.ne n) ((ort _ _).2 h)) fun a ha h => by
      have h' := (orv a).2 h
      refine c1 _ c2 _ ha (fun e => ?_) h'
      rw [e, inner_self_eq_zero] at h'
      exact Projectivization.rep_nonzero _ h'
    refine ⟨t.map f, by simpa using ht, fun l hl => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hl
    exact m a ha

/-- A nonzero vector at right angles to two given ones. -/
theorem exists_common (a b : E) : ∃ v : E, v ≠ 0 ∧ ⟪v, a⟫_ℝ = 0 ∧ ⟪v, b⟫_ℝ = 0 := by
  have hd : 0 < Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E))ᗮ := by
    have h1 := (Submodule.span ℝ ({a, b} : Set E)).finrank_add_finrank_orthogonal
    have h2 := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset E)
    have h3 := Finset.card_le_two (a := a) (b := b)
    rw [Finset.coe_pair] at h2
    rw [finrank_euclideanSpace_fin] at h1
    unfold Set.finrank at h2
    omega
  have := Module.finrank_pos_iff.1 hd
  obtain ⟨⟨v, hv⟩, h0⟩ := exists_ne (0 : (Submodule.span ℝ ({a, b} : Set E))ᗮ)
  rw [Submodule.mem_orthogonal'] at hv
  exact ⟨v, fun e => h0 (Subtype.ext e), hv a (Submodule.subset_span (by simp)), hv b (Submodule.subset_span (by simp))⟩

/-- **Corollary of 056by.**  At most nine bases, two different rays `A`, `B` with at least six occurrences together (a base with both counts twice).  Then there is a
set of rays without a right angle that has a member in every base and contains neither `A` nor `B`: both can be 0 at the same time. -/
theorem both_zero (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (hAB : A ≠ B) (h6 : 6 ≤ (through F A).card + (through F B).card) :
    ∃ c : Set V, NoRightAngle x c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ A ∉ c ∧ B ∉ c := by
  obtain ⟨v, hv, vA, vB⟩ := exists_common (x A) (x B)
  by_contra hcon
  have := at_most_five_external hx hF h9 hv (fun c c1 c2 => ?_) vA vB hAB
  · omega
  · by_contra h
    push Not at h
    exact hcon ⟨c, c1, h, fun hA => c2 A hA vA, fun hB => c2 B hB vB⟩

/-! ### In the words of the text: all rays of ℝ³ -/

/-- **Theorem and corollary of 056by for vectors.**  A list of at most nine orthogonal triples of vectors of ℝ³ (they may share rays or coincide), `A`, `B` on
different lines, `v` at right angles to both.  If the number of triples with a member on the line of `A` plus the number of those with a member on the line of `B`
is at least six, then there is a colouring of ALL rays of ℝ³, no two orthogonal rays selected, in which `v` is selected, `A` and `B` are not, and exactly one ray of
every listed triple is. -/
theorem six_pairs {v A B : E} (hv : v ≠ 0) (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB : ∀ r : ℝ, B ≠ r • A) (hA : ⟪v, A⟫_ℝ = 0) (hB : ⟪v, B⟫_ℝ = 0) {n : ℕ} (hn : n ≤ 9)
    (b : Fin n → Fin 3 → E) (hb : ∀ i, TenRequired.IsBase (b i))
    (h6 : 6 ≤ {i | ∃ k, ∃ r : ℝ, b i k = r • A}.ncard + {i | ∃ k, ∃ r : ℝ, b i k = r • B}.ncard) :
    ∃ c : E → Prop, TenRequired.IsColouring c ∧ c v ∧ ¬c A ∧ ¬c B ∧ ∀ i, ∃! k, c (b i k) := by
  let L : ∀ y : E, y ≠ 0 → Projectivization ℝ E := fun y hy => Projectivization.mk ℝ y hy
  have lne : ∀ y z (hy : y ≠ 0) (hz : z ≠ 0), ⟪y, z⟫_ℝ = 0 → L y hy ≠ L z hz := by
    intro y z hy hz h e
    have := (line_orth hy hz).2 h
    change ⟪OneFullTriple.lineVec (L y hy), OneFullTriple.lineVec (L z hz)⟫_ℝ = 0 at this
    rw [e, inner_self_eq_zero] at this
    exact Projectivization.rep_nonzero _ this
  let S : Fin n → Finset (Projectivization ℝ E) := fun i => Finset.univ.image fun k => L (b i k) ((hb i).ne_zero k)
  have memS : ∀ i l, l ∈ S i ↔ ∃ k, L (b i k) ((hb i).ne_zero k) = l := fun i l => by simp [S]
  have base : ∀ i, Exchange.IsBase OneFullTriple.lineVec (S i) := by
    intro i
    refine ⟨fun l hl m hm ne => ⟨ne, ?_⟩, ?_⟩
    · obtain ⟨p, rfl⟩ := (memS i l).1 hl
      obtain ⟨q, rfl⟩ := (memS i m).1 hm
      exact (line_orth _ _).2 ((hb i).orth p q fun e => ne (by subst e; rfl))
    · rw [Finset.card_image_of_injective _ fun p q e => ?_]
      · simp
      · by_contra hne
        exact lne _ _ ((hb i).ne_zero p) ((hb i).ne_zero q) ((hb i).orth p q hne) e
  have bF : ∀ t ∈ Finset.univ.image S, Exchange.IsBase OneFullTriple.lineVec t := fun t ht => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact base i
  have cF : (Finset.univ.image S).card ≤ n := Finset.card_image_le.trans (by simp)
  have main : ¬Forces OneFullTriple.lineVec (Finset.univ.image S : Finset (Finset (Projectivization ℝ E))) (L v hv) := fun hf => by
    obtain ⟨n9, -⟩ := nine_miss OneFullTriple.lineVec_rays bF rt_retained (forbids_of hf) (cF.trans hn)
    have n' : n = 9 := by omega
    have inj : Function.Injective S := Set.injOn_univ.1 (by simpa using Finset.card_image_iff.1 (show (Finset.univ.image S).card = (Finset.univ : Finset (Fin n)).card by rw [n9]; simp [n']))
    have cnt : ∀ (y : E) (hy : y ≠ 0), {i | ∃ k, ∃ r : ℝ, b i k = r • y}.ncard = (through (Finset.univ.image S) (L y hy)).card := fun y hy => by
      rw [Set.ncard_eq_toFinset_card', ← Finset.card_image_of_injective _ inj]
      congr 1
      ext t
      simp only [Finset.mem_image, Set.mem_toFinset, Set.mem_ofPred_eq, mem_through, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨k, r, hr⟩, rfl⟩
        exact ⟨⟨i, rfl⟩, (memS i _).2 ⟨k, (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨r, hr.symm⟩⟩⟩
      · rintro ⟨⟨i, rfl⟩, h⟩
        obtain ⟨k, hk⟩ := (memS i _).1 h
        obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 hk
        exact ⟨i, ⟨k, r, hr.symm⟩, rfl⟩
    have := at_most_five OneFullTriple.lineVec_rays bF (cF.trans hn) hf (A := L A hA0) (B := L B hB0) ((line_orth _ _).2 hA) ((line_orth _ _).2 hB) fun e => by
      obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 e.symm
      exact hAB r hr.symm
    rw [cnt A hA0, cnt B hB0] at h6
    omega
  unfold Forces at main
  push Not at main
  obtain ⟨c, c1, c2, c3⟩ := main
  have no : ∀ y (hy : y ≠ 0), ⟪v, y⟫_ℝ = 0 → L y hy ∉ c := fun y hy h hc => c1 _ c2 _ hc (lne v y hv hy h) ((line_orth _ _).2 h)
  refine ⟨fun y => ∃ hy : y ≠ 0, L y hy ∈ c, ⟨fun r y hr => ?_, fun y z hy hz h => ?_⟩, ⟨hv, c2⟩, fun ⟨_, h⟩ => no A hA0 hA h, fun ⟨_, h⟩ => no B hB0 hB h, fun i => ?_⟩
  · have e : ∀ (hy : y ≠ 0) (hy' : r • y ≠ 0), L (r • y) hy' = L y hy := fun hy hy' =>
      (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨r, rfl⟩
    constructor
    · rintro ⟨h1, h2⟩
      have hy : y ≠ 0 := fun h => h1 (by rw [h, smul_zero])
      exact ⟨hy, e hy h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨smul_ne_zero hr h1, (e h1 _).symm ▸ h2⟩
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact c1 _ h1 _ h2 (lne y z hy hz h) ((line_orth hy hz).2 h)
  · obtain ⟨l, hl, lc⟩ := c3 (S i) (by simp)
    obtain ⟨k, rfl⟩ := (memS i l).1 hl
    refine ⟨k, ⟨_, lc⟩, fun q ⟨h1, h2⟩ => ?_⟩
    by_contra ne
    have h := (hb i).orth q k ne
    exact c1 _ h2 _ lc (lne _ _ h1 ((hb i).ne_zero k) h) ((line_orth h1 ((hb i).ne_zero k)).2 h)

end SixPairs
