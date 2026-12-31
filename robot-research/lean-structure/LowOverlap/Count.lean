import LowOverlap.Local
import VirtualContact.Budget
import TwoMoreLines.Contacts
import PentagonCut.Pair

/-!
# Counting: at least 29 rays, ten bases

At most one ray is in two bases, none in three; the pairs of bases without a common ray and without a right angle (`word`, ordered pairs) are at
least 16 or 12; every extra pair uses its own pairs of bases (`budget`).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LowOverlap

open EndPrices
open SharedWinner (basesAt)
open Turns (untouched)
open PentagonCut (PairExample)
open TwoMoreLines (ContactBound DisjointBases two_mul_pairs contacts)
open VirtualContact (own own_disjoint)

variable {V : Type} [Fintype V] {x : V → E} {a b : V}

local notation "𝔾" => orthGraph x
local notation "𝔹" => bases (orthGraph x)

/-- The ordered pairs of bases without a common ray and without a right angle. -/
noncomputable def word (x : V → E) : Finset (Finset V × Finset V) :=
  (bases (orthGraph x)).offDiag.filter fun p => Disjoint p.1 p.2 ∧ ∀ b ∈ p.1, ∀ c ∈ p.2, ⟪x b, x c⟫_ℝ ≠ 0

lemma untouched_le : 2 * untouched x 𝔹 ≤ (word x).card := by
  set P := ((𝔹).powersetCard 2).filter fun P => ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0 with hP
  have maps : ∀ p ∈ word x, ({p.1, p.2} : Finset (Finset V)) ∈ P := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    obtain ⟨h4, h5, h6⟩ := Finset.mem_offDiag.1 h1
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair h6⟩, ?_⟩
    · intro A hA; rcases Finset.mem_insert.1 hA with rfl | hA
      · exact h4
      · rw [Finset.mem_singleton.1 hA]; exact h5
    · intro B hB C hC hBC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB hC
      rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
      · exact absurd rfl hBC
      · exact ⟨h2, h3⟩
      · exact ⟨h2.symm, fun b hb c hc => by rw [real_inner_comm]; exact h3 c hc b hb⟩
      · exact absurd rfl hBC
  rw [Finset.card_eq_sum_card_fiberwise maps]
  have : ∀ S ∈ P, 2 ≤ ((word x).filter fun p => ({p.1, p.2} : Finset (Finset V)) = S).card := by
    intro S hS
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
    obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 h1
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.1 h4
    have mA : A ∈ 𝔹 := h3 (by simp)
    have mB : B ∈ 𝔹 := h3 (by simp)
    have k1 := h2 A (by simp) B (by simp) hAB
    have k2 := h2 B (by simp) A (by simp) hAB.symm
    have : ({(A, B), (B, A)} : Finset (Finset V × Finset V)) ⊆ (word x).filter fun p => ({p.1, p.2} : Finset (Finset V)) = {A, B} := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨mA, mB, hAB⟩, k1⟩, rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨mB, mA, hAB.symm⟩, k2⟩, Finset.pair_comm _ _⟩
    have h := Finset.card_le_card this
    rwa [Finset.card_pair fun e => hAB (congrArg Prod.fst e)] at h
  have := Finset.card_nsmul_le_sum P _ 2 this
  rw [smul_eq_mul] at this
  have e : untouched x 𝔹 = P.card := by unfold untouched; congr
  rw [e]; omega

/-- `TwoMoreLines.family_contacts`, for rays (its proof uses nothing else). -/
theorem family_contacts (h : BowTies.IsRays x) {R : Finset (Finset V)} (hR : R ⊆ 𝔹) (hd : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t)
    (hT : ∀ s ∈ R, ∀ t ∈ R, ∀ r ∈ R, s ≠ t → s ≠ r → t ≠ r → ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ r, ¬((𝔾).Adj a b ∧ (𝔾).Adj a c ∧ (𝔾).Adj b c))
    {N : ℕ} (H : ContactBound R.card N) :
    ({p ∈ R ×ˢ R | p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, (𝔾).Adj a b} : Finset (Finset V × Finset V)).card ≤ 2 * N := by
  let σ : Fin R.card ≃ R := (R.equivFin).symm
  have τ' : ∀ t : R, Nonempty (Fin 3 ≃ t.1) := fun t =>
    ⟨(t.1.equivFinOfCardEq (mem_bases.1 (hR t.2)).card_eq).symm⟩
  let τ : ∀ t : R, Fin 3 ≃ t.1 := fun t => (τ' t).some
  let f : Fin R.card → Fin 3 → V := fun i a => (τ (σ i) a).1
  have fm : ∀ i a, f i a ∈ (σ i).1 := fun i a => (τ (σ i) a).2
  have fs : ∀ i, ∀ u ∈ (σ i).1, ∃ a, f i a = u := fun i u hu => ⟨(τ (σ i)).symm ⟨u, hu⟩, by simp [f]⟩
  have sne : ∀ i j, i ≠ j → (σ i).1 ≠ (σ j).1 := fun i j hij e => hij (σ.injective (Subtype.ext e))
  have fne : ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b := fun i j hij a b e =>
    Finset.disjoint_left.1 (hd _ (σ i).2 _ (σ j).2 (sne i j hij)) (fm i a) (e ▸ fm j b)
  have hD : DisjointBases fun i a => x (f i a) := by
    refine ⟨fun i a => h.ne_zero _, fun i a b hab => ?_, fun i j hij a b r => h.not_parallel _ _ (fne i j hij a b) r, ?_⟩
    · exact (adj_of (hR (σ i).2) (fm i a) (fm i b) fun e => hab ((τ (σ i)).injective (Subtype.ext e))).2
    · rintro i j l hij hil hjl a b c ⟨h1, h2, h3⟩
      exact hT _ (σ i).2 _ (σ j).2 _ (σ l).2 (sne _ _ hij) (sne _ _ hil) (sne _ _ hjl) _ (fm i a) _ (fm j b) _ (fm l c)
        ⟨⟨fne _ _ hij _ _, h1⟩, ⟨fne _ _ hil _ _, h2⟩, ⟨fne _ _ hjl _ _, h3⟩⟩
  have h1 := H _ hD
  unfold contacts at h1
  have h2 := two_mul_pairs (fun i j : Fin R.card => ∃ a b, ⟪x (f i a), x (f j b)⟫_ℝ = 0)
    fun i j ⟨a, b, k⟩ => ⟨b, a, by rwa [real_inner_comm]⟩
  have h3 := h2.le.trans (Nat.mul_le_mul_left 2 (le_trans (le_of_eq (by congr)) h1))
  refine le_trans ?_ h3
  refine Finset.card_le_card_of_surjOn (fun p => ((σ p.1).1, (σ p.2).1)) ?_
  rintro ⟨s, t⟩ hst
  obtain ⟨hst, hne, a, ha, b, hb, hab⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hst)
  obtain ⟨hs, ht⟩ := Finset.mem_product.1 hst
  obtain ⟨i, hi⟩ := σ.surjective ⟨s, hs⟩
  obtain ⟨j, hj⟩ := σ.surjective ⟨t, ht⟩
  have ei : (σ i).1 = s := by rw [hi]
  have ej : (σ j).1 = t := by rw [hj]
  obtain ⟨a', ha'⟩ := fs i a (ei ▸ ha)
  obtain ⟨b', hb'⟩ := fs j b (ej ▸ hb)
  refine ⟨(i, j), ?_, by simp [ei, ej]⟩
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun e => hne (by rw [← ei, ← ej, e]), a', b', by rw [ha', hb']; exact hab.2⟩

/-- Pairwise disjoint bases without an external triangle: the pairs without a contact. -/
theorem word_ge (h : BowTies.IsRays x) {R : Finset (Finset V)} (hR : R ⊆ 𝔹) (hd : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t)
    (hT : ∀ s ∈ R, ∀ t ∈ R, ∀ r ∈ R, s ≠ t → s ≠ r → t ≠ r → ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ r, ¬((𝔾).Adj a b ∧ (𝔾).Adj a c ∧ (𝔾).Adj b c))
    {N : ℕ} (H : ContactBound R.card N) : R.card * R.card - R.card ≤ (word x).card + 2 * N := by
  have h1 := family_contacts h hR hd hT H
  rw [← Finset.offDiag_card]
  refine le_trans ?_ (Nat.add_le_add_left h1 _)
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro p hp
  obtain ⟨p1, p2, p3⟩ := Finset.mem_offDiag.1 hp
  have dj := hd _ p1 _ p2 p3
  rw [Finset.mem_union]
  by_cases hc : ∃ a ∈ p.1, ∃ b ∈ p.2, (𝔾).Adj a b
  · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨p1, p2⟩, p3, hc⟩)
  · refine Or.inl (Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hR p1, hR p2, p3⟩, dj, fun a ha b hb h0 => hc ⟨a, ha, b, hb, ?_, h0⟩⟩)
    rintro rfl; exact Finset.disjoint_left.1 dj ha hb

/-! ### The budget -/

/-- The pairs of bases of the extra pairs, of the rays in two bases, and `word`. -/
theorem budget (hx : Cutting.IsRays x) (cov : ∀ v, 1 ≤ numBases 𝔾 v) (h10 : (𝔹).card = 10) :
    ∑ v, ((numBases 𝔾 v : ℤ) * (numBases 𝔾 v - 1) + (2 * numBases 𝔾 v - 1) * mm 𝔾 v) + (word x).card ≤ 90 := by
  have hB : ∀ t ∈ 𝔹, Exchange.IsBase x t := fun t ht => mem_bases.1 ht
  have tot : ∑ v, ∑ u, (own x 𝔹 v u).card + (word x).card ≤ 90 := by
    have e : (𝔹).offDiag.card = 90 := by rw [Finset.offDiag_card, h10]
    rw [← e, ← Finset.sum_product', ← Finset.card_biUnion, ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.biUnion_subset.2 fun q _ => Finset.filter_subset _ _) (Finset.filter_subset _ _))
    · refine Finset.disjoint_left.2 fun p h1 h2 => ?_
      obtain ⟨q, -, h1⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨-, k1, k2, k3⟩ := Finset.mem_filter.1 h1
      obtain ⟨-, k4, k5⟩ := Finset.mem_filter.1 h2
      rcases k3 with k3 | ⟨k3, -⟩
      · exact Finset.disjoint_left.1 k4 k1 (k3 ▸ k2)
      · exact k5 _ k1 _ k2 k3.2
    · intro q _ q' _ hne
      refine Finset.disjoint_left.2 fun p h1 h2 => hne ?_
      obtain ⟨a, b⟩ := own_disjoint hx hB h1 h2; exact Prod.ext a b
  have self : ∀ v, (numBases 𝔾 v : ℤ) * (numBases 𝔾 v - 1) ≤ (own x 𝔹 v v).card := fun v => by
    have : (basesAt 𝔹 v).offDiag ⊆ own x 𝔹 v v := fun p hp => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨(mem_basesAt.1 h1).1, (mem_basesAt.1 h2).1, h3⟩, (mem_basesAt.1 h1).2, (mem_basesAt.1 h2).2, Or.inl rfl⟩
    have := Finset.card_le_card this
    rw [Finset.offDiag_card] at this
    have e : ((numBases 𝔾 v * numBases 𝔾 v - numBases 𝔾 v : ℕ) : ℤ) = (numBases 𝔾 v : ℤ) * (numBases 𝔾 v - 1) := by
      rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    rw [← e]; exact_mod_cast this
  have extr : ∀ v, ∀ u ∈ partners 𝔾 v, (numBases 𝔾 v : ℤ) + numBases 𝔾 u - 1 ≤ (own x 𝔹 v u).card := fun v u hu => by
    obtain ⟨h1, h2⟩ := partner_iff.1 (TurnsHarmonic.mem_par.1 hu)
    have : basesAt 𝔹 v ×ˢ basesAt 𝔹 u ⊆ own x 𝔹 v u := fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_product.1 hp
      obtain ⟨a1, a2⟩ := mem_basesAt.1 a
      obtain ⟨b1, b2⟩ := mem_basesAt.1 b
      have k1 : v ∉ p.2 := fun h => h2 ⟨_, b1, h, b2⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨a1, b1, fun e => k1 (e ▸ a2)⟩, a2, b2, Or.inr ⟨h1, k1, fun h => h2 ⟨_, a1, a2, h⟩⟩⟩
    have := Finset.card_le_card this
    rw [Finset.card_product] at this
    have r1 : (1:ℤ) ≤ numBases 𝔾 v := by exact_mod_cast cov v
    have r2 : (1:ℤ) ≤ numBases 𝔾 u := by exact_mod_cast cov u
    have k : (numBases 𝔾 v : ℤ) * numBases 𝔾 u ≤ (own x 𝔹 v u).card := by exact_mod_cast this
    nlinarith
  have one : ∀ v, (numBases 𝔾 v : ℤ) * (numBases 𝔾 v - 1) + ∑ u ∈ partners 𝔾 v, ((numBases 𝔾 v : ℤ) + numBases 𝔾 u - 1) ≤ ∑ u, ((own x 𝔹 v u).card : ℤ) := fun v => by
    have d1 : Disjoint ({v} : Finset V) (partners 𝔾 v) := Finset.disjoint_singleton_left.2 fun h => (TurnsHarmonic.mem_par.1 h).1.ne rfl
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({v} ∪ partners 𝔾 v)) (f := fun u => ((own x 𝔹 v u).card : ℤ))
      fun _ _ _ => Int.natCast_nonneg _
    rw [Finset.sum_union d1, Finset.sum_singleton] at this
    linarith [self v, Finset.sum_le_sum (extr v)]
  have all := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => one v
  have s1 : ∑ v, ∑ u ∈ partners 𝔾 v, (numBases 𝔾 u : ℤ) = ∑ v, (numBases 𝔾 v : ℤ) * mm 𝔾 v := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun u => partners 𝔾 u) (fun v u => by
      simp only [Finset.mem_univ, true_and, and_true, TurnsHarmonic.mem_par]; exact ⟨partner_symm, partner_symm⟩)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  have e1 : ∀ v, ∑ u ∈ partners 𝔾 v, ((numBases 𝔾 v : ℤ) + numBases 𝔾 u - 1) = (numBases 𝔾 v - 1) * mm 𝔾 v + ∑ u ∈ partners 𝔾 v, (numBases 𝔾 u : ℤ) := fun v => by
    rw [Finset.sum_congr rfl fun u _ => show (numBases 𝔾 v : ℤ) + numBases 𝔾 u - 1 = (numBases 𝔾 v - 1) + numBases 𝔾 u by ring, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    unfold mm; ring
  rw [Finset.sum_add_distrib] at all
  simp only [e1] at all
  rw [Finset.sum_add_distrib, s1] at all
  have f1 : ∑ v, ((numBases 𝔾 v : ℤ) * (numBases 𝔾 v - 1) + (2 * numBases 𝔾 v - 1) * mm 𝔾 v) =
      ∑ v, (numBases 𝔾 v : ℤ) * (numBases 𝔾 v - 1) + (∑ v, ((numBases 𝔾 v : ℤ) - 1) * mm 𝔾 v + ∑ v, (numBases 𝔾 v : ℤ) * mm 𝔾 v) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  have tot' : ∑ v, ∑ u, ((own x 𝔹 v u).card : ℤ) + (word x).card ≤ 90 := by exact_mod_cast tot
  rw [f1]; linarith

/-! ### An example with at least 29 rays -/

lemma bases_eq : Cutting.bases x = 𝔹 := by ext t; rw [Cutting.mem_bases, mem_bases]; rfl

lemma mult_eq (v : V) : PentagonCut.mult (Cutting.bases x) v = numBases 𝔾 v := by
  rw [bases_eq]; unfold PentagonCut.mult numBases basesAt; congr

variable (S : PairExample x a b) (h29 : 29 ≤ Fintype.card V)
include S

lemma rays' : BowTies.IsRays x := ⟨S.rays.ne_zero, S.rays.not_parallel⟩
lemma ten' : (𝔹).card = 10 := by rw [← bases_eq]; exact S.ten
lemma cov' (v : V) : 1 ≤ numBases 𝔾 v := by rw [← mult_eq]; exact S.covered v

lemma sum_num : ∑ v, numBases 𝔾 v = 30 := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (Finset.univ : Finset V)) (t := 𝔹) (fun v t => v ∈ t)
  unfold Finset.bipartiteAbove Finset.bipartiteBelow at this
  have e : ∑ v, numBases 𝔾 v = ∑ v, ((𝔹).filter fun t => v ∈ t).card := Finset.sum_congr rfl fun v _ => by unfold numBases basesAt; congr
  rw [e, this, Finset.sum_congr rfl fun t ht => show (Finset.univ.filter fun v => v ∈ t).card = 3 by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]; exact (mem_bases.1 ht).card_eq]
  rw [Finset.sum_const, ten' S]; rfl

lemma mm_near (v : V) : mm 𝔾 v ≤ PentagonCut.near x (Cutting.bases x) v := by
  rw [PentagonCut.near_eq S.rays (fun t ht => Cutting.mem_bases.1 ht)]
  unfold mm
  rw [Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun u hu => ?_).trans (Finset.sum_le_sum_of_subset (s := partners 𝔾 v) fun u hu => ?_)
  · have h := (partner_iff.1 (TurnsHarmonic.mem_par.1 hu)).2
    rw [← bases_eq] at h
    rw [ite_eq_right h]; exact S.covered u
  · have h := (TurnsHarmonic.mem_par.1 hu).1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1.symm, h.2⟩

lemma room₁ (v : V) : numBases 𝔾 v + mm 𝔾 v ≤ 7 := by have := S.room v; have := mm_near S v; rw [mult_eq] at *; omega
lemma room₂ (v : V) (h : v = a ∨ v = b) : numBases 𝔾 v + mm 𝔾 v ≤ 6 := by have := S.room' v h; have := mm_near S v; rw [mult_eq] at *; omega

lemma priv' {u v : V} (h : v = a ∨ v = b) (hu : (𝔾).Adj v u) : ¬IsShared 𝔾 u := by
  have : numBases 𝔾 u = 1 := by rw [← mult_eq]; exact S.priv u (by rcases h with rfl | rfl; exacts [Or.inl hu.2, Or.inr hu.2])
  unfold IsShared SharedWinner.Shared; unfold numBases at this; omega

include h29

/-- Two different rays: together in at most three bases. -/
lemma two_rays {u v : V} (h : u ≠ v) : numBases 𝔾 u + numBases 𝔾 v ≤ 3 := by
  have s := sum_num S
  have e := Finset.sum_add_sum_compl ({u, v} : Finset V) fun v => numBases 𝔾 v
  rw [Finset.sum_pair h, s] at e
  have c := Finset.card_nsmul_le_sum (({u, v} : Finset V)ᶜ) (fun v => numBases 𝔾 v) 1 fun w _ => cov' S w
  rw [Finset.card_compl, Finset.card_pair h, smul_eq_mul] at c
  omega

lemma flat' : Flat 𝔾 := fun v => by
  have h1 := cov' S v
  have s := sum_num S
  have e := Finset.sum_add_sum_compl ({v} : Finset V) fun v => numBases 𝔾 v
  rw [Finset.sum_singleton, s] at e
  have c := Finset.card_nsmul_le_sum (({v} : Finset V)ᶜ) (fun v => numBases 𝔾 v) 1 fun w _ => cov' S w
  rw [Finset.card_compl, Finset.card_singleton, smul_eq_mul] at c
  omega

lemma unique_shared {u v : V} (hu : IsShared 𝔾 u) (hv : IsShared 𝔾 v) : u = v := by
  by_contra h
  have := two_rays S h29 h
  unfold IsShared SharedWinner.Shared at hu hv; unfold numBases at this; omega

/-- A shared ray has only neighbours in one base. -/
lemma shared_nbr {u v : V} (hv : IsShared 𝔾 v) (h : (𝔾).Adj v u) : ¬IsShared 𝔾 u := fun hu => h.ne (unique_shared S h29 hv hu)

/-- No external triangle. -/
lemma no_external {s t r : Finset V} (hs : s ∈ 𝔹) (ht : t ∈ 𝔹) (d : Disjoint s t) {a b c : V} (ha : a ∈ s) (hb : b ∈ t)
    (h : (𝔾).Adj a b ∧ (𝔾).Adj a c ∧ (𝔾).Adj b c) (_ : c ∈ r) : False := by
  have m : ({a, b, c} : Finset V) ∈ 𝔹 := mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 h)
  have d := Finset.disjoint_left.1 d
  have h1 : IsShared 𝔾 a := TurnsHarmonic.shared_of_two hs m (fun e => d (a := b) (by rw [e]; simp) hb) ha (by simp)
  have h2 : IsShared 𝔾 b := TurnsHarmonic.shared_of_two ht m (fun e => d ha (by rw [e]; simp)) hb (by simp)
  exact h.1.ne (unique_shared S h29 h1 h2)

/-- **At least 16 or 12 ordered pairs of bases without a common ray and without a right angle.** -/
theorem word_big (H9 : ContactBound 9 30) (H10 : ContactBound 10 37) :
    ((∀ v, ¬IsShared 𝔾 v) → 16 ≤ (word x).card) ∧ ((∃ v, IsShared 𝔾 v) → 12 ≤ (word x).card) := by
  have dj : ∀ {s t : Finset V}, s ∈ 𝔹 → t ∈ 𝔹 → s ≠ t → (∀ v, v ∈ s → v ∈ t → ¬IsShared 𝔾 v) → Disjoint s t := fun hs ht hst h =>
    Finset.disjoint_left.2 fun v h1 h2 => h v h1 h2 (TurnsHarmonic.shared_of_two hs ht hst h1 h2)
  constructor
  · intro h
    have d : ∀ s ∈ 𝔹, ∀ t ∈ 𝔹, s ≠ t → Disjoint s t := fun s hs t ht hst => dj hs ht hst fun v _ _ => h v
    have := word_ge (rays' S) (R := 𝔹) subset_rfl d (fun s hs t ht r hr hst _ _ a ha b hb c hc k => no_external S h29 hs ht (d s hs t ht hst) ha hb k hc)
      (N := 37) (by rw [ten' S]; exact H10)
    rw [ten' S] at this; omega
  · rintro ⟨w, hw⟩
    obtain ⟨t₀, h0⟩ : ∃ t, t ∈ basesAt 𝔹 w := Finset.card_pos.1 (by unfold IsShared SharedWinner.Shared at hw; omega)
    have h0' := mem_basesAt.1 h0
    have two : (basesAt 𝔹 w).card = 2 := by
      have := flat' S h29 w; unfold numBases at this; unfold IsShared SharedWinner.Shared at hw; omega
    have cR : ((𝔹).erase t₀).card = 9 := by rw [Finset.card_erase_of_mem h0'.1, ten' S]
    have d : ∀ s ∈ (𝔹).erase t₀, ∀ t ∈ (𝔹).erase t₀, s ≠ t → Disjoint s t := fun s hs t ht hst => by
      obtain ⟨s0, s1⟩ := Finset.mem_erase.1 hs
      obtain ⟨t0, t1⟩ := Finset.mem_erase.1 ht
      refine dj s1 t1 hst fun v v1 v2 hv => ?_
      obtain rfl := unique_shared S h29 hv hw
      have : ({s, t, t₀} : Finset (Finset V)) ⊆ basesAt 𝔹 v := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        exacts [mem_basesAt.2 ⟨s1, v1⟩, mem_basesAt.2 ⟨t1, v2⟩, h0]
      have := Finset.card_le_card this
      rw [Finset.card_eq_three.2 ⟨s, t, t₀, hst, s0, t0, rfl⟩, two] at this; omega
    have := word_ge (rays' S) (R := (𝔹).erase t₀) (Finset.erase_subset _ _) d (fun s hs t ht r hr hst _ _ a ha b hb c hc k =>
      no_external S h29 (Finset.mem_of_mem_erase hs) (Finset.mem_of_mem_erase ht) (d s hs t ht hst) ha hb k hc) (N := 30) (by rw [cR]; exact H9)
    rw [cR] at this; omega

end LowOverlap
