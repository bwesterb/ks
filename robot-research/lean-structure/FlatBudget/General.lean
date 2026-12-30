import FlatBudget.Budget
import FlatBudget.Stability

/-!
# Consequences and general forms

* `ks_budget`, `ks_stability`: for a Kochen-Specker system `x` with all its bases.
* `rule23`: 12 bases, 29 or 30 rays, `W = 2w - T`: `(right angles) - (bases) - (rays) ≥ 23`.
* `eleven_29`: eleven bases on 29 rays.
* `three_counting`: eleven bases, at most 31 rays: some ray has three neighbours that count for a base.
* `disjoint_33`: no shared rays: at least 33 extra pairs, any number of bases.
* `copies_33`: **every** Kochen-Specker system, flat or not: at least 33 pairs of places
  (ray in a base) in different bases have their rays at a right angle.
-/

open scoped InnerProductSpace

namespace FlatBudget

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)

variable {V : Type} [Fintype V]

/-- The bases of a system. -/
noncomputable abbrev bases (x : V → E) : Finset (Finset V) := (orthGraph x).cliqueFinset 3

omit [Fintype V] in
lemma ks_embedding {x : V → E} (h : IsKS x) : IsEmbedding (orthGraph x) x :=
  ⟨h.ne_zero, h.not_parallel, fun _ _ h => h.2⟩

lemma bases_clique (x : V → E) : ∀ t ∈ bases x, (orthGraph x).IsNClique 3 t :=
  fun _ ht => SimpleGraph.mem_cliqueFinset_iff.1 ht

theorem ks_budget {x : V → E} (h : IsKS x) (hF : Flat (bases x)) :
    10 ^ 7 ≤ 311048 * numExtra (orthGraph x) (bases x) + 231628 * numPairs (bases x) +
      158840 * numShared (bases x) :=
  budget x _ _ (pos_of (ks_embedding h)) (bases_clique x)
    (linear_of_embedding (ks_embedding h) (bases_clique x)) hF h.uncol

theorem ks_stability {x : V → E} (h : IsKS x) (h11 : (bases x).card = 11)
    (hd : ∀ t ∈ bases x, ∀ v ∈ t, TakeOver.deg (orthGraph x) (bases x) t v ≤ 2) :
    32 ≤ ((bases x).biUnion id).card :=
  (stability x _ _ (ks_embedding h) h11 (bases_clique x) h.uncol hd).2

/-- Eleven bases on 29 rays, flat: `E ≥ 31, 30, 29, 28, 28` for `W = 0, …, 4`.  (`W = 0`: bow-ties and
loose bases; there math-model 011, library `SharedWinner`, has 32.) -/
theorem eleven_29 {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)} (hx : IsEmbedding G x)
    (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (hG : GraphUncolourable G T) (h11 : T.card = 11)
    (hn : (T.biUnion id).card = 29) : (numPairs T = 0 → 31 ≤ numExtra G T) ∧
      (numPairs T ≤ 1 → 30 ≤ numExtra G T) ∧ (numPairs T ≤ 2 → 29 ≤ numExtra G T) ∧
      (numPairs T ≤ 4 → 28 ≤ numExtra G T) := by
  have b := budget x G T (pos_of hx) hT (linear_of_embedding hx hT) hF hG
  have c := card_union hT hF
  rw [h11, hn] at c
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> omega

/-- The rule of 23 for 12 bases with as few pairs of shared rays as the count allows: right angles
`= 3T + E`. -/
theorem rule23 {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)} (hx : IsEmbedding G x)
    (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (hG : GraphUncolourable G T) (h12 : T.card = 12)
    (hn : (T.biUnion id).card = 29 ∨ (T.biUnion id).card = 30)
    (hW : numPairs T + T.card = 2 * numShared T) :
    23 + T.card + (T.biUnion id).card ≤ 3 * T.card + numExtra G T := by
  have b := budget x G T (pos_of hx) hT (linear_of_embedding hx hT) hF hG
  have c := card_union hT hF
  rcases hn with h | h <;> rw [h12] at * <;> omega

theorem three_counting {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)} (hx : IsEmbedding G x)
    (h11 : T.card = 11) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T)
    (hn : (T.biUnion id).card ≤ 31) : ∃ t ∈ T, ∃ v ∈ t, 3 ≤ TakeOver.deg G T t v := by
  by_contra h
  push Not at h
  have := (stability x G T hx h11 hT hG fun t ht v hv => by have := h t ht v hv; omega).2
  omega

omit [Fintype V] in
lemma flat_of_disjoint {T : Finset (Finset V)} (hS : ∀ v, ¬Shared T v) : Linear T ∧ Flat T := by
  refine ⟨fun s hs t ht hst => ?_, fun v => by have := hS v; rw [shared_iff] at this; omega⟩
  by_contra hc
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < (s ∩ t).card)
  obtain ⟨us, ut⟩ := Finset.mem_inter.1 hu
  exact hS u ⟨s, hs, t, ht, hst, us, ut⟩

/-- **Disjoint bases** (Claim 2 of round 15): at least 33 extra pairs, any number of bases.  Different
vertices may lie on one line. -/
theorem disjoint_33 {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}
    (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hS : ∀ v, ¬Shared T v)
    (hG : GraphUncolourable G T) : 33 ≤ numExtra G T := by
  obtain ⟨hL, hF⟩ := flat_of_disjoint hS
  have b := budget x G T hx hT hL hF hG
  have w0 : numShared T = 0 := by simp [numShared, hS]
  have W0 : numPairs T = 0 := by simp [numPairs, sharedIn, hS]
  omega

/-! ### One copy of a ray for each of its bases -/

/-- A place: a base and one of its rays. -/
abbrev Place (T : Finset (Finset V)) := {q : Finset V × V // q.1 ∈ T ∧ q.2 ∈ q.1}

/-- Places are joined if their rays are. -/
def placeGraph (G : SimpleGraph V) (T : Finset (Finset V)) : SimpleGraph (Place T) :=
  G.comap fun q => q.1.2

/-- The bases, now without common elements. -/
noncomputable def placeBases (T : Finset (Finset V)) : Finset (Finset (Place T)) :=
  T.image fun t => Finset.univ.filter fun q : Place T => q.1.1 = t

lemma places_setup {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}
    (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) :
    TakeOver.Position (placeGraph G T) (fun q => x q.1.2) ∧
    (∀ t ∈ placeBases T, (placeGraph G T).IsNClique 3 t) ∧ (∀ q, ¬Shared (placeBases T) q) ∧
    GraphUncolourable (placeGraph G T) (placeBases T) := by
  refine ⟨⟨fun q => hx.ne_zero _, fun p q h => hx.orth p.1.2 q.1.2 h⟩, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    constructor
    · intro p hp q hq hpq
      have hp : p.1.1 = t := by simpa using hp
      have hq : q.1.1 = t := by simpa using hq
      refine (hT t ht).isClique (hp ▸ p.2.2) (hq ▸ q.2.2) fun e => hpq (Subtype.ext (Prod.ext ?_ e))
      rw [hp, hq]
    · rw [← (hT t ht).card_eq]
      refine Finset.card_bij (fun q _ => q.1.2) (fun q hq => ?_) (fun p hp q hq e => ?_) fun v hv => ?_
      · have hq : q.1.1 = t := by simpa using hq
        exact hq ▸ q.2.2
      · have hp : p.1.1 = t := by simpa using hp
        have hq : q.1.1 = t := by simpa using hq
        exact Subtype.ext (Prod.ext (hp.trans hq.symm) e)
      · exact ⟨⟨(t, v), ht, hv⟩, by simp, rfl⟩
  · rintro q ⟨s, hs, t, ht, hst, h1, h2⟩
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 ht
    have h1 : q.1.1 = s' := by simpa using h1
    have h2 : q.1.1 = t' := by simpa using h2
    exact hst (by rw [← h1, ← h2])
  · intro c hc
    obtain ⟨t, ht, h⟩ := hG {v | ∃ q ∈ c, q.1.2 = v} (by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a; exact hc p hp q hq a)
    refine ⟨_, Finset.mem_image_of_mem _ ht, fun q hq hqc => ?_⟩
    have hq : q.1.1 = t := by simpa using hq
    exact h q.1.2 (hq ▸ q.2.2) ⟨q, hqc, rfl⟩

/-- **Every Kochen-Specker system**, flat or not: at least 33 pairs of places in different bases have
their rays at a right angle. -/
theorem copies_33 {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}
    (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) :
    33 ≤ numExtra (placeGraph G T) (placeBases T) :=
  have h := places_setup hx hT hG
  disjoint_33 h.1 h.2.1 h.2.2.1 h.2.2.2

theorem ks_copies_33 {x : V → E} (h : IsKS x) :
    33 ≤ numExtra (placeGraph (orthGraph x) (bases x)) (placeBases (bases x)) :=
  copies_33 (pos_of (ks_embedding h)) (bases_clique x) h.uncol

/-- So the hypotheses of `BudgetTheorem` can be met whenever there is a system at all. -/
theorem budget_hypotheses {x : V → E} (h : IsKS x) : ∃ (V : Type) (_ : Fintype V) (x : V → E)
    (G : SimpleGraph V) (T : Finset (Finset V)), TakeOver.Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧
      Linear T ∧ Flat T ∧ GraphUncolourable G T ∧ 33 ≤ numExtra G T := by
  obtain ⟨h1, h2, h3, h4⟩ := places_setup (pos_of (ks_embedding h)) (bases_clique x) h.uncol
  exact ⟨_, inferInstance, _, _, _, h1, h2, (flat_of_disjoint h3).1, (flat_of_disjoint h3).2, h4,
    ks_copies_33 h⟩

end FlatBudget
