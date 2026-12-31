import TwoMoreLines.Private

/-!
# A part of a system that no base crosses

`U`: a set of rays such that every base with a ray in `U` lies in `U` (`Closed`).  Then the bases, the centres, the extra neighbours and the mates of the
rays in `U` are the same in the part and in the whole; only extra neighbours outside `U` are lost.  Used twice: for the rays that lie in a base,
and for the rays outside a private base.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeForced

open EndPrices
open SharedWinner (basesAt)

variable {V : Type} [Fintype V] {x : V → E} {U : Set V}

/-- The rays in `U`. -/
def part (x : V → E) (U : Set V) : {v // v ∈ U} → E := fun v => x v.1

/-- No base crosses `U`. -/
def Closed (x : V → E) (U : Set V) : Prop := ∀ t ∈ bases (orthGraph x), ∀ a ∈ t, a ∈ U → ∀ b ∈ t, b ∈ U

/-- The inclusion. -/
def inc (U : Set V) : {v // v ∈ U} ↪ V := Function.Embedding.subtype _

theorem adj_part {a b : {v // v ∈ U}} : (orthGraph (part x U)).Adj a b ↔ (orthGraph x).Adj a.1 b.1 := by
  show (a ≠ b ∧ _) ↔ (a.1 ≠ b.1 ∧ _)
  rw [Ne, Ne, Subtype.ext_iff]; rfl

theorem mem_part {s : Finset {v // v ∈ U}} : s ∈ bases (orthGraph (part x U)) ↔ s.map (inc U) ∈ bases (orthGraph x) := by
  rw [mem_bases, mem_bases, SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff, Finset.card_map]
  refine and_congr_left fun _ => ?_
  simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.coe_map, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact adj_part.1 (h ha hb fun e => hne (by rw [e]))
  · intro h a ha b hb hne
    exact adj_part.2 (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ fun e => hne ((inc U).injective e))

/-- A base inside `U` comes from the part. -/
theorem exists_part {t : Finset V} (ht : t ∈ bases (orthGraph x)) (hU : ∀ a ∈ t, a ∈ U) :
    ∃ s ∈ bases (orthGraph (part x U)), s.map (inc U) = t := by
  have e : (t.subtype (· ∈ U)).map (inc U) = t := by
    ext a
    simp only [inc, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
    exact ⟨fun h => h.1, fun h => ⟨h, hU a h⟩⟩
  exact ⟨_, mem_part.2 (by rw [e]; exact ht), e⟩

theorem mem_map_inc {s : Finset {v // v ∈ U}} {a : {v // v ∈ U}} : a.1 ∈ s.map (inc U) ↔ a ∈ s := by
  rw [Finset.mem_map]; exact ⟨fun ⟨b, hb, e⟩ => by rwa [← show b = a from Subtype.ext e], fun h => ⟨a, h, rfl⟩⟩

theorem isRays_part (hx : BowTies.IsRays x) : BowTies.IsRays (part x U) :=
  ⟨fun v => hx.ne_zero v.1, fun a b h => hx.not_parallel a.1 b.1 fun e => h (Subtype.ext e)⟩

/-- The number of bases in the part. -/
theorem card_part : (bases (orthGraph (part x U))).card = {t ∈ bases (orthGraph x) | ∀ a ∈ t, a ∈ U}.card := by
  refine Finset.card_bij (fun s _ => s.map (inc U)) (fun s hs => ?_) (fun s _ r _ h => Finset.map_injective _ h) fun t ht => ?_
  · refine Finset.mem_filter.2 ⟨mem_part.1 hs, fun a ha => ?_⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact b.2
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨s, hs, e⟩ := exists_part h1 h2
    exact ⟨s, hs, e⟩

section closed
variable (hU : Closed x U)
include hU

theorem numBases_part (v : {v // v ∈ U}) : numBases (orthGraph (part x U)) v = numBases (orthGraph x) v.1 := by
  unfold numBases
  refine Finset.card_bij (fun s _ => s.map (inc U)) (fun s hs => ?_) (fun s _ r _ h => Finset.map_injective _ h) fun t ht => ?_
  · obtain ⟨h1, h2⟩ := mem_basesAt.1 hs
    exact mem_basesAt.2 ⟨mem_part.1 h1, mem_map_inc.2 h2⟩
  · obtain ⟨h1, h2⟩ := mem_basesAt.1 ht
    obtain ⟨s, hs, rfl⟩ := exists_part h1 (hU t h1 v.1 h2 v.2)
    exact ⟨s, mem_basesAt.2 ⟨hs, mem_map_inc.1 h2⟩, rfl⟩

theorem shared_part (v : {v // v ∈ U}) : IsShared (orthGraph (part x U)) v ↔ IsShared (orthGraph x) v.1 := by
  have := numBases_part hU v
  unfold numBases at this
  unfold IsShared SharedWinner.Shared
  rw [this]

theorem partner_part {a b : {v // v ∈ U}} : Partner (orthGraph (part x U)) a b ↔ Partner (orthGraph x) a.1 b.1 := by
  rw [partner_iff, partner_iff, adj_part]
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨s, hs, ha, hb⟩
    exact ⟨_, mem_part.1 hs, mem_map_inc.2 ha, mem_map_inc.2 hb⟩
  · rintro ⟨t, ht, ha, hb⟩
    obtain ⟨s, hs, rfl⟩ := exists_part ht (hU t ht a.1 ha a.2)
    exact ⟨s, hs, mem_map_inc.1 ha, mem_map_inc.1 hb⟩

theorem mm_part (v : {v // v ∈ U}) : mm (orthGraph (part x U)) v ≤ mm (orthGraph x) v.1 :=
  Finset.card_le_card_of_injOn Subtype.val (fun u hu => by
    simp only [partners, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢; exact (partner_part hU).1 hu) fun _ _ _ _ h => Subtype.ext h

theorem qq_part (v : {v // v ∈ U}) : qq (orthGraph (part x U)) v ≤ qq (orthGraph x) v.1 :=
  Finset.card_le_card_of_injOn Subtype.val (fun u hu => by
    simp only [partners, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    exact ⟨(partner_part hU).1 hu.1, (shared_part hU u).1 hu.2⟩) fun _ _ _ _ h => Subtype.ext h

theorem zz_part (v : {v // v ∈ U}) : zz (orthGraph (part x U)) v ≤ zz (orthGraph x) v.1 :=
  Finset.card_le_card_of_injOn Subtype.val (fun u hu => by
    simp only [mates, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    exact ⟨⟨adj_part.1 hu.1.1, fun h => hu.1.2 ((partner_part hU).2 h)⟩, (shared_part hU u).1 hu.2⟩) fun _ _ _ _ h => Subtype.ext h

theorem kk_part (v : {v // v ∈ U}) : kk (orthGraph (part x U)) v ≤ kk (orthGraph x) v.1 := by
  have h1 := mm_part hU v
  have h2 := qq_part hU v
  have h3 := zz_part hU v
  unfold kk; omega

end closed

/-- The degree does not grow. -/
theorem degree_part (v : {v // v ∈ U}) : (orthGraph (part x U)).degree v ≤ (orthGraph x).degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val (fun u hu => by
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢; exact adj_part.1 hu) fun _ _ _ _ h => Subtype.ext h

/-! ### The rays that lie in a base -/

/-- The rays that lie in a base. -/
def inBases (x : V → E) : Set V := {v | ∃ t ∈ bases (orthGraph x), v ∈ t}

theorem closed_inBases : Closed x (inBases x) := fun t ht _ _ _ b hb => ⟨t, ht, hb⟩

/-- **Rays in no base may be left out.** -/
theorem covered_inBases (h : IsKS x) (h11 : (bases (orthGraph x)).card = 11) : TwoMoreLines.Covered11 (part x (inBases x)) where
  ks := by
    refine ⟨fun v => h.ne_zero v.1, fun a b hab => h.not_parallel a.1 b.1 fun e => hab (Subtype.ext e), fun c hc => ?_⟩
    obtain ⟨p, q, r, pq, pr, qr, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable (Subtype.val '' c) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact hc a ha b hb fun e => hne (by rw [e]))
    have ht : ({p, q, r} : Finset V) ∈ bases (orthGraph x) := base_of ⟨pq, o1⟩ ⟨pr, o2⟩ ⟨qr, o3⟩
    refine ⟨⟨p, _, ht, by simp⟩, ⟨q, _, ht, by simp⟩, ⟨r, _, ht, by simp⟩, fun e => pq (congrArg Subtype.val e), fun e => pr (congrArg Subtype.val e),
      fun e => qr (congrArg Subtype.val e), o1, o2, o3, fun k => n1 ⟨_, k, rfl⟩, fun k => n2 ⟨_, k, rfl⟩, fun k => n3 ⟨_, k, rfl⟩⟩
  covered := by
    rintro ⟨v, t, ht, hv⟩
    obtain ⟨s, hs, rfl⟩ := exists_part (U := inBases x) ht fun a ha => ⟨t, ht, ha⟩
    exact ⟨s, hs, mem_map_inc.1 hv⟩
  eleven := by
    rw [card_part, Finset.filter_true_of_mem fun t ht a ha => ⟨t, ht, ha⟩, h11]

end ThreeForced
