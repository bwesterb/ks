import HigherCounts.Statement
import BlockedCandidates.Count

/-!
# Parts of a system: ray criticality from 056x, and two extra neighbours at a centre without centre mates from 056bq
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace HigherCounts

open EndPrices (bases mem_bases)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- The bases of a part, in the whole. -/
theorem part_bases (P : V → Prop) :
    (bases (orthGraph fun v : {v // P v} => x v)).card = ((bases 𝔾).filter fun t => ∀ u ∈ t, P u).card := by
  rw [← Finset.card_map (Finset.mapEmbedding (Function.Embedding.subtype P)).toEmbedding]
  congr 1
  ext t
  simp only [Finset.mem_map, Finset.mem_filter, mem_bases]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨?_, by simp [hs.card_eq]⟩, fun u hu => ?_⟩
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
      exact ⟨hab, (hs.1 ha' hb' fun e => hab (by rw [e])).2⟩
    · obtain ⟨u', -, rfl⟩ := Finset.mem_map.1 hu
      exact u'.2
  · rintro ⟨h1, h2⟩
    refine ⟨t.subtype P, ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      exact ⟨hab, (h1.1 (Finset.mem_subtype.1 ha) (Finset.mem_subtype.1 hb) fun e => hab (Subtype.ext e)).2⟩
    · rw [← h1.card_eq, ← Finset.card_map (Function.Embedding.subtype P), Finset.subtype_map_of_mem h2]
    · exact Finset.subtype_map_of_mem h2

theorem part_isRays (hx : BowTies.IsRays x) (P : V → Prop) : BowTies.IsRays fun v : {v // P v} => x v :=
  ⟨fun _ => hx.ne_zero _, fun _ _ h => hx.not_parallel _ _ fun e => h (Subtype.ext e)⟩

/-- A choice on a part, in the whole. -/
theorem part_lift {P : V → Prop} {c : Set {v // P v}} (h1 : ∀ v ∈ c, ∀ w ∈ c, ¬(orthGraph fun v : {v // P v} => x v).Adj v w)
    (h2 : ∀ t ∈ bases (orthGraph fun v : {v // P v} => x v), ∃ v ∈ t, v ∈ c) :
    (∀ v ∈ Subtype.val '' c, ∀ w ∈ Subtype.val '' c, ¬(𝔾).Adj v w) ∧ ∀ t ∈ bases 𝔾, (∀ u ∈ t, P u) → ∃ v ∈ t, v ∈ Subtype.val '' c := by
  refine ⟨?_, fun t ht hP => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact h1 v hv w hw ⟨fun e => h.1 (by rw [e]), h.2⟩
  · have h := mem_bases.1 ht
    obtain ⟨v, hv, hc⟩ := h2 (t.subtype P) (mem_bases.2 ⟨fun a ha b hb hab =>
      ⟨hab, (h.1 (Finset.mem_subtype.1 ha) (Finset.mem_subtype.1 hb) fun e => hab (Subtype.ext e)).2⟩, by
        rw [← h.card_eq, ← Finset.card_map (Function.Embedding.subtype P), Finset.subtype_map_of_mem hP]⟩)
    exact ⟨v, Finset.mem_subtype.1 hv, v, hc, rfl⟩

/-- **A part with fewer than twelve bases can be coloured** (056x). -/
theorem part_colour (T : TwelveThroughThirty.TwelveBases) (hx : BowTies.IsRays x) (h30 : Fintype.card V ≤ 30) (P : V → Prop)
    (h : ((bases 𝔾).filter fun t => ∀ u ∈ t, P u).card < 12) :
    ∃ c : Set V, (∀ v ∈ c, P v) ∧ (∀ v ∈ c, ∀ w ∈ c, ¬(𝔾).Adj v w) ∧ ∀ t ∈ bases 𝔾, (∀ u ∈ t, P u) → ∃ v ∈ t, v ∈ c := by
  by_contra hn
  have hr := part_isRays hx P
  have : IsKS fun v : {v // P v} => x v := by
    refine ⟨hr.ne_zero, hr.not_parallel, fun c hc => ?_⟩
    by_contra h'
    refine hn ⟨Subtype.val '' c, by rintro _ ⟨v, -, rfl⟩; exact v.2, part_lift (fun v hv w hw a => hc v hv w hw a.1 a.2) fun t ht => ?_⟩
    by_contra h2
    push Not at h2
    obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).card_eq
    have q := (mem_bases.1 ht).1
    exact h' ⟨u, v, w, uv, uw, vw, (q (by simp) (by simp) uv).2, (q (by simp) (by simp) uw).2, (q (by simp) (by simp) vw).2, h2 u (by simp), h2 v (by simp), h2 w (by simp)⟩
  have h12 := T _ this ((Fintype.card_subtype_le _).trans h30)
  rw [part_bases] at h12
  omega

theorem filter_lt {T : Finset (Finset V)} {P : V → Prop} {t : Finset V} {v : V} (ht : t ∈ T) (hv : v ∈ t) (hP : ¬P v) : (T.filter fun t => ∀ u ∈ t, P u).card < T.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hP ((Finset.mem_filter.1 (h ht)).2 v hv)⟩

/-- **Ray criticality** (066g, section 1): without any one ray at most eleven bases are left. -/
theorem critical (T : TwelveThroughThirty.TwelveBases) (S : Flat12 x) (h30 : Fintype.card V ≤ 30) : ReflectedRepairs.RayCritical 𝔾 (bases 𝔾) := by
  rintro v ⟨t, ht, hv⟩
  obtain ⟨c, h1, h2, h3⟩ := part_colour T ⟨S.ks.ne_zero, S.ks.not_parallel⟩ h30 (fun u => u ≠ v) (lt_of_lt_of_eq (filter_lt ht hv (by simp)) S.twelve)
  exact ⟨c, fun a ha b hb _ _ => h2 a ha b hb, fun t ht hv => h3 t ht fun u hu e => hv (e ▸ hu)⟩

/-- **066e, section 1**: a centre `v` whose four mates are private has at least two extra neighbours.  `s`, `t` its bases. -/
theorem two_extra (H : TenForcing) (S : Flat12 x) (h29 : Fintype.card V = 29) {v : V} {s t : Finset V} (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (st : s ≠ t) (vs : v ∈ s) (vt : v ∈ t)
    (hp : ∀ u ∈ s ∪ t, u ≠ v → ∀ r ∈ bases 𝔾, u ∈ r → r = s ∨ r = t) (hv : ∀ r ∈ bases 𝔾, v ∈ r → r = s ∨ r = t) : 2 ≤ EndPrices.mm 𝔾 v := by
  by_contra hm
  have hx : BowTies.IsRays x := ⟨S.ks.ne_zero, S.ks.not_parallel⟩
  have cs := (mem_bases.1 hs).card_eq
  have ct := (mem_bases.1 ht).card_eq
  -- two bases meet in one ray
  have int : s ∩ t = {v} := by
    ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨fun ⟨us, ut⟩ => ?_, by rintro rfl; exact ⟨vs, vt⟩⟩
    by_contra uv
    have l := FlatBudget.linear_of_embedding S.ks.embedding (fun t ht => mem_bases.1 ht) s hs t ht st
    have : ({u, v} : Finset V) ⊆ s ∩ t := by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp_all
    have := Finset.card_le_card this
    rw [Finset.card_pair uv] at this
    omega
  obtain ⟨P, hP⟩ : ∃ P : V → Prop, ∀ u, P u ↔ u ∉ s ∪ t := ⟨_, fun _ => Iff.rfl⟩
  have cP : Fintype.card {u // P u} ≤ 24 := by
    have h1 := Finset.card_union_add_card_inter s t
    rw [int, Finset.card_singleton] at h1
    rw [Fintype.card_subtype]
    have h2 : (Finset.univ.filter P) = (s ∪ t)ᶜ := by ext u; simp [hP]
    rw [h2, Finset.card_compl, h29]; omega
  have bP : ((bases 𝔾).filter fun r => ∀ u ∈ r, P u) = ((bases 𝔾).erase s).erase t := by
    ext r; simp only [Finset.mem_filter, Finset.mem_erase, hP]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rintro rfl; exact h2 v vt (by simp [vt]), by rintro rfl; exact h2 v vs (by simp [vs]), h1⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h3, fun u hu hn => ?_⟩
      have : r = s ∨ r = t := by
        by_cases uv : u = v
        · subst uv; exact hv r h3 hu
        · exact hp u hn uv r h3 hu
      tauto
  have c10 : (bases (orthGraph fun u : {u // P u} => x u)).card = 10 := by
    rw [part_bases P, bP, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨st.symm, ht⟩), Finset.card_erase_of_mem hs, S.twelve]
  -- the only extra neighbour, if any, gets the value zero
  have hc : ∃ c : Set V, (∀ u ∈ c, P u) ∧ (∀ u ∈ c, ∀ w ∈ c, ¬(𝔾).Adj u w) ∧ (∀ r ∈ bases 𝔾, (∀ u ∈ r, P u) → ∃ u ∈ r, u ∈ c) ∧ ∀ u ∈ EndPrices.partners 𝔾 v, u ∉ c := by
    have pP : ∀ u ∈ EndPrices.partners 𝔾 v, P u := fun u hu => (hP u).2 fun hn => by
      have := EndPrices.partner_iff.1 (Finset.mem_filter.1 hu).2
      rcases Finset.mem_union.1 hn with h | h
      exacts [this.2 ⟨s, hs, vs, h⟩, this.2 ⟨t, ht, vt, h⟩]
    have pos : 0 < Fintype.card {u // P u} := by
      obtain ⟨r, hr⟩ := Finset.card_pos.1 (show 0 < (bases (orthGraph fun u : {u // P u} => x u)).card by omega)
      obtain ⟨u, -⟩ := Finset.card_pos.1 (show 0 < r.card by rw [(mem_bases.1 hr).card_eq]; norm_num)
      exact Fintype.card_pos_iff.2 ⟨u⟩
    obtain ⟨w, hw⟩ : ∃ w : {u // P u}, ∀ u ∈ EndPrices.partners 𝔾 v, u = w.1 := by
      rcases (EndPrices.partners 𝔾 v).eq_empty_or_nonempty with h | ⟨w, h⟩
      · obtain ⟨w⟩ := Fintype.card_pos_iff.1 pos; exact ⟨w, by simp [h]⟩
      · exact ⟨⟨w, pP w h⟩, fun u hu => Finset.card_le_one.1 (show (EndPrices.partners 𝔾 v).card ≤ 1 by unfold EndPrices.mm at hm; omega) u hu w h⟩
    obtain ⟨c, h1, h2, h3⟩ := H (fun u : {u // P u} => x u) (part_isRays hx P) cP c10 w
    obtain ⟨g1, g2⟩ := part_lift h1 h2
    refine ⟨_, by rintro _ ⟨u, -, rfl⟩; exact u.2, g1, g2, fun u hu => ?_⟩
    rintro ⟨u', hu', e⟩
    have : u' = w := Subtype.ext (e.trans (hw u hu))
    exact h3 (this ▸ hu')
  obtain ⟨c, h1, h2, h3, h4⟩ := hc
  have na : ∀ u ∈ c, ¬(𝔾).Adj v u := fun u hu a => by
    by_cases h : ∃ r ∈ bases 𝔾, v ∈ r ∧ u ∈ r
    · obtain ⟨r, hr, vr, ur⟩ := h
      refine (hP u).1 (h1 u hu) ?_
      rcases hv r hr vr with rfl | rfl <;> simp [ur]
    · exact h4 u (Finset.mem_filter.2 ⟨Finset.mem_univ _, EndPrices.partner_iff.2 ⟨a, h⟩⟩) hu
  obtain ⟨r, hr, hm⟩ := S.ks.uncol (insert v c) (by
    rintro a (rfl | ha) b (rfl | hb)
    · exact (𝔾).irrefl
    · exact na b hb
    · exact fun h => na a ha h.symm
    · exact h2 a ha b hb)
  by_cases vr : v ∈ r
  · exact hm v vr (Or.inl rfl)
  · obtain ⟨u, ur, uc⟩ := h3 r hr fun u hu => (hP u).2 fun hn => by
      have uv : u ≠ v := by rintro rfl; exact vr hu
      rcases hp u hn uv r hr hu with rfl | rfl
      exacts [vr vs, vr vt]
    exact hm u ur (Or.inr uc)

/-- **066d, second paragraph after the theorem**: a base `B` with a centre `v` that has no extra neighbour, and private mates in its other base `t`, is redundant. -/
theorem redundant (S : Flat12 x) {v : V} {B t : Finset V} (hB : B ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (ne : B ≠ t) (vB : v ∈ B) (vt : v ∈ t)
    (hv : ∀ r ∈ bases 𝔾, v ∈ r → r = B ∨ r = t) (hp : ∀ u ∈ t, u ≠ v → ∀ r ∈ bases 𝔾, u ∈ r → r = t) (h0 : EndPrices.mm 𝔾 v = 0) :
    GraphUncolourable 𝔾 ((bases 𝔾).erase B) := by
  intro c hc
  by_contra hn
  push Not at hn
  -- if B is missed: `v` gets one, its two mates in `t` get zero
  have missB : ∀ u ∈ B, u ∉ c := by
    obtain ⟨r, hr, hm⟩ := S.ks.uncol c hc
    by_cases e : r = B
    · rwa [e] at hm
    · obtain ⟨u, ur, uc⟩ := hn r (Finset.mem_erase.2 ⟨e, hr⟩); exact absurd uc (hm u ur)
  have na : ∀ u ∈ c, u ∉ t → ¬(𝔾).Adj v u := fun u hu ut a => by
    by_cases h : ∃ r ∈ bases 𝔾, v ∈ r ∧ u ∈ r
    · obtain ⟨r, hr, vr, ur⟩ := h
      rcases hv r hr vr with rfl | rfl
      exacts [missB u ur hu, ut ur]
    · have : u ∈ EndPrices.partners 𝔾 v := Finset.mem_filter.2 ⟨Finset.mem_univ _, EndPrices.partner_iff.2 ⟨a, h⟩⟩
      rw [Finset.card_eq_zero.1 h0] at this; simp at this
  obtain ⟨r, hr, hm⟩ := S.ks.uncol {u | u = v ∨ u ∈ c ∧ u ∉ t} (by
    rintro a (rfl | ⟨a1, a2⟩) b (rfl | ⟨b1, b2⟩)
    · exact (𝔾).irrefl
    · exact na b b1 b2
    · exact fun h => na a a1 a2 h.symm
    · exact hc a a1 b b1)
  by_cases vr : v ∈ r
  · exact hm v vr (Or.inl rfl)
  · obtain ⟨u, ur, uc⟩ := hn r (Finset.mem_erase.2 ⟨by rintro rfl; exact vr vB, hr⟩)
    by_cases ut : u ∈ t
    · have := hp u ut (by rintro rfl; exact vr ur) r hr ur
      rw [this] at vr; exact vr vt
    · exact hm u ur (Or.inr ⟨uc, ut⟩)

end HigherCounts
