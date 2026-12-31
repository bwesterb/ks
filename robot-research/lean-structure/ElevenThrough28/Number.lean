import ElevenThrough28.System
import ElevenThrough28.All
import TwoMoreLines.Contacts

/-!
# The numbering exists, and the remaining cases
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28

open EndPrices TwoMoreLines
open SharedWinner (basesAt)
open EndpointCaps (Sh mem_Sh)

variable {V : Type} [Fintype V] {x : V → E} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

local notation "𝔾" => orthGraph x

/-! ### Selections -/

theorem image_card (L : Lab x es B ct) {s : Finset ℕ} (hs : s ⊆ Finset.range 11) : (s.image B).card = s.card :=
  Finset.card_image_of_injOn fun i hi j hj h => L.inj i (by simpa using hs hi) j (by simpa using hs hj) h

theorem image_sub (L : Lab x es B ct) {s : Finset ℕ} (hs : s ⊆ Finset.range 11) : s.image B ⊆ bases 𝔾 := by
  rw [← range_image L]; exact Finset.image_subset_image hs

/-- A selection without a vertex of degree three all of whose neighbours are selected has no transverse triple. -/
theorem noTransverse (S : Covered11 x) (L : Lab x es B ct) {s : Finset ℕ} (hs : s ⊆ Finset.range 11)
    (hT : ∀ i < 11, deg es i = 3 → ∃ j < 11, AdjL es i j ∧ j ∉ s) : NoTransverse x (s.image B) := by
  intro s' hs' t ht r hr hst hsr htr a ha b hb c hc ⟨ab, ac, bc⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs'
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hr
  have i11 : i < 11 := by simpa using hs hi
  have j11 : j < 11 := by simpa using hs hj
  have l11 : l < 11 := by simpa using hs hl
  have hst := Finset.disjoint_left.1 hst
  have hsr := Finset.disjoint_left.1 hsr
  have htr := Finset.disjoint_left.1 htr
  have ab' : (𝔾).Adj a b := ⟨fun e => hst ha (e ▸ hb), ab⟩
  have ac' : (𝔾).Adj a c := ⟨fun e => hsr ha (e ▸ hc), ac⟩
  have bc' : (𝔾).Adj b c := ⟨fun e => htr hb (e ▸ hc), bc⟩
  obtain ⟨m, hm, e⟩ := L.surj _ (base_of ab' ac' bc')
  have am : a ∈ B m := by rw [e]; simp
  have bm : b ∈ B m := by rw [e]; simp
  have cm : c ∈ B m := by rw [e]; simp
  have mi : m ≠ i := fun h => hst (h ▸ bm) hb
  have mj : m ≠ j := fun h => hst ha (h ▸ am)
  have ml : m ≠ l := fun h => hsr ha (h ▸ am)
  have h3 : deg es m = 3 := (L.deg_three S.square S.flat hm).2 fun v hv => by
    rw [e] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [L.shared_of hm i11 mi am ha, L.shared_of hm j11 mj bm hb, L.shared_of hm l11 ml cm hc]
  obtain ⟨n, hn, hadj, hns⟩ := hT m hm h3
  obtain ⟨hmn, v, v1, v2⟩ := (L.adj m hm n hn).1 hadj
  rw [e] at v1
  simp only [Finset.mem_insert, Finset.mem_singleton] at v1
  rcases v1 with rfl | rfl | rfl
  · rcases L.two_bases S.flat hm i11 hn mi am ha v2 with h | h
    exacts [hmn h.symm, hns (h ▸ hi)]
  · rcases L.two_bases S.flat hm j11 hn mj bm hb v2 with h | h
    exacts [hmn h.symm, hns (h ▸ hj)]
  · rcases L.two_bases S.flat hm l11 hn ml cm hc v2 with h | h
    exacts [hmn h.symm, hns (h ▸ hl)]

/-- Two selected bases with a common ray are an edge inside the selection. -/
theorem edge_of (L : Lab x es B ct) {s : Finset ℕ} (hs : s ⊆ Finset.range 11) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h : ¬Disjoint (B i) (B j)) : ∃ c ∈ es.filter (fun c => c / 11 ∈ s ∧ c % 11 ∈ s), (c / 11 = i ∧ c % 11 = j) ∨ (c / 11 = j ∧ c % 11 = i) := by
  have i11 : i < 11 := by simpa using hs hi
  have j11 : j < 11 := by simpa using hs hj
  obtain ⟨v, v1, v2⟩ := Finset.not_disjoint_iff.1 h
  rcases (L.adj i i11 j j11).2 ⟨hij, v, v1, v2⟩ with h | h
  · have e1 : (11 * i + j) / 11 = i := by omega
    have e2 : (11 * i + j) % 11 = j := by omega
    exact ⟨_, List.mem_filter.2 ⟨h, by simp [e1, e2, hi, hj]⟩, Or.inl ⟨e1, e2⟩⟩
  · have e1 : (11 * j + i) / 11 = j := by omega
    have e2 : (11 * j + i) % 11 = i := by omega
    exact ⟨_, List.mem_filter.2 ⟨h, by simp [e1, e2, hi, hj]⟩, Or.inr ⟨e1, e2⟩⟩

theorem disjoint_of_nil (L : Lab x es B ct) {s : Finset ℕ} (hs : s ⊆ Finset.range 11) (h : es.filter (fun c => c / 11 ∈ s ∧ c % 11 ∈ s) = []) :
    ∀ t ∈ s.image B, ∀ r ∈ s.image B, t ≠ r → Disjoint t r := by
  intro t ht r hr hne
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
  by_contra hd
  obtain ⟨c, hc, -⟩ := edge_of L hs hi hj (fun e => hne (e ▸ rfl)) hd
  rw [h] at hc; simp at hc

theorem seven_ok (K : ContactLimits) (S : Covered11 x) (L : Lab x es B ct) : ∀ s ⊆ Finset.range 11, (∀ i < 11, deg es i = 3 → ∃ j < 11, AdjL es i j ∧ j ∉ s) →
    s.card = 7 → 2 ≤ (prs s (Lab.Miss x B)).card + (es.filter fun c => c / 11 ∈ s ∧ c % 11 ∈ s).length := by
  intro s hs hT h7
  have hR := (image_card L hs).trans h7
  have hN := noTransverse S L hs hT
  rw [← L.card_miss hs]
  rcases Nat.lt_or_ge (es.filter fun c => c / 11 ∈ s ∧ c % 11 ∈ s).length 1 with h | h
  · have h0 := List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 h)
    have := K.seven x S.ks S.eleven _ (image_sub L hs) hR (disjoint_of_nil L hs h0) hN
    omega
  rcases Nat.lt_or_ge (es.filter fun c => c / 11 ∈ s ∧ c % 11 ∈ s).length 2 with h2 | h2
  swap
  · omega
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 (show (es.filter fun c => c / 11 ∈ s ∧ c % 11 ∈ s).length = 1 by omega)
  have key : ∀ t ∈ s.image B, ∀ r ∈ s.image B, t ≠ r → ¬Disjoint t r → ({t, r} : Finset (Finset V)) = {B (c / 11), B (c % 11)} := by
    intro t ht r hr hne hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨d, hd, h⟩ := edge_of L hs hi hj (fun e => hne (e ▸ rfl)) hd
    rw [hc, List.mem_singleton] at hd
    subst hd
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, Finset.pair_comm _ _]
  have := K.sevenOne x S.ks S.eleven _ (image_sub L hs) hR
    (fun t ht r hr t' ht' r' hr' h1 h2 h3 h4 => (key t ht r hr h1 h3).trans (key t' ht' r' hr' h2 h4).symm) hN
  omega

theorem eight_ok (K : ContactLimits) (S : Covered11 x) (L : Lab x es B ct) : ∀ s ⊆ Finset.range 11, (∀ i < 11, deg es i = 3 → ∃ j < 11, AdjL es i j ∧ j ∉ s) →
    s.card = 8 → (es.filter fun c => c / 11 ∈ s ∧ c % 11 ∈ s) = [] → 4 ≤ (prs s (Lab.Miss x B)).card := by
  intro s hs hT h8 h0
  rw [← L.card_miss hs]
  exact K.eight x S.ks S.eleven _ (image_sub L hs) ((image_card L hs).trans h8) (disjoint_of_nil L hs h0) (noTransverse S L hs hT)

theorem nine_ok (K : ContactLimits) (S : Covered11 x) (L : Lab x es B ct) : ∀ s ⊆ Finset.range 11, (∀ i < 11, deg es i = 3 → ∃ j < 11, AdjL es i j ∧ j ∉ s) →
    s.card = 9 → (es.filter fun c => c / 11 ∈ s ∧ c % 11 ∈ s) = [] → 6 ≤ (prs s (Lab.Miss x B)).card := by
  intro s hs hT h9 h0
  have hd := disjoint_of_nil L hs h0
  have hN := noTransverse S L hs hT
  have hR := (image_card L hs).trans h9
  have h60 := family_contacts S.ks (image_sub L hs) hd (fun t ht r hr q hq h1 h2 h3 a ha b hb c hc h =>
    hN t ht r hr q hq (hd _ ht _ hr h1) (hd _ ht _ hq h2) (hd _ hr _ hq h3) a ha b hb c hc ⟨h.1.2, h.2.1.2, h.2.2.2⟩) (hR ▸ K.nine)
  let C : ℕ → ℕ → Prop := fun i j => i ≠ j ∧ ∃ a ∈ B i, ∃ b ∈ B j, (𝔾).Adj a b
  have c1 := sum_split s C (fun i j h => ⟨h.1.symm, by obtain ⟨a, ha, b, hb, h⟩ := h.2; exact ⟨b, hb, a, ha, h.symm⟩⟩) (fun i h => h.1 rfl) fun _ => True
  have c2 := sum_split s (fun i j => i ≠ j) (fun i j h => h.symm) (fun i h => h rfl) fun _ => True
  simp only [or_self, and_self, Finset.filter_true] at c1 c2
  have e2 : ∑ i ∈ s, (s.filter fun j => i ≠ j).card = 72 := by
    rw [Finset.sum_congr rfl fun i hi => show (s.filter fun j => i ≠ j).card = 8 by
      rw [Finset.filter_ne, Finset.card_erase_of_mem hi, h9], Finset.sum_const, h9]; rfl
  have e1 : ∑ i ∈ s, (s.filter (C i)).card ≤ 60 := by
    refine le_trans ?_ h60
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => (B p.1, B p.2)) ?_ ?_
    · rintro ⟨i, j⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.1 h2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩, fun e => h3 ?_, h4⟩)
      exact L.inj _ (by simpa using hs h1) _ (by simpa using hs h2) e
    · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' h
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      obtain ⟨h1', h2'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp')
      have h2 := (Finset.mem_filter.1 h2).1
      have h2' := (Finset.mem_filter.1 h2').1
      simp only [Prod.mk.injEq] at h
      have a := L.inj _ (by simpa using hs h1) _ (by simpa using hs h1') h.1
      have b := L.inj _ (by simpa using hs h2) _ (by simpa using hs h2') h.2
      subst a; subst b; rfl
  have h : (prs s fun i j => i ≠ j) ⊆ prs s (Lab.Miss x B) ∪ prs s C := by
    rintro ⟨i, j⟩ hp
    simp only [prs, Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hp ⊢
    by_cases hc : C i j
    · exact Or.inr ⟨hp.1, hp.2.1, hc⟩
    · refine Or.inl ⟨hp.1, hp.2.1, by simpa using hs hp.1.1, by simpa using hs hp.1.2, hp.2.2, ?_, fun a ha b hb h => hc ⟨hp.2.2, a, ha, b, hb, h⟩⟩
      exact hd _ (Finset.mem_image_of_mem _ hp.1.1) _ (Finset.mem_image_of_mem _ hp.1.2) fun e => hp.2.2 (L.inj _ (by simpa using hs hp.1.1) _ (by simpa using hs hp.1.2) e)
  have h := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  have c1' : (prs s C).card + (prs s C).card ≤ 60 := by rw [← c1]; convert e1
  have c2' : (prs s fun i j => i ≠ j).card + (prs s fun i j => i ≠ j).card = 72 := by rw [← c2]; convert e2
  omega

/-- **A numbered system satisfies `Valid`.** -/
theorem valid (K : ContactLimits) (S : Covered11 x) (L : Lab x es B ct) :
    Valid es (fun c => mm 𝔾 (ct c)) (fun c => qq 𝔾 (ct c)) (Pv x es ct) (Lab.Miss x B) fun c d => Partner 𝔾 (ct c) (ct d) where
  deg_le i hi := L.deg_le S.square S.flat hi
  row c hc := (row_ok S L hc).1
  budget := budget_ok S L
  symm := Lab.miss_symm
  far := L.miss_far
  three i hi hd := three_ok S L hi hd
  two i hi hd := two_ok S L hi hd
  seven := seven_ok K S L
  eight := eight_ok K S L
  nine := nine_ok K S L
  pr_symm c d h := partner_symm h
  pr_count c hc := by
    have h := L.card_filter_ct S.square S.flat fun u => Partner 𝔾 (ct c) u
    refine Eq.trans ?_ h
    unfold qq partners
    rw [Finset.filter_filter]
  pr_k c hc d hd h := by
    have := S.rules.pair _ _ h
    unfold kk at this
    rwa [L.zz_eq S.square S.flat hc, L.zz_eq S.square S.flat hd] at this
  pr_far c hc d hd h := by
    obtain ⟨a1, a2, -⟩ := L.lt hc
    obtain ⟨b1, b2, -⟩ := L.lt hd
    obtain ⟨c1, c2⟩ := L.ct_mem c hc
    obtain ⟨d1, d2⟩ := L.ct_mem d hd
    exact ⟨far_of_partner S L hc hd h a1 b1 c1 d1, far_of_partner S L hc hd h a1 b2 c1 d2, far_of_partner S L hc hd h a2 b1 c2 d1,
      far_of_partner S L hc hd h a2 b2 c2 d2⟩

/-! ### The numbering -/

/-- **A numbering from the list of graphs.** -/
theorem exists_lab (S : Covered11 x) {w : ℕ} (hw : (Sh 𝔾).card = w) (h5 : 5 ≤ w) (h16 : w ≤ 16) : ∃ i B ct, Lab x (dec w (gr (lv w) i)) B ct ∧
    ∃ c, graphOk (dec w (gr (lv w) i)) c (fins w i) = true := by
  have hcard : Fintype.card (bases 𝔾) = 11 := by rw [Fintype.card_coe, S.eleven]
  let b : Fin 11 ≃ bases 𝔾 := (Fintype.equivFinOfCardEq hcard).symm
  have hb : ∀ i, (b i).1 ∈ bases 𝔾 := fun i => (b i).2
  have binj : ∀ i j, (b i).1 = (b j).1 → i = j := fun i j h => b.injective (Subtype.ext h)
  have three : ∀ {i j k v}, i ≠ j → v ∈ (b i).1 → v ∈ (b j).1 → v ∈ (b k).1 → k = i ∨ k = j := by
    intro i j k v hij h1 h2 h3
    by_contra hn
    push Not at hn
    have h : ({(b i).1, (b j).1, (b k).1} : Finset (Finset V)) ⊆ basesAt (bases 𝔾) v := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [mem_basesAt.2 ⟨hb _, h1⟩, mem_basesAt.2 ⟨hb _, h2⟩, mem_basesAt.2 ⟨hb _, h3⟩]
    have := Finset.card_le_card h
    rw [Finset.card_eq_three.2 ⟨_, _, _, fun e => hij (binj _ _ e), fun e => hn.1 (binj _ _ e).symm, fun e => hn.2 (binj _ _ e).symm, rfl⟩] at this
    have h2 := S.flat v
    unfold numBases at h2; omega
  let G : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ ∃ v, v ∈ (b i).1 ∧ v ∈ (b j).1
      symm := ⟨fun i j h => ⟨h.1.symm, h.2.imp fun v h => ⟨h.2, h.1⟩⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have hdeg : ∀ i, (Finset.univ.filter fun j => G.Adj i j).card = dd 𝔾 (b i).1 := by
    intro i
    have hv : ∀ j, ∃ v, G.Adj i j → v ∈ (b i).1 ∧ v ∈ (b j).1 := fun j => by
      by_cases h : G.Adj i j
      · obtain ⟨v, hv⟩ := h.2; exact ⟨v, fun _ => hv⟩
      · obtain ⟨p, _⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 (hb i)); exact ⟨p, fun k => absurd k h⟩
    choose f hf using hv
    refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
    · intro j hj
      have hj := (Finset.mem_filter.1 hj).2
      refine Finset.mem_filter.2 ⟨(hf j hj).1, Finset.one_lt_card.2 ⟨_, mem_basesAt.2 ⟨hb i, (hf j hj).1⟩, _, mem_basesAt.2 ⟨hb j, (hf j hj).2⟩, fun e => hj.1 (binj _ _ e)⟩⟩
    · intro j hj k hk h
      have hj := (Finset.mem_filter.1 hj).2
      have hk := (Finset.mem_filter.1 hk).2
      rcases three hj.1 (hf j hj).1 (hf j hj).2 (h ▸ (hf k hk).2) with e | e
      exacts [absurd e.symm hk.1, e.symm]
    · intro v hv
      obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
      obtain ⟨t, ht, hne⟩ := Finset.exists_mem_ne (show 1 < (basesAt (bases 𝔾) v).card from v2) (b i).1
      rw [mem_basesAt] at ht
      obtain ⟨j, hj⟩ := b.surjective ⟨t, ht.1⟩
      have hj' : (b j).1 = t := by rw [hj]
      have hij : i ≠ j := fun e => hne (by rw [e, hj'])
      have ha : G.Adj i j := ⟨hij, v, v1, hj' ▸ ht.2⟩
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, ?_⟩
      by_contra h
      exact hij (binj _ _ (base_unique S.square (hb i) (hb j) h (hf j ha).1 v1 (hf j ha).2 (hj' ▸ ht.2)))
  have hsp : Sparse G := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have h := hdeg i
      have h2 : dd 𝔾 (b i).1 ≤ 3 := by rw [← (mem_bases.1 (hb i)).card_eq]; exact Finset.card_filter_le _ _
      convert h.trans_le h2
    · rintro i j k ⟨ij, u, u1, u2⟩ ⟨jk, v, v1, v2⟩ ⟨ki, w, w1, w2⟩
      have uv : u ≠ v := fun e => by rcases three ij u1 u2 (e ▸ v2) with h | h; exacts [ki h, jk h.symm]
      have uw : u ≠ w := fun e => by rcases three ij u1 u2 (e ▸ w1) with h | h; exacts [ki h, jk h.symm]
      have vw : v ≠ w := fun e => by rcases three jk v1 v2 (e ▸ w2) with h | h; exacts [ij h, ki h.symm]
      have hT := base_of (adj_of (hb j) u2 v1 uv) (adj_of (hb i) u1 w2 uw) (adj_of (hb k) v2 w1 vw)
      obtain ⟨m, hm⟩ := b.surjective ⟨_, hT⟩
      have hm : (b m).1 = {u, v, w} := by rw [hm]
      have mu : u ∈ (b m).1 := by rw [hm]; simp
      have mv : v ∈ (b m).1 := by rw [hm]; simp
      have mw : w ∈ (b m).1 := by rw [hm]; simp
      rcases three ij u1 u2 mu with rfl | rfl
      · rcases three jk v1 v2 mv with h | h
        exacts [ij h, ki h.symm]
      · rcases three ki w1 w2 mw with h | h
        exacts [jk h, ij h.symm]
    · rintro i j k l hik hjl ⟨ij, u, u1, u2⟩ ⟨jk, v, v1, v2⟩ ⟨kl, w, w1, w2⟩ ⟨li, z, z1, z2⟩
      have uv : u ≠ v := fun e => by rcases three ij u1 u2 (e ▸ v2) with h | h; exacts [hik h.symm, jk h.symm]
      have vw : v ≠ w := fun e => by rcases three jk v1 v2 (e ▸ w2) with h | h; exacts [hjl h.symm, kl h.symm]
      have wz : w ≠ z := fun e => by rcases three kl w1 w2 (e ▸ z2) with h | h; exacts [hik h, li h.symm]
      have zu : z ≠ u := fun e => by rcases three li z1 z2 (e ▸ u2) with h | h; exacts [hjl h, ij h.symm]
      have uw : u ≠ w := fun e => by rcases three ij u1 u2 (e ▸ w1) with h | h; exacts [hik h.symm, jk h.symm]
      have vz : v ≠ z := fun e => by rcases three jk v1 v2 (e ▸ z1) with h | h; exacts [hjl h.symm, kl h.symm]
      exact S.square u w v z uw vz (adj_of (hb j) u2 v1 uv) (adj_of (hb i) u1 z2 zu.symm) (adj_of (hb k) w1 v2 vw.symm) (adj_of (hb l) w2 z1 wz)
  have hends : ends G = 2 * w := by
    unfold ends
    have h1 : (Finset.univ.filter fun p : Fin 11 × Fin 11 => G.Adj p.1 p.2).card = ∑ i, (Finset.univ.filter fun j => G.Adj i j).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
    have h2 : ∑ i, dd 𝔾 (b i).1 = ∑ t ∈ bases 𝔾, dd 𝔾 t := by
      rw [← Finset.sum_coe_sort (bases 𝔾) (dd 𝔾)]
      exact Equiv.sum_comp b fun t => dd 𝔾 t.1
    have h3 := sum_numBases (G := 𝔾) (Sh 𝔾)
    have h4 : ∑ u ∈ Sh 𝔾, numBases 𝔾 u = 2 * w := by
      rw [Finset.sum_congr rfl fun u hu => show numBases 𝔾 u = 2 by rw [numBases_eq S.flat, ite_eq_left (mem_Sh.1 hu)], Finset.sum_const, hw, smul_eq_mul, mul_comm]
    have h5 : ∑ t ∈ bases 𝔾, dd 𝔾 t = ∑ t ∈ bases 𝔾, {u ∈ t | u ∈ Sh 𝔾}.card := by
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold dd; congr 1; ext u; simp [mem_Sh]
    refine Eq.trans (by congr!) (h1.trans ?_)
    rw [Finset.sum_congr rfl fun i _ => hdeg i, h2, h5, ← h3, h4]
  obtain ⟨i, e, C, R, hc⟩ := all_graphs h5 h16 hsp hends
  obtain ⟨t0, ht0⟩ := Finset.card_pos.1 (show 0 < (bases 𝔾).card by rw [S.eleven]; norm_num)
  obtain ⟨p0, _⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht0)
  let B : ℕ → Finset V := fun n => if h : n < 11 then (b (e ⟨n, h⟩)).1 else ∅
  have hB : ∀ n (h : n < 11), B n = (b (e ⟨n, h⟩)).1 := fun n h => dite_eq_left h
  let ct : ℕ → V := fun c => if h : ∃ v, v ∈ B (c / 11) ∧ v ∈ B (c % 11) then h.choose else p0
  have hA : ∀ n, n < 11 → ∀ k, k < 11 → (AdjL (dec w (gr (lv w) i)) n k ↔ n ≠ k ∧ ∃ v, v ∈ B n ∧ v ∈ B k) := fun n hn k hk => by
    rw [hB n hn, hB k hk, ← R ⟨n, hn⟩ ⟨k, hk⟩]
    show (e ⟨n, hn⟩ ≠ e ⟨k, hk⟩ ∧ _) ↔ _
    rw [e.injective.ne_iff, Ne, Fin.mk.injEq]
  refine ⟨i, B, ct, ⟨fun n hn => by rw [hB n hn]; exact hb _, fun n hn k hk h => ?_, fun t ht => ?_, C, hA, fun c hc => ?_⟩, hc⟩
  · rw [hB n hn, hB k hk] at h
    exact congrArg Fin.val (e.injective (binj _ _ h))
  · obtain ⟨j, hj⟩ := b.surjective ⟨t, ht⟩
    refine ⟨e.symm j, (e.symm j).2, ?_⟩
    rw [hB _ (e.symm j).2]
    show (b (e (e.symm j))).1 = t
    rw [e.apply_symm_apply, hj]
  · have h1 := C.lt c hc
    have h : ∃ v, v ∈ B (c / 11) ∧ v ∈ B (c % 11) := ((hA (c / 11) (by omega) (c % 11) (by omega)).1 (Or.inl (by rwa [show 11 * (c / 11) + c % 11 = c by omega]))).2
    show ct c ∈ _ ∧ ct c ∈ _
    have : ct c = h.choose := dite_eq_left h
    rw [this]; exact h.choose_spec

/-- **The remaining cases**: the number of centres, the graph, the pairs `(m, q)` and the number of missing contacts;
every private ray has at least two extra neighbours (`lack = 0`). -/
theorem remaining (K : ContactLimits) (S : Covered11 x) (h5 : 5 ≤ (Sh 𝔾).card) (h16 : (Sh 𝔾).card ≤ 16) : ∃ i B ct,
    Lab x (dec (Sh 𝔾).card (gr (lv (Sh 𝔾).card) i)) B ct ∧ ∃ f ∈ fins (Sh 𝔾).card i,
      f.1 = (dec (Sh 𝔾).card (gr (lv (Sh 𝔾).card) i)).map (fun c => (mm 𝔾 (ct c), qq 𝔾 (ct c))) ∧ (prs (Finset.range 11) (Lab.Miss x B)).card = f.2 ∧ TurnsHarmonic.lack 𝔾 = 0 := by
  obtain ⟨i, B, ct, L, c, hc⟩ := exists_lab S rfl h5 h16
  obtain ⟨f, hf, h1, h2, h3⟩ := graphOk_sound L.codes (valid K S L) (by rw [dec_length]; exact h16) hc
  have h4 := budget_lack S L
  unfold lw at h3
  dsimp only at h3
  exact ⟨i, B, ct, L, f, hf, h1, h2, by omega⟩

end ElevenThrough28
