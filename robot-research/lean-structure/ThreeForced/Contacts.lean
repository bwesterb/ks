import ThreeForced.Centres
import SevenFrames.TwoCentres

/-!
# 055f, section 2: seven bases in contact

The seven-base theorem of 057e (`SevenFrames`, proved, no hypothesis) for families with at most two centres.

`cover_false`: three bases cannot meet all sharing pairs and all pairs without a contact.
`cover_one`: if three bases meet all pairs without a contact and the sharing pairs of one centre, then the other centre has three extra neighbours.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeForced

open EndPrices
open EndpointCaps (Sh mem_Sh)
open SharedWinner (basesAt)
open Turns (pairsU untouched)
open TurnsHarmonic (mem_pairsU)

variable {W : Type} [Fintype W] {y : W → E} {N : ℕ}

local notation "𝔾" => orthGraph y

/-- Disjoint, with a right angle between a ray of the first and a ray of the second. -/
def Good (y : W → E) (s t : Finset W) : Prop := Disjoint s t ∧ ∃ b ∈ s, ∃ c ∈ t, ⟪y b, y c⟫_ℝ = 0

/-- Seven bases written as frames. -/
structure Lists (T : Finset (Finset W)) (e : Fin 7 → Finset W) (g : Fin 7 → Fin 3 → W) : Prop where
  inj : Function.Injective e
  mem : ∀ i, e i ∈ T
  onto : ∀ t ∈ T, ∃ i, e i = t
  gmem : ∀ i k, g i k ∈ e i
  gonto : ∀ i, ∀ v ∈ e i, ∃ k, g i k = v
  ginj : ∀ i, Function.Injective (g i)

theorem exists_lists {T : Finset (Finset W)} (hT : T ⊆ bases 𝔾) (h7 : T.card = 7) : ∃ e g, Lists T e g := by
  let q : Fin 7 ≃ T := (Finset.equivFinOfCardEq h7).symm
  have h3 : ∀ i, (q i).1.card = 3 := fun i => (mem_bases.1 (hT (q i).2)).card_eq
  let r : ∀ i, Fin 3 ≃ (q i).1 := fun i => (Finset.equivFinOfCardEq (h3 i)).symm
  exact ⟨fun i => (q i).1, fun i k => (r i k).1, fun i j h => q.injective (Subtype.ext h), fun i => (q i).2,
    fun t ht => ⟨q.symm ⟨t, ht⟩, by simp⟩, fun i k => (r i k).2, fun i v hv => ⟨(r i).symm ⟨v, hv⟩, by simp⟩,
    fun i k l h => (r i).injective (Subtype.ext h)⟩

/-- A ray in two bases is in no third. -/
theorem two_bases (hf : Flat 𝔾) {s t r : Finset W} (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (hst : s ≠ t) {b : W} (bs : b ∈ s) (bt : b ∈ t)
    (hr : r ∈ bases 𝔾) (br : b ∈ r) : r = s ∨ r = t := by
  by_contra hcon
  push Not at hcon
  have h : ({r, s, t} : Finset (Finset W)) ⊆ basesAt (bases 𝔾) b := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    exacts [mem_basesAt.2 ⟨hr, br⟩, mem_basesAt.2 ⟨hs, bs⟩, mem_basesAt.2 ⟨ht, bt⟩]
  have h1 := Finset.card_le_card h
  rw [Finset.card_eq_three.2 ⟨r, s, t, hcon.1, hcon.2, hst, rfl⟩] at h1
  have h2 := hf b
  unfold numBases at h2
  omega

section lists
variable (hy : BowTies.IsRays y) {T : Finset (Finset W)} (hT : T ⊆ bases (orthGraph y)) {e : Fin 7 → Finset W} {g : Fin 7 → Fin 3 → W} (L : Lists T e g)
include hy

omit [Fintype W] in
theorem onRay_eq {a b : W} (h : SevenFrames.OnRay (y a) (y b)) : a = b := by
  by_contra hne
  obtain ⟨r, hr⟩ := h
  exact hy.not_parallel b a (Ne.symm hne) r hr

include L

omit [Fintype W] in
theorem apart_iff {i j : Fin 7} : SevenFrames.Apart (fun k => y (g i k)) (fun k => y (g j k)) ↔ Disjoint (e i) (e j) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h v hv hv'
    obtain ⟨k, rfl⟩ := L.gonto i v hv
    obtain ⟨l, hl⟩ := L.gonto j _ hv'
    exact h k l ⟨1, by show y (g i k) = (1 : ℝ) • y (g j l); rw [one_smul, hl]⟩
  · intro h k l hkl
    have := onRay_eq hy hkl
    exact h (L.gmem i k) (by rw [this]; exact L.gmem j l)

include hT

theorem isBase_list (i : Fin 7) : SevenFrames.IsBase (fun k => y (g i k)) :=
  ⟨fun _ => hy.ne_zero _, fun k l h => (adj_of (hT (L.mem i)) (L.gmem i k) (L.gmem i l) fun h' => h (L.ginj i h')).2⟩

/-- **The external triangles**: with at most two centres there is no mixed triple. -/
theorem noMixed (hw : (Sh 𝔾).card ≤ 2) : SevenFrames.NoMixedTriple fun i k => y (g i k) := by
  rintro i j l hij hik hjk a b c ⟨h1, h2, h3⟩
  rw [apart_iff hy L] at hij hik hjk
  have ne : ∀ {i j : Fin 7}, Disjoint (e i) (e j) → ∀ {u v : W}, u ∈ e i → v ∈ e j → u ≠ v := by
    intro i j h u v hu hv huv
    exact Finset.disjoint_left.1 h hu (huv ▸ hv)
  have n1 := ne hij (L.gmem i a) (L.gmem j b)
  have n2 := ne hik (L.gmem i a) (L.gmem l c)
  have n3 := ne hjk (L.gmem j b) (L.gmem l c)
  have ht : ({g i a, g j b, g l c} : Finset W) ∈ bases 𝔾 := base_of ⟨n1, h1⟩ ⟨n2, h2⟩ ⟨n3, h3⟩
  have two : ∀ (i j : Fin 7) (u v : W), Disjoint (e i) (e j) → u ∈ e i → v ∈ e j → ∀ t ∈ bases 𝔾, u ∈ t → v ∈ t → u ∈ Sh 𝔾 := by
    intro i j u v h hu hv t ht hut hvt
    refine mem_Sh.2 (Finset.one_lt_card.2 ⟨e i, mem_basesAt.2 ⟨hT (L.mem i), hu⟩, t, mem_basesAt.2 ⟨ht, hut⟩, ?_⟩)
    rintro rfl
    exact Finset.disjoint_left.1 h hvt hv
  have s1 := two i j _ _ hij (L.gmem i a) (L.gmem j b) _ ht (by simp) (by simp)
  have s2 := two j i _ _ hij.symm (L.gmem j b) (L.gmem i a) _ ht (by simp) (by simp)
  have s3 := two l i _ _ hik.symm (L.gmem l c) (L.gmem i a) _ ht (by simp) (by simp)
  have h4 : ({g i a, g j b, g l c} : Finset W).card ≤ (Sh 𝔾).card := Finset.card_le_card fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  rw [(mem_bases.1 ht).card_eq] at h4
  omega

omit hT hy [Fintype W] in
theorem contact_of {i j : Fin 7} (h : Good y (e i) (e j)) : SevenFrames.InContact (fun k => y (g i k)) (fun k => y (g j k)) := by
  obtain ⟨-, b, hb, c, hc, h0⟩ := h
  obtain ⟨k, rfl⟩ := L.gonto i b hb
  obtain ⟨l, rfl⟩ := L.gonto j c hc
  exact ⟨k, l, h0⟩

end lists

variable (hy : BowTies.IsRays y) (hw : (Sh (orthGraph y)).card ≤ 2)
include hy hw

/-- **Seven disjoint bases, pairwise in contact, do not exist** (at most two centres). -/
theorem seven_good {T : Finset (Finset W)} (hT : T ⊆ bases 𝔾) (h7 : 7 ≤ T.card) (hg : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Good y s t) : False := by
  obtain ⟨T', hs, hc⟩ := Finset.exists_subset_card_eq h7
  obtain ⟨e, g, L⟩ := exists_lists (hs.trans hT) hc
  have hgg : ∀ i j, i ≠ j → Good y (e i) (e j) := fun i j hij => hg _ (hs (L.mem i)) _ (hs (L.mem j)) fun h => hij (L.inj h)
  exact SevenFrames.sevenApart (fun i k => y (g i k)) (isBase_list hy (hs.trans hT) L) (fun i j hij => (apart_iff hy L).2 (hgg i j hij).1)
    (fun i j hij => contact_of L (hgg i j hij)) (noMixed hy (hs.trans hT) L hw)

/-- **One sharing pair**: the shared ray has three extra neighbours. -/
theorem seven_pair (hf : Flat 𝔾) {T : Finset (Finset W)} (hT : T ⊆ bases 𝔾) (h7 : T.card = 7) {s₀ t₀ : Finset W} (hs : s₀ ∈ T) (ht : t₀ ∈ T) (hst : s₀ ≠ t₀) {b : W}
    (bs : b ∈ s₀) (bt : b ∈ t₀) (hg : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ¬(s = s₀ ∧ t = t₀) → ¬(s = t₀ ∧ t = s₀) → Good y s t) : 3 ≤ mm 𝔾 b := by
  have sq := TurnsHarmonic.noSq hy
  obtain ⟨e, g, L⟩ := exists_lists hT h7
  obtain ⟨i₀, rfl⟩ := L.onto _ hs
  obtain ⟨j₀, rfl⟩ := L.onto _ ht
  have hij : i₀ ≠ j₀ := fun h => hst (by rw [h])
  obtain ⟨p, rfl⟩ := L.gonto i₀ b bs
  obtain ⟨q, hq⟩ := L.gonto j₀ _ bt
  have hgg : ∀ i j, i ≠ j → ¬(i = i₀ ∧ j = j₀) → ¬(i = j₀ ∧ j = i₀) → Good y (e i) (e j) := fun i j hne h1 h2 =>
    hg _ (L.mem i) _ (L.mem j) (fun h => hne (L.inj h)) (fun h => h1 ⟨L.inj h.1, L.inj h.2⟩) fun h => h2 ⟨L.inj h.1, L.inj h.2⟩
  have hne : ¬SevenFrames.SameBase (fun k => y (g i₀ k)) (fun k => y (g j₀ k)) := by
    intro h
    refine hst (Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [(mem_bases.1 (hT hs)).card_eq, (mem_bases.1 (hT ht)).card_eq]))
    obtain ⟨k, rfl⟩ := L.gonto i₀ v hv
    obtain ⟨l, hl⟩ := h k
    rw [onRay_eq hy hl]; exact L.gmem j₀ l
  obtain ⟨h3, -⟩ := SevenFrames.shared_counts (B := fun i k => y (g i k)) (isBase_list hy hT L) hij hne
    (fun i j h h1 h2 => ⟨(apart_iff hy L).2 (hgg i j h h1 h2).1, contact_of L (hgg i j h h1 h2)⟩) (noMixed hy hT L hw) (a := p) (b := q)
    ⟨1, by rw [one_smul, hq]⟩
  -- each of the three contacts is an extra neighbour
  have key : ∀ k ∈ Finset.univ.filter (fun k => k ≠ i₀ ∧ k ≠ j₀ ∧ SevenFrames.Meets (y (g i₀ p)) fun l => y (g k l)), ∃ u ∈ e k, u ∈ partners 𝔾 (g i₀ p) := by
    intro k hk
    obtain ⟨-, k1, k2, l, hl⟩ := Finset.mem_filter.1 hk
    have d1 := (hgg i₀ k k1.symm (fun h => k2 h.2) (fun h => hij h.1)).1
    refine ⟨g k l, L.gmem k l, Finset.mem_filter.2 ⟨Finset.mem_univ _, partner_iff.2 ⟨⟨fun h => ?_, hl⟩, ?_⟩⟩⟩
    · exact Finset.disjoint_left.1 d1 bs (by rw [h]; exact L.gmem k l)
    · rintro ⟨t, ht', h1, h2⟩
      have d2 := (hgg j₀ k k2.symm (fun h => hij h.1.symm) (fun h => k1 h.2)).1
      rcases two_bases hf (hT hs) (hT ht) hst bs bt ht' h1 with rfl | rfl
      · exact Finset.disjoint_left.1 d1 h2 (L.gmem k l)
      · exact Finset.disjoint_left.1 d2 h2 (L.gmem k l)
  have key' : ∀ k, ∃ u, k ∈ Finset.univ.filter (fun k => k ≠ i₀ ∧ k ≠ j₀ ∧ SevenFrames.Meets (y (g i₀ p)) fun l => y (g k l)) → u ∈ e k ∧ u ∈ partners 𝔾 (g i₀ p) := by
    intro k
    by_cases hk : k ∈ Finset.univ.filter (fun k => k ≠ i₀ ∧ k ≠ j₀ ∧ SevenFrames.Meets (y (g i₀ p)) fun l => y (g k l))
    · obtain ⟨u, h1, h2⟩ := key k hk; exact ⟨u, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨g 0 0, fun h => absurd h hk⟩
  choose u hu using key'
  rw [← h3]
  refine Finset.card_le_card_of_injOn u (fun k hk => (hu k hk).2) fun k hk l hl h => ?_
  by_contra hkl
  obtain ⟨-, k1, k2, -⟩ := Finset.mem_filter.1 hk
  obtain ⟨-, l1, l2, -⟩ := Finset.mem_filter.1 hl
  exact Finset.disjoint_left.1 (hgg k l hkl (fun h => k1 h.1) fun h => k2 h.1).1 (hu k hk).1 (by rw [h]; exact (hu l hl).1)

/-! ### Removing bases -/

omit hy hw in
/-- Two bases that are not in contact: they share a centre, or the pair is untouched. -/
theorem not_good {s t : Finset W} (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (hst : s ≠ t) (h : ¬Good y s t) :
    (∃ v ∈ Sh 𝔾, v ∈ s ∧ v ∈ t) ∨ ({s, t} : Finset (Finset W)) ∈ pairsU y (bases 𝔾) := by
  by_cases hd : Disjoint s t
  · refine Or.inr (mem_pairsU.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hst⟩, ?_⟩)
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    · intro B hB C hC hBC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB hC
      have h' : ∀ b ∈ s, ∀ c ∈ t, ⟪y b, y c⟫_ℝ ≠ 0 := fun b hb c hc h0 => h ⟨hd, b, hb, c, hc, h0⟩
      rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
      · exact absurd rfl hBC
      · exact ⟨hd, h'⟩
      · exact ⟨hd.symm, fun b hb c hc => by rw [real_inner_comm]; exact h' c hc b hb⟩
      · exact absurd rfl hBC
  · obtain ⟨v, h1, h2⟩ := Finset.not_disjoint_iff.1 hd
    exact Or.inl ⟨v, mem_Sh.2 (Finset.one_lt_card.2 ⟨s, mem_basesAt.2 ⟨hs, h1⟩, t, mem_basesAt.2 ⟨ht, h2⟩, hst⟩), h1, h2⟩

omit hy hw in
/-- One base from each untouched pair. -/
theorem exists_hit : ∃ R : Finset (Finset W), R.card ≤ untouched y (bases 𝔾) ∧ ∀ P ∈ pairsU y (bases 𝔾), ∃ t ∈ R, t ∈ P := by
  have h : ∀ P ∈ pairsU y (bases 𝔾), ∃ t, t ∈ P := fun P hP => by
    have := (Finset.mem_powersetCard.1 (mem_pairsU.1 hP).1).2
    exact Finset.card_pos.1 (by omega)
  choose! r hr using h
  exact ⟨(pairsU y (bases 𝔾)).image r, Finset.card_image_le, fun P hP => ⟨r P, Finset.mem_image_of_mem _ hP, hr P hP⟩⟩

variable (hf : Flat (orthGraph y)) (hc : (bases (orthGraph y)).card = 10) {R : Finset (Finset W)} (hR : R.card ≤ 3)
  (hU : ∀ P ∈ pairsU y (bases (orthGraph y)), ∃ t ∈ R, t ∈ P)
include hf hc hR hU

omit hy hw hf hU in
theorem left_card : 7 ≤ (bases 𝔾 \ R).card := by
  have := Finset.le_card_sdiff R (bases 𝔾)
  omega

/-- **Not all bad pairs can be met by three bases.** -/
theorem cover_false (hS : ∀ v ∈ Sh 𝔾, ∃ t ∈ R, t ∈ bases 𝔾 ∧ v ∈ t) : False := by
  refine seven_good hy hw Finset.sdiff_subset (left_card hc hR) fun s hs t ht hst => ?_
  obtain ⟨s1, s2⟩ := Finset.mem_sdiff.1 hs
  obtain ⟨t1, t2⟩ := Finset.mem_sdiff.1 ht
  by_contra hg
  rcases not_good s1 t1 hst hg with ⟨v, hv, h1, h2⟩ | h
  · obtain ⟨r, hr, hr', hvr⟩ := hS v hv
    rcases two_bases hf s1 t1 hst h1 h2 hr' hvr with rfl | rfl
    · exact s2 hr
    · exact t2 hr
  · obtain ⟨r, hr, hr'⟩ := hU _ h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · exact s2 hr
    · exact t2 hr

/-- **The other centre has three extra neighbours.** -/
theorem cover_one {b : W} (hS : ∀ v ∈ Sh 𝔾, v ≠ b → ∃ t ∈ R, t ∈ bases 𝔾 ∧ v ∈ t) : 3 ≤ mm 𝔾 b := by
  obtain ⟨T, hT, hT7⟩ := Finset.exists_subset_card_eq (left_card hc hR)
  have hTb : T ⊆ bases 𝔾 := hT.trans Finset.sdiff_subset
  have bad : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ¬Good y s t → b ∈ s ∧ b ∈ t := by
    intro s hs t ht hst hg
    obtain ⟨s1, s2⟩ := Finset.mem_sdiff.1 (hT hs)
    obtain ⟨t1, t2⟩ := Finset.mem_sdiff.1 (hT ht)
    rcases not_good s1 t1 hst hg with ⟨v, hv, h1, h2⟩ | h
    · by_cases hvb : v = b
      · exact hvb ▸ ⟨h1, h2⟩
      · exfalso
        obtain ⟨r, hr, hr', hvr⟩ := hS v hv hvb
        rcases two_bases hf s1 t1 hst h1 h2 hr' hvr with rfl | rfl
        · exact s2 hr
        · exact t2 hr
    · exfalso
      obtain ⟨r, hr, hr'⟩ := hU _ h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
      rcases hr' with rfl | rfl
      · exact s2 hr
      · exact t2 hr
  by_cases h : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Good y s t
  · exact (seven_good hy hw hTb hT7.ge h).elim
  push Not at h
  obtain ⟨s, hs, t, ht, hst, hg⟩ := h
  obtain ⟨b1, b2⟩ := bad s hs t ht hst hg
  refine seven_pair hy hw hf hTb hT7 hs ht hst b1 b2 fun p hp q hq hpq n1 n2 => ?_
  by_contra hg'
  obtain ⟨c1, c2⟩ := bad p hp q hq hpq hg'
  rcases two_bases hf (hTb hs) (hTb ht) hst b1 b2 (hTb hp) c1 with e1 | e1 <;>
    rcases two_bases hf (hTb hs) (hTb ht) hst b1 b2 (hTb hq) c2 with e2 | e2
  · exact hpq (e1.trans e2.symm)
  · exact n1 ⟨e1, e2⟩
  · exact n2 ⟨e1, e2⟩
  · exact hpq (e1.trans e2.symm)

end ThreeForced
