import ThreeWings.Statement
import CommonMate.Main

/-!
# Four extension arguments (math-model 056ad, section 2, last item, and section 3; 056aa; 056z, section 2), for any number of bases

All four use the same step, `choice`: eight bases can be met with one ray prescribed (027c).  No ray-criticality, no bound on the number of rays, `T` is any
number of bases.
* `sources`: private extra neighbours of `o` with no other extra neighbour: at most `T - 9 - r(y)`, for every further neighbour `y` of `o`;
* `private_active`, `ordinary_active`: an active extra neighbour exists if `T ≤ r(o) + 9`.
-/

set_option linter.unusedSectionVars false

open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold CommonMate

namespace ThreeWings

variable {V : Type} [Fintype V] {x : V → E} {o y v : V}

local notation "𝔾" => orthGraph x

/-- A choice of rays without a right angle that contains `y` and meets all bases of `F`, if at most eight of them miss `y` (027c). -/
theorem choice (h : IsKS x) {F : Finset (Finset V)} (hF : F ⊆ bases 𝔾) (h8 : (F.filter fun t => y ∉ t).card ≤ 8) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(𝔾).Adj a b) ∧ y ∈ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice (SixResidual.ks_rays h) (v := y) (F := F.filter fun t => y ∉ t) (fun t ht => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      exact ⟨SixResidual.isBase_of (SixResidual.ks_system h).1 t (hF h1), h2⟩) h8
  refine ⟨c, fun a ha b hb o => h1 a ha b hb o.1 o.2, h2, fun t ht => ?_⟩
  by_cases hy : y ∈ t
  · exact ⟨y, hy, h2⟩
  · exact h3 t (Finset.mem_filter.2 ⟨ht, hy⟩)

/-- The only base of a private ray. -/
lemma base_private {G : SimpleGraph V} (h : mul G v = 1) : ∃ t ∈ bases G, v ∈ t ∧ ∀ s ∈ bases G, v ∈ s → s = t := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
  have m : ∀ s, s ∈ bases G ∧ v ∈ s ↔ s = t := fun s => by rw [← Finset.mem_filter (p := fun s => v ∈ s), ht, Finset.mem_singleton]
  exact ⟨t, ((m t).2 rfl).1, ((m t).2 rfl).2, fun s hs hv => (m s).1 ⟨hs, hv⟩⟩

lemma missing_card (G : SimpleGraph V) (y : V) : ((bases G).filter fun t => y ∉ t).card + mul G y = (bases G).card := by
  have := Finset.card_filter_add_card_filter_not (s := bases G) (fun t => y ∈ t)
  unfold mul SixResidual.times; omega

lemma extra_symm {G : SimpleGraph V} {a b : V} (h : Extra G a b) : Extra G b a := ⟨h.1.symm, fun ⟨t, h1, h2, h3⟩ => h.2 ⟨t, h1, h3, h2⟩⟩

/-- **Private rays that point only to `o`.**  Let `y` be a neighbour of `o`, and `S` a set of private extra neighbours of `o`, `y` not among them, that have
no other extra neighbour.  Then `|S| + r(y) + 9 ≤ T`.  (056ad: `T = 12`, `r(y) = 2`, so `|S| ≤ 1`; with a private `y`, `|S| ≤ 2` as in 058, section 4.) -/
theorem sources (h : IsKS x) (oy : (𝔾).Adj o y) (S : Finset V)
    (hS : ∀ s ∈ S, s ≠ y ∧ Extra 𝔾 o s ∧ mul 𝔾 s = 1 ∧ ∀ w, Extra 𝔾 s w → w = o) : S.card + mul 𝔾 y + 9 ≤ (bases 𝔾).card := by
  by_contra hlt
  choose! t ht vt only using fun s (hs : s ∈ S) => base_private (hS s hs).2.2.1
  -- two neighbours of `o`, one of them in `S`, are not at a right angle
  have far : ∀ s ∈ S, ∀ w, (𝔾).Adj o w → ¬(𝔾).Adj s w := fun s hs w ow sw =>
    (hS s hs).2.1.2 ⟨_, triangle (hS s hs).2.1.1 ow sw, by simp, by simp⟩
  have tinj : Set.InjOn t S := fun s hs s' hs' e => by
    by_contra n
    exact far s hs s' (hS s' hs').2.1.1 ((mem_bases.1 (ht s hs)).1 s (vt s hs) s' (e ▸ vt s' hs') n)
  have yt : ∀ s ∈ S, y ∉ t s := fun s hs hy =>
    far s hs y oy ((mem_bases.1 (ht s hs)).1 s (vt s hs) y hy (hS s hs).1)
  have card : (((bases 𝔾) \ S.image t).filter fun t => y ∉ t).card ≤ 8 := by
    have e : ((bases 𝔾) \ S.image t).filter (fun t => y ∉ t) = ((bases 𝔾).filter fun t => y ∉ t) \ S.image t := by
      ext s; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    have sub : S.image t ⊆ (bases 𝔾).filter fun t => y ∉ t := fun s hs => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
      exact Finset.mem_filter.2 ⟨ht a ha, yt a ha⟩
    have := missing_card 𝔾 y
    have k := Finset.card_sdiff_add_card_eq_card sub
    rw [Finset.card_image_of_injOn tinj] at k
    rw [e]; omega
  obtain ⟨c, ind, yc, hit⟩ := choice h Finset.sdiff_subset card
  have oc : o ∉ c := fun q => ind o q y yc oy
  -- the members of `S` whose base is missed are added
  have key : ∀ s ∈ S, (∀ a ∈ t s, a ∉ c) → ∀ u ∈ c, ¬(𝔾).Adj s u := by
    intro s hs miss u hu su
    by_cases tg : Together 𝔾 s u
    · obtain ⟨q, hq, sq, uq⟩ := tg
      exact miss u (only s hs q hq sq ▸ uq) hu
    · exact oc ((hS s hs).2.2.2 u ⟨su, tg⟩ ▸ hu)
  obtain ⟨q, hq, miss⟩ := unc h {u | u ∈ c ∨ u ∈ S ∧ ∀ a ∈ t u, a ∉ c} (by
    rintro u (hu | ⟨hu, mu⟩) w (hw | ⟨hw, mw⟩)
    · exact ind u hu w hw
    · exact fun q => key w hw mw u hu q.symm
    · exact key u hu mu w hw
    · exact far u hu w (hS w hw).2.1.1)
  by_cases hs : q ∈ S.image t
  · obtain ⟨s, sS, rfl⟩ := Finset.mem_image.1 hs
    exact miss s (vt s sS) (Or.inr ⟨sS, fun a ha hc => miss a ha (Or.inl hc)⟩)
  · obtain ⟨a, ha, hc⟩ := hit q (Finset.mem_sdiff.2 ⟨hq, hs⟩)
    exact miss a ha (Or.inl hc)

/-- **Of two private extra neighbours of `o` one has a further extra neighbour**, if `o` has a neighbour `y` with `T ≤ r(y) + 10`. -/
theorem one_source (h : IsKS x) (oy : (𝔾).Adj o y) (hT : (bases 𝔾).card ≤ mul 𝔾 y + 10) {a b : V} (ha : Extra 𝔾 o a) (hb : Extra 𝔾 o b) (ab : a ≠ b)
    (ma : mul 𝔾 a = 1) (mb : mul 𝔾 b = 1) (ay : a ≠ y) (bby : b ≠ y) : 2 ≤ extraDeg 𝔾 a ∨ 2 ≤ extraDeg 𝔾 b := by
  by_contra hc
  push Not at hc
  have only : ∀ s, Extra 𝔾 o s → extraDeg 𝔾 s < 2 → ∀ w, Extra 𝔾 s w → w = o := fun s hs hd w hw =>
    Finset.card_le_one.1 (Nat.le_of_lt_succ hd) w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩) o (Finset.mem_filter.2 ⟨Finset.mem_univ _, extra_symm hs⟩)
  have := sources h oy {a, b} fun s hs => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    exacts [⟨ay, ha, ma, only _ ha hc.1⟩, ⟨bby, hb, mb, only _ hb hc.2⟩]
  rw [Finset.card_pair ab] at this
  omega

/-- A ray of a choice with `o`, at a right angle to an active ray, is active. -/
lemma act_of {c : Set V} (ind : ∀ a ∈ c, ∀ b ∈ c, ¬(𝔾).Adj a b) (oc : o ∈ c) (av : Act 𝔾 o v) {u : V} (hu : u ∈ c) (vu : (𝔾).Adj v u) : Act 𝔾 o u :=
  ⟨by rintro rfl; exact av.2 vu.symm, ind o oc u hu⟩

/-- **056aa in the form used here**: an active private ray has an active extra neighbour, if `T ≤ r(o) + 9`. -/
theorem private_active (h : IsKS x) (hT : (bases 𝔾).card ≤ mul 𝔾 o + 9) (av : Act 𝔾 o v) (h1 : mul 𝔾 v = 1) :
    ∃ w, Act 𝔾 o w ∧ Extra 𝔾 v w := by
  by_contra hno
  push Not at hno
  obtain ⟨t, ht, vt, only⟩ := base_private h1
  have ot : o ∉ t := fun q => av.2 ((mem_bases.1 ht).1 o q v vt av.1.symm)
  obtain ⟨c, ind, oc, hit⟩ := choice (y := o) h (Finset.erase_subset t (bases 𝔾)) (by
    have e : ((bases 𝔾).erase t).filter (fun t => o ∉ t) = ((bases 𝔾).filter fun t => o ∉ t).erase t := by
      ext s; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [e, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ht, ot⟩)]
    have := missing_card 𝔾 o; omega)
  have miss : ∀ u ∈ t, u ∉ c := by
    obtain ⟨s, hs, m⟩ := unc h c ind
    obtain rfl : s = t := by
      by_contra n
      obtain ⟨a, ha, hc⟩ := hit s (Finset.mem_erase.2 ⟨n, hs⟩)
      exact m a ha hc
    exact m
  have key : ∀ u ∈ c, ¬(𝔾).Adj v u := fun u hu vu => by
    by_cases tg : Together 𝔾 v u
    · obtain ⟨q, hq, vq, uq⟩ := tg
      exact miss u (only q hq vq ▸ uq) hu
    · exact hno u (act_of ind oc av hu vu) ⟨vu, tg⟩
  obtain ⟨s, hs, m⟩ := unc h (insert v c) (by
    rintro u (rfl | hu) w (rfl | hw)
    exacts [(𝔾).loopless.irrefl _, key w hw, fun q => key u hu q.symm, ind u hu w hw])
  obtain ⟨a, ha, hc⟩ := hit s (Finset.mem_erase.2 ⟨fun e => m v (e ▸ vt) (Or.inl rfl), hs⟩)
  exact m a ha (Or.inr hc)

/-- **056z, section 2, last paragraph**: an active ray in two bases has an active extra neighbour, if all other active rays of one of these bases are private
and `T ≤ r(o) + 9`. -/
theorem ordinary_active (h : IsKS x) (hT : (bases 𝔾).card ≤ mul 𝔾 o + 9) (av : Act 𝔾 o v) (h2 : mul 𝔾 v = 2) {t : Finset V} (ht : t ∈ bases 𝔾) (vt : v ∈ t)
    (hp : ∀ w ∈ t, w ≠ v → Act 𝔾 o w → mul 𝔾 w = 1) : ∃ w, Act 𝔾 o w ∧ Extra 𝔾 v w := by
  by_contra hno
  push Not at hno
  obtain ⟨t', ht', n⟩ : ∃ t' ∈ (bases 𝔾).filter fun t => v ∈ t, t' ≠ t :=
    Finset.exists_mem_ne (by unfold mul SixResidual.times at h2; omega) t
  obtain ⟨tb, vt'⟩ := Finset.mem_filter.1 ht'
  have two : ∀ s ∈ bases 𝔾, v ∈ s → s = t ∨ s = t' := fun s hs vs => by
    have sub : ({t, t'} : Finset (Finset V)) ⊆ (bases 𝔾).filter fun t => v ∈ t := fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨ht, vt⟩, ht']
    have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair n.symm]; exact h2.le)
    have : s ∈ ({t, t'} : Finset (Finset V)) := e ▸ Finset.mem_filter.2 ⟨hs, vs⟩
    simpa using this
  have ot : o ∉ t' := fun q => av.2 ((mem_bases.1 tb).1 o q v vt' av.1.symm)
  obtain ⟨c, ind, oc, hit⟩ := choice (y := o) h (Finset.erase_subset t' (bases 𝔾)) (by
    have e : ((bases 𝔾).erase t').filter (fun t => o ∉ t) = ((bases 𝔾).filter fun t => o ∉ t).erase t' := by
      ext s; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [e, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨tb, ot⟩)]
    have := missing_card 𝔾 o; omega)
  have miss : ∀ u ∈ t', u ∉ c := by
    obtain ⟨s, hs, m⟩ := unc h c ind
    obtain rfl : s = t' := by
      by_contra n
      obtain ⟨a, ha, hc⟩ := hit s (Finset.mem_erase.2 ⟨n, hs⟩)
      exact m a ha hc
    exact m
  obtain ⟨s, hs, m⟩ := unc h {u | u ∈ c ∧ ¬(𝔾).Adj v u ∨ u = v} (by
    rintro u (⟨hu, hu'⟩ | rfl) w (⟨hw, hw'⟩ | rfl)
    exacts [ind u hu w hw, fun q => hu' q.symm, hw', (𝔾).loopless.irrefl _])
  have vs : v ∉ s := fun q => m v q (Or.inr rfl)
  obtain ⟨a, ha, hc⟩ := hit s (Finset.mem_erase.2 ⟨by rintro rfl; exact vs vt', hs⟩)
  have va : (𝔾).Adj v a := by by_contra q; exact m a ha (Or.inl ⟨hc, q⟩)
  have aa := act_of ind oc av hc va
  by_cases tg : Together 𝔾 v a
  · obtain ⟨q, hq, vq, aq⟩ := tg
    rcases two q hq vq with rfl | rfl
    · obtain ⟨r, -, -, only⟩ := base_private (hp a aq va.ne' aa)
      exact vs (only s hs ha ▸ (only q hq aq ▸ vq))
    · exact miss a aq hc
  · exact hno a aa ⟨va, tg⟩

end ThreeWings
