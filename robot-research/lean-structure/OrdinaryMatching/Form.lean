import HigherCounts.Facts
import TwoHighStars.Pair
import FlatTwelve.Statement
import OrdinaryMatching.Counts

/-!
# From rays to a form (066g, section 1; 066i, sections 1 and 2)

READ THIS.  `flat12`: a covered family is flat (056ag); `load_kk`: `k = z + m + q`; `at_most_four`: `k ≤ 4` at a ray in two bases; `two_extra`: `m ≥ 2` if `z = 0`; `at_least_three`: `k ≥ 3` at both ends of an
extra pair of ordinary rays; `exists_frame`: its frame, the third axis is absent; `rules`: all rules hold in the frame if `k(x) + k(y) ≥ 7`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold hiding sides triples
open CommonMate
open SixResidual hiding mult FourteenInterior
open SevenApart30
open HigherCounts (Flat12)
open EndPrices (zz mm qq kk IsShared)
open TwoHighStars (sharedMates needB Geo sides triples untouched Groups axial base_private)

namespace OrdinaryMatching

open Place

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- **Ray criticality** from 056x: without any one ray at most eleven bases are left. -/
theorem needed (H : TwelveThroughThirty.TwelveBases) (S : Covered x) (v : V) : Needed 𝔾 v := by
  obtain ⟨t, ht, hv⟩ := S.cover v
  obtain ⟨c, h1, h2, h3⟩ := HigherCounts.part_colour H ⟨S.ks.ne_zero, S.ks.not_parallel⟩ (by rw [S.order]; norm_num) (fun u => u ≠ v)
    (lt_of_lt_of_eq (HigherCounts.filter_lt ht hv (by simp)) S.twelve)
  exact ⟨c, fun h => h1 v h rfl, h2, fun t ht hv => h3 t ht fun u hu e => hv (e ▸ hu)⟩

theorem twelve (H : TwelveThroughThirty.TwelveBases) (S : Covered x) : Twelve x := ⟨S.ks, needed H S, by rw [S.order]; norm_num, S.twelve⟩

theorem num_eq (v : V) : EndPrices.numBases 𝔾 v = mul 𝔾 v := by
  unfold EndPrices.numBases SharedWinner.basesAt mul SixResidual.times
  congr 1

/-- **Every ray is in one base or in two** (056ag). -/
theorem flat12 (A : Earlier) (S : Covered x) : Flat12 x := ⟨S.ks, fun v => by rw [num_eq]; exact (A.flat x (twelve A.twelve S) S.order).1 v, S.twelve⟩

theorem covered (S : Flat12 x) (h : Fintype.card V = 29) : Covered x := ⟨S.ks, h, S.twelve, fun v => by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < EndPrices.numBases 𝔾 v by have := S.flat v; omega)
  exact ⟨t, (EndPrices.mem_basesAt.1 ht).1, (EndPrices.mem_basesAt.1 ht).2⟩⟩

section
variable (S : Flat12 x)
include S

theorem mul_two (v : V) : 1 ≤ mul 𝔾 v ∧ mul 𝔾 v ≤ 2 := by have := S.flat v; rw [num_eq] at this; omega

omit S in
theorem shared_iff {v : V} : IsShared 𝔾 v ↔ 2 ≤ mul 𝔾 v := by rw [← num_eq]; rfl

theorem shared_two {v : V} (h : IsShared 𝔾 v) : mul 𝔾 v = 2 := le_antisymm (mul_two S v).2 (shared_iff.1 h)

omit S in
theorem partner_extra {v u : V} : Partner 𝔾 v u ↔ Extra 𝔾 v u := EndPrices.partner_iff

omit S in
theorem mm_eq (v : V) : mm 𝔾 v = extraDeg 𝔾 v := by
  unfold EndPrices.mm EndPrices.partners extraDeg
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact partner_extra

omit S in
theorem zz_eq (v : V) : zz 𝔾 v = sharedMates 𝔾 v := by
  unfold EndPrices.zz EndPrices.mates sharedMates
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [partner_extra, shared_iff]
  unfold Extra; tauto

/-- **`k = z + m + q`.** -/
theorem load_kk (v : V) : load 𝔾 v = kk 𝔾 v := by
  have h1 := touched_card (noSquare S.ks) v
  have h2 := EndPrices.touched_flat S.flat S.sq v
  rw [num_eq] at h2
  have h3 : (EndPrices.touched 𝔾 v).card = (touched 𝔾 v).card := rfl
  omega

/-- **`k ≤ 4` at an ordinary ray** (057zh). -/
theorem at_most_four (A : Earlier) (h : Fintype.card V = 29) {v : V} (hv : IsShared 𝔾 v) : kk 𝔾 v ≤ 4 := by
  have := HigherCounts.load_eq S A.six (by omega) v
  rw [num_eq, shared_two S hv] at this; omega

/-- **An ordinary ray without ordinary mates has two extra neighbours** (066e, section 1). -/
theorem two_extra (A : Earlier) (h : Fintype.card V = 29) {v : V} (hv : IsShared 𝔾 v) (h0 : zz 𝔾 v = 0) : 2 ≤ mm 𝔾 v := by
  have m2 := shared_two S hv
  obtain ⟨s, t, st, e⟩ := Finset.card_eq_two.1 (show ((bases 𝔾).filter fun t => v ∈ t).card = 2 from m2)
  have me : ∀ r, r ∈ bases 𝔾 ∧ v ∈ r ↔ r = s ∨ r = t := fun r => by rw [← Finset.mem_filter (p := fun t => v ∈ t), e]; simp
  have hs := (me s).2 (Or.inl rfl); have ht := (me t).2 (Or.inr rfl)
  refine HigherCounts.two_extra A.forcing S h hs.1 ht.1 st hs.2 ht.2 (fun u hu uv r hr ur => ?_) fun r hr vr => (me r).1 ⟨hr, vr⟩
  -- `u` is private
  obtain ⟨r', hr', ur', vr'⟩ : ∃ r' ∈ bases 𝔾, u ∈ r' ∧ v ∈ r' := by
    rcases Finset.mem_union.1 hu with k | k; exacts [⟨s, hs.1, k, hs.2⟩, ⟨t, ht.1, k, ht.2⟩]
  have u1 : mul 𝔾 u = 1 := by
    by_contra hn
    rw [zz_eq, sharedMates, Finset.card_eq_zero] at h0
    have : u ∈ (∅ : Finset V) := h0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_adj hr' vr' ur' uv.symm, ⟨r', hr', vr', ur'⟩, by have := mul_two S u; omega⟩
    exact absurd this (Finset.notMem_empty _)
  rw [base_private u1 hr hr' ur ur']
  exact (me r').1 ⟨hr', vr'⟩

omit S in
theorem q_pos {v u : V} (hu : IsShared 𝔾 u) (h : Partner 𝔾 v u) : 1 ≤ qq 𝔾 v ∧ qq 𝔾 v ≤ mm 𝔾 v := by
  refine ⟨Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨?_, hu⟩⟩, Finset.card_le_card (Finset.filter_subset _ _)⟩
  unfold EndPrices.partners; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩

/-- **`k ≥ 3` at an ordinary ray with an ordinary extra neighbour.** -/
theorem at_least_three (A : Earlier) (h : Fintype.card V = 29) {v u : V} (hv : IsShared 𝔾 v) (hu : IsShared 𝔾 u) (p : Partner 𝔾 v u) : 3 ≤ kk 𝔾 v := by
  have := q_pos hu p
  have := two_extra S A h hv
  unfold EndPrices.kk
  by_cases z : zz 𝔾 v = 0
  · have := this z; omega
  · omega

/-- **With `k = 3` the end is small.** -/
theorem small_of (A : Earlier) (h : Fintype.card V = 29) {v u : V} (hv : IsShared 𝔾 v) (hu : IsShared 𝔾 u) (p : Partner 𝔾 v u) (h3 : kk 𝔾 v ≤ 3) : SmallEnd 𝔾 v := by
  have := q_pos hu p
  have := two_extra S A h hv
  unfold EndPrices.kk at h3
  unfold SmallEnd
  by_cases z : zz 𝔾 v = 0
  · have := this z; omega
  · omega
end

/-! ### The frame -/

/-- **The frame of an extra pair**: `a`, `b` on the axes 0 and 1; no ray is on the axis 2, else `a`, `b` would be mates. -/
theorem exists_frame (h : IsKS x) {a b : V} (p : Extra 𝔾 a b) : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ placeOf x e a = axis 0 ∧ placeOf x e b = axis 1 ∧ ∀ v, placeOf x e v ≠ axis 2 := by
  have hx := ks_rays h
  have ab : ⟪x a, x b⟫_ℝ = 0 := p.1.2
  let n := TriangleRules.cross (x a) (x b)
  have n0 : n ≠ 0 := fun h0 => by
    obtain ⟨r, hr⟩ := parallel_of_cross (hx.ne_zero a) h0
    exact h.not_parallel a b p.1.ne r hr
  let f : Fin 3 → E := ![x a, x b, n]
  have na : ⟪x a, n⟫_ℝ = 0 := inner_cross_left _ _
  have nb : ⟪x b, n⟫_ℝ = 0 := inner_cross_right _ _
  have h0 : ∀ i, f i ≠ 0 := by
    intro i; fin_cases i
    exacts [hx.ne_zero a, hx.ne_zero b, n0]
  have ho : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ab
      | exact na
      | exact nb
      | (rw [real_inner_comm]; first | exact ab | exact na | exact nb)
  have he := unit_orthonormal h0 ho
  have pa : placeOf x (unit f) a = axis 0 := place_of_ax (ax_of_onLine he (hx.ne_zero a) ((unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩))
  have pb : placeOf x (unit f) b = axis 1 := place_of_ax (ax_of_onLine he (hx.ne_zero b) ((unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩))
  refine ⟨unit f, he, pa, pb, fun v pv => ?_⟩
  have g := TwoHighStars.geo h he
  exact p.2 ⟨_, triangle p.1 ((g.axis_axis pa pv).2 (by decide)) ((g.axis_axis pb pv).2 (by decide)), by simp, by simp⟩

/-- **The rules hold** for an extra pair of ordinary rays with `k(a) + k(b) ≥ 7` and `k(a) ≤ k(b)`. -/
theorem rules (A : Earlier) (S : Covered x) {a b : V} (ha : IsShared 𝔾 a) (hb : IsShared 𝔾 b) (p : Partner 𝔾 a b) (h7 : 7 ≤ kk 𝔾 a + kk 𝔾 b) (hab : kk 𝔾 a ≤ kk 𝔾 b) :
    ∃ (place : V → Place) (l : Fin 3 → V → ℝ) (s : Fin 3 → ℕ), Rules 𝔾 place l a b s := by
  have F := flat12 A S
  have h29 := S.order
  have h30 : Fintype.card V ≤ 30 := by omega
  obtain ⟨e, he, pa, pb, ab⟩ := exists_frame S.ks (partner_extra.1 p)
  have Fr : Frame 𝔾 (placeOf x e) (logOf x e) a b := ⟨TwoHighStars.geo S.ks he, S.twelve, mul_two F, pa, pb, ab, shared_two F ha, shared_two F hb⟩
  have hm : ∃ i, ∀ v, placeOf x e v ≠ axis i := ⟨2, ab⟩
  have h4 := TwoHighStars.four_triples S.ks he hm
  have r := Fr.rest
  have la := Fr.load_first; have lb := Fr.load_second
  rw [load_kk F] at la lb
  have a3 := at_least_three F A h29 ha hb p; have a4 := at_most_four F A h29 ha; have b4 := at_most_four F A h29 hb
  let s : Fin 3 → ℕ := fun i => (sides 𝔾 (placeOf x e) i).card
  have hs : ∀ i, (sides 𝔾 (placeOf x e) i).card = s i := fun _ => rfl
  rw [hs] at la lb; rw [hs, hs, hs] at r
  have s2 : ∀ i, s i ≤ 2 := fun i => by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals omega
  refine ⟨placeOf x e, logOf x e, s, { Fr with
    order := h29, sides_card := hs, row := ?_, words := TwoHighStars.words S.ks he hm, groups := fun i => TwoHighStars.groups S.ks he i ?_, degrees := fun t ht => ?_,
    private_extra := fun v hv => ?_, ordinary_extra := fun v hv hz => ?_, load_one := fun v => ?_, load_two := fun v w hvw => ?_, rule_B := fun t ht => ?_ }⟩
  · have ex : ∀ p q r : ℕ, s 0 = p → s 1 = q → s 2 = r → s = ![p, q, r] := fun p q r h0 h1 h2 => by
      funext i; fin_cases i <;> simp_all
    rcases (by omega : s 0 = 1 ∧ s 1 = 2 ∧ s 2 = 0 ∨ s 0 = 1 ∧ s 1 = 2 ∧ s 2 = 1 ∨ s 0 = 2 ∧ s 1 = 2 ∧ s 2 = 0) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    exacts [Or.inl (ex _ _ _ h0 h1 h2), Or.inr (Or.inl (ex _ _ _ h0 h1 h2)), Or.inr (Or.inr (ex _ _ _ h0 h1 h2))]
  · have := Fr.untouched_card i; rw [hs] at this; have := s2 i; omega
  · have := TwoHighStars.degree_bound A.interiors S.ks h30 ht; omega
  · obtain ⟨w, hw⟩ := private_extra (needed A.twelve S) S.ks hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩
  · exact TwoHighStars.ordinary_extra S.ks (needed A.twelve S) (by omega) hz
  · have := A.six x S.ks h30 v; rw [S.twelve] at this; omega
  · have := pair_load_bound S.ks hvw.1 hvw.2; rw [S.twelve] at this; omega
  · have := TwoHighStars.rule_B S.ks ht; rw [S.twelve] at this; omega

end OrdinaryMatching
