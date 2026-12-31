import ElevenThrough28.Number
import ElevenThrough28.Pentagon

/-!
# The remaining cases (sections 4 and 5)
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28

open EndPrices TwoMoreLines
open SharedWinner (basesAt)
open EndpointCaps (Sh mem_Sh)

variable {V : Type} [Fintype V] {x : V → E} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

local notation "𝔾" => orthGraph x

/-- `lack = 0`: every private ray has two extra neighbours. -/
theorem two_le_mm (h : TurnsHarmonic.lack 𝔾 = 0) {v : V} (hv : ¬IsShared 𝔾 v) : 2 ≤ mm 𝔾 v := by
  unfold TurnsHarmonic.lack at h
  have := Finset.sum_eq_zero_iff.1 h v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
  omega

/-- The base number of a ray. -/
theorem exists_base (S : Covered11 x) (L : Lab x es B ct) (v : V) : ∃ j < 11, v ∈ B j := by
  obtain ⟨t, ht, hv⟩ := S.covered v
  obtain ⟨j, hj, rfl⟩ := L.surj t ht
  exact ⟨j, hj, hv⟩

/-- A centre mate in a base of positive degree. -/
theorem zz_pos (S : Covered11 x) (L : Lab x es B ct) {j : ℕ} (hj : j < 11) {v : V} (hv : v ∈ B j) (hs : ¬IsShared 𝔾 v) (hd : deg es j ≠ 0) : 1 ≤ zz 𝔾 v := by
  rw [← L.dd_eq S.square S.flat hj] at hd
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hd)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  exact Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨mem_mates (L.mem j hj) hv h1 (fun e => hs (e ▸ h2)), h2⟩⟩

/-- The loose bases that see `v`. -/
noncomputable def hits (x : V → E) (es : List ℕ) (B : ℕ → Finset V) (v : V) : Finset ℕ :=
  (Finset.range 11).filter fun j => deg es j = 0 ∧ ∃ d ∈ B j, (orthGraph x).Adj v d

/-- **A centre with `k = 4`, `m = 2`, `q = 0` sees two loose bases.** -/
theorem two_loose (S : Covered11 x) (L : Lab x es B ct) (hl : TurnsHarmonic.lack 𝔾 = 0) {v : V} (hv : IsShared 𝔾 v) (hk : kk 𝔾 v = 4) (hm : mm 𝔾 v = 2)
    (hq : qq 𝔾 v = 0) : 2 ≤ (hits x es B v).card := by
  obtain ⟨u, w, huw, e⟩ := Finset.card_eq_two.1 hm
  have key : ∀ u ∈ partners 𝔾 v, ∃ j ∈ hits x es B v, u ∈ B j := by
    intro u hu
    have hp : Partner 𝔾 v u := by simpa [partners] using hu
    have hs : ¬IsShared 𝔾 u := fun h => by
      have : 0 < qq 𝔾 v := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, h⟩⟩
      omega
    have h1 := S.rules.pair _ _ hp
    have h2 := two_le_mm hl hs
    have h3 : 0 < qq 𝔾 u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨by simpa [partners] using partner_symm hp, hv⟩⟩
    obtain ⟨j, hj, hu⟩ := exists_base S L u
    refine ⟨j, Finset.mem_filter.2 ⟨by simpa using hj, ?_, u, hu, (partner_iff.1 hp).1⟩, hu⟩
    by_contra hd
    have := zz_pos S L hj hu hs hd
    unfold kk at h1 hk; omega
  obtain ⟨i, hi, ui⟩ := key u (by rw [e]; simp)
  obtain ⟨j, hj, wj⟩ := key w (by rw [e]; simp)
  refine Finset.one_lt_card.2 ⟨i, hi, j, hj, fun hij => ?_⟩
  subst hij
  have hi := Finset.mem_filter.1 hi
  have hi11 : i < 11 := by simpa using hi.1
  have hu : Partner 𝔾 v u := by have : u ∈ partners 𝔾 v := by rw [e]; simp
                                simpa [partners] using this
  have hw : Partner 𝔾 v w := by have : w ∈ partners 𝔾 v := by rw [e]; simp
                                simpa [partners] using this
  exact (partner_iff.1 hu).2 ⟨B i, L.mem i hi11, mem_of_two S.square (L.mem i hi11) ui wj huw (partner_iff.1 hu).1 (partner_iff.1 hw).1, ui⟩

/-- A base without centres is disjoint from all others. -/
theorem loose_disjoint (S : Covered11 x) (L : Lab x es B ct) {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i ≠ j) (h0 : deg es j = 0) : Disjoint (B i) (B j) := by
  refine Finset.disjoint_left.2 fun u u1 u2 => ?_
  have h3 : 0 < deg es j := by
    rw [← L.dd_eq S.square S.flat hj]
    exact Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨u2, L.shared_of hi hj hij u1 u2⟩⟩
  omega

/-- Two centres of one base see different loose bases. -/
theorem hits_disjoint (S : Covered11 x) (L : Lab x es B ct) {i : ℕ} (hi : i < 11) (hd : deg es i ≠ 0) {v w : V} (hv : v ∈ B i) (hw : w ∈ B i) (hvw : v ≠ w) :
    Disjoint (hits x es B v) (hits x es B w) := by
  refine Finset.disjoint_left.2 fun j h1 h2 => ?_
  obtain ⟨hj, h0, a, ha, h1⟩ := Finset.mem_filter.1 h1
  obtain ⟨-, -, b, hb, h2⟩ := Finset.mem_filter.1 h2
  have hj : j < 11 := by simpa using hj
  have hij : i ≠ j := fun e => hd (e ▸ h0)
  have hdis := loose_disjoint S L hi hj hij h0
  exact hvw (one_contact S.square (L.mem i hi) (L.mem j hj) hdis hv hw ha hb h1 h2).1

/-- **Row 2 in general**: a base of three centres with `k = 4`, `m = 2`, `q = 0` needs six loose bases. -/
theorem six_loose (S : Covered11 x) (L : Lab x es B ct) (hl : TurnsHarmonic.lack 𝔾 = 0) {i : ℕ} (hi : i < 11) (hd : deg es i = 3)
    (h : ∀ v ∈ B i, kk 𝔾 v = 4 ∧ mm 𝔾 v = 2 ∧ qq 𝔾 v = 0) : 6 ≤ ((Finset.range 11).filter fun j => deg es j = 0).card := by
  have hs := (L.deg_three S.square S.flat hi).1 hd
  have h1 : ((B i).biUnion (hits x es B)).card = ∑ v ∈ B i, (hits x es B v).card :=
    Finset.card_biUnion fun v hv w hw hvw => hits_disjoint S L hi (by omega) hv hw hvw
  have h2 : (B i).card • 2 ≤ ∑ v ∈ B i, (hits x es B v).card :=
    Finset.card_nsmul_le_sum _ _ _ fun v hv => two_loose S L hl (hs v hv) (h v hv).1 (h v hv).2.1 (h v hv).2.2
  rw [(mem_bases.1 (L.mem i hi)).card_eq] at h2
  have h3 : (B i).biUnion (hits x es B) ⊆ (Finset.range 11).filter fun j => deg es j = 0 := by
    intro j hj
    obtain ⟨v, _, hj⟩ := Finset.mem_biUnion.1 hj
    obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_filter.2 ⟨a, b⟩
  have := Finset.card_le_card h3
  simp only [smul_eq_mul] at h2; omega

/-- If all missing contacts lie in the selection `s`, a base outside has none. -/
theorem miss_in {s : Finset ℕ} (hs : s ⊆ Finset.range 11) (h : (prs (Finset.range 11) (Lab.Miss x B)).card ≤ (prs s (Lab.Miss x B)).card) {i j : ℕ}
    (hM : Lab.Miss x B i j) : i ∈ s ∧ j ∈ s := by
  have hsub : prs s (Lab.Miss x B) ⊆ prs (Finset.range 11) (Lab.Miss x B) := by
    intro p hp
    simp only [prs, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hs hp.1.1, hs hp.1.2⟩, hp.2⟩
  have he := Finset.eq_of_subset_of_card_le hsub h
  have hi : i ∈ Finset.range 11 := by simpa using hM.1
  have hj : j ∈ Finset.range 11 := by simpa using hM.2.1
  rcases lt_or_gt_of_ne hM.2.2.1 with h' | h'
  · have : (j, i) ∈ prs s (Lab.Miss x B) := by rw [he]; exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj, hi⟩, h', Lab.miss_symm _ _ hM⟩
    have := (Finset.mem_product.1 (Finset.mem_filter.1 this).1); exact ⟨this.2, this.1⟩
  · have : (i, j) ∈ prs s (Lab.Miss x B) := by rw [he]; exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, h', hM⟩
    have := (Finset.mem_product.1 (Finset.mem_filter.1 this).1); exact ⟨this.1, this.2⟩

theorem mis_zero {s : Finset ℕ} (hs : s ⊆ Finset.range 11) (h : (prs (Finset.range 11) (Lab.Miss x B)).card ≤ (prs s (Lab.Miss x B)).card) {i : ℕ}
    (hi : i ∉ s) : mis (Lab.Miss x B) i = 0 := by
  unfold mis
  exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ hM => hi (miss_in hs h hM).1)

/-! ### Row 1 -/

/-- All centres have `m = 0` and all rays outside one loose base are centres: impossible. -/
theorem row_one (S : Covered11 x) (L : Lab x es B ct) (hl : TurnsHarmonic.lack 𝔾 = 0) (hm : ∀ c ∈ es, mm 𝔾 (ct c) = 0) {i : ℕ} (hi : i < 11) (h0 : deg es i = 0)
    (h3 : ∀ j < 11, j ≠ i → deg es j = 3) : False := by
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < (B i).card by rw [(mem_bases.1 (L.mem i hi)).card_eq]; norm_num)
  have hs : ¬IsShared 𝔾 v := fun h => by
    have : 0 < deg es i := by
      rw [← L.dd_eq S.square S.flat hi]; exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, h⟩⟩
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < (partners 𝔾 v).card by have := two_le_mm hl hs; unfold mm at this; omega)
  have hp : Partner 𝔾 v u := by simpa [partners] using hu
  obtain ⟨j, hj, uj⟩ := exists_base S L u
  by_cases hji : j = i
  · subst hji; exact (partner_iff.1 hp).2 ⟨_, L.mem j hj, hv, uj⟩
  · have hu := (L.deg_three S.square S.flat hj).1 (h3 j hj hji) u uj
    obtain ⟨c, hc, rfl, -⟩ := L.exists_code S.square hj uj hu
    have h4 := hm c hc
    exact absurd (Finset.card_eq_zero.1 h4) (Finset.ne_empty_of_mem (show v ∈ partners 𝔾 (ct c) by simpa [partners] using partner_symm hp))

/-! ### Row 2 -/

theorem kk_ct (S : Covered11 x) (L : Lab x es B ct) {c : ℕ} (hc : c ∈ es) : kk 𝔾 (ct c) = zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c) := by
  unfold kk; rw [L.zz_eq S.square S.flat hc]

theorem row_two (S : Covered11 x) (L : Lab x [37, 61, 87, 98, 109] B ct) (hl : TurnsHarmonic.lack 𝔾 = 0)
    (h : ∀ c ∈ [37, 61, 87, 98, 109], mm 𝔾 (ct c) = 2 ∧ qq 𝔾 (ct c) = 0) : False := by
  have h6 := six_loose S L hl (i := 10) (by norm_num) (by decide) fun v hv => by
    have hs := (L.deg_three S.square S.flat (i := 10) (by norm_num)).1 (by decide) v hv
    obtain ⟨c, hc, rfl, hi⟩ := L.exists_code S.square (by norm_num) hv hs
    obtain ⟨h1, h2⟩ := h c hc
    have hz : zc [37, 61, 87, 98, 109] c = 2 := by
      have : ∀ c ∈ [37, 61, 87, 98, 109], (c / 11 = 10 ∨ c % 11 = 10) → zc [37, 61, 87, 98, 109] c = 2 := by decide
      exact this c hc hi
    exact ⟨by rw [kk_ct S L hc, hz, h1, h2], h1, h2⟩
  exact absurd h6 (by decide)

/-! ### Rows 3 and 4: a path of three centres and two isolated centres -/

/-- A middle base of the path without missing contacts: its private ray has `m = 2`, `q = 1` and sees one of the isolated centres, with `k ≤ 2`. -/
theorem path_ray (S : Covered11 x) (L : Lab x [37, 61, 86, 98, 109] B ct) {i e : ℕ} (hi : i = 9 ∧ e = 86 ∨ i = 10 ∧ e = 98) (h0 : mis (Lab.Miss x B) i = 0)
    (h86 : mm 𝔾 (ct 86) = 2 ∧ qq 𝔾 (ct 86) = 0) (h98 : mm 𝔾 (ct 98) = 2 ∧ qq 𝔾 (ct 98) = 0) (h109 : mm 𝔾 (ct 109) + qq 𝔾 (ct 109) = 2 ∧ qq 𝔾 (ct 109) ≤ 1) :
    ∃ v ∈ B i, ¬IsShared 𝔾 v ∧ (∀ u ∈ B i, u ≠ v → IsShared 𝔾 u) ∧ kk 𝔾 v = 5 ∧ qq 𝔾 v = 1 ∧ ∃ d, (d = 37 ∨ d = 61) ∧ Partner 𝔾 v (ct d) ∧
      mm 𝔾 (ct d) + qq 𝔾 (ct d) ≤ 2 := by
  have hz : zc [37, 61, 86, 98, 109] 86 = 1 ∧ zc [37, 61, 86, 98, 109] 98 = 1 ∧ zc [37, 61, 86, 98, 109] 109 = 2 := by decide
  have hi11 : i < 11 := by omega
  have hd : deg [37, 61, 86, 98, 109] i = 2 := by rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hat : at' [37, 61, 86, 98, 109] i = [e, 109] := by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have he : zc [37, 61, 86, 98, 109] e = 1 ∧ mm 𝔾 (ct e) = 2 ∧ qq 𝔾 (ct e) = 0 := by
    rcases hi with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨hz.1, h86⟩, ⟨hz.2.1, h98⟩]
  obtain ⟨v, hv, hs, ho, hzv, mc, qc, rfl, rfl, a1, a2, a3, a4, a5, a6⟩ := two_ray S L hi11 hd
  rw [hat] at a3 a4 a5
  simp only [su, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he, hz, List.length_cons, List.length_nil] at a3 a4 a5
  rw [h0] at a4
  have hm : mm 𝔾 v ≠ 3 := fun h => by have := a5 h; omega
  have hk : mm 𝔾 v = 2 ∧ qq 𝔾 v = 1 := by omega
  obtain ⟨d, hd, hp, hdi, hk2, -⟩ := a6 hk.1 hk.2
  refine ⟨v, hv, hs, ho, by unfold kk; omega, hk.2, d, ?_, hp, by omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rw [hz.1, h86.1, h86.2] at hk2; omega
  · rw [hz.2.1, h98.1, h98.2] at hk2; omega
  · rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd (by decide) hdi

/-- What both rows have in common: the two private rays see different isolated centres. -/
theorem path_common (K : ContactLimits) (S : Covered11 x) (L : Lab x [37, 61, 86, 98, 109] B ct) (hU : (prs (Finset.range 11) (Lab.Miss x B)).card = 2)
    (h86 : mm 𝔾 (ct 86) = 2 ∧ qq 𝔾 (ct 86) = 0) (h98 : mm 𝔾 (ct 98) = 2 ∧ qq 𝔾 (ct 98) = 0) (h109 : mm 𝔾 (ct 109) + qq 𝔾 (ct 109) = 2 ∧ qq 𝔾 (ct 109) ≤ 1) :
    (∀ d, d = 37 ∨ d = 61 → mm 𝔾 (ct d) + qq 𝔾 (ct d) ≤ 2) ∧ ∃ v ∈ B 9, ¬IsShared 𝔾 v ∧ (∀ u ∈ B 9, u ≠ v → IsShared 𝔾 u) ∧ kk 𝔾 v = 5 ∧ qq 𝔾 v = 1 ∧
      ∃ d, (d = 37 ∨ d = 61) ∧ Partner 𝔾 v (ct d) := by
  have h7 := seven_ok K S L {0, 1, 2, 3, 5, 7, 8} (by decide) (by decide) (by decide)
  have h7 : (prs (Finset.range 11) (Lab.Miss x B)).card ≤ (prs {0, 1, 2, 3, 5, 7, 8} (Lab.Miss x B)).card := by
    rw [hU]; simpa using h7
  obtain ⟨v, v1, v2, v3, v4, v5, d, hd, hp, hk⟩ := path_ray S L (Or.inl ⟨rfl, rfl⟩) (mis_zero (by decide) h7 (by decide)) h86 h98 h109
  obtain ⟨v', v1', v2', -, -, -, d', hd', hp', hk'⟩ := path_ray S L (Or.inr ⟨rfl, rfl⟩) (mis_zero (by decide) h7 (by decide)) h86 h98 h109
  have hb := L.ct_mem 109 (by decide)
  have hsb := L.shared_ct (c := 109) (by decide)
  have hne : d ≠ d' := fun e => by
    subst e
    refine S.square v v' (ct d) (ct 109) (fun e => v2 (L.shared_of (i := 9) (j := 10) (by norm_num) (by norm_num) (by norm_num) v1 (e ▸ v1'))) (fun e => ?_)
      (partner_iff.1 hp).1 (adj_of (L.mem 9 (by norm_num)) v1 hb.1 fun e => v2 (e ▸ hsb)) (partner_iff.1 hp').1
      (adj_of (L.mem 10 (by norm_num)) v1' hb.2 fun e => v2' (e ▸ hsb))
    have := L.ct_inj S.flat (c := d) (d := 109) (by rcases hd with rfl | rfl <;> decide) (by decide) e
    omega
  refine ⟨fun a ha => ?_, v, v1, v2, v3, v4, v5, d, hd, hp⟩
  have : a = d ∨ a = d' := by omega
  rcases this with rfl | rfl <;> assumption

theorem row_three (K : ContactLimits) (S : Covered11 x) (L : Lab x [37, 61, 86, 98, 109] B ct) (hl : TurnsHarmonic.lack 𝔾 = 0)
    (hU : (prs (Finset.range 11) (Lab.Miss x B)).card = 2) (h : ∀ c ∈ [37, 61, 86, 98, 109], mm 𝔾 (ct c) = 2 ∧ qq 𝔾 (ct c) = 0) : False := by
  have h109 := h 109 (by decide)
  obtain ⟨-, v, v1, v2, v3, v4, v5, d, hd, hp⟩ := path_common K S L hU (h 86 (by decide)) (h 98 (by decide)) (by omega)
  -- the other isolated centre
  obtain ⟨o, ho, hdo⟩ : ∃ o, (o = 37 ∨ o = 61) ∧ d ≠ o := by
    rcases hd with rfl | rfl
    exacts [⟨61, Or.inr rfl, by norm_num⟩, ⟨37, Or.inl rfl, by norm_num⟩]
  have oes : o ∈ [37, 61, 86, 98, 109] := by rcases ho with rfl | rfl <;> decide
  have des : d ∈ [37, 61, 86, 98, 109] := by rcases hd with rfl | rfl <;> decide
  have hos := L.shared_ct oes
  have hzo : zz 𝔾 (ct o) = 0 := by rw [L.zz_eq S.square S.flat oes]; rcases ho with rfl | rfl <;> decide
  have hzo : ∀ y ∈ mates 𝔾 (ct o), ¬IsShared 𝔾 y := fun y hy hs => by
    have : 0 < zz 𝔾 (ct o) := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hs⟩⟩
    omega
  have hqo : ∀ y, Partner 𝔾 (ct o) y → ¬IsShared 𝔾 y := fun y hy hs => by
    have : 0 < qq 𝔾 (ct o) := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨by simpa [partners] using hy, hs⟩⟩
    have := (h o oes).2; omega
  have hn : numBases 𝔾 v = 1 := by rw [numBases_eq S.flat, ite_eq_right v2]
  have h9 := L.mem 9 (by norm_num)
  rcases S.rules.ruleV v (ct o) hos (fun e => v2 (e ▸ hos)) (by rw [v4, ite_eq_right v2]) with h1 | ⟨y, hy, h1⟩ | ⟨y, hy, h1⟩
  · -- `v` sees the other centre: then `q ≥ 2`
    rcases adj_cases h1 with h1 | ⟨t, ht, a, b⟩
    · have : ({ct d, ct o} : Finset V) ⊆ {u ∈ partners 𝔾 v | IsShared 𝔾 u} := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        exacts [Finset.mem_filter.2 ⟨by simpa [partners] using hp, L.shared_ct des⟩, Finset.mem_filter.2 ⟨by simpa [partners] using h1, hos⟩]
      have := Finset.card_le_card this
      rw [Finset.card_pair fun e => hdo (L.ct_inj S.flat des oes e)] at this
      change 2 ≤ qq 𝔾 v at this; omega
    · rw [base_eq hn ht h9 a v1] at b
      have := (L.ct_at S.flat oes (i := 9) (by norm_num)).1 b
      omega
  · -- `v` sees a mate of the other centre
    have hs := hzo y hy
    rcases adj_cases h1 with h1 | ⟨t, ht, a, b⟩
    · have h2 := S.rules.pair _ _ h1
      have h3 := two_le_mm hl hs
      have h4 : 0 < zz 𝔾 y := Finset.card_pos.2 ⟨ct o, Finset.mem_filter.2 ⟨mates_symm hy, hos⟩⟩
      have h5 : kk 𝔾 y = zz 𝔾 y + mm 𝔾 y + qq 𝔾 y := rfl
      omega
    · rw [base_eq hn ht h9 a v1] at b
      exact hs (v3 y b h1.ne')
  · -- the other centre sees a mate of `v`
    have hs : IsShared 𝔾 y := by
      rcases adj_cases (mates_adj hy) with h2 | ⟨t, ht, a, b⟩
      · simp only [mates, Finset.mem_filter] at hy; exact absurd h2 hy.2.2
      · rw [base_eq hn ht h9 a v1] at b
        exact v3 y b (mates_adj hy).ne'
    rcases adj_cases h1 with h1 | ⟨t, ht, a, b⟩
    · exact hqo y h1 hs
    · exact hzo y (mem_mates ht a b h1.ne) hs

/-! ### Row 5: the pentagon -/

theorem row_five (K : ContactLimits) (S : Covered11 x) (L : Lab x [73, 74, 86, 98, 109] B ct) (hl : TurnsHarmonic.lack 𝔾 = 0)
    (hU : (prs (Finset.range 11) (Lab.Miss x B)).card = 4) (h : ∀ c ∈ [73, 74, 86, 98, 109], mm 𝔾 (ct c) = 2 ∧ qq 𝔾 (ct c) = 0) : False := by
  -- all missing contacts are among the loose bases
  have hS1 := eight_ok K S L {0, 1, 2, 3, 4, 5, 6, 9} (by decide) (by decide) (by decide) (by decide)
  have hS2 := eight_ok K S L {0, 1, 2, 3, 4, 5, 7, 10} (by decide) (by decide) (by decide) (by decide)
  let c : Fin 5 → ℕ := ![74, 73, 86, 109, 98]
  let β : Fin 5 → ℕ := ![6, 7, 9, 10, 8]
  have cm : ∀ i, c i ∈ [73, 74, 86, 98, 109] := by decide
  have ci : Function.Injective c := by decide
  have ip : ∀ i : Fin 5, i ≠ i + 1 := by decide
  have βlt : ∀ i, β i < 11 := by decide
  have βd : ∀ i, deg [73, 74, 86, 98, 109] (β i) = 2 := by decide
  have βn : ∀ i, ∀ j < 6, β i ≠ j := by decide
  have βS : ∀ i, β i ∈ ({0, 1, 2, 3, 4, 5, 6, 9} : Finset ℕ) → β i ∉ ({0, 1, 2, 3, 4, 5, 7, 10} : Finset ℕ) := by decide
  have in1 : ∀ i, (c i / 11 = β i ∨ c i % 11 = β i) ∧ (c (i + 1) / 11 = β i ∨ c (i + 1) % 11 = β i) := by decide
  have d0 : ∀ j < 6, deg [73, 74, 86, 98, 109] j = 0 := by decide
  have d1 : ∀ j < 11, deg [73, 74, 86, 98, 109] j = 0 → j < 6 := by decide
  have z2 : ∀ i, zc [73, 74, 86, 98, 109] (c i) = 2 := by decide
  choose C C1 C2 C3 using fun i => two_ray S L (βlt i) (βd i)
  have X1 : ∀ i, ct (c i) ∈ B (β i) := fun i => (L.ct_at S.flat (cm i) (βlt i)).2 (in1 i).1
  have X2 : ∀ i, ct (c (i + 1)) ∈ B (β i) := fun i => (L.ct_at S.flat (cm (i + 1)) (βlt i)).2 (in1 i).2
  have Xi : Function.Injective fun i => ct (c i) := fun i j hij => ci (L.ct_inj S.flat (cm i) (cm j) hij)
  have ne1 : ∀ i j, ct (c i) ≠ C j := fun i j e => C2 j (e ▸ L.shared_ct (cm i))
  have hbase : ∀ i, ({ct (c i), ct (c (i + 1)), C i} : Finset V) = B (β i) := fun i => by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [X1 i, X2 i, C1 i]
    · rw [(mem_bases.1 (L.mem _ (βlt i))).card_eq, Finset.card_eq_three.2 ⟨_, _, _, fun e => ?_, ne1 i i, ne1 (i + 1) i, rfl⟩]
      exact absurd (Xi e) (ip i)
  have P : Pent 𝔾 (fun i => ct (c i)) C := ⟨fun i => by rw [hbase i]; exact L.mem _ (βlt i), Xi, ne1⟩
  obtain ⟨i, hi⟩ := pentagon P (isRays S.ks) (L := (Finset.range 6).image B)
    (by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
      exact L.mem j (by have := Finset.mem_range.1 hj; omega))
    (by
      intro D hD i
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hD
      have hj := Finset.mem_range.1 hj
      rw [hbase i]
      exact loose_disjoint S L (βlt i) (by omega) (βn i j hj) (d0 j hj))
    (by
      intro D hD D' hD' hne
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hD
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hD'
      have hj := Finset.mem_range.1 hj
      have hj' := Finset.mem_range.1 hj'
      exact loose_disjoint S L (by omega) (by omega) (fun e => hne (e ▸ rfl)) (d0 j' hj'))
    (by
      intro D hD i
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hD
      have hj := Finset.mem_range.1 hj
      rw [hbase i]
      by_contra hn
      push Not at hn
      have hM : Lab.Miss x B (β i) j := ⟨βlt i, by omega, βn i j hj, loose_disjoint S L (βlt i) (by omega) (βn i j hj) (d0 j hj), hn⟩
      exact βS i (miss_in (by decide) (hU.trans_le hS1) hM).1 (miss_in (by decide) (hU.trans_le hS2) hM).1)
  have hc := h _ (cm i)
  have h2 := two_loose S L hl (L.shared_ct (cm i)) (by rw [kk_ct S L (cm i), z2, hc.1, hc.2]) hc.1 hc.2
  have hsub : (hits x [73, 74, 86, 98, 109] B (ct (c i))).image B ⊆ {D ∈ (Finset.range 6).image B | ∃ d ∈ D, (𝔾).Adj (ct (c i)) d} := by
    intro D hD
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨a, b, e⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 (d1 j (Finset.mem_range.1 a) b)), e⟩
  have h3 := (Finset.card_le_card hsub).trans hi
  rw [image_card (s := hits x _ B (ct (c i))) L (Finset.filter_subset _ _)] at h3
  omega

/-! ### All cases together -/

theorem fins_cases {w i : ℕ} {f : List (ℕ × ℕ) × ℕ} (h : f ∈ fins w i) :
    (w = 5 ∧ i = 5 ∧ f = ([(2, 0), (2, 0), (2, 0), (2, 0), (2, 0)], 3)) ∨ (w = 5 ∧ i = 6 ∧ f = ([(2, 0), (2, 0), (2, 0), (2, 0), (2, 0)], 4)) ∨
    (w = 5 ∧ i = 10 ∧ (f = ([(2, 0), (2, 0), (2, 0), (2, 0), (2, 0)], 2) ∨ f = ([(2, 0), (2, 1), (2, 0), (2, 0), (1, 1)], 2) ∨
      f = ([(2, 1), (2, 0), (2, 0), (2, 0), (1, 1)], 2))) ∨
    (w = 15 ∧ i = 0 ∧ f = (List.replicate 15 (0, 0), 10)) := by
  unfold fins at h
  split at h <;> simp_all [List.replicate]

theorem graph5 : dec 5 (gr (lv 5) 5) = [37, 61, 87, 98, 109] := by decide +kernel
theorem graph6 : dec 5 (gr (lv 5) 6) = [73, 74, 86, 98, 109] := by decide +kernel
theorem graph10 : dec 5 (gr (lv 5) 10) = [37, 61, 86, 98, 109] := by decide +kernel
theorem graph15 : ∃ i < 11, deg (dec 15 (gr (lv 15) 0)) i = 0 ∧ ∀ j < 11, j ≠ i → deg (dec 15 (gr (lv 15) 0)) j = 3 := by decide +kernel

/-- **No uncolourable system of eleven bases, each ray in a base, with 5 to 16 centres.** -/
theorem no_centres (K : ContactLimits) (S : Covered11 x) (h5 : 5 ≤ (Sh 𝔾).card) (h16 : (Sh 𝔾).card ≤ 16) : False := by
  obtain ⟨i, B, ct, L, f, hf, h1, h2, h3⟩ := remaining K S h5 h16
  rcases fins_cases hf with ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, hf'⟩ | ⟨hw, rfl, rfl⟩ <;> rw [hw] at L h1
  · rw [graph5] at L h1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h1
    exact row_two S L h3 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro c (rfl | rfl | rfl | rfl | rfl) <;> omega)
  · rw [graph6] at L h1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h1
    exact row_five K S L h3 h2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro c (rfl | rfl | rfl | rfl | rfl) <;> omega)
  · rw [graph10] at L h1
    rcases hf' with rfl | rfl | rfl <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h1
    · exact row_three K S L h3 h2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro c (rfl | rfl | rfl | rfl | rfl) <;> omega)
    · have := (path_common K S L h2 (by omega) (by omega) (by omega)).1 61 (Or.inr rfl)
      omega
    · have := (path_common K S L h2 (by omega) (by omega) (by omega)).1 37 (Or.inl rfl)
      omega
  · obtain ⟨j, hj, a, b⟩ := graph15
    dsimp only at h1
    refine row_one S L h3 (fun c hc => ?_) hj a b
    have : (mm 𝔾 (ct c), qq 𝔾 (ct c)) ∈ List.replicate 15 ((0 : ℕ), (0 : ℕ)) := by rw [h1]; exact List.mem_map_of_mem hc
    exact congrArg Prod.fst (List.eq_of_mem_replicate this)

end ElevenThrough28
