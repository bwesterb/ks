import VirtualContact.Price

/-!
# The sum of the costs with two forced rays

`total27` is inequality (4) of 057d after the transfers: the two forced rays are private with private extra neighbours, and each of them also
pays for the directions in which it wins, loses to nobody and is farther than the other one.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace VirtualContact

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs
open ManyMates hiding cost_centre CentreTable centreTable total_raw total_raw_of exists_marks capV capV_eq contacts_at untouched_eq total_count mid_le
  count_main cost_private
open Turns hiding mates
open TakeOver (share Position Counts)
open SharedWinner (basesAt Shared Wins)
open EndpointCaps (Sh mem_Sh)
open WeightedWinners EndPrices Mates
open ThreeForced (cost_centre centreTable capV capV_eq ForcedSet)
open FlatBudget (Lo WinsAt)
open StarBases (un norm_un)
open ReflectedRepairs (mass mass_nonneg)

variable {V : Type} [Fintype V] {x : V → E} {N : ℕ} {a b : V}

local notation "𝔾" => orthGraph x

/-- The comparison weights: a centre with `k ≤ 3` gets 1.05 against a private ray. -/
noncomputable def ω₀ (x : V → E) : V → V → ℝ := wt x fun _ _ => false

/-- What a centre pays for each private extra neighbour. -/
noncomputable def fee (x : V → E) (v : V) : ℝ := if kk (orthGraph x) v ≤ 3 then 43400 else 5225

lemma private_base (hf : Flat 𝔾) {v : V} (hv : ¬IsShared 𝔾 v) : ∃ t, NoFourfold.through (bases 𝔾) v = {t} := by
  have : numBases 𝔾 v = 1 := by rw [numBases_eq hf, ite_eq_right hv]
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 this
  refine ⟨t, ?_⟩
  rw [← ht]; unfold NoFourfold.through SharedWinner.basesAt; congr

/-- At a private ray with private extra neighbours the losses with weights are the plain losses. -/
theorem beat_eq (hf : Flat 𝔾) {v : V} (hv : ¬IsShared 𝔾 v) (hq : qq 𝔾 v = 0) : BeatB 𝔾 (bases 𝔾) x (ω₀ x) v = Lo 𝔾 (bases 𝔾) x v := by
  obtain ⟨t, ht⟩ := private_base hf hv
  have tv : t ∈ bases 𝔾 ∧ v ∈ t := FlatBudget.mem_through.1 (by rw [ht]; simp)
  have only : ∀ s ∈ bases 𝔾, v ∈ s → s = t := fun s hs h => by
    have := FlatBudget.mem_through.2 ⟨hs, h⟩; rw [ht] at this; simpa using this
  have w1 : ∀ u, Partner 𝔾 v u → ¬IsShared 𝔾 u := fun u hu hs => by
    have : u ∈ ({u ∈ partners 𝔾 v | IsShared 𝔾 u} : Finset V) := Finset.mem_filter.2 ⟨mem_par.2 hu, hs⟩
    rw [Finset.card_eq_zero.1 hq] at this; simp at this
  have w2 : ∀ u, Partner 𝔾 v u → ω₀ x v u = 1 ∧ ω₀ x u v = 1 := fun u hu => by simp [ω₀, wt, hv, w1 u hu]
  have c : ∀ u, Counts 𝔾 (bases 𝔾) t v u ↔ Partner 𝔾 v u := fun u => by
    rw [partner_iff]
    refine and_congr_right fun ha => ⟨?_, fun h => ⟨fun hu => h ⟨t, tv.1, tv.2, hu⟩, fun hp => ?_⟩⟩
    · rintro ⟨h1, -⟩ ⟨s, hs, h2, h3⟩; rw [only s hs h2] at h3; exact h1 h3
    · obtain ⟨s, hs, hus⟩ := covered hf u
      exact h ⟨s, hs, hp s hs hus, hus⟩
  have bl : ∀ u, Blocks 𝔾 (bases 𝔾) v u ↔ Partner 𝔾 v u := fun u => by rw [blocks_iff]; simp [hv]
  ext p
  constructor
  · rintro ⟨⟨s, hs, h1, h2⟩, u, hu, h3⟩
    have hu := (bl u).1 hu
    rw [(w2 u hu).1, (w2 u hu).2] at h3
    obtain rfl := only s hs h1
    exact ⟨s, FlatBudget.mem_through.2 ⟨hs, h1⟩, h2, u, (c u).2 hu, by simpa using h3⟩
  · rintro ⟨s, hs, h2, u, hu, h3⟩
    obtain ⟨hs, h1⟩ := FlatBudget.mem_through.1 hs
    obtain rfl := only s hs h1
    have hu := (c u).1 hu
    exact ⟨⟨s, hs, h1, h2⟩, u, (bl u).2 hu, by rw [(w2 u hu).1, (w2 u hu).2]; simpa using h3⟩

/-- **The total with weights for two forced rays.** -/
theorem forced_mass_w (hx : BowTies.IsRays x) (hf : Flat 𝔾) (pa : ¬IsShared 𝔾 a) (pb : ¬IsShared 𝔾 b) (qa : qq 𝔾 a = 0) (qb : qq 𝔾 b = 0)
    (hF : ForcedSet 𝔾 (bases 𝔾) {a, b}) : 10 ^ 7 ≤ ∑ v, 10 ^ 7 * PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x (ω₀ x) v)
      + mass (Fr 𝔾 (bases 𝔾) x a b) + mass (Fr 𝔾 (bases 𝔾) x b a) := by
  have hω : ∀ v u, 0 < ω₀ x v u := wt_pos _
  have pos : Position 𝔾 x := ⟨hx.ne_zero, fun _ _ h => h.2⟩
  have tie : ∀ (r s : V → V → ℝ), (∀ v u, 0 < r v u) → (∀ v u, 0 < s v u) →
      ∀ᵐ p ∂(volume : Measure E), ∀ v u, (𝔾).Adj v u → r v u ^ 2 * share p (x v) ≠ s v u ^ 2 * share p (x u) := by
    intro r s hr hs
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : (𝔾).Adj v u
    · have := ties_null_w (hx.ne_zero v) (hx.ne_zero u) (pos.orth v u hvu) (hr v u) (hs v u)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  have h0 : ∀ᵐ p ∂(volume : Measure E), p ∈ (⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 (bases 𝔾) x (ω₀ x) v) ∪ Fr 𝔾 (bases 𝔾) x a b ∪ Fr 𝔾 (bases 𝔾) x b a := by
    filter_upwards [tie (fun _ _ => 1) (fun _ _ => 1) (by simp) (by simp), tie (ω₀ x) (fun v u => ω₀ x u v) hω fun v u => hω u v] with p hp hp'
    by_cases hl : ∃ v, p ∈ BeatB 𝔾 (bases 𝔾) x (ω₀ x) v
    · obtain ⟨v, hv⟩ := hl
      exact Or.inl (Or.inl (by simpa using ⟨v, hv⟩))
    have win := (ThreeForced.selection_point_z (Q := {c | ({a, b} : Set V) ⊆ c}) ThreeForced.isUpper_sub (ω₀ x) (ThreeForced.must_iff.2 hF)
      (fun t ht => ⟨Finset.card_pos.1 (by rw [(mem_bases.1 ht).card_eq]; norm_num), (mem_bases.1 ht).isClique⟩) (by simpa using hp) hp').resolve_right hl
    push Not at hl
    have win : ({a, b} : Set V) ⊆ {z | ∃ t ∈ bases 𝔾, Wins x p t z} := win
    have wa : p ∈ Wn (bases 𝔾) x a := by
      obtain ⟨t, ht, h1, h2⟩ := win (Or.inl rfl); exact ⟨t, FlatBudget.mem_through.2 ⟨ht, h1⟩, h2⟩
    have wb : p ∈ Wn (bases 𝔾) x b := by
      obtain ⟨t, ht, h1, h2⟩ := win (Or.inr rfl); exact ⟨t, FlatBudget.mem_through.2 ⟨ht, h1⟩, h2⟩
    have la := hl a
    have lb := hl b
    rw [beat_eq hf pa qa] at la
    rw [beat_eq hf pb qb] at lb
    rcases le_total (⟪p, un (x a)⟫_ℝ ^ 2) (⟪p, un (x b)⟫_ℝ ^ 2) with h | h
    · exact Or.inl (Or.inr ⟨⟨wa, h⟩, la⟩)
    · exact Or.inr ⟨⟨wb, h⟩, lb⟩
  have h := TakeOver.dir_ac.ae_le h0
  have e : mass ((⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 (bases 𝔾) x (ω₀ x) v) ∪ Fr 𝔾 (bases 𝔾) x a b ∪ Fr 𝔾 (bases 𝔾) x b a) = 10 ^ 7 := by
    have h : ∀ᵐ p ∂PatternRule.dir, p ∈ (⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 (bases 𝔾) x (ω₀ x) v) ∪ Fr 𝔾 (bases 𝔾) x a b ∪ Fr 𝔾 (bases 𝔾) x b a := h
    have : PatternRule.dir.real ((⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 (bases 𝔾) x (ω₀ x) v) ∪ Fr 𝔾 (bases 𝔾) x a b ∪ Fr 𝔾 (bases 𝔾) x b a) = 1 :=
      (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
    unfold ReflectedRepairs.mass
    rw [this, mul_one]
  have u : mass (⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 (bases 𝔾) x (ω₀ x) v) ≤ ∑ v, 10 ^ 7 * PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x (ω₀ x) v) := by
    unfold ReflectedRepairs.mass; rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (by norm_num)
  have m1 := ReflectedRepairs.mass_union ((⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 (bases 𝔾) x (ω₀ x) v) ∪ Fr 𝔾 (bases 𝔾) x a b) (Fr 𝔾 (bases 𝔾) x b a)
  have m2 := ReflectedRepairs.mass_union (⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 (bases 𝔾) x (ω₀ x) v) (Fr 𝔾 (bases 𝔾) x a b)
  linarith

/-- **The price of a terminal with the corrections** (057d, sections 4 and 5: at most `431200 + 50400 m`). -/
theorem terminal_turn (hx : BowTies.IsRays x) (hf : Flat 𝔾) (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) (pa : ¬IsShared 𝔾 a) {m : ℕ} (hm : m ≤ 5)
    {L X : ℝ} (hL : mass (Lo 𝔾 (bases 𝔾) x a) ≤ L) (h1 : L + X ≤ pc m) (h2 : X ≤ 25875 * m) (h3 : L + 3 * X ≤ 155000 * m) :
    mass (Lo 𝔾 (bases 𝔾) x a) + mass (Fr 𝔾 (bases 𝔾) x a b) + X ≤ 442806 + 50640 * m := by
  have pos : Position 𝔾 x := ⟨hx.ne_zero, fun _ _ h => h.2⟩
  have hT : ∀ t ∈ bases 𝔾, (𝔾).IsNClique 3 t := fun t ht => mem_bases.1 ht
  obtain ⟨t, ht⟩ := private_base hf pa
  obtain ⟨q, r, -, -, fr, -, k⟩ := base_frame pos hT (show t ∈ NoFourfold.through (bases 𝔾) a by rw [ht]; simp)
  have e : Wn (bases 𝔾) x a = NoFourfold.Win (un (x a)) (un (x q)) (un (x r)) := by
    ext p; unfold Wn; rw [ht]; simp only [Finset.mem_singleton, exists_eq_left]; exact k p
  have H := ev pos hT a
  have hW : mass (Low (un (x a)) (Wn (bases 𝔾) x a)) ≤ 404402 := by rw [e]; exact low_one fr
  obtain ⟨b', e', T, U, D, hT'⟩ := exists_two (norm_un (hx.ne_zero a)) (norm_un (hx.ne_zero b)) (cos_un pos h)
  have small : mass (Lo 𝔾 (bases 𝔾) x a) + mass (Fr 𝔾 (bases 𝔾) x a b) ≤ mass (Lo 𝔾 (bases 𝔾) x a) / 2 + 393601 →
      mass (Lo 𝔾 (bases 𝔾) x a) + mass (Fr 𝔾 (bases 𝔾) x a b) + X ≤ 442806 + 50640 * m := fun h => by
    interval_cases m <;> norm_num [pc] at h1 h2 h3 ⊢ <;> linarith
  by_cases c1 : 3 * T ^ 2 ≤ 2
  · refine small ?_
    have := half H D; have := swap D hT' c1; have := cut_half D.fr
    unfold Fr; linarith
  by_cases c2 : 49 / 67 ≤ T ^ 2
  · have w := whole H D; have t := turned H D; have := cut_seven D.fr D.T0 c2
    unfold Fr
    interval_cases m <;> norm_num [pc] at h1 h2 h3 ⊢ <;> linarith
  · refine small ?_
    have k := cut_third (frame_neg D.fr) D.U0 (by
      have h1 : T ^ 2 * U ^ 2 = 1 := by rw [← mul_pow, D.TU]; norm_num
      have := D.U0; have : 0 < U ^ 2 := by positivity
      nlinarith)
    have := half H D; have := cut_big D.fr D.T0 (by linarith)
    unfold caps at *; unfold Fr; linarith

/-- The kinds of the blockers, listed. -/
lemma cnum_g {v : V} (g : Fin (mm 𝔾 v) ≃ {u // u ∈ partners 𝔾 v}) : cnum (fun i => kd x (g i).1) = qq 𝔾 v := by
  unfold cnum qq
  refine Finset.card_bij (fun i _ => (g i).1) (fun i hi => ?_) (fun i _ j _ h => g.injective (Subtype.ext h)) fun u hu => ?_
  · refine Finset.mem_filter.2 ⟨(g i).2, ?_⟩
    have := (Finset.mem_filter.1 hi).2
    by_contra h; exact this (kd_priv h)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact ⟨g.symm ⟨u, h1⟩, by simp [kd_ne h2], by simp⟩

/-- The extra charge of a terminal. -/
noncomputable def far' (x : V → E) (a b v : V) : ℝ :=
  (if v = a then mass (Fr (orthGraph x) (bases (orthGraph x)) x a b) else 0) + if v = b then mass (Fr (orthGraph x) (bases (orthGraph x)) x b a) else 0

/-- **The price of every ray.** -/
theorem price (S : Ten x N) (hab : a ≠ b) (pa : ¬IsShared 𝔾 a) (pb : ¬IsShared 𝔾 b) (qa : qq 𝔾 a = 0) (qb : qq 𝔾 b = 0)
    (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) (h' : TwoTerminals.absCos (x b) (x a) ≤ 1 / 3) (v : V) :
    ∃ M, GoodM x v M ∧ costS x (ω₀ x) (rs fun _ _ => false) v M + far' x a b v ≤
      if IsShared 𝔾 v then capV x v
      else 187780 + 255026 * (if v = a ∨ v = b then 1 else 0) + 50640 * (mm 𝔾 v : ℝ) + ∑ u ∈ partners 𝔾 v, if IsShared 𝔾 u then fee x u else 0 := by
  obtain ⟨g⟩ := listing (x := x) v
  split_ifs with hv hv'
  · have f0 : far' x a b v = 0 := by
      unfold far'; rw [ite_eq_right (by rintro rfl; exact pa hv), ite_eq_right (by rintro rfl; exact pb hv), add_zero]
    obtain ⟨a, b, hba, ha2, hab, htri, hcost⟩ := cost_centre S.rays S.flat hv g
    have h := centreTable a b (mm 𝔾 v) (fun i => decide (IsShared 𝔾 (g i).1)) hba ha2
      (by rw [cnt_eq, hab]; exact S.kk_centre hv)
    rw [cnt_eq, hab, ← capV_eq hba ha2 hab htri] at h
    simp only [f0, add_zero]
    refine hcost h (wt_pos _) (fun u => ?_) fun u => ?_
    · by_cases hu : IsShared 𝔾 u
      · simp [ω₀, wt, hu, hv]
      · simp [ω₀, wt, hu, hv, kk]
    · simp [rs]
  all_goals
    have hr : ∀ u, Partner 𝔾 v u → ω₀ x u v / ω₀ x v u = lratio (kd x u) false false := by
      intro u _
      by_cases hs : IsShared 𝔾 u
      · by_cases hk : kk 𝔾 u ≤ 3 <;> simp [ω₀, wt, hs, hv, kd, hk, lratio, cratio]
      · rw [kd_priv hs]; simp [ω₀, wt, hs, hv, lratio]
    have hs : ∀ u, Partner 𝔾 v u → rs (fun _ _ => false) v u = lres (kd x u) false false := by
      intro u _
      unfold kd; split_ifs <;> simp [rs, lres]
    have sumg : ∀ f : V → ℝ, ∑ u ∈ partners 𝔾 v, f u = ∑ i, f (g i).1 := by
      intro f; rw [← Finset.sum_coe_sort]; exact (Equiv.sum_comp g fun u => f u.1).symm
    have hc := cnum_g g
    have hk := S.kk_private hv
    have k5 : mm 𝔾 v + qq 𝔾 v ≤ 5 := by unfold kk at hk; omega
  · -- a terminal
    have q0 : qq 𝔾 v = 0 := by rcases hv' with rfl | rfl <;> assumption
    rw [q0] at hc
    have hp : (fun i => kd x (g i).1) = fun _ : Fin (mm 𝔾 v) => Nbr.priv := by
      funext i; by_contra hn
      have : i ∈ (Finset.univ.filter fun i => kd x (g i).1 ≠ .priv) := by simpa using hn
      unfold cnum at hc; rw [Finset.card_eq_zero.1 hc] at this; simp at this
    have hp' : ∀ i, kd x (g i).1 = .priv := fun i => congrFun hp i
    obtain ⟨M, hM, L, X, h1, h2, h3, h4, h5⟩ := cost0 S.rays S.flat (fun u hu => S.kk_centre hu) hv g (by rw [hp]; exact core_term (by omega)) (wt_pos _) hr hs
    refine ⟨M, hM, ?_⟩
    rw [sumg, Finset.sum_eq_zero (s := Finset.univ) fun i _ => by rw [hp' i]; rfl, add_zero] at h2
    rw [sumg, Finset.sum_eq_zero (s := Finset.univ) fun i _ => ite_eq_right (kd_eq_priv.1 (hp' i))]
    have be := beat_eq S.flat hv q0
    unfold ω₀ at be
    rw [be] at h1 h2
    unfold ω₀
    change mass (Lo 𝔾 (bases 𝔾) x v) ≤ L at h1
    change costS x _ _ v M ≤ mass (Lo 𝔾 (bases 𝔾) x v) + X at h2
    rcases hv' with rfl | rfl
    · have := terminal_turn S.rays S.flat h pa (by omega) h1 h3 h4 h5
      unfold far'; rw [ite_eq_left rfl, ite_eq_right hab]; linarith
    · have := terminal_turn S.rays S.flat h' pb (by omega) h1 h3 h4 h5
      unfold far'; rw [ite_eq_left rfl, ite_eq_right hab.symm]; linarith
  · obtain ⟨M, hM, L, X, h1, h2, h3⟩ := cost0 S.rays S.flat (fun u hu => S.kk_centre hu) hv g
      (core_all _ (by rw [hc]; exact S.q_private hv) (by rw [hc]; exact k5)) (wt_pos _) hr hs
    refine ⟨M, hM, ?_⟩
    push Not at hv'
    unfold far'; rw [ite_eq_right hv'.1, ite_eq_right hv'.2]
    rw [sumg] at h2 ⊢
    rw [Finset.sum_add_distrib] at h3
    have e : ∑ i, back (kd x (g i).1) = ∑ i, if IsShared 𝔾 (g i).1 then fee x (g i).1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold kd fee; split_ifs <;> rfl
    rw [e] at h3
    unfold ω₀ at *
    linarith

/-- **(4) of 057d after the transfers.** -/
theorem total27 (S : Ten x N) (hab : a ≠ b) (pa : ¬IsShared 𝔾 a) (pb : ¬IsShared 𝔾 b) (qa : qq 𝔾 a = 0) (qb : qq 𝔾 b = 0)
    (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) (h' : TwoTerminals.absCos (x b) (x a) ≤ 1 / 3) (hF : ForcedSet 𝔾 (bases 𝔾) {a, b}) :
    10 ^ 7 ≤ ∑ v ∈ Sh 𝔾, (capV x v + mm 𝔾 v * fee x v) + 187780 * (numPrivate 𝔾 : ℝ) + 510052 + 50640 * ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ)
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 7875 * N := by
  choose M hM hle using price S hab pa pb qa qb h h'
  have h1 := forced_mass_w S.rays S.flat pa pb qa qb hF
  have h2 := reserve_scaled_L (K := 18000) (by norm_num) bound_042c (by norm_num)
    (harmonic_corr S.rays bases_ok) S.rays bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) (rs fun _ _ => false)
    (fun v y => by simp [rs]) M (fun v => (hM v).1) (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  rw [S.card] at h2
  have h2' := sum_dv_le S.rays S.flat
  have e : ∑ v, costS x (ω₀ x) (rs fun _ _ => false) v (M v) =
      ∑ v, 10 ^ 7 * PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x (ω₀ x) v)
      - ∑ v, (∑ p ∈ M v, max 0 (18000 * rw' x p.1 p.2 - rs (fun _ _ => false) v p.1 - rs (fun _ _ => false) v p.2)
        - ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases 𝔾) v y - rs (fun _ _ => false) v y)
        - 18000 * (1 / 6) * (con x (bases 𝔾) v + sh x (bases 𝔾) v - corr x (bases 𝔾) v))
      + (3000 * ∑ v, corr x (bases 𝔾) v - ∑ v, ∑ u ∈ partners 𝔾 v, dv x v u) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold costS cost; ring
  have ef : ∑ v, far' x a b v = mass (Fr 𝔾 (bases 𝔾) x a b) + mass (Fr 𝔾 (bases 𝔾) x b a) := by
    unfold far'
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a, Finset.sum_ite_eq' Finset.univ b]; simp
  rw [Finset.sum_add_distrib, e, ef, split_sh (x := x) fun v => if IsShared 𝔾 v then _ else _] at h3
  have h6 : ∑ v ∈ Sh 𝔾, (if IsShared 𝔾 v then capV x v
      else 187780 + 255026 * (if v = a ∨ v = b then 1 else 0) + 50640 * (mm 𝔾 v : ℝ) + ∑ u ∈ partners 𝔾 v, if IsShared 𝔾 u then fee x u else 0) =
      ∑ v ∈ Sh 𝔾, capV x v := Finset.sum_congr rfl fun v hv => by rw [ite_eq_left (mem_Sh.1 hv)]
  have h7 : ∑ v with ¬IsShared 𝔾 v, (if IsShared 𝔾 v then capV x v
      else 187780 + 255026 * (if v = a ∨ v = b then 1 else 0) + 50640 * (mm 𝔾 v : ℝ) + ∑ u ∈ partners 𝔾 v, if IsShared 𝔾 u then fee x u else 0) =
      187780 * (numPrivate 𝔾 : ℝ) + 510052 + 50640 * ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * fee x u := by
    rw [Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.mem_filter.1 hv).2, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, swap_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have t2 : ∑ v with ¬IsShared 𝔾 v, (if v = a ∨ v = b then (1:ℝ) else 0) = 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
      have : (Finset.univ.filter fun v => ¬IsShared 𝔾 v ∧ (v = a ∨ v = b)) = {a, b} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      rw [this, Finset.card_pair hab]; norm_num
    rw [t2, Finset.sum_const, nsmul_eq_mul]
    unfold numPrivate; ring
  have h8 : ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * fee x u = ∑ u ∈ Sh 𝔾, (mm 𝔾 u : ℝ) * fee x u :=
    Finset.sum_congr rfl fun u hu => by rw [S.q_centre (mem_Sh.1 hu)]; simp
  rw [h6, h7, h8] at h3
  rw [Finset.sum_add_distrib]
  linear_combination h1 + h2 + h3 + h2'

end VirtualContact
