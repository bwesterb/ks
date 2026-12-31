import BlockedCandidates.Plain
import BlockedCandidates.Delete
import BlockedCandidates.First
import BlockedCandidates.Rebate
import BlockedCandidates.Runok29
import BlockedCandidates.Runok30

/-!
# The theorem at 29 and at 30 rays, from the numerical hypotheses
-/

open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (ex cm priv OfType cen pOne surplus RayCritical mem_priv)
open ElevenThrough28 (deg dec gr lv6 lv7)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

lemma Lab.excluded_fullS (hS : SavingsTable) (hB : PairedMarks 131713) {J : ℕ → ℝ} (hJ : ThreeWinners J) (hj : ∀ k ≤ 3, J k ≤ 490000 + 60000 * k)
    (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (hcr : RayCritical G T)
    (L : Lab T es B ct) {skip : ℕ → ℕ → Bool} {n E : ℕ} (h : chkS skip full n E es = true) (hn : (T.biUnion id).card = n) (hE : numExtra G T = E) :
    skip (∑ v with Shared T v, ex G T v) (surplus G T) = true := by
  obtain ⟨a, b, hab⟩ := types hF
  have hL := linear_of_embedding hx hT
  have hpos : ∀ v ∈ priv T, 1 ≤ ex G T v := fun v hv => ReflectedRepairs.private_pos unc hcr (mem_priv.1 hv)
  have hc : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v := fun v hv h1 => active_le hT unc hcr (hab v hv).1 (hab v hv).2 h1
  have sv : ∀ c, ((List.range 12).map fun i => sve full es c i (ones G T (B i))).sum = ∑ t ∈ T, saving c G T t := fun c => by
    rw [L.sum_bases]
    exact congrArg _ (List.map_congr_left fun i hi => (L.saving_eq hT hL hF c (List.mem_range.1 hi)).symm)
  refine L.excludedS hx hT hF unc hcr h hn hE hab ?_ ?_ fun _ h0 ⟨t, ht, _, h3⟩ => ?_
  · rw [sv]; exact first_of hS x G T hx hT hF unc a b hab hpos hc
  · rw [sv]; exact second_of hS hB (r := 57000) (by norm_num) x G T hx hT hF unc a b hab hpos hc
  · have full : (t.filter fun v => (through T v).card = 1 ∧ ex G T v = 1) = t :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [(hT t ht).card_eq]; exact h3.ge)
    have q : ∀ v ∈ t, (through T v).card = 1 ∧ ex G T v = 1 := fun v hv => by rw [← full] at hv; exact (Finset.mem_filter.1 hv).2
    refine deleted hJ (c := 490000) (fun k hk => by have := hj k hk; push_cast; linarith) hx hT hF unc ht (fun v hv => (priv_of (q v hv).1).2) (fun v hv => (q v hv).2) (fun v hv => ?_) hab
    have := Finset.sum_eq_zero_iff.1 h0 v hv
    omega

lemma Lab.excluded_full (hS : SavingsTable) (hB : PairedMarks 131713) {J : ℕ → ℝ} (hJ : ThreeWinners J) (hj : ∀ k ≤ 3, J k ≤ 490000 + 60000 * k)
    (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (hcr : RayCritical G T)
    (L : Lab T es B ct) {n E : ℕ} (h : chk full n E es = true) (hn : (T.biUnion id).card = n) (hE : numExtra G T = E) : False :=
  Bool.false_ne_true (L.excluded_fullS hS hB hJ hj hx hT hF unc hcr h hn hE)

lemma j_text : ∀ k ≤ 3, jText k ≤ 490000 + 60000 * k := fun k hk => by interval_cases k <;> norm_num [jText]

/-- **The theorem, 29 rays.** -/
theorem twenty_nine_of (hS : SavingsTable) (hB : PairedMarks 131713) {J : ℕ → ℝ} (hJ : ThreeWinners J) (hj : ∀ k ≤ 3, J k ≤ 490000 + 60000 * k) : TwentyNine := by
  intro V _ x G T hx hT hF unc hcr h12 h29
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have := (the_table_critical x G T hx hT hF unc hcr).1 h29 h12
  by_cases e : numExtra G T = 24
  · refine Or.inr ⟨e, ?_⟩
    obtain ⟨B0, h0, hl⟩ := no_loose hx hT hF unc hcr h12 (Or.inl ⟨h29, e⟩)
    obtain ⟨i, hi, B, ct, L⟩ := exists_lab hx hT hF h12 h0 hl ElevenThrough28.comp7 ElevenThrough28.codes7 (by omega)
    rcases mem_of_or (ok29_all i hi) with h | h
    · exact (L.excluded_full hS hB hJ hj hx hT hF unc hcr h h29 e).elim
    · exact five_ring hi L h
  · left; omega

theorem twenty_nine (hS : SavingsTable) (hB : PairedMarks 131713) (hJ : ThreeWinners jText) : TwentyNine := twenty_nine_of hS hB hJ j_text

/-- **The theorem, 30 rays**, with the ring of six bases as a third exception. -/
theorem thirty_six (hS : SavingsTable) (hB : PairedMarks 131713) (hJ : ThreeWinners jText) : ThirtySix := by
  intro V _ x G T hx hT hF unc hcr h12 h30
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have hL := linear_of_embedding hx hT
  have := (the_table_critical x G T hx hT hF unc hcr).2.2.2.1 h30 h12
  by_cases e : numExtra G T = 26
  · refine Or.inr ⟨e, ?_⟩
    obtain ⟨B0, h0, hl⟩ := no_loose hx hT hF unc hcr h12 (Or.inr ⟨h30, e⟩)
    obtain ⟨i, hi, B, ct, L⟩ := exists_lab hx hT hF h12 h0 hl ElevenThrough28.comp6 ElevenThrough28.codes6 (by omega)
    rcases mem_of_or (ok30_all i hi) with h | h
    · exact (L.excluded_full hS hB hJ j_text hx hT hF unc hcr h h30 e).elim
    · rw [L.codes_eq hL hF]; simp only [ex30, List.mem_cons, List.not_mem_nil, or_false] at h; tauto
  · left; omega

end BlockedCandidates
