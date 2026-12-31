import BlockedCandidates.Count
import BlockedCandidates.Ring
import BlockedCandidates.Runpl29
import BlockedCandidates.Runpl30

/-!
# The theorem without hypotheses

`no_loose`: at 12 bases one base has only private rays.  Then the patterns that (2) of 046 and (2) of 046b exclude.
-/

open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open SharedOnce (room)
open ReflectedRepairs (ex cm priv OfType cen pOne surplus RayCritical)
open ElevenThrough28 (deg dec gr lv6 lv7)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- With 12 bases on 29 rays and 24 extra pairs, or on 30 rays and 26, one base has only private rays. -/
theorem no_loose (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (hcr : RayCritical G T) (h12 : T.card = 12)
    (h : ((T.biUnion id).card = 29 ∧ numExtra G T = 24) ∨ ((T.biUnion id).card = 30 ∧ numExtra G T = 26)) : ∃ B0 ∈ T, ∀ v ∈ B0, ¬Shared T v := by
  by_contra hno
  push Not at hno
  have hpos : ∀ v ∈ priv T, 1 ≤ ex G T v := fun v hv => ReflectedRepairs.private_pos unc hcr (ReflectedRepairs.mem_priv.1 hv)
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have m := main_sharper x G T hx hT hF unc
  have pa : pActive G T = (priv T).card := by unfold pActive; rw [Finset.filter_true_of_mem hpos]
  have o8 := eight_of (rays_of hx) (fun t ht => SharedOnce.basesOf hx hT t ht) hF (show numShared T ≤ 13 by omega)
  have rm : room T ≤ 2 * numShared T := by
    unfold room numShared; rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ => by omega
  have deg : ∑ t ∈ T, (sharedIn T t).card = 2 * numShared T := sum_sharedIn hF
  have W : 2 * numPairs T + 3 * T.card ≤ 3 * ∑ t ∈ T, (sharedIn T t).card := by
    unfold numPairs
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨v, hv, sh⟩ := hno t ht
    have p : 0 < (sharedIn T t).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, sh⟩⟩
    have q : (sharedIn T t).card ≤ 3 := by rw [← (hT t ht).card_eq]; exact Finset.card_filter_le _ _
    interval_cases (sharedIn T t).card <;> decide
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, pa] at m <;> omega

lemma mem_of_or {a : Bool} {l : List (List ℕ)} {c : List ℕ} (h : (a || l.contains c) = true) : a = true ∨ c ∈ l := by simpa using h

/-- **Without any hypothesis**: 48 of the 53 patterns at 29 rays, 24 of the 28 at 30 rays. -/
theorem unconditional : Unconditional := by
  intro V _ x G T hx hT hF unc hcr h12
  have tb := the_table_critical x G T hx hT hF unc hcr
  have hL := linear_of_embedding hx hT
  obtain ⟨n1, n2⟩ := cover_count hT hF
  constructor
  · intro h29
    have := tb.1 h29 h12
    by_cases e : numExtra G T = 24
    · refine Or.inr ⟨e, ?_⟩
      obtain ⟨B0, h0, hl⟩ := no_loose hx hT hF unc hcr h12 (Or.inl ⟨h29, e⟩)
      obtain ⟨i, hi, B, ct, L⟩ := exists_lab hx hT hF h12 h0 hl ElevenThrough28.comp7 ElevenThrough28.codes7 (by omega)
      rcases mem_of_or (pl29_all i hi) with h | h
      · exact (L.excluded_plain hx hT hF unc hcr h h29 e).elim
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl (five_ring hi L h)
        · right; rw [L.codes_eq hL hF]; simpa using h
    · left; omega
  · intro h30
    have := tb.2.2.2.1 h30 h12
    by_cases e : numExtra G T = 26
    · refine Or.inr ⟨e, ?_⟩
      obtain ⟨B0, h0, hl⟩ := no_loose hx hT hF unc hcr h12 (Or.inr ⟨h30, e⟩)
      obtain ⟨i, hi, B, ct, L⟩ := exists_lab hx hT hF h12 h0 hl ElevenThrough28.comp6 ElevenThrough28.codes6 (by omega)
      rcases mem_of_or (pl30_all i hi) with h | h
      · exact (L.excluded_plain hx hT hF unc hcr h h30 e).elim
      · rw [L.codes_eq hL hF]; simpa [ex30] using h
    · left; omega

end BlockedCandidates
