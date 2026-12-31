import TwentyFiveExtra.Checks
import BlockedCandidates.Full

/-!
# The rows that are left, and all right angles

`or_row`, `or_row_free`: at `E = 24` only the rows of `Statement.lean` are left, with inequality (5) of 056r and without it.  `all_right`: the bases contain 36 more right angles.
-/

open scoped InnerProductSpace

namespace TwentyFiveExtra

open Classical TriangleRules SinksCandidates BlockedCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (ex cm priv OfType surplus RayCritical mem_priv)
open ElevenThrough28 (deg dec gr lv6 lv7)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

lemma excluded_free (hS : SavingsTable) (hB : PairedMarks 131713) (S : System x G T)
    (L : Lab T es B ct) {skip : ℕ → ℕ → Bool} {n E : ℕ} (h : chkS skip noFive n E es = true) (hn : (T.biUnion id).card = n) (hE : numExtra G T = E) :
    skip (∑ v with Shared T v, ex G T v) (surplus G T) = true := by
  obtain ⟨hx, hT, hF, unc, hcr, -, -⟩ := S
  obtain ⟨a, b, hab⟩ := types hF
  have hL := linear_of_embedding hx hT
  have hpos : ∀ v ∈ priv T, 1 ≤ ex G T v := fun v hv => ReflectedRepairs.private_pos unc hcr (mem_priv.1 hv)
  have hc : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v := fun v hv h1 => active_le hT unc hcr (hab v hv).1 (hab v hv).2 h1
  have sv : ∀ c, ((List.range 12).map fun i => sve noFive es c i (ones G T (B i))).sum = ∑ t ∈ T, saving c G T t := fun c => by
    rw [L.sum_bases]
    exact congrArg _ (List.map_congr_left fun i hi => (L.saving_eq hT hL hF c (List.mem_range.1 hi)).symm)
  refine L.excludedS hx hT hF unc hcr h hn hE hab ?_ ?_ fun f => absurd f (by decide)
  · rw [sv]; exact first_of hS x G T hx hT hF unc a b hab hpos hc
  · rw [sv]; exact second_of hS hB (r := 57000) (by norm_num) x G T hx hT hF unc a b hab hpos hc

/-- At 24 extra right angles one of the 50 graphs. -/
lemma graph_of (S : System x G T) (e : numExtra G T = 24) : ∃ i < 50, ∃ B ct, Lab T (dec 7 (gr lv7 i)) B ct := by
  obtain ⟨hx, hT, hF, unc, hcr, h12, h29⟩ := S
  obtain ⟨n1, n2⟩ := cover_count hT hF
  obtain ⟨B0, h0, hl⟩ := no_loose hx hT hF unc hcr h12 (Or.inl ⟨h29, e⟩)
  obtain ⟨i, hi, B, ct, L⟩ := exists_lab hx hT hF h12 h0 hl ElevenThrough28.comp7 ElevenThrough28.codes7 (by omega)
  exact ⟨i, hi, B, ct, L⟩

lemma ge_24 (S : System x G T) : 24 ≤ numExtra G T := (the_table_critical x G T S.emb S.tri S.flat S.unc S.crit).1 S.rays S.twelve

theorem or_row (hS : SavingsTable) (hB : PairedMarks 131713) {J : ℕ → ℝ} (hJ : ThreeWinners J) (hj : ∀ k ≤ 3, J k ≤ 490000 + 60000 * k) : TwentyFiveOrRow := by
  intro V _ x G T S
  have g := ge_24 S
  by_cases e : numExtra G T = 24
  swap
  · left; omega
  refine Or.inr ⟨e, ?_⟩
  obtain ⟨i, hi, B, ct, L⟩ := graph_of S e
  have hL := linear_of_embedding S.emb S.tri
  have ce := L.codes_eq hL S.flat
  rcases mem_of_or (ok29_all i hi) with h | h
  · exact (L.excluded_full hS hB hJ hj S.emb S.tri S.flat S.unc S.crit h S.rays e).elim
  · have F := five_ring hi L h
    rcases ex29_index i hi (by simpa using h) with rfl | rfl
    · have := L.excluded_fullS hS hB hJ hj S.emb S.tri S.flat S.unc S.crit line1 S.rays e
      exact ⟨F, Or.inl ⟨ce.trans codes1, by simpa [ends] using this⟩⟩
    · have := L.excluded_fullS hS hB hJ hj S.emb S.tri S.flat S.unc S.crit line2 S.rays e
      exact ⟨F, Or.inr ⟨ce.trans codes2, by simpa [ends] using this⟩⟩

theorem or_row_free (hS : SavingsTable) (hB : PairedMarks 131713) : Unconditional := by
  intro V _ x G T S
  have g := ge_24 S
  by_cases e : numExtra G T = 24
  swap
  · left; omega
  refine Or.inr ⟨e, ?_⟩
  obtain ⟨i, hi, B, ct, L⟩ := graph_of S e
  have hL := linear_of_embedding S.emb S.tri
  have ce := L.codes_eq hL S.flat
  have h := excluded_free hS hB S L (okA_all i hi) S.rays e
  by_cases i0 : i = 0
  · subst i0
    have F := five_ring hi L (by rw [codes1]; decide)
    exact Or.inl ⟨F, Or.inl ⟨ce.trans codes1, by simpa [ends, sk] using h⟩⟩
  by_cases i9 : i = 9
  · subst i9
    have F := five_ring hi L (by rw [codes2]; decide)
    have h' : ends G T ∈ rows2 ++ [(7, 0)] := by simpa [ends, sk] using h
    rcases List.mem_append.1 h' with h' | h'
    · exact Or.inl ⟨F, Or.inr ⟨ce.trans codes2, h'⟩⟩
    · exact Or.inr ⟨by simpa using h', Or.inl ⟨F, ce.trans codes2⟩⟩
  have h' : (i = 1 ∨ i = 8 ∨ i = 13) ∧ ends G T = (7, 0) := by
    simp only [sk, beq_iff_eq, i0, i9, if_false, Bool.and_eq_true, Bool.or_eq_true, or_assoc] at h
    exact ⟨h.1, Prod.ext h.2.1 h.2.2⟩
  refine Or.inr ⟨h'.2, Or.inr ?_⟩
  rcases h'.1 with rfl | rfl | rfl
  · exact Or.inr (Or.inr (ce.trans codes3.1))
  · exact Or.inl (ce.trans codes3.2.1)
  · exact Or.inr (Or.inl (ce.trans codes3.2.2))

/-! ### All right angles -/

/-- The pairs in a base. -/
noncomputable def pairs (t : Finset V) : Finset (Sym2 V) := t.offDiag.image Sym2.mk.uncurry

omit [Fintype V] in
lemma mem_pairs {t : Finset V} {u v : V} : s(u, v) ∈ pairs t ↔ u ∈ t ∧ v ∈ t ∧ u ≠ v := by
  unfold pairs
  simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists, Function.uncurry]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, ab⟩, e⟩
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, ab⟩
    · exact ⟨hb, ha, ab.symm⟩
  · rintro ⟨hu, hv, uv⟩; exact ⟨u, v, ⟨hu, hv, uv⟩, rfl⟩

theorem all_right (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) : numExtra G T + 3 * T.card ≤ numRight G T := by
  have hL := linear_of_embedding hx hT
  have c : (T.biUnion pairs).card = 3 * T.card := by
    rw [Finset.card_biUnion fun s hs t ht st => ?_, Finset.sum_congr rfl (g := fun _ => 3), Finset.sum_const, smul_eq_mul, mul_comm]
    · intro t ht
      unfold pairs; rw [Sym2.card_image_offDiag, (hT t ht).card_eq]; rfl
    · refine Finset.disjoint_left.2 fun e => ?_
      induction e using Sym2.ind with
      | _ u v =>
        intro h1 h2
        obtain ⟨a, b, uv⟩ := mem_pairs.1 h1
        obtain ⟨a', b', -⟩ := mem_pairs.1 h2
        exact st (hL.eq hs ht uv a b a' b')
  have d : Disjoint (extraGraph G T).edgeFinset (T.biUnion pairs) := by
    refine Finset.disjoint_left.2 fun e => ?_
    induction e using Sym2.ind with
    | _ u v =>
      intro h1 h2
      obtain ⟨t, ht, h2⟩ := Finset.mem_biUnion.1 h2
      obtain ⟨a, b, -⟩ := mem_pairs.1 h2
      have h1 : (extraGraph G T).Adj u v := by simpa using h1
      exact h1.1.2 t ht a b
  unfold numExtra numRight
  rw [← c, ← Finset.card_union_of_disjoint d]
  refine Finset.card_le_card fun e => ?_
  induction e using Sym2.ind with
  | _ u v =>
    intro h
    rw [Finset.mem_filter]
    have cov : ∀ {w}, (∃ t ∈ T, w ∈ t) → w ∈ T.biUnion id := fun ⟨t, ht, hw⟩ => Finset.mem_biUnion.2 ⟨t, ht, hw⟩
    rcases Finset.mem_union.1 h with h | h
    · have h : (extraGraph G T).Adj u v := by simpa using h
      refine ⟨by simpa using h.1.1, fun w hw => ?_⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact cov (by simpa [Covered] using h.2.1)
      · exact cov (by simpa [Covered] using h.2.2)
    · obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨a, b, uv⟩ := mem_pairs.1 h
      refine ⟨by simpa using (hT t ht).isClique a b uv, fun w hw => ?_⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact cov ⟨t, ht, a⟩
      · exact cov ⟨t, ht, b⟩

end TwentyFiveExtra
