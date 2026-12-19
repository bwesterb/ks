import TenBases.Counting

/-! The colouring rule, the covering of all directions by failure events, and the union
bound: `μ(ℝ³) ≤ T Z + (E' + S2) Q`. -/

open MeasureTheory
open scoped InnerProductSpace ENNReal Classical

namespace TenBases

variable {S : Finset E}

/-- `x_v(u) ‖u‖² = ⟪u, v/‖v‖⟫²`. -/
noncomputable def xval (v u : E) : ℝ := ⟪u, ‖v‖⁻¹ • v⟫_ℝ ^ 2

/-- The base-mates of `v`. -/
noncomputable def mates (S : Finset E) (v : E) : Finset E :=
  ({b ∈ bases S | v ∈ b}).biUnion (fun b => b.erase v)

lemma card_mates_le (v : E) : (mates S v).card ≤ 2 * k S v := by
  unfold mates k
  refine Finset.card_biUnion_le.trans ?_
  rw [Finset.sum_congr rfl (g := fun _ => 2)]
  · simp [mul_comm]
  · intro b hb
    obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hb
    rw [Finset.card_erase_of_mem hv, (mem_bases.mp hb).2.1]

lemma mem_mates {v w : E} : w ∈ mates S v ↔ ∃ b ∈ bases S, v ∈ b ∧ w ∈ b ∧ w ≠ v := by
  simp only [mates, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨b, ⟨hb, hv⟩, hne, hw⟩; exact ⟨b, hb, hv, hw, hne⟩
  · rintro ⟨b, hb, hv, hw, hne⟩; exact ⟨b, ⟨hb, hv⟩, hne, hw⟩

/-- The rule: for every direction `u` one of the three kinds of failure event occurs. -/
lemma covering (hKS : IsKS S) (t : ℝ) (u : E) :
    (∃ b ∈ bases S, ∀ v ∈ b, xval v u ≤ t * ‖u‖ ^ 2) ∨
    (∃ p ∈ E'set S, ∀ v ∈ p, t * ‖u‖ ^ 2 < xval v u) ∨
    (∃ v ∈ S, 2 ≤ k S v ∧ ∃ w ∈ mates S v, t * ‖u‖ ^ 2 < xval v u ∧ xval v u ≤ xval w u) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hZ, hX, hSv⟩ := hcon
  apply hKS.2
  -- tie-break by an injective index
  let idx : E → ℕ := fun v => if h : v ∈ S then (S.equivFin ⟨v, h⟩ : ℕ) else 0
  have idx_inj : ∀ v ∈ S, ∀ w ∈ S, idx v = idx w → v = w := by
    intro v hv w hw h
    simp only [idx, hv, hw, ↓reduceDIte] at h
    have := S.equivFin.injective (Fin.ext h)
    exact congrArg Subtype.val this
  let key : E → ℝ ×ₗ ℕ := fun v => toLex (xval v u, idx v)
  have key_le : ∀ v w, key v ≤ key w → xval v u ≤ xval w u := by
    intro v w h
    rcases (Prod.Lex.toLex_le_toLex.mp h) with h | h
    · exact h.le
    · exact h.1.le
  -- colour 1: in a base, above the threshold, and strictly the largest among its mates
  let f : E → Bool := fun v => decide (v ∈ (bases S).biUnion id ∧ t * ‖u‖ ^ 2 < xval v u ∧
    ∀ w ∈ mates S v, key w < key v)
  refine ⟨f, ?_, ?_⟩
  · rintro v hv w hw ho ⟨hfv, hfw⟩
    simp only [f, decide_eq_true_eq] at hfv hfw
    have hvw : v ≠ w := by
      rintro rfl
      exact hKS.1 v hv (inner_self_eq_zero.mp ho)
    by_cases hb : ∃ b ∈ bases S, v ∈ b ∧ w ∈ b
    · obtain ⟨b, hb, hvb, hwb⟩ := hb
      have h1 := hfv.2.2 w (mem_mates.mpr ⟨b, hb, hvb, hwb, hvw.symm⟩)
      have h2 := hfw.2.2 v (mem_mates.mpr ⟨b, hb, hwb, hvb, hvw⟩)
      exact lt_asymm h1 h2
    · push Not at hb
      have hp : ({v, w} : Finset E) ∈ E'set S := by
        simp only [E'set, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, Finset.card_pair hvw⟩, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hfv.1
          · exact hfw.1
        · intro a ha c hc hac
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
          rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
          · exact absurd rfl hac
          · exact ho
          · rw [real_inner_comm]; exact ho
          · exact absurd rfl hac
        · intro b hb' hsub
          exact hb b hb' (hsub (by simp)) (hsub (by simp))
      obtain ⟨z, hz, hzle⟩ := hX _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact absurd hfv.2.1 (not_lt.mpr hzle)
      · exact absurd hfw.2.1 (not_lt.mpr hzle)
  · intro b hb
    by_contra hno
    obtain ⟨hbS, hb3, hbo⟩ := mem_bases.mp hb
    have hne : b.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hwb, hwmax⟩ := Finset.exists_max_image b key hne
    have hwR : w ∈ (bases S).biUnion id := mem_biUnion_bases.mpr ⟨b, hb, hwb⟩
    by_cases hbig : t * ‖u‖ ^ 2 < xval w u
    · have : ∃ w' ∈ mates S w, ¬key w' < key w := by
        by_contra h
        push Not at h
        exact hno ⟨w, hwb, decide_eq_true ⟨hwR, hbig, h⟩⟩
      obtain ⟨w', hw', hkey⟩ := this
      obtain ⟨b', hb', hwb', hw'b', hne'⟩ := mem_mates.mp hw'
      have hkey' : key w ≤ key w' := not_lt.mp hkey
      have hw'nb : w' ∉ b := by
        intro hin
        have heq : key w' = key w := le_antisymm (hwmax w' hin) hkey'
        have h2 : idx w' = idx w := congrArg (fun p => (ofLex p).2) heq
        exact hne' (idx_inj w' (hbS hin) w (hbS hwb) h2)
      have hbb' : b ≠ b' := by
        rintro rfl
        exact hw'nb hw'b'
      have hk : 2 ≤ k S w := by
        unfold k
        have hsub : ({b, b'} : Finset (Finset E)) ⊆ {c ∈ bases S | w ∈ c} := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hb, hwb⟩
          · exact Finset.mem_filter.mpr ⟨hb', hwb'⟩
        calc 2 = ({b, b'} : Finset (Finset E)).card := (Finset.card_pair hbb').symm
          _ ≤ _ := Finset.card_le_card hsub
      exact absurd (key_le _ _ hkey') (not_le.mpr (hSv w (hbS hwb) hk w' hw' hbig))
    · obtain ⟨v, hv, hvt⟩ := hZ b hb
      exact hbig (lt_of_lt_of_le hvt (key_le _ _ (hwmax v hv)))

lemma unit_normalize {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv

lemma orth_normalize {v w : E} (h : ⟪v, w⟫_ℝ = 0) : ⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫_ℝ = 0 := by
  simp [inner_smul_left, inner_smul_right, h]

/-- The inequality, in the form used below. -/
theorem inequality' (μ : Measure E) (t : ℝ) (Z Q : ℝ≥0∞) (hμ : MeasureHyp μ t Z Q)
    (hKS : IsKS S) :
    μ Set.univ ≤ (bases S).card * Z + (E' S + S2 S : ℕ) * Q := by
  obtain ⟨hZ, hQ, hH⟩ := hμ
  have h0 := hKS.1
  let Zev : Finset E → Set E := fun b => {u | ∀ v ∈ b, xval v u ≤ t * ‖u‖ ^ 2}
  let Xev : Finset E → Set E := fun p => {u | ∀ v ∈ p, t * ‖u‖ ^ 2 < xval v u}
  let Sev : E → E → Set E := fun v w => {u | t * ‖u‖ ^ 2 < xval v u ∧ xval v u ≤ xval w u}
  have hcov : Set.univ ⊆ ((⋃ b ∈ bases S, Zev b) ∪ (⋃ p ∈ E'set S, Xev p)) ∪
      (⋃ v ∈ {v ∈ S | 2 ≤ k S v}, ⋃ w ∈ mates S v, Sev v w) := by
    intro u _
    rcases covering hKS t u with ⟨b, hb, h⟩ | ⟨p, hp, h⟩ | ⟨v, hv, hk, w, hw, h⟩
    · exact Or.inl (Or.inl (Set.mem_biUnion hb h))
    · exact Or.inl (Or.inr (Set.mem_biUnion hp h))
    · refine Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hv, hk⟩)) ?_)
      exact Set.mem_biUnion hw h
  have hZb : ∀ b ∈ bases S, μ (Zev b) ≤ Z := by
    intro b hb
    obtain ⟨hbS, hb3, hbo⟩ := mem_bases.mp hb
    obtain ⟨a, b', c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hb3
    have ha : a ∈ ({a, b', c} : Finset E) := by simp
    have hb'' : b' ∈ ({a, b', c} : Finset E) := by simp
    have hc : c ∈ ({a, b', c} : Finset E) := by simp
    refine le_trans (measure_mono ?_) (hZ (‖a‖⁻¹ • a) (‖b'‖⁻¹ • b') (‖c‖⁻¹ • c)
      (unit_normalize (h0 a (hbS ha))) (unit_normalize (h0 b' (hbS hb'')))
      (unit_normalize (h0 c (hbS hc))) (orth_normalize (hbo a ha b' hb'' hab))
      (orth_normalize (hbo a ha c hc hac)) (orth_normalize (hbo b' hb'' c hc hbc)))
    intro u hu
    exact ⟨hu a ha, hu b' hb'', hu c hc⟩
  have hXp : ∀ p ∈ E'set S, μ (Xev p) ≤ Q := by
    intro p hp
    obtain ⟨a, c, hac, rfl, haR, hcR, ho, -⟩ := E'set_spec hp
    obtain ⟨A, hA, haA⟩ := mem_biUnion_bases.mp haR
    obtain ⟨C, hC, hcC⟩ := mem_biUnion_bases.mp hcR
    refine le_trans (measure_mono ?_) (hQ (‖a‖⁻¹ • a) (‖c‖⁻¹ • c)
      (unit_normalize (h0 a (subset_of_mem_bases hA haA)))
      (unit_normalize (h0 c (subset_of_mem_bases hC hcC))) (orth_normalize ho))
    intro u hu
    exact ⟨hu a (by simp), hu c (by simp)⟩
  have hSvw : ∀ v, ∀ w ∈ mates S v, μ (Sev v w) ≤ Q / 2 := by
    intro v w hw
    obtain ⟨b, hb, hvb, hwb, hne⟩ := mem_mates.mp hw
    obtain ⟨hbS, hb3, hbo⟩ := mem_bases.mp hb
    have := hH (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) (unit_normalize (h0 v (hbS hvb)))
      (unit_normalize (h0 w (hbS hwb))) (orth_normalize (hbo v hvb w hwb hne.symm))
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    exact this
  have hSsum : ∀ v, ∑ w ∈ mates S v, μ (Sev v w) ≤ (k S v : ℝ≥0∞) * Q := by
    intro v
    calc ∑ w ∈ mates S v, μ (Sev v w) ≤ (mates S v).card • (Q / 2) :=
          Finset.sum_le_card_nsmul _ _ _ (hSvw v)
      _ ≤ (2 * k S v) • (Q / 2) := by gcongr; exact card_mates_le v
      _ = (k S v : ℝ≥0∞) * Q := by
          rw [nsmul_eq_mul]
          push_cast
          rw [mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  calc μ Set.univ ≤ μ (((⋃ b ∈ bases S, Zev b) ∪ (⋃ p ∈ E'set S, Xev p)) ∪
        (⋃ v ∈ {v ∈ S | 2 ≤ k S v}, ⋃ w ∈ mates S v, Sev v w)) := measure_mono hcov
    _ ≤ (μ (⋃ b ∈ bases S, Zev b) + μ (⋃ p ∈ E'set S, Xev p)) +
        μ (⋃ v ∈ {v ∈ S | 2 ≤ k S v}, ⋃ w ∈ mates S v, Sev v w) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ (∑ b ∈ bases S, μ (Zev b) + ∑ p ∈ E'set S, μ (Xev p)) +
        ∑ v ∈ {v ∈ S | 2 ≤ k S v}, ∑ w ∈ mates S v, μ (Sev v w) := by
        gcongr
        · exact measure_biUnion_finset_le _ _
        · exact measure_biUnion_finset_le _ _
        · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
          exact measure_biUnion_finset_le _ _
    _ ≤ ((bases S).card • Z + (E'set S).card • Q) +
        ∑ v ∈ {v ∈ S | 2 ≤ k S v}, (k S v : ℝ≥0∞) * Q := by
        gcongr
        · exact Finset.sum_le_card_nsmul _ _ _ hZb
        · exact Finset.sum_le_card_nsmul _ _ _ hXp
        · exact hSsum _
    _ = (bases S).card * Z + (E' S + S2 S : ℕ) * Q := by
        rw [← Finset.sum_mul, nsmul_eq_mul, nsmul_eq_mul, ← E'_eq, S2]
        push_cast
        ring

end TenBases
