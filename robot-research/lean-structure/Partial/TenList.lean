import TenBases.Main
import Partial.Blocked

/-!
# Fewer than ten bases have a colouring, for a list of bases

`TenBases.ten_bases` (library of `lean-ten-bases`) counts **all** bases formed by the rays of the set.
Math-model 012 needs the statement for a **list** of bases: the rays of nine listed bases may form further,
unlisted bases, and then the set has more than nine.  The proof is the same; the lemmas of
`TenBases/Counting.lean` and `TenBases/Core.lean` are repeated here with a list `F` in place of `bases S`.
-/

open MeasureTheory
open scoped InnerProductSpace ENNReal Classical

namespace Partial.TenList

open TenBases (E Orth bases RaysDistinct mem_bases bases_eq_of_two orth_pair_unique mem_base_of_orth
  choose_two_bound xval MeasureHyp unit_normalize orth_normalize)

variable {S : Finset E} {F : Finset (Finset E)}

/-- Nonzero vectors without an assignment that respects all right angles in `S` and has a 1 in every
base of the list `F`. -/
def KSList (S : Finset E) (F : Finset (Finset E)) : Prop :=
  (∀ v ∈ S, v ≠ 0) ∧ ¬∃ f : E → Bool,
    (∀ v ∈ S, ∀ w ∈ S, ⟪v, w⟫_ℝ = 0 → ¬(f v = true ∧ f w = true)) ∧ (∀ b ∈ F, ∃ v ∈ b, f v = true)

noncomputable def k (F : Finset (Finset E)) (v : E) : ℕ := {b ∈ F | v ∈ b}.card

noncomputable def E' (F : Finset (Finset E)) : ℕ :=
  {p ∈ (F.biUnion id).powersetCard 2 | Orth p ∧ ∀ b ∈ F, ¬p ⊆ b}.card

noncomputable def S2 (S : Finset E) (F : Finset (Finset E)) : ℕ := ∑ v ∈ S with 2 ≤ k F v, k F v

variable [hF : Fact (F ⊆ bases S)]

/-- Counting incidences: `∑ k_v = 3T`. -/
lemma sum_k : ∑ v ∈ S, k F v = 3 * F.card := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := F)
    (fun v b => v ∈ b)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
  unfold k
  rw [this, Finset.sum_congr rfl (g := fun _ => 3)]
  · simp [mul_comm]
  · intro b hb
    obtain ⟨hbS, hb3, _⟩ := mem_bases.mp (hF.out hb)
    have : {x ∈ S | x ∈ b} = b := by
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h => hbS h
    rw [this, hb3]

lemma card_k_two : 2 * {v ∈ S | k F v = 2}.card ≤ 3 * F.card := by
  rw [← sum_k (S := S)]
  calc 2 * {v ∈ S | k F v = 2}.card = ∑ v ∈ {v ∈ S | k F v = 2}, k F v := by
        rw [Finset.sum_congr rfl (g := fun _ => 2)]
        · simp [mul_comm]
        · intro v hv; exact (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ S, k F v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

omit hF in
lemma S2_le : S2 S F ≤ ∑ v ∈ S, (k F v).choose 2 + {v ∈ S | k F v = 2}.card := by
  unfold S2
  rw [Finset.sum_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => choose_two_bound _

/-- The set counted by `E'`. -/
noncomputable def E'set (F : Finset (Finset E)) : Finset (Finset E) :=
  {p ∈ (F.biUnion id).powersetCard 2 | Orth p ∧ ∀ b ∈ F, ¬p ⊆ b}

lemma E'_eq : E' F = (E'set F).card := rfl

lemma mem_biUnion_bases {v : E} : v ∈ F.biUnion id ↔ ∃ b ∈ F, v ∈ b := by
  simp

lemma E'set_spec {p : Finset E} (hp : p ∈ E'set F) :
    ∃ a c, a ≠ c ∧ p = {a, c} ∧ a ∈ F.biUnion id ∧ c ∈ F.biUnion id ∧
      ⟪a, c⟫_ℝ = 0 ∧ ∀ b ∈ F, ¬(a ∈ b ∧ c ∈ b) := by
  simp only [E'set, Finset.mem_filter, Finset.mem_powersetCard] at hp
  obtain ⟨⟨hsub, hcard⟩, ho, hnb⟩ := hp
  obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp hcard
  refine ⟨a, c, hac, rfl, hsub (by simp), hsub (by simp), ho a (by simp) c (by simp) hac, ?_⟩
  rintro b hb ⟨h1, h2⟩
  apply hnb b hb
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

lemma subset_of_mem_bases {b : Finset E} (hb : b ∈ F) : b ⊆ S := (mem_bases.mp (hF.out hb)).1

/-- Preliminary 3: bases through the two ends of an orthogonal pair outside the bases are
disjoint. -/
lemma disjoint_of_pair (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) {a c : E}
    (ho : ⟪a, c⟫_ℝ = 0) (hnb : ∀ b ∈ F, ¬(a ∈ b ∧ c ∈ b)) {A C : Finset E}
    (hA : A ∈ F) (hC : C ∈ F) (ha : a ∈ A) (hc : c ∈ C) : Disjoint A C := by
  rw [Finset.disjoint_left]
  intro w hwA hwC
  by_cases h1 : w = a
  · exact hnb C hC ⟨h1 ▸ hwC, hc⟩
  by_cases h2 : w = c
  · exact hnb A hA ⟨ha, h2 ▸ hwA⟩
  have hca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho
  have hcw : ⟪c, w⟫_ℝ = 0 := (mem_bases.mp (hF.out hC)).2.2 c hc w hwC (Ne.symm h2)
  exact hnb A hA ⟨ha, mem_base_of_orth h0 hR (hF.out hA) ha hwA (Ne.symm h1)
    (subset_of_mem_bases (S := S) (F := F) hC hc) hca hcw⟩

/-- A chosen base through `v`. -/
noncomputable def β (F : Finset (Finset E)) (v : E) : Finset E :=
  if h : ∃ b ∈ F, v ∈ b then h.choose else ∅

lemma β_spec {v : E} (h : v ∈ F.biUnion id) : β F v ∈ F ∧ v ∈ β F v := by
  have h' : ∃ b ∈ F, v ∈ b := mem_biUnion_bases.mp h
  unfold β
  rw [dite_eq_left h']
  exact h'.choose_spec

lemma image_β (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) {p : Finset E} (hp : p ∈ E'set F) :
    ∃ a c A C, p = {a, c} ∧ p.image (β F) = {A, C} ∧ A ∈ F ∧ C ∈ F ∧
      a ∈ A ∧ c ∈ C ∧ Disjoint A C ∧ A ≠ C ∧ ⟪a, c⟫_ℝ = 0 := by
  obtain ⟨a, c, hac, rfl, haR, hcR, ho, hnb⟩ := E'set_spec hp
  obtain ⟨hA, ha⟩ := β_spec haR
  obtain ⟨hC, hc⟩ := β_spec hcR
  have hd := disjoint_of_pair h0 hR ho hnb hA hC ha hc
  refine ⟨a, c, β F a, β F c, rfl, by simp [Finset.image_insert], hA, hC, ha, hc, hd, ?_, ho⟩
  intro h
  exact Finset.disjoint_left.mp hd ha (h ▸ ha)

/-- Preliminary 5: `E' + ∑ C(k_v, 2) ≤ C(T, 2)`. -/
lemma pairs_count (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) :
    E' F + ∑ v ∈ S, (k F v).choose 2 ≤ (F.card).choose 2 := by
  let M : E → Finset (Finset (Finset E)) := fun v => ({b ∈ F | v ∈ b}).powersetCard 2
  let D : Finset (Finset (Finset E)) := (E'set F).image (fun p => p.image (β F))
  have hDcard : D.card = E' F := by
    rw [E'_eq]
    apply Finset.card_image_of_injOn
    intro p hp p' hp' heq
    simp only at heq
    obtain ⟨a, c, A, C, rfl, hi, hA, hC, ha, hc, hd, hne, ho⟩ := image_β h0 hR hp
    obtain ⟨a', c', A', C', rfl, hi', hA', hC', ha', hc', hd', hne', ho'⟩ := image_β h0 hR hp'
    rw [hi, hi'] at heq
    have hA1 : A ∈ ({A', C'} : Finset (Finset E)) := heq ▸ (by simp)
    have hC1 : C ∈ ({A', C'} : Finset (Finset E)) := heq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA1 hC1
    rcases hA1 with rfl | rfl
    · rcases hC1 with rfl | rfl
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := orth_pair_unique h0 hR (hF.out hA) (hF.out hC) hd ha ha' hc hc' ho ho'
        rfl
    · rcases hC1 with rfl | rfl
      · have ho'' : ⟪c', a'⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho'
        obtain ⟨rfl, rfl⟩ := orth_pair_unique h0 hR (hF.out hA) (hF.out hC) hd ha hc' hc ha' ho ho''
        exact Finset.pair_comm _ _
      · exact absurd rfl hne
  have hMcard : ∀ v, (M v).card = (k F v).choose 2 := fun v => by
    simp [M, k, Finset.card_powersetCard]
  have hMdisj : (S : Set E).PairwiseDisjoint M := by
    intro v hv v' hv' hvv'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP hP'
    simp only [M, Finset.mem_powersetCard] at hP hP'
    obtain ⟨A, C, hAC, rfl⟩ := Finset.card_eq_two.mp hP.2
    have hA := Finset.mem_filter.mp (hP.1 (by simp : A ∈ ({A, C} : Finset (Finset E))))
    have hC := Finset.mem_filter.mp (hP.1 (by simp : C ∈ ({A, C} : Finset (Finset E))))
    have hA' := Finset.mem_filter.mp (hP'.1 (by simp : A ∈ ({A, C} : Finset (Finset E))))
    have hC' := Finset.mem_filter.mp (hP'.1 (by simp : C ∈ ({A, C} : Finset (Finset E))))
    exact hAC (bases_eq_of_two h0 hR (hF.out hA.1) (hF.out hC.1) hA.2 hA'.2 hC.2 hC'.2 hvv')
  have hDM : Disjoint D (S.biUnion M) := by
    rw [Finset.disjoint_left]
    intro P hP hP'
    simp only [D, Finset.mem_image] at hP
    obtain ⟨p, hp, rfl⟩ := hP
    obtain ⟨a, c, A, C, rfl, hi, hA, hC, ha, hc, hd, hne, ho⟩ := image_β h0 hR hp
    rw [hi] at hP'
    simp only [Finset.mem_biUnion, M, Finset.mem_powersetCard] at hP'
    obtain ⟨v, hv, hsub, -⟩ := hP'
    have hA' := Finset.mem_filter.mp (hsub (by simp : A ∈ ({A, C} : Finset (Finset E))))
    have hC' := Finset.mem_filter.mp (hsub (by simp : C ∈ ({A, C} : Finset (Finset E))))
    exact Finset.disjoint_left.mp hd hA'.2 hC'.2
  have hsub : D ∪ S.biUnion M ⊆ F.powersetCard 2 := by
    intro P hP
    rw [Finset.mem_union] at hP
    rcases hP with hP | hP
    · simp only [D, Finset.mem_image] at hP
      obtain ⟨p, hp, rfl⟩ := hP
      obtain ⟨a, c, A, C, rfl, hi, hA, hC, ha, hc, hd, hne, ho⟩ := image_β h0 hR hp
      rw [hi, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hne⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp only [Finset.mem_biUnion, M] at hP
      obtain ⟨v, -, hP⟩ := hP
      exact Finset.powersetCard_mono (Finset.filter_subset _ _) hP
  calc E' F + ∑ v ∈ S, (k F v).choose 2 = D.card + (S.biUnion M).card := by
        rw [hDcard, Finset.card_biUnion hMdisj]
        simp [hMcard]
    _ = (D ∪ S.biUnion M).card := (Finset.card_union_of_disjoint hDM).symm
    _ ≤ (F.powersetCard 2).card := Finset.card_le_card hsub
    _ = _ := by rw [Finset.card_powersetCard]

/-- The counting bound. -/
theorem counting' (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) :
    E' F + S2 S F ≤ (F.card).choose 2 + 3 * F.card / 2 := by
  have h1 := pairs_count (F := F) h0 hR
  have h2 := S2_le (S := S) (F := F)
  have h3 := card_k_two (S := S) (F := F)
  have h4 : {v ∈ S | k F v = 2}.card ≤ 3 * F.card / 2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
    omega
  omega

/-- The base-mates of `v`. -/
noncomputable def mates (F : Finset (Finset E)) (v : E) : Finset E :=
  ({b ∈ F | v ∈ b}).biUnion (fun b => b.erase v)

omit hF in
lemma card_mates_le (hF : F ⊆ bases S) (v : E) : (mates F v).card ≤ 2 * k F v := by
  unfold mates k
  refine Finset.card_biUnion_le.trans ?_
  rw [Finset.sum_congr rfl (g := fun _ => 2)]
  · simp [mul_comm]
  · intro b hb
    obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hb
    rw [Finset.card_erase_of_mem hv, (mem_bases.mp (hF hb)).2.1]

lemma mem_mates {v w : E} : w ∈ mates F v ↔ ∃ b ∈ F, v ∈ b ∧ w ∈ b ∧ w ≠ v := by
  simp only [mates, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨b, ⟨hb, hv⟩, hne, hw⟩; exact ⟨b, hb, hv, hw, hne⟩
  · rintro ⟨b, hb, hv, hw, hne⟩; exact ⟨b, ⟨hb, hv⟩, hne, hw⟩

/-- The rule: for every direction `u` one of the three kinds of failure event occurs. -/
lemma covering (hKS : KSList S F) (t : ℝ) (u : E) :
    (∃ b ∈ F, ∀ v ∈ b, xval v u ≤ t * ‖u‖ ^ 2) ∨
    (∃ p ∈ E'set F, ∀ v ∈ p, t * ‖u‖ ^ 2 < xval v u) ∨
    (∃ v ∈ S, 2 ≤ k F v ∧ ∃ w ∈ mates F v, t * ‖u‖ ^ 2 < xval v u ∧ xval v u ≤ xval w u) := by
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
  let f : E → Bool := fun v => decide (v ∈ F.biUnion id ∧ t * ‖u‖ ^ 2 < xval v u ∧
    ∀ w ∈ mates F v, key w < key v)
  refine ⟨f, ?_, ?_⟩
  · rintro v hv w hw ho ⟨hfv, hfw⟩
    simp only [f, decide_eq_true_eq] at hfv hfw
    have hvw : v ≠ w := by
      rintro rfl
      exact hKS.1 v hv (inner_self_eq_zero.mp ho)
    by_cases hb : ∃ b ∈ F, v ∈ b ∧ w ∈ b
    · obtain ⟨b, hb, hvb, hwb⟩ := hb
      have h1 := hfv.2.2 w (mem_mates.mpr ⟨b, hb, hvb, hwb, hvw.symm⟩)
      have h2 := hfw.2.2 v (mem_mates.mpr ⟨b, hb, hwb, hvb, hvw⟩)
      exact lt_asymm h1 h2
    · push Not at hb
      have hp : ({v, w} : Finset E) ∈ E'set F := by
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
    obtain ⟨hbS, hb3, hbo⟩ := mem_bases.mp (hF.out hb)
    have hne : b.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hwb, hwmax⟩ := Finset.exists_max_image b key hne
    have hwR : w ∈ F.biUnion id := mem_biUnion_bases.mpr ⟨b, hb, hwb⟩
    by_cases hbig : t * ‖u‖ ^ 2 < xval w u
    · have : ∃ w' ∈ mates F w, ¬key w' < key w := by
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
      have hk : 2 ≤ k F w := by
        unfold k
        have hsub : ({b, b'} : Finset (Finset E)) ⊆ {c ∈ F | w ∈ c} := by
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

/-- The inequality, in the form used below. -/
theorem inequality' (μ : Measure E) (t : ℝ) (Z Q : ℝ≥0∞) (hμ : MeasureHyp μ t Z Q)
    (hKS : KSList S F) :
    μ Set.univ ≤ F.card * Z + (E' F + S2 S F : ℕ) * Q := by
  obtain ⟨hZ, hQ, hH⟩ := hμ
  have h0 := hKS.1
  let Zev : Finset E → Set E := fun b => {u | ∀ v ∈ b, xval v u ≤ t * ‖u‖ ^ 2}
  let Xev : Finset E → Set E := fun p => {u | ∀ v ∈ p, t * ‖u‖ ^ 2 < xval v u}
  let Sev : E → E → Set E := fun v w => {u | t * ‖u‖ ^ 2 < xval v u ∧ xval v u ≤ xval w u}
  have hcov : Set.univ ⊆ ((⋃ b ∈ F, Zev b) ∪ (⋃ p ∈ E'set F, Xev p)) ∪
      (⋃ v ∈ {v ∈ S | 2 ≤ k F v}, ⋃ w ∈ mates F v, Sev v w) := by
    intro u _
    rcases covering hKS t u with ⟨b, hb, h⟩ | ⟨p, hp, h⟩ | ⟨v, hv, hk, w, hw, h⟩
    · exact Or.inl (Or.inl (Set.mem_biUnion hb h))
    · exact Or.inl (Or.inr (Set.mem_biUnion hp h))
    · refine Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hv, hk⟩)) ?_)
      exact Set.mem_biUnion hw h
  have hZb : ∀ b ∈ F, μ (Zev b) ≤ Z := by
    intro b hb
    obtain ⟨hbS, hb3, hbo⟩ := mem_bases.mp (hF.out hb)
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
  have hXp : ∀ p ∈ E'set F, μ (Xev p) ≤ Q := by
    intro p hp
    obtain ⟨a, c, hac, rfl, haR, hcR, ho, -⟩ := E'set_spec hp
    obtain ⟨A, hA, haA⟩ := mem_biUnion_bases.mp haR
    obtain ⟨C, hC, hcC⟩ := mem_biUnion_bases.mp hcR
    refine le_trans (measure_mono ?_) (hQ (‖a‖⁻¹ • a) (‖c‖⁻¹ • c)
      (unit_normalize (h0 a (subset_of_mem_bases (S := S) (F := F) hA haA)))
      (unit_normalize (h0 c (subset_of_mem_bases (S := S) (F := F) hC hcC))) (orth_normalize ho))
    intro u hu
    exact ⟨hu a (by simp), hu c (by simp)⟩
  have hSvw : ∀ v, ∀ w ∈ mates F v, μ (Sev v w) ≤ Q / 2 := by
    intro v w hw
    obtain ⟨b, hb, hvb, hwb, hne⟩ := mem_mates.mp hw
    obtain ⟨hbS, hb3, hbo⟩ := mem_bases.mp (hF.out hb)
    have := hH (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) (unit_normalize (h0 v (hbS hvb)))
      (unit_normalize (h0 w (hbS hwb))) (orth_normalize (hbo v hvb w hwb hne.symm))
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    exact this
  have hSsum : ∀ v, ∑ w ∈ mates F v, μ (Sev v w) ≤ (k F v : ℝ≥0∞) * Q := by
    intro v
    calc ∑ w ∈ mates F v, μ (Sev v w) ≤ (mates F v).card • (Q / 2) :=
          Finset.sum_le_card_nsmul _ _ _ (hSvw v)
      _ ≤ (2 * k F v) • (Q / 2) := by gcongr; exact card_mates_le hF.out v
      _ = (k F v : ℝ≥0∞) * Q := by
          rw [nsmul_eq_mul]
          push_cast
          rw [mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  calc μ Set.univ ≤ μ (((⋃ b ∈ F, Zev b) ∪ (⋃ p ∈ E'set F, Xev p)) ∪
        (⋃ v ∈ {v ∈ S | 2 ≤ k F v}, ⋃ w ∈ mates F v, Sev v w)) := measure_mono hcov
    _ ≤ (μ (⋃ b ∈ F, Zev b) + μ (⋃ p ∈ E'set F, Xev p)) +
        μ (⋃ v ∈ {v ∈ S | 2 ≤ k F v}, ⋃ w ∈ mates F v, Sev v w) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ (∑ b ∈ F, μ (Zev b) + ∑ p ∈ E'set F, μ (Xev p)) +
        ∑ v ∈ {v ∈ S | 2 ≤ k F v}, ∑ w ∈ mates F v, μ (Sev v w) := by
        gcongr
        · exact measure_biUnion_finset_le _ _
        · exact measure_biUnion_finset_le _ _
        · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
          exact measure_biUnion_finset_le _ _
    _ ≤ (F.card • Z + (E'set F).card • Q) +
        ∑ v ∈ {v ∈ S | 2 ≤ k F v}, (k F v : ℝ≥0∞) * Q := by
        gcongr
        · exact Finset.sum_le_card_nsmul _ _ _ hZb
        · exact Finset.sum_le_card_nsmul _ _ _ hXp
        · exact hSsum _
    _ = F.card * Z + (E' F + S2 S F : ℕ) * Q := by
        rw [← Finset.sum_mul, nsmul_eq_mul, nsmul_eq_mul, ← E'_eq, S2]
        push_cast
        ring


/-- A list of bases without a colouring has at least ten members. -/
theorem ten_list (hR : RaysDistinct S) (hKS : KSList S F) : 10 ≤ F.card := by
  by_contra hcon
  have hT9 : F.card ≤ 9 := by omega
  have hineq := inequality' (S := S) (F := F) _ _ _ _ TenBases.measureHyp_t0.1 hKS
  have hcount := counting' (F := F) hKS.1 hR
  have h49 : E' F + S2 S F ≤ 49 := by
    have h1 : (F.card).choose 2 ≤ Nat.choose 9 2 := Nat.choose_le_choose 2 hT9
    have h2 : Nat.choose 9 2 = 36 := by decide
    omega
  have : TenBases.ballMeasure Set.univ ≤ 9 * ENNReal.ofReal TenBases.Z0 + 49 * ENNReal.ofReal TenBases.Q0 := by
    refine hineq.trans ?_
    gcongr
    · exact_mod_cast hT9
    · exact_mod_cast h49
  refine absurd this (not_le.mpr ?_)
  rw [TenBases.ballMeasure_univ]
  have e : (9 : ℝ≥0∞) * ENNReal.ofReal TenBases.Z0 + 49 * ENNReal.ofReal TenBases.Q0
      = ENNReal.ofReal (9 * TenBases.Z0 + 49 * TenBases.Q0) := by
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) TenBases.Z0_nonneg)
      (mul_nonneg (by norm_num) TenBases.Q0_nonneg),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [e]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr TenBases.constants_lt

end Partial.TenList

namespace Partial

open TriangleRules Exchange Cutting

/-- **Fewer than ten listed bases have a colouring.** -/
theorem colourPrice10 : ColourPrice 10 := by
  intro V x F hx hF hlt
  by_contra hn
  have inj : Function.Injective x := fun a b h => by
    by_contra hab; exact hx.not_parallel a b hab 1 (by rw [one_smul, h])
  let S : Finset E := (raysOf F).image x
  let F' : Finset (Finset E) := F.image (Finset.image x)
  have hsub : F' ⊆ TenBases.bases S := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
    refine TenBases.mem_bases.2 ⟨Finset.image_subset_image fun a ha => mem_raysOf.2 ⟨t, ht, ha⟩, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ inj, (hF t ht).card_eq]
    · intro v hv w hw hvw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
      exact base_orth (hF t ht) ha hb fun e => hvw (by rw [e])
  have : Fact (F' ⊆ TenBases.bases S) := ⟨hsub⟩
  have := TenList.ten_list (S := S) (F := F') (by
      intro v hv w hw r h
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hw
      by_contra hab
      exact hx.not_parallel a b (fun e => hab (by rw [e])) r h) ⟨by
      intro v hv
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
      exact hx.ne_zero a, by
      rintro ⟨f, h1, h2⟩
      refine hn ⟨{a | a ∈ raysOf F ∧ f (x a) = true}, ?_, ?_⟩
      · rintro a ⟨ha, fa⟩ b ⟨hb, fb⟩ - h
        exact h1 _ (Finset.mem_image_of_mem x ha) _ (Finset.mem_image_of_mem x hb) h ⟨fa, fb⟩
      · intro t ht
        obtain ⟨v, hv, hfv⟩ := h2 _ (Finset.mem_image_of_mem _ ht)
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
        exact ⟨a, ha, mem_raysOf.2 ⟨t, ht, ha⟩, hfv⟩⟩
  have : F'.card ≤ F.card := Finset.card_image_le (s := F) (f := Finset.image x)
  omega

end Partial
