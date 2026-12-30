import Islands.Cells

/-! # The count -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open Classical TriangleRules OneMistake

namespace Islands

open StarBases (sh gap g)
open TenBases (ballMeasure)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The directions at which `t` fails. -/
def gapOf (x : V → E) (t : Finset V) : Set E := {p | ∀ v ∈ t, ¬StarBases.Near p (x v)}

lemma gapOf_eq {a b c : V} : gapOf x {a, b, c} = gap (x a) (x b) (x c) := by
  ext p; simp [gapOf, StarBases.gap]

section
variable (hU : Uncolourable x T)
include hU

lemma gapOf_share {t : Finset V} (ht : t ∈ T) : sh (gapOf x t) = g ∧ MeasurableSet (gapOf x t) := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 (hU.triples t ht).card_eq
  have cA := cliques hU _ ht
  rw [gapOf_eq]
  exact ⟨StarBases.sh_gap (hU.ne_zero a) (hU.ne_zero b) (hU.ne_zero c) (cA a (by simp) b (by simp) ab).2
    (cA a (by simp) c (by simp) ac).2 (cA b (by simp) c (by simp) bc).2, StarBases.measurableSet_gap _ _ _⟩

/-- **The share of the region with one failure**: `1{M = 1} ≥ 2 - M`. -/
theorem single_share : 2 - T.card * g ≤ sh (single x T) := by
  have pt : ∀ p : E, (2:ℝ≥0∞) ≤ (∑ t ∈ T, (gapOf x t).indicator 1 p) + (single x T).indicator 1 p := by
    intro p
    have e : ∑ t ∈ T, (gapOf x t).indicator (1 : E → ℝ≥0∞) p = ((failing T (cap x p)).card : ℝ≥0∞) := by
      unfold failing
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      have i : p ∈ gapOf x t ↔ ∀ v ∈ t, v ∉ cap x p := Iff.rfl
      by_cases h : p ∈ gapOf x t
      · rw [indicator_of_mem h, ite_eq_left (i.1 h)]; rfl
      · rw [indicator_of_notMem h, ite_eq_right (i.not.1 h)]
    have h1 : 1 ≤ (failing T (cap x p)).card := by rw [cap_eq]; exact one_fails hU p
    rw [e]
    by_cases h : (failing T (cap x p)).card = 1
    · rw [indicator_of_mem (show p ∈ single x T from h), h]; norm_num
    · have : 2 ≤ (failing T (cap x p)).card := by omega
      exact le_trans (by exact_mod_cast this) le_self_add
  have m := fun t ht => (gapOf_share hU (t := t) ht).2
  have I : 2 * ballMeasure univ ≤ (∑ t ∈ T, ballMeasure (gapOf x t)) + ballMeasure (single x T) := by
    calc 2 * ballMeasure univ = ∫⁻ _, 2 ∂ballMeasure := by rw [lintegral_const]
      _ ≤ ∫⁻ p, ((∑ t ∈ T, (gapOf x t).indicator 1 p) + (single x T).indicator 1 p) ∂ballMeasure :=
        lintegral_mono pt
      _ = (∑ t ∈ T, ∫⁻ p, (gapOf x t).indicator 1 p ∂ballMeasure) +
          ∫⁻ p, (single x T).indicator 1 p ∂ballMeasure := by
        rw [lintegral_add_left (Finset.measurable_fun_sum _ fun t ht => measurable_one.indicator (m t ht)),
          lintegral_finsetSum _ fun t ht => measurable_one.indicator (m t ht)]
      _ ≤ _ := by
        gcongr with t ht
        · exact (lintegral_indicator_one (m t ht)).le
        · exact lintegral_indicator_one_le _
  have hπ := StarBases.ball_pos
  simp only [Independent.sh_eq] at I
  have s0 := StarBases.sh_nonneg (single x T)
  have g0 : ∀ t ∈ T, 0 ≤ 4 / 3 * Real.pi * sh (gapOf x t) := fun t _ => mul_nonneg hπ.le (StarBases.sh_nonneg _)
  rw [StarBases.sh_univ, mul_one, ← ENNReal.ofReal_sum_of_nonneg g0, ← ENNReal.ofReal_add (Finset.sum_nonneg g0)
    (mul_nonneg hπ.le s0), show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg g0) (mul_nonneg hπ.le s0)),
    Finset.sum_congr rfl fun t ht => by rw [(gapOf_share hU ht).1], Finset.sum_const, nsmul_eq_mul] at I
  have : 4 / 3 * Real.pi * (2 - T.card * g) ≤ 4 / 3 * Real.pi * sh (single x T) := by linarith
  exact le_of_mul_le_mul_left this hπ

/-- There are finitely many islands. -/
theorem finite_islands : (islands x T).Finite := by
  let W := T.biUnion id
  refine ((W.powerset.finite_toSet).image
    fun D => {q : E | ∀ v ∈ D, Exchange.Near q (x v)}).subset ?_
  rintro P ⟨p, hp, rfl⟩
  refine ⟨W.filter fun v => Exchange.Near p (x v),
    Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
  rw [island_eq hU hp]
  ext q
  simp only [W, Finset.mem_filter, Finset.mem_biUnion, id, mem_ofPred_eq, and_imp]

/-- A function that gives the sector of every island. -/
theorem exists_key : ∃ κ : Set E → Finset V × Set E, ∀ P σ, InSector x T P σ ↔ P ∈ islands x T ∧ κ P = σ := by
  have : ∀ P, ∃ σ, P ∈ islands x T → InSector x T P σ := fun P => by
    by_cases h : P ∈ islands x T
    · obtain ⟨σ, hσ⟩ := exists_inSector h; exact ⟨σ, fun _ => hσ⟩
    · exact ⟨(∅, ∅), fun k => absurd k h⟩
  choose κ hκ using this
  refine ⟨κ, fun P σ => ⟨fun h => ⟨mem_islands h, inSector_unique hU (hκ P (mem_islands h)) h⟩, ?_⟩⟩
  rintro ⟨h, rfl⟩; exact hκ P h

/-- Everything in finite sums: `I` the islands, `κ` their sectors, `n σ` the number in `σ`. -/
theorem summary : ∃ (I : Finset (Set E)) (κ : Set E → Finset V × Set E),
    (↑I = islands x T) ∧ (∀ P σ, InSector x T P σ ↔ P ∈ I ∧ κ P = σ) ∧ (↑(I.image κ) = occupied x T) ∧
    2 - T.card * g ≤ sh (⋃₀ islands x T) ∧
    2 - T.card * g ≤ ∑ σ ∈ I.image κ, F (I.filter fun P => κ P = σ).card ∧
    2 - T.card * g ≤ (I.image κ).card * F (T.card - 1) ∧
    ∑ σ ∈ I.image κ, (I.filter fun P => κ P = σ).card = I.card := by
  obtain ⟨κ, hκ⟩ := exists_key hU
  have fin := finite_islands hU
  have cI : ↑fin.toFinset = islands x T := fin.coe_toFinset
  have h0 : 2 - T.card * g ≤ sh (⋃₀ islands x T) :=
    (single_share hU).trans (StarBases.sh_mono fun p hp => ⟨_, ⟨p, hp, rfl⟩, mem_island hp⟩)
  have b := fun σ => sector_bound hU (fin.toFinset.filter fun P => κ P = σ) (σ := σ) fun P hP => by
    rw [Finset.mem_filter, fin.mem_toFinset] at hP; exact (hκ P σ).2 hP
  have cov : ⋃₀ islands x T ⊆ ⋃ σ ∈ fin.toFinset.image κ, ⋃ P ∈ fin.toFinset.filter (fun P => κ P = σ), P := by
    rintro p ⟨P, hP, hp⟩
    have hP' := fin.mem_toFinset.2 hP
    exact mem_iUnion₂.2 ⟨κ P, Finset.mem_image_of_mem κ hP', mem_iUnion₂.2 ⟨P, Finset.mem_filter.2 ⟨hP', rfl⟩, hp⟩⟩
  have h1 := h0.trans ((StarBases.sh_mono cov).trans (StarBases.sh_biUnion_le _ _))
  refine ⟨fin.toFinset, κ, cI, fun P σ => by rw [fin.mem_toFinset]; exact hκ P σ, ?_, h0,
    h1.trans (Finset.sum_le_sum fun σ _ => (b σ).1), h1.trans ?_, ?_⟩
  · ext σ
    simp only [Finset.coe_image, cI, occupied, mem_ofPred_eq, hκ, mem_image]
  · refine (Finset.sum_le_sum fun σ _ => (b σ).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  · exact (Finset.card_eq_sum_card_image κ _).symm

end

end Islands
