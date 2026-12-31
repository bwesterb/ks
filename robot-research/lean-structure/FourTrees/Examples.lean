import FourTrees.Main

/-! # Controls -/

open SimpleGraph IntegralTurns Matrix
open Classical

namespace FourTrees.Examples

/-! ### The matrix step of the text at a place over 5

The text (section 2) concludes from "all the paths from `P` start the same way" that the paths from `P'` do.  Where -1 has two square roots in the residue
field that is false for two frames `P`, `P'` of one class without a common ray. -/

/-- There is a valuation ring of `ℝ` over 5. -/
theorem exists_overFive : ∃ O : ValuationSubring ℝ, (5 : ℝ) ∈ O.nonunits := by
  let I : Ideal (Int.castRingHom ℝ).range := Ideal.span {5}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨⟨_, n, rfl⟩, h⟩
    have : (1 : ℝ) = 5 * (n : ℝ) := congrArg Subtype.val h
    have : (1 : ℤ) = 5 * n := by exact_mod_cast this
    omega
  obtain ⟨O, -, k⟩ := I.image_subset_nonunits_valuationSubring hI
  exact ⟨O, k ⟨5, Ideal.mem_span_singleton_self 5, rfl⟩⟩

/-- The transition matrix from `P` to `P'`; no entry is 1 or -1, so the two frames have no common axis. -/
noncomputable def U : M3 ℝ := !![2/3, 2/3, -1/3; 2/3, -1/3, 2/3; -1/3, 2/3, 2/3]
/-- The transition matrices from `Q₁` and from `Q₂` to `P`: turns about the axis 0 of `P`. -/
noncomputable def A₁ : M3 ℝ := !![1, 0, 0; 0, 3/5, 4/5; 0, -4/5, 3/5]
noncomputable def A₂ : M3 ℝ := !![1, 0, 0; 0, 3/5, -4/5; 0, 4/5, 3/5]
/-- The transition matrices from `P'` to `Q₁'` (a turn about the axis 1 of `P'`) and to `Q₂'` (about the axis 0). -/
noncomputable def B₁ : M3 ℝ := !![3/5, 0, 4/5; 0, 1, 0; -4/5, 0, 3/5]
noncomputable def B₂ : M3 ℝ := !![1, 0, 0; 0, 3/5, 4/5; 0, -4/5, 3/5]

/-- **The step of the text fails over 5.**  All five matrices are orthogonal; `P → P'`, `Q₁ → Q₁'` and `Q₂ → Q₂'` are integral; the four turns are not;
both paths from `P` start at its axis 0, but those from `P'` start at the axes 1 and 0. -/
theorem text_step_fails {O : ValuationSubring ℝ} (h5 : (5 : ℝ) ∈ O.nonunits) :
    (U * Uᵀ = 1 ∧ A₁ * A₁ᵀ = 1 ∧ A₂ * A₂ᵀ = 1 ∧ B₁ * B₁ᵀ = 1 ∧ B₂ * B₂ᵀ = 1) ∧
    (Int O U ∧ Int O (A₁ * U * B₁) ∧ Int O (A₂ * U * B₂)) ∧ (¬Int O A₁ ∧ ¬Int O A₂ ∧ ¬Int O B₁ ∧ ¬Int O B₂) ∧
    IsPivot A₁ 0 0 ∧ IsPivot A₂ 0 0 ∧ IsPivot B₁ 1 1 ∧ IsPivot B₂ 0 0 := by
  have h5 : O.valuation (5 : ℝ) < 1 := (ValuationSubring.mem_nonunits_iff O).1 h5
  have t : (1 / 3 : ℝ) ∈ O := by
    by_contra hn
    have h3 : O.valuation (3 : ℝ) < 1 := by
      have : 1 < O.valuation (1 / 3 : ℝ) := not_le.1 fun h => hn (mem_iff.2 h)
      rw [one_div, map_inv₀] at this
      exact (one_lt_inv_iff₀.1 this).2
    have h : O.valuation (3 + 3 - 5 : ℝ) < 1 := Valuation.map_sub_lt _ (Valuation.map_add_lt _ h3 h3) h5
    norm_num at h
  have t2 : (2 / 3 : ℝ) ∈ O := by have := O.add_mem _ _ t t; norm_num at this; exact this
  have m1 : (-1 / 3 : ℝ) ∈ O := by have := O.neg_mem _ t; norm_num at this ⊢; exact this
  have m2 : (-(2 / 3) : ℝ) ∈ O := O.neg_mem _ t2
  have m1' : (-(1 / 3) : ℝ) ∈ O := O.neg_mem _ t
  have f : (4 / 5 : ℝ) ∉ O := fun h => by
    have h4 : O.valuation (5 * (4 / 5) - 5 : ℝ) < 1 := Valuation.map_sub_lt _ (by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le h5 (mem_iff.1 h)) h5
    norm_num at h4
  have f' : (-4 / 5 : ℝ) ∉ O := fun h => f (by have := O.neg_mem _ h; norm_num at this; exact this)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_, ?_⟩
  iterate 5
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [U, A₁, A₂, B₁, B₂, mul_apply, Fin.sum_univ_three]
  iterate 3
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [U, A₁, A₂, B₁, B₂, mul_apply, Fin.sum_univ_three] <;>
      first | exact t | exact t2 | exact m1 | exact m2 | exact m1' | simpa using t | simpa using t2
  · exact f (by simpa [A₁] using h 1 2)
  · exact f (by simpa [A₂] using h 2 1)
  · exact f (by simpa [B₁] using h 0 2)
  · exact f (by simpa [B₂] using h 1 2)
  all_goals
    refine ⟨Or.inl ?_, fun j hj => ?_, fun i hi => ?_⟩
    · simp [A₁, A₂, B₁, B₂]
    · fin_cases j <;> simp_all [A₁, A₂, B₁, B₂]
    · fin_cases i <;> simp_all [A₁, A₂, B₁, B₂]

/-! ### `Tight` can be met

One base `{0, 1, 2}` and the pairs `{0, 3}`, `{0, 4}`, all in one class. -/

/-- The incidences. -/
def inc (v : Fin 5) (F : Fin 3) : Prop := v = 0 ∨ (F = 0 ∧ (v = 1 ∨ v = 2)) ∨ (F = 1 ∧ v = 3) ∨ (F = 2 ∧ v = 4)

instance : DecidableRel inc := fun _ _ => by unfold inc; infer_instance

theorem inc_delta (v : Fin 5) : delta inc (fun _ _ _ => True) v = if v = 0 then 2 else 0 := by
  have e : ∀ F, classAt inc (fun _ _ _ => True) v F = framesAt inc v := fun F => by simp [classAt]
  have ne : (framesAt inc v).Nonempty := by
    have : ∀ v, ∃ F, inc v F := by decide
    obtain ⟨F, h⟩ := this v; exact ⟨F, mem_framesAt.2 h⟩
  have one : ∀ d : DecidableEq (Finset (Fin 3)), (@Finset.image _ _ d (classAt inc (fun _ _ _ => True) v) (framesAt inc v)).card = 1 := fun d => by
    rw [show classAt inc (fun _ _ _ => True) v = fun _ => framesAt inc v from funext e, Finset.image_const ne, Finset.card_singleton]
  unfold delta
  rw [one]
  have : ∀ v, ((Finset.univ : Finset (Fin 3)).filter fun F => inc v F).card - 1 = if v = 0 then 2 else 0 := by decide
  rw [← this v]; congr 2; ext F; simp [mem_framesAt]

/-- **The hypotheses of `Three.lean` can be met**, with one full group. -/
theorem tight_example : Tight inc (fun _ _ => True) (fun _ _ _ => True) := by
  have once : ∀ F G : Fin 3, F ≠ G → ∀ v w, inc v F → inc v G → inc w F → inc w G → v = w := by decide
  have no : ∀ {p q F G}, ¬Chain inc (fun _ _ => True) p q F G := fun c => by cases c <;> exact absurd trivial ‹_›
  have hr : Rigid inc (fun _ _ => True) := ⟨⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, fun _ _ _ _ c => absurd c no, once⟩
  have hI : Agrees inc (fun _ _ => True) (fun _ _ _ => True) := fun _ _ _ _ _ => Iff.rfl
  have card : ∀ F (d : DecidablePred fun v => inc v F), (@Finset.filter _ (fun v => inc v F) d Finset.univ).card = if F = 0 then 3 else 2 := fun F d => by
    have : ∀ F, ((Finset.univ : Finset (Fin 5)).filter fun v => inc v F).card = if F = 0 then 3 else 2 := by decide
    rw [← this F]; congr!
  refine ⟨hr, hI, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c => absurd c no, by decide, fun K hK => ?_, fun F => ?_, fun F h => ?_,
    fun v F G _ _ _ h h' => ?_⟩
  · have ha := (hK.thin hI).acyclic hr
    have h1 := euler ha
    have h2 : ∑ v, delta inc (fun _ _ _ => True) v + ∑ v, (framesAt K v).card = ∑ v, (framesAt inc v).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => (delta_eq hr.equiv hI hK v).2
    have h3 : ∑ v, (framesAt inc v).card = 7 := by
      have : ∑ v, ((Finset.univ : Finset (Fin 3)).filter fun F => inc v F).card = 7 := by decide
      rw [← this]; refine Finset.sum_congr rfl fun v _ => ?_
      congr 1; ext F; simp [mem_framesAt]
    simp only [inc_delta] at h2
    simp at h1 h2
    omega
  · rw [card]; split_ifs <;> omega
  · rw [card] at h
    have h0 : F = 0 := by by_contra k; simp [k] at h
    subst h0
    simp only [inc_delta]
    rw [Finset.sum_ite_eq' _ (0 : Fin 5)]
    simp [inc]
  · rw [card] at h h'
    have h0 : F = 0 := by by_contra k; simp [k] at h
    have h1 : G = 0 := by by_contra k; simp [k] at h'
    rw [h0, h1]

/-! ### The numbers -/

/-- With seven frames at a ray in place of six the count of section 3 does not exclude 30 rays: `a = 12`, `s = 3`.  So 057zh is needed there. -/
theorem seven_not_enough : ∃ a s : ℕ, s + 2 * 24 ≤ a + 39 ∧ 3 * a + s ≤ 39 ∧ 3 * a ≤ 3 * (5 + 2) + 5 * s := ⟨12, 3, by norm_num, by norm_num, by norm_num⟩

end FourTrees.Examples
