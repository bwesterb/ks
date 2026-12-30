import SharedDegree.Main
import Cutting.Examples

/-!
# Controls

* `met`: the 31 rays of Conway and Kochen meet all hypotheses of `SystemForm 31`, and the conclusion holds for them (shown
  directly, without the theorem).
* `needs_uncolourable`: two bases with a common ray and no further right angle: no ray as in `HasExtra`.
* `needs_only`: the reduction is false without the hypothesis `only` of `Plain`: a graph with four vertices and four cliques for
  which a choice exists and a colouring does not.
* `odd_needed`: a perfect matching is refused for a single vertex (`Matchable` is not trivial).
-/

open TriangleRules Exchange Cutting Exchange.Examples

set_option linter.unusedSimpArgs false

namespace SharedDegree.Examples

theorem met : IsKS ck ∧ Fintype.card (Fin 31) ≤ 31 ∧ HasExtra ck (bases ck) := by
  refine ⟨ck_isKS, by simp, {0, 3, 15}, ?_, {1, 7, 15}, ?_, by decide, 15, by decide, by decide, {2, 4, 15}, ?_, 2, by decide,
    by decide, ck_orth.2 (by decide +kernel), by decide, by decide⟩ <;>
  exact mem_bases.2 (Cutting.Examples.ck_base (by decide +kernel))

theorem needs_uncolourable : ∃ T : Finset (Finset (Fin 31)), IsRays ck ∧ (∀ t ∈ T, IsBase ck t) ∧ (Partial.raysOf T).card ≤ 31 ∧
    ¬HasExtra ck T ∧ ¬SevenCaps.Uncolourable ck T := by
  refine ⟨{{1, 7, 15}, {2, 4, 15}}, ⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩, ?_, (Finset.card_le_univ _).trans (by simp), ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact Cutting.Examples.ck_base (by decide +kernel)
  · rintro ⟨A, hA, B, hB, hne, v, hvA, hvB, C, hC, w, hw, -, -, hwA, hwB⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hC
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
      first | exact hne rfl | exact hwA hw | exact hwB hw
  · intro h
    obtain ⟨t, ht, hm⟩ := h {15} (by rintro a rfl b rfl hab; exact absurd rfl hab)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact hm 15 (by decide) rfl

/-- The path `2 - 0 - 1 - 3`; the edge `0 - 1` lies in no clique of the list. -/
def path : SimpleGraph (Fin 4) where
  Adj a b := (a, b) ∈ ({(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (3, 1)} : Finset (Fin 4 × Fin 4))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def four : Finset (Finset (Fin 4)) := {{0}, {0, 2}, {1}, {1, 3}}

theorem four_two : ∀ v : Fin 4, ∀ A ∈ four, v ∈ A → ∀ B ∈ four, v ∈ B → ∀ C ∈ four, v ∈ C → A = B ∨ A = C ∨ B = C := by
  decide +kernel

theorem mem_parts {D : Finset (Finset (Fin 4))} (h : D ∈ ({{{0, 2}}, {{1, 3}}} : Finset (Finset (Finset (Fin 4))))) :
    D = {{0, 2}} ∨ D = {{1, 3}} := by simpa only [Finset.mem_insert, Finset.mem_singleton] using h

theorem parts_ne : ({{0, 2}} : Finset (Finset (Fin 4))) ≠ {{1, 3}} := by decide +kernel

theorem single_boundary (A : Finset (Fin 4)) (v : Fin 4) (h : v ∈ A) : IsBoundary {A} v :=
  ⟨⟨A, by simp, h⟩, fun X hX Y hY _ _ => (Finset.mem_singleton.1 hX).trans (Finset.mem_singleton.1 hY).symm⟩

theorem needs_only : (∀ t ∈ four, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → path.Adj a b) ∧
    (∀ A ∈ four, ∀ B ∈ four, ∀ C ∈ four, ∀ v, v ∈ A → v ∈ B → v ∈ C → A = B ∨ A = C ∨ B = C) ∧
    Decomposition (baseGraph (Fin 4)) four {{0}, {1}} {{{0, 2}}, {{1, 3}}} ∧
    HasChoice path {{{0, 2}}, {{1, 3}}} ∧ ¬Colourable path four := by
  have a1 : (baseGraph (Fin 4)).Adj {0} {0, 2} := ⟨by decide, 0, by decide, by decide⟩
  have a2 : (baseGraph (Fin 4)).Adj {1} {1, 3} := ⟨by decide, 1, by decide, by decide⟩
  refine ⟨by unfold path; decide +kernel, fun A hA B hB C hC v h1 h2 h3 => four_two v A hA h1 B hB h2 C hC h3,
    ⟨⟨by decide +kernel, fun D hD => ?_, fun D hD D' hD' a ha ha' => ?_, fun D hD a ha b hb hab => ?_⟩, ?_, fun D hD d hd => ?_,
      fun X hX => ?_⟩, ?_, ?_⟩
  · rcases mem_parts hD with rfl | rfl <;> decide +kernel
  · rcases mem_parts hD with rfl | rfl <;> rcases mem_parts hD' with rfl | rfl
    · rfl
    · rw [Finset.mem_singleton] at ha ha'; subst ha; exact absurd ha' (by decide)
    · rw [Finset.mem_singleton] at ha ha'; subst ha; exact absurd ha' (by decide)
    · rfl
  · have hb' : b = {0, 2} ∨ b = {1, 3} := by
      have : ∀ b ∈ four \ {{0}, {1}}, b = {0, 2} ∨ b = {1, 3} := by decide +kernel
      exact this b hb
    obtain ⟨hne, v, hva, hvb⟩ := hab
    have hv : ∀ v : Fin 4, v ∈ ({0, 2} : Finset (Fin 4)) → v ∉ ({1, 3} : Finset (Fin 4)) := by decide
    rcases mem_parts hD with rfl | rfl <;> rw [Finset.mem_singleton] at ha ⊢ <;> subst ha <;> rcases hb' with rfl | rfl
    · rfl
    · exact absurd hvb (hv v hva)
    · exact absurd hva (hv v hvb)
    · rfl
  · decide +kernel
  · refine ⟨id, fun a ha => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ha
    rcases mem_parts hD with rfl | rfl <;> rw [Finset.mem_singleton] at hd h2 <;> exact absurd (h2.trans hd.symm) h1
  · -- `X` maps injectively to parts
    let f : Finset (Fin 4) → Finset (Finset (Fin 4)) := fun s => if s = {0} then {{0, 2}} else {{1, 3}}
    classical
    refine Finset.card_le_card_of_injOn f (fun s hs => ?_) fun s hs s' hs' e => ?_
    · have h1 := hX hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨by simp [f], _, hs, {0, 2}, by simp [f], a1⟩)
      · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨by simp [f], _, hs, {1, 3}, by simp [f], a2⟩)
    · have h1 := hX hs
      have h2 := hX hs'
      have h10 : ({1} : Finset (Fin 4)) ≠ {0} := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · rfl
      · simp only [f, h10, ite_true, ite_false] at e; exact absurd e parts_ne
      · simp only [f, h10, ite_true, ite_false] at e; exact absurd e.symm parts_ne
      · rfl
  · have e1 : (if ({{0, 2}} : Finset (Finset (Fin 4))) = {{0, 2}} then (2 : Fin 4) else 3) = 2 := by simp
    have e2 : (if ({{1, 3}} : Finset (Finset (Fin 4))) = {{0, 2}} then (2 : Fin 4) else 3) = 3 := by simp [parts_ne.symm]
    refine ⟨fun D => if D = {{0, 2}} then 2 else 3, fun D hD => ?_, fun D hD D' hD' hne => ?_⟩
    · rcases mem_parts hD with rfl | rfl
      · simp only [e1]; exact single_boundary _ _ (by decide)
      · simp only [e2]; exact single_boundary _ _ (by decide)
    · rcases mem_parts hD with rfl | rfl <;> rcases mem_parts hD' with rfl | rfl
      · exact absurd rfl hne
      · simp only [e1, e2]; unfold path; decide
      · simp only [e1, e2]; unfold path; decide
      · exact absurd rfl hne
  · rintro ⟨c, hc, hm⟩
    obtain ⟨a, ha, hac⟩ := hm {0} (by decide)
    obtain ⟨b, hb, hbc⟩ := hm {1} (by decide)
    rw [Finset.mem_singleton] at ha hb
    subst ha hb
    exact hc _ hac _ hbc (by unfold path; decide)

theorem odd_needed (H : SimpleGraph (Fin 1)) : ¬Matchable H {0} := fun ⟨m, hm⟩ => by
  have := (hm 0 (by simp)).2.1
  exact this.ne (Subsingleton.elim _ _)

end SharedDegree.Examples
