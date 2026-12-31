import TwelveEquality.Critical
import TwelveEquality.Sound

/-!
# Controls

* `both_occur`: the 31 rays of Conway and Kochen and the 33 rays of Peres are Kochen-Specker systems with exactly
  twelve rays off the coordinate planes.  So the hypotheses of `main_copy` can be met in both ways, and `main_thirteen`
  is false for 31 rays.
* `needs_uncolourable`: with a colouring there need not be a copy.
* `ck_no_peres`, `peres_no_ck`: neither system can be left out in `main_copy`.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior FrameForest

namespace TwelveEquality.Examples

/-- The standard frame. -/
noncomputable def e₀ : Fin 3 → E := fun i => EuclideanSpace.single i 1

lemma he₀ : Orthonormal ℝ e₀ := EuclideanSpace.orthonormal_single

/-- The rays of a list. -/
noncomputable def sys (L : List Ray) : Fin L.length → E := fun i => place e₀ L[i]

lemma inner_sys (L : List Ray) (i j : Fin L.length) : ⟪sys L i, sys L j⟫_ℝ = dot (ray L[i]) (ray L[j]) := by
  have := inner_place he₀ 1 1 L[i] L[j]
  simpa [sys] using this

lemma orth_of {L : List Ray} (i j : Fin L.length) (h : ⟪sys L i, sys L j⟫_ℝ = 0) : orth L i j = true := by
  rw [inner_sys, dot_ray] at h
  unfold orth
  rw [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2]
  exact h

lemma sys_isKS {L : List Ray} (hL : L = ck31 ∨ L = peres33) : IsKS (sys L) := by
  have hd : distinct L = true := by rcases hL with rfl | rfl; exacts [ck_distinct, peres_distinct]
  have ne : ∀ i, sys L i ≠ 0 := by
    intro i h
    have := coords_place he₀ L[i]
    rw [show place e₀ L[i] = 0 from h] at this
    exact ray_ne_zero hL L[i] (List.getElem_mem _) (by rw [← this]; ext j; simp [coords])
  refine ⟨ne, ?_, ?_⟩
  · intro i j hij r h
    have hr : r ≠ 0 := by rintro rfl; exact ne j (by simpa using h)
    have key : ∀ (i j : Fin L.length) (r : ℝ), r ≠ 0 → (i : ℕ) < j → sys L j ≠ r • sys L i := by
      intro i j r hr hij h
      simp only [distinct, List.all_eq_true, List.mem_range] at hd
      have m := hd j j.2 i hij
      rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at m
      refine minors_ne m one_ne_zero hr ?_
      have e1 := congrArg (coords e₀) h
      have e2 : coords e₀ (r • sys L i) = r • ray L[i] := by
        rw [← coords_place he₀ L[i]]; ext l; simp [coords, sys, inner_smul_right]
      rw [e2, show coords e₀ (sys L j) = ray L[j] from coords_place he₀ _] at e1
      rw [one_smul]; exact e1
    rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e) : (i : ℕ) ≠ j) with h1 | h1
    · exact key i j r hr h1 h
    · exact key j i r⁻¹ (inv_ne_zero hr) h1 (by rw [h, smul_smul, inv_mul_cancel₀ hr, one_smul])
  · intro c hc
    by_contra hn
    push Not at hn
    have adj : ∀ i j : Fin L.length, orth L i j = true → i ≠ j ∧ ⟪sys L i, sys L j⟫_ℝ = 0 := by
      intro i j h
      obtain ⟨_, _, h⟩ := orth_iff h
      have h : ⟪sys L i, sys L j⟫_ℝ = 0 := by rw [inner_sys]; exact h
      refine ⟨fun e => ?_, h⟩
      subst e; exact ne i (inner_self_eq_zero.1 h)
    refine uncol hL (H := fun a => ∃ h : a < L.length, (⟨a, h⟩ : Fin L.length) ∈ c) ?_ ?_
    · rintro a b hab ⟨ha, h1⟩ ⟨hb, h2⟩
      obtain ⟨h3, h4⟩ := adj ⟨a, ha⟩ ⟨b, hb⟩ hab
      exact hc _ h1 _ h2 h3 h4
    · intro a b d ab ad bd
      obtain ⟨ha, hb, -⟩ := orth_iff ab
      obtain ⟨_, hd, -⟩ := orth_iff ad
      obtain ⟨n1, o1⟩ := adj ⟨a, ha⟩ ⟨b, hb⟩ ab
      obtain ⟨n2, o2⟩ := adj ⟨a, ha⟩ ⟨d, hd⟩ ad
      obtain ⟨n3, o3⟩ := adj ⟨b, hb⟩ ⟨d, hd⟩ bd
      by_contra hh
      simp only [not_or, not_exists] at hh
      exact hh.2.2 hd (hn _ _ _ n1 n2 n3 o1 o2 o3 (hh.1 ha) (hh.2.1 hb))

/-- The number of interior rays of a list. -/
def cntInt (L : List Ray) : ℕ := (L.filter fun z => !isZ z.1 && !isZ z.2.1 && !isZ z.2.2).length

open Classical in
lemma card_int (L : List Ray) : ({v | ∀ i, ⟪e₀ i, sys L v⟫_ℝ ≠ 0} : Finset (Fin L.length)).card =
    (Finset.univ.filter fun v : Fin L.length => (!isZ L[v].1 && !isZ L[v].2.1 && !isZ L[v].2.2) = true).card := by
  congr 1
  ext v
  have e1 : ∀ i, ⟪e₀ i, sys L v⟫_ℝ = ray L[v] i := fun i => congrFun (coords_place he₀ L[v]) i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, e1, ray_ne, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun h => ⟨⟨h 0, h 1⟩, h 2⟩, fun h i => by fin_cases i; exacts [h.1.1, h.1.2, h.2]⟩

open Classical in
/-- **Both systems occur**, with exactly twelve interior rays. -/
theorem both_occur : (IsKS (sys ck31) ∧ ck31.length = 31 ∧
      ({v | ∀ i, ⟪e₀ i, sys ck31 v⟫_ℝ ≠ 0} : Finset (Fin ck31.length)).card = 12) ∧
    (IsKS (sys peres33) ∧ peres33.length = 33 ∧
      ({v | ∀ i, ⟪e₀ i, sys peres33 v⟫_ℝ ≠ 0} : Finset (Fin peres33.length)).card = 12) := by
  refine ⟨⟨sys_isKS (Or.inl rfl), ck_length, ?_⟩, ⟨sys_isKS (Or.inr rfl), peres_length, ?_⟩⟩
  · rw [card_int]; decide +kernel
  · rw [card_int]; decide +kernel

/-- **Without "no colouring" false**: one base, no interior ray, no copy. -/
theorem needs_uncolourable : ∃ (x : Fin 3 → E) (T : Finset (Finset (Fin 3))), Realizes x T ∧ T.Nonempty ∧
    (∀ v, ¬Interior ℝ e₀ (x v)) ∧
    ∀ e', Orthonormal ℝ e' → ∀ L, (L = ck31 ∨ L = peres33) → ¬HasCopy x T e' L := by
  refine ⟨e₀, {Finset.univ}, ?_, by simp, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    exact ⟨rfl, fun v _ h => by have := he₀.1 v; rw [h] at this; simp at this, fun v _ w _ h => he₀.2 h⟩
  · intro v h
    obtain ⟨j, hj⟩ := exists_ne v
    exact h j (he₀.2 hj)
  · rintro e' he' L (rfl | rfl) h
    · have := card_of_copy he' ck_distinct h; rw [ck_length] at this; simp at this
    · have := card_of_copy he' peres_distinct h; rw [peres_length] at this; simp at this

/-- The system of Conway and Kochen contains no copy of the one of Peres. -/
theorem ck_no_peres (T : Finset (Finset (Fin ck31.length))) (e' : Fin 3 → E) (he : Orthonormal ℝ e') :
    ¬HasCopy (sys ck31) T e' peres33 := by
  intro h
  have := card_of_copy he peres_distinct h
  rw [peres_length, Fintype.card_fin, ck_length] at this
  omega

/-- The system of Peres contains no copy of the one of Conway and Kochen: it has no ray `(±1, ±1, ±1)`. -/
theorem peres_no_ck (T : Finset (Finset (Fin peres33.length))) (e' : Fin 3 → E) (h : SignedPerm e₀ e') :
    ¬HasCopy (sys peres33) T e' ck31 := by
  intro hc
  obtain ⟨t, -, v, -, c, hc0, hv⟩ := hc ((1, 0), (1, 0), (1, 0)) (by decide +kernel)
  have he' := h.orthonormal he₀
  obtain ⟨σ, ε, h1, h2⟩ := h
  have key : ∀ i, (ray peres33[v] i) ^ 2 = c ^ 2 := by
    intro i
    have e1 := coords_signed h2 (sys peres33 v) (σ.symm i)
    have e2 : coords e' (sys peres33 v) (σ.symm i) = c := by
      rw [hv, show coords e' (c • place e' ((1, 0), (1, 0), (1, 0))) = c • ray ((1, 0), (1, 0), (1, 0)) by
        rw [← coords_place he' ((1, 0), (1, 0), (1, 0))]; ext l; simp [coords, inner_smul_right]]
      have : ∀ j, ray ((1, 0), (1, 0), (1, 0)) j = 1 := fun j => by fin_cases j <;> simp [ray, num]
      simp [this]
    rw [e2, Equiv.apply_symm_apply, show coords e₀ (sys peres33 v) = ray peres33[v] from coords_place he₀ _] at e1
    rw [e1]; rcases h1 (σ.symm i) with a | a <;> rw [a] <;> ring
  have dec : ∀ v : Fin peres33.length, (isZ (addN (mulN peres33[v].1 peres33[v].1) (neg (mulN peres33[v].2.1 peres33[v].2.1))) &&
      isZ (addN (mulN peres33[v].1 peres33[v].1) (neg (mulN peres33[v].2.2 peres33[v].2.2)))) = false := by decide +kernel
  have d := dec v
  have k0 := key 0; have k1 := key 1; have k2 := key 2
  rw [ray_at] at k0 k1 k2
  have p1 : isZ (addN (mulN peres33[v].1 peres33[v].1) (neg (mulN peres33[v].2.1 peres33[v].2.1))) = true := by
    rw [← num_zero, num_add, num_neg, num_mul, num_mul]
    have : num peres33[v].1 ^ 2 = c ^ 2 := k0
    have : num peres33[v].2.1 ^ 2 = c ^ 2 := k1
    linarith
  have p2 : isZ (addN (mulN peres33[v].1 peres33[v].1) (neg (mulN peres33[v].2.2 peres33[v].2.2))) = true := by
    rw [← num_zero, num_add, num_neg, num_mul, num_mul]
    have : num peres33[v].1 ^ 2 = c ^ 2 := k0
    have : num peres33[v].2.2 ^ 2 = c ^ 2 := k2
    linarith
  rw [p1, p2] at d; simp at d

end TwelveEquality.Examples
