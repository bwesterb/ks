import SelectionCode.Main
import TwelveEquality.Examples

/-!
# Controls

* `ck_control`: the 31 rays of Conway and Kochen have seventeen bases (counted by the kernel), independent, and a code of dimension 14; so `dimension` can be met.
* `three_needs_site`: `three_iff` is false without a site.
* `mates_dependent`: four common rays need not give four bits (the case that 082d excludes by geometry).
* `seventeen_exist`, `both_values`, `sixteen`: the rays of 054e exist, both values of the equal pairs occur; sixteen colourings.
-/

open scoped InnerProductSpace

namespace SelectionCode.Examples

open TwelveEquality TwelveEquality.Examples TriangleRules Module

/-! ### 31 rays -/

/-- The bases of the 31 rays, in the order of `ck31.txt` (from 0). -/
def ckB : Fin 17 → Finset (Fin 31) := ![{0, 3, 15}, {0, 10, 20}, {0, 24, 27}, {1, 7, 15}, {2, 4, 15}, {2, 21, 26}, {3, 13, 30}, {3, 14, 16}, {3, 17, 29}, {4, 19, 28}, {5, 6, 15}, {8, 11, 20}, {9, 12, 20},
  {9, 16, 23}, {10, 18, 21}, {10, 19, 22}, {11, 14, 25}]
/-- Sets of rays that meet the base with the same number in an odd number of rays, and all others in an even one. -/
def ckU : Fin 17 → Finset (Fin 31) := ![{3, 8, 11, 13, 14, 17}, {1, 3, 4, 5, 8, 10, 11, 13, 14, 15, 17, 18, 19}, {0, 1, 4, 5, 10, 15, 18, 19}, {1}, {1, 3, 5, 8, 11, 13, 14, 15, 17},
  {1, 2, 3, 5, 8, 11, 13, 14, 15, 17}, {13}, {8, 11, 14}, {17}, {1, 3, 4, 5, 8, 11, 13, 14, 15, 17}, {5}, {8}, {12}, {9, 12}, {18}, {1, 3, 4, 5, 8, 11, 13, 14, 15, 17, 19}, {8, 11}]

theorem ck_dual : ∀ i j : Fin 17, ∑ v ∈ ckU i, (if v ∈ ckB j then (1 : ZMod 2) else 0) = if j = i then 1 else 0 := by decide +kernel
theorem ck_count : (Finset.univ.image ckB).card = 17 := by decide +kernel
theorem ck_found : ∀ a b : Fin 31, a ≠ b → orth ck31 a b = true → ∀ c : Fin 31, a ≠ c → orth ck31 a c = true → b ≠ c → orth ck31 b c = true → ∃ i, ckB i = {a, b, c} := by decide +kernel
theorem ck_right : ∀ i : Fin 17, (ckB i).card = 3 ∧ ∀ a ∈ ckB i, ∀ b ∈ ckB i, a ≠ b → orth ck31 a b = true := by decide +kernel

/-- The 31 rays. -/
noncomputable def ck : Fin 31 → E := fun i => sys ck31 (Fin.cast ck_length.symm i)

lemma ck_isKS : IsKS ck := by
  have h : IsKS (sys ck31) := both_occur.1.1
  have key : ∀ (n : ℕ) (e : n = ck31.length), IsKS fun i : Fin n => sys ck31 (Fin.cast e i) := by
    intro n e; subst e; exact h
  exact key 31 ck_length.symm

lemma ck_adj (i j : Fin 31) : (orthGraph ck).Adj i j ↔ i ≠ j ∧ orth ck31 i j = true := by
  refine and_congr_right fun _ => ?_
  have h1 : (i : ℕ) < ck31.length := by rw [ck_length]; exact i.2
  have h2 : (j : ℕ) < ck31.length := by rw [ck_length]; exact j.2
  change ⟪sys ck31 ⟨i, h1⟩, sys ck31 ⟨j, h2⟩⟫_ℝ = 0 ↔ _
  rw [inner_sys, dot_ray]
  unfold orth
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  rfl

open Classical in
lemma ck_bases : TwoThreefold.bases (orthGraph ck) = Finset.univ.image ckB := by
  ext t
  rw [Finset.mem_image]
  constructor
  · intro ht
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := three_of (tri_bases ck) ht
    obtain ⟨i, hi⟩ := ck_found a b ab.1 ((ck_adj a b).1 ab).2 c ac.1 ((ck_adj a c).1 ac).2 bc.1 ((ck_adj b c).1 bc).2
    exact ⟨i, Finset.mem_univ i, by rw [hi]; ext v; simp⟩
  · rintro ⟨i, -, rfl⟩
    obtain ⟨h1, h2⟩ := ck_right i
    exact SixUntouched.mem_clique.2 ⟨fun a ha b hb n => (ck_adj a b).2 ⟨n, h2 a ha b hb n⟩, h1⟩

open Classical in
/-- Independence from a dual list. -/
lemma independent_of_dual {V : Type} {n : ℕ} (B U : Fin n → Finset V) (h : ∀ i j, ∑ v ∈ U i, row (B j) v = if j = i then 1 else 0) : Independent (Finset.univ.image B) := by
  unfold Independent
  rw [Fintype.linearIndependent_iff]
  rintro g hg ⟨t, ht⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
  have e : ∑ v ∈ U i, (∑ s, g s • row s.1) v = 0 := by rw [hg]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [Finset.sum_comm, Finset.sum_eq_single ⟨B i, ht⟩] at e
  · rwa [← Finset.mul_sum, h, if_pos rfl, mul_one] at e
  · rintro ⟨s, hs⟩ - n
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
    rw [← Finset.mul_sum, h, if_neg (fun k => n (by subst k; rfl)), mul_zero]
  · intro k; exact absurd (Finset.mem_univ _) k

open Classical in
/-- **The 31 rays**: a Kochen-Specker system with exactly seventeen bases, independent, and the code has dimension `31 - 17 = 14`. -/
theorem ck_control : IsKS ck ∧ (TwoThreefold.bases (orthGraph ck)).card = 17 ∧ Independent (TwoThreefold.bases (orthGraph ck)) ∧ finrank F2 (code (TwoThreefold.bases (orthGraph ck))) = 14 := by
  have c : (TwoThreefold.bases (orthGraph ck)).card = 17 := by rw [ck_bases]; convert ck_count
  have i : Independent (TwoThreefold.bases (orthGraph ck)) := by
    rw [ck_bases]
    have k : ∀ i j, ∑ v ∈ ckU i, row (ckB j) v = if j = i then 1 else 0 := fun i j => by
      rw [← ck_dual i j]
      exact Finset.sum_congr rfl fun v _ => by unfold row; congr
    convert independent_of_dual ckB ckU k
  have d := dim_code_independent i
  rw [c, Fintype.card_fin] at d
  exact ⟨ck_isKS, c, i, by omega⟩

/-! ### Smaller controls -/

/-- One ray, no right angle: three colours suffice, but the code has no plane.  So `three_iff` needs a site. -/
theorem three_needs_site : Three (⊥ : SimpleGraph (Fin 1)) ∧ ¬∃ D ≤ code (∅ : Finset (Finset (Fin 1))), finrank F2 D = 2 := by
  refine ⟨⟨fun _ => 0, fun a b h => h.elim⟩, ?_⟩
  rintro ⟨D, -, h⟩
  have := Submodule.finrank_le D
  rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  omega

/-- The mates `a, b, c, d` of `x` in two bases have an even sum in every word: four rays, at most three bits. -/
theorem mates_dependent {V : Type} [Fintype V] [DecidableEq V] {T : Finset (Finset V)} {x a b c d : V} (h1 : {x, a, b} ∈ T) (h2 : {x, c, d} ∈ T) (n : [x, a, b, c, d].Nodup) {w : V → F2} (hw : w ∈ code T) :
    w a + w b + w c + w d = 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
  obtain ⟨⟨xa, xb, xc, xd⟩, ⟨ab, -⟩, -, cd, -⟩ := n
  have e1 := hw _ h1
  have e2 := hw _ h2
  rw [Finset.sum_insert (by simp [xa, xb]), Finset.sum_insert (by simp [ab]), Finset.sum_singleton] at e1
  rw [Finset.sum_insert (by simp [xc, xd]), Finset.sum_insert (by simp [cd]), Finset.sum_singleton] at e2
  have two : w x + w x = 0 := CharTwo.add_self_eq_zero _
  linear_combination e1 + e2 - two

/-! ### Seventeen rays -/

open SelectionCode.Equal

/-- The table in the standard basis. -/
noncomputable def tv (i : ℕ) : E := ((table i).1 : ℝ) • e₀ 0 + ((table i).2.1 : ℝ) • e₀ 1 + ((table i).2.2 : ℝ) • e₀ 2

lemma tv_inner (i : ℕ) (k : Fin 3) : ⟪e₀ k, tv i⟫_ℝ = ((![(table i).1, (table i).2.1, (table i).2.2] k : ℤ) : ℝ) := by
  have h := orthonormal_iff_ite.1 he₀
  unfold tv
  simp only [inner_add_right, real_inner_smul_right, h]
  fin_cases k <;> simp

lemma tv_dot (i j : ℕ) : ⟪tv i, tv j⟫_ℝ = (((table i).1 * (table j).1 + (table i).2.1 * (table j).2.1 + (table i).2.2 * (table j).2.2 : ℤ) : ℝ) := by
  conv_lhs => rw [tv]
  simp only [inner_add_left, real_inner_smul_left, tv_inner]
  push_cast; simp

theorem table_pairs : ∀ i j : Fin 17, i < j → ((table i).1 * (table j).1 + (table i).2.1 * (table j).2.1 + (table i).2.2 * (table j).2.2 = 0 ↔ ((i : ℕ), (j : ℕ)) ∈ pairs17 ∨ ((j : ℕ), (i : ℕ)) ∈ pairs17) := by decide +kernel
theorem table_distinct : ∀ i < 17, ∀ j < 17, i ≠ j → ¬((table i).1 * (table j).2.1 = (table i).2.1 * (table j).1 ∧ (table i).1 * (table j).2.2 = (table i).2.2 * (table j).1 ∧
    (table i).2.1 * (table j).2.2 = (table i).2.2 * (table j).2.1) := by decide +kernel
theorem table_ne : ∀ i < 17, (table i).1 * (table i).1 + (table i).2.1 * (table i).2.1 + (table i).2.2 * (table i).2.2 ≠ 0 := by decide +kernel
theorem table_listed : ∀ q ∈ pairs17, (table q.1).1 * (table q.2).1 + (table q.1).2.1 * (table q.2).2.1 + (table q.1).2.2 * (table q.2).2.2 = 0 := by decide +kernel

/-- **The seventeen rays exist**: distinct, with the listed right angles and no others. -/
theorem seventeen_exist : Realises 17 tv pairs17 ∧ ∀ i < 17, ∀ j < 17, i < j → (⟪tv i, tv j⟫_ℝ = 0 ↔ (i, j) ∈ pairs17 ∨ (j, i) ∈ pairs17) := by
  refine ⟨⟨fun i hi h => table_ne i hi ?_, fun i hi j hj n r h => table_distinct i hi j hj n ?_, fun q hq => ?_⟩, fun i hi j hj ij => ?_⟩
  · have := tv_dot i i
    rw [h, inner_zero_left] at this
    exact_mod_cast this.symm
  · have k : ∀ k : Fin 3, ⟪e₀ k, tv j⟫_ℝ = r * ⟪e₀ k, tv i⟫_ℝ := fun k => by rw [h, real_inner_smul_right]
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    rw [tv_inner, tv_inner] at k0 k1 k2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at k0 k1 k2
    refine ⟨?_, ?_, ?_⟩
    · have : ((table i).1 * (table j).2.1 : ℝ) = (table i).2.1 * (table j).1 := by rw [k0, k1]; ring
      exact_mod_cast this
    · have : ((table i).1 * (table j).2.2 : ℝ) = (table i).2.2 * (table j).1 := by rw [k0, k2]; ring
      exact_mod_cast this
    · have : ((table i).2.1 * (table j).2.2 : ℝ) = (table i).2.2 * (table j).2.1 := by rw [k1, k2]; ring
      exact_mod_cast this
  · rw [tv_dot, table_listed q hq]; simp
  · rw [tv_dot, ← table_pairs ⟨i, hi⟩ ⟨j, hj⟩ ij]; exact Int.cast_eq_zero

/-- `Col` for a list of selected rays. -/
def colB (c : ℕ) : Bool := pairs17.all (fun q => !(c.testBit q.1 && c.testBit q.2)) && bases17.all fun t => t.any fun v => c.testBit v

lemma col_of {c : ℕ} (h : colB c = true) : Col fun v => c.testBit v = true := by
  simp only [colB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  refine ⟨fun q hq k => ?_, h.2⟩
  rcases h.1 q hq with e | e
  · rw [k.1] at e; cases e
  · rw [k.2] at e; cases e

/-- **Both values occur** at each equal pair, so each has type `{00, 11}`. -/
theorem both_values : (∃ c, Col c ∧ c 0 ∧ c 8 ∧ ¬c 1 ∧ ¬c 7) ∧ ∃ c, Col c ∧ ¬c 0 ∧ ¬c 8 ∧ c 1 ∧ c 7 :=
  ⟨⟨_, col_of (c := 13121) (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
   ⟨_, col_of (c := 49810) (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

-- evaluated by the compiler, no theorem: sixteen colourings
#guard ((List.range (2 ^ 17)).filter colB).length = 16

end SelectionCode.Examples
