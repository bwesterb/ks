import RepairPaths.Main
import SixResidual.Peres

/-! # Controls, with the 33 rays of Peres (`SixResidual/Peres.lean`)

* `peres`: the setting of 075c occurs: all 16 bases, the coordinate axes as `F`, and the selection of the cap with pole `(1,1,1)`.
* `peres_sharp`: there `K = 3` and `t = 6`, so `t ≥ K + 3` is an equality.
* `missed_needed`: without the hypothesis that `a` is in every missed base, a repair can fail although there is no path. -/

open scoped InnerProductSpace
open TriangleRules Cutting SixResidual.Peres

namespace RepairPaths.Examples

/-- The pole `(1, 1, 1)`. -/
noncomputable def pole : E := WithLp.toLp 2 fun _ => 1

/-- `2 (p·v)² - |p|² |v|² = X + Y √2`. -/
def cX (v : Fin 33) : ℤ := 2 * (((z v 0).1 + (z v 1).1 + (z v 2).1) ^ 2 + 2 * ((z v 0).2 + (z v 1).2 + (z v 2).2) ^ 2) - 3 * ipA v v
def cY (v : Fin 33) : ℤ := 4 * (((z v 0).1 + (z v 1).1 + (z v 2).1) * ((z v 0).2 + (z v 1).2 + (z v 2).2)) - 3 * ipB v v

/-- Selected: positive at `√2 = 7/5` and at `√2 = 3/2`. -/
def sel (v : Fin 33) : Bool := decide (0 < 5 * cX v + 7 * cY v ∧ 0 < 2 * cX v + 3 * cY v)

set_option maxRecDepth 100000 in
lemma decided : ∀ v, sel v = true ∨ (5 * cX v + 7 * cY v ≤ 0 ∧ 2 * cX v + 3 * cY v ≤ 0) := by decide +kernel

lemma root : (7 / 5 : ℝ) < √2 ∧ √2 < 3 / 2 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma pole_ne : pole ≠ 0 := fun e => by
  have := congrFun (congrArg WithLp.ofLp e) 0
  simp [pole] at this

lemma value (v : Fin 33) : 2 * ⟪pole, ray v⟫_ℝ ^ 2 - ⟪pole, pole⟫_ℝ * ⟪ray v, ray v⟫_ℝ = cX v + cY v * √2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e1 : ⟪pole, pole⟫_ℝ = 3 := by rw [ip_coord]; simp only [pole]; norm_num
  have e2 : ⟪pole, ray v⟫_ℝ = (((z v 0).1 + (z v 1).1 + (z v 2).1 : ℤ) : ℝ) + ((z v 0).2 + (z v 1).2 + (z v 2).2 : ℤ) * √2 := by
    rw [ip_coord]; simp only [pole, ray]; push_cast; ring
  rw [e1, e2, inner_ray]
  simp only [cX, cY]
  push_cast
  linear_combination 2 * ((z v 0).2 + (z v 1).2 + (z v 2).2 : ℝ) ^ 2 * h2

lemma selected (v : Fin 33) : v ∈ cap ray pole ↔ sel v = true := by
  rw [mem_cap rays pole_ne]
  have e := value v
  obtain ⟨r1, r2⟩ := root
  constructor
  · intro h
    rcases decided v with h' | ⟨h1, h2⟩
    · exact h'
    exfalso
    have h1' : (5 * cX v + 7 * cY v : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2' : (2 * cX v + 3 * cY v : ℝ) ≤ 0 := by exact_mod_cast h2
    rcases le_total 0 (cY v : ℝ) with hy | hy <;> nlinarith
  · intro h
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    have h1' : (0 : ℝ) < 5 * cX v + 7 * cY v := by exact_mod_cast h1
    have h2' : (0 : ℝ) < 2 * cX v + 3 * cY v := by exact_mod_cast h2
    rcases le_total 0 (cY v : ℝ) with hy | hy <;> nlinarith

lemma axes : ∀ i, sel (axis i) = false := by decide +kernel

lemma only_axes : ((required ++ optional).all fun t => sel t.1 || sel t.2.1 || sel t.2.2 || decide (∀ i, axis i ∈ set3 t)) = true := by
  decide +kernel

/-- **The setting of 075c occurs.** -/
theorem peres : OneMissed ray T16 (cap ray pole) axis := by
  refine oneMissed_of_cap rays (realizes subset_rfl) (uncol_of T13_sub) pole_ne (by decide) ⟨set3 (0, 5, 24), ?_, ?_⟩ ?_ ?_
  · exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, by decide, rfl⟩)
  · decide +kernel
  · intro i h; rw [selected, axes] at h; cases h
  · intro t ht hm i
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
    have h := List.all_eq_true.1 only_axes s hs
    have n : ∀ v ∈ set3 s, sel v = false := fun v hv => by
      have := hm v hv; rw [selected] at this; simpa using this
    rw [n _ (by simp [set3]), n _ (by simp [set3]), n _ (by simp [set3])] at h
    simp only [Bool.false_or, decide_eq_true_eq] at h
    exact h i

/-- **`t ≥ K + 3` is sharp**: here every shortest path has one step and exactly six bases are disjoint from the axes. -/
theorem peres_sharp : ∃ p : ∀ i, Path ray T16 (cap ray pole) (axis i), (∀ i, (p i).Shortest) ∧ (∀ i, (p i).len = 1) ∧
    (away T16 axis).card = 6 ∧ (away T16 axis).card = ∑ i, (p i).len + 3 := by
  obtain ⟨p, hp⟩ := peres.exists_shortest
  have h := peres.three_more hp
  have c : (away T16 axis).card = 6 := by
    have := count.2.2.1
    rw [← this]; congr 1; ext t; rw [mem_away, Finset.mem_filter]
  rw [c, Fin.sum_univ_three] at h
  have p0 := (p 0).pos; have p1 := (p 1).pos; have p2 := (p 2).pos
  refine ⟨p, hp, fun i => ?_, c, ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · rw [c, Fin.sum_univ_three]; omega

/-- **"`a` is in every missed base" cannot be left out** of `repair_fails_iff`: with the empty selection the repair fails at every ray, but there
is no path. -/
theorem missed_needed (a : Fin 33) : Indep ray ∅ ∧ ¬Repairable ray T16 ∅ a ∧ IsEmpty (Path ray T16 ∅ a) := by
  refine ⟨fun u hu => absurd hu (Set.notMem_empty u), ?_, ⟨fun p => (Set.notMem_empty _ p.start.1)⟩⟩
  rintro ⟨c, ⟨h1, h2⟩, -⟩
  obtain ⟨t, ht, hm⟩ := uncol_of T13_sub c h1
  obtain ⟨v, hv, hc⟩ := h2 t ht
  exact hm v hv hc

end RepairPaths.Examples
