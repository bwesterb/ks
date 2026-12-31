import SwitchCycles.Main
import QuadrantSwitches.Examples

/-!
# Controls

* `ck_thirteen`: the 31 rays and 17 bases of Conway and Kochen, seen from the pole `(-4, 12, -3)`: the minimum cost of a cover is exactly
  `13 = T - 4`.  So the bound `T - 4` is attained.
* `bound_fails`: 13 of these bases (those without the ray `(0, 1, 0)`), seen from the pole `(-4, 8, -1)`: every cover costs at least 12,
  more than `T - 4 = 9`; and the list has a colouring (found by the exact dual statement `generic_witness`).  So the hypothesis
  "no colouring" is needed.
* `five_met`: a set of 31 rays with exactly five untouched bases for a ray that cannot be zero, and at least two groups with
  count 1, 2, 3 or 5: the hypotheses of `five_untouched_cycle` can be met.
-/

open scoped InnerProductSpace
open TriangleRules BowTies QuadrantSwitches
open Exchange.Examples (dot vec inner_vec rays tris)
open QuadrantSwitches.Examples (sys pt good full ob sets Z3)

namespace SwitchCycles.Examples

/-! ### Quadrants in whole numbers -/

def iq (X Y : ℤ) : ZMod 4 :=
  if 0 < X ∧ 0 ≤ Y then 0 else if X ≤ 0 ∧ 0 < Y then 1 else if X < 0 ∧ Y ≤ 0 then 2 else 3

theorem quad_cast {c : ℝ} (hc : 0 < c) (X Y : ℤ) : quad (c * X) (c * Y) = iq X Y := by
  have h1 : 0 < c * X ↔ 0 < X := by rw [mul_pos_iff_of_pos_left hc]; exact_mod_cast Iff.rfl
  have h2 : 0 ≤ c * Y ↔ 0 ≤ Y := by rw [mul_nonneg_iff_of_pos_left hc]; exact_mod_cast Iff.rfl
  have h3 : c * X ≤ 0 ↔ X ≤ 0 := by rw [← not_lt, h1, not_lt]
  have h4 : 0 < c * Y ↔ 0 < Y := by rw [mul_pos_iff_of_pos_left hc]; exact_mod_cast Iff.rfl
  have h5 : c * X < 0 ↔ X < 0 := by
    rw [← not_le, mul_nonneg_iff_of_pos_left hc, ← not_le]; exact_mod_cast Iff.rfl
  have h6 : c * Y ≤ 0 ↔ Y ≤ 0 := by rw [← not_lt, h4, not_lt]
  unfold quad iq
  simp only [h1, h2, h3, h4, h5, h6]

/-- The quadrant of the ray `r` for the pole `P` and the axes `A`, `B` (whole numbers). -/
def iquad (P A B r : Z3) : ZMod 4 :=
  if dot P r < 0 then iq (-dot r A) (-dot r B) else iq (dot r A) (dot r B)

theorem quadrant_vec {N : ℕ} (hN : 0 < N) (P A B r : Z3) :
    quadrant (vec P) ((N : ℝ)⁻¹ • vec A) ((N : ℝ)⁻¹ • vec B) (vec r) = iquad P A B r := by
  have hc : (0 : ℝ) < (N : ℝ)⁻¹ := by positivity
  unfold quadrant QuadrantSwitches.side iquad
  rw [real_inner_smul_right, real_inner_smul_right, inner_vec, inner_vec, inner_vec]
  have e : ((dot P r : ℤ) : ℝ) < 0 ↔ dot P r < 0 := by exact_mod_cast Iff.rfl
  simp only [e]
  split_ifs
  · rw [← quad_cast hc]; congr 1 <;> push_cast <;> ring
  · rw [← quad_cast hc]; congr 1 <;> ring

/-- `A`, `B`, `P` are perpendicular and `A`, `B` have length `N`. -/
def frameOK (N : ℕ) (P A B : Z3) : Bool :=
  decide (0 < N ∧ dot A A = N * N ∧ dot B B = N * N ∧ dot A B = 0 ∧ dot P A = 0 ∧ dot P B = 0)

theorem axes_vec {N : ℕ} {P A B : Z3} (h : frameOK N P A B = true) :
    0 < N ∧ Axes (vec P) ((N : ℝ)⁻¹ • vec A) ((N : ℝ)⁻¹ • vec B) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := of_decide_eq_true h
  have hN : (0 : ℝ) < N := by exact_mod_cast h0
  have n : ∀ A : Z3, dot A A = N * N → ‖(N : ℝ)⁻¹ • vec A‖ = 1 := by
    intro A hA
    have : ‖vec A‖ = N := by
      have := Exchange.Examples.norm_vec A
      rw [hA] at this; push_cast at this
      nlinarith [norm_nonneg (vec A)]
    rw [norm_smul, this, norm_inv, Real.norm_of_nonneg hN.le, inv_mul_cancel₀ hN.ne']
  refine ⟨h0, n A h1, n B h2, ?_, ?_, ?_⟩ <;>
    simp only [real_inner_smul_left, real_inner_smul_right, inner_vec, h3, h4, h5] <;> simp

/-! ### A dual, checked in whole numbers -/

section check
variable {n : ℕ} (L : List Z3) (T : List (Fin n × Fin n × Fin n)) (P A B : Z3) (hs zs : List ℤ)

def hv (i : Fin n) : ℤ := hs.getD i.1 0

/-- `h`, `z` is a dual, the pole is perpendicular to no ray. -/
def dualOK (n : ℕ) : Bool := (List.finRange n).all fun i => decide (dot P (pt L i) ≠ 0) && (decide (0 ≤ hv zs i ∧ hv zs i ≤ 1) &&
  (List.finRange n).all fun j => i == j || (!ob L i j ||
    decide (hv hs j + hv zs j ≤ hv hs i + (((iquad P A B (pt L j) - iquad P A B (pt L i)).val : ℤ) - 1))))

def total (n : ℕ) (T : List (Fin n × Fin n × Fin n)) : ℤ := ((List.finRange n).map fun i =>
  (((sets T).filter fun t => i ∈ t).card : ℤ) * hv zs i).sum

theorem times_sets (u : Fin n) : times (sets T) u = ((sets T).filter fun t => u ∈ t).card := by
  unfold times; congr 1; ext t; simp

theorem bases_of_good (hg : good L T = true) : ∀ t ∈ sets T, (orthGraph (sys L : Fin n → E)).IsNClique 3 t := by
  intro t h
  obtain ⟨t', hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
  have h := List.all_eq_true.1 hg _ hm
  simp only [Bool.and_eq_true, bne_iff_ne, ob, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨h1, (QuadrantSwitches.Examples.sys_orth L).2 h4⟩, ⟨h2, (QuadrantSwitches.Examples.sys_orth L).2 h5⟩,
    ⟨h3, (QuadrantSwitches.Examples.sys_orth L).2 h6⟩, rfl⟩

variable {L T P A B hs zs}

theorem pole_ok (h : dualOK L P A B hs zs n = true) (u : Fin n) : ⟪vec P, sys L u⟫_ℝ ≠ 0 := by
  have h := List.all_eq_true.1 h u (List.mem_finRange u)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold sys
  rw [inner_vec]; exact_mod_cast h.1

theorem lower {N : ℕ} (hF : frameOK N P A B = true) (h : dualOK L P A B hs zs n = true)
    {C : List (List (Arrow (id : Fin n → Fin n) (orthGraph (sys L : Fin n → E)).Adj ⊕ Fin n))}
    (hC : IsCover (src from') (tgt to') (times (sets T)) C) :
    total zs n T ≤ totalCost (price (stepCost (colour (sys L) (vec P) ((N : ℝ)⁻¹ • vec A) ((N : ℝ)⁻¹ • vec B)))) C := by
  classical
  obtain ⟨h0, X⟩ := axes_vec hF
  have d : IsDual (from' (grp := (id : Fin n → Fin n)) (adj := (orthGraph (sys L : Fin n → E)).Adj)) to'
      (stepCost (colour (sys L) (vec P) ((N : ℝ)⁻¹ • vec A) ((N : ℝ)⁻¹ • vec B))) (hv hs) (hv zs) := by
    have h := fun i => List.all_eq_true.1 h i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨fun i => (h i).2.1.1, fun i => (h i).2.1.2, fun e => ?_⟩
    obtain ⟨⟨i, j⟩, ⟨n1, o⟩, -⟩ := e
    have k := List.all_eq_true.1 (h i).2.2 j (List.mem_finRange j)
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at k
    rcases k with k | k | k
    · exact absurd k n1
    · have o := (QuadrantSwitches.Examples.sys_orth L).1 o
      simp [ob, o] at k
    · simp only [from', to', id, stepCost, step, colour, sys]
      rw [quadrant_vec h0, quadrant_vec h0]; exact k
  have w := weak hC d
  refine le_trans (le_of_eq ?_) w
  unfold total
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  simp only [List.toFinset_finRange, times_sets]

end check

/-! ### The 31 rays: cost exactly 13 -/

def P1 : Z3 := (-4, 12, -3)
def A1 : Z3 := (3, 4, 12)
def B1 : Z3 := (12, 3, -4)
def h1 : List ℤ := [-1, -1, -1, -1, -2, -2, -1, -1, -1, -1, -1, -1, 0, -1, -1, -2, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -2, -2, -1, -1]
def z1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0]

set_option maxRecDepth 100000 in
theorem ck_ok : good rays tris = true ∧ full rays tris = true ∧ frameOK 13 P1 A1 B1 = true ∧
    dualOK rays P1 A1 B1 h1 z1 31 = true ∧ total z1 31 tris = 13 := by decide +kernel

theorem ck_bases : allBases Exchange.Examples.ck = sets tris := by
  ext t; exact QuadrantSwitches.Examples.mem_all rays tris ck_ok.1 ck_ok.2.1 t

/-- **The bound `T - 4` is attained**: for the system of Conway and Kochen and the pole `(-4, 12, -3)` the minimum cost of a cover is 13. -/
theorem ck_thirteen : (allBases Exchange.Examples.ck).card = 17 ∧ Generic Exchange.Examples.ck (orthGraph Exchange.Examples.ck) (allBases Exchange.Examples.ck) (vec P1) ∧
    ∃ a b, Axes (vec P1) a b ∧
      IsLeast {r | ∃ L : List (List (Arrow (id : Fin 31 → Fin 31) (orthGraph Exchange.Examples.ck).Adj ⊕ Fin 31)),
        IsCover (src from') (tgt to') (times (allBases Exchange.Examples.ck)) L ∧
        totalCost (price (stepCost (colour Exchange.Examples.ck (vec P1) a b))) L = r} 13 := by
  obtain ⟨g, f, hF, hd, ht⟩ := ck_ok
  have c : (allBases Exchange.Examples.ck).card = 17 := by rw [ck_bases]; decide +kernel
  have G := ks_generic Exchange.Examples.ck_isKS (p := vec P1) fun u => pole_ok hd u
  refine ⟨c, G, _, _, (axes_vec hF).2, ?_⟩
  have low : ∀ L : List (List (Arrow (id : Fin 31 → Fin 31) (orthGraph Exchange.Examples.ck).Adj ⊕ Fin 31)),
      IsCover (src from') (tgt to') (times (allBases Exchange.Examples.ck)) L →
      13 ≤ totalCost (price (stepCost (colour Exchange.Examples.ck (vec P1) (((13 : ℕ) : ℝ)⁻¹ • vec A1) (((13 : ℕ) : ℝ)⁻¹ • vec B1)))) L := by
    intro L hL
    rw [ck_bases] at hL
    rw [← ht]; exact lower hF hd hL
  obtain ⟨L, h1, h2⟩ := cover_generic G (axes_vec hF).2
  rw [c, show ((17 : ℕ) : ℤ) = 17 from rfl] at h2
  exact ⟨⟨L, h1, le_antisymm (by linarith) (low L h1)⟩, by rintro r ⟨L, hL, rfl⟩; exact low L hL⟩

/-! ### Thirteen of the bases: a colouring, and the bound fails -/

def T2 : List (Fin 31 × Fin 31 × Fin 31) := tris.filter fun t => t.1 != 3 && (t.2.1 != 3 && t.2.2 != 3)
def P2 : Z3 := (-4, 8, -1)
def A2 : Z3 := (7, 4, 4)
def B2 : Z3 := (4, 1, -8)
def h2 : List ℤ := [0, 0, 0, 0, -1, 0, -1, -1, 0, 0, -1, -1, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, -1, -1, 0, -1, -1, -1, -1, -1, 0]
def z2 : List ℤ := [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0]

set_option maxRecDepth 100000 in
theorem drop_ok : good rays T2 = true ∧ frameOK 9 P2 A2 B2 = true ∧
    dualOK rays P2 A2 B2 h2 z2 31 = true ∧ total z2 31 T2 = 12 := by decide +kernel

/-- **"No colouring" is needed**: 13 bases, but every cover costs at least 12, more than `13 - 4`; and the list has a colouring. -/
theorem bound_fails : (sets T2).card = 13 ∧ (∀ t ∈ sets T2, (orthGraph Exchange.Examples.ck).IsNClique 3 t) ∧
    (∀ u, ⟪vec P2, Exchange.Examples.ck u⟫_ℝ ≠ 0) ∧
    (∃ a b, Axes (vec P2) a b ∧ ∀ L : List (List (Arrow (id : Fin 31 → Fin 31) (orthGraph Exchange.Examples.ck).Adj ⊕ Fin 31)),
      IsCover (src from') (tgt to') (times (sets T2)) L → 12 ≤ totalCost (price (stepCost (colour Exchange.Examples.ck (vec P2) a b))) L) ∧
    ¬GraphUncolourable (orthGraph Exchange.Examples.ck) (sets T2) := by
  obtain ⟨g, hF, hd, ht⟩ := drop_ok
  have c : (sets T2).card = 13 := by decide +kernel
  have B := bases_of_good rays T2 g
  have low : ∀ L : List (List (Arrow (id : Fin 31 → Fin 31) (orthGraph Exchange.Examples.ck).Adj ⊕ Fin 31)),
      IsCover (src from') (tgt to') (times (sets T2)) L →
      12 ≤ totalCost (price (stepCost (colour Exchange.Examples.ck (vec P2) (((9 : ℕ) : ℝ)⁻¹ • vec A2) (((9 : ℕ) : ℝ)⁻¹ • vec B2)))) L := by
    intro L hL
    rw [← ht]; exact lower hF hd hL
  have hp : vec P2 ≠ 0 := by
    intro h; have := pole_ok (n := 31) hd 0; rw [h] at this; simp at this
  refine ⟨c, B, fun u => pole_ok hd u, ⟨_, _, (axes_vec hF).2, low⟩, fun U => ?_⟩
  obtain ⟨h, z, i, -, S, -, h1, h2⟩ := generic_witness (x := Exchange.Examples.ck) (G := orthGraph Exchange.Examples.ck) (T := sets T2)
    (fun u w h => h.2) B hp (fun u => pole_ok hd u) (axes_vec hF).2 fun L hL => by
      have := low L hL; rw [c, show ((13 : ℕ) : ℤ) = 13 from rfl]; linarith
  obtain ⟨t, ht, hn⟩ := U S h1
  obtain ⟨u, hu, hS⟩ := h2 t ht
  exact hn u hu hS

/-! ### Five untouched bases -/

theorem five_met : ∃ (x : Fin 31 → E) (v : Fin 31), IsRays x ∧ CannotBeZero x v ∧ (untouched x (allBases x) (x v)).card = 5 ∧
    ∃ g ∈ positive x (allBases x) (x v), ∃ g' ∈ positive x (allBases x) (x v), g ≠ g' := by
  obtain ⟨h1, h2, h3, -, h5⟩ := QuadrantSwitches.Examples.sharp_five
  refine ⟨_, 0, h1, h2, h3, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_two] at h5
  obtain ⟨u, w, n, e⟩ := h5
  have hu : u ∈ ({u, w} : Set (Fin 31)) := by simp
  have hw : w ∈ ({u, w} : Set (Fin 31)) := by simp
  rw [← e] at hu hw
  exact two_of_repeated h1 h2 h3 n hu hw

end SwitchCycles.Examples
