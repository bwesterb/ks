import QuadrantSwitches.Statement
import BowTies.Space
import Mathlib.Tactic

/-! Section 1 and inequality (2) for any assignment `k` of four colours: no angles. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace QuadrantSwitches

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {p : E}

theorem osymm {u w : V} (h : Orth x u w) : Orth x w u := by unfold Orth at *; rwa [real_inner_comm]

theorem orth_ne (hx : IsRays x) {u w : V} (h : Orth x u w) : u ≠ w := by
  rintro rfl; exact hx.ne_zero u (inner_self_eq_zero.1 h)

theorem base_orth {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {u w : V} (hu : u ∈ t) (hw : w ∈ t) (n : u ≠ w) :
    Orth x u w := (ht.1 hu hw n).2

theorem Horizontal.off (hx : IsRays x) (hp : p ≠ 0) {h : V} (hh : Horizontal x p h) (r : ℝ) : x h ≠ r • p := by
  intro e
  unfold Horizontal at hh
  rw [e, real_inner_smul_right] at hh
  rcases mul_eq_zero.1 hh with h0 | h0
  · exact hx.ne_zero h (by rw [e, h0, zero_smul])
  · exact hp (inner_self_eq_zero.1 h0)

/-- A ray on the line of `p` has only horizontal neighbours. -/
theorem on_axis (hx : IsRays x) {u w : V} {r : ℝ} (e : x u = r • p) (h : Orth x u w) : Horizontal x p w := by
  unfold Orth at h
  rw [e, real_inner_smul_left] at h
  refine (mul_eq_zero.1 h).resolve_left ?_
  rintro rfl; exact hx.ne_zero u (by rw [e, zero_smul])

theorem mem_untouched {t : Finset V} : t ∈ untouched x T p ↔ t ∈ T ∧ ∀ u ∈ t, ⟪p, x u⟫_ℝ ≠ 0 := by
  unfold untouched; exact Finset.mem_filter

theorem active_of_untouched (hx : IsRays x) (hT : Bases x T) {t : Finset V} (ht : t ∈ untouched x T p) {u : V}
    (hu : u ∈ t) : Active x p u := by
  obtain ⟨h1, h2⟩ := mem_untouched.1 ht
  refine ⟨h2 u hu, fun r e => ?_⟩
  obtain ⟨w, hw, n⟩ := Finset.exists_mem_ne (by rw [(hT t h1).2]; norm_num) u
  exact h2 w hw (on_axis hx e (base_orth (hT t h1) hu hw n.symm))

/-- **What an assignment of four colours must satisfy** ("only the proper colouring of active edges, the parities and
these opposite directions matter"), apart from the proper colouring itself.  The colour of a horizontal ray only counts
modulo 2. -/
structure Fits (x : V → E) (p : E) (k : V → ZMod 4) : Prop where
  /-- a horizontal ray and a neighbour have different parity -/
  hor : ∀ h u, Horizontal x p h → (Horizontal x p u ∨ Active x p u) → Orth x h u → k u = k h + 1 ∨ k u = k h + 3
  /-- two active rays in a base with a horizontal one have different colours -/
  act : ∀ h u w, Horizontal x p h → Active x p u → Active x p w → Orth x u w → Orth x h u → Orth x h w → k u ≠ k w

/-- No right angle between active rays of colour `j`. -/
def Free (x : V → E) (p : E) (k : V → ZMod 4) (j : ZMod 4) : Prop :=
  ∀ u w, Active x p u → Active x p w → Orth x u w → k u = j → k w ≠ j

/-- **Section 1**: the active rays of colour `j` can be completed by horizontal rays to a choice of 1s that meets every
touched base. -/
theorem selection (hx : IsRays x) (hp : p ≠ 0) {k : V → ZMod 4} (hk : Fits x p k) {j : ZMod 4} (hj : Free x p k j) :
    ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) ∧
      (∀ u, Active x p u → (u ∈ c ↔ k u = j)) ∧
      ∀ t, (orthGraph x).IsNClique 3 t → (∃ u ∈ t, Horizontal x p u) → ∃ u ∈ t, u ∈ c := by
  have z1 : ∀ a b j : ZMod 4, (b = a + 1 ∨ b = a + 3) → (a = j ∨ a = j + 2) → ¬(b = j ∨ b = j + 2) := by decide
  have z2 : ∀ a b j : ZMod 4, (b = a + 1 ∨ b = a + 3) → ¬(a = j ∨ a = j + 2) → (b = j ∨ b = j + 2) := by decide
  have z3 : ∀ b d j : ZMod 4, (b = j ∨ b = j + 2) → (d = j ∨ d = j + 2) → b ≠ d → b = j ∨ d = j := by decide
  refine ⟨{u | Active x p u ∧ k u = j ∨ Horizontal x p u ∧ (k u = j ∨ k u = j + 2)}, ?_, ?_, ?_, ?_⟩
  · intro u hu w hw _ o
    have o : Orth x u w := o
    rcases hu with ⟨au, ku⟩ | ⟨hu, ku⟩ <;> rcases hw with ⟨aw, kw⟩ | ⟨hw, kw⟩
    · exact hj u w au aw o ku kw
    · exact z1 _ _ _ (hk.hor w u hw (Or.inr au) (osymm o)) kw (Or.inl ku)
    · exact z1 _ _ _ (hk.hor u w hu (Or.inr aw) o) ku (Or.inl kw)
    · exact z1 _ _ _ (hk.hor u w hu (Or.inl hw) o) ku kw
  · rintro u (⟨au, -⟩ | ⟨hu, -⟩)
    · exact au.2
    · exact hu.off hx hp
  · intro u hu
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h hu.1
    · exact fun h => Or.inl ⟨hu, h⟩
  · rintro t ht ⟨h, hht, hh⟩
    by_cases c0 : k h = j ∨ k h = j + 2
    · exact ⟨h, hht, Or.inr ⟨hh, c0⟩⟩
    obtain ⟨u, w, hu, hw, uw, rfl⟩ := tri_mem ht hht
    have hu : Orth x h u := hu.2
    have hw : Orth x h w := hw.2
    have uw : Orth x u w := uw.2
    by_cases Hu : Horizontal x p u
    · exact ⟨u, by simp, Or.inr ⟨Hu, z2 _ _ _ (hk.hor h u hh (Or.inl Hu) hu) c0⟩⟩
    by_cases Hw : Horizontal x p w
    · exact ⟨w, by simp, Or.inr ⟨Hw, z2 _ _ _ (hk.hor h w hh (Or.inl Hw) hw) c0⟩⟩
    have Au : Active x p u := ⟨Hu, fun r e => Hw (on_axis hx e uw)⟩
    have Aw : Active x p w := ⟨Hw, fun r e => Hu (on_axis hx e (osymm uw))⟩
    rcases z3 _ _ j (z2 _ _ _ (hk.hor h u hh (Or.inr Au) hu) c0) (z2 _ _ _ (hk.hor h w hh (Or.inr Aw) hw) c0)
      (hk.act h u w hh Au Aw uw hu hw) with e | e
    · exact ⟨u, by simp, Or.inl ⟨Au, e⟩⟩
    · exact ⟨w, by simp, Or.inl ⟨Aw, e⟩⟩

/-- Some untouched base has no ray of colour `j`. -/
theorem missed (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) {k : V → ZMod 4} (hk : Fits x p k)
    {j : ZMod 4} (hj : Free x p k j) : ∃ t ∈ untouched x T p, ∀ u ∈ t, k u ≠ j := by
  obtain ⟨c, h1, h2, h3, h4⟩ := selection hx hp hk hj
  obtain ⟨t, ht, hm⟩ := hB c h1 h2
  have htu : t ∈ untouched x T p := by
    refine mem_untouched.2 ⟨ht, fun u hu h0 => ?_⟩
    obtain ⟨w, hw, hwc⟩ := h4 t (hT t ht) ⟨u, hu, h0⟩
    exact hm w hw hwc
  exact ⟨t, htu, fun u hu e => hm u hu ((h3 u (active_of_untouched hx hT htu hu)).2 e)⟩

/-! ### Counting -/

set_option linter.unusedSectionVars false

section count
variable [Fintype V]

/-- `m_j`: the untouched bases without a ray of colour `j`. -/
noncomputable def misses (x : V → E) (T : Finset (Finset V)) (p : E) (k : V → ZMod 4) (j : ZMod 4) : ℕ :=
  {t ∈ untouched x T p | ∀ u ∈ t, k u ≠ j}.card

theorem sum4 (f : ZMod 4 → ℕ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

/-- Proper: every colour class is free. -/
def Proper (x : V → E) (p : E) (k : V → ZMod 4) : Prop :=
  ∀ u w, Active x p u → Active x p w → Orth x u w → k u ≠ k w

theorem Proper.free {k : V → ZMod 4} (h : Proper x p k) (j : ZMod 4) : Free x p k j :=
  fun u w hu hw o e e' => h u w hu hw o (e.trans e'.symm)

/-- Incidences of a set of rays with the untouched bases. -/
theorem sum_mult (S : Finset V) : ∑ u ∈ S, mult x T p u = ∑ t ∈ untouched x T p, {u ∈ t | u ∈ S}.card := by
  unfold mult
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp only [← Finset.card_eq_sum_ones]
  congr 1; ext u; simp [and_comm]

/-- If every untouched base has at most one member in `S`, the sum of `d` counts the bases that meet `S`. -/
theorem sum_mult_of_le_one (S : Finset V)
    (h : ∀ t ∈ untouched x T p, ∀ u ∈ t, ∀ w ∈ t, u ∈ S → w ∈ S → u = w) :
    ∑ u ∈ S, mult x T p u = {t ∈ untouched x T p | ∃ u ∈ t, u ∈ S}.card := by
  rw [sum_mult, Finset.card_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs with c
  · obtain ⟨u, hu, hS⟩ := c
    refine Finset.card_eq_one.2 ⟨u, ?_⟩
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hw => h t ht w hw.1 u hu hw.2 hS, by rintro rfl; exact ⟨hu, hS⟩⟩
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hS => c ⟨u, hu, hS⟩)

theorem three_colours (hx : IsRays x) (hT : Bases x T) {k : V → ZMod 4} (hk : Proper x p k) {t : Finset V}
    (ht : t ∈ untouched x T p) {u w : V} (hu : u ∈ t) (hw : w ∈ t) (e : k u = k w) : u = w := by
  by_contra n
  exact hk u w (active_of_untouched hx hT ht hu) (active_of_untouched hx hT ht hw)
    (base_orth (hT t (mem_untouched.1 ht).1) hu hw n) e

/-- `m_j` and the sum of `d` over colour `j` add up to `t`. -/
theorem misses_add (hx : IsRays x) (hT : Bases x T) {k : V → ZMod 4} (hk : Proper x p k) (j : ZMod 4) :
    misses x T p k j + ∑ u with k u = j, mult x T p u = (untouched x T p).card := by
  rw [sum_mult_of_le_one _ fun t ht u hu w hw a b => three_colours hx hT hk ht hu hw
    (((Finset.mem_filter.1 a).2).trans (Finset.mem_filter.1 b).2.symm)]
  unfold misses
  rw [add_comm, ← Finset.card_filter_add_card_filter_not (s := untouched x T p) (fun t => ∃ u ∈ t, k u = j)]
  congr 2
  · ext t; simp
  · ext t; simp

/-- An untouched base misses exactly one colour. -/
theorem sum_misses (hx : IsRays x) (hT : Bases x T) {k : V → ZMod 4} (hk : Proper x p k) :
    ∑ j, misses x T p k j = (untouched x T p).card := by
  unfold misses
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.card_filter]
  have hc : (t.image k).card = 3 := by
    rw [Finset.card_image_of_injOn fun u hu w hw e => three_colours hx hT hk ht hu hw e]
    exact (hT t (mem_untouched.1 ht).1).2
  have : (Finset.univ.filter fun j => ∀ u ∈ t, k u ≠ j) = (t.image k)ᶜ := by ext j; simp
  rw [this, Finset.card_compl, hc]; rfl

/-- **Inequality (2) for any switch.**  `k` and `k'` are two assignments, `k'` is one less on the active rays of `D` and
equal to `k` on the others; `w_j` is the sum of `d` over the active rays of `D` with colour `j` in `k`. -/
theorem switch (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) {k k' : V → ZMod 4} (D : Set V)
    (hk : Fits x p k) (hP : Proper x p k) (hk' : Fits x p k') (hP' : Proper x p k')
    (h1 : ∀ u, Active x p u → u ∈ D → k' u = k u - 1) (h2 : ∀ u, Active x p u → u ∉ D → k' u = k u) :
    4 + ∑ j, ((∑ u with u ∈ D ∧ k u = j + 1, mult x T p u) - ∑ u with u ∈ D ∧ k u = j, mult x T p u)
      ≤ (untouched x T p).card := by
  have pos : ∀ {k : V → ZMod 4}, Fits x p k → Proper x p k → ∀ j, 1 ≤ misses x T p k j := by
    intro k hk hP j
    obtain ⟨t, ht, h⟩ := missed hx hT hp hB hk (hP.free j)
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩
  have zero : ∀ u, ¬Active x p u → mult x T p u = 0 := by
    intro u hu
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht h => hu (active_of_untouched hx hT ht h))
  have a1 : ∀ j, ∑ u with k u = j, mult x T p u = (∑ u with u ∈ D ∧ k u = j, mult x T p u) +
      ∑ u with u ∉ D ∧ k u = j, mult x T p u := by
    intro j
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => u ∈ D), Finset.filter_filter, Finset.filter_filter]
    simp only [and_comm]
  have a2 : ∀ j, ∑ u with k' u = j, mult x T p u = (∑ u with u ∈ D ∧ k u = j + 1, mult x T p u) +
      ∑ u with u ∉ D ∧ k u = j, mult x T p u := by
    intro j
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => u ∈ D), Finset.filter_filter, Finset.filter_filter]
    simp only [Finset.sum_filter]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases ha : Active x p u
      · by_cases hD : u ∈ D
        · simp only [hD, h1 u ha hD, and_true, true_and, sub_eq_iff_eq_add]
        · simp [hD]
      · simp [zero u ha]
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases ha : Active x p u
      · by_cases hD : u ∈ D
        · simp [hD]
        · simp only [hD, h2 u ha hD, not_false_eq_true, and_true, true_and]
      · simp [zero u ha]
  have b : ∀ j, 1 + ((∑ u with u ∈ D ∧ k u = j + 1, mult x T p u) - ∑ u with u ∈ D ∧ k u = j, mult x T p u)
      ≤ misses x T p k j := by
    intro j
    have c1 := misses_add hx hT hP j
    have c2 := misses_add hx hT hP' j
    rw [a1] at c1; rw [a2] at c2
    have c3 := pos hk hP j
    have c4 := pos hk' hP' j
    omega
  have s := sum_misses hx hT hP
  have b' := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => b j
  rw [Finset.sum_add_distrib, s] at b'
  simpa using b'

end count

end QuadrantSwitches
