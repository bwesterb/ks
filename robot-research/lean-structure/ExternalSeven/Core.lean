import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The parity argument of 101zi §2, without geometry

`m u` is the number of occurrences of `u`, `q u` its quadrant, `a u` its angle modulo 90 degrees.  When
the borders have passed all angles below `r` the quadrant is `col q a r u`.
-/

open Classical Finset
namespace ExternalSeven

variable {V : Type} [Fintype V]

/-- The quadrant after the borders have passed all angles below `r`. -/
noncomputable def col (q : V → ZMod 4) (a : V → ℝ) (r : ℝ) (u : V) : ZMod 4 := q u - if a u < r then 1 else 0

/-- The number of occurrences in quadrant `j`. -/
noncomputable def cnt (m : V → ℕ) (k : V → ZMod 4) (j : ZMod 4) : ℕ := ∑ u with k u = j, m u

theorem even_of_pairs {S : Finset V} (τ : V → V) (h1 : ∀ u ∈ S, τ u ∈ S) (h2 : ∀ u ∈ S, τ (τ u) = u)
    (h3 : ∀ u ∈ S, τ u ≠ u) : ((S.card : ℕ) : ZMod 2) = 0 := by
  rw [card_eq_sum_ones, Nat.cast_sum]
  exact sum_involution (fun u _ => τ u) (fun _ _ => by decide) (fun u hu _ => h3 u hu) h1 h2

/-- **The parity argument.**  `D`: occurrences that are alone in their group or have a partner at an odd
number of quarter turns; `R`: occurrences with a partner `τ u` in the same or the opposite quadrant.
If all four counts are odd at one moment, and `c₀ + c₁` is odd and `c₀ + c₂` even at the crossing of every opposite pair,
then `D` has at least four members. -/
theorem parity {m : V → ℕ} {q : V → ZMod 4} {a : V → ℝ} (τ : V → V) {D R : Finset V} (hDR : Disjoint D R)
    (hm : ∀ u, ((m u : ℕ) : ZMod 2) = if u ∈ D ∨ u ∈ R then 1 else 0)
    (t1 : ∀ u ∈ R, τ u ∈ R) (t2 : ∀ u ∈ R, τ (τ u) = u) (t3 : ∀ u ∈ R, τ u ≠ u)
    (t4 : ∀ u ∈ R, a (τ u) = a u) (t5 : ∀ u ∈ R, q (τ u) = q u ∨ q (τ u) = q u + 2)
    (even : ((∑ u, m u : ℕ) : ZMod 2) = 0) {r : ℝ} (odd : ∀ j, ((cnt m (col q a r) j : ℕ) : ZMod 2) = 1)
    (opp : ∀ u ∈ R, q (τ u) = q u + 2 → ((cnt m (col q a (a u)) 0 + cnt m (col q a (a u)) 1 : ℕ) : ZMod 2) = 1 ∧
      ((cnt m (col q a (a u)) 0 + cnt m (col q a (a u)) 2 : ℕ) : ZMod 2) = 0) :
    4 ≤ D.card := by
  by_contra hlt
  have tc : ∀ s, ∀ u ∈ R, col q a s (τ u) = col q a s u ∨ col q a s (τ u) = col q a s u + 2 := by
    intro s u hu
    unfold col
    rw [t4 u hu]
    rcases t5 u hu with h | h <;> rw [h]
    · exact Or.inl rfl
    · right; ring
  -- a count modulo two
  have cm : ∀ s j, ((cnt m (col q a s) j : ℕ) : ZMod 2) = ((D.filter fun u => col q a s u = j).card : ZMod 2) +
      ((R.filter fun u => col q a s u = j).card : ZMod 2) := by
    intro s j
    rw [cnt, Nat.cast_sum, sum_congr rfl fun u _ => hm u, ← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one,
      ← Nat.cast_add, ← card_union_of_disjoint (disjoint_filter_filter hDR)]
    congr 2; ext u; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
  -- the two quadrants of one parity
  have c2 : ∀ s j, ((R.filter fun u => col q a s u = j).card : ZMod 2) + ((R.filter fun u => col q a s u = j + 2).card : ZMod 2) = 0 := by
    intro s j
    have d : Disjoint (R.filter fun u => col q a s u = j) (R.filter fun u => col q a s u = j + 2) := by
      rw [disjoint_left]; intro u h1 h2
      have := (mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2
      exact absurd this (by clear * -; revert j; decide)
    rw [← Nat.cast_add, ← card_union_of_disjoint d]
    refine even_of_pairs τ ?_ (fun u hu => ?_) (fun u hu => ?_)
    · intro u hu
      have four : j + 2 + 2 = j := by rw [add_assoc]; exact add_eq_left.2 (by decide)
      rcases mem_union.1 hu with h | h <;> obtain ⟨h1, h2⟩ := mem_filter.1 h <;>
        rcases tc s u h1 with e | e <;> rw [h2] at e
      · exact mem_union_left _ (mem_filter.2 ⟨t1 u h1, e⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨t1 u h1, e⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨t1 u h1, e⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨t1 u h1, e.trans four⟩)
    · exact t2 u ((mem_union.1 hu).elim (fun h => (mem_filter.1 h).1) fun h => (mem_filter.1 h).1)
    · exact t3 u ((mem_union.1 hu).elim (fun h => (mem_filter.1 h).1) fun h => (mem_filter.1 h).1)
  -- opposite pairs: exactly half of their members are in the quadrants 0 and 1
  let Ro := R.filter fun u => q (τ u) = q u + 2
  let Re := R.filter fun u => q (τ u) = q u
  have half : ∀ s, 2 * (Ro.filter fun u => col q a s u = 0 ∨ col q a s u = 1).card = Ro.card := by
    intro s
    have h := card_filter_add_card_filter_not (s := Ro) fun u => col q a s u = 0 ∨ col q a s u = 1
    have opos : ∀ u ∈ Ro, col q a s (τ u) = col q a s u + 2 := by
      intro u hu
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      unfold col; rw [t4 u h1, h2]; ring
    have mo : ∀ u ∈ Ro, τ u ∈ Ro := by
      intro u hu
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      refine mem_filter.2 ⟨t1 u h1, ?_⟩
      rw [t2 u h1, h2, add_assoc]; exact (add_eq_left.2 (by decide)).symm
    have sw : ∀ z : ZMod 4, (z = 0 ∨ z = 1) ↔ ¬(z + 2 = 0 ∨ z + 2 = 1) := by decide
    have e : (Ro.filter fun u => col q a s u = 0 ∨ col q a s u = 1).card =
        (Ro.filter fun u => ¬(col q a s u = 0 ∨ col q a s u = 1)).card := by
      refine card_nbij' τ τ ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hu)
        exact mem_coe.2 (mem_filter.2 ⟨mo u h1, by rw [opos u h1]; exact (sw _).1 h2⟩)
      · intro u hu
        obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hu)
        refine mem_coe.2 (mem_filter.2 ⟨mo u h1, ?_⟩)
        rw [opos u h1]; revert h2; generalize col q a s u = z; revert z; decide
      · intro u hu; exact t2 u (mem_filter.1 (mem_filter.1 (mem_coe.1 hu)).1).1
      · intro u hu; exact t2 u (mem_filter.1 (mem_filter.1 (mem_coe.1 hu)).1).1
    omega
  have evenRe : ∀ s, ∀ S : ZMod 4 → Prop, (((Re.filter fun u => S (col q a s u)).card : ℕ) : ZMod 2) = 0 := by
    intro s S
    refine even_of_pairs τ ?_ (fun u hu => t2 u (mem_filter.1 (mem_filter.1 hu).1).1)
      (fun u hu => t3 u (mem_filter.1 (mem_filter.1 hu).1).1)
    intro u hu
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    have : col q a s (τ u) = col q a s u := by unfold col; rw [t4 u h3, h4]
    exact mem_filter.2 ⟨mem_filter.2 ⟨t1 u h3, by rw [t2 u h3, h4]⟩, by rw [this]; exact h2⟩
  have splitR : ∀ s, ∀ S : ZMod 4 → Prop, (R.filter fun u => S (col q a s u)).card =
      (Re.filter fun u => S (col q a s u)).card + (Ro.filter fun u => S (col q a s u)).card := by
    intro s S
    rw [← card_union_of_disjoint]
    · congr 1; ext u; simp only [mem_filter, mem_union, Re, Ro]
      constructor
      · rintro ⟨h1, h2⟩; rcases t5 u h1 with h | h
        · exact Or.inl ⟨⟨h1, h⟩, h2⟩
        · exact Or.inr ⟨⟨h1, h⟩, h2⟩
      · rintro (h | h) <;> exact ⟨h.1.1, h.2⟩
    · rw [disjoint_left]; intro u h1 h2
      have := (mem_filter.1 (mem_filter.1 h1).1).2.symm.trans (mem_filter.1 (mem_filter.1 h2).1).2
      revert this; generalize q u = z; revert z; decide
  -- the counts of D
  let n : ℝ → ZMod 4 → ℕ := fun s j => (D.filter fun u => col q a s u = j).card
  have nD : ∀ s, n s 0 + n s 1 + n s 2 + n s 3 = D.card := by
    intro s
    have := card_eq_sum_card_fiberwise (s := D) (t := univ) (f := col q a s) fun u _ => mem_univ _
    rw [this]; exact (Fin.sum_univ_four _).symm
  have evenD : ((D.card : ℕ) : ZMod 2) = 0 := by
    have e1 : ((R.card : ℕ) : ZMod 2) = 0 := even_of_pairs τ t1 t2 t3
    rw [Nat.cast_sum, sum_congr rfl fun u _ => hm u, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at even
    have e2 : (univ.filter fun u => u ∈ D ∨ u ∈ R) = D ∪ R := by ext; simp
    rw [e2, card_union_of_disjoint hDR, Nat.cast_add, e1, add_zero] at even
    exact even
  have h01 : ∀ s, ((cnt m (col q a s) 0 + cnt m (col q a s) 1 : ℕ) : ZMod 2) =
      ((n s 0 + n s 1 : ℕ) : ZMod 2) + (((Ro.filter fun u => col q a s u = 0 ∨ col q a s u = 1).card : ℕ) : ZMod 2) := by
    intro s
    have e : (R.filter fun u => col q a s u = 0 ∨ col q a s u = 1).card =
        (R.filter fun u => col q a s u = 0).card + (R.filter fun u => col q a s u = 1).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u; simp only [mem_filter, mem_union]; tauto
      · rw [disjoint_left]; intro u h1 h2
        exact absurd ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2) (by decide)
    have sp : (R.filter fun u => col q a s u = 0 ∨ col q a s u = 1).card =
        (Re.filter fun u => col q a s u = 0 ∨ col q a s u = 1).card +
          (Ro.filter fun u => col q a s u = 0 ∨ col q a s u = 1).card := by
      convert splitR s fun z => z = 0 ∨ z = 1
    have e' := congrArg (fun k : ℕ => (k : ZMod 2)) (sp.symm.trans e)
    simp only [Nat.cast_add] at e'
    have e'' : (((Re.filter fun u => col q a s u = 0 ∨ col q a s u = 1).card : ℕ) : ZMod 2) = 0 := by
      convert evenRe s fun z => z = 0 ∨ z = 1
    rw [e'', zero_add] at e'
    rw [Nat.cast_add, cm, cm, e']; simp only [n]; push_cast; ring
  have h02 : ∀ s j, ((cnt m (col q a s) j : ℕ) : ZMod 2) + ((cnt m (col q a s) (j + 2) : ℕ) : ZMod 2) =
      ((n s j + n s (j + 2) : ℕ) : ZMod 2) := by
    intro s j
    rw [cm, cm]; have := c2 s j; simp only [n]; push_cast; linear_combination this
  have conv : ∀ k : ℕ, ((k : ℕ) : ZMod 2) = 0 ↔ k % 2 = 0 := fun k => by
    rw [ZMod.natCast_eq_zero_iff]; omega
  have conv1 : ∀ k : ℕ, ((k : ℕ) : ZMod 2) = 1 ↔ k % 2 = 1 := fun k => by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  have dc := (conv _).1 evenD
  -- the moment of the double
  have p0 : (n r 0 + n r 2) % 2 = 0 := by
    rw [← conv, ← zero_add (2 : ZMod 4), ← h02, odd, odd]; decide
  have half0 := fun s => half s
  by_cases hRo : Ro = ∅
  · -- no opposite pair: every count of D is odd
    have all : ∀ j, n r j % 2 = 1 := by
      intro j
      have h := odd j
      have e0 : ((R.filter fun u => col q a r u = j).card : ZMod 2) = 0 := by
        have sp : (R.filter fun u => col q a r u = j).card =
            (Re.filter fun u => col q a r u = j).card + (Ro.filter fun u => col q a r u = j).card := by
          convert splitR r fun z => z = j
        rw [sp, hRo, filter_empty, card_empty, add_zero]; convert evenRe r fun z => z = j
      rw [cm, e0, add_zero] at h
      exact (conv1 _).1 h
    have := all 0; have := all 1; have := all 2; have := all 3; have := nD r
    omega
  · obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hRo
    obtain ⟨w1, w2⟩ := mem_filter.1 hw
    obtain ⟨o1, o3⟩ := opp w w1 w2
    have o2 : ((cnt m (col q a r) 0 + cnt m (col q a r) 1 : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_add, odd, odd]; decide
    rw [h01] at o1 o2
    rw [← Nat.cast_add] at o1 o2
    have o1 := (conv1 _).1 o1
    have o2 := (conv _).1 o2
    have b1 := half (a w)
    have b2 := half r
    have nw := nD (a w)
    have nr := nD r
    -- the parity of the opposite quadrants at the crossing of `w`
    have p1 : (n (a w) 0 + n (a w) 2) % 2 = 0 := by
      rw [← conv, ← zero_add (2 : ZMod 4), ← h02, ← Nat.cast_add, zero_add]; exact o3
    rcases (by omega : D.card = 0 ∨ D.card = 2) with h | h
    · omega
    · obtain ⟨y, z, yz, e⟩ := card_eq_two.1 h
      have nv : ∀ s j, n s j = (if col q a s y = j then 1 else 0) + if col q a s z = j then 1 else 0 := by
        intro s j
        simp only [n]; rw [e, card_filter, sum_pair yz]
      have key : ∀ (qy qz : ZMod 4) (b1 b2 b3 b4 : Bool) (c : Fin 2), ¬(b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = true) →
          ¬(b1 = false ∧ b2 = true ∧ b3 = true ∧ b4 = false) →
          let v := fun (b b' : Bool) (j : ZMod 4) => (if qy - (if b = true then 1 else 0) = j then 1 else 0) +
            if qz - (if b' = true then 1 else 0) = j then 1 else 0
          (v b1 b2 0 + v b1 b2 2) % 2 = 0 → (v b3 b4 0 + v b3 b4 2) % 2 = 0 →
          (v b1 b2 0 + v b1 b2 1 + c.val) % 2 = 0 → (v b3 b4 0 + v b3 b4 1 + c.val) % 2 = 1 → False := by decide
      have b3 : (Ro.filter fun u => col q a (a w) u = 0 ∨ col q a (a w) u = 1).card =
          (Ro.filter fun u => col q a r u = 0 ∨ col q a r u = 1).card := by omega
      rw [b3] at o1
      generalize (Ro.filter fun u => col q a r u = 0 ∨ col q a r u = 1).card = c at o1 o2
      have bo : ∀ s u, col q a s u = q u - if decide (a u < s) = true then 1 else 0 := fun s u => by
        unfold col; simp only [decide_eq_true_eq]
      refine key (q y) (q z) (decide (a y < r)) (decide (a z < r)) (decide (a y < a w)) (decide (a z < a w)) ⟨c % 2, Nat.mod_lt _ two_pos⟩
        ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [decide_eq_true_eq, decide_eq_false_iff_not]; rintro ⟨h1, h2, h3, h4⟩; linarith
      · simp only [decide_eq_true_eq, decide_eq_false_iff_not]; rintro ⟨h1, h2, h3, h4⟩; linarith
      · rw [nv, nv] at p0; simpa only [bo] using p0
      · rw [nv, nv] at p1; simpa only [bo] using p1
      · rw [nv, nv] at o2; simp only [bo] at o2; simp only; omega
      · rw [nv, nv] at o1; simp only [bo] at o1; simp only; omega

end ExternalSeven
