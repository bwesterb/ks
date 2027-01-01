import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Every labelling pays at least three, and Conway-Kochen 31 pays exactly three (095, sections 4 and 5) -/

namespace LeafMeasure

/-- A pair belongs to a basis. -/
def InBasis {V : Type} (𝓑 : Finset (Finset V)) (e : Sym2 V) : Prop := ∃ B ∈ 𝓑, ∀ x ∈ e, x ∈ B

open Classical in
/-- **The payment** of a labelling: two for a perpendicular pair with equal labels that belongs to a basis, one for every other such pair. -/
noncomputable def pay {V : Type} [Fintype V] (R : V → V → Prop) (𝓑 : Finset (Finset V)) (c : V → Fin 3) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e : Sym2 V => ∃ x y, e = s(x, y) ∧ R x y ∧ c x = c y), if InBasis 𝓑 e then 2 else 1

/-- **Section 4: in an uncolourable system every labelling with three labels pays at least three.**  `R`: right angles; `𝓑`: bases, two of them with at most one common ray. -/
theorem three_le_pay {V : Type} [Fintype V] {R : V → V → Prop} {𝓑 : Finset (Finset V)} (irr : ∀ x, ¬R x x) (card : ∀ B ∈ 𝓑, B.card = 3) (cl : ∀ B ∈ 𝓑, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → R x y)
    (lin : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, ∀ x y, x ≠ y → x ∈ B → y ∈ B → x ∈ B' → y ∈ B' → B = B')
    (ks : ∀ C : Set V, (∀ x ∈ C, ∀ y ∈ C, ¬R x y) → ∃ B ∈ 𝓑, ∀ x ∈ B, x ∉ C) (c : V → Fin 3) : 3 ≤ pay R 𝓑 c := by
  classical
  let w : Sym2 V → ℕ := fun e => if InBasis 𝓑 e then 2 else 1
  let P := Finset.univ.filter fun e : Sym2 V => ∃ x y, e = s(x, y) ∧ R x y ∧ c x = c y
  have pos : ∀ e, 1 ≤ w e := fun e => by dsimp only [w]; split_ifs <;> norm_num
  have mem : ∀ {x y}, R x y → c x = c y → s(x, y) ∈ P := fun h e => Finset.mem_filter.2 ⟨Finset.mem_univ _, _, _, rfl, h, e⟩
  have two : ∀ {e e'}, e ∈ P → e' ∈ P → e ≠ e' → w e + w e' ≤ pay R 𝓑 c := fun {e e'} h h' ne => by
    have := Finset.sum_le_sum_of_subset (f := w) (show ({e, e'} : Finset _) ⊆ P from Finset.insert_subset h (Finset.singleton_subset_iff.2 h'))
    rwa [Finset.sum_pair ne] at this
  have label : ∀ {x y x' y'}, c x = c y → c x' = c y' → c x ≠ c x' → s(x, y) ≠ s(x', y') := by
    intro x y x' y' h h' ne e
    rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [ne rfl, ne h'.symm]
  -- a label without an equal pair misses a basis
  have miss : ∀ a, (¬∃ x y, R x y ∧ c x = a ∧ c y = a) → ∃ B ∈ 𝓑, ∀ x ∈ B, c x ≠ a := fun a h => by
    obtain ⟨B, hB, hx⟩ := ks {x | c x = a} fun x hx y hy r => h ⟨x, y, r, hx, hy⟩
    exact ⟨B, hB, hx⟩
  -- and this basis has an equal pair
  have pair : ∀ B ∈ 𝓑, ∀ a, (∀ x ∈ B, c x ≠ a) → ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ c x = c y := fun B hB a h => by
    refine Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.univ.erase a) ?_ fun x hx => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h x hx, Finset.mem_univ _⟩)
    rw [card B hB, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  by_cases all : ∀ a, ∃ x y, R x y ∧ c x = a ∧ c y = a
  · -- three labels, three pairs
    obtain ⟨x0, y0, r0, a0, b0⟩ := all 0
    obtain ⟨x1, y1, r1, a1, b1⟩ := all 1
    obtain ⟨x2, y2, r2, a2, b2⟩ := all 2
    have n01 : s(x0, y0) ≠ s(x1, y1) := label (a0.trans b0.symm) (a1.trans b1.symm) (by rw [a0, a1]; decide)
    have n02 : s(x0, y0) ≠ s(x2, y2) := label (a0.trans b0.symm) (a2.trans b2.symm) (by rw [a0, a2]; decide)
    have n12 : s(x1, y1) ≠ s(x2, y2) := label (a1.trans b1.symm) (a2.trans b2.symm) (by rw [a1, a2]; decide)
    have := Finset.sum_le_sum_of_subset (f := w) (show ({s(x0, y0), s(x1, y1), s(x2, y2)} : Finset _) ⊆ P from
      Finset.insert_subset (mem r0 (a0.trans b0.symm)) (Finset.insert_subset (mem r1 (a1.trans b1.symm)) (Finset.singleton_subset_iff.2 (mem r2 (a2.trans b2.symm)))))
    rw [Finset.sum_insert (by simp [n01, n02]), Finset.sum_pair n12] at this
    have p0 := pos s(x0, y0); have p1 := pos s(x1, y1); have p2 := pos s(x2, y2)
    exact le_trans (by omega) this
  · push Not at all
    obtain ⟨a, ha⟩ := all
    obtain ⟨B, hB, hBa⟩ := miss a fun ⟨x, y, r, h1, h2⟩ => ha x y r h1 h2
    obtain ⟨x, hx, y, hy, xy, e⟩ := pair B hB a hBa
    have inP := mem (cl B hB x hx y hy xy) e
    have w2 : w s(x, y) = 2 := if_pos ⟨B, hB, fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption⟩
    -- a second pair
    obtain ⟨e', h', ne'⟩ : ∃ e' ∈ P, s(x, y) ≠ e' := by
      -- the third label
      obtain ⟨b, hb1, hb2⟩ : ∃ b, b ≠ a ∧ b ≠ c x := (by decide : ∀ a d : Fin 3, ∃ b, b ≠ a ∧ b ≠ d) a (c x)
      by_cases h : ∃ x' y', R x' y' ∧ c x' = b ∧ c y' = b
      · obtain ⟨x', y', r, h1, h2⟩ := h
        exact ⟨_, mem r (h1.trans h2.symm), label e (h1.trans h2.symm) (by rw [h1]; exact hb2.symm)⟩
      · obtain ⟨B', hB', hBb⟩ := miss b h
        obtain ⟨x', hx', y', hy', xy', e'⟩ := pair B' hB' b hBb
        by_cases s : s(x, y) = s(x', y')
        · -- then the two bases are equal and miss two labels
          have BB : B = B' := by
            rcases Sym2.eq_iff.1 s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact lin B hB B' hB' _ _ xy hx hy hx' hy'
            · exact lin B hB B' hB' _ _ xy hx hy hy' hx'
          subst BB
          have mono : ∀ z ∈ B, c z = c x := fun z hz => (by decide : ∀ a b d f : Fin 3, b ≠ a → b ≠ d → d ≠ a → f ≠ a → f ≠ b → f = d) a b (c x) (c z) hb1 hb2 (hBa x hx) (hBa z hz) (hBb z hz)
          obtain ⟨t, ht⟩ : (B \ {x, y}).Nonempty := by
            rw [← Finset.card_pos]
            have := Finset.le_card_sdiff {x, y} B
            have := Finset.card_le_two (a := x) (b := y)
            have := card B hB; omega
          obtain ⟨tB, tn⟩ := Finset.mem_sdiff.1 ht
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at tn
          refine ⟨s(x, t), mem (cl B hB x hx t tB (Ne.symm tn.1)) (mono t tB).symm, fun e => ?_⟩
          rcases Sym2.eq_iff.1 e with ⟨-, h⟩ | ⟨h, -⟩
          exacts [tn.2 h.symm, tn.1 h.symm]
        · exact ⟨_, mem (cl B' hB' x' hx' y' hy' xy') e', s⟩
    have := two inP h' ne'
    have := pos e'; omega

/-! ### Conway-Kochen 31 -/

/-- The 31 rays, in the order of the file. -/
def ck (i : Fin 31) : ℤ × ℤ × ℤ := ![(0, 0, 1), (0, 1, -2), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (0, 2, 1), (1, -1, -2), (1, -1, -1), (1, -1, 0), (1, -1, 1), (1, -1, 2), (1, 0, -2), (1, 0, -1), (1, 0, 0), (1, 0, 1),
  (1, 0, 2), (1, 1, -2), (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, -1), (1, 2, 0), (1, 2, 1), (2, -1, -1), (2, -1, 0), (2, -1, 1), (2, 0, -1), (2, 0, 1)] i

/-- The inner product. -/
def dt (u v : ℤ × ℤ × ℤ) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The labelling of section 5 (labels 1, 2, 3 are 0, 1, 2 here). -/
def lab (i : Fin 31) : Fin 3 := ![2, 2, 1, 1, 2, 2, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 2] i

/-- **Section 5**: in Conway-Kochen 31 every basis has three different labels, and exactly three right angles have equal labels: `(14,29)`, `(8,19)`, `(5,12)` in the numbering from 1, with the labels 1, 2, 3. -/
theorem ck_three : (∀ i j k, i < j → j < k → dt (ck i) (ck j) = 0 → dt (ck i) (ck k) = 0 → dt (ck j) (ck k) = 0 → lab i ≠ lab j ∧ lab i ≠ lab k ∧ lab j ≠ lab k) ∧
    (Finset.univ.filter fun p : Fin 31 × Fin 31 => p.1 < p.2 ∧ dt (ck p.1) (ck p.2) = 0 ∧ lab p.1 = lab p.2) = {(13, 28), (7, 18), (4, 11)} ∧ (lab 13 = 0 ∧ lab 7 = 1 ∧ lab 4 = 2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide⟩

end LeafMeasure
