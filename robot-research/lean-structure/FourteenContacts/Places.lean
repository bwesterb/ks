import FourteenContacts.Statement

/-! The figure as a table: 27 places (base, slot), checked by the kernel.  The slots `1, 2` of the bases `6, 7, 8` are the free pairs. -/

namespace FourteenContacts

/-- Integer coordinates of the 21 fixed places (zero at the free ones). -/
def vt : Fin 9 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 0, 1], ![1, 1, 0], ![1, -1, 0]],
    ![![0, 1, 0], ![1, 0, 1], ![1, 0, -1]],
    ![![0, 1, 1], ![2, 1, -1], ![1, -1, 1]],
    ![![0, 1, 1], ![2, -1, 1], ![1, 1, -1]],
    ![![0, 1, -1], ![2, 1, 1], ![1, -1, -1]],
    ![![0, 1, -1], ![2, -1, -1], ![1, 1, 1]],
    ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]]
/-- The 23 rays by number. -/
def cc : Fin 9 → Fin 3 → ℕ := ![![1, 5, 6], ![2, 7, 8], ![3, 9, 10], ![3, 11, 12], ![4, 13, 14], ![4, 15, 16], ![0, 17, 18], ![0, 19, 20], ![0, 21, 22]]
/-- A fixed place. -/
def known (i : Fin 9) (a : Fin 3) : Bool := decide (i.val < 6) || decide (a = 0)
/-- Right angles between the places. -/
def op (i : Fin 9) (a : Fin 3) (j : Fin 9) (b : Fin 3) : Bool :=
  bif known i a then (bif known j b then decide (vt i a 0 * vt j b 0 + vt i a 1 * vt j b 1 + vt i a 2 * vt j b 2 = 0) else decide (6 ≤ i.val)) else (bif known j b then decide (6 ≤ j.val) else decide (i = j ∧ a ≠ b))
/-- A common ray. -/
def shT (i j : Fin 9) : Prop := ∃ a b, cc i a = cc j b
instance (i j : Fin 9) : Decidable (shT i j) := by unfold shT; infer_instance
/-- Not in contact. -/
def mkT (i j : Fin 9) : Prop := shT i j ∨ ∀ a b, op i a j b = false
instance (i j : Fin 9) : Decidable (mkT i j) := by unfold mkT; infer_instance

theorem vt_lines : ∀ (i : Fin 6) a, vt (Fin.castLE (by decide) i) a = lines i a := by decide +kernel
theorem vt_axis : ∀ i : Fin 3, vt (Fin.natAdd 6 i) 0 = ![1, 0, 0] := by decide +kernel
theorem known_low : ∀ (i : Fin 6) a, known (Fin.castLE (by decide) i) a = true := by decide +kernel
theorem known_high : ∀ (i : Fin 3) a, known (Fin.natAdd 6 i) a = decide (a = 0) := by decide +kernel
theorem same_vec : ∀ i a j b, known i a = true → known j b = true → cc i a = cc j b → vt i a = vt j b := by decide +kernel
theorem other_vec : ∀ i a j b, known i a = true → known j b = true → cc i a ≠ cc j b → ∃ k l, vt i a k * vt j b l ≠ vt i a l * vt j b k := by decide +kernel
theorem free_num : ∀ i a j b, known i a = true → known j b = false → cc i a ≠ cc j b ∧ cc j b ≠ cc i a := by decide +kernel
theorem free_free : ∀ i a j b, known i a = false → known j b = false → (cc i a = cc j b ↔ i = j ∧ a = b) := by decide +kernel
theorem low_vec : ∀ i a, i.val < 6 → ¬(vt i a 1 = 0 ∧ vt i a 2 = 0) ∧ (vt i a 1 = 0 ∨ vt i a 2 = 0 ∨ vt i a 1 = vt i a 2 ∨ vt i a 1 = -vt i a 2) := by decide +kernel
theorem high_vec : ∀ i a, ¬i.val < 6 → known i a = true → a = 0 ∧ vt i a 0 = 1 ∧ vt i a 1 = 0 ∧ vt i a 2 = 0 := by decide +kernel
theorem not_known : ∀ i a, known i a = false → ¬i.val < 6 ∧ a ≠ 0 := by decide +kernel

theorem count_all : ((Finset.univ ×ˢ Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p => p.1 ≠ p.2 ∧ ¬mkT p.1 p.2).card = 62 := by decide +kernel
theorem count_eight : ∀ m : Fin 9, ((Finset.univ.erase m ×ˢ Finset.univ.erase m : Finset (Fin 9 × Fin 9)).filter fun p => p.1 ≠ p.2 ∧ ¬mkT p.1 p.2).card ≤ 50 := by decide +kernel
/-- The pairs of rays in contact between disjoint bases. -/
def pairsT : Finset (ℕ × ℕ) := ((Finset.univ : Finset ((Fin 9 × Fin 9) × (Fin 3 × Fin 3))).filter fun q => q.1.1 ≠ q.1.2 ∧ ¬shT q.1.1 q.1.2 ∧ op q.1.1 q.2.1 q.1.2 q.2.2 = true).image fun q => (min (cc q.1.1 q.2.1) (cc q.1.2 q.2.2), max (cc q.1.1 q.2.1) (cc q.1.2 q.2.2))
theorem mem_gen {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ] (A B C : (α × α) × (β × β) → Prop) [DecidablePred fun q => A q ∧ B q ∧ C q] (f : (α × α) × (β × β) → γ) (p : γ) :
    p ∈ ((Finset.univ.filter fun q => A q ∧ B q ∧ C q).image f) ↔ ∃ i j a b, A ((i, j), (a, b)) ∧ B ((i, j), (a, b)) ∧ C ((i, j), (a, b)) ∧ p = f ((i, j), (a, b)) := by
  refine Finset.mem_image.trans ⟨?_, ?_⟩
  · rintro ⟨⟨⟨i, j⟩, a, b⟩, h, rfl⟩
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 h
    exact ⟨i, j, a, b, h1, h2, h3, rfl⟩
  · rintro ⟨i, j, a, b, h1, h2, h3, rfl⟩
    exact ⟨((i, j), (a, b)), Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, rfl⟩
theorem mem_pairsT (p : ℕ × ℕ) : p ∈ pairsT ↔ ∃ i j a b, i ≠ j ∧ ¬shT i j ∧ op i a j b = true ∧ p = (min (cc i a) (cc j b), max (cc i a) (cc j b)) :=
  mem_gen (fun q => q.1.1 ≠ q.1.2) (fun q => ¬shT q.1.1 q.1.2) (fun q => op q.1.1 q.2.1 q.1.2 q.2.2 = true) _ p
theorem count_pairs : pairsT.card = 14 := by decide +kernel

end FourteenContacts
