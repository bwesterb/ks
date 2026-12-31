import OrdinaryInteriors.Statement

/-! # Checking an arrangement (no classical decidability in this file, so that the kernel can compute) -/

namespace OrdinaryInteriors

variable {n : ℕ}

/-- The number of triples of the list that contain `i`. -/
def count (L : List (Finset (Fin n))) (i : Fin n) : ℕ := (L.filter fun t => decide (i ∈ t)).length

/-- `i` is an ordinary ray of the list without a mate in `t`. -/
def lone (L : List (Finset (Fin n))) (t : Finset (Fin n)) (i : Fin n) : Bool :=
  Nat.beq (count L i) 2 && L.all fun s => !decide (i ∈ s) || decide (∀ u ∈ s, u ∉ t)

/-- The ordinary rays of the list without a mate in `t`. -/
def off (L : List (Finset (Fin n))) (t : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (lone L t)

/-- What has to be checked for a list: twelve different triples, every ray in at most two, and a triple `t` of three ordinary rays with at most `m` ordinary
rays without a mate in it. -/
def Falls (L : List (Finset (Fin n))) (m : ℕ) : Prop :=
  L.Nodup ∧ L.length = 12 ∧ (∀ i, count L i ≤ 2) ∧ ∃ t ∈ L, (∀ i ∈ t, count L i = 2) ∧ (off L t).length ≤ m

instance (L : List (Finset (Fin n))) (m : ℕ) : Decidable (Falls L m) := by unfold Falls; infer_instance

set_option maxRecDepth 100000

/-! The table: the number of remaining edges is the minimum over the bases of three ordinary rays. -/

theorem fall0 : ∀ i ∈ lines0, Falls (line i) 0 := by decide +kernel
theorem fall1 : ∀ i ∈ lines1, Falls (line i) 1 ∧ ¬Falls (line i) 0 := by decide +kernel
theorem fall2 : ∀ i ∈ lines2, Falls (line i) 2 ∧ ¬Falls (line i) 1 := by decide +kernel
/-- The 33 others do not fall by this theorem, at any base. -/
theorem remaining_stay : ∀ i ∈ remaining, ¬Falls (line i) 2 := by decide +kernel
/-- The four lists are the numbers 1 to 53, each once. -/
theorem all_lines : (lines0 ++ lines1 ++ lines2 ++ remaining).Perm (List.range' 1 53) := by decide +kernel
theorem flat12_length : flat12.length = 53 := by decide +kernel
theorem trees_fall : ∀ L ∈ lines30, Falls L 0 := by decide +kernel

end OrdinaryInteriors
