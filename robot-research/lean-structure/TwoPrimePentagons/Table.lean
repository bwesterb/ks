import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# The finite list (math-model 110f, section 4), in the kernel
-/

namespace TwoPrimePentagons

/-- The 43 possible squared cosines with their labels (`A = 1`, `B = 5`, `C = 2`, `D = 6`, `W = 3`): exponents at most four. -/
def values : List (ℤ × ℚ) :=
  [(1, 1/50), (1, 4/125), (1, 49/625), (1, 1/10), (1, 1/5), (1, 289/1250), (1, 81/250), (1, 9/25), (1, 1/2), (1, 16/25), (1, 169/250), (1, 961/1250), (1, 4/5), (1, 9/10), (1, 576/625), (1, 121/125), (1, 49/50),
   (5, 1/81), (5, 5/54), (5, 1/6), (5, 4/9), (5, 5/9), (5, 5/6), (5, 49/54), (5, 80/81),
   (2, 2/27), (2, 1/9), (2, 1/3), (2, 32/81), (2, 49/81), (2, 2/3), (2, 8/9), (2, 25/27),
   (6, 1/25), (6, 96/625), (6, 27/125), (6, 2/5), (6, 3/5), (6, 98/125), (6, 529/625), (6, 24/25),
   (3, 1/4), (3, 3/4)]

/-- The twelve rows of the table, in word order. -/
def rows : List (List (ℤ × ℚ)) :=
  [[(1, 1/5), (1, 1/5), (5, 4/9), (1, 16/25), (5, 4/9)], [(1, 1/10), (5, 1/6), (6, 3/5), (3, 3/4), (2, 1/3)], [(1, 1/10), (2, 1/9), (1, 1/2), (1, 4/5), (5, 4/9)],
   [(1, 1/50), (2, 2/27), (6, 98/125), (5, 49/54), (1, 1/5)], [(5, 1/6), (1, 1/5), (1, 1/2), (2, 2/3), (6, 2/5)], [(5, 1/81), (1, 1/10), (2, 8/9), (2, 8/9), (1, 1/10)],
   [(2, 2/27), (1, 1/10), (5, 5/9), (5, 5/6), (6, 2/5)], [(2, 1/3), (2, 1/3), (6, 2/5), (5, 4/9), (6, 2/5)], [(2, 1/9), (3, 1/4), (2, 2/3), (2, 2/3), (3, 1/4)],
   [(6, 1/25), (5, 1/6), (1, 4/5), (1, 4/5), (5, 1/6)], [(6, 1/25), (2, 2/27), (1, 16/25), (2, 8/9), (2, 1/3)], [(3, 1/4), (2, 1/3), (1, 1/2), (1, 1/2), (2, 1/3)]]

/-- The five starting points and two directions of a cyclic word. -/
def turns {α : Type} (l : List α) : List (List α) := ((List.range 5).map fun i => l.rotate i) ++ ((List.range 5).map fun i => l.reverse.rotate i)

/-- The cyclic word is one of the twelve rows. -/
def InRows (l : List (ℤ × ℚ)) : Prop := ∃ r ∈ rows, l ∈ turns r
instance (l : List (ℤ × ℚ)) : Decidable (InRows l) := by unfold InRows; infer_instance

/-- The labels that a value can have. -/
def labels (t : ℚ) : List ℤ := (values.filter fun v => v.2 = t).map Prod.fst

/-- All pairs of consecutive values: if the other three values are on the list, the word is one of the twelve. -/
def check : Bool := values.all fun a => values.all fun b =>
  let k := (1 - a.2) * (1 - b.2)
  let c := (1 - a.2) * b.2 / (1 - k)
  let e := (1 - b.2) * a.2 / (1 - k)
  (labels c).all fun lc => (labels k).all fun lk => (labels e).all fun le => decide (InRows [a, b, (lc, c), (lk, k), (le, e)])

theorem check_true : check = true := by decide +kernel

theorem finite {a b c k e : ℤ × ℚ} (ha : a ∈ values) (hb : b ∈ values) (hc : c ∈ values) (hk : k ∈ values) (he : e ∈ values) (k1 : k.2 = (1 - a.2) * (1 - b.2)) (c1 : c.2 = (1 - a.2) * b.2 / (1 - k.2))
    (e1 : e.2 = (1 - b.2) * a.2 / (1 - k.2)) : InRows [a, b, c, k, e] := by
  have mem : ∀ {v : ℤ × ℚ}, v ∈ values → v.1 ∈ labels v.2 := fun {v} hv => List.mem_map.2 ⟨v, List.mem_filter.2 ⟨hv, by simp⟩, rfl⟩
  have h := check_true
  unfold check at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have := h a ha b hb c.1 (by rw [← k1, ← c1]; exact mem hc) k.1 (by rw [← k1]; exact mem hk) e.1 (by rw [← k1, ← e1]; exact mem he)
  rwa [← k1, ← c1, ← e1] at this

/-- The twelve rows have twelve different words except that two rows have the word `AABDC`; every row satisfies the recurrence and lies on the list. -/
theorem rows_good : rows.length = 12 ∧ (∀ r ∈ rows, ∀ v ∈ r, v ∈ values) ∧
    ∀ r ∈ rows, ∀ i ∈ List.range 5, (r.rotate i).head?.map Prod.snd = (((r.rotate (i + 3)).head?.map fun v => 1 - v.2).bind fun x => (r.rotate (i + 2)).head?.map fun v => x * (1 - v.2)) := by decide +kernel
end TwoPrimePentagons
