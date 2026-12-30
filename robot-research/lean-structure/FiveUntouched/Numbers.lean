import FiveUntouched.Values
import FiveUntouched.Board

/-!
# The two statements about numbers

`c 0 ≥ c 1 ≥ c 2 > 0` with sum 1 are the squared heights of an untouched base.  In the order `o, o+1, o+2` the
letters 0, 1, 2 have squared lengths `(1 - c)/c` and squared cosines `dc`; letter 3 is the line of one more
horizontal ray, at the place `x` (`0 < x < 1`) in the gap `g`.  `N i s` is the number of free rays on the six
lines, `N3 s` on the two extra lines.  `Words` says: every choice of roots has a word (`Run`).
-/

open Classical

namespace FiveUntouched

/-- Squared length of the orbit slopes of a letter. -/
noncomputable def hn (c : Fin 3 → ℝ) (o : Fin 3) (l : Fin 4) : ℝ := (1 - c (idx o l)) / c (idx o l)

/-- Common denominator of the extra squared cosines (`u = g+1`, `w = g+2`). -/
noncomputable def den (c : Fin 3 → ℝ) (g : Fin 3) (x : ℝ) : ℝ := c g + x ^ 2 * (c (g + 1) * c (g + 2))

/-- Squared cosine of the extra direction with the line of `P t` (`p = 0`) or `J (P t)` (`p = 1`). -/
noncomputable def ang (c : Fin 3 → ℝ) (g : Fin 3) (x : ℝ) (t : Fin 3) (p : Fin 2) : ℝ :=
  if t = g + 1 then
    (if p = 1 then c g / den c g x else x ^ 2 * (c (g + 1) * c (g + 2)) / den c g x)
  else if t = g + 2 then
    (if p = 0 then (c g + x * (c (g + 1) * c (g + 2))) ^ 2 / ((1 - c (g + 1)) * (1 - c (g + 2)) * den c g x)
      else (1 - x) ^ 2 * (c (g + 1) * c (g + 2) * c g) / ((1 - c (g + 1)) * (1 - c (g + 2)) * den c g x))
  else
    (if p = 0 then (1 - x * c (g + 1)) ^ 2 * (c (g + 2) * c g) / ((1 - c (g + 1)) * (1 - c g) * den c g x)
      else c (g + 1) * (c g + x * c (g + 2)) ^ 2 / ((1 - c (g + 1)) * (1 - c g) * den c g x))

/-- Quarter-turns of the extra line in the order `o`; two places (`side`) if `g = o + 1`. -/
def shift (o g : Fin 3) (side : Fin 2) : Fin 4 := if g = o + 2 then 1 else if g = o then 0 else if side = 1 then 3 else 2

/-- Squared cosines of two letters. -/
noncomputable def dc (c : Fin 3 → ℝ) (g : Fin 3) (x : ℝ) (side : Fin 2) (o : Fin 3) (l l' : Fin 4) : ℝ :=
  if l = 3 then ang c g x (idx o l') (par (turns 0 l' - shift o g side))
  else if l' = 3 then ang c g x (idx o l) (par (turns 0 l - shift o g side))
  else if (l = 0 ∧ l' = 1) ∨ (l = 1 ∧ l' = 0) then c (o + 2) / ((1 - c o) * (1 - c (o + 1)))
  else if (l = 0 ∧ l' = 2) ∨ (l = 2 ∧ l' = 0) then c o * c (o + 2) / ((1 - c o) * (1 - c (o + 2)))
  else c o / ((1 - c (o + 1)) * (1 - c (o + 2)))

/-- Roots: letter 1 with both signs; choices 0 and 1: letter 0, letter 2 with both signs; choices 2 and 3:
letters 0 and 2, both positive, both negative. -/
def Al (ρ l : Fin 4) (σ : Bool) : Prop :=
  l = 1 ∨ (ρ = 0 ∧ l = 0) ∨ (ρ = 1 ∧ l = 2) ∨ (ρ = 2 ∧ (l = 0 ∨ l = 2) ∧ σ = true) ∨
    (ρ = 3 ∧ (l = 0 ∨ l = 2) ∧ σ = false)

/-- Every choice of roots has a word. -/
def Words (half on3 : Prop) (g : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → ℝ) (m : Fin 4 → ℝ → ℕ) : Prop :=
  ∀ ρ : Fin 4, (half → ρ = 2 ∨ ρ = 3) → ∃ (a z : Fin 4) (σ : Bool) (L : List (Fin 4)),
    (∀ l ∈ L, l ≠ 3 ∨ on3) ∧ Al ρ a σ ∧ Al ρ z (!σ) ∧ Run g D m σ z (g a) a true L

/-- Squared heights in order. -/
structure Heights (c : Fin 3 → ℝ) : Prop where
  pos : ∀ i, 0 < c i
  sum : c 0 + c 1 + c 2 = 1
  le1 : c 1 ≤ c 0
  le2 : c 2 ≤ c 1

/-- The words at one order and orientation, and the numbers of free rays. -/
structure Lines (c : Fin 3 → ℝ) (N : Fin 3 → Fin 2 → ℕ) (o : Fin 3) (e : Fin 2) (m : Fin 4 → ℝ → ℕ) : Prop where
  bound : ∀ l : Fin 4, l ≠ 3 → ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ N (idx o l) (par (turns (e.castLE (by norm_num)) l))
  half : c 0 = 1 / 2 → ∀ l : Fin 4, l ≠ 3 → idx o l = 0 → m l 1 = 0

/-- **Numbers, no further pair**: twelve free rays are needed. -/
def CheckA : Prop :=
  ∀ (c : Fin 3 → ℝ) (N : Fin 3 → Fin 2 → ℕ), Heights c →
    (∀ (o : Fin 3) (e : Fin 2), (c 0 = 1 / 2 → o ≠ 2) →
      ∃ m, Lines c N o e m ∧ Words (c 0 = 1 / 2) False (hn c o) (dc c 0 0 0 o) m) →
    12 ≤ ∑ i, ∑ s, N i s

/-- **Numbers, one further pair**: ten free rays are needed. -/
def CheckB : Prop :=
  ∀ (c : Fin 3 → ℝ) (g : Fin 3) (x : ℝ) (N : Fin 3 → Fin 2 → ℕ) (N3 : Fin 2 → ℕ) (M : Fin 2 → ℝ → ℕ),
    Heights c → 0 < x → x < 1 → (∀ s, 2 ≤ N3 s) → (∀ s (Z : Finset ℝ), ∑ X ∈ Z, M s X ≤ N3 s) →
    (∀ (o : Fin 3) (e : Fin 2) (side : Fin 2), (c 0 = 1 / 2 → o ≠ 2) →
      ∃ m, Lines c N o e m ∧
        ((∀ X, m 3 X = M (par (e.castLE (by norm_num) + shift o g side)) X) ∨
          ∀ X, m 3 X = M (par (e.castLE (by norm_num) + shift o g side)) X⁻¹) ∧
        Words (c 0 = 1 / 2) True (hn c o) (dc c g x side o) m) →
    10 ≤ (∑ i, ∑ s, N i s) + ∑ s, N3 s

end FiveUntouched
