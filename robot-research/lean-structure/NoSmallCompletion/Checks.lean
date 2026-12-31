import NoSmallCompletion.Table

/-! # What the kernel checks about the tables -/

open scoped InnerProductSpace
open TriangleRules NineTriples

namespace NoSmallCompletion

set_option maxRecDepth 100000

/-- Rounded inner product. -/
def gg (t : ℕ) (i j : Fin 26) : ℤ := ((t / 2 ^ (96 * (26 * i.val + j.val)) % 2 ^ 96 : ℕ) : ℤ) - 2 ^ 95

def close (C : Case) (t : ℕ) : Prop := ((List.finRange 26).all fun i => (List.finRange 26).all fun j =>
  Quint.isPos C.l (Quint.add (Quint.scale (2 ^ 20) (C.ip i j)) ⟨1 - gg t i j, 0, 0, 0, 0⟩) &&
    Quint.isPos C.l (Quint.add (Quint.scale (-2 ^ 20) (C.ip i j)) ⟨1 + gg t i j, 0, 0, 0, 0⟩)) = true

/-- Error of a product of three rounded numbers. -/
def er3 (a b c : ℤ) : ℤ := (|a| + 1) * (|b| + 1) * (|c| + 1) - |a| * |b| * |c|

def thirdT (t : ℕ) (e : Fin 22) (b : Fin 26) : Bool :=
  let p := ae e; let q := be e
  b == p || b == q || (e == 3 && b == 21) ||
    decide (er3 (gg t b b) (gg t p p) (gg t q q) + er3 (gg t b p) (gg t b p) (gg t q q) + er3 (gg t b q) (gg t b q) (gg t p p) <
      |gg t b b * gg t p p * gg t q q - gg t b p * gg t b p * gg t q q - gg t b q * gg t b q * gg t p p|)

/-- The pair of supports is in the list, for the placement `κ`. -/
def listed (κ : Bool) (p q r s : Fin 26) : Bool := (List.finRange 24).any fun i => kind i == κ && ((bA i 0 == p || bA i 1 == p || bA i 2 == p) &&
  ((bA i 0 == q || bA i 1 == q || bA i 2 == q) && ((bB i 0 == r || bB i 1 == r || bB i 2 == r) && (bB i 0 == s || bB i 1 == s || bB i 2 == s))))

def pairsC (κ : Bool) (t : ℕ) (n : ℕ) : Prop := (((npl.drop (46 * n)).take 46).all fun a => npl.all fun b =>
  decide (|gg t a.1 b.1| + |gg t a.2 b.2| + |gg t a.1 b.2| + |gg t a.2 b.1| + 2 < |gg t a.1 b.1 * gg t a.2 b.2 - gg t a.1 b.2 * gg t a.2 b.1|) ||
    listed κ a.1 a.2 b.1 b.2) = true

theorem closeR : close caseR tableR := by unfold close; decide +kernel
theorem closeS : close caseS tableS := by unfold close; decide +kernel

theorem thirdR : ∀ e b, thirdT tableR e b = true := by decide +kernel
theorem thirdS : ∀ e b, thirdT tableS e b = true := by decide +kernel

theorem npl_spec : ∀ p q : Fin 26, p < q → (∃ k, G26.Adj k p ∧ G26.Adj k q) ∨ npl.contains (p, q) = true := by decide +kernel

end NoSmallCompletion
