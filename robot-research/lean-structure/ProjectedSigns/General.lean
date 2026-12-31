import Mathlib.Tactic

/-! The three identities behind the rules, over any commutative ring: `K` can be any field, also without an order. -/

namespace ProjectedSigns.General

variable {K : Type*} [CommRing K]

def ip (a b : Fin 3 → K) : K := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
def det (p a b : Fin 3 → K) : K := p 0 * (a 1 * b 2 - a 2 * b 1) + p 1 * (a 2 * b 0 - a 0 * b 2) + p 2 * (a 0 * b 1 - a 1 * b 0)

/-- Formula (2) of 056ap: `a ⊥ i ⊥ j ⊥ b`. -/
theorem walk (p a i j b : Fin 3 → K) (ai : ip a i = 0) (ij : ip i j = 0) (jb : ip j b = 0) :
    det p a j * det p i b = ip a b * (ip p i * ip p j) := by
  have key : det p a j * det p i b = ip p p * (ip a i * ip j b - ip a b * ip i j) - ip p i * (ip p a * ip j b - ip a b * ip p j)
      + ip p b * (ip p a * ip i j - ip a i * ip p j) := by simp only [det, ip]; ring
  rw [key, ai, ij, jb]; ring

/-- Three neighbours: the sum is a determinant, zero if `a`, `b`, `c` lie in a plane. -/
theorem three (p a b c z : Fin 3 → K) : det p b c * ip a z + det p c a * ip b z + det p a b * ip c z = det a b c * ip p z := by
  simp only [det, ip]; ring

/-- Four directions. -/
theorem four (p a b c d : Fin 3 → K) : det p a b * det p c d - det p a c * det p b d + det p a d * det p b c = 0 := by
  simp only [det]; ring

end ProjectedSigns.General
