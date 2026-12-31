import SevenAndThree.Ring
import SevenAndThree.Cover

/-!
# 056bp24: the finite checks on the 21 old rays and on the shapes of a new base

Everything here is checked by the kernel; the meaning is in `Shapes.lean`.
-/

namespace SevenAndThree

/-- The exact coordinates of the old ray `i`. -/
def coord (i : ℕ) : Vec := coordList.getD i default
/-- Their residues. -/
def residue (i : ℕ) : Res := residues.getD i default
/-- Colours that do not select the old ray `i`. -/
def pal (i : ℕ) : ℕ := palList.getD i 0
/-- The old rays `i`, `j` are at a right angle. -/
def edge (i j : ℕ) : Bool := (adjacent.getD i 0).testBit j
/-- Some old ray is at a right angle to both. -/
def common (i j : ℕ) : Bool := (List.range 21).any fun o => edge o i && edge o j

/-! ### The old rays -/

/-- `n` is the residue of `a + b t + c t^2`. -/
def isResidue (n : ℕ) (p : Triple) : Bool := decide (((n : ℤ) - (p.1 + p.2.1 * rho + p.2.2 * rho ^ 2)) % modulus = 0)

theorem residue_ok : ∀ i : Fin 21, (isResidue (residue i).1 (coord i).1 && isResidue (residue i).2.1 (coord i).2.1 && isResidue (residue i).2.2 (coord i).2.2) = true := by decide +kernel

theorem edge_symm : ∀ i j : Fin 21, edge i j = edge j i := by decide +kernel
theorem edge_irrefl : ∀ i : Fin 21, edge i i = false := by decide +kernel

/-- Exactly the listed pairs are at a right angle. -/
theorem edge_dot : ∀ i j : Fin 21, edge i j = true ↔ dot (coord i) (coord j) = (0, 0, 0) := by decide +kernel

theorem not_edge : ∀ i j : Fin 21, edge i j = false → i ≠ j → dotN (residue i) (residue j) ≠ 0 := by decide +kernel

/-! ### The palette -/

/-- No colour selects two old rays at a right angle. -/
theorem pal_edge : ∀ i j : Fin 21, edge i j = true → ∀ c : Fin 24, (pal i).testBit c = true ∨ (pal j).testBit c = true := by decide +kernel

/-- An old ray that a colour does not select is at a right angle to a selected one. -/
theorem pal_mate : ∀ i : Fin 21, ∀ c : Fin 24, (pal i).testBit c = true → ∃ j : Fin 21, edge i j = true ∧ (pal j).testBit c = false := by decide +kernel

/-- Every colour hits every triangle of old rays: the seven bases and the four transverse triples. -/
theorem pal_hit : ∀ i j k : Fin 21, edge i j = true → edge i k = true → edge j k = true → ∀ c : Fin 24, (pal i).testBit c = false ∨ (pal j).testBit c = false ∨ (pal k).testBit c = false := by decide +kernel

/-- The colours are different. -/
theorem pal_diff : ∀ c d : Fin 24, (∀ i : Fin 21, (pal i).testBit c = (pal i).testBit d) → c = d := by decide +kernel

/-! ### Shapes -/

/-- The colours for which a ray with the residues `v` is certainly available. -/
def avail (v : Res) : ℕ → List Res → List ℕ → ℕ
  | acc, r :: L, a :: M => force (cond (Nat.beq (dotN v r) 0) (Nat.land acc a) acc) fun b => avail v b L M
  | acc, _, _ => acc

def okay (v : Res) : ℕ := avail v full residues palList

/-- The shape of a base with rays available for the colours `x`, `y`, `z`; the flags mark old rays. -/
def shape (x y z : ℕ) (a b c : Bool) : Shape :=
  let s := cond a 0 (Nat.land x (Nat.xor full (Nat.lor y z)))
  let s' := cond b 0 (Nat.land y (Nat.xor full (Nat.lor x z)))
  let s'' := cond c 0 (Nat.land z (Nat.xor full (Nat.lor x y)))
  (Nat.xor full (Nat.lor (Nat.lor x y) z), Nat.lor (Nat.lor s s') s'', [s, s', s''])

def forceRes {α : Type} (r : Res) (f : Res → α) : α := force r.1 fun a => force r.2.1 fun b => force r.2.2 fun c => f (a, b, c)
theorem forceRes_eq {α : Type} (r : Res) (f : Res → α) : forceRes r f = f r := by simp only [forceRes, force_eq]

/-- `Good` for the shape, with everything evaluated first. -/
def test (x y z : ℕ) (a b c : Bool) : Bool := force x fun x => force y fun y => force z fun z => Good (shape x y z a b c)
theorem test_eq (x y z : ℕ) (a b c : Bool) : test x y z a b c = Good (shape x y z a b c) := by simp only [test, force_eq]

/-- The base of `p`, the common perpendicular of `p` and `u`, and the third ray. -/
def frame (p : Res) (u : ℕ) (a : Bool) : Bool := forceRes p fun p => forceRes (crossN p (residue u)) fun q => test (okay p) (okay q) (okay (crossN p q)) a false false

/-- The old ray that excludes the combination `o`, `u`; 21 if there is none. -/
def hint1 (o u : ℕ) : ℕ := (hints1.getD o []).getD u 21
def hint2 (i j u : ℕ) : ℕ := ((hints2.lookup (i, j)).getD []).getD u 21

/-- Two old rays at a right angle. -/
theorem shapes_two : ∀ o q : Fin 21, edge o q = true → test (okay (residue o)) (okay (residue q)) (okay (crossN (residue o) (residue q))) true true (common o q) = true := by decide +kernel

/-- One old ray `o` and a new ray at a right angle to the old ray `u`. -/
theorem shapes_one : ∀ o u : Fin 21, (o = u ∨ edge u o = true ∨ common o u = true ∨ hint1 o u < 21) ∨ frame (residue o) u true = true := by decide +kernel

/-- One old ray, nothing else. -/
theorem shapes_own : ∀ o : Fin 21, test (okay (residue o)) (pal o) (pal o) true false false = true := by decide +kernel

/-- No old ray, one ray at a right angle to the old rays `i`, `j`; its mates have no old ray at a right angle. -/
theorem shapes_alone : ∀ i j : Fin 21, (j ≤ i ∨ common i j = true) ∨ test (okay (crossN (residue i) (residue j))) full full false false false = true := by decide +kernel

/-- The same, and another ray at a right angle to the old ray `u`. -/
theorem shapes_new : ∀ i j : Fin 21, (j ≤ i ∨ common i j = true) ∨ ∀ u : Fin 21, hint2 i j u < 21 ∨ frame (crossN (residue i) (residue j)) u false = true := by decide +kernel

/-- `pal i`, and all colours for 21. -/
def pal' (i : ℕ) : ℕ := cond (Nat.ble 21 i) full (pal i)

/-- Two targets may occur in one base with single right angles. -/
def fits (i j : ℕ) : Bool := Nat.ble 21 j || (!Nat.beq i j && !edge i j)

/-- Single right angles to at most three old rays, different and not at right angles to each other. -/
theorem shapes_single : ∀ i j : Fin 22, (j < i ∨ fits i j = false) ∨ ∀ k : Fin 22, (k < j ∨ fits i k = false ∨ fits j k = false) ∨ test (pal' i) (pal' j) (pal' k) false false false = true := by decide +kernel

/-! ### The hints are right -/

/-- `o` is at a right angle to `p`, and to `u` or to the common perpendicular of `p` and `u`. -/
def excluded (o : ℕ) (p : Vec) (u : ℕ) : Bool := decide (dot (coord o) p = (0, 0, 0)) && (edge o u || decide (dot (coord o) (cross p (coord u)) = (0, 0, 0)))

theorem hint1_ok : ∀ o u : Fin 21, hint1 o u < 21 → excluded (hint1 o u) (coord o) u = true := by decide +kernel
theorem hint2_ok : ∀ i j : Fin 21, (j ≤ i ∨ common i j = true) ∨ ∀ u : Fin 21, hint2 i j u < 21 → excluded (hint2 i j u) (cross (coord i) (coord j)) u = true := by decide +kernel

end SevenAndThree
