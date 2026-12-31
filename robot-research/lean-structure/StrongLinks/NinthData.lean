import StrongLinks.Statement

/-!
# The integer checks of 056bp29, section 5: definitions

Vectors are triples of integers, the metric is `g`.  `force` makes the kernel evaluate numbers before they are used.
-/

namespace StrongLinks

/-- Integer coordinates. -/
abbrev Tri := ℤ × ℤ × ℤ

/-- `f n`, with `n` evaluated first. -/
def forceN {α : Type} (n : ℕ) (f : ℕ → α) : α := match n with
  | 0 => f 0
  | k + 1 => f (k + 1)
theorem forceN_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceN n f = f n := by cases n <;> rfl
def forceZ {α : Type} (z : ℤ) (f : ℤ → α) : α := match z with
  | Int.ofNat n => forceN n fun n => f (Int.ofNat n)
  | Int.negSucc n => forceN n fun n => f (Int.negSucc n)
theorem forceZ_eq {α : Type} (z : ℤ) (f : ℤ → α) : forceZ z f = f z := by
  rcases z with n | n <;> simp only [forceZ, forceN_eq]
def force3 {α : Type} (p : Tri) (f : Tri → α) : α := forceZ p.1 fun a => forceZ p.2.1 fun b => forceZ p.2.2 fun c => f (a, b, c)
theorem force3_eq {α : Type} (p : Tri) (f : Tri → α) : force3 p f = f p := by simp only [force3, forceZ_eq]
def isZ (z : ℤ) : Bool := match z with
  | Int.ofNat n => Nat.beq n 0
  | Int.negSucc _ => false
theorem isZ_iff (z : ℤ) : isZ z = true ↔ z = 0 := by
  rcases z with n | n
  · change Nat.beq n 0 = true ↔ Int.ofNat n = 0
    rw [Nat.beq_eq]; exact Int.natCast_eq_zero.symm
  · exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (Int.negSucc_ne_zero n)⟩

def gT : Fin 2 → Tri := ![(1, 2, 2), (2, 2, 1)]
def dotT (g p q : Tri) : ℤ := g.1 * p.1 * q.1 + g.2.1 * p.2.1 * q.2.1 + g.2.2 * p.2.2 * q.2.2
/-- `p` times the metric. -/
def low (g p : Tri) : Tri := (g.1 * p.1, g.2.1 * p.2.1, g.2.2 * p.2.2)
def dot3 (p q : Tri) : ℤ := Int.add (Int.add (Int.mul p.1 q.1) (Int.mul p.2.1 q.2.1)) (Int.mul p.2.2 q.2.2)
def det (a b c d : ℤ) : ℤ := Int.sub (Int.mul a b) (Int.mul c d)
/-- The common perpendicular of `p` and `q`, from their lowered forms. -/
def cross3 (p q : Tri) : Tri := (det p.2.1 q.2.2 p.2.2 q.2.1, det p.2.2 q.1 p.1 q.2.2, det p.1 q.2.1 p.2.1 q.1)
def zeroT (p : Tri) : Bool := isZ p.1 && isZ p.2.1 && isZ p.2.2

/-- The coordinates of both patterns as lists. -/
def rows : Fin 2 → List Tri :=
  ![[(0, 1, 1), (1, -1, 1), (4, 1, -1), (0, 1, -1), (4, 1, 1), (1, -1, -1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 1, -1), (2, -3, -1), (1, 0, 1), (2, 0, -1), (1, 1, 1), (2, -3, 2), (2, -1, 3), (2, -1, -1), (1, 1, 0), (4, 3, 1), (1, 0, -2), (4, -3, 1), (1, 1, 3), (2, 2, -1), (2, -1, 0)],
    [(0, 1, 1), (1, -1, 2), (3, 1, -2), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, -2), (1, 0, 1), (1, -3, -2), (1, 1, 0), (1, -1, 4), (1, -1, -1), (0, 1, -2), (1, -2, -2), (3, 1, 1), (2, -1, 2), (1, 0, -2), (1, 3, 1), (1, 1, 4), (1, -1, 0), (1, 1, -1), (1, -3, 0), (3, 1, 4), (3, 1, -5)]]

/-- The number of members of `L` at a right angle to `p`. -/
def cnt (p : Tri) : List Tri → ℕ
  | [] => 0
  | q :: L => forceN (cnt p L) fun n => cond (isZ (dot3 p q)) (Nat.succ n) n

/-- `p` is on the line of a member of `L`. -/
def oldT (p : Tri) : List Tri → Bool
  | [] => false
  | q :: L => cond (zeroT (cross3 p q)) true (oldT p L)

/-- The number of old rays at a right angle, 0 for an old ray (looked up only from two on). -/
def newCnt (L : List Tri) (g p : Tri) : ℕ := force3 (low g p) fun p' => forceN (cnt p' L) fun c => cond (Nat.ble c 1) c (cond (oldT p L) 0 c)

/-- The second new ray `u` and the third ray, when `p` is new with `c` old rays at right angles, and `u` is at a right angle to `p` and an old ray. -/
def goodPair (L : List Tri) (g p' : Tri) (c : ℕ) (u : Tri) : Bool :=
  !zeroT u && force3 (low g u) fun u' => force3 (cross3 p' u') fun w => !zeroT w && Nat.ble (Nat.add (Nat.add c (newCnt L g u)) (newCnt L g w)) 5

/-- The check for a ray `p` with two old rays at right angles. -/
def goodPole (L : List Tri) (g p : Tri) : Bool :=
  cond (oldT p L) true (force3 (low g p) fun p' => forceN (cnt p' L) fun c => Nat.ble c 3 && L.all fun q => force3 (cross3 p' (low g q)) fun u => goodPair L g p' c u)

/-- One pair of old rays `p`, `q`; `before` are the rays before `q`.  The common perpendicular is checked at the first two old rays at right angles to it. -/
def pairOK (L before : List Tri) (g p q : Tri) : Bool := force3 (cross3 (low g p) (low g q)) fun u => !zeroT u && force3 (low g u) fun u' => (Nat.ble 2 (cnt u' before) || goodPole L g u)

/-- The pairs with the second ray at place `n`. -/
def stepOK (m : Fin 2) (n : ℕ) : Bool := ((rows m).take n).all fun p => pairOK (rows m) ((rows m).take n) (gT m) p ((rows m).getD n (0, 0, 0))

end StrongLinks
