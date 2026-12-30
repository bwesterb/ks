import Interval.Statement
import Ring.Statement

/-!
# Three halves: the certificate checker (definitions only)

`c v w` stands for `cos²` of the angle of the rays `v`, `w`.  A literal is `c v a` or `1 - c v a`.  An arc
is a step `value ≤ value`:
* `edge v a b`: `a - b` a right angle:  `c v a ≤ 1 - c v b`;
* `row v x y z`: `{x, y, z}` a base, `v - x` a right angle (touched):  `1 - c v y ≤ c v z`;
* `flip`: `c v a = c a v`.
Graphs, `Ring.Embeddable`: `lean-rules/Ring/Statement.lean` (distinct rays, right angles at least at
the listed edges).
-/

namespace Interval

structure Lit where
  v : ℕ
  a : ℕ
  /-- `true`: `c v a`; `false`: `1 - c v a` -/
  pos : Bool
deriving DecidableEq

inductive Arc
  | edge (v a b : ℕ)
  | row (v x y z : ℕ)
  | flip

/-- `a`, `b` are joined in the list `K`. -/
def joined (K : List (ℕ × ℕ)) (a b : ℕ) : Bool := K.contains (a, b) || K.contains (b, a)

/-- Follow one arc; `none` if it does not start at the literal or is not allowed. -/
def Arc.next (K : List (ℕ × ℕ)) (l : Lit) : Arc → Option Lit
  | .edge v a b => if l = ⟨v, a, true⟩ ∧ joined K a b then some ⟨v, b, false⟩ else none
  | .row v x y z =>
    if l = ⟨v, y, false⟩ ∧ joined K v x ∧ joined K x y ∧ joined K x z ∧ joined K y z then
      some ⟨v, z, true⟩ else none
  | .flip => some ⟨l.a, l.v, l.pos⟩

/-- The arcs form a chain from the first literal to the second. -/
def chain (K : List (ℕ × ℕ)) : List Arc → Lit → Lit → Bool
  | [], l, m => decide (l = m)
  | a :: as, l, m => match a.next K l with
    | some l' => chain K as l' m
    | none => false

/-- A chain from `1 - c v a` to `c v a`: so `c v a ≥ 1/2`. -/
def half (K : List (ℕ × ℕ)) (v a : ℕ) (as : List Arc) : Bool :=
  chain K as ⟨v, a, false⟩ ⟨v, a, true⟩

def base (K : List (ℕ × ℕ)) (x y z : ℕ) : Bool := joined K x y && joined K x z && joined K y z

/-- Why `c v x + c v y ≥ 1`. -/
inductive Why
  /-- a chain from `1 - c v x` to `c v y` -/
  | sum (as : List Arc)
  /-- both are at least 1/2 -/
  | halves (as bs : List Arc)

def Why.ok (K : List (ℕ × ℕ)) (v x y : ℕ) : Why → Bool
  | .sum as => chain K as ⟨v, x, false⟩ ⟨v, y, true⟩
  | .halves as bs => half K v x as && half K v y bs

inductive Cert
  /-- **three halves**: `v` is within 45 degrees of all rays of the base `x, y, z` -/
  | halves (v x y z : ℕ) (as bs cs : List Arc)
  /-- a ring of four `a - b - c - d - a` with `a ≠ c`, `b ≠ d` -/
  | square (a b c d : ℕ)
  /-- a right angle `v - z` with `c v z ≥ 1/2` -/
  | zeroHalf (v z : ℕ) (as : List Arc)
  /-- `{x, y, z}` a base, `c v x + c v y ≥ 1`: so `v - z` is a right angle; add it and go on -/
  | force (v x y z : ℕ) (w : Why) (rest : Cert)

def Cert.ok (n : ℕ) : Cert → List (ℕ × ℕ) → Bool
  | .halves v x y z as bs cs, K => base K x y z && half K v x as && half K v y bs && half K v z cs
  | .square a b c d, K => decide (a < n ∧ b < n ∧ c < n ∧ d < n ∧ a ≠ c ∧ b ≠ d) &&
      joined K a b && joined K b c && joined K c d && joined K d a
  | .zeroHalf v z as, K => joined K v z && half K v z as
  | .force v x y z w rest, K => base K x y z && w.ok K v x y && rest.ok n ((v, z) :: K)

/-- The checker: the edges are pairs of vertices, and the certificate is right. -/
def check (G : Ring.Graph) (C : Cert) : Bool :=
  G.edges.all (fun e => decide (e.1 < G.n ∧ e.2 < G.n)) && C.ok G.n G.edges

/-- **Soundness of THREE HALVES.** -/
def HalvesSound : Prop := ∀ (G : Ring.Graph) (C : Cert), check G C = true → ¬Ring.Embeddable G

end Interval
