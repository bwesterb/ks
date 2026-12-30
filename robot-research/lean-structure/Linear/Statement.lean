import Interval.Statement
import Ring.Statement

/-!
# The linear test: definitions and statements

`csq v w` (from `Interval/Statement.lean`) is `cos²` of the angle of two lines.
* ROW: `v` a ray, `x, y, z` a base: `csq v x + csq v y + csq v z = 1`;
* EDGE: `a, b` orthogonal: `csq v a + csq v b ≤ 1`;
* RING5: five rays, each orthogonal to the next, cyclically: the five `csq` of rays two apart add up to at most 2.
A certificate is a list of such lines with whole-number multipliers.  It is accepted if every pair of
rays that is not joined gets a total `≥ 0` while the right sides add up to less than 0.
-/

open scoped InnerProductSpace

namespace Linear

open TriangleRules Interval

/-- **RING5.** -/
def Ring5 : Prop :=
  ∀ a b c d e : E, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
    ⟪a, b⟫_ℝ = 0 → ⟪b, c⟫_ℝ = 0 → ⟪c, d⟫_ℝ = 0 → ⟪d, e⟫_ℝ = 0 → ⟪e, a⟫_ℝ = 0 →
    csq a c + csq b d + csq c e + csq d a + csq e b ≤ 2

/-! ### Certificates -/

inductive Line
  /-- `x, y, z` a base; any multiplier -/
  | row (v x y z : ℕ) (m : ℤ)
  /-- `a, b` joined; the multiplier is `m ≥ 0` -/
  | edge (v a b : ℕ) (m : ℕ)
  /-- a ring of five; the multiplier is `m ≥ 0` -/
  | ring (a b c d e : ℕ) (m : ℕ)

/-- The number of the pair `a, b` of vertices below `n`. -/
def key (n a b : ℕ) : ℕ := if a ≤ b then a * n + b else b * n + a

/-- The set of joined pairs as the binary digits of one number. -/
def mask (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: K => 2 ^ key n e.1 e.2 ||| mask n K

/-- Totals per pair: a binary tree; number `0` is the root, `2k+1` is `k` on the left, `2k+2` is `k` on
the right. -/
inductive Tree
  | nil
  | node (c : ℤ) (l r : Tree)

def Tree.top : Tree → ℤ
  | nil => 0
  | node c _ _ => c

def Tree.left : Tree → Tree
  | nil => nil
  | node _ l _ => l

def Tree.right : Tree → Tree
  | nil => nil
  | node _ _ r => r

/-- Add `m` at number `k`; the first argument bounds the depth. -/
def Tree.add : ℕ → Tree → ℕ → ℤ → Option Tree
  | 0, _, _, _ => none
  | f + 1, t, k, m =>
    if k = 0 then some (.node (t.top + m) t.left t.right)
    else if k % 2 = 1 then
      match Tree.add f t.left (k / 2) m with
      | some l => some (.node t.top l t.right)
      | none => none
    else
      match Tree.add f t.right (k / 2 - 1) m with
      | some r => some (.node t.top t.left r)
      | none => none

/-- No total is negative. -/
def Tree.nonneg : Tree → Bool
  | nil => true
  | node c l r => decide (0 ≤ c) && l.nonneg && r.nonneg

/-- `a`, `b` are vertices and joined. -/
def joined (n M a b : ℕ) : Bool := decide (a < n) && decide (b < n) && M.testBit (key n a b)

/-- Add `m` to the total of the pair `a, b`; nothing happens if it is joined, as `csq` is 0 there. -/
def put (n M a b : ℕ) (m : ℤ) (t : Tree) : Option Tree :=
  if a < n ∧ b < n then
    if M.testBit (key n a b) then some t else t.add 12 (key n a b) m
  else none

/-- Add `m` to several pairs. -/
def puts (n M : ℕ) (m : ℤ) : List (ℕ × ℕ) → Tree → Option Tree
  | [], t => some t
  | p :: ps, t => match put n M p.1 p.2 m t with
    | some t' => puts n M m ps t'
    | none => none

/-- Is the line about a base, a right angle, a ring of five? -/
def Line.fits (n M : ℕ) : Line → Bool
  | .row _ x y z _ => joined n M x y && joined n M x z && joined n M y z
  | .edge _ a b _ => joined n M a b
  | .ring a b c d e _ =>
    joined n M a b && joined n M b c && joined n M c d && joined n M d e && joined n M e a

def Line.pairs : Line → List (ℕ × ℕ)
  | .row v x y z _ => [(v, x), (v, y), (v, z)]
  | .edge v a b _ => [(v, a), (v, b)]
  | .ring a b c d e _ => [(a, c), (b, d), (c, e), (d, a), (e, b)]

def Line.mult : Line → ℤ
  | .row _ _ _ _ m => m
  | .edge _ _ _ m => m
  | .ring _ _ _ _ _ m => m

/-- The multiplier times the right side. -/
def Line.right : Line → ℤ
  | .row _ _ _ _ m => m
  | .edge _ _ _ m => m
  | .ring _ _ _ _ _ m => 2 * m

/-- Go through the lines; `r` is the sum of the right sides so far. -/
def run (n M : ℕ) : List Line → Tree → ℤ → Option (Tree × ℤ)
  | [], t, r => some (t, r)
  | L :: Ls, t, r =>
    if L.fits n M then
      match puts n M L.mult L.pairs t with
      | some t' => run n M Ls t' (r + L.right)
      | none => none
    else none

/-- **The checker.** -/
def check (G : Ring.Graph) (C : List Line) : Bool :=
  G.edges.all (fun e => decide (e.1 < G.n ∧ e.2 < G.n)) &&
    match run G.n (mask G.n G.edges) C .nil 0 with
    | some (t, r) => t.nonneg && decide (r < 0)
    | none => false

/-- Nonzero vectors, orthogonal at the listed edges.  Weaker than `Ring.Embeddable`: vectors of
different vertices may be parallel. -/
def Placeable (G : Ring.Graph) : Prop :=
  ∃ x : ℕ → E, (∀ i < G.n, x i ≠ 0) ∧ ∀ e ∈ G.edges, ⟪x e.1, x e.2⟫_ℝ = 0

/-- **Soundness**: an accepted certificate excludes even positions with coinciding rays. -/
def LinearSound : Prop := ∀ (G : Ring.Graph) (C : List Line), check G C = true → ¬Placeable G

/-- **Soundness**, in the words of the other checkers. -/
def LinearSoundEmb : Prop :=
  ∀ (G : Ring.Graph) (C : List Line), check G C = true → ¬Ring.Embeddable G

end Linear
