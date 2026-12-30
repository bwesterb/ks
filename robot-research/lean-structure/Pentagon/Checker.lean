import Pentagon.Statement

/-!
# 008: a checker for sums of linear rules, with the new rows

The rows of the library `Linear` (base, right angle, ring of five at most 2), and
* `path`: `p ⊥ a ⊥ b ⊥ q`: `c(p,b) + c(p,q) + c(a,q) ≥ 1`;
* `five`: a tangent of 005 at `(P/d, Q/d)`, for the ring `a, b, c, d, e`, index 0 at `a`;
* `two`: the inequality of 010b for two rings with the common diagonal `b, e`.
A certificate is a list of rows with whole-number multipliers; accepted if every pair of rays that is not joined
gets a total `≥ 0` while the right sides add up to less than 0.
-/

namespace Pentagon

inductive Line
  | old (L : Linear.Line)
  /-- multiplier `m ≥ 0` -/
  | path (p a b q : ℕ) (m : ℕ)
  /-- multiplier `m ≥ 0`; the tangent at `p = P/D`, `q = Q/D` -/
  | five (a b c d e : ℕ) (P Q D : ℕ) (m : ℕ)
  /-- multiplier `m ≥ 0`; the rings `a, b, c, d, e` and `a', b, c', d', e` -/
  | two (a b c d e a' c' d' : ℕ) (m : ℕ)

/-- the row: pairs of rays with coefficients -/
def Line.terms : Line → List (ℕ × ℕ × ℤ)
  | .old L => L.pairs.map fun p => (p.1, p.2, 1)
  | .path p a b q _ => [(p, b, -1), (p, q, -1), (a, q, -1)]
  | .five a b c d e P Q D _ =>
    let c0 : ℤ := P ^ 2 * Q ^ 2
    let c2 : ℤ := Q * (Q + D) * D ^ 2
    let c3 : ℤ := P * (P + D) * D ^ 2
    let K : ℤ := 2 * P * Q ^ 2 * D + 2 * P ^ 2 * Q * D + 3 * P * Q * D ^ 2
    [(e, b, -(c0 + c2 + c3 + K)), (a, c, -(c3 + K)), (b, d, -(c0 + c2 + K)), (c, e, -(c0 + c3 + K)),
      (d, a, -(c2 + K))]
  | .two a b c d e a' c' d' _ =>
    [(e, b, -45), (a, c, -32), (b, d, -32), (c, e, -32), (d, a, -32),
      (a', c', -29), (b, d', -13), (c', e, -21), (d', a', -21)]

/-- the right side of the row -/
def Line.bound : Line → ℤ
  | .old (.row _ _ _ _ _) => 1
  | .old (.edge _ _ _ _) => 1
  | .old (.ring _ _ _ _ _ _) => 2
  | .path _ _ _ _ _ => -1
  | .five _ _ _ _ _ P Q D _ =>
    -(2 * (2 * P * Q ^ 2 * D + 2 * P ^ 2 * Q * D + 3 * P * Q * D ^ 2) +
      (P ^ 2 * Q ^ 2 + Q * (Q + D) * D ^ 2 + P * (P + D) * D ^ 2))
  | .two _ _ _ _ _ _ _ _ _ => -98

def Line.mult : Line → ℤ
  | .old L => L.mult
  | .path _ _ _ _ m => m
  | .five _ _ _ _ _ _ _ _ m => m
  | .two _ _ _ _ _ _ _ _ m => m

open Linear (joined Tree put mask) in
/-- are the listed pairs joined? -/
def Line.fits (n M : ℕ) : Line → Bool
  | .old L => L.fits n M
  | .path p a b q _ => joined n M p a && joined n M a b && joined n M b q
  | .five a b c d e P Q D _ => decide (0 < P) && decide (0 < Q) && decide (0 < D) &&
    (joined n M a b && joined n M b c && joined n M c d && joined n M d e && joined n M e a)
  | .two a b c d e a' c' d' _ =>
    (joined n M a b && joined n M b c && joined n M c d && joined n M d e && joined n M e a) &&
    (joined n M a' b && joined n M b c' && joined n M c' d' && joined n M d' e && joined n M e a')

open Linear (Tree put) in
/-- add `m` times the row -/
def addAll (n M : ℕ) (m : ℤ) : List (ℕ × ℕ × ℤ) → Tree → Option Tree
  | [], t => some t
  | p :: ps, t => match put n M p.1 p.2.1 (m * p.2.2) t with
    | some t' => addAll n M m ps t'
    | none => none

open Linear (Tree) in
def run (n M : ℕ) : List Line → Tree → ℤ → Option (Tree × ℤ)
  | [], t, r => some (t, r)
  | L :: Ls, t, r =>
    if L.fits n M then
      match addAll n M L.mult L.terms t with
      | some t' => run n M Ls t' (r + L.mult * L.bound)
      | none => none
    else none

/-- **The checker.** -/
def check (G : Ring.Graph) (C : List Line) : Bool :=
  G.edges.all (fun e => decide (e.1 < G.n ∧ e.2 < G.n)) &&
    match run G.n (Linear.mask G.n G.edges) C .nil 0 with
    | some (t, r) => t.nonneg && decide (r < 0)
    | none => false

/-- **Soundness**: an accepted certificate excludes even positions with coinciding rays. -/
def CheckSound : Prop := ∀ (G : Ring.Graph) (C : List Line), check G C = true → ¬Linear.Placeable G

/-- **The older rules**, for any table `c` of numbers in place of the squared cosines (008, "what was checked"):
base sums, right angles, paths, and for every ring of five different vertices `S ≤ 2` and `2 - S ≤ H(x)` for each
diagonal `x`. -/
structure OldRules (G : Ring.Graph) (c : ℕ → ℕ → ℝ) : Prop where
  symm : ∀ v w, c v w = c w v
  nonneg : ∀ v < G.n, ∀ w < G.n, 0 ≤ c v w
  le_one : ∀ v < G.n, ∀ w < G.n, c v w ≤ 1
  joined : ∀ v w, G.Adj v w → c v w = 0
  base : ∀ v < G.n, ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → v ≠ x → v ≠ y → v ≠ z →
    c v x + c v y + c v z = 1
  edge : ∀ v < G.n, ∀ a b, G.Adj a b → v ≠ a → v ≠ b → c v a + c v b ≤ 1
  path : ∀ p a b q, G.Adj p a → G.Adj a b → G.Adj b q → p ≠ b → p ≠ q → a ≠ q →
    1 ≤ c p b + c p q + c a q
  ring : ∀ r : Fin 5 → ℕ, Function.Injective r → (∀ i, G.Adj (r i) (r (i + 1))) →
    let x : Fin 5 → ℝ := fun i => c (r (i + 4)) (r (i + 1))
    0 ≤ defect x ∧ ∀ i, defect x ≤ H (x i)

end Pentagon
