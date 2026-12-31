import ThreeSquares.Statement

/-!
# Definitions for 057zzaj: signs and magnitudes along paths

No proofs in this file.  From `ThreeSquares.Statement` (package S1) come `g6Graph s`, the graph of
a graph6 string, and `NotEmbeddable s`: there are no nonzero vectors of ℝ³ on different lines, one
for every vertex, with joined vertices orthogonal (further right angles are allowed).
-/

open scoped InnerProductSpace

namespace PathSigns

open TriangleRules ThreeSquares

/-- `det (a, x, b)`: the wedge of `a` and `b` at the middle vertex `x`. -/
def W (a x b : E) : ℝ :=
  a 0 * (x 1 * b 2 - x 2 * b 1) - a 1 * (x 0 * b 2 - x 2 * b 0) + a 2 * (x 0 * b 1 - x 1 * b 0)

variable {V : Type*}

/-- Three edges `p a`, `a b`, `b q`, with no step taken straight back.  `p = q` is allowed. -/
structure Walk (G : SimpleGraph V) (p a b q : V) : Prop where
  pa : G.Adj p a
  ab : G.Adj a b
  bq : G.Adj b q
  pb : p ≠ b
  aq : a ≠ q

/-- **The affine system of section 1** over the field with two elements.  `w x a b` is the sign bit
of the wedge `a, x, b`, and `d p q` the sign bit of the dot product of `p` and `q`.
Eliminating `d` gives the equations of the text ("equate all products with the same endpoints").
No assumption on four-cycles is needed: the wedge carries its middle vertex. -/
structure SignSystem (G : SimpleGraph V) (d : V → V → ZMod 2) (w : V → V → V → ZMod 2) : Prop where
  /-- Reversing a wedge changes its sign. -/
  reverse : ∀ x a b, G.Adj x a → G.Adj x b → a ≠ b → w x b a = w x a b + 1
  symm : ∀ p q, d p q = d q p
  /-- A closed walk has product `+1`. -/
  closed : ∀ p, d p p = 0
  path : ∀ p a b q, Walk G p a b q → d p q = w a p b + w b a q

/-- **The test of section 3**: over no edge `u v` and base `a b c` are the three products of signs
equal, when all six dot products are ends of walks. -/
def EdgeTest (G : SimpleGraph V) (d : V → V → ZMod 2) : Prop :=
  ∀ u v a b c, G.Adj u v → G.Adj a b → G.Adj a c → G.Adj b c →
    (∀ z, z = a ∨ z = b ∨ z = c → (∃ s t, Walk G u s t z) ∧ ∃ s t, Walk G v s t z) →
    ¬(d u a + d v a = d u b + d v b ∧ d u b + d v b = d u c + d v c)

/-- **The system of section 4**, for logarithms of magnitudes: `l x a b = log |W(a, x, b)|`,
`e p q = log |p · q|`. -/
structure SizeSystem (G : SimpleGraph V) (e : V → V → ℝ) (l : V → V → V → ℝ) : Prop where
  reverse : ∀ x a b, l x b a = l x a b
  symm : ∀ p q, e p q = e q p
  closed : ∀ p, e p p = 0
  nonpos : ∀ x a b, G.Adj x a → G.Adj x b → a ≠ b → l x a b ≤ 0
  /-- A wedge inside a base has magnitude 1. -/
  base : ∀ x a b, G.Adj x a → G.Adj x b → G.Adj a b → l x a b = 0
  /-- Not two neighbours of `x` orthogonal to a third one. -/
  once : ∀ x a b c, G.Adj x a → G.Adj x b → G.Adj x c → a ≠ b → a ≠ c → b ≠ c → ¬(l x a b = 0 ∧ l x a c = 0)
  path : ∀ p a b q, Walk G p a b q → e p q = l a p b + l b a q

/-! ### Graph6 strings from numbers

A string literal is slow to read in the kernel, so the long lists hold numbers: the characters
after the first one, minus 63, as digits in base 64. -/

/-- The last `m` digits in base 64 of `bits`, as characters. -/
def g6Chars : ℕ → ℕ → List Char → List Char
  | 0, _, l => l
  | m + 1, bits, l => g6Chars m (bits / 64) (Char.ofNat (bits % 64 + 63) :: l)

/-- The graph6 string with `n` vertices, `m` further characters and these digits. -/
def g6Of (n m bits : ℕ) : String := String.ofList (Char.ofNat (n + 63) :: g6Chars m bits [])

/-- The graph with `n` vertices and these `len` binary digits, as in `g6Graph`. -/
def digitGraph (n len bits : ℕ) : SimpleGraph (Fin n) where
  Adj v w := v ≠ w ∧ bitAt len bits (place (min v.val w.val) (max v.val w.val)) = true
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [min_comm, max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end PathSigns
