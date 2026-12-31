import EightPairs.Statement

/-!
# Any ten rays that meet every base determine a system of 29 rays: definitions (math-model 059c)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

The process (`Recovered`, `reached`, `Order`) is that of `SevenPairs` (059): start with a set of rays, add every ray at a right angle to two
different rays that are there.  `RayCritical`, `MeetsBases`, `ForcedZeroRule` as there.  From `EightPairs` (059b), all about finite
graphs: `joined R G h` (the whole graph: `R` on the known rays, `G` on the rays outside, each outside ray `v` joined to its normal `h v`), `InTriangle`,
`core R` (the rays in triangles of `R`), `Colours R c` (`c` is the set of the 1s of a colouring), `Built` (the graphs made by the generator of 051g), `SignsFit`.

This file describes, in terms of finite graphs only, what the program `nine.py` / `eight.cpp` of the text has to show, for any number `k` of
pairs outside.  The text is `k = 9`.
-/

open OneCut EightPairs

namespace TenDetermine

/-! ### The cases of the search -/

/-- **Independent representatives**: a set without joined vertices that contains `v` or `mu v` for every outside ray `v` whose normal is not in `c`.
(In the words of the text: the set `c` of terminals is *successful*.) -/
def Represented {N P : Type} (G : SimpleGraph P) (mu : P → P) (h : P → N) (c : Set N) : Prop :=
  ∃ T : Set P, (∀ v ∈ T, ∀ w ∈ T, ¬G.Adj v w) ∧ ∀ v, h v ∉ c → v ∈ T ∨ mu v ∈ T

/-- **A case** with `k` pairs: a graph `G` on the `2 k` outside rays `v`, `mu v`, a graph `R` on the `n` other rays, and the normals `h`. -/
structure Case (k : ℕ) {n : ℕ} (R : SimpleGraph (Fin n)) (G : SimpleGraph (Fin (2 * k))) (mu : Fin (2 * k) → Fin (2 * k))
    (h : Fin (2 * k) → Fin n) : Prop where
  /-- no triangle outside -/
  tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a
  /-- the pairs form a perfect matching of `G`, and both rays of a pair have the same normal -/
  adj : ∀ v, G.Adj v (mu v)
  inv : ∀ v, mu (mu v) = v
  normal : ∀ v, h (mu v) = h v
  /-- no ring of four in the whole graph -/
  square : NoSquare (joined R G h)
  /-- at least three neighbours each in the whole graph -/
  degree : ∀ p, 3 ≤ {q | (joined R G h).Adj p q}.ncard
  /-- at least eleven triangles in the whole graph, `k` of them at the pairs (nine pairs: at least two in `R`) -/
  bases : 11 ≤ k + {t : Finset (Fin n) | R.IsNClique 3 t}.ncard
  /-- a ray in no base of `R` is a normal -/
  terminal : ∀ a, InTriangle R a ∨ ∃ v, h v = a
  /-- each ray of `R` is 1 in some colouring of `R` -/
  one : ∀ a, ∃ c, Colours R c ∧ a ∈ c
  /-- **no colouring of the whole graph**: whatever colouring of `R` is taken, the pairs whose normals are 0 have no independent representatives -/
  blocked : ∀ c, Colours R c → ¬Represented G mu h c

/-! ### The order in which the first generator builds the outside graph -/

/-- The labels of `G` are in the order of the first generator: vertex `i` (numbers from 0), when it is added to the `i` vertices before it, has
the least number `d` of neighbours at that moment, and `d ^ 2 ≤ i`.  (So `d ≤ 3` for the first sixteen vertices and `d ≤ 4` for the next nine.) -/
def InOrder {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∀ i, {u | u ≤ i ∧ G.Adj i u}.ncard ^ 2 ≤ i.val ∧ ∀ j ≤ i, {u | u ≤ i ∧ G.Adj i u}.ncard ≤ {u | u ≤ i ∧ G.Adj j u}.ncard

/-! ### Squared cosines -/

/-- **Squared cosines exist**: the conditions of the interval test (`squared_intervals.hpp`, 028).  `p a b` stands for the squared cosine of
the angle between `a` and `b`.  The program shows that there are no such numbers by dividing the intervals. -/
def CosinesFit {W : Type} (X : SimpleGraph W) : Prop :=
  ∃ p : W → W → ℝ, (∀ a b, p a b = p b a) ∧ (∀ a b, 0 ≤ p a b ∧ p a b ≤ 1) ∧ (∀ a b, X.Adj a b → p a b = 0) ∧
    -- with the three rays of a base, and with two rays at a right angle
    (∀ a b c u, X.Adj a b → X.Adj a c → X.Adj b c → p u a + p u b + p u c = 1) ∧
    (∀ a b u, X.Adj a b → p u a + p u b ≤ 1) ∧
    -- three right angles in a row, `a - b - c - d`
    ∀ a b c d, X.Adj a b → X.Adj b c → X.Adj c d → a ≠ c → b ≠ d → p a d = (1 - p a c) * (1 - p b d)

/-! ### The search -/

/-- **What a search has to show** for `k` pairs outside and at most `N` other rays: *in no case are there both signs and squared cosines that fit*.
All cases, `G` labelled in the order of the first generator, the core built by the second one. -/
def Refuted (k N : ℕ) : Prop :=
  ∀ n ≤ N, ∀ (R : SimpleGraph (Fin n)) (G : SimpleGraph (Fin (2 * k))) (mu : Fin (2 * k) → Fin (2 * k)) (h : Fin (2 * k) → Fin n),
    InOrder G → Built (core R) → Case k R G mu h → ¬(SignsFit (joined R G h) ∧ CosinesFit (joined R G h))

/-- **The search of the text**, the only new hypothesis: nine pairs outside, at most twelve other rays.  Here it is only ever a hypothesis. -/
def NineSearch : Prop := Refuted 9 12

end TenDetermine
