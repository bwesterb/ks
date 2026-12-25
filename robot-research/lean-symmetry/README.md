Lean proof of the symmetry reduction
====================================

A Lean 4 / Mathlib proof, written by an AI model, of the lemma the
symmetric search (`../symmetric/`) relies on.  Read
`Symmetry/Statement.lean`; the rest is proof.

`symmetryReduction`: let S be a Kochen-Specker set with one vector per ray
and g an orthogonal map that permutes its rays, not all trivially.  Then S
contains a Kochen-Specker subset S' in which every vector has degree at
least 3 and lies in a base, with a permutation of S' of prime order p,
induced by a power of g, preserving orthogonality, whose non-fixed orbits
all have size p, with F fixed points where |S'| = F mod p, F <= 1 for odd
p and 3F <= |S'| + 2 for p = 2.

![Orbits and fixed rays of a rotation by 120 degrees and of a half-turn](../writeup/img/symmetries.svg)

So the classes (n, p, F) of the symmetric search are complete; since S'
may be smaller than S, excluding symmetric systems with n rays needs all
orders up to n.  No `sorry`, no added axiom, no `native_decide`
(`Axioms.lean` prints the axioms).  Not covered: that `kssym.cpp`
enumerates those classes correctly.

![The possible numbers of fixed rays for each prime p and 25 to 31 rays](../writeup/img/symmetry-classes.svg)

Build: Lean `v4.34.0`, Mathlib `v4.34.0`; `lake exe cache get && lake build`.
