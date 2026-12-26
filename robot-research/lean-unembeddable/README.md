Lean proof that the candidates are not embeddable
=================================================

A Lean 4 / Mathlib proof, written by an AI model, of the last step of the
search: **none of the 1622 graphs left over at 25, 26 and 27 rays is
embeddable** (31, 1067 and 524 graphs).  Read `Sines/Statement.lean` for
the definition and `Sines/Bound.lean` for the theorem
`candidates_not_embeddable`; the rest is proof and data.

![What the proof covers: the last step, not the search before it](../writeup/img/lean-last-step.svg)

Embeddable means: every vertex gets a line through the origin of R^3,
different vertices different lines, and the two ends of every edge are
orthogonal.  Further orthogonal pairs are allowed.

**What it does not prove: the bound 28.**  That also needs that the search
missed no graph.  `bound_of_searchComplete` derives the bound from that
assumption, which is called `SearchComplete` and is not proved.  It is
equivalent to the bound itself; [round 23](../notebook/23-sharper-rules.md)
lists what it hides.

How it works
------------

 * `Geometry.lean`: for rays p, q, r, t, each orthogonal to the next,
   cos^2(p,t) = sin^2(p,r) sin^2(q,t).  See
   [embeddability.md](../writeup/embeddability.md#4-products-of-sines);
   ZchengH20 published the method first.
 * `Checker.lean`, `Sound.lean`: a certificate says which of these
   relations to multiply.  The checker tests that the result is a product
   of numbers at most 1, one of them below 1, that should equal 1.
 * `Data/`: the certificates of 1618 graphs.
 * `Bases.lean`, `Small.lean`: the other four, by adding squared cosines:
   for any ray they add up to 1 over a base.
 * `Library.lean`, `Sparse.lean`: the same for graphs of the library that
   have a certificate, and for four sparse graphs of order 26.
 * `Real.lean`, `Controls.lean`, `Adversarial.lean`: controls.  Six real
   sets are proved embeddable, so the checker rejects every certificate
   for them.

![A graph on ten vertices refuted by multiplying three relations](../writeup/img/sine-proof.svg)

No `sorry`, no added axiom, no `native_decide`: `Sines.lean` checks the
axioms.  The certificates and the files in `Data/` were made by the
programs in `generators/`, which need not be trusted; they are kept for
reference and read files that are not in this repository.

Build: Lean `v4.34.0`, Mathlib `v4.34.0`; `lake exe cache get && lake build`;
the controls with `lake build Sines.Controls Sines.Adversarial`.
To replay the proofs with `leanchecker`, name one module at a time: the
prefix `Sines` loads all of them together and takes over 50 GB.
