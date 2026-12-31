# What the OpenAI mathematics papers give the real KS problem

I checked the [catalogue](https://github.com/openai/math/blob/main/CONTENTS.md)
and selected papers at revision
[0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15).
I found no statement in the catalogue settling the minimum KS order.
The scope links report what the authors say their Lean proofs cover.
We have not rebuilt that external development. This note separates
uses of their theorems from arguments one can check directly here.

## 1. Three tensor ideas

**Two copies of the coordinate field.**
[172, Euclidean Ramsey configurations](https://github.com/openai/math/blob/main/lean/docs/172.md)
allows coefficients on the left and right of a tensor to vary
separately. A geometric relation true under every such variation
can be much stronger than the original diagonal relation.

* [078](../ramsey/078-a-ramsey-test-for-the-angle-field.md)
  uses their classification. For a ray-critical KS family through
  31, after the small completion specified there, the signed unit
  vectors are Euclidean Ramsey if and only if all squared cosines
  of the original rays are algebraic.
* [078b](../ramsey/078b-two-gram-matrices.md) and
  [078c](../ramsey/078c-two-placements-at-any-distance.md)
  extract a real rank test. Compare two placements of the same
  incidences. Use the entrywise product of their signed Gram
  matrices. In the noncongruent case the rank reaches nine
  under the completion and proximity hypotheses of those notes.
  This part can be checked without the Ramsey theorem.

**A price for sharing a choice.**
[379, Euclidean tensor geometry](https://github.com/openai/math/blob/main/lean/docs/379.md)
treats a bit at several sites like a length. Sharing one bit
between two sites costs their distance. Sharing the same bit
among three sites costs half the perimeter. For any finite set
of sites the cost is the mean width of their convex hull,
normalised to equal length on a segment. Independently shared
bits add their costs. Linear operations performed separately
at the sites cannot increase the cost.

A natural experiment puts a site at each basis and each extra
perpendicular pair. A bit at a ray has to agree at every site
using that ray. Imposing all local KS rules on those bits gives
the zero tensor for an uncolourable family. Its price is minus
infinity, giving no lower bound this way.

Instead retain only even parity of the **unselected** rays
on each basis. This leaves a linear code. On each basis a KS
colouring has exactly two unselected rays. Even parity permits
one additional state, all three selected. The actual question
becomes whether one word of the code avoids the zero state
everywhere, with an analogous rule for extra pairs.
[082b](082b-the-code-of-unselected-rays.md) gives the exact
cut ranks and the geometric meaning of their deficit. Only the
interpretation as a universal tensor price needs the external
Gaussian cut formula.

**Arithmetic tensor geometry and transcendence.**
[382](https://github.com/openai/math/blob/main/lean/docs/382.md)
contains both the code formula and a separate theorem that
directly affects our angles. Assuming their stated complex
Schanuel inequality, [080b](../turn-fields/080b-transcendental-turns.md)
shows that every incidence ring has **two nonconsecutive
turns transcendental over ℚ(π)**. The global count is at least
25 for twelve bases on 29 or 30 covered rays and reaches 28
as a necessary bound on three incidence patterns by
[080c](../turn-fields/080c-leaves-of-three-trees.md).
Two turns here can have the same angle. The underlying result
about valuations and irrational multiples of π is independent
of Schanuel, as is the bound on the transcendence degree in
080b §2. There is no contradiction in the cosine being algebraic
while the angle in radians is transcendental.

## 2. Three further leads

* [156, Borsuk in dimension nine](https://github.com/openai/math/blob/main/lean/docs/156.md).
  The projectors onto lines with Frobenius distance give our
  squared-cosine metric after squaring and rescaling. Their
  main obstruction uses lines in dimension four. In dimension
  three their [six-label argument](https://github.com/openai/math/blob/main/preprints/A-nine-dimensional-counterexample-to-Borsuks-covering-assertion-September-23-2026/paper.pdf)
  constrains a continuous distribution of labels on the entire
  projective plane with disjoint supports at right angles.
  At six labels every pair of labels occurs in two support
  triangles, and exactly one of each complementary pair of
  triples occurs. This suggests checking the support complex
  of a continuous repair rule. A finite list of KS colourings
  indexed by spherical cells does not by itself supply that
  map. The behaviour on the boundaries matters.
* [158, five colours in the plane](https://github.com/openai/math/blob/main/lean/docs/158.md).
  Their transition graphs register colours that exchange
  regions in small translations. The corresponding experiment
  here would track which basis changes its unique winner
  across an island boundary. One has to account for simultaneous
  changes at all bases using the same ray. There is no immediate
  quantitative order bound.
* [266, mutually unbiased bases](https://github.com/openai/math/blob/main/lean/docs/266.md).
  The real analogue of their moment checks is to sum polynomial
  identities over all row and column permutations of a transition
  matrix and keep positivity of the resulting Gram matrices.
  See [067i](../frame-cubics/067i-seven-listed-bases.md) for the
  different third-degree invariant already available here.
  The original dimension-six hypothesis does not hold here.
  Their stated formalisation covers a weaker bound than the
  headline paper.

For the order problem my priority is the **linear code and
its cuts**. It uses all incidence information at once and
keeps the distinction between the two kinds of constraints.
The other two tensor arguments already constrain fields and
angles. None of the three proves that 30 rays are impossible.
