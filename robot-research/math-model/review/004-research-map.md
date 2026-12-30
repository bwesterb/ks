# Research map and leads for a follow-up

30 December 2026. This is a targeted review with one small experiment. The
question counts real rays in dimension three, with no completion of
orthogonal pairs required. The strongest external result I verified at
the level of the authors' statement is [Kirchweger, Peitl and Szeider's
28](https://doi.org/10.5281/zenodo.25687697). The local [order 28
run](../../notebook/24-the-run-of-order-28.md) gives provisional 29.
The local proof gap concerns completeness of the search even if every
reported candidate is independently refuted. Nothing here changes that bound.

## First lead — strict inequalities from the pairs left at a root

[Bu, Wu and Xu, §5 and Appendix B.1](https://arxiv.org/html/2612.27917v1)
delete a ray v and its neighbours. A base containing one neighbour and
missing v leaves a two-ray condition xy. These pairs form a matching.
The authors use uniqueness of the perfect matching on its endpoints.
Here is a version that can be used while still adding edges.

At v, put p(x) equal to the squared overlap with v. For every known
triangle axy with a adjacent to v and v outside the triangle, record
x and y as mates. Then p(x)+p(y)=1. In a square-free graph no vertex
acquires two mates. Neither endpoint can be orthogonal to v, since that
would identify its mate with v. These properties survive adding edges.

If x and y belong to this matching and are adjacent but not mates, then
p(x)+p(y)<1. Equality would put v in the span of x and y, as well as that
of x and its mate. Projecting v away from x gives a nonzero vector on
two distinct lines. Thus draw an arrow x → mate(y) for every such
ordered pair. Its endpoints have strictly increasing p. Any directed
cycle proves non-embeddability. This proof works in complex dimension
three too. It tests strict inequalities directly, so repeated visits to
a matched pair need no separate reasoning about simple alternating cycles.
I have not checked priority for this formulation.

For the planar version see [the one-untouched-base proof](../forcing/006-one-untouched.md).
There p(x) = 1/(1+|x|²) in planar coordinates, so the strict increase
is precisely the decrease of planar length on its nontrivial projection
steps. See also [the two-choice theorem](../odd-walks/003-two-choices.md)
for a different way of exploiting binary implications.

The [order 28 ring code](../../experiments/order28-run/solver/ring2.h)
propagates angular labels around a root. Here the propagated quantity is
overlap with the root. The experiment does not show that either rule
dominates the other, or that directed cycles survive the full sign test.

[matching.py](matching.py) uses only the Python standard library. Run
from robot-research in Bash.

    python3 math-model/review/matching.py data/order{25,26,27}/candidates.g6 \
      experiments/interval-test/{eleven,angle-passes,real,built,cap-passes}.g6 \
      experiments/ring-of-five/counterexample.g6

| Local list | Rejected | Total |
|---|---:|---:|
| Order 25 | 30 | 31 |
| Order 26 | 196 | 1067 |
| Order 27 | 32 | 524 |
| Eleven bases | 227 | 232 |
| Passed round 38's interval test | 17 | 49 |
| Real controls | 0 | 50 |
| Built to resist older tests | 10 | 19 |
| Passed cap rule | 4 | 200 |
| Round 39 counterexample | 0 | 1 |

These are graph counts on the files as supplied. The lists may overlap.
I also checked that every graph in the eleven-base list is square-free
and has eleven triangles. The five survivors have zero-based indices
18, 31, 44, 71 and 108. This is not a classification of all eleven-base
graphs. No new exclusion of a previously undecided order follows.

**Next experiment.** Maintain this directed relation only for roots
whose matching changes or gains a cross edge. Recover the edges on a
cycle as an explicit forbidden pattern. Test on the *partial* structures
from rounds 23–24 and compare time and earliest conflict against the ring
test. Stop if it only catches full graphs. More generally, alternating
implications through these pairs can transmit strict inequalities between
rays of the untouched bases. These are the natural examples for the
two-choice method. Start with the five survivors and keep the fifty
real controls.

## Second lead — the rotation rules are already available

The [local survey](../../writeup/literature.md) lists the KPS26 rotation
rules separately. I read the definitions in the [KPS26
archive](https://doi.org/10.5281/zenodo.25687697), under
`lean/LeanProto/Red/FrameDefs.lean`. On the full graph their A3a and
A3b follow from [local rule V](../../lean-rules/Smallest/System.lean)
and square-freeness. Their variables translate as follows.

Let f(v) count bases avoiding v and all its neighbours. Then f(v) is
their q_v − W_v, since a base missing v contains at most one neighbour.
Take v,y at distance at least three in the graph of edges in triangles.
Assume v and y are nonadjacent and no mate of v is adjacent to y.
Rule V gives at least four of the f(v) bases avoiding y as well.
Of the r(y) bases through y, at most one can meet a neighbour of v,
because v and y have at most one common neighbour and a pair lies in
at most one base. Hence f(v) ≥ r(y)+3. Equality forces a neighbour
of v in some base of y, and that edge from v is outside every triangle
by the distance assumption. These are exactly the two threshold
implications once the excluded cases are restored.

**Practical consequence.** Avoid counting the KPS26 rotation rules as an
independent gain on top of rule V. Alternative encodings might propagate
earlier. Round 24 enabled V and B only for 10 and 11 bases. The sensible
test for 12 and 13 is a timing comparison against V with the same
branch order.

## Third lead — distinguish state-dependent and ray bounds

[Round 38](../../notebook/38-all-angles-at-once.md) asks whether fewer
than ten bases can force a specified zero. Treat the surviving untouched
triples and residual pairs as a separate problem. A set of nine bases
covering the cap is already known, and does not force the zero
([round 32](../../notebook/32-forcing-a-zero.md)). Require both the
matching and a contradiction after fixing the root to one. The
ten-base example in [forcing-a-zero](../../experiments/forcing-a-zero/README.md)
is the positive control. A proof for nine would force every ray of an
eleven-base system to lie in at most one base, hence require 33 rays.
The separate ten-base case with five untouched triples would still matter
for twelve bases. This direction avoids enumerating all 29-ray systems.

## Coverage and sources

* Reviewed the [root overview](../../../README.md), graph definitions
  and selected arguments in the [original paper](../../../paper/main.tex),
  the [QPL slide structure](../../../qpl2014/main.tex), and selected
  older graph-enumeration and cross-product code in
  [code](../../../code/). The paper distinguishes a subgraph embedding
  from the graph of all orthogonalities. Keep this distinction when
  adapting rules for partial search.
* Reviewed [IDEAS](../../IDEAS.md), the [research overview](../../README.md),
  the [literature survey](../../writeup/literature.md), the
  [search design](../../search/README.md), the opening and indexed
  results across all 40 rounds, and selected detailed sections, especially
  16, 22–24, 26–28, 30 and 32–40. Checked local Lean statements for
  rules V and B. The [Li and Ganesh abstract](https://arxiv.org/abs/2611.35799)
  explains why checking a list of survivors and certifying complete
  enumeration are separate obligations.
* Read the KPS26 public record and selected archive definitions, including
  the projector, logarithmic and frame constraints. Their theorem has
  hypotheses discharged by reported runs of compiled checkers. I did
  not rebuild or rerun those checkers. Read the relevant sections of
  Bu, Wu and Xu online. [Hsu's 11-base result](https://doi.org/10.5281/zenodo.24855313)
  is from the local survey here. I did not review its proof independently.
* This was not a line-by-line audit of every notebook, Lean file, solver,
  generated graph, worktree, web asset or cited paper. The historical
  survey is useful for attribution. For the present claims consult
  the direct links above. The new experiment only read the files named
  in the command.
