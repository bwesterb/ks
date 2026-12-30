# Two choices per base force a quantitative frame bound

**Theorem.** Take any finite set of real rays with T orthogonal triples
required to contain a 1 and pair constraints forbidding perpendicular 1s.
Include the pair constraints within each required triple. If uncolourable,
then for **every** unit direction p,

    M(p) = Σ_B min_{v in B} (p·v)² ≥ [F(2T−1)+F(2T+1)]/4,
    F(k) = k tan²(π/(2k)).

Rays in formulas have unit representatives. For 11 bases the lower bound
is 0.0563869… . Equivalently, choose one ray from each base in any way,
counting repetitions. The sum of their rank-one projectors has least
eigenvalue at least the displayed bound. This applies to any uncolourable
subfamily of required bases, even when other triples need no 1.

This is a hand proof. The odd-cycle estimate is the familiar odd-cycle
theta bound, proved below. The contribution here is its use with a shortest
2-SAT contradiction to bound arbitrary selections from a KS family. I have
not established literature priority. It gives a condition on every KS set,
with no improvement claimed for the lower bound on the number of rays.

## Omit one possibility, keep all prohibitions

Choose one ray z per base {a,b,z}. Add a positive clause (a OR b).
Retain all negative clauses (NOT u OR NOT v) for perpendicular pairs.
Every solution would be a KS colouring. In particular, if some other
clause tries to select z, it conflicts with the selected a or b.
Omitting a choice does not delete a physical ray or any negative clauses.

In the implication graph, a positive clause gives ¬a → b and ¬b → a,
a negative clause gives u → ¬v and v → ¬u. Unsatisfiability implies a
closed directed walk containing some literal and its opposite. Otherwise
ordering the strongly connected components topologically and setting
each literal true when its component is later than that of its opposite
satisfies every implication, by contraposition.

Choose a shortest such closed walk W, with cyclic multiplicities. Split
it at a complementary pair. The two parts project onto closed walks of
odd lengths r and s on the rays, since signs alternate. Every step
connects perpendicular rays.

**Multiplicity lemma.** Each positive clause occurs at most twice in W.
To see this, fix the two split points. Each part is a shortest path
between its endpoints, so no literal occurs more than twice cyclically.
If a literal occurs twice then its opposite cannot occur, since one of
the two shorter loops between the repeats would contain both signs.
If a clause occurs at least three times, one of its two directed edges
occurs twice. Its source is repeated, so the other edge (which ends at
the opposite of that source) is absent. This leaves at most two uses.
In particular r+s ≤ 4T.

## The odd-walk estimate

Set X_v = (p·v)² and label an orthogonal edge uv by e = 1−X_u−X_v ≥ 0.
On any odd closed walk of length k,

    Σ e ≥ F(k).

Indeed write y_i = (p·v_i)v_i, Y = Σ ‖y_i‖² = Σ X_i and c = cos(π/k).
The cyclic quadratic form Σ y_i·y_{i+1} has eigenvalues cos(2πj/k)
on each coordinate by the discrete Fourier basis. Its constant mode
has eigenvalue 1 and the rest have eigenvalue at least −c. Consecutive
vectors are orthogonal, so

    0 ≥ (1+c) ‖Σ y_i‖²/k − cY ≥ (1+c) Y²/k − cY,

by taking the component along p. Hence Y ≤ kc/(1+c), giving
Σ e = k−2Y ≥ k(1−c)/(1+c) as claimed. Repeated vertices are allowed.

## Where the losses go

On W the sum of e on positive steps equals the sum on negative steps.
Both have half the steps and count the X at every vertex occurrence
once. On a positive step from {a,b,z} we have e = X_z. Thus, writing
m_B for the multiplicity of the positive clause of B,

    2 Σ_B m_B X_z ≥ F(r)+F(s).

This is a linear inequality in squared cosines for any chosen axis p,
including any other ray in the system. Equivalently it is a matrix
inequality with X_z replaced by the projector zzᵀ and the right side
multiplied by the identity. It is often stronger than the uniform version.
Choosing minima and using m_B ≤ 2 gives the theorem since F is decreasing
and convex on k ≥ 3. Indeed it is the perspective k f(1/k) of the convex
function f(t)=tan²(πt/2) with f(0)=0. The closest two odd lengths with
sum 4T are 2T−1 and 2T+1.

## Variant for a forced 0

Suppose v is impossible to colour 1 with T bases missing v. Take p = v
and apply the construction to these bases, keeping v and its incident
prohibitions. If the binary formula is itself unsatisfiable, use the
same proof. If satisfiable, there must be a path v → ¬v, by adding the
unit implication ¬v → v and applying the same contradiction criterion.
On a shortest such path assign literal values X_u and 1−X_u. A negative
step increases the value by e, and a positive step decreases it by X_z.
The path drops from 1 to 0 and uses each clause at most twice. Thus
M(v) ≥ 1/2 in this second case. For T ≥ 2 the theorem's bound is smaller
(check T=2), so it holds unconditionally. Only untouched bases contribute
to M(v), as every touched one has a zero projection.

## Tests and possible use

Run `python3 test.py`. For every axis given by a ray, it chooses minima,
builds the implication graph, finds a shortest contradictory walk by BFS
and checks its multiplicities and the identity on the two kinds of step.
The two inputs from rounds 38 and 39 are LP assignments, not embeddings.

| input | axes | M = 0 | violated walk inequalities |
|---|---:|---:|---:|
| Conway–Kochen | 31 | 0 | 0 |
| Peres | 33 | 0 | 0 |
| round 38 linear solution | 27 | 19 | 27 |
| round 39 half-integral solution | 29 | 29 | 29 |

These tests use floating point for the final comparison and some Peres
entries. They reject the given assignments, not necessarily every LP
solution for the graphs. The original graphs already have other exclusions.
The same walk argument shows that **no half-integral row of squared
cosines is possible** in a KS placement, since three values from
{0,1/2,1} summing to one always have minimum zero. The quantitative bound
also excludes rows close to that obstruction.

For LP separation one can use rational lower bounds F(k) > 9/(4k)
from tan t ≥ t and π > 3. Alternatively add odd-cycle inequalities directly
for the two projected walks. The implication graph identifies them without
enumerating all odd cycles. The argument uses only base sums, pair
inequalities and odd-cycle bounds. In particular it applies unchanged
over complex three-space, using absolute squares and y_i the orthogonal
projection of p onto the ith complex line. The cyclic quadratic form is
then understood with real parts, or on the realification.

## A sharper version when the graph is known

Choose any walk as above, even a non-shortest one, and group equal
discarded rays. With multiplicities m_B the matrix inequality reads

    Σ m_B z_B z_Bᵀ ≥ (F(r)+F(s)) I / 2.

Thus the support of the positive steps alone witnesses three independent
discarded directions, even if the remaining bases are ignored. One can
also pair this with an upper bound on the number of occurrences of each
discarded ray. If all the positive steps discard rays from a set Z
and each ray is discarded at most d times, the unweighted sum of the
projectors over Z has least eigenvalue at least (F(r)+F(s))/(2d).
