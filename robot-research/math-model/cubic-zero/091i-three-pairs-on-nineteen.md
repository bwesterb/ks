# Three pair requirements on nineteen active rays

Fix a ray X. A ray is active if distinct from X and
nonorthogonal to X. Work in real dimension three.

**Theorem, computer-assisted.** On at most nineteen active
rays require every orthogonal triple and up to three specified
orthogonal pairs whose planes contain X. If the total number
of requirements is at most ten, some independent set meets
all of them. Independence excludes every perpendicular pair.

The number of specified pairs matters. With four of them,
[091](091-ten-bases-forcing-zero.md) already fails on eighteen
active rays. Its four horizontal normals are different. The
positive result here allows coincident normals.

## Consequences

* **Three coplanar rays can simultaneously receive zero**
  on at most 22 rays with at most ten geometric bases, provided
  the three have total basis multiplicity at most three. In
  particular they may all occur once.
* Suppose a ray X in an uncolourable family of N rays is
  missed by at most ten geometric bases. If at most three
  of those bases have a member in X⊥, then **d(X) ≤ N−21**
  and **N ≥ 21+2r(X)**, with d the perpendicular degree and
  r the number of geometric bases through a ray.
* In particular, if N ≤ 30, T = 15 and r(X) = 5, then N = 30
  and X has just its ten mates as neighbours. In a **ray-critical**
  family exactly four of the mates occur twice and the other
  six are private.

For the first assertion adjoin the normal X to the plane if
necessary and try selecting it. All the original bases through
X are automatically met. With just the specified three rays
in the plane at most nineteen active rays remain. Each basis
away from X has at most one horizontal slot, since two would
complete with X. Thus the theorem applies. If there are at
least four horizontal rays and X cannot be selected,
[091g](091g-ten-contexts-through-eighteen.md) gives exactly 091
with its four terminals. All proper subsets of those terminals
can be set to zero by [091 §3](091-ten-bases-forcing-zero.md).
This includes the case where adjoining X introduced more
bases through X.

The second assertion follows by taking the N−1−d(X)
active rays. For the last, use the argument of
[091c §3](091c-ten-contexts-and-four-pairs.md). The bound of
[091g](091g-ten-contexts-through-eighteen.md) forces N = 30
and d(X) = 10. Our second assertion and
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
give exactly four bases away from X meeting its plane. Under
ray-criticality every ray has degree at least three. A mate
occurring three times would give a basis of degree sum at
least 10+6+3, exceeding the bound 18 of
[047f](../interior/047f-fourteen-interiors.md). Thus four
different mates occur in the four bases just counted.

## Proof of the active theorem

Use [091c](091c-ten-contexts-and-four-pairs.md) through
eighteen active rays and through two specified pairs on
nineteen. Suppose a counterexample remains. As in 091c §1,
minimise the vertices, then the specified pair requirements,
then the additional edges outside the retained contexts.
All nineteen vertices and all three pairs are necessary.
We have nine or ten contexts by
[027c](../zero-arcs/027c-nine-required.md), so six or seven
full triples. Every active triangle has been kept.

Use the generator of 091c and the row test of
[091g §3](091g-ten-contexts-through-eighteen.md). The only
extra obligations used here come from a pair or a triple
having some private slot. Every such context is essential.
At each of its slots v there must be a repeated mate outside
the context or a further neighbour along an extra edge. Indeed
take a selection after omitting the context. If neither
exists one can select v and erase all selected neighbours,
since their sole contexts are met by v. These auxiliary
obligations can guide branching. Only rows of actual
transversals witness the necessity of an extra edge.

The geometry checks are the path signs and depth-eight
support bounds of 091g §4, with up to 24 vertices including
the pole and formal normals. The support arrays have room
for all subsets of the ten contexts. With nine contexts only
the first 512 entries are used. The constants for supports
through size eight are unchanged. No second interval stage
is needed here.

## Reproduction

Run [nineteen_pole.py](nineteen_pole.py) here with assertions
and a C++20 compiler.

    python3 -B nineteen_pole.py

| Stage | Count |
|---|---:|
| Covered bare patterns | 14,249 |
| Search nodes | 1,252,749,210 |
| Minimal edge covers reaching the deletion tests | 39,211,766 |
| Geometry inputs | 38,192,959 |
| Passing path signs | 6,643,066 |
| Passing the support test | 0 |
