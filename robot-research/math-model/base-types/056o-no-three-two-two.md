# A threefold ray and two twofold mates

Consider a ray-critical uncolourable family of 29 or 30 distinct
real rays in dimension three with exactly twelve geometric bases.
Require every perpendicular pair and every geometric base.

**Theorem, computer-assisted.** There is no basis of type
**(3,2,2)** in multiplicities. Consequently the sum of the three
multiplicities in any basis is at most six, by
[056n](056n-two-threefold-rays.md).

We use the same search as 056n, with one additional observation.
If some coordinate plane has no side, the coordinate basis itself
can be omitted from the list of required triples. This strengthens
the search even though all perpendicular pairs are still imposed.

## 1. The residual bases

Let B be the supposed basis, with axes 1,2,3 in order of
multiplicities 3,2,2. In plane Hᵢ normal to axis i the numbers
of perpendicular pairs through i other than B are 2,1,1
respectively. Use the notation of 056n. There are again seven
residual bases, either interior triples or sides with one plane
normal and two interiors. If sᵢ counts the sides in Hᵢ, then
uᵢ = 7−sᵢ bases are untouched at axis i. Thus

    0 ≤ sᵢ ≤ 2,        g = 7−Σsᵢ,         1 ≤ g ≤ 7

where g counts interior triples. Let a count unpaired normals,
m the number of interiors, p their repeated occurrences beyond
the first and N the total number of rays. Then

    14 ≤ m = 14+g−p ≤ 19,
    N = 11+a+m,           p = 32−N−(Σsᵢ−a).

As in 056n the calculation uses
[047c](../interior/047c-thirteen-interiors.md) for the lower
bound on m. The later improvement to fifteen in
[047f](../interior/047f-fourteen-interiors.md) is not needed.

The words, assignments of side normals, possible identifications
of interior occurrences and projection budgets of 056n §§2–3
apply. Use interchange of axes 2 and 3 in the symmetry reduction.
The additional neighbour test for an unpaired normal in 056n
uses a **different axis occurring three times**. We therefore
apply it only in H₂ and H₃, always using axis 1 to prescribe
one. Every private ray still needs an extra neighbour.

## 2. When some side count vanishes

Suppose sᵢ = 0. Remove B from the list of required bases but
keep all perpendicular pairs. **The eleven listed bases remain
uncolourable.** Indeed if a colouring existed and B were missed,
select axis i. All other axes are already zero. The only other
neighbours of i are its private mates in the pairs of Hᵢ, since
there is no side of label i. Erase these mates to obtain a
colouring including B.

Every ray remains covered by the list. By
[027c](../zero-arcs/027c-nine-required.md) every listed
multiplicity is at most two. Thus only double identifications
of interior occurrences are allowed, and no paired normal can
occur on two sides.

Use k as in 056n, the sum of r−1 at mates plus r at extra
neighbours for the original geometric list. At interiors v
omitting B leaves k(v) unchanged, since no axis is a neighbour.
At each such v at least five listed bases avoid v and all its
neighbours, by the listed version of
[024-review](../rigidity-audit/024-review.md). Thus

    k(v) ≤ 6−r(v).

For extra pairs vw between interiors we can also use

    k(v)+k(w) ≤ 7.

Indeed the lists of bases containing a neighbour of either end
overlap in precisely the r(v)+r(w) bases through those ends.
Their union has size k(v)+k(w). The frame with axes v,w,v×w
is unlisted. By the
[listed frame lemma](../../lean-rules/TriangleRules/Frame.lean)
at least four of the eleven bases avoid the union.

Finally let v be any non-axis ray in two listed bases. Write z
for the number of its mates still in two listed bases and d
for its extra degree. Then

    d + z ≥ 2.

Otherwise delete both bases at v. Among the nine remaining ones
at most a single neighbour of v survives. Give that ray zero,
if present, by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
Erase the other neighbours of v and select v. This is impossible.
In this test d is unchanged on omitting B. For z take the sum
of r−1 at the original mates of v, subtracting one for each
axis mate.

## 3. Reproduction

Run `python3 -B pair22.py` in this directory with a C++20
compiler. [pair22.py](pair22.py) calls the other choice of
frame in [high_frame.py](high_frame.py) and
[high_frame.cpp](high_frame.cpp). As in 056n, the search
branches on rows of possible perpendicular pairs needed to
block independent transversals, with the signed logarithmic
order and projection tests on every addition. If a local demand
still needs two extra neighbours, take its full row of possible
pairs and require that row after deleting each single candidate
in turn. If the full row is empty, reject immediately.

| Rays | Initial forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|
| 29 | 57,995 | 214,252,842 | 0 |
| 30 | 8,792 | 1,018,546,670 | 0 |
