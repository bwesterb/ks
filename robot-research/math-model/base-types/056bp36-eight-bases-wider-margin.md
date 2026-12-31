# A wider margin from the equator on eight listed bases

Let v be a pole and write c(x) = |v·x|² for unit representatives
of real rays in dimension three. A slot in a listed orthonormal
basis is low at threshold δ when c(x) ≤ δ. Count slots with
multiplicity across different bases.

**Theorem, computer-assisted.** For any list of up to eight
bases there is an independent selection meeting the list and
using only rays with c(x) > 1/464. In particular every closed cap
of radius 2.66° misses at least nine listed bases in an
uncolourable system. Two rays missed together by at most eight
listed bases must be **more than 5.32° apart**.

The cap consequence follows by selecting all the rays in the
cap, applying the theorem at its centre to the missed bases,
and taking the union. A ray perpendicular to one in the cap has
height no more than sin²(2.66°) < 1/464. Use the midpoint cap
for the second assertion. This improves the 2° of
[027d](../zero-arcs/027d-positive-margin.md).

For example, in twelve uncolourable listed bases **any two
rays each used at least twice** are more than 5.32° apart.
If they share a basis their angle is 90°. Otherwise at
least four bases contain one or the other.

More generally, on eight distinct listed bases use **any**
threshold 0 < δ ≤ 1/D in the row for the actual count b of
low slots at that δ. One may discard every low slot and still
make an independent selection. With two or more low slots in
one basis, D = 66 suffices regardless of b.

| b | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| D | 66 | 66 | 119 | 395 | 464 | 463 | 231 | 158 | 128 |

Thus at least seven low slots at 1/158 allow that threshold
with no other hypothesis, improving on
[057p §2](../type-costs/057p-cubic-pairs-through-thirty-one.md).

## 1. Counting contacts after discarding low slots

With at most seven distinct bases use
[027e](../zero-arcs/027e-propagating-margins.md), which gives
height above 1/33. If two slots in one basis are low, take
the third, of height at least 1−2δ. The selection from 027e
on the other seven is compatible with it since perpendicular
rays have heights summing to at most one.

Otherwise consider eight distinct bases and discard the b low
slots. Let J count disjoint basis pairs in contact and E the
number of distinct perpendicular ray pairs so witnessed, both
before discarding. Count the corresponding distinct retained
contacts by m. We have

    m ≤ 26                    always,
    m ≤ 25                    if b ≥ 1,
    m ≤ 24                    if b ≥ 4.                         (1)

The first two are immediate from
[056bp29](056bp29-two-extreme-eights.md). Equality E = 26
uses every slot of every basis. These contacts are all distinct,
so discarding four slots in this case loses at least two contacts.

Suppose E = 25. We must have J = 25, since in the case
J = 26 of 056bp29 every pattern with shared rays has E ≤ 24.
Thus no contact has a duplicate witness. Call a basis free if
at least one slot is not used for any contact across disjoint
bases. To prove the last bound in (1), we show there are at
most three free bases.

There are three missing pairs, including each pair of bases
sharing a ray. Form the graph with these missing pairs as edges.

* A vertex of degree three can be removed to give a complete
  seven. Every slot in these seven participates in a contact by
  [056bp23 §2](056bp23-seven-with-all-contacts.md).
* For a matching, or for paths, reuse the eight-base calculations
  of [056bp32 §2–3](056bp32-prescription-at-thirty-one.md).
  The paths may be one path of length three or a path of length
  two plus a separate edge. These calculations go through every
  such eight-base case before considering any ninth basis.
* For a triangle, delete one of its vertices. We have seven
  bases with one missing pair. For a counterexample at least
  three of these seven bases must still be free. Among the
  2,146 choices in the seven-base step in 056bp32, just 22
  meet this condition. Append a basis using the same routine,
  putting its two missing pairs at the two ends of the old
  missing pair. This gives 300 choices passing the signs,
  of which 8 pass the logarithm tests.

Here are the counts by number of free bases in the surviving
transition signatures. The triangle row has the indicated
prefilter. In particular none has four free bases.

| Missing pairs | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Matching | 5143 | 113 | 32 | 44 |
| Paths | 7036 | 521 | 163 | 29 |
| Triangle | 0 | 0 | 2 | 6 |

## 2. Interpolating the pair score

Apply the angular inequality in 027d. Write L for the score
of a full basis, C for the contact cost and P for total mass.
The b pairs left by the low slots have their two heights c,d
satisfying 1−δ ≤ c+d ≤ 1. With B′ a lower bound for

    A(c,d) = U(c)+U(d)−Q(c,d)

in this strip it suffices to check

    (8−b) L + b B′ − m C > 7 P.                                (2)

Use the same piecewise affine interpolation as in
[027b](../zero-arcs/027b-eight-contexts.md). To retain the
dependence between the two ends of each interpolation edge,
write A(i,j) below in units of 1/N and put

    B  = min A(i,N−i)                     over 0 ≤ i ≤ N,
    Xᵢ = min(A(i,N−i), A(i+1,N−1−i)),
    Yᵢ = A(i,N−1−i)                       for 0 ≤ i < N.

For an integer D ≥ N and δ ≤ 1/D use

    D B′ = min(D B, minᵢ ((D−N) Xᵢ + N Yᵢ)).

Indeed it suffices to check the vertices of each small grid
triangle cut to 1−1/D ≤ c+d ≤ 1. Besides the original vertices
at c+d = 1 they occur a fraction N/D of the way from one of
the two endpoints used in Xᵢ to the vertex giving Yᵢ.

When 1/N + 1/D ≤ 1/33 we may omit indices i = 0,N−1 in
this minimum. Indeed if either retained height in a pair
were at most 1/N then the other would be at least 32/33.
Select the latter ray and use 027e on the other seven as
in §1. Otherwise both heights exceed 1/N. The relevant
triangles then use neither of the omitted lower vertices.

## 3. Verification

The following table gives the difference in (2) multiplied
by D. For b = 5 use the [new table](arcs_margin_five.txt).
It has N = 60 and gives

    L = 87928395498, B = 89388191941,
    C = 406011902,   P = 100000000017.

| b | m at most | D | Arc table | Difference times D |
|---|---:|---:|---|---:|
| 0 | 26 | 66 | margin2 | 257227602456 |
| 1 | 25 | 66 | margin2 | 104789554680 |
| 2 | 25 | 119 | margin2 | 1191526556 |
| 3 | 25 | 395 | margin4 | 736497362 |
| 4 | 24 | 464 | margin4 | 358925984 |
| 5 | 24 | 463 | arcs_margin_five | 1025813646 |
| 6 | 24 | 231 | arcs5 | 1437362328 |
| 7 | 24 | 158 | arcs5 | 2812289684 |
| 8 | 24 | 128 | arcs5 | 5439273216 |

In this directory run the commands of 056bp32 §5 through
generation of the files ks-matching8, ks-path7 and ks-path8.
The nine-base runs are unnecessary. Then run

    g++ -std=c++17 -O3 -march=native four_free_triangle.cpp -o /tmp/ks-triangle
    /tmp/ks-triangle < /tmp/ks-path7 > /tmp/ks-triangle8
    python3 -B four_free.py /tmp/ks-matching8 /tmp/ks-path8 /tmp/ks-triangle8
    python3 -B margin_eight.py

The [triangle case](four_free_triangle.cpp) took 22 CPU
seconds in one run after the reused steps.
[Counting free bases](four_free.py) and the
[angular verifier](margin_eight.py) each took less than
a second. For the degree conversion use
sin z ≤ z−z³/6+z⁵/120 ≤ z−z³/7 for 0 ≤ z ≤ 1 in radians.
The last bound increases there.

For the new table I used the knot linear program of 027b
with activation indices 0 through 29. I maximized
3L+5B′−24C with P = 1, using the strip inequalities of
§2 with D = 490, retaining the two optional indices.
On segments with one coordinate at a knot I sampled
1−(1−j/64)², j = 1,…,63, adding linear cuts at sampled
maximal violations. I used 35 solves and increased each
overlap bound by the largest remaining sampled violation
on an incident segment, using symmetry. I then scaled by
10¹¹, rounded weights and overlaps up and widths to
nearest, clipped widths to their row weights and added
50,000 units to each overlap bound. The final calculation
uses only the integer table, including the continuous
overlap verification of [027b](../zero-arcs/check.py).
It verifies the smaller denominator 463 directly.
