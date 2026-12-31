# One adjacent pair of centres on thirty rays

**Theorem, computer-assisted.** Suppose thirty distinct real rays
in dimension three are covered by precisely eleven orthogonal
triples. Require every perpendicular pair and every geometric
triple. Suppose three rays occur twice, forming just one pair of
centres in a common basis. Then the system is colourable.

Here the two bases through the isolated centre are useful in
combination. Deleting one of these together with the basis of the
other two centres controls how many contacts the **other** base
through the isolated centre must make. The search represents a
wing by its two actual private choices, allowing it to use this
information before any coordinates have been determined.

## 1. Three frames with few missing contacts

Assume a counterexample. Name the centres a,b,y and their bases

    B = {a,b,c},       A = {a,p,q},       D = {b,d,e},
    Y₀ = {y,v₀,w₀},    Y₁ = {y,v₁,w₁}.

Six more bases are loose. Denote by R the eight bases A,D and
the loose ones. As in [056i §1](056i-two-pairs-of-centres.md)
write E for the total number of extra perpendicular pairs,
m(x) for the extra degree, z(x) for the number of centre mates,
q(x) for the number of centres among the extra neighbours and
k(x) = z(x)+m(x)+q(x). The k cap is four for a centre, five for
a private ray. The ends of an extra pair have k sum at most seven.

Write j = 0 if y has no neighbour in B. Otherwise it has a
single neighbour there. Interchanging a,b as needed, take j = 1
if that neighbour is a and j = 3 if it is c. Put h = [j = 1].
The number U of disjoint basis pairs without a contact is

    U = 51 − E − m(a) − m(b) − m(y) − h.                         (1)

Indeed there are 55 pairs, of which three share a ray. One
contact A,D comes from the pair a,b in B. Each extra pair gives
one contact, plus one per centre at its ends, plus a further
one if both are centres. A pair of disjoint frames can share at
most one contact.

Here **U ≤ 9**. To see the narrow margin, use
[040d §3](../turn-count/040d-multiple-centre-mates.md) with
the unused rows from
[042c §3](../three-bowties/042c-marked-comparisons.md). The latter
also gives E ≥ 35. With ℓ centres of k ≤ 2 and
δ = Σ_private (2−m)₊ we have

    10⁷ ≤ 8715585 + 73990(E−33) + Σ_centres R(x)
           + 5720 binom(ℓ,2) − 88940 δ.                          (2)

The table gives R, and the maximum after subtracting
73990(m+q/2) and adding 8580 if the ray is a or b with k ≤ 2.

| Ray | q | m = 0 | m = 1 | m = 2 | m = 3 | m = 4 | Adjusted maximum |
|---|---:|---:|---:|---:|---:|---:|---:|
| a,b | 0 | 197149 | 313630 | 409810 | 413690 | — | 261830 |
| a,b | 1 | — | 327305 | 432935 | — | — | 247960 |
| y | 0 | 15750 | 172630 | 316260 | 360510 | 384520 | 168280 |
| y | 1 | — | 178305 | 319935 | 385065 | — | 134960 |

The additions cover the entire binomial term. Indeed if ℓ ≥ 2
at least ℓ−1 of the low-k rays are a or b. At U ≥ 10 the right
side of (2) is therefore at most

    8715585 + 73990·8 + 2·261830 + 168280 = 9999445 < 10⁷.

Let g count the misses of B among disjoint bases. This is the
number of interior triples for the coordinate axes B. Each of Y₀
and Y₁ misses **at most U−g−6** bases of R. Indeed delete B
and that Y basis. Nine pairwise disjoint bases remain. No three
can supply an orthogonal triple across three of them since each
omitted triple lost a private ray. Thus at least six misses
remain by [057i](../frame-cliques/057i-nine-disjoint-bases.md).
In particular **g ≤ 3**. At g = 3 both Y bases must contact
all eight members of R.

## 2. Small degree profiles

Fix the coordinate axes B in the order a,b,c. The sides among
the eight disjoint bases have a single normal perpendicular to
an axis and two interiors, as in
[056 §2](056-six-after-deleting-a-basis.md). Their counts are

    t = (k(a)−1, k(b)−1, k(c)−2),          g = 8−Σ tᵢ.

All tᵢ are between one and three by the sign test of 056 §3
and the k bounds.

The following elementary restrictions suffice for the profile
calculation.

1. Every private ray has m ≥ 1 by
   [036](../frame-average/036-ten-bases-always-colour.md) applied
   to the other ten bases. Every side normal has m ≥ 2. Indeed
   prescribe a or b different from its axis at one, meeting two
   bases. This puts the axis at zero. Omit the side or both sides
   of this normal and meet the at most eight remaining bases
   by [027c](../zero-arcs/027c-nine-required.md). For a single
   side, we can restore its normal if the side is unhit, unless
   it has an extra neighbour besides its axis. In the two-side
   case the normal is y. Erase its private mates and select y
   for the same contradiction. When y is interior, the same
   argument with a prescribed gives m(y) ≥ 1.
2. If j = 0, m(c) ≤ 2 by 056i §1, since y has no neighbour in B.
   Each private mate v of y satisfies m(v) ≤ 3. Otherwise 056i §1
   forces each of a,b to meet one of y and the other private
   mate w. If j ≠ 1 then both must meet w, which is impossible
   since a,b have unique common normal c. If j = 1 then b must
   meet w, giving a four-cycle b,a,y,w.
3. Drop B and either Y basis with private mates v,w. The nine
   remaining bases have at most 30 contacts. Exactly c,v,w
   were lost and a,b give a surviving contact. Thus

       E − m(c) − m(v) − m(w) + [c meets v or w] + 1 ≤ 30.       (3)

   In particular E ≤ 38. The indicator counts the sole possible
   double subtraction of an extra pair.
4. Give each Y basis label i = 0 if interior and otherwise the
   label i of its side. If j ≠ 0 both labels are j. If j = 0,
   the two bases cannot have the same nonzero label, since y
   has at most one common normal with each axis. In that case
   when i ≠ 0 call its side normal v, the first mate. Thus
   q(v) = [j = 0 and i in {1,2}], q(w) = 0. The indicator in
   (3) is [j = 0 and i = 3]. Counting disjoint bases with no
   contact to this Y gives

       gᵧ = 9 − k(y) − m(v) − q(v) − m(w).

   Its three side counts are k(y), m(v)+q(v), m(w). Apply the
   sign test of 056 §3 to these counts as well. The bound from
   §1 becomes gᵧ − [i = 0] ≤ U−g−6.

In [edge.py](edge.py) the function `profiles` uses only the
above tests, (1)–(3), the k constraints and the sign test
on B. Use δ in (2) just for the private rays c,v₀,w₀,v₁,w₁,
then retain any lower bound it gives on **all other** private
degrees. Group profiles by j,g,t and the two Y labels. Pass on
the least lower bounds on m at y, at its four mates collectively
and at other private rays. Also retain the largest permitted
U−g−6 in the group. When h = 0 order a,b by m. Break remaining
ties by interchanging their two labels if only label 2 occurs
on a Y basis.

## 3. The actual choices in the two wings

Use the octant words of [056k](056k-thirty-ray-path.md) for all
eight residual bases, placing the two Y words first. If y is
interior it occurs in both words with the same octant. Identify
the two occurrences. If it is a side normal the two words
coincide since their endpoint projections are parallel in its
plane. For the other six bases use all multisets of words with
the specified side counts. Impose the octant test and quotient
by simultaneous xor, allowing exchange of Y bases of the same
label. The number of distinct interiors is 15+g for j = 0 and
16+g otherwise.

In each plane i = 1,2 the private mates of its axis in the wing
A or D are the only perpendicular pair of non-axis rays. Plane
3 has no pair. Give the two wing rays names + and − according
to the sign of the interior projections **perpendicular** to
them. These signs are opposite. Thus an interior x can meet
only one wing ray per plane, determined by the sign σᵢ(x) of
056 §3. It cannot meet either if x already occurs in a side
of that label.

This gives a direct encoding in which **each new choice adds
an actual extra pair**. For a fixed independent choice of
interiors hitting the interior triples, every side unhit by the
choice requires its normal at one. Give the other side normals
zero. For two sides with normal y discard the choice unless both
have the same hit status. Choose any axis whose sides are all hit.
In its plane the wing, if any, is already hit. In each other
plane with a wing try each of the two private rays at one.

A trial of this kind must fail by at least one of the following
contacts.

* Two selected interiors meet.
* A selected interior meets a selected side normal. This requires
  the sign of the interior to equal that of the side endpoints.
* A selected interior meets a selected private wing ray of the
  corresponding sign.

Indeed plane rays from different planes cannot meet. No other
two selected plane rays can meet either, since a further pair
would require a further triple in the full geometric system.
The chosen axis has no selected plane neighbour. All bases
are already hit exactly once by construction. These disjunctions
are the blocking rows of `demand` in
[edge_search.hpp](edge_search.hpp).

## 4. Search details

The accompanying [edge.hpp](edge.hpp) keeps the following
necessary conditions.

1. For a side-normal contact join the interior's Rᵢ class to that
   of the side endpoints. For a wing contact record membership in
   the unique paired group of that plane and join to its previous
   members. For the first such contact, membership alone suffices.
   The two sides of a shared normal start joined. The signed log
   comparisons and the tests on new interior edges are as in
   [056f](056f-thirty-rays-eleven-bases.md).
2. At axis i, the number of untouched bases is 8−tᵢ. Apply the
   projection bounds of 056f §3. Count one unit per occurrence
   outside sides of this label. Thus y if interior counts twice,
   or once when in a side of the label. Charge each contact to
   all pairs of residual bases containing its two ends, with
   one contact at most per pair. Reserve the pair of bases
   through y at the outset.
3. At each ray use z + q so far + max(m so far, minimum m)
   as a lower bound on k. Apply the k cap and k sum test on
   every extra pair. This works incrementally. Each increase
   of k decreases the permitted caps of all extra neighbours.
4. Supplement the blocking rows by demanding one or two new
   contacts at any non-axis ray whose minimum m so requires.
   To demand two, delete one literal at a time from the set of
   possible new contacts and require each remaining set to be
   hit. For any higher demand these rows remain necessary.
   Count one representative per actual pair, using a single
   endpoint to represent its side normal.
5. Where U−g−6 is at most one, include the required contacts of
   each Y basis with R from §1. Skip those already made through
   the axes. For zero misses require each remaining contact.
   For at most one miss require a contact in each two.

## 5. Verification

In this directory with Python 3 and a C++20 compiler using
libstdc++, run

    python3 -B edge.py

The checker builds the 056k solver and substitutes the choices
and propagation above. The additional 18 bits for each wing
are indexed by the interior in a wing contact.

| j | g | Forms | Nodes | Surviving leaves |
|---:|---:|---:|---:|---:|
| 0 | 1 | 20 | 101,272 | 0 |
| 0 | 2 | 79 | 12,645,705 | 0 |
| 0 | 3 | 87 | 635,776 | 0 |
| 1 | 0 | 2 | 113,158 | 0 |
| 1 | 1 | 2 | 1,501,980 | 0 |
| 1 | 2 | 3 | 93,704 | 0 |
| 3 | 0 | 1 | 52,535 | 0 |
| 3 | 1 | 2 | 490,049 | 0 |
| 3 | 2 | 2 | 155,837 | 0 |
| **Total** | | **198** | **15,790,016** | **0** |

The counts include the correction in [audit 9 §1](../../for-math-model/009-three-mistakes-in-the-searches.md).
At the private third axis there is no further paired normal.
Several interiors outside the sides of label 3 may still have
a common projection line in that plane. Require equal signs
and at most 4−t₃ untouched occurrences in such a group, counting
the repeated interior twice if present. The original programme
rejected any such merge. Rerunning the corrected search visits
870,165 additional nodes and still leaves no unresolved record.

The 87 forms with g = 3 cost less than five percent of the
nodes. The two complete sets of contacts in §1 are particularly
useful here.
