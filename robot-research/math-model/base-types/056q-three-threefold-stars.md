# Three threefold stars at twelve bases

Consider a ray-critical uncolourable family of 30 distinct real
rays in dimension three with exactly twelve bases. Include all
perpendicular pairs and all geometric bases.

**Theorem, computer-assisted.** At most two rays occur in three
bases each.

By [027c](../zero-arcs/027c-nine-required.md), every ray occurs
in at most three bases. Each occurs in at least one by criticality.
There are 36 occurrences, so if three rays occur three times,
the other 27 occur just once. The three exceptional rays, called
centres, do not share bases by
[056n](056n-two-threefold-rays.md).

We exclude these three separate stars below by a count on the
types of contact, followed by two local bounds on angles at a
centre. For this part no enumeration of incidence patterns is
needed. The key is that each centre with three extra neighbours
forces two of the other rays to have just one extra neighbour.
This costs more in the angular bound than the centre gains.

## 1. Local restrictions

Write C for the three centres. Each star consists of three wing
bases through its centre. Write W for the 18 other rays of the
wings and L for the nine rays in the three loose bases. We say
that W and L rays are private. Write r for the multiplicity in
bases. An extra pair is a perpendicular pair in no common basis.
At a ray let m count extra neighbours, q count centres among them
and t = m+2q. Use k as in
[056n §4](056n-two-threefold-rays.md).

| Ray | k | Upper bound |
|---|---:|---:|
| C | t | 4 |
| W | 2+t | 6 |
| L | t | 6 |

On every extra pair xy we have k(x)+k(y) ≤ 8. Also m ≥ 1 at
private rays by criticality. At centres **m ≥ 2**. Indeed omit
the three bases through a centre, meet the other nine with its
sole extra neighbour zero if necessary by
[057c](../type-costs/057c-one-and-two-terminal-table.md), erase
the six private mates, then select the centre.

Use two consequences of [Rules V and B](../../notebook/23-sharper-rules.md).

* For x with r(x)+k(x) ≥ 6, and a centre z other than x, one
  must have x perpendicular to z, a neighbour of x among the
  mates of z, or a neighbour of z among the mates of x. In fact
  at most six bases avoid x and all its neighbours. If the
  first two alternatives fail, all three bases at z are among
  these. Deleting z leaves at most three, giving the last
  alternative by Rule V.
* At a wing F = (y,u,v), with y its centre, the number of
  untouched bases is

      g = 9 − k(y) − t(u) − t(v).

  The nine bases disjoint from F have at most one contact each
  with F. Only extra neighbours contribute, each with its full
  multiplicity. Indeed the remaining mates of y are private.
  The side ray counts at y,u,v in Rule B are precisely their
  m values. Thus g ≥ 2 if one of u,v has m = 1, and g ≥ 3 if
  both do.

**No private ray with m = 1 can have its extra neighbour in W.**
If that neighbour is in the star of y, omit the private ray's
basis F and select y. Here y is outside F, as otherwise the
extra pair would belong to a geometric triangle. There are just
eight other bases to meet with y prescribed, possible by 027c.
The sole extra neighbour is zero, so we can restore the private
ray at one if F was missed. This is a contradiction.

In particular on a WW extra pair both ends have m ≥ 2. Hence
by the k sum bound both have m = 2 and q = 0.

## 2. Interactions between centres

Call a CW extra pair xu an arrow from x to the centre y of
u's wing F = (y,u,v). There is at most one arrow in either
direction together between two centres. Its private endpoint
is their unique common perpendicular. If both directions were
present this endpoint would occur in two bases.

**Every arrow has m(u) = 1 and k(y) = 2.** Indeed q(u) ≥ 1 and
k(x) ≥ 2 force k(u) ≤ 6, q(u) = 1 and m(u) ≤ 2. If m(u) = 2,
then k(u) = 6 and the other extra neighbour of u has k ≤ 2,
so lies in L. Let z be the third centre. The neighbours of u
are y,v,x and this loose ray. None is z or a mate of z. By
Rule V above, z must be perpendicular to y or v. In the first
case k(y) = 4, so g = 1−t(v) ≤ 0. Equality requires m(v) = 1,
which forces g ≥ 2. In the second case t(v) ≥ 3 and k(y) ≥ 2,
so g = 5−k(y)−t(v) ≤ 0. Equality requires t(v) = 3 and again
m(v) = 1. Both cases are impossible.

Thus m(u) = 1 and g = 6−k(y)−t(v) ≥ 2. If k(y) ≥ 3 this forces
t(v) = 1 and g = 2, whereas then g ≥ 3. This proves the claim.

No centre has k = 4. Such a centre could receive no arrow by
the claim, nor send one by the k sum bound since k(u) ≥ 5.
By Rule V it would have to be perpendicular to both other
centres, forcing k ≥ 6. Consequently **there are no extra CC
pairs**, since each would force k ≥ 4 on both ends.

Every centre has k = m equal to two or three. If three, Rule V
requires an arrow to each other centre, since it cannot receive
any. Let A be the number of arrows, M the sum of the three
centre degrees m, and d the number of private rays with m = 1.
We have proved

    2(M−6) ≤ A ≤ 3,                 d ≥ A.                       (1)

## 3. An upper bound for the number of extra pairs E

A W ray outside the arrows has q = 0. If its m exceeds two,
it has no WW extra pair by §1, so it must contact all three
loose bases, and m = 3. Such a ray requires its centre to have
no loose neighbour, by uniqueness of the contact between
disjoint bases. The centre thus sends at least two arrows.
By A ≤ 3 at most one centre can do this. Only one such W ray
fits per wing since it contacts all loose bases. Hence

    Σ_W m ≤ 36 + 3 − A.

Write R,S,D for the numbers of WW, WL and LL extra pairs. Then

    2R + S = Σ_W m − A ≤ 39 − 2A,
    S ≤ 27 − 3(M−A),              D ≤ 3.

Indeed each of the M−A extra CL pairs occupies three of the
27 possible contacts between wings and loose bases. Therefore

    E = M + R + S + D ≤ 36 − M/2 + A/2.                          (2)

## 4. Angular contradiction

Use [042c §§1–2](../three-bowties/042c-marked-comparisons.md)
with the same private marks, reserves, transfers and comparison
rules. Each centre now wins if strongest in any of three bases.
No two are perpendicular, so every conflict remains on an
extra pair. Boost each centre by 1.05 in its comparisons against
private rays, since k ≤ 3. Define the cost Ĉ after transfers
as in 042c. At a centre take the minimum imbalance over its
three bases and count all three sharing pairs in the fourth
harmonic. The argument for (2) there gives

    10⁷ ≤ 15850 U + 94500 + Σ Ĉ,                                 (3)
    U = 57 − E − 2M.

In fact the diagonal term is now 3000·12·21/8. Of the 66 basis
pairs, nine share a ray. Each extra pair gives one contact, or
three if at a centre. The turn proof uses any bases attaining
the minima, so no change is needed.

At private rays add at most 7875 for each centre blocker to the
costs in 042c. This pays for the third harmonic summand per
blocker, since j ≤ 21/8 there. We claim

    Σ_private Ĉ ≤ 27·289060 + 44920(2E−M−54) + 7875 M − 92040 A.  (4)

Here is a check of the range of the private estimates, since
the k bounds have changed.

* q ≤ 2. At q = 2 necessarily m = 2 and both centres use the
  boost. At q = 1 the only possibility with m ≥ 4 would be
  m = 4 in L, with k = 6. The three private blockers would
  have k ≤ 2, hence all in L, impossible with only two other
  loose bases. Thus the cases with centre blockers are covered
  by 042c without its m = 3, q = 2 exception.
* At q = 0 the estimates for m ≤ 4 of 042c allow all incoming
  private marks. If m ≥ 5 the ray is in L. It can contact at
  most two other loose bases, and at most one W ray per star
  by uniqueness of the common perpendicular with the centre.
  Thus m = 5, with three W blockers of k ≤ 3, all with m = 1.
  These three are outside the arrows and can be used by only
  this ray.
* The m = 5 bound of 042c was proved for no incoming marks.
  Here at most the two L blockers can send a mark. This
  weakens them in the comparison and does not change any
  reserve, since the ray itself marks none. Allow the two
  transfers of 20644 on top of the original 423820.

Before the extra harmonic summands and the m = 5 correction,
the private caps are 289060 + 44920(m−2) for 2 ≤ m ≤ 5, and
152100 for m = 1. Each m = 1 saves 92040 against the affine
formula. The m = 5 correction is at most 41288(d−A)/3, paid
by the savings outside the arrows. Summing m over private
rays gives 2E−M, proving (4).

At a centre we verify below

| m | Ĉ at most |
|---:|---:|
| 2 | 530000 |
| 3 | 715000 |

Thus Σ_C Ĉ ≤ 3·530000 + 185000(M−6). Substituting this and
(4) into (3), the coefficient of E is 73990. Apply (2), then
(1), to obtain

    10⁷ ≤ 10⁷ − 3910 + 79260(M−6) − 55045 A
        ≤ 10⁷ − 3910 − 15415 A.

This is the desired contradiction.

## 5. The local calculation at a centre

Run in this directory with assertions enabled.

    g++ -std=c++17 -O3 -march=native threefold.cpp -o /tmp/ks-threefold
    python3 -B ../turn-count/sample_tangent.py | /tmp/ks-threefold

[threefold.cpp](threefold.cpp) uses the directed tables of
[040c](../turn-count/040c-tangent-turns.md). The m = 2 and
m = 3 checks visit 70006 and 334748 boxes respectively.

Use angles modulo π as in
[040b §6](../turn-count/040b-turns-and-the-fourth-harmonic.md).
The three mate frames have phases 0,a,b modulo π/2. Sort the
three successive gaps in cyclic order by rotation and reflection,
so a ≤ b−a ≤ π/2−b. Rotating all angles by π/2 if needed leaves
at least one of the m private blockers in the first half. Sort
their angles βᵢ. These symmetries justify the box omissions.

The winning threshold at azimuth u is the minimum over the
three shifted mate envelopes of 040b. Take the positive part
of the maximum blocker threshold minus this minimum, with
blocker ratio 1/1.05. Its mean times 10⁷ gives the probability
cost. Add 43400 per blocker for transfers. Use three sharing
terms with arguments a,b,b−a, and three contact terms per
blocker with arguments βᵢ, βᵢ−a, βᵢ−b. For each blocker add
the minimum over these three directions of the tangent penalty
in 040c. Finally subtract the best turn lower bound over the
pairs of blockers as in 040c, since there is room for just one
matched pair.

Let δ = wπ/N, N = 1024, be the box side. Round independently
to the corners with the same means. The probability cost has
rounding error at most 10⁷(5/32 + 2/15)δ², since there are now
two shifted mate phases in the argument of
[031e](../flat-continuation/031e-path-of-high-rays.md). Each
shift can be treated separately keeping the original maximising
branch. At corners all mate envelope cusps are sample points
on the azimuth grid of spacing π/(2N). As in 040b, applying
the trapezoid estimate interval by interval costs at most
10⁷·5π²/(192N²).

The harmonic rounding correction is at most
3000·24·35δ²/8 by 040b. Indeed the three sharing terms involve
four individual phase appearances and the contact terms at most
5m further angles counted with repetitions. For the minimum of
the three tangent penalties use the global Lipschitz bound in
040c. The expected maximum displacement of the three arguments
is at most 3δ/2 by summing the three expected coordinate
displacements. The correction per blocker is therefore at
most 18000·(3√2/2)·3δ/2. All errors are covered by

    ceil((33000000 w² + 3000000)/N²) + ceil(181000 m w/N).

The program takes the largest corner bound plus these corrections
and subtracts the turn lower bound on the box. It recursively
bisects unresolved boxes and exits nonzero on any failure at
the finest grid.
