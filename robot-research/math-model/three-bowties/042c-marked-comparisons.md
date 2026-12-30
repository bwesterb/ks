# Marking private comparisons excludes line 6

**Theorem.** Let 29 or 30 distinct real rays in dimension three
have exactly eleven orthogonal triples. Include every perpendicular
pair and every triple. Suppose each ray is in one or two triples
and each ray in two triples has at most one mate in two triples.
Call rays in two triples centres, the others private. Write w for
the number of centres and s for the number of triples with two
centres. If the rays are uncolourable, the number E of perpendicular
pairs outside the triples satisfies

| Rays | w | s | Necessary E |
|---:|---:|---:|---:|
| 29 | 4 | 0 | **≥ 37** |
| 29 | 4 | 1 | **≥ 36** |
| 29 | 4 | 2 | **≥ 35** |
| 30 | 3 | 0 | **≥ 36** |
| 30 | 3 | 1 | **≥ 35** |

The second row and [031g](../flat-continuation/031g-line-six-at-most-35.md)
exclude [line 6](../flat-data/flat11.txt#L6) altogether. The first
row recovers [043b](../winner-promotion/043b-four-bowties-need-37.md)
by a different argument. The remaining rows sharpen
[040c](../turn-count/040c-tangent-turns.md) by one. No graph
enumeration is needed for these lower bounds. The numerical checks
enclose local inequalities on at most five angles.

The main idea is to use the pairing of blockers in
[031e](../flat-continuation/031e-path-of-high-rays.md) inside the
turn bound of 040c. At a private ray with three extra neighbours,
two of them lie in the same angular quarter. Mark those two
comparisons, with an exception near a mate direction. A single
mark allows a different comparison weight. A mark at both ends of
an edge allows us to reduce both endpoint penalties by reserving
part of each turn reward that uses the edge.

## 1. The bound with reserves

Use the notation of [040b](../turn-count/040b-turns-and-the-fourth-harmonic.md)
and 040c. At a ray x let m count extra neighbours, q count centres
among them, z count centre mates in its bases and k = m+q+z.
By [031c](../flat-continuation/031c-bases-and-ends.md) we have
k ≤ 5 at a private ray, k ≤ 4 at a centre and k(x)+k(y) ≤ 7
on every extra pair. The blockers of x are its extra neighbours
and, only at a centre, its centre mate if present.

For a uniform direction p take the strength of a ray x to be
|p·x| using unit representatives. Select every centre strongest in
some incident base, then the private winners in still unhit bases.
Every conflict is a blocker pair. We may choose separate positive
weights for each comparison and charge a conflict to the weaker
end in that comparison. Ties are null events. Let P(x) be 10⁷
times the probability that x wins some incident base and loses to
some blocker. Thus uncolourability implies Σ P(x) ≥ 10⁷.

For a base through x avoiding blocker y, let β be the angle from
y to the nearer mate of x in that base. Define

    D(x,y) = min over such bases of (1−√2 tan β)₊,
    G(a) = (1−2a)₊.

Use the fourth harmonic of 040b. For a transition matrix R between
bases write J = (35 Σ Rᵢⱼ⁴−63)/8. At an entry of modulus a let u
be the smaller over the larger modulus of the other entries in its
row, and v the analogous column ratio. Use zero for 0/0. Set

    V = Σ over entries [G(a)−(1−√2 u)₊−(1−√2 v)₊]₊.

We sharpen (1) of 040c slightly by the same checker, as detailed
in §5 below,

    18000 V + 3000 J ≤ 15850.                                  (1)

Write L(x) as in §2 of 040b. At the x end of each contact between
disjoint bases add j(cos² 2β), where

    j(t) = (−77+210t+35t²)/64.

Count each pair of bases separately. For example, a private ray
adds two terms per centre extra neighbour. A pair of adjacent
centres supplies one contact between their other bases. At each
centre also add (7+35 cos² 2α)/8 for the pair of bases sharing it,
where α is the angle between the mate frames. These costs bound
the sum of J over pairs sharing a ray or having a contact.

Choose any symmetric reserves b(x,y) ≥ 0 on blocker pairs. Set

    A(x,y) = [18000 D(x,y)−b(x,y)]₊,
    B(x) = maximum over matchings of blockers at x of
             Σ matched pairs y,z [18000 G(|y·z|)−b(x,y)−b(x,z)]₊,
    C(x) = P(x) + Σᵧ A(x,y) + 3000 L(x) − B(x).

If U counts pairs of disjoint bases without a contact, then

    10⁷ ≤ 15850 U + 3000·231/8 + Σₓ C(x).                     (2)

Indeed for each matched turn y−x−z with positive reward, deduct
A(y,x)+A(z,x). No directed incidence is deducted twice. Since
b(y,x)+A(y,x) ≥ 18000 D(y,x), the net reward is at most

    18000 [G(|y·z|)−D(y,x)−D(z,x)]₊.

Supply the turn by bases attaining the minima at y and z. As in
040c, the two ratios for the entry |y·z| are the tangents in the
two minima. The blockers are nonorthogonal, so the entry gives
zero whenever the matrix has a zero. Positive contributions thus
require one of the U pairs. Distinct turns assigned to a pair of
bases use distinct entries by uniqueness of the common
perpendicular. Hence Σ B−Σ A ≤ 18000 Σ_U V. Apply (1) and the
nonnegative sum of J over ordered pairs of bases, whose eleven
diagonal entries are each 21/4. This proves (2).

## 2. Comparisons and local bounds

Keep the centre comparisons of 040c. Against a private extra
neighbour boost the strength of a centre with k ≤ 3 by 1.05.
Use ordinary strength at k = 4 and on all centre-centre pairs.

At private rays make marks by these rules, using angles modulo π
in the plane perpendicular to the ray.

* At m = 3 and q ≤ 1 choose two blockers in a common quarter
  between the mate directions and mark both. If a centre blocker
  has β ≤ 3π/64, instead mark none.
* At m = 4 and q = 0 mark all four.
* Otherwise mark none.

Only marks on private-private pairs have an effect. For a single
mark multiply the strength of the marking ray in this comparison
by 39/40. For two marks use ordinary strength and take b = 5700.
All other reserves are zero. With no marks use ordinary strength
on a private-private pair.

For bookkeeping, move costs among rays without changing their sum.
Write Ĉ for the resulting cost.

* On a boosted comparison move 43400 from the private ray to the
  centre.
* On an extra pair between a centre with k = 4 and a private ray
  with m ≥ 2 move 3100 from the centre to the private ray.
* On a singly marked private-private pair move 20644 from the
  marking end to the other end.

The local bounds are as follows.

| Private m | Bound on Ĉ |
|---:|---:|
| 0 | 0 |
| 1 | 152100 |
| 2 | 289060 |
| 3 | 333980 except 339700 when q = 2 |
| 4 | 378900 |
| 5 | 423820 |

For centres take the C′ column of §3 of 040c with two changes.
At (z,m,q) = (1,2,0) use C ≤ 444750, giving C′ ≤ 531550.
At k = 4 deduct 3100 per private extra neighbour with m ≥ 2.
In particular no comparison or reserve changed at a centre.
The numerical verification is in §5.

## 3. Counting

Put r = 33−2w, the number of private rays, and let ℓ count the
centres with k ≤ 2. Write

    d = Σ_private (2−m)₊,        h = Σ_private (m−2)₊.

A private ray with m = 3 and q = 2 has k = 5, so both centre
neighbours have k ≤ 2. Their common perpendicular determines the
ray. The private sum therefore satisfies

    Σ_private Ĉ ≤ 289060 r + 44920 h − 136960 d + 5720 binom(ℓ,2).

For centres take the upper bounds just given but deduct 3100 at
k = 4 even for private extra neighbours with m = 1. Add back at
most 3100 d globally, since each such private ray has only one
extra neighbour. Call the bound after the full deduction T. Put

    Δ = T − 60770 m − 7925 q − B_z,
    B_0 = 361490,         B_1 = 410010.

| z | m | q | k | T | Δ |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 15750 | −345740 |
| 0 | 1 | 0 | 1 | 233400 | −188860 |
| 0 | 1 | 1 | 2 | 247000 | −183185 |
| 0 | 2 | 0 | 2 | 437800 | −45230 |
| 0 | 2 | 1 | 3 | 449400 | −41555 |
| 0 | 2 | 2 | 4 | 467500 | −31380 |
| 0 | 3 | 0 | 3 | 543800 | 0 |
| 0 | 3 | 1 | 4 | 575300 | 23575 |
| 0 | 4 | 0 | 4 | 627600 | 23030 |
| 1 | 0 | 0 | 1 | 197149 | −212861 |
| 1 | 1 | 0 | 2 | 374400 | −96380 |
| 1 | 1 | 1 | 3 | 396000 | −82705 |
| 1 | 2 | 0 | 3 | 531550 | 0 |
| 1 | 2 | 1 | 4 | 562400 | 22925 |
| 1 | 3 | 0 | 4 | 604700 | 12380 |

Use the two identities of 040b,

    h = 2E − Σ_centres m − 2r + d,
    U = 55 − w − s − E − Σ_centres (m+q/2).

Indeed each extra pair gives a contact per choice of incident
bases, and each adjacent pair of centres gives one more. Now (2)
implies

    10⁷ ≤ F + Σ_centres Δ + 5720 binom(ℓ,2) − 88940 d,
    F = 289060 r + 44920(2E−2r) + 15850(55−w−s−E)
        + 3000·231/8 + (w−2s) B_0 + 2s B_1.                   (3)

F increases by 73990 per additional extra pair. At the largest E
to exclude we have

| w | s | E | 10⁷−F |
|---:|---:|---:|---:|
| 4 | 0 | 36 | 14925 |
| 4 | 1 | 35 | 7725 |
| 4 | 2 | 34 | 525 |
| 3 | 0 | 35 | 36115 |
| 3 | 1 | 34 | 28915 |

## 4. Why the margins suffice

Call k = 4 saturated. Positive Δ requires saturation and is at
most 23575. A centre with k ≤ 2 loses at least 45230. When
ℓ ≥ 2 even after charging each such centre 8580 towards the
binomial term, the losses outweigh the at most two gains. This
covers all ℓ ≥ 2 since ℓ ≤ 4. Henceforth ℓ ≤ 1 and the binomial
term vanishes.

If d ≥ 1 and at most three centres are saturated, the gains
cannot cover 88940. Four saturated centres forbid any extra
pair among them by the k sum bound. Then q = 0 throughout,
giving gains of at most 23030 each and 12380 each at z = 1.
Thus the net gain is at most 3180, and negative when s = 2.
All entries of the table suffice.

Suppose d = 0. Use the two consequences of Rule V proved in §5
of 040b.

1. For saturated centres in no common base there must be an
   extra pair from one to a centre mate of the other.
2. With four centres any saturation implies ℓ ≥ 1 or an extra
   pair of centres.

In particular two z = 0 centres cannot both be saturated.
Simultaneous saturation of a z = 0 and a z = 1 centre would
require an extra pair to the latter's centre mate. That mate
has k ≤ 3 and q ≥ 1, so loses at least 82705. This outweighs
even three gains. In all remaining cases there can be either
one saturated z = 0 centre or at most two saturated z = 1
centres.

With four centres and some saturation we have a loss of at
least 41555 by part 2. Indeed an extra pair of centres has an
end with k ≤ 3 and q ≥ 1. When s = 2 the loss is at least
82705. For s = 0 there is at most one gain. For s = 1 the
largest possible net gain is bounded by 2·22925−41555 = 4295.
All three rows follow.

With three centres and s = 0 the one possible gain suffices
for a contradiction. For s = 1 a single gain also suffices.
If both z = 1 centres are saturated, their total gain is at
most 24760 when q = 0 at both. Otherwise the remaining centre
loses at least 41555. This finishes the proof of (3)'s
incompatibility with the five rows.

## 5. Angular checks

Run from this directory with assertions enabled.

```sh
bash verify.sh
```

[verify.sh](verify.sh) runs the matrix and local checkers of
040c with just the two tightened caps in §§1–2. In (1) the
no-active-entry case needs 3000·21/4 = 15750. The active cases
visit 2224 and 15249 boxes for the two signs, the smallest side
being 1/32768. The 25 local checks include the improved centre
bound C ≤ 444750, ordinary m = 1 cases and the m = 3, q = 2
case. The latter is unmarked and has all blockers of k ≤ 2, so
cannot receive marks. [counts.py](counts.py) checks (3) directly
over an overestimate of possible rows as a cross-check on §4.

The new private checks use [samples.py](samples.py) and
[paired.cpp](paired.cpp). The labels give the blocker ratio
relative to x, the reserve and the change to C at the private end.

| Label | Blocker | Ratio | Reserve | Change |
|---|---|---:|---:|---:|
| n | ordinary private | 1 | 0 | 0 |
| a | centre of k = 4, m(x) ≥ 2 | 1 | 0 | +3100 |
| b | centre of k ≤ 3 | 1.05 | 0 | −43400 |
| r | marked only at the opposite end | 39/40 | 0 | +20644 |
| t | marked only at x | 40/39 | 0 | −20644 |
| d | marked at both ends | 1 | 5700 | 0 |

An extra centre neighbour contributes two harmonic terms. The
private checker covers the following possibilities.

* At m = 1 the new case is r. At m = 2 the labels nn, bn, bb,
  na, nr, rr, ra, rb suffice. With two centre blockers k ≥ 4
  here, so both blockers must use ratio 1.05.
* At m = 3 and q ≤ 1 no centre blocker has k = 4. In the case
  of no marks, rotate and reflect to put the centre blocker in
  [0,3π/64] and use bnn, bnr or brr. Otherwise put the marked
  pair in [0,π/2] and use tt, td, dd, tb or db, with n, r or b
  for the remaining blocker and at most one b. If the centre
  belongs to the pair, restrict its angle to
  [3π/64,π/2−3π/64]. These closed boxes cover both marking
  rules at the threshold.
* At m = 4 and q = 0 every label is t or d. At q = 1 we have
  k = 5, so every blocker has k ≤ 2 and bnnn suffices. Also
  check nnnn for use in deletion.
* At m = 5 all blockers are ordinary and have k ≤ 2. One
  quarter contains at least three. In the first four gaps
  starting from its boundary, two consecutive gaps have total
  length at most π/4. Delete their common endpoint. By the gap
  formula and concavity as in §4 of 040b the increment when it
  is restored is bounded in P by
  10⁷(2f(π/8)−f(π/4)) ≤ 17621, where
  f(t) = 2 arcsin(sin(t/2)/√2)/π. This constant is checked in
  samples.py. The added penalty is at most 18000 and the added
  harmonic term at most 7875. The matching can only improve.
  Thus 378900+17621+18000+7875 = 422396 suffices.

Here are the changes to the error calculation in §6 of 040b.
The private checker uses N = 4096 angle steps per π, azimuth
step π/(2N), and box side δ = wπ/N, with w here the grid width.
Blocker ratios are between 39/40 and 1.05. As in 040b round each
angle independently to box endpoints preserving means. Rounding
P costs at most 10⁷·5δ²/32 and the azimuthal trapezoid correction
is at most 10⁷·5π²/(192N²). The quarter boundaries are grid
boundaries throughout the subdivision once testing starts at
width N/4.

The penalty for each blocker has second derivative at least
−3·18000 on smooth branches, by §5 of 040c. Truncating after
subtracting a reserve preserves this lower curvature bound
because the new branch switches have upward derivative jumps.
The rounding correction per penalty is at most 3·18000 δ²/8.
Each harmonic term costs at most 3000·35 δ²/8 as in 040b.
There are at most four penalties and five harmonic terms. The
whole correction, including the trapezoid error, is covered by

    ceil((18000000 w² + 3000000)/N²).

For the matching take the minimum of G over each angle-difference
interval using endpoints and possible multiples of π, then
subtract the reserves with a floor at zero. Maximise over the
matchings of at most four blockers. Directed integer tables and
box recursion otherwise follow 040c. There are 32 private checks.
The largest visits 221610 boxes, for ddtt.
