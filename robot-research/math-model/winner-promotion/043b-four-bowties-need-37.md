# Four bow-ties need at least 37 extra pairs by averaging

**Theorem.** Suppose four disjoint bow-ties and three loose bases
are the full list of bases on 29 distinct real rays in dimension
three. If the system is uncolourable, the number E of orthogonal
pairs outside these bases satisfies **E ≥ 37**.

This replaces the E ≤ 36 part of the graph search in
[026f](../flat-winners/026f-no-36.md) and
[026g](../flat-winners/026g-no-four-bowties.md) by averaging over
the sphere. It combines [043](043-promoting-the-centres.md) and
[040c](../turn-count/040c-tangent-turns.md). All discrete counts
below are by hand. The numerical checks bound functions of at most
four angles. The full four-bow-tie exclusion was already known.

The useful distinction is between the sixteen wings W of the
bow-ties and the nine loose rays L. Promoting centres in the
selection rule makes an extra neighbour beyond the second cheaper
at W than at L. Counting the contacts available to the three loose
bases forces several of those extra neighbours to be at W.

## 1. Four possibilities at equality in 040c

Write C for the four centres. At any ray let m count extra
neighbours, q the centres among those neighbours, and
k = m+q+[W]. Write mq as two digits for the type of a ray. As
in [040b](../turn-count/040b-turns-and-the-fourth-harmonic.md),
k ≤ 4 at C, k ≤ 5 at private rays and k sums to at most seven on
an extra pair. A private ray means a W or L.

By 040c it suffices to exclude E = 36. Put

    d = Σ_private (2−m)₊.

At E = 36, §§3–4 of that note give the following necessary condition,
since one more pair increases its F by 84800.

    0 ≤ 46325 + Σ_centres Δ − 86800 d.

Here are the relevant upper bounds on Δ from 040c.

| Type | 00, 10, 11 | 20 | 21 | 22 | 30 | 31 | 40 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Δ ≤ | −172000 | −39600 | −36000 | −25900 | 0 | 29700 | 29800 |

This excludes m ≤ 1 at centres even with three positive terms. Call
the k = 4 centres saturated. Each pair of saturated centres costs
a distinct unit of d by part 1 in §5 of 040b. Also each 40 requires
a distinct deficient wing. Indeed its four neighbours are private
and at most three can lie in loose bases since a ray can meet only
one ray per outside base. A wing hit by a 40 has k ≤ 3 and
m,q ≥ 1, hence m = q = 1. Use these two lower bounds on d separately.

Three or more saturated centres force d ≥ 3, impossible. With at most
one, even d = 1 is impossible. With exactly two, d ≥ 1 and the only
chance is for both to give positive terms. Two 40s force d ≥ 2.
A 31 requires a centre neighbour of type 21, whose loss of 36000
exceeds 46325 + 2·29800 − 86800. Thus d = 0 and there is at most
one saturation.

A 40 is now impossible. A 22 requires two 21s, too expensive. In
the absence of a 31, any 21 requires another 21 and there is room
for at most one 20. A 31 requires one 21 and leaves room for at
most one further 20. This gives the four rows below, where M is
the sum of centre degrees and b counts extra pairs of centres.

| Centre types | M | b |
|---|---:|---:|
| 30 30 30 30 | 12 | 0 |
| 20 30 30 30 | 11 | 0 |
| 21 30 30 31 | 11 | 1 |
| 20 21 30 31 | 10 | 1 |

In particular there is at most one centre with k ≤ 2. A private
ray with k = 5 can only have neighbours with k ≤ 2. Among private
rays these are all loose since d = 0. A wing can meet at most
three loose rays, a loose ray at most two other loose rays outside
its own base. This leaves just the following possible private types.

* W may be 20, 21, 30 or 31.
* L may be 20, 21, 22, 30, 31 or 40.

For example a 40 wing would need four loose neighbours, a 41 loose
ray would need three, and a 32 loose ray would need two centres
of k ≤ 2. All are impossible.

## 2. Two different centre weights

Choose a direction uniformly on the sphere and take absolute
projections. In selecting base winners multiply the projection of
a centre by **100/97**. Select each centre winning at least one of
its bases and the private winners of bases still uncovered. Every
base contains exactly one selected ray. For an extra pair between
selected rays compare projections again with the centre multiplier
**1.08**, assigning the conflict to the weaker end. Ties are null.

Let P(x) be 10⁷ times the probability x wins a base and loses a
comparison to some extra neighbour, whether selected or not.
Then Σ P(x) ≥ 10⁷ by uncolourability. Use the penalty D, harmonic
term L(x), and turn matching M(x) of 040c. Write

    C(x) = P(x) + 13824 Σᵧ D(x,y) + 2304 L(x) − 13824 M(x).

The geometric part of 040c is independent of the winner rule.
Multiplying its matrix bound V + J/6 ≤ 8/9 by 13824 and using the
same path assignment and fourth harmonic gives

    10⁷ ≤ 12288 U + 2304·231/8 + Σₓ C(x),                     (1)

where U = 55−4−E−M−b = 15−M−b counts disjoint base pairs without
contact.

The new angular bounds are

    W    C(x) ≤ 268700 + 35100(m−2) + 71300 q,
    L    C(x) ≤ 293700 + 43700(m−2) + 73300 q.

| Centre type | 20 | 21 | 30 | 31 |
|---|---:|---:|---:|---:|
| C(x) ≤ | 358000 | 450000 | 420000 | 521000 |

Section 4 below verifies these bounds directly with the new ratios.

## 3. The compulsory wing contribution

Let p = Σ_W (m−2), a count of the extra neighbours beyond two
per wing. Let t count CW extra pairs and u count CL extra pairs.
Thus u = M−2b−t. A CW pair joins distinct bow-ties. Its wing is
the common normal to their centres, so each unordered pair of
centres accounts for at most one CW. A pair of orthogonal centres
cannot support such a CW since it would complete a base, contrary
to the pair being extra. Hence t ≤ 6−b.

The total m on loose rays is 72−M−32−p = 40−M−p. At most three
LL pairs use at most six of these ends. A CL pair consumes two
distinct contacts between loose bases and the eight bases with
centres. At most 24−2u such contacts remain for WL pairs. Consequently

    40−M−p ≤ 6 + u + (24−2u),
    p ≥ 10−M+u = 10−2b−t ≥ 4−b.                                 (2)

The private contribution to (1) is at most

    16·268700 + 35100 p + 71300 t
     + 9·293700 + 43700(22−M−p) + 73300(M−2b−t).

Its coefficients of p and t are −8600 and −2000. By (2) substitute
p = 10−2b−t first. The resulting coefficient of t is positive, so
then substitute t = 6−b, giving p = 4−b. The four final bounds are

| M | b | Centre contribution | Entire right side of (1) at most |
|---:|---:|---:|---:|
| 12 | 0 | 1680000 | **9996092** |
| 11 | 0 | 1618000 | 9916780 |
| 11 | 1 | 1811000 | 9961492 |
| 10 | 1 | 1749000 | 9882180 |

All contradict (1). This proves the theorem.

## 4. Checking the angular estimates

The checker adapts the directed angle tables and subdivisions of
040c. In the notation of 043 put

    H(d,u) = d |cos u| / √(1+d²cos²u),
    Q(d,u) = max(H(d,u), H(d,u−π/2)).

At fixed azimuth u the winning thresholds are

    W    max(H(100/97,u), H(1,u−π/2)),
    L    Q(1,u),
    C    min(Q(.97,u), Q(.97,u−α)).

For W put the centre mate at angle zero. For C use the second
mate-pair angle α in [0,π/4] by reflection. As in 043 take the
positive part of the maximum blocking threshold minus the winning
threshold and average over u modulo π. A blocker at angle β uses
H(d,u−β) with d = 1.08 for a centre blocking a private ray, the
reciprocal for a private ray blocking a centre, and one otherwise.
Multiply by 10⁷ to obtain P(x).

As in 040c, the grid has N = 1024 steps per π in each mark or
rotation and 2N in azimuth. For box side δ = wπ/N, rounding
each coordinate independently to an endpoint preserving the mean
costs at most δ²/6 for blockers and δ²/(4π) for the rotation in
probability units, by 043. In particular the curvature bound works
since (1+3·1.08²)16/(25√5) < 4/3. For the azimuth trapezoid add
at most (1/36+1/40)(π/N)², including the two off-grid corners of
the wing threshold. The slope drops there are at most
(1+100/97)/(1+1/2)^(3/2) < 6/5 as in 043.

Use the tangent and harmonic corrections of §5 in 040c. The
coefficient of δ² in the smooth terms is bounded by

    10⁷(1/6 + 1/(4π)) + 13824·8·3/8 + 2304·14·35/8.

After multiplication by π² this is below 30000000. Thus we add

    ceil((30000000 w² + 6000000)/N²)

and the 040c allowance ceil(150000 w/N) for each mark whose box
can cross a branch switch or shifted cusp at a centre. The
matching uses lower bounds on the full box. The remaining
terms use upper bounds at corners with the indicated corrections.
The numerical checks use integer arithmetic throughout.

Run in this directory after the 040c checks.

```sh
g++ -std=c++17 -O3 -march=native check_promoted.cpp -o /tmp/ks-promoted
python3 -B sample_promoted.py | /tmp/ks-promoted
```

All fourteen checks finish. The largest uses 303353 boxes and
437100 corner evaluations, for the type 30 centre. The program
exits with an error on any unresolved box.
