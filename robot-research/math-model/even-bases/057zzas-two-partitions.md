# Exactly three ways for thirty rays to have two disjoint basis partitions

**Theorem, computer-assisted.** Suppose 30 distinct real
rays in dimension three have two partitions into orthogonal
triples, with no triple common to both partitions. There
are **exactly three incidence patterns** up to relabelling.
Each admits a real placement with no perpendicular pairs
besides the 60 specified ones.

A compact description uses one line per pattern. Each
line gives the ten bases of the first partition, listing
the indices of the three bases they meet in the second.
The ray labels are the intersections, so e.g. 012 in the
first position gives three rays used respectively in
bases 0,1,2 of the other partition.

    I     012 034 056 135 147 248 279 369 589 678
    II    012 034 056 135 178 247 269 389 468 579
    III   012 034 056 137 158 247 268 359 489 679

The three are distinguished by colouring counts for the
specified bases. Counts also hold in the particular
placements below, which have no extra edges.

| Pattern | Zero-one colourings | Named proper three-colourings |
|:---:|---:|---:|
| I | 65 | 192 |
| II | 60 | 168 |
| III | 60 | 144 |

For comparison, the [dodecahedral system](057zzal-dodecahedral-frames.md)
has 36 and 60 respectively, with a nonbipartite cubic dual.
The present classification concerns bipartite duals.
Together with [057zzam](057zzam-minimum-even-bases.md)
it classifies differences between two partitions of any
set of at most 31 rays. Delete all common bases. Any
nonempty remainder has size 27 with the cyclic pattern,
or size 30 as here.

## 1. Six candidates

The cubic dual has girth at least five as in 057zzam.
It is connected since each component would give a
nonempty even family and need 27 rays. It is bipartite,
with one side per partition. Of the 5,783 cubic duals
from [057zzaq](057zzaq-full-binary-rank.md) precisely
ten are bipartite. One fails the initial binary equations
and three more fail sign propagation in 057zzam §3.
At most 17 free bits occur.

Here are the labelled candidates in the order emitted.
Each character is a ray, with 0 through 9 and A through T
representing 0 through 29. Each word is a basis.

    1   012 39C 4EG 5AF 6DI 7BJ 8HK LMN OPQ RST
        034 156 278 9AB CDL EFO GHR IPS JMT KNQ
    2   012 39B 4EG 5AF 6CI 7DJ 8HK LMN OPQ RST
        034 156 278 9AL BCD EFO GHR IPS JMT KNQ
    3   012 39B 4EG 5AF 6CH 7DJ 8IK LMN OPQ RST
        034 156 278 9AL BCD EFO GMR HIS JPT KNQ
    4   012 39B 4DF 5AE 6CH 7GJ 8IK LMN OPQ RST
        034 156 278 9AL BCO DER FGP HIS JMT KNQ
    5   012 39B 4DF 5AE 6HJ 7CI 8GK LMN OPQ RST
        034 156 278 9AL BCO DER FGP HIS JMQ KNT
    6   012 39B 4DF 5AH 6EJ 7CI 8GK LMR NOS PQT
        034 156 278 9AL BCN DEM FGP HIQ JKO RST

The [polynomial checker](even_partitions.py) verifies
these lists directly against the graph outputs. Use the
construction order of 057zzam §4. Insert the specified
seed rays in order. After every insertion keep filling
the least missing label with at least two constructed
perpendiculars, by the cross product of its two least
such perpendiculars in order. No common factors are
removed.

## 2. Three exclusions

For candidates 1,2,4 put 0,1,2 along the coordinate axes.
Use seed labels 0,1,3,5,9 with

    v₃ = (0,a,1),     v₅ = (b,0,1),     v₉ = (c,−1,a).

Take a,b positive by independent reflections. The
normalization is valid as in 057zzam §4, with c ≠ 0 by
distinctness from 4. We also have a+bc ≠ 0 since 5 and
9 share a neighbour 10 and 9,10 already have a different
third ray. Put

    h = a²b−ac+b,         Q = h² + a² + b²c² + c².

**Candidate 1.** The checker divides v₂₈·v₂₇ exactly by
a+bc. For the quotient it tests the three substitutions

    c = −t,      c = abt/(1+t),      c = ab+t.

After clearing the positive denominator each result
has all nonzero coefficients of the same sign and at
least one term. Thus none can vanish for t > 0. The
last also has a nonzero constant coefficient in t.
Together they exclude all c ≠ 0.

**Candidate 2.** Raw expansion gives the required zero

    v₂₉·v₂₈ = −bc³ (a²+c²+1)² (b²+1)² (Q−a²)²
                · (a²Q + a²c² + a²+c²).

Every factor is nonzero, a contradiction.

**Candidate 4.** Here the required zero is

    v₂₈·v₂₇ = (a²+1)² (ab−c) h c (a+bc) (b²+1)² (Q+c²).

The factor ab−c cannot vanish since that would zero
the constructed v₂₅. Similarly h = 0 would zero v₁₈.
Every constructed cross product must be nonzero in a
placement by distinctness. This eliminates candidate 4.

## 3. Exact placements of candidates 3,5,6

These are patterns I,II,III respectively. Start each
with seed labels 0,1,3, representing the first two axes
and (0,1,1). The parameter c in each case is any real
root in the indicated interval. The polynomial changes
sign across the interval.

**I.** Continue with seeds 5,9.

    c³ − 9c² + 8c − 12 = 0,       8 < c < 9,
    v₅ = (1,0,1),     v₉ = (c,−1,1).

**II.** Continue with seeds 5,7,9.

    9c⁴ − 76c³ + 64c² − 64c + 64 = 0,       0 < c < 1,
    v₅ = (1,0,2),
    v₇ = (−81c³ + 756c² − 968c + 192, 1120, 0),
    v₉ = (c,−1,1).

**III.** Continue with seeds 7,9,13.

    5c⁶ + 22c⁵ + 21c⁴ + 16c³ − 28c² − 136c − 100 = 0,
    0 < c < 2,
    w = −435c⁵ − 1514c⁴ − 317c³ − 912c² + 3826c + 8672,
    v₇ = (w,1640,0),    v₉ = (c,−1,1),    v₁₃ = (1,1,1).

Compute all remaining representatives by §1. Reduce
every dot product by the defining polynomial. All
required edges have zero remainder and every other
dot product is coprime to that polynomial. Each cross
product of two different representatives likewise has
at least one coprime component. This checks distinctness
and the entire perpendicularity graph using only integer
arithmetic. Irreducibility is unnecessary.

To obtain the colouring counts, choose one ray per
basis of the first partition avoiding earlier choices
of a basis of the second partition. Each perfect matching
so obtained is a zero-one colouring. Two disjoint ordered
matchings determine all three named colour classes.

## 4. Reproduction

To check just the three exclusions and three constructions
against the displayed lists, run in this directory

    python3 -B even_partitions.py --standalone

To include the exhaustive generation, use C++20 with
assertions enabled. Renamed old entry points may give
warnings.

    g++ -std=c++20 -O3 -DEVEN_TWENTY even_duals.cpp -o /tmp/even-duals20
    g++ -std=c++20 -O3 even_signs.cpp -o /tmp/even-signs
    /tmp/even-duals20 | python3 -B even_partitions.py --filter | \
        /tmp/even-signs | python3 -B even_partitions.py
