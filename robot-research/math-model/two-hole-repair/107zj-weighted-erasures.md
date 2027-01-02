# Counting missed bases across three disjoint selections

A proper partial labelling by three colours gives a different
label to perpendicular rays whenever both are labelled. The
unlabelled rays are holes. For a list of T bases, let r(x)
be the number containing ray x. Use all perpendicularities
on the covered real rays in dimension three. Write

    R = Σ_{holes x} r(x).

This equals the sum over labels of their numbers of missed
bases. Thus in an uncolourable family R ≥ 3.

**Theorem, using computer-assisted bounds.**

* At T ≤ 13 on at most **33** covered rays one can achieve
  R ≤ 3. Thus an uncolourable family admits **three disjoint
  independent selections, each missing just one basis**.
  At T = 13 on at most 30 covered rays one can also prescribe
  any given shared ray to occur in one of these selections.
* At T ≤ 16 on at most **37** covered rays one can achieve
  R ≤ 4. In an uncolourable family at least two selections
  miss just one basis, and the third misses at most two.
* At T = 14 or 15 in a ray-critical KS family of order at
  most 30 with all geometric bases, one can achieve R ≤ 4
  with **at most three holes simultaneously**.

The first two statements need neither criticality nor all
geometric bases. One missed basis per class does not mean
only one unlabelled ray. For example in the first statement
with uncolourability the possible hole multiplicities are
3, 2+1 and 1+1+1. A flat system cannot have a single hole.
The three labels need not be realized by three perpendicular
45° caps, a stronger demand studied in
[085](../three-poles/085-three-perpendicular-poles.md).

## 1. Erasing by weight

Give the rays positive integer weights wₓ. Let W be their sum.
Use a uniform random orthogonal frame. As in
[062d](../frame-cover/062d-two-holes-through-twenty-nine.md),
the tentative label of x is its largest absolute coordinate
index. Rank by the sum of the other absolute coordinates
divided by the largest, smaller scores stronger. Ignore ties
of measure zero.

Process from strongest to weakest. Include x, evicting
already included neighbours of its tentative label, if this
gives a positive gain in weight. The labelling remains proper.
Let Cₓ be the neighbours of x with the same tentative label
and stronger score. The final unlabelled weight is at most

    Σₓ min(wₓ, Σ_{y in Cₓ} wᵧ).

Indeed the gain at step x is at least the positive part of
wₓ minus that inner sum. This is the order argument of
[077f](../independence/077f-counting-bases-on-one-circle.md).

All probability bounds below are in units of 10⁻¹². Use
sixteenths of a degree for angles. At a fixed x write down
each perpendicular neighbour y on the projective circle in
x⊥ with min(wₓ,wᵧ) copies. Call the length of this list nₓ.
By 062d §1 the neighbours in Cₓ lie precisely in a moving
arc of random length L ≤ 1440 with uniformly distributed
start conditional on L. Use the concave majorant V from
062d §6 of

    10¹² E min(t,L)/2880,

continued constantly beyond 1440. In particular V is
nondecreasing. Put C(d) = d V(2880/d), with C(0) = 0.
This function is concave and nondecreasing by perspective.

If nₓ ≥ wₓ, take each entry's gap back to its wₓ-th
predecessor, counting repeats and unwrapping the circle.
An entry is among the first wₓ entries of the arc exactly
when its start lies in the preceding gap and at distance
at most L before the entry. Thus the expected local loss
is at most the sum of V on those gaps, whose total length
is 2880 wₓ. When nₓ < wₓ, charge V(2880) per entry.
Jensen gives the same bound in both cases,

    wₓ C(nₓ/wₓ).

The next two estimates use the numbers

    a = 48,044,674,420,   b = 54,845,757,597,   δ = 2,500,000,000,
    B(d) = (6−d)a + (d−4)b.

* For any real d ≥ 0, C(d) ≤ B(d)+δ.
* A ray of **minimum weight** lying in a basis has local
  loss at most wₓ B(nₓ/wₓ). All its neighbours occur wₓ
  times, so its local loss is just wₓ times the unweighted
  loss. Apply [062e §1](../frame-cover/062e-prescribing-a-hole.md)
  including the degree-five correction.

For the first bound majorize 2880 V(i) by

    (6a−4b+δ)i + 2880(b−a).

Use concavity to extrapolate from 602,603 to the left of
602 and from 603,604 to the right of 604. Between 602 and
604 use the secant on 601,602 extrapolated to the right.
The upper entries for V, accurate within two units as in
062d, are

| i | 601 | 602 | 603 | 604 |
|---:|---:|---:|---:|---:|
| V upper | 21694434198 | 21719353956 | 21744197128 | 21768963313 |

These give the bound by linear comparison at the indicated
endpoints, including the two slope comparisons at infinity.
[weighted_labels.py](weighted_labels.py) checks the arithmetic.

## 2. Add the layers

As in [107zh](107zh-averaging-in-layers.md) let m count pairs
by their smaller weight. Thus

    2m = Σₓ nₓ,       m = Σ_{i≥1} e({x : wₓ ≥ i}),

where e counts perpendicular pairs. If u is any lower bound
on the total weight on covered rays of minimum weight, the
expected loss is at most

    F(W,m,u) = (6W−2m)a + (2m−4W)b + (W−u)δ.                  (1)

For m use the pair bounds M(n) in
[104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
and [104g](../projective-incidences/104g-perpendicular-pairs-through-twenty-three.md)
through 23 and [104d](../projective-incidences/104d-seventy-five-on-thirty.md)
afterwards, improved to M(28) ≤ 68 by 107zh. To sum the
bounds on layers of total size w and individual size at
most n use the recurrence

    D(0,n) = 0,
    D(w,n) = max_{1≤i≤min(n,w)} (M(i)+D(w−i,i)).

On at most thirty rays with arbitrary positive integer weights
at W = 39 this gives m ≤ 88 and mean loss ≤ 3.981006268300
in ordinary units. At W = 48 it gives m ≤ 111 and mean loss
≤ 4.936321239630. Hence **weighted holes cost at most three
and four respectively** for some partial labelling.

Now take wₓ = r(x) on n covered rays, W = 3T. Use

    m ≤ M(n)+D(W−n,n),          u = max(0,2n−W).

Indeed at least 2n−W rays have weight one. Over T ≤ 13,
n ≤ 33, n ≤ W the largest upper bound (1) is 3.981517100070,
at T = 13 and n = 33. At T ≤ 16 and n ≤ 37 it is
4.993740736816, at T = 16 and n = 37. This gives the two
claims on R by integrality.

## 3. Prescribing a shared ray

Suppose T = 13, n ≤ 30. Increase the weight of the prescribed
shared ray by one. Now W = 40, u ≥ max(0,2n−39), and the
second layer has size s ≤ 39−n. Bound m by

    M(n)+M(s)+D(40−n−s,s).

Use (1) over 1 ≤ s ≤ min(n,39−n). The upper bound is at
most 3.999891284432 except when n = 29, s = 10 and m = 88.
Once we have loss below four, uncolourability giving R ≥ 3
forces the prescribed ray to be labelled.

In the exception there are 72 perpendicular pairs, and
sixteen among the ten shared rays. The original shared rays
are all twice-used. One has been increased to weight three.
Let d be the sum of their ordinary graph degrees. Minimum
degree is at least four by M(28) ≤ 68. Apply the correction
in 104d, which here has budget 150. At graph degree e its
cost is at least 22(e−6) and also at least 12(5−e).
Use the former on shared rays and the latter on private ones,

    22(d−60) + 12(95−(144−d)) ≤ 150,        d ≤ 60.

On the shared rays the total weight is z = 21 and the sum
of neighbour entries is s′ = d + 2·16 ≤ 92. For this part
replace (1) by Jensen across the shared rays,

    z C(s′/z) ≤ s′ V₆₃₂ + (2880z−632s′) (V₆₃₂−V₆₃₁+2).       (2)

The V entries here are upper endpoints V₆₃₁ = 22407031011,
V₆₃₂ = 22429476005. The ratio 2880z/s′ is at least 632,
so (2) follows by concavity. Use B on the private weight,
with remaining neighbour count 176−s′. The combined bound
is increasing in s′ and is at most **3.996049596492**.

## 4. Simultaneous control of the number of holes

Use the hypotheses of the last assertion. By
[092](../eight-off/092-nine-off-a-frame-at-fifteen.md)
and [092e](../eight-off/092e-nine-at-fourteen.md), multiplicities
are at most four, two fourfold rays cannot be perpendicular,
and rays occurring at least three times induce a triangle-free
graph. The latter follows since a basis has multiplicity sum
at most eight. Write n,s,h,j for the numbers occurring at
least 1,2,3,4 times respectively. Thus n+s+h+j = 3T.

Use one of these weight vectors according to h, in order
of increasing multiplicity,

    h ≤ 5          2,3,5,6         threshold 8
    h ≥ 6          3,5,7,9         threshold 12.

Four holes reach the threshold. So do holes of multiplicity
sum at least five, as checked on partitions of five. We need
strictly smaller weight.

For weights with successive increments A,B′,C′,D′ from zero,
use (1) with

    W = An+B′s+C′h+D′j,                u = A(n−s),
    m ≤ A M(n)+B′ M(s)+C′ min(M(h), floor(h√(h−1)/2)).

Take zero in the last term at h = 0. In the triangle-free
graph on h vertices, a pair with a common neighbour cannot
be adjacent or have another common neighbour. Thus the
sum of squared degrees is at most h(h−1), giving the bound
by Cauchy–Schwarz. The last layer contributes no pairs.

Over all nonincreasing counts n,s,h,j with n ≤ 30, the
following are the maxima, in ordinary units.

| T | h | Rows | Maximum |
|---:|---:|---:|---:|
| 14 | ≤5 | 252 | 7.680412355990 |
| 14 | ≥6 | 385 | 11.372035593902 |
| 15 | ≤5 | 225 | 8.004782568864 |
| 15 | ≥6 | 492 | 11.986071686942 |

Only **(30,10,5,0)** at T = 15 needs work. We can assume
m = 176, since any smaller value gives (1) below eight.
This requires 75 pairs, sixteen among shared rays and five
among rays used three times. The 104d correction budget is
320. Minimum degree is at least three by M(29) ≤ 72. At
degree three the correction is 46, enough for either linear
bound used in §3. Hence the degree sum d on the ten shared
rays satisfies

    22(d−60) + 12(100−(150−d)) ≤ 320,       d ≤ 65.

In (2) use z = 40, s′ = 2d + 2·16 + 4·5 ≤ 182, with
remaining neighbour count 352−s′ on the private weight.
Again the combined bound is increasing in s′. It gives
**7.997699737576**, completing the proof.

## 5. Replay

Run `python3 -B weighted_labels.py` here for the integer
arithmetic. To recompute the V entries too, use a C++20
compiler with signed 128-bit integers.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/weighted-labels.XXXXXXXX")
c++ -O3 -std=c++20 ../frame-cover/loss_arcs.cpp -o "$w/arcs"
"$w/arcs" 11 > "$w/q"
python3 -B weighted_labels.py "$w/q"
~~~

The method leaves a gap to a KS colouring. In
[Conway–Kochen](../../experiments/local-minimality/ck31.txt)
there are seventeen bases, and even R = 3 with just one
hole is possible [085c](../three-poles/085c-which-triples-fit.md).
