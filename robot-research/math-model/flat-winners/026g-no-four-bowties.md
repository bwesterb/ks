# Four disjoint bow-ties and three loose bases always have a colouring

**Computer-assisted theorem.** Let 29 distinct real lines in dimension
three have exactly eleven orthogonal triples. Suppose those triples
form four disjoint bow-ties and three loose bases. A bow-tie consists
of two triples meeting in one line and otherwise disjoint. Then there
is a set of pairwise nonorthogonal lines meeting every triple exactly
once.

The full list of triples matters. Every orthogonal pair in the union
is subject to the colouring rule. There is no assumption of criticality
or of a lower bound on smaller KS sets.

## How the proof fits together

Suppose no colouring exists. Let E count the orthogonal pairs lying
in no triple.

1. The weighted comparisons of [026](026-weighted-conflicts.md)
   and the projection losses of [026d](026d-no-33.md) give E ≥ 34.
2. [021](../transversals/021-matching-extra-ends.md) gives E ≤ 38,
   [026b](026b-no-38.md) excludes 38, and [026c](026c-no-37.md)
   excludes 37. [026e](026e-centres.md) restricts the remaining
   centre degrees. [026f](026f-no-36.md) excludes 36.
3. The finite check here excludes both remaining counts, **34 and
   35**. It uses the same graph construction as 026c and 026f.
   For some uncolourable abstract graphs the strict order test
   from 026f is inconclusive. We apply two further tests to those
   graphs, one using only signs and one using squared overlaps.

## The input rows

Retain the notation C,W,L for centre, wing and loose ray, m for
extra degree, q for the number of extra centre neighbours, and
k = m+q+[W]. There are 4 centres, 16 wings and 9 loose rays.
Write CC for an extra pair between two centres and similarly for
the other five pair types.

Use the centre degree and deficiency table of 026e. For E = 34 no
private degree below two survives. For E = 35 there may be at most
one degree-one private ray and none of degree zero. Each degree-four
centre requires a wing of type 11, meaning m = q = 1. Apply the
type multiset, price and endpoint checks of 026b with budget
1162−30E, and the low-neighbour checks of 026f for k = 5.
[rows_later.py](rows_later.py) reuses the same role profile generator.
It builds profiles for each of the three roles with the entire
budget and checks their combined cost when all three are known.
If their remaining budgets are a,b,c, the remaining joint budget
is a+b+c−2(1162−30E).

| E | Centre degrees | 0 CC | 1 CC | 2 CC | All |
|---:|---|---:|---:|---:|---:|
| 34 | 2333 | 1065 | 496 | 0 | 1561 |
| 34 | 3333 | 270 | 0 | 0 | 270 |
| 35 | 2233 | 1317 | 1269 | 33 | 2619 |
| 35 | 2333 | 321 | 276 | 0 | 597 |
| 35 | 3333 | 147 | 0 | 0 | 147 |
| 35 | 3334 | 13 | 0 | 0 | 13 |

## Reusing the same core

The core is the twenty rays of the bow-ties. Each row specifies
the types of the core and loose vertices and the six edge counts.
Rows agreeing on the core types and the six counts can use one
core search. Keep the **union** of their sets of loose patterns
from 026c, each pattern still specifying a complete assignment of
the nine loose types and LL edges.

For each loose base j we know the set Uⱼ of core rays touching it.
For each loose ray of proposed type mq, write t for its number of
LL edges. Its slots for core contacts are q for centres and m−q−t
for wings. The following filter speeds up the partition of Uⱼ.

* For h = 4,5 count the wings of k ≥ h in Uⱼ. There must be at
  least that many wing slots on loose rays in j with k ≤ 7−h.
* Do the same for centres with h = 3,4.

This is the k sum bound on each prospective edge. The twelve
counts across the three loose bases are packed in 5-bit fields.
Each capacity is at most 15 and each demand at most 8, since a
loose base touches at most one ray of each core base. Add 16 to
each capacity before subtracting demands. No field borrows or
overflows, and the bit of value 16 stays set in a field exactly when its
capacity suffices.

## A sign obstruction

Test only after the full graph is present. Choose an arbitrary
unit representative at every ray. For each unordered pair with
nonzero inner product use a bit σ(x,y) equal to one for a negative
inner product. Put σ(x,x) = 0. We use two systems of elementary
equations in the spirit of the [sign test](../../notebook/03-paths.md).

For an edge uv let X be the neighbours of u other than v and Y
the neighbours of v other than u. If a ∈ X and b ∈ Y then
a·b = (a·n)(b·n) for a unit common normal n of u and v. Both
normal coordinates are nonzero by distinctness of the rays. Fix
any x ∈ X and y ∈ Y. Thus for every such a,b

    σ(x,y) + σ(x,b) + σ(a,y) + σ(a,b) = 0    modulo 2.

This works also when X,Y have a vertex in common. The product
of that vertex with itself is positive.

For any base B expand 0 = u·v = Σ (u·x)(x·v) over x ∈ B.
If exactly two terms are nonzero, say at a,b, their signs are
opposite, giving

    σ(u,a) + σ(v,a) + σ(u,b) + σ(v,b) = 1    modulo 2.

In fact this second equation is also safe for a partial graph,
provided all three edges of B are present. Suppose the third
term at c ∈ B vanishes because u is known perpendicular to c.
Neither u nor v can itself belong to B, or there would not be
two terms left. Then u has both its other coordinates nonzero
by distinctness of the rays. The two remaining products vanish
together or neither vanishes, and the former would force v = c.

The checker tests these equations by elimination, with one constant
bit and 406 unordered-pair bits. The appearance of 0 = 1 rules
out the graph.

## A separate test with squared overlaps

Independently apply [squared_intervals.hpp](../squared_intervals.hpp).
Let a(x,y) be the squared inner product. The three values at any
base for a fixed ray sum to one, and two values at an edge sum to
at most one. For x perpendicular to y, p perpendicular to x and
q perpendicular to y, all four distinct, expansion along x,y and
their common normal gives

    a(p,q) = (1−a(p,y))(1−a(x,q)).

Use [0,1] initially for all pairs, fixing edges at zero. The
routine intersects intervals with consequences of the equations
and inequalities, always rounding outwards to units of 2⁻²³.
For a product it also divides by a factor where that gives a
bound, allowing zero factors. These intersections preserve every
solution. At depth one it tries the two closed halves of individual
coordinate intervals, keeping a coordinatewise hull of the surviving
boxes. Empty boxes on both sides certify a contradiction. Early
termination of propagation can only weaken this test.

## Reproducing the enumeration

Use Python 3 and GCC from this directory. Keep assertions enabled.

```sh
python3 -B rows_later.py 34 > /tmp/ks-34-rows
python3 -B rows_later.py 35 > /tmp/ks-35-rows
g++ -std=c++17 -O3 -march=native check_37.cpp -o /tmp/ks-later
/tmp/ks-later 34 < /tmp/ks-34-rows
/tmp/ks-later 35 < /tmp/ks-35-rows
```

[check_37.cpp](check_37.cpp) retains its previous modes for 026c
and 026f. The first six numbers in the line beginning with
`stages` correspond to the same stages as in 026f. Counts include
repeated labelled graphs and depend on where symmetry is broken.

| Stage | E = 34 | E = 35 |
|---|---:|---:|
| Degree and pair-count rows | 1,831 | 3,376 |
| Groups searched | 220 | 531 |
| CC edges, CW directions and WW counts up to centre permutations | 56,173 | 275,866 |
| CW endpoints with required histogram | 165,897 | 648,101 |
| Cores before wing typing | 12,599,290 | 63,508,966 |
| Admissible wing typings after core strict test | 1,988,548 | 2,865,865 |
| Cores rejected by strict test on first typing | 1,288,821 | 1,412,785 |
| Choices of core contacts on loose bases | 18,190,395 | 38,683,624 |
| Completed graphs | 1,041,111 | 274,009 |
| With colouring | 1,026,902 | 259,590 |
| Uncolourable, strict cycle found | 14,102 | 14,411 |
| Uncolourable, no strict cycle found | 107 | 8 |
| Of those, sign contradictions | 107 | 8 |
| Of those, interval contradictions | 107 | 8 |
| Unresolved | 0 | 0 |

The completed graphs without a colouring and without a strict cycle
were rejected by **each** of the last two tests separately. The
sign calculation alone suffices at this final step. The squared
overlap calculation is a cross-check. The two runs took about
eight and twelve minutes respectively on one CPU each.

Hence there is no uncolourable realisation with the assumed bases.
This settles [line 7](../flat-data/flat11.txt#L7) on 29 rays.
The other six flat incidence patterns in that file have bases
containing two or three shared rays and require further arguments.
