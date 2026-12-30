# Three bow-ties on thirty rays require at least 33 extra pairs

**Theorem.** Let 30 real rays in dimension three have exactly eleven
orthogonal triples. Suppose the triples form three disjoint bow-ties
and five loose bases. A bow-tie consists of two triples sharing one
ray. All remaining triples and bow-ties are disjoint. If no independent
set of rays meets all the triples, the number E of orthogonal pairs
in no triple satisfies **E ≥ 33**. Thus there are at least 66
orthogonal pairs altogether.

We count every orthogonal pair and every orthogonal triple among the
thirty rays. Criticality is unnecessary. The earlier upper bound is
[E ≤ 44](../transversals/021-matching-extra-ends.md). Both counts
are necessary conditions. This note does not exclude this incidence
pattern.

The new step is to pay for contacts with *loose* bases. If one of
them touches both halves of a bow-tie at its wings, the resulting
pentagon costs at least 0.180 units of angular defect. There are
enough such payments to combine with [026d's bow-tie costs](../flat-winners/026d-no-33.md)
in four of the five degree cases. In the last case the extra pairs
between loose bases either contain a triangle of bases or come close
to the extremal triangle-free graph on five vertices.

## 1. Five centre profiles

Call a shared ray a centre C, its four mates wings W, and a member
of a loose base a loose ray L. Wings and loose rays are private.
Extra pairs are the E pairs outside bases. Write m for extra degree,
q for the number of these neighbours that are centres, and

    k = m + q + [wing].

The [frame rules](../flat-continuation/031c-bases-and-ends.md)
give k ≤ 4 at centres, k ≤ 5 at private rays and k(x)+k(y) ≤ 7
on every extra pair. Whenever a centre attains k = 4, every other
centre either is adjacent to it or has a CW contact with its
bow-tie in one direction or the other. Indeed this is Rule V at
equality, since different bow-ties have disjoint bases.

Set M equal to the sum of the three centre degrees, b to the number
of CC pairs and D to the sum of max(0,2−m) over the 27 private rays.
If j centres have k = 4, then

    D ≥ max(0, 54 + M − 2E, binom(j,2)).

The second entry uses the private degree sum 2E−M. For the third,
two centres of k = 4 cannot be adjacent. Their CW contact from
Rule V targets a wing with k ≤ 3 and q ≥ 1, so m = 1. Each such
wing accounts for only one pair of centres.

Use the winner rule and costs of
[026](../flat-winners/026-weighted-conflicts.md) and
[026e](../flat-winners/026e-centres.md). In a generic direction
choose every centre that wins in at least one of its bases by
absolute projection, then the private winners in all remaining
bases. This meets each base once, so some extra pair must be
chosen at both ends. Compare the strengths with the factors of 026e
and charge the weaker end. The comparison only determines who pays.
The sum of charge probabilities is at least one.

Here are the exact allowances used from 026e in units of 10⁻⁷.
A centre cost includes the surcharges it creates at private neighbours.
Write N for the list of extra degrees at the centre neighbours
of this centre, and put A = 155524, B = 26240.

| m | N | Centre cost |
|---:|---|---:|
| 3 | every entry is 2, including empty N | 438000 + (3−length(N))·34160 |
| 2 | empty | 386000 + 2·34160 |
| 2 | 3 | 453000 + 51400 |
| 2 | 2 | 408800 + 51400 |
| otherwise | any | entry m of (0,234938,469875,562925,622096), starting at zero |

All the local comparisons in 026e apply. In particular k is bounded
as there, and a private ray of m = 4 can only see a stronger centre
of degree two with no CC. The original four-centre count of forced
deficiencies is replaced by the D estimate above.

The sum of allowances in excess of one is at most

    Σ centre costs + 54A + (2E−M−54)B − (A−B)D − 10⁷.

Try 35 sorted triples of centre degrees in 0 through 4 and eight
subsets of possible CC pairs. Require q ≤ m and the bounds on k
and its sums on CC pairs. Use the displayed lower bound on D.
Nothing reaches zero at E = 31, hence also at smaller E. At E = 32
these are all the nonnegative possibilities.

| Degrees | b | D | Excess |
|---|---:|---:|---:|
| 233 | 1 | 0 | 1976 |
| 234 | 0 | 0 | 41432 |
| 333 | 0 | 0 | 45976 |
| 334 | 0 | 0 | 101352 |
| 344 | 0 | 1 | 27444 |

The excesses are all below A−B, so D must equal its bound.
The remaining proof assumes E = 32. The number of units above
degree two on private rays is

    h = Σ max(0,m−2) = 10−M+D.

## 2. Angular payments

Use F(a) = (1−2a)² on squared projections. A private ray x of
m ≤ 2 with blocker y can save at least

    57500 F((y·u)²) − 10

from its allowance at that end, for either unit mate u and a unit
representative of y. This is the single comparison estimate in
[026d](../flat-winners/026d-no-33.md) and
[026e](../flat-winners/026e-centres.md). For m = 3 choose two
blockers in one angular quarter and omit the F charge at those
two ends. This leaves the same estimate on the third end by the
quarter bounds of 026e. For m = 4 omit all four ends. No larger
private degree occurs since h ≤ 2. Thus at most 2h ends are omitted.

At a private ray used twice in one cycle below we may replace its
two F terms together by R((y·z)²) for the two blockers y,z, where
R(a) = min(1,2a). This is
[031d](../flat-continuation/031d-contact-triangles.md), also
valid for one stronger blocker. These double uses will occur only
in case 334 where all private degrees equal two. Write Z for the
total defect used, counting F or R each time as specified. In
units of the preceding table the saving is at least

    57500 Z − 10(64−M).                                           (1)

Here are the cycle payments needed. All contact locations and
pairs of bases are unordered unless an arrow is specified.

* **Two bow-ties.** Write r for the WW count between them and i
  for the number of CW arrows between them. A CC precludes all
  other cross pairs. Otherwise i ≤ 1 and r+i ≤ 3, by
  [026b](../flat-winners/026b-no-38.md). The projection table of
  026d gives 0.332 for r+i = 3 and 0.155 for r = i = 1.
  In particular the contribution is at least 0.332(r+i−2),
  before omissions. Deduct at most 0.180 per omitted end.
  Indeed for three contacts one omitted WW end still leaves
  0.158. If the wing end of an arrow is omitted, the two WW
  themselves form the double contact below, paying 0.180.
  With two or more omissions zero suffices.
* **A double contact.** Suppose a base B outside a bow-tie touches
  both its bases via wings and two different private rays of B.
  Starting at the centre, the two wings and the two contacted
  rays of B make a five-cycle. The four private terms are F.
  Omitting the centre term gives at least **0.180** by the row
  1234 of the pentagon table in 031d. If just one end is omitted
  at B the remaining three still give 0.150 by the row 124 and
  reversal. We use 0.180 also when the two WW of the first item
  involve one base on one side and both bases on the other.
* **Three disjoint bases with all three contacts extra.** If the
  contacts use only private rays, 031d gives at least 0.700 when
  all ends are retained. The possibilities are a six-cycle with
  six F terms or a five-cycle with a repeated private ray, using
  the R term there. Two repetitions would make a square, and
  three would put the extra pairs in a triple.
  If just one of the six ends is a centre, we can still use
  **0.250**. A six-cycle retains five terms. For a five-cycle
  the repeated ray is private, so we retain its R term and
  three of the four F terms, giving at least 0.480.
* **Two loose bases both touching the same centre** and touching
  one another form the five-cycle of the previous item with
  the centre repeated. Omit the centre term and use 0.180.
  Both remaining contacts to the centre are extra. The two
  repeated-end case is again impossible.

Always add payments only on disjoint sets of extra pairs. The
two ends at a given private ray can belong to different payments
because the individual F bounds add.

## 3. Combining double contacts and bow-tie pairs

Let d count CW arrows, r count WW and t count WL. Write u = d+r
and p = Σ(m−2) over the twelve wings. Then

    −D ≤ p ≤ h,             u ≤ 3(3−b),
    t = 24+p−d−2r,          CL count = M−2b−d.

Each of the fifteen pairs consisting of one bow-tie and one loose
base can supply one CL and no WL, or at most two WL. In the latter
case equality gives a double contact, since two wings cannot both
be perpendicular to a single external ray. Hence the number of
double contacts from loose bases is at least

    t − (15−M+2b+d) = 9+M−2b+p−2u.

They use WL only and are disjoint from the payments between
bow-ties. Consequently

    Z ≥ 0.332(u−6+2b) + 0.180 max(0,9+M−2b+p−2u) − 0.360h.      (2)

When D = 0, h = 1 and p = 0 the only high ray is loose. Its two
omitted ends cost at most 0.030 each since no double contact can
use both. In this case replace the last subtraction by 0.060.
Taking the minimum over the indicated ranges gives

| Degrees | Lower bound on Z | Margin of (1) over excess |
|---|---:|---:|
| 233 | 0.484 | 25294 |
| 234 | 0.816 | 4938 |
| 333 | 0.816 | 394 |
| 344 | 1.176 | 39646 |

This excludes these four profiles.

## 4. A centre of degree four and two of degree three

In 334 every private ray has degree two outside its base.
Call the bow-ties X,Y,Z′ with centres x,y,z respectively, x having
degree four. To avoid a clash with the defect Z, write YZ′ for the
pair of lower-degree bow-ties.

The centre x has no CC and cannot have a CW because its target
would have k ≥ 4. Thus it touches four of the five loose bases.
Call the fifth L₀. By Rule V, both y and z have an arrow into X.

The four wings of X have eight ends to fill. At most three go to
Y, at most three to Z′ and at most two to L₀. These must all be
equalities. The other loose bases have no contact with a wing of X
since their CL has already used the unique contact with each base
of X. The two pairs XY and XZ′ pay 0.664 together and the two
contacts of X with L₀ pay 0.180.

Let v count WW and CW together between Y and Z′, so 0 ≤ v ≤ 3.
Here u = 6+v. The number of LL edges between loose bases is

    32−M−r−t = 4+v.

There are at least 6−2v double contacts from loose bases to Y or
Z′ by §3 after subtracting the one at X. A first total is therefore

    Z ≥ 0.664 + 0.180 + 0.332 [v=3] + 0.180(6−2v).               (3)

Our target is Z ≥ 1.814.

If v = 0 this already suffices. If the LL graph has a triangle,
add 0.700 since no LL contact has yet been used. This also covers
v = 3 by the triangle-free bound on five vertices.

If v = 1 and the LL graph is triangle-free, it has five edges.
Some edge L₀Lᵢ occurs since a triangle-free graph on the other
four vertices has at most four edges. There is an edge disjoint
from L₀Lᵢ. Otherwise each of the other three vertices could touch
only one endpoint of L₀Lᵢ, giving at most four edges. Replace
the 0.180 at X and L₀ by a triangle using one base of X, L₀ and
Lᵢ. It has one centre end, paying 0.250. On the disjoint edge
both loose bases touch x, giving 0.180 more. This reaches 1.814.

### The extremal LL graph

We are left with v = 2 and six triangle-free edges, hence the
complete bipartite graph K₂,₃. Indeed a vertex of degree four
would leave only four edges, and a vertex of degree three has
three independent neighbours, each of which must also meet the
last vertex.

For each loose base, subtract its LL degree and its number of
contacts with X from its six extra ends. The remainder is the
number of contacts with Y and Z′ together. For a base on the
three-vertex side other than L₀ this number is three. It must
have a double contact with one of Y and Z′.

If L₀ is on the two-vertex side, there are three such double
contacts. Use the two WL edges of X with L₀ separately. Each
gives a triangle with one centre end, using a different neighbour
of L₀ and the appropriate base of X. The two remaining loose
bases have an LL edge and both touch x. This gives

    Z ≥ 0.664 + 2·0.250 + 0.180 + 3·0.180 = 1.884.

Suppose now that L₀ is on the three-vertex side. Call the other
vertices there L₁,L₂. On deleting L₀ take a perfect matching of
the remaining K₂,₂. Both edges give 0.180 each from the common
centre x. With the two guaranteed double contacts at L₁,L₂,
our current total is

    0.664 + 0.180 + 2·0.180 + 2·0.180 = 1.564.

An all-private triangle using two WL edges and either an LL edge
or a WW edge of YZ′ would now suffice. Choose the matching to avoid
its LL edge, if any. None of the YZ′ edges has yet been charged.
Trade away at most two double contacts to gain 0.700, reaching
at least 1.904.

We may therefore suppose there is no such triangle. In particular
if Y has a double contact with a loose base, none of the bases
across the bipartition from it can have a WL with Y. A single
such edge would give a triangle with the appropriate half of
the double.

Each of Y and Z′ has exactly six contacts with loose bases. Indeed
its centre and wings have eleven extra ends, three used on X and
two on the other bow-tie. At least one of the six contacts is a
CL since one centre edge goes to X and at most one to the other
bow-tie. Thus neither Y nor Z′ can have a double on the two-vertex
side. If Y did, its contacts on the three-vertex side would all
be CL. Y has at most two CL, forcing four WL on the two-vertex
side. This uses all ends available there for both Y and Z′,
since those two loose bases each have three LL edges and one
contact with x. The six contacts of Z′ would then have to be
three doubles on the opposite side, leaving no CL.

Consequently both vertices of the two-vertex side must supply
one contact each with Y and with Z′. Each bow-tie has a double
somewhere since it has six contacts with five bases. Thus by the
no-triangle condition the contacts on the two-vertex side are
all CL. The centres y,z have used up their three extra pairs,
so both YZ′ contacts are WW. All contacts with Y and Z′ on the
other side are WL.

At each of L₁,L₂ there is now a double from one bow-tie and a
single from the other. To avoid a private triangle, neither WW
can use the base giving that single. If the two singles came
from different bow-ties, both WW would have to join the same
two bases, impossible. Therefore both singles come from, say,
Z′. The two WW use just one base of Z′ and both bases of Y.
This is a double contact worth 0.180. Also Y has used both its
CL and all four WL, so L₀ takes its two contacts as a double
from Z′, paying another 0.180. This gives 1.924 and finishes
the last case.

At Z = 1.814 formula (1) exceeds 101352 by 2413. The sum of
charge probabilities is therefore strictly below one, the desired
contradiction.

## Verification

Run `python3 -B check.py` here for the five profiles, the minima
of (2) and the arithmetic of (3) and its refinements. There is
no enumeration of orthogonality graphs in this proof. The
geometric constants are from
[026](../flat-winners/026-weighted-conflicts.md),
[026d](../flat-winners/026d-no-33.md),
[026e](../flat-winners/026e-centres.md) and
[031d](../flat-continuation/031d-contact-triangles.md), with
their respective checks. The use of Rule V requires the full
base and orthogonality lists.
