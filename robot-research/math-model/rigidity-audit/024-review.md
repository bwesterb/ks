# Four untouched bases through 32 rays

**Theorem.** Take at most 32 distinct real rays in dimension three.
List any orthogonal pairs as forbidden pairs and any orthogonal triples
as required bases. Include the three pairs of each listed base among
the forbidden pairs. Suppose there is no independent selection meeting
every listed base. If some plane through the origin misses at most
four listed bases, then it misses exactly four. The system contains
the **Conway–Kochen 31** rays, with their vertical axis normal to that
plane, up to orthogonal equivalence. All 17 Conway–Kochen bases and
all its orthogonal pairs on those rays must be listed.

Here a plane misses a base when none of its three rays lies in the
plane. The plane normal need not be specified as a ray beforehand.
The [Peres 33](../../experiments/local-minimality/peres33.txt) example
shows that 32 is sharp. Deleting any one of its rays makes it colourable,
and each coordinate plane misses exactly four bases.

**Consequences for a search.** Through 30 rays, every plane misses at
least five listed bases. In particular removing the graph neighbours of
any vertex leaves at least five listed bases, even in a graph omitting
some orthogonal pairs. At 31 the only exception is the entire
Conway–Kochen system. A ray-critical graph of order 32 cannot be an
exception either.

**Threefold centres.** The geometric containment conclusion extends to
**38 rays** if the normal belongs to just three geometric bases. More
generally it suffices that there be no relevant extra horizontal pair,
as defined below. This second statement concerns the ray coordinates.
I only prove the full assertion on listed constraints through 32.

This is an independent computer-assisted verification and strengthening
of [024c](../single-centre/024c-conway-kochen-rigidity.md),
[024d](../single-centre/024d-five-untouched.md) and
[024e](../single-centre/024e-rigidity-any-multiplicity.md). I found no
error in those proofs. The new calculation tracks signed binary pairs
across **all** placements and orientations. This replaces the final
individual box arguments, including the parity argument in H. It also
handles the extra ray at order 32.

Run from this directory with standard Python and assertions enabled.

    python3 -B certificate.py
    python3 -B groups.py
    python3 -B examples.py
    python3 -B audit.py

The first three are the finite part of the proof. Only the optional
[audit](audit.py) imports the original checkers. It finds agreement of
3,016 word records at budgets 4 through 6, checks the parameters in
024c and independently checks signs and squared cosines on 2,148
rational placements. Those samples are a regression test. The identities
used by the proof are given below. There is no Lean verification here.

## A short replacement for the end of 024b

The two-line argument of [024b](../single-centre/024b-four-untouched.md)
can dispense with all its root brackets. Each resonance equation there
has the form

    r^m + r − 1 = 0    or    r^(2m−1) (2−r)^2 + r − 1 = 0,    m ≥ 1.

The constant term is −1. Reversing coefficients shows that **1/r is
an algebraic integer**, including for the first equation at m = 1.
The other ordering has s = 4(1−r)/(4−3r). If both orderings resonated,
then

    (1/r − 1)(1/s − 1) = 1/4

would be a rational algebraic integer, impossible. In particular no
upper bound on the number of projections is needed in that argument.

## From listed bases to the core

Let v be a unit normal to the plane. Call its rays horizontal.
The [listed frame lemma](../../lean-rules/TriangleRules/Frame.lean)
gives four bases avoiding all three coordinate planes whenever the
axes are not themselves a listed base. Take v as one axis and the
other two generic. Thus at least four bases miss the horizontal plane.

Suppose there are exactly four. For each of their rays w take the
frame with axes v, the normal to v and w, and their third axis.
The ray w cannot be parallel to v since its base avoids the horizontal
plane. Now at most three listed bases avoid all the coordinate planes.
Consequently these axes **do** form a listed base. This gives v in
the set, and a horizontal pair through v with one member perpendicular
to w. This is the use of [rule V](../../lean-rules/TriangleRules/RuleV.lean)
for a partial list.

For the colouring arguments strengthen the constraints by including all
orthogonal pairs and all geometric bases meeting the horizontal plane.
Keep just the four listed bases off the plane. Call these untouched.
Represent every nonhorizontal ray other than v by (z,1) with planar
slope z. Two such rays conflict exactly when their slopes have dot
product −1.

As in 024d, select slopes in a generic open quarter of the circle and
horizontals with a direction in that quarter. This hits every base
meeting the plane, with v unselected. The untouched bases contribute
at most three hits, with mean 12/4 = 3. Thus exactly three slopes,
counted with multiplicity, lie in every generic quarter. Sweeping its
boundary proves invariance of the twelve slope directions under a
quarter-turn. In an untouched base two slopes cannot be perpendicular
by their dot product. If they were parallel, their two rays would
span a plane containing v, forcing the third ray to be horizontal.
So each direction orbit has size four and can contribute at
most four occurrences. There are exactly three such orbits, each
used once in every untouched base.

The three corresponding horizontal pairs are present by the frame
argument. The [orbit lemma](../incidences/023-two-stars-impossible.md)
applied just to these pairs gives the bases E, RE, R²E, R³E for a
quarter-turn R about v. We have **19 core rays**. Write cᵢ for the
positive squared vertical components of the unit rays of E in decreasing
order. In the plane the slopes zᵢ of E satisfy

    c₀ + c₁ + c₂ = 1,    |zᵢ|² = Hᵢ = (1−cᵢ)/cᵢ,    zᵢ·zⱼ = −1 (i ≠ j).

Call the case c₀ = 1/2 half height. Only index 0 can have Hᵢ = 1.

## Horizontal choices and prices

Give v zero and select one member of each perpendicular pair of
horizontals. Select every unpaired horizontal too. An unselected
horizontal requires one option from each of its binary pairs

    q,  −q/|q|²

on the active planar line perpendicular to it. A nonzero slope belongs
to at most one binary pair. Its line determines the horizontal and
the opposite option is unique. A pair's price is its number of rays
outside the core. On original lines the price is two, or one when an
option is an orbit slope. Price zero occurs only for the opposite unit
slopes of the half-height index. Call that pair intrinsic.

An extra horizontal pair is **relevant** if both members occur in
further bases. Otherwise select its member used in another base if
there is one. These choices do not block options on other lines.
Each relevant extra pair costs two horizontals and two noncore options
on each of its lines, hence at least six rays. Through 32 there are at
most two relevant pairs. We handle zero relevant pairs through 38 and
one or two through 32.

## Zero or one extra pair

Use cyclic orders (i,j,k) of 0,1,2. Choose the sense of R so the
directions of z₀,z₁,z₂ occur in this cyclic order modulo 90°. The
three active lines have acute representatives

    zᵢ,    R³zⱼ,    R²zₖ

in that order. Their local letters are 0,1,2. The other orientation
rotates all representatives by R. At times 1 and 3 select index j.
At 0 and 2 independently select i or k. Repeating an index gives
opposite slopes on that line. Taking different indices gives equal
signs on letters 0 and 2, with both signs possible. At half height
use only j ≠ 0 and the two different-index choices, so the active
intrinsic pair is filled. Call the four selected slopes roots.

For one relevant extra pair let its direction modulo 90° be in gap
g, going from u = g+1 to w = g+2 modulo three. Let d be zᵤ rotated
forward by angle β inside this gap. The following table gives letter
3 in the same acute interval as the original lines.

| position | g = k | g = i | g = j before letter 0 | g = j after letter 2 |
|---|---|---|---|---|
| representative | d | R³d | Rd | R²d |

This follows by inserting d just after zᵤ and using the same rotations
as the original representatives, with a further quarter-turn when
crossing the end of the interval. Use both placements when g = j.
In particular rotating the last two columns gives R²d, R³d.
The shared physical line keeps its sign in one comparison and changes
sign in the other, as required in H of 024e.

### Why the discounts are confined to the boundary

If a binary pair costs one, let q be its core option. Either q is
selected, or the root b of its untouched base satisfies b·q = −1.
In the latter case the opposite option q′ is forced and equals the
projection of b on the line of q. This can only be an even-base step
between letters 0 and 2. In the odd bases only letter 1 is active.

Start from the roots and all such forced q′. Project only into binary
pairs still unfilled by these starts, and only onto actual options.
No two starts conflict on one line. The only possible conflicting
partner of q′ there is its unselected q, and opposite unit roots are
excluded. If the projection closure has no conflict, select the closure
and then a shorter option in each remaining pair. A conflict with
the closure would have forced the other option by projection. Two
shorter options cannot conflict unless they are opposite unit vectors
in a single pair. This would give a colouring.

Take paths to a conflict minimizing the total number of projections.
Each step changes lines, preserves sign in the acute representatives,
and strictly reduces length. The terminal lines are distinct, since a
same-line conflict survives removing the last projection of either
nonempty path. Read one path forward, cross the conflict and read
the other backward. The interior pairs are distinct. Within a path
this follows by sign and strict decrease. Between paths a repeated
pair gives an earlier conflict by opposite signs. Append the omitted
boundary step from b for each forced start q′ used. The two paths
cannot start at the same forced option, since their signs are opposite.
Each appended position uses a price-one pair, disjoint from all other
interior pairs.

Thus every interior letter costs two except a possible first or last
one across a step 02 or 20. Conversely, across such a boundary edge
the option has the reciprocal squared length of the core slope on its
line, by projecting between two same-base directions. The price there
is exactly one unless this would use the intrinsic pair, which is
already filled and cannot be visited. This justifies using exact
prices, including when a single position is both first and last.

### Signed equations across physical lines

Let Dₐᵦ be the squared cosine between two active lines, and Gₐ the
squared length of an orbit root on letter a. For a word w from root
to root the necessary equation and the interior powers are

    G(first) G(last) ∏ Dₐᵦ = 1,
    X(p) = G(first) ∏ Dₐᵦ   over edges up to position p.

An interior option with the starting root's sign has squared length
X(p), including on the reversed second path by the first equation.
Reversal therefore loses no information. For equal-index root choices
on letter a in {0,2}, both endpoints must lie in {a,1}, and either
starting sign is allowed. For mixed sign s the ordered endpoint pairs
after choosing the smaller reversal are 01, 11, 12 with starting signs
s, either, −s respectively.

Number physical lines 2i and 2i+1 in the directions zᵢ and Rzᵢ,
using z₃ = d. A rotation exponent n on a representative gives line
2i + (n mod 2), reversing the sign if n mod 4 is 2 or 3. On the fixed
line store the **squared length of the positive option**. It is X(p)
or 1/X(p) according to the starting sign after this adjustment. This
one number specifies the whole binary pair, so visits can be merged
across different words precisely when they prescribe the same physical
pair. This is the main change from the local checks in 024c–e.

### Exact finite calculation

[words.py](words.py) uses r = c₁/c₀, t = c₂/c₁, F = 1+r+rt,
N = (1,r,rt), Mᵢ = F−Nᵢ. Thus Hᵢ = Mᵢ/Nᵢ. Between original
indices i,j the squared cosine is NᵢNⱼ/(MᵢMⱼ) for equal parities
and FNₖ/(MᵢMⱼ) otherwise.

For the extra pair put x = tan β / tan φ where φ is gap g. Set

    a = FN_g + x²NᵤN_w,     b = FN_g + xNᵤN_w,
    C = F − xNᵤ,            f = N_g + xN_w.

The two columns below give the squared cosines with d and Rd before
adjusting for the turns. These are obtained by writing the slopes
zᵤ,z_w,z_g as (Hᵤ,0), (−1,ω), (−1,−σ) divided by √Hᵤ, where
ω² = FN_g/(NᵤN_w), ωσ = F/Nᵤ. Then d is along (1,x/ω).

| index | d | Rd |
|---|---|---|
| u | FN_g/a | x²NᵤN_w/a |
| w | (1−x)²FN_gNᵤN_w/(MᵤM_w a) | b²/(MᵤM_w a) |
| g | Nᵤ f²F/(MᵤM_g a) | N_w N_g C²/(MᵤM_g a) |

The twelve positive factors are r,t,1+r,1+t,1+rt,F,x,1−x,A,B,C,D.
Here A,B are a,b divided by r for g ≠ 0 and unchanged otherwise.
D is f divided by r for g = 2 and unchanged otherwise. This cancels
common factors at the edges of the parameter domain. At half height
substitute r = 1/(1+t) and collect powers of 1+t.

[bounds.py](bounds.py) tests if a monomial may equal one. It reduces
integer exponents by their gcd and global sign, and excludes the
half-height equality in nonhalf boxes. Corner bounds compare the
positive and negative powers after clearing denominators. All factors
are weakly increasing in the free variables except that 1−x and C
decrease in x. In the final boxes there is a second test on numerator
minus denominator. For an interval [l/w,h/w] substitute
(l+hZ)/(w+wZ), clearing denominators. Coefficients of one sign with
some nonzero coefficient certify a strict sign for positive Z. Check
also the allowed boundary faces, retaining exponent zero for Z = 0
and the top exponent for Z infinite. It suffices to check faces
fixing as many variables as possible since releasing a variable
retains all its coefficients. Exclude only the endpoints outside
0 < r,t ≤ 1 and 0 < x < 1.

[certificate.py](certificate.py) has two stages.

1. The total binary budget is 19 for zero extra pairs at order 38,
   or 11 for one extra at order 32. Complementary orientations use
   disjoint lines, so one costs at most 9 or 5 respectively. Require
   every root choice to have a word on this cheaper orientation for
   each placement. An available 11 endpoint word suffices for this
   local relaxation. Bisect each free variable, visiting all children
   of surviving boxes to depth 16 or 13 respectively.
2. On each containing region below, start afresh. Require all choices
   in **both** orientations. Also require a witness of price at most
   half the total, rounded down, on at least one orientation for each
   choice. A word of budget m has at most floor((m+2)/2) interior
   letters. With an extra pair, reserve two on each extra line lacking
   a visit. In particular a single orientation then costs at most 9.

In both stages, choose a word for each requirement and partition its
visits into actual pairs. Either reuse an existing pair of the same
line and price or open a new pair. Reuse requires equality of the
signed powers to remain possible and forbids a second use by the
same word. Also test products and ratios of the chosen word equations.
A requirement containing an already chosen identical equation and
visit list can be dropped. Any real solution supplies choices through
this search, even if an inconclusive test admits additional branches.
The terminal pair lists are necessary subsets of the actual pairs.

| region | g | intervals in thousandths, omitting r at half height | surviving cells | terminal states |
|---|---:|---|---:|---:|
| N2 | – | 707–708, 999–1000 | 4 | 320 |
| N3 | – | 999–1000, 618–619 | 4 | 768 |
| N4 | – | 999–1000, 839–840 | 6 | 0 |
| N5 | – | 499–501 | 2 | 111 |
| N6 | – | 780–781 | 1 | 0 |
| N7 | – | 800–804, 553–557 | 3 | 0 |
| A | 1 | 700–710, 990–1000, 990–1000 | 13 | 0 |
| B | 2 | 700–710, 990–1000, 0–10 | 81 | 0 |
| C | 2 | 990–1000, 0–1, 0–10 | 45 | 0 |
| D | 2 | 0–10, 0–1, 0–10 | 2 | 0 |
| E | 2 | 0–1, 0–10 | 12 | 0 |
| F | 0 | 914–918, 781–785 | 20 | 0 |
| G | 2 | 279–283, 397–401 | 7 | 0 |
| H | 2 | 498–502, 331–335 | 4 | 4 |
| I | 2 | 498–502, 616–620 | 4 | 0 |
| J | 2 | 660–670, 495–505, 330–340 | 22 | 0 |

### Two exceptional geometries

In N5 every terminal state requires F = t(1+t)²(1+rt)², hence
2 = t(1+2t)². This gives t = 1/2 by strict monotonicity. Evaluating
the pairs there eliminates 110 states using either an intrinsic pair
or a repeated pair in distinct classes. The remaining state has positive
squared lengths 1/4 and 4 on each line of index 0, and 1/2 and 2 on
each line of index 1. Its twelve noncore rays and the core are exactly
Conway–Kochen, checked against the list in [examples.py](examples.py).

In H every state requires tF = 1, so t = 1/2. It also requires
FxD = rt(1+t)A, hence 3x² + 2x − 1 = 0 and x = 1/3.
Both N5 and H have (c₀,c₁,c₂) = (1/2,1/3,1/6). Send the slopes of
E to (1,0), (−1,1), (−1,−2). This is possible by equality of the
Gram matrices. In H take d = (3,1). The four states are successive
quarter-turns of this one.

| line | 0 | 1 | 3 | 6 | 7 |
|---|---:|---:|---:|---:|---:|
| positive squared lengths | 4 | 1/4 | 2 | 2/5, 5/2 | 5/2 |
| total price | 2 | 2 | 1 | 4 | 2 |

All eleven spare binary rays are used. Thus H already excludes order
31. At order 32 **select v instead**. An independent selection meeting
all sixteen geometric bases is given by the following representatives,
verified in [examples.py](examples.py).

    (0,0,1)   (1,0,1)   (0,1,1)   (1,1,1)   (1,2,1)
    (3,1,2)   (3,1,5)   (−1,3,2)  (0,1,2)   (−1,0,2)   (1,1,2)

### Why the zero-extra conclusion extends to 38

N2 and N3 already cost 16 or 18 outside the core and thus cannot
arise through order 32. All their recorded pairs have price two.
For the extension to 38 give v one, so all horizontals are zero.
One must select a ray per untouched base and an option per binary
pair. [axis.py](axis.py) does this directly, forbidding every possible
conflict using signed dot products and the same squared monomial tests.
The signs follow from zᵢ·zⱼ = −1 for distinct indices and
zᵢ·Rzⱼ < 0 exactly when j = i+1 modulo three. There is room for
at most one or three unrecorded rays.

* If only price-one pairs are added, they come from the twelve orbit
  slopes. Test all choices of one or three. Fewer can be padded with
  additional constraints and then restricted back.
* There can be one new price-two pair on the six original lines,
  together with at most one price-one pair. First find a selection
  including the latter. If a new pair spoils it, the two options are
  blocked by two chosen rays. Their projections on the pair's line
  must have opposite signs and reciprocal lengths. Enumerate these
  possibilities on every line and find a selection with that
  additional pair included.
* A new horizontal in a binary base needs two new options, since each
  old ray's perpendicular horizontal is already in the core. This
  exhausts the three spare rays. Its direction is arbitrary. The
  following test handles it without a further subdivision.

For a fixed selection of slopes, a new binary pair on a line of unit
direction d can block completion only if two selected slopes p,q
project to opposite coordinates with product −1. In particular

    |p| |q| − p·q ≥ 2

by reflecting q across the line perpendicular to d and applying
Cauchy–Schwarz. The slope giving the projection of magnitude at
least one must have length strictly greater than one, since this is
a new line. For each selection record all its signed original
directions that could give such a long projection. Use rational
outward bounds on square roots at scale 10⁶, recognizing unit lengths
also from the chosen word equations. An empty record works for any
new pair. Two singleton records on opposite directions also suffice.
Indeed, for unequal option lengths the longer of the required
projections has a fixed sign, impossible on opposite directions. For
equal lengths both projections are long and have opposite signs, so
even one singleton suffices. The checker always finds such witnesses.

## Two relevant extra pairs through order 32

Each group consists of the two binary pairs on the two lines of one
additional horizontal pair. Giving v zero allows selection of any one
of its four options. The twelve new rays for two groups leave at most
one spare. An additional binary constraint that matters must therefore
be a price-one pair on an original line, with core option of index j.
Rotate the starting base E so that this option has time 0.

Use all strings of four orbit indices in time order with disjoint
sets of indices in even and odd slots. Every such string can activate
the required horizontal lines. At half height require index 0 exactly
once. Under the adjacent flag c₀c₁ = c₂ forbid a cyclic step from
index 0 to index 1, the only possible quarter-turn conflict. These
are the root choices from 024e with repeats removed.

**Spare-ray adjustment.** Disallow just the strings with index j at
time 2 but not time 0. If the core option is chosen it covers the
spare pair. If j occurs only at odd times its time-0 line is inactive.
An absent index can likewise leave that line inactive.

[groups.py](groups.py) independently enumerates the signatures in
[024e](../single-centre/024e-rigidity-any-multiplicity.md), using its
five necessary restrictions. The coordinate order here is
A₀,B₀,A₁,B₁,A₂,B₂ where Aᵢ = d·zᵢ and Bᵢ = d·Rzᵢ for a unit d
in the first quadrant. The three sign patterns are

    ++ +− −+      ++ +− −−      ++ −− −+

An option pair along d has lengths L,1/L with L ≥ 1. Mark coordinates
of magnitude L by 1, those of magnitude 1/L for L > 1 by −1, and
others by zero. Allow both sign reversals. Since Rd·Rⁿzᵢ = d·Rⁿ⁻¹zᵢ,
the second pair shifts the blocking times by **plus one**.

For clarity, these are the checks I used on the five restrictions.

* Equal signed projections of two zᵢ onto d would align d with the
  third zₖ since zₖ is normal to their difference. Likewise for Rd.
  When Aᵢ,Aⱼ have opposite signs, |Aᵢ Aⱼ| must be below or above one
  according as Bᵢ Bⱼ is negative or positive. Exchange A,B as needed.
* With both coordinates marked, Hᵢ must be 2/L², L²+1/L² or 2L².
  The order of the Hᵢ is known and H₀ ≤ 2 ≤ H₂. At half height both
  coordinates of index 0 have magnitude strictly below one.
* Equal nonzero marks at one index force a 45° line, unique modulo
  90°. At L = 1 this also forces cᵢ = 1/3. At an extreme index all
  heights then agree. At index 1, substituting c₂ = 2/3−c₀ in the
  adjacency equation makes adjacency equivalent to half height.
* A common marked coordinate determines L on both lines, so the two
  signatures agree. The same holds for two unit signatures.
* Under adjacency, suppose L > 1 and index 2 has opposite nonzero
  marks. Write s = L⁻² and exchange A,B to put A₂² = s. Since
  H₂ = s+1/s = H₀+H₁+2, both H₀,H₁ are less than 1/s. No other
  coordinate can have magnitude L. If Bᵢ² = s at another index,
  Bᵢ B₂ = −1 forces a zero coordinate, while **+1** gives
  Aᵢ² = 4/s, also impossible. If Aᵢ² = s, distinct signed projections
  force Aᵢ A₂ = −s and Hᵢ = s + s(1−s)² < 2s. But H₀H₁ = 2
  implies Hᵢ > 2s. Thus neither other index can have a mark.

Two further restrictions suffice for the spare-ray adjustment.

1. Under adjacency without half height, if both coordinates of
   index 2 have magnitude L > 1, no other mark is possible for that
   signature. In fact H₀H₁ = 2 and H₂ = H₀+H₁+2. At 45° to z₂ the
   two coordinate magnitudes at i = 0,1 are Hᵢ/√(2H₂) and
   (Hᵢ+2)/√(2H₂), since HᵢH₂−1 = (Hᵢ+1)². Both are less than
   L = H₂/√(2H₂). Equality to 1/L = 2/√(2H₂) would give Hᵢ = 2
   and force the other H value to be 1.
2. With both flags the slopes of E are the same as in H. Write
   d along (1,y), y > 0. The signed coordinates have numerators
   1, y, y−1, −1−y, −1−2y, 2−y over √(1+y²). Two equal nonzero
   marks in either signature force equality of two absolute values,
   hence a linear equation for y using the known signs. Its forms
   are distinct even up to sign. Check both nonempty signatures at
   that rational solution. If there is no such repeat, allow the
   record unchanged.

For each group record, across the root strings, three sets recording
availability of at least one option, at least two, or an entire binary
pair. Also tag a certified 45° index if present. A record with smaller
availability sets and either the same tag or no tag is harder to
complete, so only minimal records need comparing. Two groups cannot
have the same certified 45° index since that fixes both lines.

| half | adjacent | 024e records recovered before the spare adjustment | spare index, number of root strings, minimal records |
|---|---|---:|---|
| no | no | 6012 | (0,16,264), (1,16,250), (2,16,250) |
| no | yes | 1009 | (0,7,32), (1,7,32), (2,8,55) |
| yes | no | 1892 | (1,7,82), (2,7,82) |
| yes | yes | 217 | (1,3,6), (2,4,9) |

Every allowed comparison has a common root string leaving two options
in both groups, or a full pair in one and some option in the other.
In the first case two distinct rays cannot have two distinct common
normals. In the second the only common normal of a full pair is
horizontal. Thus some cross choice always works. This completes the
geometric proof.

## Why all Conway–Kochen constraints survive through 32

The geometric conclusion leaves at most one ray outside Conway–Kochen.
The four listed bases off the plane are already the four orbit bases.
Any listed base using the spare ray must therefore meet the plane.
Its old endpoints are an orthogonal pair outside the seventeen
Conway–Kochen bases, since any pair completing an old base already
has its unique normal in the set. Testing the twenty such edges gives
only the following possible spare rays for a base meeting the plane.

    (1,2,5), (1,2,−5), (2,−1,5), (2,−1,−5).

Each is perpendicular to exactly its two old endpoints. Any selection
on the old listed constraints extends by selecting the spare precisely
when both endpoints are unselected. They cannot both be selected since
their edge is listed. If the spare is in no listed base simply leave
it unselected.

Finally [examples.py](examples.py) checks directly that deleting any
one of the seventeen required bases, keeping even its three pairs,
allows a colouring. Deleting any one of the twenty edges outside the
bases also allows a colouring. The old listed constraints must therefore
include them all. The checker verifies the Peres sharpness assertion
over the exact field ℚ(√2).
