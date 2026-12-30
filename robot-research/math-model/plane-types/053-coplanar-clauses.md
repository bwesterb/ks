# A coplanar three-ray type forces √5

Take a finite set X of distinct real rays in dimension three,
imposing all perpendicular pairs and all bases. Use the
[type of a tuple in the original paper](../../../paper/main.tex#L649),
the bit strings obtained by restricting colourings of X. We retain
the **geometry** of the tuple as well, including its plane and the
squared cosines between its members.

For a marked set S in a plane, say the requirement to select
**at least one of S** is irredundant when

* the all-zero string on S does not extend, and
* for every x in S the string selecting x alone on S does extend.

The second condition says exactly that every proper subset can be
assigned all zeroes. This does not require that the rays outside S
are free of further restrictions.

## The classification through twenty rays

**Theorem, computer-assisted.** Suppose |X| ≤ 20. The only possible
sizes of such an irredundant marked set in a given plane are two,
three and four. In any one plane there is at most one such set.
The sharp minimum sizes of X are as follows.

| Marked rays | Least size of X | Geometry at the threshold |
|---:|---:|---|
| 2 | 20 | [051c](../connectivity/051c-sharp-two-zeros.md) gives an example with squared cosine 4/121 |
| 3 | **20** | Unique up to rotation and relabelling. The field of squared cosines is **ℚ(√5)** |
| 4 | **19** | Unique up to rotation and relabelling. It is the pointed fifteen with their four normals and without the pole |

For three marked rays the type at equality is **all seven nonzero
strings**. In the order of §4 the three pairwise squared cosines are

    c(17,18) = 4 − 8√5/5,
    c(17,19) = (15−5√5)/8,
    c(18,19) = 5/8 − 11√5/40.

All three two-ray types are completely unrestricted. Thus testing
the pair types separately cannot see this obstruction. The
coplanarity hypothesis is essential. For example a base already
excludes 000 and allows all three singletons.

For four marked rays at equality the type consists of 14 strings,
all except 0000 and 0110 in the order (8,10,15,18) of
[028b](../active-audit/028b-context-search-and-rigidity.md).
In particular no three of these rays need a one. The field
contains √2 by [051e](../connectivity/051e-integer-forced-zero.md),
using rays 0 and 7, which remain when the pole is deleted.

**Consequences.** On at most 18 real rays, all rays in any one
plane can simultaneously receive zero. At 19 the only exception
is the displayed four-ray requirement. On at most 20 rays a
rational system can obstruct a plane of zeroes only by already
obstructing two of its rays. More generally, if the squared-cosine
field contains neither √2 nor √5, all such requirements are
visible on pairs. Whenever the plane cannot be assigned all
zeroes, its unique irredundant S detects **every** subset of
the plane that cannot be assigned all zeroes, by containment.

## 1. Cutting at the normal

Let H consist of **all** rays of X in the given plane and let v be
its normal, possibly absent from X. The other rays except v
are active. Write k = |H| and m for the active count. Thus
k + m ≤ 20. A single marked ray cannot be forced to one by
[037b](../prescribed/037b-forced-one.md). For k ≤ 2 we are done
by 051c.

Assume k ≥ 3 and assigning all of H zero is impossible. Adjoin
v if needed. Selecting v is equivalent to setting H zero in X.
Indeed if v was present and zero, it can be switched on since
all its neighbours have value zero. No new base with v is a
problem. Conversely a colouring with v selected restricts to
the desired colouring.

Selecting v requires an independent transversal of all active
triangles and all active perpendicular pairs whose completion
is in H. These pairs form a matching. Take a smallest contradictory
active subset retaining the contexts on it, as in
[051b](../connectivity/051b-twenty-three-on-one-side.md).
Its size is at least 15 by [028](../active-rays/028-fifteen-active-rays.md)
and at most 17. Here we retain **only** pair requirements backed
by actual rays in H.

## 2. Fifteen or sixteen active rays in the contradiction

At size 16, five distinct horizontal completions are needed by
[030](../active-extension/030-seventeen-nonorthogonal.md) and
051b §1. This would require at least 21 rays.

At size 15, 028b fixes exactly the fifteen and four distinct
horizontal completions D = {8,10,15,18}. Thus 19 rays are
prescribed, and assigning D zero is already impossible.
Assigning any one member of D one and all the rest of H zero
is possible, including in the presence of the one possible
extra ray of X. Here are the details.

* On the original 19 this is the direct check of 051b. If the
  pole v is present it can be zero, since there is no perpendicular
  pair in D.
* An additional horizontal ray can be assigned zero. None of the
  old active edges outside active triangles has it as completion.
  Indeed the four paired edges already have their completions,
  and the last edge (3,17) cannot span v since 3 is already paired
  with 7.
* An additional active ray can be zero unless it makes a new
  base. Each member of D has only its original two active neighbours
  among the fifteen, paired with one another, so a new ray cannot
  complete a base with one of those neighbours and its normal.
  The only old edge left to complete is (3,17). The check of 051b
  includes this completion and still permits each singleton of D.

Hence every marked subset not containing D can be assigned all
zeroes. This proves uniqueness of the obstruction in this case
and gives the equality example for four.

## 3. Seventeen active rays and three horizontal rays

This consumes all twenty rays and v is absent. Use the 1,386
representatives of [030c](../active-extension/030c-eighteen-nonorthogonal.md)
before the depth-34 filter. Each keeps all active triangles
and an inclusion-minimal list of required pairs, with some
extra active perpendicularities possibly omitted. All three
horizontal labels must be used by the retained pairs, since
the two-label case is excluded by 051c.

Partition the retained pairs into three nonempty groups up to
permuting labels, one group for each actual completion. Two
vertices in one group cannot have a common active neighbour,
since the common normal is horizontal. An edge within one group
can only be one of its pairs, since the perpendicular mate
in the plane normal to that label is unique. Add the three
horizontal labels, their incidences and a new vertex for v
adjacent to all three. No additional perpendicularity between
labels is assumed.

There are 955 tests. The depth-one interval filter of 030c leaves
four. Depth 34 leaves **two**, A and B below. This finite step
uses only necessary conditions. In each survivor v is vertex
20, the three horizontal rays are 17,18,19, and there are
three common bases

    0 1 17      2 3 18     4 5 19.

The remaining required incidences are these, besides v meeting
its three horizontal neighbours.

| Case | Additional bases | Additional pairs |
|---|---|---|
| A | 024, 067, 289, (5,10,11), (6,10,12), (7,14,15), (8,11,13), (9,14,16) | (1,13), (1,16), (3,12), (3,15) |
| B | 026, 147, 389, (5,8,10), (6,11,12), (7,9,11), (7,13,14), (12,15,16) | (3,15), (5,12), (10,13), (14,16) |

Each placement forces one additional pair. This distinction
affects the type.


## 4. Case B gives a genuine three-ray restriction

Take 0,1,17 as the standard orthonormal frame. After reflections
and rescaling we have 2 = (0,1,x), 4 = (1,0,y), with x,y positive.
All indicated cross products are of distinct rays and hence
nonzero. Write X₀ = x², Y₀ = y², D = X₀ + Y₀ + X₀Y₀. By the
bases and the edge (5,12), successive common perpendiculars give

    6 = (0,−x,1),                 7 = (y,0,−1),
    11 = (x,y,xy),                9 = (y,−x(1+Y₀),Y₀),
    12 = (−y(1+X₀),x,X₀),
    3 = (D,xy,−y),                5 = (−xy,−D,x).

In particular 3 is normal to 2,9 and 5 is normal to 4,12.
Ray 8 is normal to 3,9. The scalar triple product of 5,3,9
vanishes, giving, up to sign,

    (1+Y₀) D (X₀Y₀ − X₀ + Y₀) = 0.

Thus Y₀ = X₀/(1+X₀) and D = 2X₀. The last two horizontal rays
are proportional to

    18 = (−y(1+X₀), xD, −D),
    19 = (yD, −x(1+Y₀), −D).

Coplanarity with 17 now gives

    (1+X₀)(1+Y₀) = D²,     so     4X₀² − 2X₀ − 1 = 0.

Consequently

    x² = (1+√5)/4,                  y² = 1/√5.

The remaining rays are fixed by

    8 = 3 × 9,     10 = 5 × 8,     13 = 7 × 10,     14 = 7 × 13,
    15 = 3 × 12,   16 = 12 × 15,   20 = 17 × 18.

It remains to check the other perpendicularities and existence.
Use axes of lengths 1/y, 1/x, 1 in the indicated directions,
with metric diag(√5,√5−1,1). Now 2 and 4 have homogeneous
coordinates (0,1,1) and (1,0,1). Constructing common
perpendiculars with this metric uses only ℚ(√5). The exact
check confirms distinctness, all required edges and exactly
one further edge (2,14). All squared cosines are in ℚ(√5)
and c(1,2) = 1/(1+x²) is irrational. Thus this is the exact
field. Deleting the pole, the counts by type are

| Type on (17,18,19) | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| B | 0 | 3 | 7 | 2 | 3 | 2 | 1 | 2 |
| A | 0 | 0 | 5 | 3 | 5 | 3 | 4 | 0 |

## 5. Case A reduces to a pair

Take 0,2,4 as the coordinate axes. Choose p,q positive by
reflections, and write

    6 = (0,−p,1),     7 = (0,1,p),     8 = (−q,0,1),   9 = (1,0,q),
    1 = (0,r,1),      3 = (s,0,1),     5 = (1,−z,0).

All parameters are nonzero by distinctness from the axes.
Ray 10 is normal to 6,5 and ray 11 to 8,5, so

    10 = (z,1,p),         11 = (z,1,zq),       z²+1+pqz = 0.

From the remaining bases we get

    12 = (−1−p²,z,pz),     13 = (−1,z(1+q²),−q),
    14 = (q,p,−1),
    15 = (−1−p²,pq,−q),    16 = (−pq,1+q²,p).

The pairs (3,12), (3,15), (1,16) give

    s = pz/(1+p²) = −q/(1+p²),       r = −p/(1+q²).

Thus q = −pz and q² = 1+z². The horizontals 17,18,19 have
representatives (0,−1,r), (1,0,−s), (z,1,0). Their common
perpendicular is (s,r,1), giving r+sz = 0. With u = z² this
becomes

    1+2u = u²(2+u),          (u−1)(u²+3u+1) = 0.

Hence z = −1 and p = q = √2. This is precisely
[051c](../connectivity/051c-sharp-two-zeros.md), including
the additional edge (14,19). The first two horizontal rays
already forbid 00, as shown by hand there. The table shows
that this is the unique irredundant requirement in the plane.

## 6. Reproduction

The [checker](coplanar.py) uses standard Python with assertions
enabled. The examples, squared cosines and boundary counts need
only

    python3 -B coplanar.py

It branches on an uncovered base, selecting one ray and banning
all its neighbours. Every vertex is in a base in each of the
examples without the pole, so this counts all colourings.

For the lower bound first verify 028b, 030, 030c and the two-label
step of 051c. Pass the same 030c order-17 log to the script,
or its five parts in order, and provide a C++17 compiler.

    python3 -B coplanar.py /tmp/ks-ctx17

The script also repeats the checks of 051b for the pointed fifteen
and the five distinct normals on sixteen active rays. The last
two survivors are compared as full labelled edge lists with A and B.
