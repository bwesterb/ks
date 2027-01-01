# An unsupported ray on just one basis

Let \(P\) be the thirteen rays of
[105b](../local-freedom/105b-first-irrational-angle.md), with
\(K=\mathbb Q(\phi)\) and metric \(\operatorname{diag}(\phi,\phi^2,1)\)
as in [106](106-a-basis-after-conjugation.md). Work with all
perpendicularities and bases of distinct real rays. An outsider
is supported if it has a neighbour in \(P\).

**Theorem, computer-assisted.** Suppose an uncolourable family
of at most 30 rays contains \(P\), and exactly one outsider \(x\)
has no support. If \(x\) lies on just one basis \(x,y,z\), then

1. there is a fully supported outside basis with supports
   \(c,d,j\) or \(c,d,k\), in one of the four positions of 106,
   and
2. \(x\) is defined over \(K\) or over one of the four specific
   quadratic extensions in 106.

In particular the exceptional basis in 106 **cannot be confined
to the one unsupported ray**. The theorem does not yet rule out
the four fully supported positions. See
[106f](106f-a-field-bound-with-one-exception.md) for the field of
the entire system, including the case of several bases at \(x\).

## 1. Isolating two forced zeros

Delete \(x\). Any colouring meeting \(y,z\) would extend by
taking \(x=0\). Thus we want an independent selection meeting
the remaining bases and the extra edge \(y,z\).

Take the component \(W_0\) of \(y,z\) in the graph on outsiders
after this deletion. If it contains a basis, that basis is fully
supported, with one of the fields listed in 106. Every contact
from a placed outsider to a supported outsider determines its
position by a common perpendicular with its pole. Thus the
entire component, and \(x\) as common perpendicular of \(y,z\),
are defined over the same field. In the first four rows of 106
this is a field real at the conjugate of \(\phi\), so 106
requires another basis from the final row. In the last row
we already have the required basis.

It remains to show that **if \(W_0\) contains no basis, then
\(y,z\) are defined over \(K\)**. This will give \(x\) over
\(K\) too and again require the final row of 106. Suppose to
the contrary one of \(y,z\) is outside \(K\). By the same
propagation every member of \(W_0\) is then outside \(K\).
In particular each has exactly one support.

Keeping \(P,y,z\), peel other outsiders while preserving failure
to colour with the extra edge met. Recompute the component
\(W\subseteq W_0\) of \(y,z\) on the remaining outsiders.
Write \(R\) for the other remaining outsiders, so that
\(n=|W|\le16\) and \(|R|\le16-n\). There are no contacts between
\(W\) and \(R\). Each member of \(W\) other than \(y,z\) lies
on a basis and has degree at least three, since otherwise it
could be restored at zero or according to its two mates.

All these bases are mixed pairs at poles of \(P\). The pairs
are disjoint because each member of \(W\) has just one support.
Either or both of \(y,z\) can be on such a pair too. Their
respective supports \(p,q\) are distinct and nonperpendicular,
since equality would give \(x\) as a pole and perpendicularity
would make a four-cycle. For each colouring of \(P\cup R\)
take zero on pairs at selected poles. These pairs are inactive.
If \(p,q\) are both unselected, our remaining problem is to
meet each active pair and the edge \(y,z\).

## 2. At most eleven active positions

**Extra-edge lemma.** With \(p,q\) unselected, if at most
eleven vertices remain in \(W\) after removing the inactive
pairs, there is an independent selection meeting the active
pairs and \(y,z\).

Here we use the fact that all vertices of \(W\) lie outside
\(K\). Suppose there is a failure minimal under deletion of
required edges. Its graph is induced on their endpoints and
has no triangle or square. The extra edge \(y,z\) is necessary
by [106c](106c-six-independent-pairs.md). The graph is connected,
and a leaf would allow its edge to be met after solving all
the other edges. Thus minimum degree is at least two.

Use the graph and pole assignment test of 106c on at most
eleven vertices. Try each graph edge as the extra edge,
choosing at either endpoint whether it is also on a mixed pair
and, if so, which one. Match the rest. Retain the cases
where there is no independent transversal but each designated
edge deletion permits one. Each unmatched endpoint of the
extra edge gets an individual pole. All the poles must be
omitted by some single colouring of \(P\). The same linear
forms in one projective parameter and congruence test work
unchanged.

| Vertices | Minimal edge lists | Pole assignments | Pass congruence | Geometric |
|---:|---:|---:|---:|---:|
| At most 7 | 0 | 0 | 0 | 0 |
| 8 | 6 | 9,676 | 28 | 0 |
| 9 | 16 | 161,208 | 192 | 0 |
| 10 | 174 | 5,566,010 | 3,084 | 16 |
| 11 | 194 | 9,093,414 | 2,086 | 26 |

All 42 geometric rows are over \(K\), proving the lemma.

For \(4\le n\le11\), use [106d](106d-omitting-golden-poles.md)
to omit \(p,q\) simultaneously on \(P\cup R\), then the lemma.
For \(n=2,3\) omit \(p\) by 106d and select \(y\). Any pair
through \(y\) is met. If \(z\) has an active pair its mate
is compatible with \(y\), since the common normal of that
pair is its pole.

## 3. Selecting one endpoint first

For the larger cases we sometimes start with just \(p\)
unselected, and try selecting \(y\). A pair through \(y\)
is then met. There are at most seven other active pairs,
since there are at most sixteen positions and \(y\) itself
is no longer available for a pair. The only possible
obstructions are forced conflicts starting at \(y\). Indeed
all active pair endpoints avoid the selected poles by unique
support, and have no contacts to \(R\). After propagation,
any unmet pairs with both endpoints available have an
independent transversal by 106c since they are outside \(K\).

Use the single-path certificate of
[106b §3](106b-the-thirteen-golden-planes.md#3-recovering-a-conflict).
With one source the path starts at \(y\) and finishes
perpendicular to an earlier selection on the same path.
A projection step at pole \(a\) takes a selected vector \(v\)
to the direction of

\[
                    L_a v=(a\cdot a)v-(a\cdot v)a.
\]

It uses one mixed pair. Consecutive supports must be distinct
and nonperpendicular, since otherwise the pair is already
met or the blocked slot is a pole. The final support and
the earlier support at a conflict are also distinct and
nonperpendicular. Equal supports would repeat a pair or use
the pair through the initial selection. Perpendicular supports
would form a square.

**Two active labels suffice.** If the unselected supports in
\(W\) number at most two, and \(p\) is one of them, no such
path can occur. With two distinct nonperpendicular poles the
projections alternate between two planes. In each plane take
as axes the common line and its perpendicular there. Choose the
second axes with positive inner product. Each orthogonal
projection retains the common coordinate and multiplies the
other coordinate by a fixed positive number. Every two
vectors on the path have strictly positive inner product in
these representatives. The case starting at \(z\) is symmetric.

## 4. Twelve or thirteen positions

Now \(|R|\le4\). For each possible list of pole colourings
extending over \(R\), and each \(p,q\), let \(D\) be the set
of poles unselected in every extending choice that omits both
\(p,q\).

* If a support in \(W\) is outside \(D\), omit \(p,q\)
  while selecting such a support. This drops at least one pair,
  leaving at most eleven positions. Use §2.
* Otherwise the checker finds a choice omitting at least one
  of \(p,q\) and leaving at most two of \(D\) unselected.
  Use §3.

Here is the small enumeration producing the lists. Any outsider
in \(R\) on no basis in \(P\cup R\) may be dropped. Use the
groups of 106b. If there is a group of three, the only other
possible requirement uses one extra position. It completes
two adjacent old rays. Two group members cannot have a new
common perpendicular if they are adjacent, since their mate is
already present. Thus try the eleven completions of pole edges
and the mates of group slots at their supports.

Without a group the only requirements are these eleven possible
singletons and at most two disjoint mixed pairs. The singletons
are independent by their exact dot products. With two pairs no
singleton fits. For any restriction both pairs must then have
a doubly supported endpoint. Neither pair has two such endpoints
by 106d, and a single forced selection in one pair can block
at most one slot of the other. With one pair, in order to
impose a restriction an endpoint has to be blocked by a pole
or by a singleton, fixing its position as in 106b. Try all
these possibilities.

There are 5,366 visits, giving fourteen distinct lists of
extendible colourings including the unrestricted list. Among
the 770 tests with \(p,q\), the size of \(D\) is two 602 times,
three 156 times and four twelve times.

## 5. Fourteen to sixteen positions

Here \(|R|\le2\) and every pole colouring extends over \(R\),
by the same pair and singleton observations. Record \(p,q\),
which of \(y,z\) lie on a mixed pair, and the multiset of
all mixed poles. These data give the number \(w_a\) of
positions at each support \(a\). Require

\[
            w_a\le\sum_{b\ne a,\ b\not\perp a}w_b.
\]

Indeed every such position has a neighbour with a different
support, by the degree bound of §1 or by the edge \(y,z\).
These neighbours must be distinct by uniqueness of the common
perpendicular. Adjacent positions with different supports
cannot have perpendicular supports.

Discard records already solved by §2 after dropping inactive
pairs for some choice omitting both poles, or by the two-label
test of §3. There remain 1,880 records at fourteen positions,
1,882 at fifteen and 124,749 at sixteen.

For each record try all pole colourings omitting at least
one of \(p,q\). To test a choice put \(y=sA+tB\) for
independent \(K\)-vectors spanning \(p^\perp\). Then
\(z=q*y\) using the common perpendicular of 106. For either
available starting slot enumerate the paths of §3. Use the
active multiset of poles once per available occurrence,
removing the pair through the starting slot if present.
If \(z\) is on no mixed pair, a path from \(y\) cannot
start at \(q\), since the blocked endpoint would be \(z\).
Use the analogous restriction from \(z\).

Every vector on either path is linear in the **same**
\(s,t\). A final clash gives a binary quadratic over \(K\).
Since \(y\) lies outside \(K\), retain only identically zero
forms and forms of strictly positive nonsquare discriminant.
If one starting slot has no remaining form, that slot works.
When both starts are available and neither list contains a
zero form, failure would require proportional forms in the
two lists. Indeed they would have the same non-\(K\) root.
The checker finds a successful choice at every record.

This proves the claim of §1 and hence the theorem.

## 6. Verification

Run the variant of [pair_screen.cpp](pair_screen.cpp) with
the extra edge enabled. [one_basis.py](one_basis.py) checks
its survivors exactly using [pairs.py](pairs.py), then runs
the checks in §§4–5. Use assertions throughout.

    work="$HOME/tmp"
    export TMPDIR="$work"
    python3 -B pairs.py --generator > "$work/golden-graphs.cpp"
    g++ -std=c++20 -O3 -march=native "$work/golden-graphs.cpp" -o "$work/golden-graphs"
    g++ -DGOLDEN_VIRTUAL -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
        -fno-sanitize-recover=all pair_screen.cpp -o "$work/golden-extra"
    python3 -B domination.py > "$work/golden-data"
    { head -n 13 "$work/golden-data"; "$work/golden-graphs"; } \
        | "$work/golden-extra" | python3 -B one_basis.py
