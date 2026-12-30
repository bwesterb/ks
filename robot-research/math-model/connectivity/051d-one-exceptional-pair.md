# One exceptional pair and an 18-vertex component

**Component theorem, computer-assisted.** Let G be the full
orthogonality graph of a ray-critical real KS system on at most
31 rays in dimension three. Fix any vertex v. The obstruction to
selecting v lies in a single component A of G−N[v] with

    |A| ≥ 18.

More precisely, restricting to A, the horizontal rays H = N(v)
and v still forbids v = 1. This strengthens the component bound
of [051b](051b-twenty-three-on-one-side.md) and localises the
18 active rays of [030c](../active-extension/030c-eighteen-nonorthogonal.md).
For example, through n = 29, 30, 31 the active graph G−N[v] is
connected whenever deg(v) ≥ 8, 9, 10 respectively. Indeed a
second component would use at least three more active rays.

The main ingredient also concerns colourable systems.

**Horizontal pair theorem, computer-assisted.** Suppose a finite
set of real rays in dimension three has a specified ray v with
no colouring giving v the value one. Suppose there are at most
17 active rays, meaning other rays nonorthogonal to v. Among all
unordered pairs of distinct nonorthogonal horizontal rays there
is **at most one pair** which cannot both receive zero. At 16
or fewer active rays there are no exceptions.

The exception at 17 is attained. Add v = (−√2,−√2,3) to the
example of [051c](051c-sharp-two-zeros.md). Rays 17 and 18
still forbid 00, so v must receive zero. These two and 19
are precisely its three neighbours. In interpreting the pair
theorem we may add arbitrary horizontal rays and impose all
geometric constraints. Orthogonal horizontal pairs are excluded
because they automatically forbid 00 in a base through v.

## 1. From horizontal pairs to components

Use [051b](051b-twenty-three-on-one-side.md) and its notation.
Write C for A together with v and H, and B for the remaining
active rays. We know that the size b of B satisfies b ≤ 8 and
that every component in B contains a triangle. Let k be the size
of H and p the number of its perpendicular pairs. Suppose A
has at most 17 rays. It has at least 15 by 028. Also B is
nonempty by 030c. Therefore

    3 ≤ b ≤ 8,    3 ≤ k ≤ 15 − b,    1 ≤ p ≤ floor(k/2).

A horizontal selection is a subset of H containing exactly one
end of each perpendicular pair. As in 051b call it bad if it
does not extend over B with v zero. All horizontal selections
attained on C are bad, else the two sides could be combined.
By [037](../prescribed/037-horizontal-choice.md) each horizontal
ray can receive either bit in C. In particular there is no
common selected ray among the bad selections.

This excludes k ≤ 4 by 051b §2. It also excludes b ≤ 5. A
triangle component can fail only when all three vertices are
blocked by selected horizontal neighbours. The only other shape
on at most five vertices here is two triangles meeting at one
vertex. Indeed every vertex has internal degree at least two,
and each vertex outside the first triangle can have at most
one edge into the triangle. Thus two outside vertices must
be adjacent and meet the same triangle vertex to avoid a square.
Selecting that shared vertex works unless it is blocked. In
either shape any failure requires a fixed horizontal one.

For b ≥ 6, count pairs of distinct nonorthogonal labels such
that every bad selection contains at least one of the two.
Every such pair is an exception on C. The following table gives
lower bounds, with entries ordered by p starting at one. A dash
means that all families of bad selections already have a
common selected ray or are empty.

| b | k | Pairs meeting every bad selection |
|---:|---:|:---|
| 6 | 5 | –, – |
| 6 | 6 | 7, 6, 6 |
| 6 | 7 | 7, 6, 6 |
| 6 | 8 or 9 | 7, 6, 6, 6 |
| 7 | 5 | 5, – |
| 7 | 6 | 4, 3, 2 |
| 7 | 7 | 3, 2, 2 |
| 7 | 8 | 3, 2, 2, 2 |
| 8 | 5 | 3, 4 |
| 8 | 6 | 2, 1, 0 |
| 8 | 7 | 1, 1, 0 |

For this small check [boundary_pairs.py](boundary_pairs.py)
uses the graphs, matchings of completed pairs, atom tests and
colouring search in 051b. It tries all assignments of atoms
to horizontal neighbours, ordering the horizontal pairs, their
ends and the isolated labels by first use. These permutations
preserve every quantity counted. For each assignment it enumerates
all horizontal selections, discards cases with a common selected
label among the bad ones and counts the indicated pairs. In
the last entry, b = 8, k = 7, p = 3, at most **ten** selections
are bad.

By the horizontal pair theorem all entries ≥ 2 are impossible.
For b = 8 and k ≥ 6, the size of A is at most 16 so even one
exception is impossible. The two remaining cases have p = 3.
By 051b §1, if the minimum contradiction within A has size
15 or 16, it requires four or five pairwise nonorthogonal
horizontal labels, respectively. At k = 6 there is room for
only three such labels. At k = 7 the active side A has size
15. On its four required horizontal labels D, the closure of
[030b](../active-extension/030b-extending-the-fifteen.md)
already permits 13 different selections with v zero, as
verified below. The three remaining labels are mates of three
members of D and present in the closure. Thus at least 13
selections on H extend over A. This contradicts the upper
bound ten and finishes the component proof.

## 2. Proving the horizontal pair theorem

Adjoin all horizontal normals h(x), the common perpendicular
of x and v, for active x. Also adjoin all their mates in the
horizontal plane. Additional horizontal pairs disjoint from
these can be assigned freely. In particular, if one prescribed
horizontal ray lies on such a pair then
[037](../prescribed/037-horizontal-choice.md) suffices for
the other prescription. We need only study the normals and
their mates.

Take a minimum contradictory active subset for v = 1, now
using all pairs spanning v. Its size is 15, 16 or 17.
We handle size 15 by exact coordinates and the other sizes
by interval tests. The checker is [joint_17.py](joint_17.py).

### A. The pointed fifteen

Use the closure of 030b, writing R for its 26 active and 26
horizontal rays, and K for its horizontal part. We may adjoin
all of R. The 848 colourings of this closure with v zero allow
all 13 patterns reported above on D. Every old ray receives
each value. Any two nonorthogonal rays in K can both receive
zero. So can any one old active ray and one member of K.

At most two active rays are outside R. As in 030b each base
involving such a ray needs two of them. With no such base set
the outside active rays to zero and extend any required old
horizontal choices. Thus below there is just one such base
(i,x,y) with x,y outside active. This already requires 17
active rays in the original problem.

Write O(i) for the old colourings selecting i and L(x) for
those avoiding all neighbours of x in R. The set F of possible
outside active rays with at least two neighbours in R has
size 692, found by taking common perpendiculars. Every L(x)
is nonempty by 030b, also for x outside F. When using L(x)
we can select x and set y zero. A selected x forbids just
h(x) among horizontals. An outside horizontal prescription
of zero can therefore prevent selecting x only when the
prescribed ray is the mate of h(x).

**Case 1.** Suppose i is old. Two outside horizontal prescriptions
cause no problem since we can select i. For two old prescriptions
we need an old colouring obeying both from

    O(i) ∪ L(x) ∪ L(y).

If one endpoint has only i as old neighbour this union is
everything. When both endpoints are in F, the checker finds
27 possible bases and verifies for each that at most one
nonorthogonal pair in K lacks such a colouring.

For one old and one outside prescription at most one of x,y
can be blocked by the outside prescription. Indeed if i is
horizontal both have h(x) = h(y) = i, and if i is active the
two horizontal normals are distinct. For each of the 27 bases
and each z in {x,y}, every single old horizontal zero occurs
within O(i) ∪ L(z). So in this case there is no further
exception.

If neither endpoint lies in F the unblocked one always works
when i is zero. Finally let y be in F and x have just i as old
neighbour. The only outside prescription that could matter
is the mate of h(x). For every incident i,y the checker verifies
that at most one member of K cannot be given zero within
O(i) ∪ L(y). This proves the claimed total of at most one.

**Case 2.** Suppose i is an outside horizontal. Select it unless
prescribed zero. If i is prescribed zero, select x or y with
old neighbours avoided. The only remaining issue is a second
prescription in K. If an endpoint lies outside F, it has at most
one old neighbour, necessarily active, and that ray and the old
prescription can simultaneously be zero. If both endpoints
are in F the checker finds one possible base with new horizontal
completion. At most one member of K lacks a zero within
L(x) ∪ L(y). This proves the bound.

In these arguments, any still unassigned horizontal pairs can
be filled independently, since we used at most one outside
active one and assigned every old horizontal pair.

### B. Sixteen or seventeen in the minimum contradiction

Use the cases of 030c and 037. There is the 16-ray active graph
alone, its seven one-ray extensions (one completing an active
edge and six forming a pair spanning v), and the 57 minimal
17-ray representatives. A seventeenth vertex outside all
contexts can be set to zero. Use the triple extension whenever
the new ray completes an active triple. In all 65 cases the
graph includes all active triangles. Additional active edges
and horizontal incidences may be missing.

For each graph use the interval filter to test all missing
active edges individually. For each pair of normals h(x), h(y)
also test equality and perpendicularity. Equality would require
h(x) perpendicular to y. Within a retained pair the normal is
already common. These are the tests of 030c and 037.

Next partition the active vertices according to the unordered
pair consisting of their normal and its horizontal mate. Call
each part a class. A bit at each vertex records which end its
normal uses. We fix the bit of the first vertex in each class
to zero. Every pair of vertices grouped together must have
passed the corresponding equality or perpendicularity test,
apart from the known equalities. This enumerates every possible
partition with its bits.

An active edge within a class needs equal ends. Opposite ends
would give perpendicular horizontal projections with both
components along v nonzero. An edge within one end must span v,
so cannot belong to an active triple or use an endpoint with
a different retained partner. Exclude these impossible edges
and discard any partition requiring one.

Choose one Boolean variable per class, giving the colour on its
first end. Consider independent active selections S hitting
all active triangles. The function `choices` from 037 enumerates
these for the mandatory edges. For any proposed additional
active edges retain only selections independent for those too.

* Each selected x requires its normal h(x) to receive zero.
* Each active edge within one end missed by S requires the
  common normal to receive one.

These are values on the class variables, complemented for the
second end. Keep S exactly when the requirements are consistent.
Every assignment satisfying those requirements gives an extension
with v zero. Thus, for each two different classes, check all four
two-bit prescriptions and count those for which no S works.
They correspond exactly to the four ways of prescribing a zero
at one end of each of the two classes.

First test with **all** remaining optional active edges imposed
together. This can only reduce the family of colourings, since
we impose more pair constraints and more horizontal completions
without dropping any active triple. If this gives more than one
missing prescription, try every subset of optional edges.
For an offending subset, add the distinct horizontal labels
used in the partition, their required contacts and opposite-end
edges, and v. Refute that graph by the interval filter.

A limit on the size of an intermediate list in the script sends
the entire case to a deeper interval test. Reaching a limit on
the last attempt would fail the proof. All cases succeed.

| Depth at first success | Graphs |
|---:|---:|
| 1 | 38 |
| 5 | 25 |
| 12 | 1 |
| 34 | 1 |

The successful attempts use 706 partitions with orientation
bits and 105 final graph refutations. The upper bound on the
number of missing prescriptions is zero for 44 graphs, including
the order-16 graph alone, and one for the other 21. This proves
the horizontal pair theorem.

## 3. Reproduction

Verify 028b and 030c, using the order-17 enumeration logs as
in 030c. With Python 3.10 or later, a C++17 compiler and nauty
geng on the path or in GENG, run from this directory

    python3 -B boundary_pairs.py
    python3 -B joint_17.py /tmp/ks-ctx17

The second script also accepts the five split logs in order.
The first prints b, k, p, the number of assignments examined,
the number remaining with no common selected label, the maximum
bad family size among them and the minimum pair count. The
sharp example is checked by [051c](051c-sharp-two-zeros.md).
