# Projecting a choice repairs nine bases at any order

Use distinct real rays in dimension three with all geometric
bases and all perpendicularities. Suppose the family is
uncolourable. Two nonorthogonal rays x,y meet all but nine
bases. In the nine missed bases mark every ray perpendicular
to x or y, counting a mark per occurrence. Call the unmarked
rays available.

**Theorem, computer-assisted.** Suppose there are at most
five marks. If every available ray occurs once or twice in
the nine bases, and at least four occur twice, then **x,y
extend to an independent selection meeting all but one basis**.

There is **no bound on the order**, the number of bases
through x or y, or the multiplicity of marked rays. In
particular, under the multiplicity restriction this holds
whenever at most eighteen rays are available, since the total
number of available slots is at least 22.

Requiring uncolourability matters. The examples of
[090e](../matching-cuts/090e-five-marks-fail-at-nine.md)
and [107za](107za-yu-oh-and-a-pentagon.md) have six and
four repeats respectively and prevent extension of the two
choices. We show that both examples remain colourable after
adding **arbitrarily many bases through either choice**,
provided there are no new bases missing both.

## 1. Reduction to three weighted obstructions

Every geometric basis in the union of the nine missed
bases is among them, since neither choice occurs there.
If an independent selection meets eight of the nine using
available rays, append x,y and we are done. Suppose such
a selection does not exist.

With four repeats, only the rigid example over ℚ(√6) of
107za is possible by [107zc](107zc-petersen-completion-at-eighteen.md).
Five repeats are excluded by
[107x](107x-five-duplicated-rays.md). For six or more, three
marks suffice for repair by
[090f §2](../matching-cuts/090f-smallest-nine-basis-failures.md),
and with four marks the support size is at most 23−6 = 17,
excluded by [107w §1](107w-two-stars.md). This leaves five
marks, with at most sixteen available rays. By 090f and 107w
the only failures are the two pentagons on sixteen rays.

All three exceptions have five lists of length three,
three of length two and one singleton. An exception fixes
the available rays up to isometry and relabelling. The
completions of the three pairs are thus fixed as well.

## 2. A test independent of the two multiplicities

Here is the elementary one-plane test used below. Start
with **any** independent selection S meeting all bases
except possibly some through y, with y outside S. Suppose

    (y × u) · (y × v) ≠ 0       for all distinct u,v in S.

Then there is a colouring. In every missed basis through y
one of its two mates is nonorthogonal to every ray of S.
Indeed to rule out both mates we would need two choices
whose common normals with y point along those mates, in
violation of the test. Mates in different bases through y
are automatically nonorthogonal since each has a unique
perpendicular partner in the plane. Thus one such mate in
each missed basis completes the selection. This is the
one-centre version of the projection idea in
[064n](../island-skeleton/064n-three-blockers-in-one-plane.md).

For our application put **just x** into S initially and
meet the nine bases with any compatible independent choices.
One may now select rays formerly blocked by y. All bases
still missed contain y. We can also exchange the roles of
x,y.

## 3. Checking every placement

Let i,j,k denote the three marked pair normals, with the
choice of their order still free. One choice, say x, must
be perpendicular to at least two of them, say i,j. At the
singleton s both mates are marked, one by each choice,
since neither choice equals s. This forces

    x = N(i,j),      p = N(s,x),      q = N(s,p),

where N denotes a common normal. In every case x is
nonorthogonal to k and q is distinct from k. Hence
y = N(q,k). Test all three unordered choices for i,j.

The first two rows use all list systems on the indicated
zero-based rows of [critical_sixteen.txt](../fields/critical_sixteen.txt)
as enumerated in 090f. The last uses 107za. A coincidence
means a mark repeats an available ray or a choice coincides
with a different required ray. The checker allows marks to
coincide with one another. The last two columns count
independent selections S from §2 summed over the surviving
placements.

| Support | List systems | Coincidences | Placements | Start with x | Start with y |
|:---|---:|---:|---:|---:|---:|
| Pentagon, row 3 | 6 | 10 | 8 | 52 | 172 |
| Pentagon, row 6 | 4 | 4 | 8 | 32 | 130 |
| Yu–Oh and a pentagon | 1 | 0 | 3 | 24 | 118 |

In each placement and in each orientation there is at least
one S. In fact **every one** passes the projection test.
This gives a colouring in every case, the contradiction
required in §1. The proof does not need to examine any bases
through x or y individually.

From this directory run [project_pair.py](project_pair.py).

    python3 -B project_pair.py

All arithmetic is exact in the quadratic fields of 090e
and 107za, including the integer case as a subfield. With a
positive diagonal metric G use N(u,v) = (Gu) × (Gv) and
the inner product in G for the test. This gives the same
common-normal rays as applying a Euclidean isometry to the
metric space before taking cross products.

## 4. A matching criterion at thirty

In a covered flat uncolourable family on thirty rays with
thirteen geometric bases, choose two compatible ordinary
rays. There are nine ordinary rays in total. If ζ counts
other ordinary neighbours of the two choices, counting any
common neighbour only once, then exactly 7−ζ available rays
occur twice. Indeed the ordinary rays besides the choices
and their neighbours occur only in missed bases. All other
available rays are private. This works even with extra
perpendicular pairs between ordinary rays. Hence **every**
such pair with at most five marks and ζ ≤ 3 extends to meet
twelve bases.
