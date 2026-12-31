# Exactly five even incidence patterns through 31 real rays

**Theorem, computer-assisted.** On at most 31 distinct real
rays in dimension three there are exactly five possible
incidence patterns of nonempty even sublists of bases.
Here even means every ray occurs evenly often in the
sublist. In every case each used ray occurs twice.

| Rays | Bases | Incidence pattern | Basis row rank over ℝ |
|---:|---:|---|---:|
| 27 | 18 | [Cyclic](057zzam-minimum-even-bases.md) | 17 |
| 30 | 20 | [Partition I](057zzas-two-partitions.md) | 19 |
| 30 | 20 | [Partition II](057zzas-two-partitions.md) | 19 |
| 30 | 20 | [Partition III](057zzas-two-partitions.md) | 19 |
| 30 | 20 | [Dodecahedral](057zzal-dodecahedral-frames.md) | 20 |

In particular the dodecahedron is the **unique nonbipartite
dual** among these patterns. It has only one placement up
to orthogonal maps and relabelling. The classification is
of the sublist itself. Unlisted pairs and bases are allowed.

## 1. Consequences for real dependencies

On at most 31 rays, every nonzero real linear dependence
between incidence rows is a scalar multiple of the
**difference between two partitions** of the same rays
into bases. The only possible supports are the first
four rows of the table.

Indeed, real rank is at least binary rank by the minor
criterion. By [057zzap](057zzap-no-even-merges.md)
the deficiency is at most one, and real dependence
requires one of the five binary patterns. The bipartite
cases already give the claimed relation. In the
dodecahedral case there is no further basis on these
30 rays, and one outside ray cannot make a new basis
since all old perpendicular pairs have their third
ray. The coefficient on either end of each dual edge
must be the negative of that on the other end. An
odd cycle and connectivity therefore give full real
rank. This also explains why the binary and real ranks
can differ by one.

The ranks coincide if all squared cosines are rational.
Indeed [057zzal §2](057zzal-dodecahedral-frames.md)
forces a squared cosine (3−√5)/2 on the dodecahedron.

## 2. A strict comparison on sixty variables

By 057zzap and 057zzam it remains to classify twenty
bases on thirty rays, each ray appearing twice.
Use exactly the sign search of
[057zzaq §§1–2](057zzaq-full-binary-rank.md). Of 5,783
cubic duals, 182 reach 279 assignments of signs on dot
products. As before leave undetermined pairs open.

Write Dᵢⱼ for unit dot products. At each ray x there
are two pairs of mates, denoted u₀,u₁ and v₀,v₁.
They form two bases of the same plane. Therefore

    |D(uᵢ,vⱼ)| = w(x,i XOR j)

for two positive values strictly below one. This follows
by the row and column sums of squares in the orthogonal
two-by-two transition matrix. Distinctness excludes
zeros and ones. Use the sixty positive variables

    L(x,k) = −log w(x,k),         k = 0,1.

Record the above four products at every x. In addition
for any listed basis (x,y,z), take i outside the basis
perpendicular to x in the list and j similarly at y.
Then

    Dᵢⱼ = Dᵢz Dⱼz

since only the components along z contribute. Each
factor already has a magnitude w. This represents
the magnitude of Dᵢⱼ by a product of two such factors.
Equate the log sums for all representations of the
same pair.

Now expand over each basis B, for i,j outside it,

    −Dᵢⱼ + Σ Dᵢₖ Dⱼₖ = 0,        k in B.

Use only expansions in which every term is known zero
or has known sign and a magnitude expressed in the w.
Suppose one sign occurs in exactly one term. Its
magnitude equals the sum of those of the opposite
sign. In the case of one opposing term, equate the
negative logs. With two or more, the negative log
of each opposing magnitude is **strictly larger**
than that of the singleton. Thus each comparison
gives an integer linear equation or a strict
inequality, using the same sixty variables throughout.

## 3. Integer verification

The [checker](even_log.py) rejects 248 assignments
by these comparisons alone. For each rejection it
checks that a nonempty positive integer combination
of strict rows lies in the span of the equation rows.
This is a contradiction since that combination would
be strictly positive and zero at once. The verification
uses integer row reduction, cancelling a leading entry
by cross multiplication and dividing by the common
factor of the resulting row.

For reproducibility the checker also finds these
certificates itself. First express the log vector in
free coordinates as L = M y / d with integral M and
positive d. Each coordinate of y is initially one of
the positive log variables. Keep the invariant that
each yⱼ is a strict row evaluated on L.

For a strict row t with r = tM, if every entry of r
is nonpositive, then

    d t − Σ rⱼ bⱼ

is the desired combination, where bⱼ is the strict
row representing yⱼ. Verify this combination against
the original equations, independently of the search.
Otherwise a positive entry rⱼ allows replacing yⱼ by
tL, using r·y = d tL to express the old coordinate.
This gives another matrix and positive denominator.

Take the first strict row evaluating below one at y
all ones, using the order in the checker. Stop if none
exists or after 3,000 iterations. Every case without
a checked contradiction proceeds to the next step.

## 4. The last five graphs on thirty rays

The remaining 31 sign assignments occur on just five
dual graphs. The checker identifies 5,7,16 assignments
on patterns I,II,III respectively. It identifies two
on the dodecahedron, verifying a decagon with spokes
to two pentagons stepping by two. The links in the
theorem give actual placements of these four graphs.
The assignment counts are upper bounds for the sign
search and do not count geometric placements.

One final graph has one remaining assignment. Using
the ray labels of [057zzas §1](057zzas-two-partitions.md)
its bases are

    012 034 157 29B 36A 48C 56D 78E 9AG BFH
    CIJ DKM EFL GNP HIQ JOR KLS MNO PQT RST.

Set 0,1,2 along the coordinate axes, and put

    v₃ = (0,a,1),     v₅ = (b,0,1)

with a,b nonzero by distinctness. Use the cross products
of 057zzas §1 with seeds 0,1,3,5. Write

    A = a²,      B = b²,       F = AB−A+B,       H = AB+A+B,
    T = A²B+2AB+A+B,
    Z = (A²−1)² + A³ + (A+1)³ B² + 2(A+1)B.

Two polynomial expansions suffice.

    v₂₆·v₂₅ = −b(B+1)² H² F² T² Z,
    v₈ × v₁₅ = F (−ab,B+1,−a).

The first vanishes by the listed basis PQT. Since
H,T,Z are positive it forces F = 0. The second then
identifies two distinct rays. This excludes the last
candidate and completes the classification.

## 5. Reproduction

From this directory use Python with only the standard
library and C++20 with assertions enabled. Renamed
earlier entry points may generate warnings.

    g++ -std=c++20 -O3 -DEVEN_TWENTY even_duals.cpp -o /tmp/even-duals20
    g++ -std=c++20 -O3 -DEVEN_CLASSIFY even_thirty.cpp -o /tmp/even-classify
    /tmp/even-duals20 | /tmp/even-classify | python3 -B even_log.py

This uses the sign part of 057zzaq only. The classification
is independent of the blocking search there. The latter
proves a different property, that **every** placement of
the even sublists remains colourable with arbitrary further
perpendicularities and rays up to the total of 31.
