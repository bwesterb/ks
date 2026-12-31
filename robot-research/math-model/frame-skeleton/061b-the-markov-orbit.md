# A sharp 31-ray bound for a single orbit

**Theorem, computer-assisted.** Fix any real orthonormal frame. Suppose
all the rays off the three coordinate planes belong to a single orbit
in the sense of [061](061-a-single-orbit.md). An uncolourable system
with at most **33 rays** contains either **Conway–Kochen 31** or
**Conway–Kochen 33** up to a signed permutation of this frame.

In particular **at least 31 rays are necessary**, and through 32 the
31 is forced. No restriction is imposed on the plane rays. The side
moves can be arbitrarily numerous and through rays outside the system.
Each ray can use arbitrary coordinate signs. In the converse direction
both examples use the same orbit.

This is a different sufficient condition for the sharp bound from
[050](../powers/050-powers-of-two.md). For example (2,1,1) and
(2,−5,1) are perpendicular in this orbit with three distinct absolute
products 4,5,1. Conversely 050 allows the two equal-product interiors
(2,2,1) and (−1,2,−2) outside the Markov orbit.

For the proof impose every geometric constraint and pass to a
ray-critical subset X. Each ray has a base and at least three
neighbours. By 061 the interiors are integral Markov triples up to
sign and scale. The key is to localise every possible error in a
test colouring to just **61 fixed rays**. For 31 and 32 we never
have to see any further coordinates in the search.

## 1. The first three generations

Write a ≤ b ≤ c for absolute coordinates of the primitive integer
representative of an interior. They are pairwise coprime and satisfy

    a²+b²+c² = 3abc.

Indeed the moves from (1,1,1) replace one coordinate a by 3bc−a,
preserving pairwise coprimality. No entry is divisible by three, as
each move negates the changed entry modulo three. In particular no
three interiors form a base. The product of their three squared
lengths would be a square, the determinant squared, yet each length
squared contains exactly one factor of three.

Thus **the three axes belong to X**, by the
[frame lemma](../../notebook/23-sharper-rules.md). Directly, if the
axis triple is absent, give all present axes zero and choose all
other rays in one closed projective octant. Two such rays cannot
be perpendicular as their supports intersect. Each perpendicular
pair in a coordinate plane has one chosen member. In a side base
with normal in Hᵢ, the two interiors have the same projected signs
and differ in sign at i, while the normal has the other projected
sign pattern up to reversal. Hence just one of these three is chosen.

We use the following sets of rays, with all signs and permutations
allowed modulo antipodes.

| Set | Absolute representatives | Size |
|---|---|---:|
| V | (1,0,0), (1,1,0), (1,1,1), (2,1,1), (2,1,0) | 37 |
| Z | (5,2,1) | 24 |
| H | (0,5,1), (0,5,2) | 24 |
| W | (13,5,1), (29,5,2) | 48 |

The interiors in V start at the root and take at most one move.
Z and W take two and three moves respectively. Besides the root
every Markov interior has a dominant coordinate, with square greater
than half the squared length, by 061 §1.

## 2. Exactly how far a neighbour can lie

A reduced path from the root always changes a coordinate other than
the last one. The changed coordinate becomes largest. At any nonroot
triple the last step has the form

    c = 3ab−d,     d ≤ b,     c ≥ 2ab.

After the first step b was itself the preceding largest entry, so
b ≥ 2ad and c ≥ (5/2)ab. If b ≥ 5 the preceding step is already
beyond the first, so b ≥ (5/2)ad.

**Neighbour bound.** Every interior perpendicular to an interior
of V or Z has middle coordinate b ≤ 10.

The perpendicularity equation gives c ≤ 5b+2a. If a ≥ 3 then
c ≥ (3a−1)b ≥ 8b, impossible. If a = 2, we have d ≤ b/4 and
(23/4)b ≤ 5b+4, giving b ≤ 5. Suppose a = 1 and b > 10. We have
(13/5)b ≤ c < 3b. For some ordering (t,s,u) of (1,1,1), (2,1,1)
or (5,2,1), perpendicularity implies

    |tc−sb| ≤ u.

At t = 1, either s ≤ 2 or s = 5, giving a gap greater than five.
At t = 2, only s = 5 could work, but then u = 1 and 2c−5b ≥ b/5.
At t = 5 the inequality is impossible as well.

The five triples with b ≤ 10 are exactly the interiors in the
table, ignoring signs and permutations. This uses just the displayed
Markov equation and c < 3ab. The normal of an interior in a given
coordinate plane has the other two absolute coordinates interchanged
up to scale. By coprimality their reduced ratio identifies both
integers. Thus a diagonal normal sees the pair (1,1), a normal of
slope 2 up to reflection and interchange sees (1,2), and H sees
(1,5) or (2,5). In each case the missing entry is one of two roots
of the Markov equation.

Here are the resulting incidences, also verified by the function
`geometry` in [shells.py](shells.py).

* Outside V, a non-axis ray of V can only have neighbours in Z.
  For a plane ray use also that its plane mate is in V.
* Each z in Z has one interior neighbour and one plane neighbour
  in V, forming a base with z. There are no pairs within Z.
  Outside V the possible neighbours are two normals in H and
  two children in W, with one child per normal forming a side.
* Each w in W has exactly two neighbours in V ∪ Z ∪ H ∪ W,
  a unique parent z and their normal h in H. In particular W
  contains no perpendicular pair.
* Each h in H can touch two members of Z and two of W. Outside
  these interiors its only possible neighbours are its axis and
  its mate, which also lies in H.

## 3. Paying for a constraint beyond the first two generations

In X mark a member of Z if it belongs to a base other than the one
available in V ∪ Z. Let v,z,f be the numbers present from V, from
Z and of these marks respectively. For z > 0 we claim

    |X| ≥ v + z + max(2, z/2 + f) + 2 [f > 0].                 (1)

For z = 0 just use |X| ≥ v.

Each mark needs a distinct child in W, by §2. Put one such child
aside per mark. Every present member of Z needs a neighbour outside
V. At a marked member we can use the normal in H belonging to
the marked base. At an unmarked one any such neighbour is still
available because a child touches just its own parent in Z. Each
available neighbour serves at most two members of Z. This accounts
for at least z/2+f rays from H ∪ W.

If W is empty in X, a present member of H needs its mate in a
base, so at least two rays occur in H when z > 0. If W is present
then at least **two more rays** occur outside V ∪ Z ∪ H ∪ W.
Indeed a member of W has degree at least three. A single additional
ray cannot have a base. If it is interior it needs a side normal,
yet all the possible interior neighbours of plane normals in V or
H are in the table. If it is a plane ray it cannot have a mate
in the table, nor be a side normal for two interiors in the table.
For the latter assertion, sides at V or Z have their normals in
the table, and two W rays are never perpendicular.

When f > 0 we also have at least one member each of H and W.
Together these counts prove (1), including f = 0 when a W ray
occurs without a mark.

## 4. Colouring tests with a fixed exterior

A test chooses one axis k, assigns the three axes accordingly and
assigns arbitrary bits to the other 34 rays of V. All rays outside
V are assigned one exactly when coordinate k is dominant. This
covers every base consisting entirely of rays outside V. Indeed
there every ray has a dominant coordinate, and the indices of
perpendicular rays must be different. The same argument checks
bases through an axis with both other rays outside V, since the
plane diagonals are in V. All pairs involving the axis and an
exterior ray are safe.

For the finite test use every perpendicular pair and every base in
V ∪ Z. A pair with a selected ray in Z and a selected ray in V is
counted as a violation only if the Z ray is marked. All other pair
and base violations count in the usual way. A violation is relevant
only if **all its rays belong to X**.

If a test passes, turn off each selected unmarked member of Z in
a conflicting pair. Its only possible base is the one through the
two neighbours in V, and one of those is already selected. Thus
these corrections lose no coverage. All bases and pairs involving
a non-axis ray of V were included by §2. This would give a colouring
of X, proving that every test must have a relevant violation.

## 5. Finite verification

Run `python3 -B shells.py` here with a C++20 compiler supporting
128-bit integers. [shells.cpp](shells.cpp) searches subsets of 61
rays with 24 possible marks. It receives the 138 pairs, 46 bases
and 24 symmetries computed by Python from the coordinates.

Start with the three axes. For the current partial record S, find
any test passing there. For each of its violations on the full
61 rays branch by adding the whole violating pair or base to S,
including a mark for a pair that requires one. Ignore additions
costing more than 33 by (1). These branches cover all possible
X extending S. Each addition strictly increases the record.
Cache exact records after a signed permutation. If no passing
test was found, send the whole record for the last check.

In detail, for each chosen axis start with the dominant assignment
and four tie choices on the plane diagonals. In any failed constraint
some free bit must change. The search tries each such change,
freezing that bit. Only the bits of V off the axes are free.
The score used to choose a passing test only affects search order.

There are **1,579,170 partial records** and 21 final records. Five
already contain Conway–Kochen 31 and one contains Conway–Kochen 33.
The latter is V minus the four rays of slope 2 or 1/2 in one
plane, with either sign, as in
[Trandafir and Cabello, proof of Theorem 1](https://arxiv.org/pdf/2501.11640#page=3).
The program verifies criticality directly with all perpendicular
pairs, giving 71 pairs and 17 bases for the 31, 76 and 20 for the 33.

For the other 15 records, six unmarked and nine marked, z is even
and at least four, and (1) is exactly 33. No further V or Z rays
or marks fit. Equality forces each of the z/2 neighbours of §3
to serve two members of Z. Thus they all lie in H, and partition
the present members of Z into pairs. Each mark has its prescribed
child in W using this normal. There are no more children. In the
unmarked case W would also have required two extra rays.

Across these records there are five such partitions. A plane
normal without a child must have its mate. Two possibilities
survive. The unmarked one gives a colourable set of 33. The marked
one specifies 31 rays with two still missing. By minimum degree,
each missing ray needs at least two of the known rays as neighbours.
Form their common normals, trying every pair of additional rays
allowed by the Markov equation or the planes. The checker requires
degree at least three and membership in a base, and tests colouring
on any survivor. This exhausts the last possibility.

The 34-ray example of [047c](../interior/047c-thirteen-interiors.md)
uses this orbit as well and is ray-critical, so the two-system
classification stops at exactly the right order.
