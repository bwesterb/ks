# Twenty-six contacts on eight bases and an obstruction on nine

Take any list of distinct real orthonormal bases in dimension
three. Allow sharing and perpendicular triples assembled
across three disjoint bases. Call the latter transverse.
Write

* J for the number of **pairs of disjoint bases** in contact,
* E for the number of **distinct perpendicular ray pairs**
  witnessed across such disjoint bases.

A disjoint pair of bases has at most one contact, by uniqueness
of the common perpendicular of two rays. Thus E ≤ J. Repeated
witnesses are possible when bases share rays. Call a basis
pair missing when it contributes nothing to J, including when
the bases intersect.

**Theorem, computer-assisted.**

1. On eight bases, J ≤ 26. If E = 26 the bases are disjoint.
   There are exactly **two** arrangements in equality up to
   orthogonal maps and relabelling. They are rigid, with
   coordinates in ℚ(√2), and each has three transverse triples.
   A ninth basis adds at most **five** to E in either case.
2. On nine bases, **J ≤ 32**. This improves the bound 33
   of [056bp23](056bp23-seven-with-all-contacts.md).
   If E = 32 then the four missing pairs form a matching.
   No contact has two witnesses.

In particular, even for nine listed bases with further unlisted
triples, any count of distinct retained active contacts across
disjoint bases is at most 32. For eight bases, if all 26 are
retained active contacts, **every** slot of every basis is
active, as seen in the two patterns below. The restrictions on
contact counts need no colouring hypotheses.

## 1. Reduction to replacements of a complete six

Seven disjoint bases all in contact admit at most four further
contacts from any eighth basis by 056bp23. Thus on eight bases
even J ≥ 26 forces at least two missing pairs. They must be
disjoint as edges, since deleting a common endpoint would
otherwise leave a complete seven. In particular J ≤ 26.

Similarly J ≥ 33 on nine would require three missing pairs
forming a matching. Indeed if at most two vertices cover
all missing pairs, keep a complete seven. The two remaining
bases give at most 4+4+1 further contacts.

For either putative extremum, remove one endpoint of each
missing pair. What remains is an ordered source of six
pairwise disjoint bases with all 15 contacts. Each omitted
basis B has a partner x in this source. Replacing x by B
still gives a complete six.

We first find candidate replacements singly, then in pairs.
For each fixed source, **including its signs**, draw an edge
xy if x and y can both be replaced with the two replacements
in contact, passing our necessary tests on the eight bases.
A realization on nine bases would give a triangle in one such
graph. We will find none.

## 2. Finite tests

### Ordered sources and possible replacements

Use [complete_seven.cpp](complete_seven.cpp) with argument
6, stopping the calculation of 056bp23 one stage earlier.
This allows transverse triples. It gives 1,341 slot patterns
and 1,469 signed sources.

Recall the convention of
[057e](../frame-cliques/057e-seven-dense-frames.md)
and [057f](../frame-cliques/057f-almost-all-contacts.md).
The slot in row i column j is the ray of basis i facing j.
A sign matrix is the entrywise sign of R(i,j) = Fᵢᵀ Fⱼ,
where columns of F are oriented unit representatives. Use
32 sign matrices for each possible position of a single zero.
For an intersecting pair there are 16 choices per position
of the common ray. For a disjoint pair without contact, use
the 192 full sign matrices passing the two-sign test on
each pair of rows. These are the same lists as in 057e
and 057f.

Build a table from the six-base slot patterns. Put the bases
in all 720 orders and number slots by first use in their row.
Use the entries on the first five as the key. As value record
the five slots facing the sixth basis and its five slots facing
them. After removing duplicate values at each key there are
24,090 keys and 951,000 key-value pairs.

For a signed source and position x, put x last. For the other
five ordered bases consult this table to obtain all slots for
a replacement. If a new label appears in an old row with only
one label used so far, try either of the other two labels of
that row. On the replacement itself any unused labels are
symmetric. This works since the five bases together with B
must occur in the table after some ordering and relabelling.

### Signs

Orient the new columns so their first nonzero entries in
the matrix from the first contacting old basis are positive.
Use every choice of the incoming sign matrices compatible
with the triangle tests of 057f. Specifically each scalar
equation of R(i,j) R(j,k) = R(i,k) requires both signs or
only zeros after moving all terms to one side. Test all
three possible middle bases. As in 057e use determinant
sign compatibility too on triangles without a full sign
matrix.

For the exceptional pair x,B try both possibilities.

* If disjoint, use a full sign matrix. Exclude squares
  through x,B and two other bases, using equality of the
  involved slots at each vertex.
* If sharing, try all label choices for the common ray.
  For every third basis among the other five the contacts
  from x and B must use the common ray exactly when they
  hit the same target. In fact if both contact slots were
  distinct from the common ray but hit the same target,
  those two slots would have two common perpendiculars.

When combining two replacements, try every contact and sign
matrix between them. The four ordinary triangles with an
old basis can be tested first. The two remaining triangles
each involve just one of the exceptional matrices already
listed. This is implemented by
[eight_replacements.cpp](eight_replacements.cpp).

### Positive logarithms

At six, seven and eight bases additionally use
[replacement_logs.hpp](replacement_logs.hpp).
Here are its precise tests.

Write a cost for the negative logarithm of each nonzero
absolute entry, using zero cost for an entry of magnitude
one. For a full disjoint pair take nine positive variables.
For a sharing pair the remaining two-by-two orthogonal
block needs two positive variables, one for its diagonal
and one for its antidiagonal. For a contact use the four
positive variables of 057f §2. The two nonzero entries
of the exceptional column form one pair, those of the
exceptional row another. Each entry outside that row and
column has magnitude the product of the opposite members
of these pairs by the cofactor formula.

In every scalar product equation, a single term on each
side gives a linear equality of costs. Solve by integer
elimination. A nonzero equality row entirely of one weak
sign is impossible by positivity. Express each variable
in terms of a subset of the original positive variables,
using a common positive denominator. Within each of the
pairs at a contact and each two-by-two rotation the squared
magnitudes sum to one. Thus equal costs among these variables
force equal complementary costs. Add these equalities and
repeat until stable.

When one term equals a sum of two or more positive terms,
its cost is strictly smaller than each of theirs. Each such
comparison projected into the free coordinates must have
some strictly positive coefficient in the required difference.

All arithmetic in these tests is integral. Matrix rows are
scaled down by their gcd. Assertions keep operands of cross
multiplication below 10⁹ in absolute value. A projected cost
difference needs at most eight signed summands each below
10¹⁸, within signed 64-bit range.

## 3. Counts and the nine-base bound

The three columns here count passes of initial elimination,
complement closure and projected strict comparisons. Each
line begins with the signed candidates generated from the
previously surviving sources or replacements.

| Bases | Initial elimination | Complement closure | Strict comparisons |
|---:|---:|---:|---:|
| 6 | 1435 | 1111 | 904 |
| 7 | 62151 | 5589 | 2308 |
| 8 | 234 | 33 | 32 |

The last 32 candidates give 21 distinct signed sources with
at least one edge in the graph of §1. Fourteen graphs have
one edge, four have two edges and three have three edges.
None has a triangle. This proves J ≤ 32 on nine bases.

Among the 32 candidates on eight bases there are 24 with
some sharing. For each of these, some common ray supplies
at least two contacts with repeated witnesses. Thus E ≤ 24
in this group. The other eight reduce to the following two
slot patterns, each four times. Put the four bases outside
the missing pairs first, then the two pairs. Try all orders
within those constraints, numbering slots by first use and
choosing the lexicographically least form.

    Pattern A    Pattern B
    -0001212     -0010022
    0-010012     0-120122
    00-11212     01-21100
    012-2202     001-2102
    0100-.11     0010-.12
    0121.-12     0112.-00
    011220-.     011122-.
    012122.-     001102.-

## 4. A hand proof of rigidity

Use zero-based indices. In each pattern take a centre basis
as the three coordinate axes in slot order. For each other
basis i call its slot meeting the centre Hᵢ, and call its
remaining slots in increasing order Pᵢ,Qᵢ. Every coordinate
written as a parameter in an H is nonzero since the bases
are disjoint. The perpendicular triples through the axes
allow the following descriptions.

### Pattern A

Take centre 2. The horizontal slots are

    H₀ = (0,1,a),     H₁ = (0,−a,1),
    H₃ = (b,0,1),     H₄ = (1,0,−b),
    H₅ = (1,c,0),     H₇ = (−c,1,0),
    H₆ = (d,0,1).

Taking common normals as required by the pattern gives
representatives

    P₀ = H₄ × H₀ = (b,−a,1),
    Q₀ = H₀ × P₀ = (1+a²,ab,−b),
    P₄ = H₁ × H₄ = (ab,1,a),
    Q₅ = H₁ × H₅ = (−c,1,a),
    Q₇ = H₃ × H₇ = (−1,−c,b),
    P₇ = H₇ × Q₇ = (b,bc,c²+1),
    P₆ = P₀ × H₆ = (−a,d−b,ad),
    Q₆ = P₄ × H₆ = (1,a(d−b),−d).

Use H₃ ⟂ Q₅, P₄ ⟂ H₇, Q₀ ⟂ P₇ and P₆ ⟂ Q₆. Thus

    a = bc,    abc = 1,    a²+abc−c² = 0,    b²−2bd−1 = 0.

Hence a² = 1, b² = 1/2, c² = 2 and d = −b/2.

### Pattern B

Take centre 1. The horizontal slots are

    H₀ = (0,1,a),     H₄ = (0,−a,1),
    H₂ = (b,0,1),     H₅ = (1,0,−b),
    H₃ = (1,c,0),     H₆ = (−c,1,0),
    H₇ = (1,d,0).

The required common normals now give

    P₂ = H₆ × H₂ = (1,c,−b),
    Q₃ = H₄ × H₃ = (−c,1,a),
    P₃ = H₃ × Q₃ = (ac,−a,c²+1),
    P₅ = H₀ × H₅ = (−b,a,−1),
    Q₅ = H₅ × P₅ = (ab,b²+1,a),
    Q₆ = P₅ × H₆ = (1,c,ac−b),
    P₄ = H₂ × H₄ = (a,−b,−ab),
    Q₄ = H₇ × H₄ = (d,−1,−a).

Use H₀ ⟂ P₂, P₃ ⟂ Q₅, P₄ ⟂ Q₆ and P₄ ⟂ Q₄. Thus

    c = ab,                    abc−b²+c² = 0,
    −a²bc+ab²+a−bc = 0,        a²b+ad+b = 0.

Hence a² = 1/2, b² = 2, c² = 1 and d = −3c.

### Completion

In either case choose coordinate signs to make a,b positive.
The equations determine c,d including signs. Starting from
the three axes and the H slots, determine every remaining
ray in succession by two known perpendiculars. The
[checker](eight_extreme.py) verifies this closure, all
24 rays distinct, and precisely the required 50 perpendicular
pairs. It works in integer coordinates with diagonal metric
(1,2,2) in A and (2,2,1) in B, equivalent to multiplying
Euclidean coordinate components by the square roots of the
metric entries. The counts of transverse triples are read
directly from the slot patterns.

## 5. A ninth basis

Call the 24 rays old. Contacts of the new basis through an
old slot contribute nothing new to E. Any old perpendicular
pair witnessing such a contact belonged to two disjoint old
bases, since a pair in the same old basis could not now be
witnessed against that basis by a disjoint new one.

Apply the normal construction of 056bp23. If all new slots
have at most one old perpendicular, at most three contacts
are new. If all contacts come from one slot, a new slot has
at most three old perpendiculars, checked by listing normals
of old pairs. Otherwise a slot p with two old perpendiculars
and an old perpendicular q distinct from p at a second slot
determine the whole basis. The checker uses 117 pair normals
in A and 119 in B. In both cases the maximum additional
contribution to E is five. It is attained at five bases in
A and eight bases in B.

Consequently E = 32 on nine bases excludes any eight with
E = 26. Pick one witnessing pair of bases per distinct
contact and draw those 32 edges. Every vertex has degree
at least seven since deleting it leaves at most 25 edges.
The four omitted pairs therefore form a matching. If a
contact had two possible witnesses, an omitted witness
would have an endpoint sharing a ray with a different
basis in the retained witness. These two bases would form
a second omitted pair incident with the same endpoint.
Thus there is no duplication.

## 6. Reproduction

Run in this directory with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 complete_seven.cpp -o /tmp/ks-complete-six
    g++ -std=c++17 -O3 eight_replacements.cpp -o /tmp/ks-eight-replacements
    /tmp/ks-complete-six 6 | /tmp/ks-eight-replacements > /tmp/ks-eight.in
    python3 -B eight_extreme.py < /tmp/ks-eight.in

The signed input generation and tests took about 15 CPU
seconds in one run. The two rigid sets can be obtained
directly as the metric and ray list returned by
eight_extreme.geometry(0) and eight_extreme.geometry(1).
