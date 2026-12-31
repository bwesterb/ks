# Disjoint bases with almost all contacts

Consider pairwise disjoint orthonormal bases of real rays in
dimension three. Assume no **external triangle**, meaning three
mutually perpendicular rays from three different bases. A contact
is a perpendicular pair between bases. It is unique if present,
as recalled in [057e](057e-seven-dense-frames.md).

**Theorem, computer-assisted.**

* For six bases with all 15 contacts, the [checker](orders.py)
  produces a necessary list of **85** slot patterns, up to
  permutations of the bases and their slots.
* Seven bases have at most 20 contacts, and with 20 there are
  **only two possible patterns** up to relabelling. They are

        -001102    -001102
        0-11222    0-11222
        01-2210    01-2210
        012-120    012-120
        0112-22    0112-22
        01212-.    01212-.
        01110.-    01120.-

  The two last bases lack a contact. As in 057e, row i column j
  gives the slot at i meeting j. Each pattern fixes all signs
  of scalar products, up to orienting the rays.
* Eight bases have at most **25 contacts**. If there are 25,
  the three missing contacts have six different endpoints.

These are restrictions on realisable patterns. No claim that all
survivors occur is needed. The seven-base bound without the
classification was 057e.

## 1. Signs and slot enumeration

We reuse the sign calculation of 057e §§1–2 and its implementation
in [seven.cpp](seven.cpp). For clarity, R(A,B) = AᵀB denotes
the matrix of inner products between two oriented frames. Each
contact has 32 possible signed matrices with one zero. For
each triple of bases the three equations

    R(A,B) R(B,C) = R(A,C)

with each possible middle base require both signs in every
nontrivial entrywise equation after moving the right side to
the left. On triangles of contacts we check also the determinant
signs. Number the bases from 0. Orient each column of R(0,j)
with its first nonzero entry positive. For R(0,1) we may keep
only the first such pattern since flipping rows of frame 0
and renormalising the columns acts transitively on them.

For six bases take the 186 slot patterns of 057e §2.
[frames.cpp](frames.cpp) enumerates all their sign assignments.
Use §§2–3 below to retain 85 slot patterns.

To construct seven bases missing just contact 56, take one of
these 85 on the first six bases. Choose any one as base 5, then
append base 6 with any five contacts to bases 0 through 4.
Use a fresh slot in row 6 only in order of first appearance.
Check the triangle and quadrangle rules of 057e §2 with the new
base. Require deleting base 5 also to leave a pattern in the
list of 85. As in 057e permute bases 0 to 4, allow swapping 5
and 6, and number slots by first use. When choosing one such
ordering we may give dummy labels to entries 56 and 65, since
these entries are last in their rows. Replace the dummy labels
by dots after choosing the ordering.

Enumerate all sign assignments again. For the one missing contact
the matrix has no zero entries. Try all 512 sign matrices subject
to both signs in the three termwise row products for each pair
of rows, leaving 192. Check each scalar equation of the three
matrix products for each triangle as above. No determinant test
is needed for a triangle containing 56.

## 2. Equalities and strict inequalities in log coordinates

Use the costs −log |Rᵢⱼ| of nonzero entries as in 057e §3.
There are four positive variables at a contact, from the two
nonzero entries in the exceptional column followed by the two
in the exceptional row, in index order. At a missing contact
simply take nine positive variables in row-major order. All
costs are positive by disjointness. Order the base pairs
lexicographically. There are 60 variables on six bases and 89
on seven.

In each scalar matrix equation in §1 group the positive and
negative terms, ignoring zeros.

* A single term on either side against one on the other gives
  an equality of costs as before.
* A single term against two or more has magnitude strictly larger
  than each of those opposite it. This gives strict **linear**
  inequalities, since the cost of a product is the sum of costs.
* We need no further test for two terms against two.

An additional rule comes from the two pairs of variables at
each contact. In either pair the squared magnitudes are
complementary, so **equal costs have equal complementary costs**.
Strict inequalities reverse on taking complements. This works
across pairs from different bases as well.

[orders.py](orders.py) performs integer row elimination on the
equalities. A nonzero row of one weak sign rules out positivity.
Express each variable in free coordinates, using a common positive
scale. A variable expressed by a row with every coefficient
nonpositive is impossible. Whenever two contact variables have
identical expressions, equate their complementary costs and
repeat until stable.

Project all strict inequalities into the same free coordinates.
A required positive form with nonpositive coefficients, or two
opposite required signs on proportional forms, gives a contradiction.
For each two contact variables compare their difference with
these forms up to a nonzero factor. We know its sign also if it
has just one weak sign among its coefficients and is nonzero.
Apply the complement rule to all the strict comparisons so found.
A cycle is impossible by transitivity. Use both decreasing and
increasing column order in the elimination.

## 3. Short certificates

For three exceptional cases use the extra positive combinations
in `PROOFS` in orders.py. The list of strict forms starts with
the positive variables in their index order and then the distinct
strict differences from §2 in lexicographic order of their
coefficient vectors. Number the forms from zero. The checker
verifies the following operations in the free coordinates.

* A positive combination equalling zero is impossible.
* If a positive combination is a positive multiple of xᵢ−xⱼ,
  append xⱼ′−xᵢ′ as another positive form, with primes denoting
  the complements above.

For example, one of the seven-base patterns gives twice x₂₂−x₁₀
as the sum of forms 776 and 1340. Hence x₁₁−x₂₃ is a new
positive form, number 1377. Adding form 322 forces x₂₁ > x₉.
Now x₈−x₂₀ is another positive form. A combination of both new
forms and four old ones vanishes.

| Bases | Slot inputs | With signs | Signed assignments | Remaining patterns |
|---:|---:|---:|---:|---:|
| 6 | 186 | 186 | 194 | 85 |
| 7 | 1450 | 517 | 605 | 2 |

The seven-base list retains just one signed assignment per pattern.
The slot inputs in that row use the six-base restriction first.

## 4. An eighth base

Make the graph of missing contacts on the eight bases. Each
seven-base subset has at least one missing contact by 057e,
so the graph has at least two edges. If there are only two,
delete a vertex of one edge. If there are three and two have
a common vertex, delete that vertex. In either case exactly
one edge must remain, so the deleted vertex has degree one
or two, respectively.

[extend.py](extend.py) starts with each of the two surviving
signed seven-base patterns and chooses the one or two old bases
to which an eighth has no contact. Append the new contacts in
increasing order of old base index. Try each slot of the old
base and each used or first unused slot of the new one. Enforce
the triangle and quadrangle rules of 057e. For the new signs
make the first nonzero entry positive in each column of the
matrix from the first contacting base to the new one. Impose
all three sign tests of §1 on each triangle as it is completed.
Append the missing contacts last using all 192 choices for each,
subject to the same tests.

| New contacts | Slot patterns | Signed extensions | Variables |
|---:|---:|---:|---:|
| 6 | 4 | 4 | 122 |
| 5 | 192 | 256 | 127 |

Apply the linear part of §2 without even using complementarity.
None survives. Thus if there are at most three missing contacts
they are exactly three disjoint edges.

In particular, on nine bases at least four contacts must be
missing. If exactly four are missing then they too are disjoint.
Indeed deleting an endpoint of a missing edge leaves at least
three missing contacts, so the claim follows.

## Verification

Run from this directory with assertions enabled in C++ and
Python 3.10 or later. The file `/tmp/ks-six` then contains the
85 required patterns for six bases. A line is the slot matrix
read row by row. The second file holds the two seven-base
patterns followed by matrix sign indices, as decoded by
`signs` in orders.py. The checks use only integer calculations.

    set -o pipefail
    g++ -std=c++17 -O3 frames.cpp -o /tmp/ks-frames
    /tmp/ks-frames 6 | python3 -B orders.py 6 > /tmp/ks-six
    /tmp/ks-frames 7 < /tmp/ks-six | python3 -B orders.py 7 > /tmp/ks-near
    python3 -B extend.py < /tmp/ks-near
