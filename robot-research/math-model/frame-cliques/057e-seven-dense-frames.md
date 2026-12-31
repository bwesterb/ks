# Seven bases with all possible contacts

Call two disjoint orthonormal bases of real rays in dimension
three **in contact** when one ray in the first is perpendicular
to one ray in the second. There can be at most one such pair.
Indeed, two perpendiculars to one ray in the same other base
would identify a shared ray. With all four rays distinct they
would give a quadrangle, impossible by uniqueness of the common
perpendicular to two rays.

**Seven-base theorem, computer-assisted.** Suppose seven distinct
bases have at most one pair sharing a ray, and every disjoint pair
is in contact. Suppose also that no three pairwise disjoint bases
supply one ray each forming another orthogonal triple. Then
there **must** be a sharing pair. Up to labelling there is only
one possible pattern of contact slots,

    -000111
    0-11022
    01-2022
    012-201
    0120-21
    00011-0
    000110-

where the two last bases share slot zero. Entry ij for disjoint
bases denotes the slot in base i making contact with base j.
Thus the shared ray handles **exactly three** of the five
contacts of either of its bases, and a **single mate** in each
base handles the other two. We need only necessity.

**Application.** Suppose ten bases force two rays x,y to one
at absolute inner product at most 1/3, imposing every geometric
triple and every perpendicular pair. The ten bases together use
**at least 29 rays**. In particular at twelve bases through
**32 rays**, deleting any pentagon leaves a connected graph in
a ray-critical KS family. This follows from
[055b](../pentagon-types/055b-twelve-bases-and-a-clifton-gadget.md)
since the other component would use at least four more rays.

## 1. Signs of frame changes

Write each frame A with arbitrary choices of unit representatives
as columns. For every two take the orthogonal matrix
R(A,B) = AᵀB. For disjoint contacting bases its sole zero is
at the contact. With this zero moved to the first row and first
column, the signs up to row and column reversals are

    0 + +
    + + −
    + − +

Indeed make the four signs touching the row or column positive.
The remaining two-by-two block alternates along each row and
column by orthogonality. Its overall sign can be switched by
flipping the two lower rows and first column together. This gives
32 patterns from independent row and column flips modulo
simultaneously flipping all of them. For two bases sharing a ray,
the corresponding entry is ±1, the rest of its row and column
zero, and the remaining block has four nonzero entries with
negative product. This gives 16 patterns. In each case the sign
of the determinant is determined by the signs of the entries.
All nonzero terms of the determinant have the same sign.

Check every triple A,B,C. The three determinant signs multiply to
one, and

    R(A,B) R(B,C) = R(A,C).                                     (1)

At each entry, move the right side to the left. If any nonzero
terms occur, both signs must occur. Test each of the three choices
of middle frame. Reversing the other two only transposes the test.

## 2. Enumerating contact slots

[seven.cpp](seven.cpp) starts with one base and appends disjoint
bases up to seven. For each old base choose any slot for its
contact to the new one. On both old and new bases unused slots
are interchangeable, so use only the first unused slot as a new
label. Apply the following tests within disjoint subfamilies.

* In a triangle of bases, at most one uses the same slot twice.
  Two repetitions and a change give a quadrangle on the rays.
  Three repetitions give the excluded orthogonal triple.
* A cycle of four bases cannot use a single slot at each base
  throughout that cycle. Again this would give a quadrangle.

For the case of one sharing pair start with six disjoint bases
and let any one of these, F, share any of its slots v with slot
zero of a seventh base G. For every other base I the following
three conditions are equivalent.

* F contacts I through v.
* G contacts I through v.
* I uses the same slot to contact F and G.

The first two are equivalent and imply the third by uniqueness
of the contact. Conversely a ray in I perpendicular to a different
mate of v from each base would be v itself. Use these equivalences
and check the preceding triangle and quadrangle tests only within
disjoint subfamilies.

For every candidate require some assignment of matrix signs
as in §1. Process pairs in order 01, 02, 12, 03, 13, 23 and so on.
Orient the rays of each frame j > 0 so that the first nonzero
entry of each column of R(0,j) is positive. For the other pairs
try all signs. Once the two earlier matrices of a triangle are
assigned, intersect the choices for its last matrix with those
passing the tests in §1. The masks in the code tabulate this
for contact triangles, and the final sharing pair is tested
directly.

After each extension identify patterns by permuting bases, keeping
the sharing pair last in either order if present, and numbering
slots by order of first use in each row. Take the least resulting
string. Both the sign test and the forbidden subpatterns are
inherited by subfamilies, so using these representatives at
intermediate lengths suffices.

| Bases | Disjoint | One sharing pair |
|---:|---:|---:|
| 2 | 1 | |
| 3 | 2 | |
| 4 | 10 | |
| 5 | 110 | |
| 6 | 186 | |
| 7 | 5 | 39 |

## 3. Exact log equations

For a nonzero matrix entry write its cost as the negative
logarithm of its absolute value. With the unique zero at i,j
and other rows p₀,p₁ and columns q₀,q₁, introduce four strictly
positive variables

    xᵤ = cost(pᵤ,j),        yᵥ = cost(i,qᵥ).

Then

    cost(pᵤ,qᵥ) = x₁₋ᵤ + y₁₋ᵥ.

Indeed the complementary two-by-two minor of this entry has
the same absolute value as the entry and only one nonzero
product. For a sharing matrix the unit entry has cost zero and
the remaining block needs two positive variables, one for each
diagonal. Hence there are 84 or 82 positive variables in all.

Every scalar equation in (1) with just two nonzero terms,
including the right side, requires equal magnitudes. Equating
the costs gives a homogeneous integer linear equation. This
test no longer needs the particular sign assignment from §2.

[logarithms.py](logarithms.py) eliminates columns from last to
first in the resulting system using integer row operations. If
any row, or the difference of two rows, is nonzero with all
nonzero entries of one sign, strict positivity is impossible.
This removes all five disjoint patterns and all but the displayed
one of the 39 with a sharing pair, proving the theorem.

## 4. Ten bases and the missing contacts

By [057d](../type-costs/057d-virtual-contact.md) we need only
consider 28 rays occurring in the ten bases. Both x,y are among
these. Each neighbour of either terminal occurs in just one
base, and each terminal occurs at most twice. Also
d = |x·y| > 0 since a colouring exists.

The excess of 30 incidences over 28 rays gives one ray occurring
three times or two rays occurring twice, called centres. Thus
there is no orthogonal triple assembled across three disjoint
bases, since each of its three rays would have to be shared in
the full system.

Let H denote the graph of sharing pairs of bases, and U the
number of disjoint pairs without contact. In 057d §3 the budget
90 is at most 90−2U, so subtract 52480 U from each of these
upper bounds for the sum in 057d (1). Here e counts terminals
that are centres.

| Shared rays | e | Upper bound before subtraction | Necessary U |
|:---|---:|---:|---:|
| One of multiplicity three | 0 | 9961812 | impossible |
| Two centres in a common base | 0 | 10169122 | ≤ 3 |
| Two centres in separate bases | 0 | 10098042 | ≤ 1 |
| Two centres in separate bases | 1 | 10144935 | ≤ 2 |
| Two centres in separate bases | 2 | 10191828 | ≤ 3 |

In the common-base case the stronger turn inequality of
057d §§4–5 applies directly. There are two centres with one
shared mate each, no extra pair between them, and each private
ray has at most one centre as an extra neighbour. Indeed the
unique common perpendicular of the centres is their third
base member. Both terminals are private. Hence, using the
centre cap 229600 with one shared mate and the same slope 50400,

    10⁷ ≤ 78750 + 24·188500 + 2·431200 + 2·229600
          + 2·50400(45−2−1) − (2·50400−16000)U
        = 10157950 − 84800 U.

The budget removes two sharing pairs and one pair of bases
contacting at the shared mates. Thus U ≤ 1 in this case.

Form the graph F on the ten bases consisting of H together with
the U missing contacts. It has **no vertex cover of size three
or smaller**. Otherwise seven bases outside the cover contradict
the disjoint case of the theorem. This excludes the common-base
case since its two sharing edges have a common endpoint. It also
excludes e = 0 for separate centres. In what follows write A₀,A₁
for the bases through x and B₀,B₁ for those through the other
centre w, taking x to be a centre by symmetry.

## 5. One terminal centre

Here U = 2 and F consists of four independent edges. Indeed two
edges with a common endpoint could be covered by one vertex.
Fix four of the remaining six bases by taking one endpoint of
each missing contact and both isolated vertices.

Add A₀,A₁ and either B₀ or B₁. In each choice the seven-base
theorem applies. Exactly three of the other five bases contact
through x, so x handles the contact either to both B₀,B₁ or to
neither. In the first case x must be perpendicular to w by the
equivalence in §2. This would give x a shared neighbour.

In the second case exactly one of the fixed four bases contacts
A₀ through a mate of x. The displayed pattern forces **this same
mate** to handle the contact to B₀ as well as that to B₁. Hence
this mate is perpendicular to w by §2. Likewise a mate in A₁
is perpendicular to w. These two different mates already have
common perpendicular x, contradicting w ≠ x.

## 6. Both terminals are centres

Now w = y. We first prove at least one of the four pairs Aᵢ,Bⱼ
has no contact. Write h for the common perpendicular of x,y.
If h occurred in an Aᵢ, its other mate a of x would be the
projection direction of y in x⊥. Thus

    |a·y| = √(1−d²) ≥ √8/3 > 31/33.

Selecting a,y meets three bases. By
[027h §2](../zero-arcs/027h-nine-context-cuts.md) they can be
selected together meeting the other seven as well. This would
omit x. Hence h occurs in none of the four bases by symmetry.

All contacts across the four pairs must therefore be between
mates. Take unit directions u,v in x⊥,y⊥ respectively, both
perpendicular to h and oriented to give u·v = d. Using a unit
representative of h, the two mates in each base have the form

    u + aᵢ h,   u − h/aᵢ,       v + bⱼ h,   v − h/bⱼ,

with aᵢ,bⱼ positive, since h is excluded. A contact across i,j
requires bⱼ in {d aᵢ, aᵢ/d}. For distinct a₀,a₁ these two sets
intersect in at most one element, excluding four contacts.

A missing cross contact, say A₀,B₀, meets both sharing edges.
Thus U = 3 by the cover restriction. There is only one missing
cross contact. If two had a common endpoint, use it and a vertex
on the other sharing edge to cover both missing contacts and H.
For two opposite missing contacts use one endpoint of each, one
in each group. Either way at most one more vertex would suffice.

Keep A₀,A₁,B₁ and four of the other six bases outside these groups.
This can be done avoiding all missing contacts by discarding B₀
and a vertex outside the groups from each remaining missing
contact. The theorem forces three bases to contact through x,
each at a different private ray perpendicular to x. None can be a
mate since the three bases are disjoint from A₀,A₁ and all mates
of x are private. Thus x has at least three extra neighbours.
The same reasoning applies to y.

Finally a terminal occurring twice with m ≥ 3 extra neighbours
saves at least **21419** over the affine price 606210+78720m
in 057d §2. For m = 4 use the same endpoint rule there with
cutoffs 0.7005 and 0.6786. The other rows are unchanged.

| m | Upper bound | Saving at least |
|---:|---:|---:|
| 3 | 820951 | 21419 |
| 4 | 854621 | 66469 |
| ≥ 5 | 906815 | 92995 |

The last profile now gives

    10⁷ ≤ 10191828 − 3·52480 − 2·21419 = 9991550,

a contradiction.

## Verification

Run from this directory with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 seven.cpp -o /tmp/ks-seven
    /tmp/ks-seven | python3 -B logarithms.py

The second stage checks the seven-frame patterns and the new
numerical bounds of §§4–6 using [virtual.py](../type-costs/virtual.py).
The underlying angular bounds and their separate checks are as
in 057d.
