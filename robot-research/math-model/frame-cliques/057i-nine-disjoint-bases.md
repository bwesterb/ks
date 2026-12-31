# How many contacts can nine or ten disjoint bases have?

Use disjoint orthonormal bases of real rays in dimension three,
with no orthogonal triple assembled across three bases. Count a
**contact** between two bases if there is a perpendicular pair
across them. Such a pair is unique.

**Theorem, computer-assisted.** Nine bases miss at least **six**
contacts, so have at most 30. Ten miss at least **eight**, so have
at most 37. Eight bases attaining 25 contacts have only one
possible contact pattern up to renumbering bases and slots,

    -0001.12
    0-110020
    01-200.2
    012-2001
    0121-02.
    .0122-11
    01.220-2
    0112.01-

where each row gives the slots used by one base, and dots mean
missing contacts. Even the signs of scalar products are fixed
up to orientations. This statement concerns necessary conditions
only.

The idea is to start from a **complete five**. The graph of
missing contacts on eight bases attaining 25 contacts is a
matching by [057f](057f-almost-all-contacts.md). Keep one endpoint
per edge and both isolated vertices. The five retained bases are
all in contact. The two choices of endpoint on each edge provide
many checks on a candidate extension of this initial five.

## 1. Signs and log equations

We recall the rules from [057e](057e-seven-dense-frames.md) and
057f. For each change of orthonormal frame R(A,B) = AᵀB we need
a sign pattern. A contact gives one zero and 32 possible choices
of signs. A missing contact gives a matrix without zeros and 192
choices. As before, each nontrivial scalar equation in the product

    R(A,B) R(B,C) = R(A,C)

must use both signs when written with right side zero. Check all
three possible middle frames.

Here we check determinant signs even on a triangle with missing
contacts. To justify this addition, let R be orthogonal with no
zeros and S its sign matrix. Any two rows of S agree in some
columns and disagree in others, by orthogonality in R. The code
enumerates the 192 matrices with this property and checks
|det S| = 4 for each. In a row expansion every term is 0 or ±2.
Consequently all nonzero terms have the sign of det S. A nonzero
two-by-two minor of S has two contributions of the same sign,
so its counterpart in R has the same sign. The cofactor of R at
any entry is that entry times det R. Hence det R has the sign of
det S.

For each nonzero matrix entry use its cost, the negative log
of its absolute value. These costs are positive by disjointness.
Use the same four positive variables at a contact as in 057e §3,
or nine at a missing contact. When an entrywise matrix product
equation has just two nonzero terms, their costs must agree.
When one term balances a sum of two or more of the opposite
sign, the single term has strictly smaller cost than each of
the others. These are homogeneous linear constraints.

## 2. Eight bases

[matching.cpp](matching.cpp) constructs the 110 five-base patterns
of 057e §2. For each ordering of the five bases encode its slots
in row order, using labels in order of first appearance within
each row. Store the canonical pattern indexed by this encoding.
The base-three code has twenty digits and the leading digit is
zero, so it fits in a signed 32-bit integer.

Start with each such canonical pattern of five bases numbered
from zero, enumerating the possible signs as in 057f §1. In
particular orient every new frame relative to the first one
so that the first nonzero entry in each column is positive.
Choose the first of the equivalent sign patterns on pair 01.

Append frames 5,6,7. Each newly appended frame d misses a unique
contact to one of the first five. Try the three omitted partners
in increasing order. Any family can be put in this order by
reordering just the three new frames. For the other pairs to d
choose any slot at each end, using only the first unused label
when trying a fresh slot. Check the same triangle and quadrangle
rules as in 057e §2, on cycles having all their contacts.
In particular, the quadrangle test compares the labels from a
middle vertex to two others. They cannot both be missing since
the missing pairs form a matching.

For each new contact also choose a sign pattern as in §1. Orient
the new frame by its first old contacting frame, and test the
triangles with the already assigned pairs. Choose signs for the
omitted pair last using the same tests. This procedure gives all
sign assignments up to ray orientations.

We may assume that the initial five have the least canonical
pattern among the eight choices of endpoints. Each time a new
frame is appended, examine every complete five obtained by
replacing its omitted partner and optionally doing the same for
the previously appended frames. Require every such five to be
in the lookup table with canonical pattern at least the initial
one. In an actual family the initial five can be chosen to
satisfy all these tests.

| Bases | Signed patterns reached |
|---:|---:|
| 5 | 234 |
| 6 | 14289 |
| 7 | 162825 |
| 8 | 176417 |

At eight bases the first stage checks only the log equalities
on 127 variables. Eliminate by the last nonzero column, then
remove earlier pivots from later ones. Discard a pattern if
any resulting row is nonzero and of one weak sign.

To keep the arithmetic elementary the C++ stage caps stored
coefficients at 16383 in absolute value. A cross multiplication
and subtraction then gives at most 2·16383² in absolute value.
If division by the gcd fails to bring the new row under the cap,
drop the incoming equation. If this happens during back
substitution pass the whole pattern to the next stage. These
shortcuts can only retain additional patterns.

The remaining 2282 signed patterns go to [nine.py](nine.py).
Use the linear part of 057f §2 with unbounded integers as in
057f §4. The sole remaining pattern and its sign indices are
recorded in `EIGHT`. The output from C++ uses the 057f indices
for missing contacts by adding 144 to their internal indices.
The two stages can number the variables within a contact
differently since the second recomputes all equations.

## 3. Nine and ten bases

Suppose nine bases miss at most five contacts. At least four
are missing by 057f §4. If there are four, delete an endpoint
of a missing edge. If there are five, delete a vertex of degree
at least two in the missing graph, which exists by degree sum.
In each case just three missing contacts remain, since 057f
excludes fewer on eight bases.

Thus we need only test extending the signed pattern above by a
ninth frame missing one or two of the eight possible new contacts.
Use [extend.py](extend.py) exactly as in 057f §4, with one more
old frame. The shapes and linear constraint counts are small.

| New contacts | Slot patterns | Signed extensions | Variables |
|---:|---:|---:|---:|
| 7 | 10 | 10 | 164 |
| 6 | 83 | 165 | 169 |

No extension survives. Thus nine bases miss at least six contacts.
On ten bases count the missing contacts over all ten deletions of
one base. Each is counted eight times, so at least ⌈60/8⌉ = 8
must be missing. This proves the theorem.

## Verification

Run from this directory with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 matching.cpp -o /tmp/ks-match
    /tmp/ks-match | python3 -B nine.py

The second stage uses the Python integer routines from 057f.
The argument also uses the eight-base bound and matching
condition checked in that note.
