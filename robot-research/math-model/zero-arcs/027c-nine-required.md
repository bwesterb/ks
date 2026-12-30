# Eight required bases cannot force a real ray to zero

**Theorem, computer-assisted.** For any finite family of real rays
in dimension three, any specified ray v can be assigned 1 consistently
with all perpendicular pairs and at most eight required orthogonal
triples. Other geometric triples need not be required. Equivalently
any eight orthogonal contexts spanning v admit an independent
transversal.

**Corollary.** In an uncolourable family with T required bases, each
ray belongs to **at most T−9** of them. In particular every family
with eleven required bases is flat if it is uncolourable. The
corollary follows by dropping the bases through the prescribed ray,
then putting v back as a 1. This improves the real bound of
[025b](../cap-cover/025b-seven-cannot-cover.md) and
[027](../seven-bases/027-eight-contexts.md).

The new step after [027b](027b-eight-contexts.md) is a small sign
test. It rules out the contact densities left by angular averaging,
independently of any colouring search. For the whole proof run
the following with standard Python and assertions enabled.

    python3 -B check.py
    python3 -B signs.py

## The four contact patterns

Use the active contexts of 027b. If v cannot be 1 then these eight
contexts are pairwise disjoint as sets of active rays. They consist
of b pairs spanning v and 8−b full triples. A contact is a unique
orthogonal pair across two of the contexts. Two pair contexts sharing
a horizontal completion are on the same plane. In that case any
cross orthogonality would identify two active rays, so no contact
is possible. Thus even among such pairs a missing contact means
there are no zero inner products across the contexts.

The table gives four smaller configurations to exclude. Number the
pair contexts from 0. Every two contexts in a row must have a contact
except for exactly the listed omissions.

| Row | Pair contexts | Full triples | Missing contacts |
|---|---:|---:|---|
| A | 3 | 4 | None |
| B | 3 | 5 | 01 |
| C | 4 | 3 | 01 |
| D | 4 | 4 | 01, 23 |

* For b = 3 at most one contact is missing. A missing contact between
  pairs gives B. Otherwise discard one full triple, using an endpoint
  of the missing contact if necessary, to get A.
* For b = 4 at most two contacts are missing, at least one between
  pairs. If just one is between pairs, discard a full triple to get
  C. If two are between pairs and have a common endpoint, discard
  that pair to get A. Otherwise we have D.

## Signs of inner products

Use unit representatives of all active rays with positive scalar
product with v. For two distinct contexts A,B form the matrix M(AB)
of signs of the inner products between their ordered rays. A contact
gives exactly one zero entry. The entries are subject to the following
necessary conditions.

1. Every row and column has a plus. Indeed v is a **positive** linear
   combination of each context, by orthogonal expansion.
2. If the columns form a full triple, the coordinatewise products of
   any two rows must have both signs, and conversely for full rows.
   Those two vectors are orthogonal and their products sum to zero.
   At most one entry of the matrix is zero.
3. For two pair contexts at most one entry can be nonpositive.
   To see this, choose a unit vector u perpendicular to v in the
   plane of one pair. Its two unit representatives have the form

       cos α v + sin α u,     sin α v − cos α u

   for 0 < α < π/2. Write the other pair similarly with β and w.
   Swap its order if necessary so that t = u·w ≥ 0. The diagonal
   products are then strictly positive. Both off-diagonal products
   being nonpositive would imply

       t ≥ tan β / tan α,     t ≥ tan α / tan β.

   Hence t = 1 and α = β, contrary to disjointness. This proves
   the order-independent condition.
4. For three distinct contexts A,B,C with B full, each entry of the
   real product of the two inner-product matrices AB and BC gives
   the corresponding AC entry. Thus for each i,j the following
   list is either all zero or contains both signs.

       −M(AC)ᵢⱼ,      M(AB)ᵢₖ M(BC)ₖⱼ  for k = 0,1,2.

   Test every full middle context. The three checks of a triangle
   use transposition to reverse the order of two contexts.

We also reject any four-cycle in the graph of known orthogonalities
on the active rays. Two distinct rays have only one common
perpendicular. The labels of active rays are all distinct by 027b.

## Finite proof

The [checker](signs.py) builds the candidate matrices directly.
The numbers of matrices after conditions 1–3 are

| Shape | Zeros | Matrices |
|---|---:|---:|
| 2 by 2 | 1 | 4 |
| 2 by 2 | 0 | 5 |
| 2 by 3 | 1 | 24 |
| 3 by 3 | 1 | 126 |

Start with the orthogonal edges inside all contexts. Whenever a
zero entry adds an edge x,y, reject if a length-three path already
joins x and y. This enforces the four-cycle test.

First try all matrices between pair contexts. In each pair, the
first incident contact between pairs can use slot 0 by permuting
the two labels. This constraint does not apply to noncontacts,
which can have a negative entry in either row or column.

For a new full triple F, its profile is the list of matrices M(PF)
for the pair contexts P. Generate all profiles, checking every
triangle of two pairs and F and the four-cycle test. The first
distinct slots touched in F can be named 0,1,2 in order of first
occurrence. This uses only the internal permutation of F. For two
profiles record all possible matrices between their full triples
that pass every triangle with one pair. Equal profiles are allowed.

Add full triples one by one, trying profiles in nondecreasing list
order. We may do this since the full triples are interchangeable.
For each earlier full triple choose the matrix from its recorded
list, checking the remaining triangles with two earlier full triples.
Check four-cycles on every insertion. These conditions follow from
every real placement. In particular no independent choice of signs
at different occurrences of a ray is assumed.

The columns count surviving assignments after the pair matrices
alone and after each successive full triple. Blanks are unneeded.

| Row | Pairs alone | +1 | +2 | +3 | +4 | +5 |
|---|---:|---:|---:|---:|---:|---:|
| A | 5 | 76 | 153 | 56 | 0 | |
| B | 10 | 452 | 3332 | 2590 | 38 | 0 |
| C | 115 | 542 | 44 | 0 | | |
| D | 375 | 8098 | 5588 | 16 | 0 | |

Each row is impossible, proving the theorem with 027b. An exploratory
C++ implementation gave the same counts as the Python checker.
The proof is pending independent review and formalisation. It gives
a necessary bound on base multiplicities and leaves the general
minimum number of real rays open.
