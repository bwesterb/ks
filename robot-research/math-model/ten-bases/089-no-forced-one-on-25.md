# Ten geometric bases allow a prescribed zero through 25 rays

**Theorem, computer-assisted.** On at most 25 distinct real rays
in dimension three with exactly ten geometric bases, any specified
ray can be given zero. Impose one selection in every basis and at
most one on every perpendicular pair.

This raises the lower bound in
[056bq](../base-types/056bq-ten-forcing-one.md) by one. The order
refers just to the union of the bases. Extra uncovered rays can
always be restored with zero. If the prescription is itself
uncovered, one still needs a colouring of the union. For a
nonempty union use the result with a prescription in it.

Two consequences concern a KS family with exactly twelve
geometric bases.

* Suppose a ray u occurs twice with all four mates private
  (occurring once), on at most 30 covered rays. It needs **at
  least two perpendicular neighbours outside its bases**.
  Indeed remove the five rays. Exactly ten bases remain on
  at most 25 covered rays. If there is at most one surviving
  neighbour, give it zero. Restore u at one and its mates at zero.
* In the predecessor construction of
  [056bh §1](../base-types/056bh-cubic-arrows.md) marking
  two bases must leave at least 26 covered rays. So the two
  marked bases together lose at most **three** rays at order 29
  and at most **four** at order 30. Count a shared ray lost
  when both its bases are removed. Each marked basis loses its
  designated source, hence the residual bases are exactly the
  geometric ones. They force the target to one by 056bh.

## 1. Looking from a basis containing the proposed one

Suppose u cannot be given zero on ten geometric bases. Let
N count the rays they cover. A basis through u is a wing. All
other bases are called rows. Write W for the number of wings
and R = 10−W. By [056bp5](../base-types/056bp5-two-wings-at-most.md)
we have W = 1 or 2. Every ray perpendicular to u is private,
since a repeated ray can be prescribed at one on the at most
eight bases missing it by
[027c](../zero-arcs/027c-nine-required.md).

For W = 1 deleting the wing loses three private rays. If either
mate of u could be prescribed at one on the nine remaining
bases, we could restore the wing with u zero. So
[056bz](../base-types/056bz-nine-on-twenty-two.md) gives
N ≥ 23+3. For W = 2 use N ≥ 25 from 056bq. The upper bound
from repeated occurrences of u is N ≤ 31−W. **Only W = 2
and N = 25 needs checking here.** We give the construction
throughout these ranges, as it also gives small lists of forms
at larger orders.

Choose a wing F = (x,y,u) as the coordinate axes in that order.
Let Hᵢ be the plane normal to axis i. A non-axis ray in such a
plane is called a normal and any remaining ray an interior.
A row contains either three interiors or one normal and two
interiors. Indeed normals in distinct planes cannot be perpendicular,
and a pair in the same plane would give a basis on the axis.
The only possible pair is in H₃ in a second wing, and both
members are private.

Count **occurrences** of row normals in the three planes by
a,b,c. Of the R rows, t = R−c contain neither u nor any
neighbour of u. We use these constraints.

1. Choose F maximising a+b, with a ≤ b. For two wings,
   [056bp6 §1](../base-types/056bp6-two-wing-budgets.md)
   gives 1 ≤ a,b ≤ 5 and at least seven slots across the
   two wings, hence a+b ≥ 4. For one wing each mate must
   have at least two **distinct** neighbours in the rows.
   With just one we could give that neighbour zero on nine
   bases by [057c](../type-costs/057c-one-and-two-terminal-table.md)
   and select the mate. The upper bound a,b ≤ 6 follows by
   prescribing the mate at one and applying
   [056am](../base-types/056am-two-full-triples.md).
2. By [056bp11](../base-types/056bp11-six-untouched-at-a-forced-one.md)
   we have t ≥ 6, and every interior occurs at most t−4 times.
   By [056bp10](../base-types/056bp10-no-threefold-horizontal.md)
   normals in H₁,H₂ occur at most twice. For this omit F
   and prescribe the corresponding mate at one. As before
   this has to fail, and the nine remaining bases are exactly
   the geometric bases on their union.
3. Orient interiors and normals outside H₃ towards u. The
   a+b slots in H₁,H₂ project onto the four directed positions
   ±y, ±x. Write w₀,…,w₃ for their counts in cyclic order.
   With two wings at least three positions are used by
   [056bp17](../base-types/056bp17-every-mate.md).
   In both cases [051l (2)](../connectivity/051l-quadrant-switches.md)
   gives

       Σ |wᵢ − wᵢ₊₁| ≤ 2(t−4).

   Indeed these are exactly the occurrences in the t untouched
   rows belonging to the paired group x,y. No row normal in
   H₁,H₂ occurs in a row meeting H₃.

## 2. Generating forms

Use the projective octants 0 for equal signs, i for the
exceptional sign at i. The word of a row lists its interior
octants. They are distinct in that row. For a side with
normal in Hᵢ the word is {0,i} or its complement, since the
two interiors project onto the same line in Hᵢ. The normal's
two nonzero coordinates have opposite signs in the former case
and equal signs in the latter. These signs also specify the
directed positions counted above for H₁,H₂.

For each octant C and i = 1,2 some three-letter word or some
side in Hᵢ must omit C. Otherwise select all interiors of C
and all normals in its closure. This independent set hits
every row and also the second wing if present. A side whose
word omits C is hit at its normal. Drop selected neighbours
of axis i and add that axis. No row loses its selection and
both wings are hit with u zero. This is the repair of
[087 §2](../path-frames/087-five-basis-path.md).

Choose all the words and identify repeated normals, requiring
equal words for such repetitions. Use the four changes of
axis signs modulo simultaneous reversal, the exchange of x,y
and permutations of rows as in
[085e](../three-poles/085e-two-different-failures.md).
The two mates in a second wing are interchangeable and can
be named by their signs. Retain all maps taking a record of
words and repeated normals to its least image. Composing with
the inverse of the first gives the symmetries of that record.

Let δ be the excess of occurrences of row normals over their
distinct number. Complete the identifications on interiors by
choosing disjoint blocks of slots, each in a single octant, with

    Σ (block size − 1) = 31−W−N−δ ≤ 4.

Here a block represents one repeated interior, and singleton
slots are implicit. Two sides in the same plane cannot share
an interior. With distinct normals it would have to be the
axis, and with the same normal it would repeat the basis.

Join rows already intersecting, initially at repeated normals.
A new block cannot join two rows already at distance at most
three. A shortest old path has distinct joining rays since
all occurrences of each have already been joined to one another.
The new ray would then give two shared slots, a triangle on
three distinct joining rays forcing equal bases, or a square
of perpendicularities. Insert all joins of a block together.
Order blocks by increasing row mask, then octant. Discard a
prefix if a symmetry gives a smaller sorted prefix. Adding
larger blocks cannot reverse this comparison since the first
entries of the sorted image can only decrease.

Insert all basis pairs and the incidences of normals with
axes. Reject an additional triangle or any square. There are
**423** initial records at W = 2 and **754,165** resulting
forms at N = 25.

## 3. Searching perpendicular pairs

The check is a covering problem as in
[056av §3](../base-types/056av-ordinary-interiors.md).
For every independent transversal of the initial graph
avoiding u, some pair of its members must be perpendicular.
List these possible pairs as a clause. A missing pair is
between interiors of different octants or between an interior
and a normal with compatible projection signs. The following
further requirements are included as clauses.

* Each mate in the second wing needs a neighbour among the
  rows by 056bp6.
* Each occurrence in a row needs a perpendicular in a disjoint
  row by [056bp7 §1](../base-types/056bp7-the-other-repeated-rays.md).
  The same requirement for W = 1 follows from the next test by
  choosing a mate nonorthogonal to that occurrence.
* Prescribe x or y at one on the nine bases other than F.
  Every occurrence nonorthogonal to the prescribed ray needs
  a perpendicular also nonorthogonal to it, occurring in a
  disjoint basis among the nine. Otherwise use the discard of
  [056ac §1](../base-types/056ac-directed-contacts.md) and 027c.

Branch on a still unfulfilled clause, trying each pair in
turn and forbidding the previous options. Discard a pair if
it closes a square or a new triangle. Test the signed log
ratio constraints of
[047d](../interior/047d-orders-of-signed-log-ratios.md)
on interiors, including equality of projected lines at a
normal and perpendicularity of projections at two paired
normals. The checker uses the same header enlarged to 24
interiors, 80 edges and 64-bit masks.

At either second-wing mate count occurrences of its interior
neighbours. Use the same bounds of five individually and
a+b jointly as for the choice of F, and forbid a threefold
neighbour by 056bp10. At an unpaired normal in H₃ the total
number of occurrences of its neighbours among the t untouched
rows is at most t−4 by 051l. These tests are necessary even
for a partial list of pairs.

Clauses containing a retained clause can be dropped. Precompute
incompatible pairs of options by inserting one and testing
the other. An option incompatible with every member of an
unfulfilled clause can be removed. The bit sets in the search
only accelerate these rules. In particular a branch with no
remaining clauses would be reported for further study.

## 4. Reproduction

Use Python 3 and a C++20 compiler, with assertions enabled.
Run [wings.py](wings.py) from this directory. It builds
[wing_forms.cpp](wing_forms.cpp) and
[wing_search.cpp](wing_search.cpp) in a temporary directory.
Add `--emit` to output just the forms.

    python3 -B wings.py 2 25

    words 423 total 754165
    records 754165 nodes 50235612 rows 559449338 leaves 0

Here the program counts retained clauses as rows. This run took
about seven CPU minutes including generation. No branch remains,
which proves the theorem.
