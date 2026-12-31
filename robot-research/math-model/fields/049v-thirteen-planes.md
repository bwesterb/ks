# Classification through order 31 on thirteen projective lines

**Theorem, computer-assisted.** Suppose a family X of at most
31 distinct real rays admits a common orthonormal coordinate
frame in which the sorted absolute coordinates \(a\le b\le c\)
of each ray satisfy at least one of

\[
      a=0,\qquad a=b,\qquad b=c,\qquad a+b=c .
\]

With all perpendicularities and all geometric bases imposed,
X is uncolourable **if and only if** it is one of the six
signed coordinate images of the [Conway–Kochen set](../../experiments/local-minimality/ck31.txt)
in that frame.

The hypothesis allows arbitrary real ratios. It is equivalent to
containment in

\[
 \Sigma=\bigcup_{p\in Y}\mathbb P(p^\perp),
\]

where Y consists of the thirteen Yu–Oh poles, the nonzero
triples in {−1,0,1}³ up to sign. Indeed the three kinds of pole
give a zero coordinate, two equal absolute coordinates, or a
signed sum zero. **None of the poles are assumed present.**

In particular any other candidate of order at most 31 must,
in every orthonormal coordinate frame, have a ray with three
different nonzero absolute coordinates and no signed sum zero.
This includes the height bound that a different integer family
needs a coordinate of absolute value at least four in primitive
representatives. The only three distinct positive integers of
size at most three are 1,2,3.

## 1. Starting with the present poles

Let P consist of the poles actually present in X. Throughout,
the support of an outsider means its neighbours in the full Y.
If P is Y, [049s](049s-dominating-yu-oh.md) gives the result.
Otherwise we prove colourability, with the extra condition that
if all four body diagonals are present we select one.

Use [049t](049t-invariant-quadrants.md) for all its certified
cases. The remaining cases are specified by P up to signed
coordinate permutations and the subset of the twelve possible
outside bases F present. The list F follows by a binary
quadratic equation in [049s §1](049s-dominating-yu-oh.md#1-three-kinds-of-outside-requirement).
The twelve bases are disjoint. Initially put all slots in the
present outside bases into a known set K, counting outsiders
only. Remove any outsider in no basis. It can always be restored
at zero and does not change P.

For every known set K put

\[
      b=31-|P|-|K|,\qquad m=\lfloor b/2\rfloor .
\]

Each unmet requirement beyond perpendicularities is either a
singleton completing two known rays, at least one a pole of P,
or a whole pair at a pole of P. A pair consists of two
perpendicular outsiders both perpendicular to its pole.
They have exactly that one support in Y. The singletons and
pair endpoints are all distinct. There are at most m whole
pairs. The table of 049t shows \(m\le11\) from the start in
every remaining case, and \(m=11\) requires eight or nine poles.

## 2. Choosing colourings of the known part

Use colourings of \(P\cup K\), selecting a body diagonal
whenever all four are present. A pair is active if its pole
is unselected. The active poles always omit at least one body
diagonal of Y.

We need one such colouring with at most six active whole pairs,
or seven if an additional condition holds. The positions
and poles of those pairs are still unknown. The following
covering argument handles this problem without guessing them.

* If \(m\le6\), take any admissible colouring of \(P\cup K\).
* Otherwise take h admissible colourings whose selections
  jointly cover P. If there are actually j whole pairs, at
  least one of the h colourings selects at least
  \(\lceil j/h\rceil\) of their poles, counting repetitions.
  It therefore leaves at most \(m-\lceil m/h\rceil\) active,
  since this expression is nondecreasing in m.
* At \(m=11\) discard any colouring for which the unselected
  poles contain one of the 103 pole sets of
  [049u](049u-seven-matched-pairs.md) before seeking the cover.

The required upper limits on h are

| m | 7 | 8 | 9 | 10 | 11 |
|---:|---:|---:|---:|---:|---:|
| Upper limit on h | 13 | 7 | 4 | 3 | 3 |
| Active pairs allowed | 6 | 6 | 6 | 6 | 7 |

For \(m=7\) any cover of P suffices. For \(m=11\) the extra
condition guarantees that even seven remaining active pairs
admit an independent transversal if both slots in each are
available. Indeed their endpoint graph is triangle-free because
**all** outside bases are in K. Apply 049u. With six or fewer
the unrestricted [049r](049r-six-independent-pairs.md) applies.

Existence of the colourings and the cover at every reached
node is a verified part of the computation. It is enough to
keep one extension for each valid selection in P. A selection
contained in another already extended selection can be omitted
in finding the cover, since the larger one only decreases
the set of active poles.

## 3. Generating new positions

For each of the h colourings try all failure options of
[049s §3](049s-dominating-yu-oh.md#3-generating-new-positions).
Their union must contain an option present in X if X lacks
the desired colouring. Indeed at least one of these h colourings
meets the applicable bound on active pairs.

In detail, use the selected outsiders of K as mandatory
sources, and as optional sources the positions completing
two unselected known perpendicular rays, at least one a pole
of P. A present optional source is forced. No selected pole
can block an active pair, since each endpoint has only the
unselected pole as support. If a selection u blocks one
slot x of an active pair with pole p, take the other slot v.
Up to scale

\[
       x=p\times u,\qquad v=p\times x .
\]

If the process ends with no conflict, the remaining pairs have
both slots free. The independent transversal from §2 completes
the colouring. Otherwise, by the path reversal argument of
[049m §3](049m-dominating-nineteen.md#3-pairs-with-unknown-positions),
there is a path of such steps from a source to a conflict with
a source or an earlier step. It uses distinct whole pairs and
has length at most the last row of the table, or at most six
when \(m\le6\). A direct conflict between two sources uses no
pair. The option contains both slots of each used pair and any
optional sources at its ends.

Add one option to K and repeat. Every option adds at least one
new position, since mandatory sources are independent. All
positions of an option must be outside Y, including its missing
poles, and outside K. All are in \(\mathbb Q(\sqrt5)\) since
the initial K is there and subsequent positions use only cross
products. No restriction on the field of the unknown pairs is
used. Any branch with more outside bases than initially chosen
is discarded. Thus a genuine counterexample always has a
continuing branch until the position budget is exhausted or
the colouring and cover checks fail. Neither can occur on a
counterexample branch if all the stated checks succeed.

## 4. Verification

In this directory run with assertions enabled and a C++20
compiler. The first three inputs are generated by 049s, 049u
and 049t respectively. For the case P = Y use 049s directly.

```sh
work=$(mktemp -d)
python3 -B yu_completion.py > "$work/positions"
python3 -B yu_seven.py > "$work/seven"
python3 -B yu_quadrants.py --masks > "$work/quadrants"
g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
    -fno-sanitize-recover=all yu_planes.cpp -o "$work/planes"
cat "$work/positions" "$work/seven" "$work/quadrants" | "$work/planes"
```

The [checker](yu_planes.cpp) reserves the first thirteen labels
for Y, masking out missing poles. It tests independent selections
of P meeting its bases. In finding one extension of such a
selection to K, it always branches on an unmet basis. Every
member of K is in a known basis. Sets of at most nine outsiders
already visited for the same P and initial F choice can be skipped.

The counts below refer to pole sets up to signed coordinate
permutations. Initial sets exclude those certified by 049t
and those over budget. The last column counts nodes which pass
the check that no new outside basis has appeared.

| Poles | Representatives | Initial sets | Nodes | Requiring coverage |
|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 | 0 |
| 1 | 3 | 0 | 0 | 0 |
| 2 | 9 | 0 | 0 | 0 |
| 3 | 25 | 0 | 0 | 0 |
| 4 | 51 | 235 | 3,689 | 3,689 |
| 5 | 81 | 1,201 | 19,432 | 19,432 |
| 6 | 106 | 11,565 | 77,648 | 77,648 |
| 7 | 106 | 43,990 | 238,463 | 238,463 |
| 8 | 81 | 74,127 | 455,628 | 455,623 |
| 9 | 51 | 101,286 | 618,272 | 618,091 |
| 10 | 25 | 74,970 | 669,281 | 668,983 |
| 11 | 9 | 22,590 | 583,814 | 583,682 |
| 12 | 3 | 7,530 | 236,998 | 236,975 |
| Total | 551 | 337,494 | 2,903,225 | 2,902,586 |

The cover search in fact never needs more than three colourings.
For m from 7 to 11 it handles 7,216, 2,729, 667, 133 and 23 nodes,
respectively. There are no failed colouring or cover checks and no
remaining counterexample. The final C++ pass took about two CPU
minutes. This proves the theorem.
