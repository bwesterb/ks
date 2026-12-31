# Which frame tests must survive

Use the binary code of [082b](082b-the-code-of-unselected-rays.md).
Keep **all basis parity equations** throughout. Only the tests
that a symbol must be nonzero will be dropped. A set of sites
I suffices if no word of C is nonzero everywhere on I. It is
irredundant if deleting any site from I destroys this property.

## 1. A smaller list of tests

**Theorem, by hand.** In a KS family one can omit simultaneously
the tests at all bases containing at least two private rays.
In a ray-critical family, **every** sufficient I contains an
extra pair at every private ray. In particular any private
ray with only one extra neighbour identifies an indispensable
test.

For the omission, if a word passes all the other tests, the
only failures are bases with all three rays selected. On each,
keep the shared ray selected if there is one, otherwise keep
any one ray selected. Deselect the other two private rays.
No other basis is affected and only prohibitions are relaxed.
This gives a colouring, a contradiction.

For the second assertion delete the private ray x and colour
the rest. Its basis must be missed or x could be restored at
zero. Restore x selected. This respects every parity equation
and every nonzero test except for some of the extra pairs
at x. Thus any sufficient list contains one of those pairs.
The first assertion alone does not say that the omitted tests
cannot occur in other irredundant lists.

## 2. A rank test on every sublist

Choose an irredundant I. For J ⊆ I put

    Δ(J) = dim V_I − dim V_{I minus J}.

This counts the independent bits one can vary on J while
leaving every symbol outside J fixed, among the sites of I.

**Theorem.** For every nonempty J ⊆ I,

    Δ(J) ≤ |J|−1.                                                (1)

Here is a self-contained argument using
[Rado's independent transversal theorem](https://doi.org/10.1093/qmath/os-13.1.83).
Choose a smallest violating J. In the quotient by V_{I minus J}
the sum of the spaces for F in K ⊆ J has dimension

    Δ(J) − Δ(J minus K) ≥ |K|.

One can therefore choose independent representatives, one
per site of J, from the images of their three labels. To see
this, more generally take a list of finite sets of vectors
satisfying the same dimension inequalities for their spans.
If a proper nonempty sublist is tight, solve it by induction,
then solve the rest modulo its span. Subtracting the tight
equality gives the required dimension inequalities in the
quotient. If none is tight, choose any nonzero vector of
the first set and solve the rest modulo that vector. A proper
sublist can afford the loss of one dimension. The one-set
case is immediate.

By irredundancy there is a word passing all tests of I minus J.
Keep its evaluations on V_{I minus J} and prescribe value one
on each chosen label. Independence in the quotient allows
this linear functional to extend to the full dual of C, so
it comes from a word of C. This passes every test in I,
a contradiction.

In particular when J is a singleton **both bits at that
site can already be read from the other sites** by linear
combinations. Another form of (1) uses the binary code L
restricted to I, of dimension l = dim V_I. For any positive
r ≤ l, every r-dimensional subcode has support at least r+1.
Indeed its support J has Δ(J) ≥ r. A further consequence is

    |I| ≥ l+1.

This last global estimate is weak for the full system. The
restriction to every sublist lets one apply it before all
contact choices have been made.

## 3. Twelve bases on 29 or 30 covered rays

Such a KS family is ray-critical, by [056x](../base-types/056x-twelve-through-thirty.md),
and flat by [056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
Let H be the graph on its bases, let h count vertices of H
of degree at least two, and let c denote the dimension of
the cycle space of H. Here c ≤ 1. Distinct cycles would
have a union containing either two edge-disjoint cycles or
three internally disjoint paths joining the same ends.
These require at least ten or eight edges respectively, by
girth five. H has only 36−n edges.

Take just the extra pairs and the h bases as in §1, then
reduce further to any irredundant I. Its labels span at least
n−12−c dimensions. Indeed a word vanishing on I must vanish
on every private ray by §1. The remaining possibilities lie
in the cycle space of H by [082b §4](082b-the-code-of-unselected-rays.md).
If some site of I uses an edge of the sole cycle, the span
is all n−12 dimensions. Thus

    |I| ≥ n−11−c,       number of extra sites in I ≥ n−11−c−h.

On both [flat12 lines 33 and 41](../flat-data/flat12.txt#L33)
we have c = 0. The counts h are three and four respectively.
Thus **at least fifteen extra pairs on line 33 and fourteen
on line 41** must survive even in this weaker test in which
many zero symbols are allowed. The actual number of extra
pairs is at least 28 by [066h](../flat-cycles/066h-seven-patterns.md).
These are two different counts.

More generally if K is the multigraph with ground vertex in
082b and X_A the real rays seen by a set A of sites, then
(1) takes the form

    cycle dimension of K−X_{I minus J}
        − cycle dimension of K−X_I  ≤ |J|−1.

Both edge deletions here preserve all vertices. This follows
by counting words supported on the unseen rays. It also
shows exactly when the test can detect that some sites are
dispensable without any search over assignments.
