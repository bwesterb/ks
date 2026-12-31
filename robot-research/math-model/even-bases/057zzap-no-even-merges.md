# Through 31 rays, every even sublist uses each covered ray twice

**Theorem, computer-assisted.** Let distinct real rays in
dimension three be given, at most 31 in total. In any nonempty
family of distinct orthogonal triples with all multiplicities
even, every used ray occurs **exactly twice**. The family has
18 or 20 triples covering 27 or 30 rays respectively. There
is at most one nonempty even subfamily. In particular the
binary incidence row rank deficiency is at most one.

Here multiplicities refer only to the even subfamily.
Additional perpendicular pairs and geometric bases are
allowed without restriction.

## 1. Possible high rays

Use the notation of [057zzam §1](057zzam-minimum-even-bases.md).
Write n for covered rays and t for triples. Each multiplicity
is two or four, with q fourfold or high rays. For a high ray
x let h count high mates of x. The same counts give

    3t = 2n + 2q,        n ≥ 17t/14,       n ≥ 25+4h,
    t ≥ 20+4h.

Thus t is even and at most 24. If h = 1, equality in
the last bound is compulsory. As in 057zzam the eight
mates and their twenty further pair endpoints exhaust
the rays besides x, and every endpoint is ordinary.
Indeed any other ray would be perpendicular to x and
could not enter a basis. This gives n = 29, q = 2,
inconsistent with t = 24. Hence high rays never share
a basis.

By 057zzam it suffices to consider n = 30 or 31, so if
q > 0 then t = 22 or 24. We have

    4q ≤ t,       8q ≤ n−q + binom(q,2).

For t = 24 the possibilities q = 5,6 both violate the
second bound. For t = 22 only (n,q) = (31,2),(30,3)
remain.

## 2. Generate cliques directly

The [checker](even_high.cpp) works with the graph on the
22 bases joining two bases if they meet. Each high ray
gives a clique of four vertices and these cliques are
vertex-disjoint by §1. Every other ray gives one edge.
The cliques determine their rays uniquely as the only
triangles lie inside them. Indeed a triangle with three
different shared rays would force coincident bases.

Start with these disjoint four-cliques and isolated
vertices. Vertices in cliques need two new edges each
to reach degree five. Others need three to reach degree
three. Complete the first deficient vertex in every way,
adding edges only between vertices of current distance at
least four.

For this distance test, a new twofold ray cannot join
bases sharing a ray already, nor can the edge close a
triangle. If it closes a shortest path of length three,
the three old intersection rays on that path are distinct.
Repeated rays would give a shortcut in a four-clique,
since each such clique was installed in full at the start.
This would give a square of rays, impossible by uniqueness
of the common normal. Thus the restriction is necessary.
Using [051k](../connectivity/051k-degree-four.md) to
discard repeated graphs is sound throughout since the
four-cliques remain recognizable.

Read off the ray graph by taking one ray per four-clique
and per edge outside the cliques, and joining rays whose
basis sets intersect. In particular this generation makes
no choice of a splitting of a high ray into two twofold
rays. Every way it could occur in four bases is covered.

## 3. Elimination

Apply the sign and magnitude checks of
[057zzaj](../path-signs/057zzaj-signs-and-rank.md) directly.
All surviving parity systems have at most one residual
sign bit. The columns count first reasons for exclusion.

| n | q | Graphs | Parity | Edge signs | Full rank mod 5 | Integer lift | Remain |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 30 | 3 | 8,205 | 8,203 | 0 | 2 | 0 | 0 |
| 31 | 2 | 92,008 | 91,981 | 4 | 20 | 3 | 0 |

This excludes all high rays. With each ray used twice,
3t = 2n. The lower bound in 057zzam leaves precisely
the two claimed sizes.

## 4. At most one binary relation

Suppose there were two different nonempty even families.
Their symmetric difference is a third nonempty even
family. In their union every basis is counted twice
among the three families. Thus the union has at least
27 bases.

If one family has size 18, then 057zzam and
[057zzan](057zzan-moving-twenty-seven.md) give the old
27 rays with no extra orthogonal pairs. Every further
basis uses a pair of the at most four outside rays.
Even counting one for every pair gives at most 24
bases, impossible.

Thus all three families have size 20, and the union has
30 bases covering 30 or 31 rays. Every ray in the union
has multiplicity two or three. Indeed each of the three
families uses it zero or twice, with every occurrence
counted twice across the families. The 90 occurrences imply that
at most three rays can have multiplicity two. There is
a threefold ray x with all six mates threefold, since
each twofold ray has only four mates.

At these six mates take the twelve further pairs of rays
as in 057zzam §1. Their 24 endpoints are distinct. Sum
(x·z)² over all 30 bases of the union. The ray x contributes
three and the pairs would contribute 36 if every endpoint
were counted three times. At most three endpoints lose a
copy, each with squared dot product at most one. Hence

    30 ≥ 3 + 36 − 3 = 36,

a contradiction.

## Reproduction

From this directory use C++20 with assertions enabled.
The renamed old entry point may give a warning.

    g++ -std=c++20 -O3 even_high.cpp -o /tmp/even-high
    g++ -std=c++20 -O3 ../path-signs/sign_rank.cpp -o /tmp/even-rank
    /tmp/even-high | /tmp/even-rank

The generator visits 818,489 and 314,152 nodes respectively
for q = 2,3. There is no graph on standard output after
the second step.
