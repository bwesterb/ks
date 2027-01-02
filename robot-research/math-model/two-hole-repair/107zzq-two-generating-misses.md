# Two different generating misses at every basis count

Let X be ray-critical and uncolourable on N ≤ 30 distinct real
rays in dimension three. Require every perpendicular pair and
all T geometric bases. A basis is missable if an independent
selection meets every other basis. Call a basis exceptional
when all three rays are private and each has degree three.

**Theorem, partly computer-assisted.** There are **at least two
different missable bases that are not exceptional**, with no
bound on T. Consequently there are independent selections with
different single misses, each generating all of X by common
perpendiculars and determining its entire squared-cosine field.
For generation and the field use
[107zzk](107zzk-generation-at-any-base-count.md) and
[107r](107r-the-field-of-any-generating-choice.md).

These need not be caps. The proof uses just deletion colourings,
a binary rank theorem and pair counts until one case at twenty
bases. It does not require the classification of exceptional
bases from [107zzl](107zzl-two-exceptional-bases.md) onwards.

## 1. Two kinds of rays certify misses

All rays are covered, since otherwise a ray could be restored
at zero. Every private ray has degree at least three, since
a ray with just its two mates could be restored to complete its
basis. Let r count basis occurrences and d count neighbours.

* A private ray certifies that its basis is missable. Delete it
  and use criticality.
* A ray with r = 2 and d = 4 certifies that **one of its two
  bases is missable**. In any colouring after deletion, hitting
  both is impossible. Hitting neither is impossible too, since
  all its neighbours would be zero and we could restore it at one.

Delete all e exceptional bases with their 3e rays. Let Y be the
remaining n = N−3e rays with k = T−e bases. Multiplicities on Y
are unchanged. Write g for the number of nonexceptional missable
bases of X. Let P count private rays in Y, A count rays in Y
with r = 2 and d = 4 **in X**, and h = Σ max(0,r−2) on Y.
We have

    P = 2n−3k+h,             P+A ≤ 3g.

On every ray of Y except these P+A, d ≥ r+3. On the exceptions
d ≥ r+2. There are at most 3e edges from Y to the deleted rays.
Hence with M(n) an upper bound on perpendicular pairs,

    3g ≥ P+A ≥ 3(n+k) − 2M(n) − 3e.                            (1)

There is a second bound from
[057zzbh](../even-bases/057zzbh-two-columns-through-thirty-one.md).
In any nonempty sublist of bases of X at least three rays have
odd multiplicity. Delete the g missable bases from the k, leaving
at most h odd rays of original multiplicity at least three and
at most 3g−P odd ordinary rays. All P private slots were used
by the deletions. Thus

    g = k    or    3g ≥ 2n−3k+3.                               (2)

In particular either every basis is missable or there are at
least 1+ceil(2N/3)−T **different** misses including exceptional
ones. For thirteen bases on 29 or 30 rays this gives eight.
By the bound e ≤ 3 in 107zzl at least five then generate.

## 2. At most one nonexceptional miss

Suppose g ≤ 1. There are at least twelve bases by
[056x](../base-types/056x-twelve-through-thirty.md), and e ≤ 10
since exceptional bases are disjoint. Thus k ≥ 2. By (2) we
need 3k ≥ 2n, and of course 3k ≤ M(n). This requires n ≥ 18.
Use [104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
through order eighteen, [104g](../projective-incidences/104g-perpendicular-pairs-through-twenty-three.md)
through 23 and [104d](../projective-incidences/104d-seventy-five-on-thirty.md)
with [107zh](107zh-averaging-in-layers.md) thereafter.

For each n take the least k and greatest e in (1). Each unit
increase in k or decrease in e adds three to the last row.

| n | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| M | 36 | 39 | 42 | 45 | 48 | 51 | 55 | 59 | 62 | 65 | 68 | 72 | 75 |
| k | 12 | 13 | 14 | 14 | 15 | 16 | 16 | 17 | 18 | 18 | 19 | 20 | 20 |
| e | 4 | 3 | 3 | 3 | 2 | 2 | 2 | 1 | 1 | 1 | 0 | 0 | 0 |
| (1) | 6 | 9 | 9 | 6 | 9 | 9 | 4 | 5 | 5 | 2 | 5 | 3 | 0 |

For n = 29, k = 20 and n = 30, k = 21 there is equality
throughout (1), with e = 0. The unique missable basis F uses
all P+A = 3 rays, each of degree at most four by equality.
But m = M(n) and deleting F leaves m−Σ_F d+3 ≥ m−9 edges,
one too many on n−3 rays in either case.

The remaining cases are (n,k,e) = (27,18,1) and (30,20,0).
In both, 2n = 3k and P = h. Parity on all k bases gives
P+h ≥ 3. Thus there are at least two private rays and g = 1.
Their basis F has multiplicity sum R ≤ 4. Indeed if three
are private then R = 3. If two are private then h = 2, and
the third must be ordinary for three odd rays to remain
after deleting F.

## 3. Two pair counts at the last basis

On Y outside F the sum of degrees in X satisfies

    L = 3(n+k−3)−R ≤ Σ d ≤ min(2M(n)+3e−D, 2M(n−3)+3e+D−6),

where D = Σ_F d. For the lower bound none of the P+A rays
is outside F. For the second upper bound at most D−6 edges
go from F to Y outside it.

At (27,18,1) this requires L ≥ 122, D ≤ 11 and D ≥ 15.
At (30,20,0) we obtain L ≥ 137 and 13 ≤ D ≤ 13, with
equality in all bounds. Therefore

* F consists of two private rays p,q and an ordinary a.
* There are two threefold rays u,v and all other rays
  are ordinary. Every ray outside F has degree r+3.
* X has 75 pairs. Deleting p,q leaves 63+d(a) pairs,
  so d(a) ≤ 5.

For the multiplicities use parity on the nineteen bases
other than F. Their odd rays are exactly a,u,v, forcing
two threefold rays since h = 2. By the corollary of 057zzbh
these three rays are pairwise nonperpendicular. They cannot
be a geometric basis since adding its row to the sum would
give a nonempty binary dependence.

In fact d(a) = 5. Otherwise its only neighbours are its mates.
In a selection missing F the other basis through a selects
an ordinary ray b, since u,v are not mates. Exchange b for a.
This meets F and misses only the second basis through b,
contradicting uniqueness.

## 4. A matching on the remaining rays

On the 28 rays after removing p,q there are nineteen bases
with a private and u,v threefold. No two of these three marked
rays share a basis. All other rays are ordinary. Ray a still
has its one extra pair, since the two removed neighbours were
mates. Rays u,v have none. Of the 25 other ordinary rays,
exactly four have lost their extra pair at p or q since
d(p)+d(q) = 8. Therefore **eleven disjoint extra pairs** must
cover a and 21 of those ordinary rays.

Use [unique_miss.cpp](unique_miss.cpp) with the graph on
bases of [057zzav §3](../even-bases/057zzav-ternary-rank.md).
Start with the vertex of a marked and two triangles on six
other vertices for u,v. Each ordinary ray joins two bases
at distance at least four, allowing infinite distance. Fill
the remaining slots of one deficient basis at a time. Skip
equivalent unmarked isolates at each choice. Use the full
relabelling key preserving the mark for duplicate elimination.
This preserves all data since the two triangles identify u,v
up to exchange.

Check the determinant signs of
[057zzaj](../path-signs/057zzaj-signs-and-rank.md) on the
graph of rays. Build the matching on eligible vertices,
taking an unmatched vertex and trying all allowed partners,
or leaving it unmatched if it is not a and one of the four
omissions remains. Again require distance at least four
for each extra pair to avoid creating a triangle or square.
Reapply the signs after each added pair.

| Diagrams | Pass signs | Matching nodes | Completed matchings |
|---:|---:|---:|---:|
| 601,765 | 22,433 | 126,457 | 0 |

Run `nice -n18 python3 -B unique_miss.py` here with assertions
and a C++20 compiler. The [driver](unique_miss.py) enlarges
the sign matrix to order 28. The replay takes about ten seconds.
