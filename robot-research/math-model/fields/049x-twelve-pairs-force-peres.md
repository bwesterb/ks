# Twelve pairs force the Peres coordinates

Use the thirteen Yu–Oh planes \(\Sigma\) and poles Y of
[049v](049v-thirteen-planes.md). Let \(P=X\cap Y\). A pair
is two perpendicular rays of \(X\setminus Y\) both perpendicular
to a pole of P. An outside basis uses only \(X\setminus Y\).

**Theorem, computer-assisted.** Suppose \(X\subset\Sigma\) has at
most 33 rays, has no outside basis, and has at least twelve pairs.
If X is uncolourable, it is exactly the
[Peres configuration](../../experiments/local-minimality/peres33.txt)
in these coordinates. Conversely this configuration satisfies
all the hypotheses. In particular P is exactly the three axes
and six plane diagonals. At each axis there are two pairs and
at each plane diagonal one.

A useful step is that one can **generate all positions in a
minimal set of incompatible pairs** by paths in both directions
at one fixed pair. Thus this result does not assume the graph
of Peres as input.

## 1. Multisets of poles

Use [049t](049t-invariant-quadrants.md) first. With seven or
fewer poles and no outside basis there is a colouring. Pairs
are disjoint so we now have exactly twelve and either eight or
nine poles. Remove outsiders in no basis. As well as the pairs
and poles, at most one position can remain, a C completing
two poles, only when there are eight poles.

As in [049w §1](049w-thirty-two-in-the-planes.md#1-twelve-pairs),
try the multiset of twelve poles of the pairs. Consider selections
S in P meeting all its bases and avoiding perpendicularities.
Require also one selected body if all four body diagonals are
present.

* If the C is absent, or one of its supports is in S, it imposes
  no obstacle. Use [049r](049r-six-independent-pairs.md) at
  most six active pairs, or [049u](049u-seven-matched-pairs.md)
  at seven when \(P\setminus S\) avoids all 103 forbidden subsets.
* Try 049t quadrants on the distinct active poles of the pairs.
  If a C is present and forced by S require check 2 of 049t
  for this C, and otherwise no such check.

Eight poles without a C are covered by 049w. With a C there are
20 cases over the four remaining P, distinguished by which C
is present. For these the first test leaves 830 multisets and
the second none. At nine poles, 19 choices of P remain up to
signed coordinate permutations. The first test leaves 141
multisets, then the second leaves fourteen. Under signed coordinate
permutations the pairs (P, multiset) give seven orbits.

## 2. Two paths generating eight pairs

For each remaining orbit choose one S leaving eight active pairs
such that \(P\setminus S\) avoids the 103 subsets. Every proper
subfamily of those pairs admits an independent transversal, by
049u. They have no triangle among their endpoints, since there
is no outside basis.

Suppose the eight pairs admit no independent transversal. Fix
one pair at pole p. Selecting either endpoint x of this pair
forces a conflict by the following rule. If a selection u
is perpendicular to an endpoint a of another pair at q,
select the other endpoint v. Thus

\[
      a\parallel q\times u,\qquad v\parallel q\times a.
\]

If no conflict occurs, every pair still unresolved has both slots
available. These pairs form a proper subfamily, so their independent
transversal completes the selection. This proves that propagation
must conflict.

Root the propagation tree at x. Following the path to one
conflicting selection and reversing the branch from the other
one back to the common ancestor yields a path of distinct pairs
starting at x and ending perpendicular to an earlier selection,
by [049m §3](049m-dominating-nineteen.md#3-pairs-with-unknown-positions).
The same reasoning applies to the mate of x. Each of the two
paths is itself a certificate that its starting endpoint cannot
be selected. Their union, including the starting pair, cannot
be properly smaller than the original family by minimality.
Hence the two paths determine **all eight pairs**.

## 3. Exact coordinates of a path

Use independent integer vectors h,j in \(p^\perp\). Start at
\(x=sh+tj\) with unknown real \([s:t]\). The selected ray of
every step has the linear representative
\(v=q\times(q\times u)\). Adjacent poles of the path must be
distinct and nonperpendicular. Otherwise the contact repeats
a mate or gives a square. Thus these projections between pole
planes are injective. The same pole restriction applies between
the final selection and the earlier one it conflicts with.
They cannot be consecutive, since a nonzero projection has
nonzero inner product with its source.

For the two selections of that conflict, write their representatives
as \(sa+tb\) and \(sf+tg\). Then

\[
 (a\cdot f)s^2+(a\cdot g+b\cdot f)st+(b\cdot g)t^2=0 .
\]

Enumerate every path of at most seven further steps in the
given multiset. At each stage try every earlier eligible
selection for the conflict. The checker verifies that none of
the quadratics encountered is identically zero for the seven
tests here. Thus every path gives at most two candidate starting
positions, including a possible root at infinity.

Keep candidates whose mates also occur as possible starts. At a
given start recompute each path by exact cross products, requiring
the correct unique supports, distinctness and positions outside Y.
Stop at the first conflict on that path. Combine a path at one
start with a path at its mate, requiring the union to have exactly
the given eight poles with multiplicities. Recheck that all sixteen
endpoints are distinct, their graph triangle-free, and none of
the \(2^8\) choices independent.

## 4. Verification

In this directory run with assertions enabled

```sh
work=$(mktemp -d)
python3 -B yu_seven.py > "$work/seven"
python3 -B yu_peres.py "$work/seven"
```

The [checker](yu_peres.py) reuses the pole and quadrant routines
of 049t and 049w. The following table uses digits for the
lexicographic indices of the eight active poles, including
repetitions. Only indices 0 through 7 occur in the chosen
representatives. The columns count roots with path multiplicity,
distinct starts, starts with a possible mate, distinct paths
recorded as sets of pairs across those starts, and successful
unions. The starting pole is chosen to minimise the number of
possible next steps, breaking ties by index.

| Active poles | Start pole | Roots | Starts | With mate | Paths | Unions |
|:---|---:|---:|---:|---:|---:|---:|
| 00122357 | 0 | 770 | 158 | 68 | 125 | 1 |
| 00123557 | 0 | 1,140 | 267 | 96 | 165 | 0 |
| 00135557 | 0 | 242 | 91 | 12 | 10 | 0 |
| 01133557 | 1 | 1,000 | 287 | 6 | 6 | 0 |
| 11335577 | 1 | 616 | 76 | 0 | 0 | 0 |
| 00124557 | 0 | 1,048 | 319 | 10 | 23 | 0 |
| 01124457 | 1 | 1,996 | 339 | 2 | 5 | 0 |

In the first row the successful union is the eight corresponding
pairs of Peres in \(\mathbb Q(\sqrt2)\). The surviving pole
multiset has two of each axis and one of each plane diagonal.
For **every** selection S at those nine poles, the eight active
poles have the type in the first row. The positions of all eight
pairs are therefore fixed, since the Peres set is invariant under
the signed coordinate permutations. The checker verifies this
invariance and that the active families together include all twelve
pairs. It also checks directly that each such active family has
no independent transversal. This proves necessity and sufficiency.
