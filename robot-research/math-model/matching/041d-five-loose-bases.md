# Five loose bases and one exceptional shared ray

**Computer-assisted theorem.** The last case in
[041c](041c-simultaneous-omissions.md) is colourable. Consequently
in a minimal uncolourable list on at most 30 real rays with just one
shared ray h of degree above four, at least one of the exposed sets
of [041b](041b-one-exceptional-ray.md) contains an odd cycle. In
particular, the graph formed by the ordinary shared rays cannot be
bipartite. This still leaves the cases with nontrivial odd components.

The proof uses two different assignments to h. Failure with h selected
restricts the contacts among the loose bases. After this restriction
a square-free graph cannot also block all eight pairs of private
choices available with h unselected.

## 1. A four-base lemma without computation

Let h and q be distinct real rays with c = |h·q| ≥ 1/√2, using unit
representatives. Then any four or fewer disjoint orthogonal triples
avoiding h and q admit a choice of one ray per triple such that the
choices together with h and q are pairwise nonorthogonal.

We use two elementary properties. Two distinct rays have a unique
common perpendicular, so a four-cycle of perpendicularities is
impossible. Two disjoint bases have at most one perpendicular pair
across them. Indeed one ray perpendicular to two slots of the other
base would be its third slot, and two contacts on different slots
at both ends would give a four-cycle.

**Two choices per base suffice for four bases.** Suppose each base
has at least two remaining slots. Keep any two slots per base, and
pad to four bases with unconstrained binary choices if necessary.
Each pair of bases forbids at most one combination.

If a pair A,B has no forbidden combination, assign the other two
bases first. Of the four assignments, at most one is forbidden by
their own contact, at most one can eliminate both choices in A,
and at most one can eliminate both choices in B. This suffices.

Otherwise each base has three incident contacts. If a slot is
untouched, select it. Among the eight choices on the other three
bases, at most six are forbidden. So assume the contacts at each
base split two against one. Draw an arrow from each base to the
neighbour whose contact uses the slot with just one contact. Call
this the single slot, and the other the double slot.

Selecting all single slots works unless a pair A,B points to each
other. Two disjoint such pairs are impossible, since the four
cross contacts would connect the double slots in a four-cycle.
Try changing A alone to its double slot, or B alone. If both changes
fail, the other two bases must point one to A and one to B, say
C to A and D to B. Select double slots in A,C and single slots in
B,D. The contact AC uses the single slot in C, which is unselected.
The single slot in B hits the unselected single in A, and the
single slot in D hits the unselected double in B. This gives a
choice in all cases.

**Forced choices.** Orient h and q so h·q = c. Let

    s = (h+q)/√(2+2c),          w(x) = |s·x|².

The weights sum to one on each base. Delete slots perpendicular
to either terminal h,q. At least one slot remains. If two remain,
the deleted slot has weight at most (1−c)/2 < 6/40, by projection
onto the plane perpendicular to its terminal. If just one slot z
remains, one deleted slot is perpendicular to h and the other to q.
Consequently (z·h)(z·q) = c, so

    w(z) ≥ 2c/(1+c) > 1−7/40.

While a base has just one available slot, take it and delete its
perpendicular neighbours from the other bases. A selection of
weight 1−e deletes at most one slot per base, of weight at most e.
The first three forced selections, if reached, have respective
deficits e smaller than

    7/40,       13/40,       20/40.

Indeed the first was forced initially. For the second, a base that
started with two choices can lose an additional 7/40. For the
third, a base starting with three choices can lose 7/40 + 13/40,
and one starting with two loses at most another 13/40 before being
forced.

No base can be emptied by the first three selections. A base
starting with three choices would have to lose weight one, while
the three bounds sum to one and are strict. For two starting
choices the total weight lost, including the terminal deletion,
is below (6+13+20)/40, and for a singleton below (7+20)/40.
When there is no further forced choice the binary argument above
finishes the proof.

## 2. Two kinds of extension on the eight other bases

By §2 of 041c it remains to treat t = 3, l = 5, R = 2.
The eight bases outside the five loose bases have the following
ordinary-edge graph.

    H1 — S1 — D1 — S0 — D2 — S2 — H2
                   |
                   H0

Each Hᵢ contains h and a private ray Pᵢ. Each Dᵢ has a private
ray Rᵢ and each Sᵢ for i = 1,2 has a private ray Qᵢ. All graph
edges stand for ordinary shared rays. Such a ray has no
perpendicular neighbours outside its two bases.

* With h selected, either Q₁ or Q₂ alone suffices here. For Q₁
  use the ordinary matching D1–S0 and D2–S2, and for Q₂ reflect
  the diagram. By (5) of 041b the two squared overlaps with h
  sum to at least one. Label the arms so |h·Q₁|² ≥ 1/2.
* With h unselected, use a pair from different groups

      {P₀},           {P₁,R₁},           {P₂,R₂}.

  There are eight pairs. If P₀ is absent, match S0 to H0 and
  each Sᵢ to whichever of Hᵢ,Dᵢ has no private choice. If P₀
  is present, match Sᵢ the same way on the arm i with a private
  choice, and on the other arm j match S0 to Dⱼ and Sⱼ to Hⱼ.

For any of these prescribed pairs it is enough to find a pairwise
nonorthogonal set consisting of that pair and one choice from each
loose base. The matching rays then complete the colouring. The
first pair h,Q₁ and the eight pairs in the second item suffice.

## 3. Finite check

The checker [five_loose.cpp](five_loose.cpp) uses the following
branch rule in both stages. A partial graph records required
perpendicularities. If a proposed selection is still independent,
some missing contact within it must occur in every counterexample.
Try each possible first such contact, banning earlier ones in the
later siblings. Reject a contact if its endpoints already have a
path of length three. Such a contact would create a four-cycle.
If no legal contact remains the selection certifies colourability
on this branch.

**Stage one.** Fix the two terminals h,Q₁. In a counterexample
take a minimal subset of the loose bases preventing their
extension. By §1 it must have size k = 5. The program also checks
the cases k = 2,3,4 independently.

Each terminal hits at most one slot per base. Enumerate multisets
of the following five types, relabelling slots within each base.

| Type | h hits | Q₁ hits |
|---:|:---:|:---:|
| 0 | first | second |
| 1 | first | — |
| 2 | — | first |
| 3 | first | first |
| 4 | — | — |

Type 3 occurs at most once by uniqueness of the common
perpendicular. With the terminal hits fixed, use the branch rule
only on the loose choices. When no choice remains, retain just
failures minimal in both bases and interbase contacts. Every
counterexample contains such a failure. One can first take the
minimal set of bases, then a minimal subset of contacts on it.
Deleting contacts preserves the possibility of a choice on each
proper subfamily.

For fixed terminal and base indices, record for each slot the
set of terminals and bases in which it has neighbours. Sort the
three masks within each base. This key determines every contact
up to a slot permutation, since two disjoint bases have at most
one contact. Test one graph for each key.

Use the [squared-cosine interval checker](../squared_intervals.hpp)
of [028](../active-rays/028-fifteen-active-rays.md) at depth one,
with one additional ray s, the bisector from §1. The checker allows
coincidences on nonedges. Add the three initial lower bounds

    |h·Q₁|² ≥ 1/2,
    |s·h|² = |s·Q₁|² = (1+c)/2 > 8535/10000,
    |s·z|² ≥ 2c/(1+c) > 8284/10000

where z is the third slot of each type 0 base. The bounds are
rounded down on the integer grid. The checker uses sums on triples,
the upper bound one on sums over perpendicular pairs, and the
identity

    |p·q|² = (1−|p·y|²)(1−|x·q|²)

on paths p–x–y–q, obtained by resolving p and q in a basis through
x,y. It contracts intervals with outward rounding and tests both
closed halves of each coordinate. Every case it leaves unresolved
goes to stage two, with no realizability assumption.

**Stage two.** Discard the auxiliary bisector and all bans from
stage one. Keep the required edges, including each loose base and
the two terminal hits wherever specified. Attach the eight bases
of §2. No further angular tests are needed.

For each of the eight private pairs still independent, look for a
loose selection making all seven rays independent. If one exists,
apply the branch rule to **all** pairs of these seven rays,
including the private pair itself. Among the available selections
the program uses one with fewest legal contacts. If none of the
eight pairs has a selection, the program reports an unresolved
case and exits with an error. This never occurs.

## 4. Reproduction

Run [run_five_loose.py](run_five_loose.py) with Python 3 and
a C++17 compiler. The script inserts only the initial bounds from
§3 into a temporary copy of the interval header.

```sh
python3 -B run_five_loose.py
```

| k | Stage one nodes | Minimal failures | Representatives | Survive intervals | Stage two nodes |
|---:|---:|---:|---:|---:|---:|
| 2 | 28 | 1 | 1 | 0 | 0 |
| 3 | 302 | 26 | 8 | 0 | 0 |
| 4 | 11,751 | 1,066 | 78 | 0 | 0 |
| 5 | 2,333,631 | 284,580 | 5,703 | 968 | 181,499 |

There are no unresolved cases. This excludes the last row needed
for the independent-exposed-set hypothesis in 041b.
