# Two repairs require two distinct horizontal rays without active blockers

Take exactly nine geometric bases on a union R of distinct
real rays in dimension three. Prescribe a pole v at one
and require one selection per basis, with at most one
on each perpendicular pair. Horizontal rays are those
perpendicular to v, and the other rays are active.

**Theorem, computer-assisted.** Suppose selection fails
and at least two repairs are available as in
[056ae](056ae-blockers-on-both-sides.md). Then there are
**two distinct horizontal rays**, each with an occurrence
having no active blocker. At an occurrence in F this means
that no perpendicular active ray occurs in a basis disjoint
from F. In particular neither horizontal ray has an extra
to an active ray. Extras are perpendicular pairs outside
all bases.

As in [056bp18](056bp18-two-horizontal-slots.md), count
repairs on the two sides of each binary pair and allow
discards of active extras preserving failure. Measure
the conclusion in the full geometry. The advance over
056bp18 is that its two unblocked occurrences cannot be
concentrated at one horizontal ray.

## 1. The sole exceptional label

Assume a counterexample. By 056bp18 and
[056bp10](056bp10-no-threefold-horizontal.md), precisely
one horizontal ray x has unblocked occurrences. It occurs
twice and both occurrences are unblocked. Every active slot
has an active blocker by
[056ac](056ac-directed-contacts.md). The pole v is absent
by [027c](../zero-arcs/027c-nine-required.md).

Write the two bases at x as X₀ = (x,U₀,U₁) and
X₁ = (x,V₀,V₁). All four mates are active, since two
horizontals in one basis would put v there. They are
private. For example, another basis at U₀ would be
disjoint from X₁, making U₀ a blocker at X₁. Indeed a
shared ray would be perpendicular to both x and U₀
and would have to be U₁.

Any extra at x ends at a horizontal ray, necessarily the
unique common perpendicular of x and v. There is at most
one such extra.

Let k be the total number of horizontal slots, p the
number of repeated horizontal rays and H = k−p the number
of distinct horizontal rays. By
[056am](056am-two-full-triples.md), k ≤ 6. Also H ≥ 2
since any single ray can take zero on nine bases by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
In particular k ≥ 3.

Count the distinct contacts E in the full geometry, and
the retained active contacts m, across disjoint bases.
For each horizontal ray besides x there is a distinct
contact to an active ray. Thus

    E ≥ m + H − 1 + [x has an extra] ≥ 29 + [x has an extra].

Here are the lower bounds L on m used in the proof, from
[056bp15 §1](056bp15-twenty-seven.md).

| p | k = 3 | k = 4 | k = 5 | k = 6 |
|---|---:|---:|---:|---:|
| 1 | 29 | 27 | 26 | 27 |
| 2 | | 33 | 29 | 27 |
| 3 | | | | 32 |

## 2. Intersections and duplicate contacts

Use r = 27−|R| ≤ 4 by
[056bz](056bz-nine-on-twenty-two.md). Let I count pairs
of intersecting bases, J pairs of disjoint bases missing
a contact and D duplicate witnesses beyond the first per
contact. As in 056bp18,

    I + J + D = 36 − E ≤ 7 − [x has an extra].

Apply the argument of 056bp18 §2. No basis consists of
three repeated rays, so no disjoint subfamily has a
transverse orthogonal triple. Among seven disjoint bases
at least one contact is missing, and among eight at least
three are missing. In either equality case every further
basis contacts at most five of the old bases disjoint
from it.

Join two repeats if they share a basis. This graph is a
forest with x isolated. Let D₀ be the count in 056bp18 §2,
charging each leaf and isolate of multiplicity a at least
a−1 duplicates for a required extra, and also charging
the mate contacts between repeats. The only possible
saving is one at x, hence

    I + J + D₀ ≤ 8 − 2 [x has an extra].

A fourfold besides x would give I ≥ 7 and D₀ ≥ 4.
A threefold with two twofolds including x would give
I = 5 and D₀ ≥ 4. Thus the remaining repeats either
consist of a single threefold or are all twofold.
In the latter case the graph away from x has at most
three vertices and each component is a path or isolate.

If x has an extra and r ≥ 2 the bound reduces further.
A threefold would have I + D₀ = 7 and is excluded.
Three other twofolds give I + D₀ ≥ 7. Two other
twofolds would need J = 0. If adjacent, deleting their
shared basis and one X leaves seven disjoint bases
without misses. Otherwise all three repeats are isolated
with one extra each, I = D = 3, excluded by the directed
cycle proof of 056bp15 §2. A single further twofold
leaves J ≤ 2. As in
[056bp16 §2](056bp16-private-forced-one.md), J ≥ 2 and
at equality D = 2 gives no realisation. Its enumeration
did not require the private-slot condition for this
conclusion since every cover already passed it.

## 3. Testing surplus active contacts

In the two checks below first retain the full geometry.
For a specified horizontal set let s be the number of
active contacts minus L. A negative value is impossible.

If selection fails with two repairs available after
the stated discards, take an inclusion-minimal set of
active extras preserving failure from the retained
contacts. Every further deletion preserves the two
repairs, so at most s active extras were omitted in total.
Each surviving active extra has a witness selecting both
endpoints, violating just this extra and meeting all
bases. To test this, remove the bases containing either
endpoint and try to select from the rest while forbidding
all horizontals and all neighbours of both endpoints.

For s = 0 require every active extra to have a witness.
This test also works in partial graphs. Adding contacts
cannot introduce a witness for an existing contact.
For s positive, on a complete impossible graph try every
single active extra lacking a witness as the next deletion.
Each deletion preserves failure. If a desired minimal
subset exists then every edge outside that subset is
eligible for deletion. This exhausts the possibilities
without assuming a unique minimal subset.

## 4. At least two excess occurrences

Here x has no extra. The checks
[other_repeats.py](other_repeats.py) and
[other_repeats.cpp](other_repeats.cpp) use the following
cases. Each entry describes the repeats besides x.
A path on j repeats uses j+1 bases.

| Case | Repeats besides x |
|---|---|
| 2 | One twofold |
| 3 | Two isolated twofolds |
| 4 | Path on three twofolds |
| 5 | Path on two twofolds |
| 6 | One threefold |
| 7 | One isolated twofold and a path on two |
| 8 | Three isolated twofolds |

Generate all possible miss sets up to the row symmetries
preserving the X pair. For these diagrams the intersection
graph of rows suffices to recognise the repeats. Apply the
seven- and eight-base tests of §2 on every disjoint
subfamily of those sizes. Fill each remaining disjoint
pair with a contact, respecting the mate contacts between
repeats. Each extra uses all witnesses across bases of its
two endpoints and uses one less than this many duplicates.
Reserve a−1 duplicates for any leaf or isolate of
multiplicity a besides x still without an extra.

Choose a remaining pair with fewest options. Refuse new
triangles and squares and use fresh private slots in order.
Require each private slot to have an extra. Try the
additional horizontals among rays at distance greater
than two from x. Do not select any pair with a common
perpendicular in R, since their common perpendicular is v.
Direct perpendicularity between two of these horizontals
is allowed.

Here E ≤ 31, from the cases and J ≥ 2 in case 2.
In particular p ≤ 2 and at p = 2 only k = 5 or 6 is
possible. When trying another repeat as a horizontal
before the private slots leave at least 29 active contacts
at that step, since k = 6 needs 27 after charging two
private horizontals and k = 5 needs 29 after charging one.
Demand an active blocker at every occurrence outside x,
then test failure and §3.

| Case | J | Forms | Nodes | Covers | Private slots | Horizontal sets | Fail selection | Left |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 2 | 445,638 | 0 | 0 | 0 | 0 | 0 |
| 2 | 3 | 47 | 72,090,439 | 2,461,870 | 2,457,308 | 176,580 | 145,414 | 0 |
| 2 | 4 | 322 | 600,036,616 | 23,578,043 | 23,542,723 | 839,696 | 556,544 | 0 |
| 3 | 0 | 1 | 1,620 | 0 | 0 | 0 | 0 | 0 |
| 3 | 1 | 5 | 163,664 | 0 | 0 | 0 | 0 | 0 |
| 3 | 2 | 34 | 410,103 | 0 | 0 | 0 | 0 | 0 |
| 4 | 0 | 1 | 56,781 | 0 | 0 | 0 | 0 | 0 |
| 4 | 1 | 7 | 1,712 | 0 | 0 | 0 | 0 | 0 |
| 5 | 2 | 19 | 57,258 | 0 | 0 | 0 | 0 | 0 |
| 6 | 0 | 1 | 129 | 0 | 0 | 0 | 0 | 0 |
| 6 | 1 | 4 | 1,371 | 0 | 0 | 0 | 0 | 0 |
| 7 | 0 | 1 | 2,320 | 0 | 0 | 0 | 0 | 0 |
| 8 | 0 | 1 | 1,076 | 0 | 0 | 0 | 0 | 0 |

## 5. One excess occurrence

Here only x repeats. Deleting either X leaves eight
disjoint bases. At three misses every slot in those
eight would have a contact by
[057i](../frame-cliques/057i-nine-disjoint-bases.md).
Hence if x has no extra, deleting either X leaves
at least four misses and 4 ≤ J ≤ 6. This is mode 0.

If x has an extra then D = 1 and E ≥ 30 give J ≤ 4.
Deleting either X leaves at least three misses. At
three the deleted X would hit at least six old bases,
impossible. Thus J = 4, every miss is among the seven
singleton bases and E = 30. This is mode 1. Denote by Z
the singleton holding the target y of x, a horizontal.
We have k = 4 or 5 in this mode by the table in §1.

Use [open_repeat.py](open_repeat.py) for the miss sets.
Order the X bases by their number of misses. Up to
permutations of the singletons the two sets of missed
singletons are specified by their sizes and intersection
size. In mode 1 fix Z first. Enumerate misses among the
singletons up to the remaining symmetries and apply the
seven-base tests. Keep the stabilizer of each survivor.

### Slot indices

For a singleton F other than Z use the names a,b,c.
If there is a contact to X₀ put it at a, perpendicular
to Uᵢ. Similarly use b perpendicular to Vⱼ for a contact
to X₁. These are necessarily distinct slots since x is
the common perpendicular of Uᵢ and Vⱼ. Either such slot
is active since it already has a common perpendicular
with x. Thus if F has a horizontal it can be put at c.
Write i and j as the indices of its contacts with the
X bases and call F complete when it has both contacts.

Use the two rules of 056bp16 §3.

* Among three complete singletons agreeing on one index,
  some contact is missing. Otherwise they and the
  opposite X basis give four pair contexts with all
  six contacts at the corresponding Uᵢ or Vⱼ pole.
* Complete singletons with c horizontal have identical
  indices and there are at most two, by the projection
  and reflection argument there. That argument permits
  perpendicular horizontal labels. In particular k = 6
  is impossible. It would require mode 0 and E ≥ 31,
  hence J = 4 and seven complete singletons, four with
  c horizontal.

At two such complete singletons the only possible contact
is between the horizontal c slots. Indeed using an a
would make a square or a new triangle with Uᵢ, and
likewise for b. Hence if there is no slack this contact
is impossible. Start with slack

    35 − J − 2 [mode 1] − (k−2) − L.

This accounts for one duplicate and one horizontal
contact in mode 1 and one required loss per private
horizontal, including y in mode 1. Each contact between
two private horizontals costs one further unit. Each
contact from a private horizontal to an active ray after
the first at that horizontal costs one further unit.

### Projected signs

The following check only uses the two X bases. Orient
rays of the singletons other than Z towards x. Perpendicular
rays there have projections into the plane x⊥ with strictly
negative dot product. In that plane arrange the axes at

    U₀ = 0,    V₀ = θ,    U₁ = π/2,    V₁ = θ+π/2,

with 0 < θ < π/2, allowing reflection and axis signs.
Give these directions codes 0,2,4,6 and their opposites
codes 8,10,12,14 cyclically modulo 16. Odd codes denote
the intervening open sectors. A quarter turn adds four.

At an indexed a the projection lies along U₁₋ᵢ, at an
indexed b along V₁₋ⱼ. Use the positive displayed direction
for the first one present, up to simultaneous reversal
of projections within the row. At a complete row orient
the second one to have negative dot with the first.
If the code of b exceeds that of a by six modulo 16,
the possible code of c exceeds that of a by eleven.
If the difference is ten, the possible code of c exceeds
that of a by five. These are the intersections of the
two open negative semicircles. No code is required
at unindexed slots of incomplete singletons or in Z.

For any proposed contact between coded slots the
difference must be strictly between four and twelve
modulo 16, allowing also the endpoints for two sector
codes. There are at most 64 choices of row reversals up
to simultaneous reversal. Maintain the subset of these
choices consistent with all contacts so far.

### Search

[open_repeat.cpp](open_repeat.cpp) fills the indices,
normalizing the first use at each X basis to index zero
and requiring both its mates to receive contacts. It
tries the private horizontal sets of size k−2, using
the indicated c slots and y in Z. Canonicalize the
indices together with the horizontal set under the miss
stabilizer, renormalizing the first use in each image.

Give the pole v the horizontal rays as neighbours. Fill
contacts among singletons by the same fewest-options
rule as §4. Allow triangles through v, and maintain the
slack and the sign choices above. At zero slack apply
the witness test on partial graphs with 3, 6, 9, 12
or 15 contacts left to fill. At a cover require active
blockers outside the X label, then apply failure and §3.

Finally apply [squared-cosine intervals](../squared_intervals.hpp)
at depth one including the pole v.

| Mode | J | Forms | Roots | Nodes | Covers | Slot test | Fail selection | Intervals | Left |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 4 | 6 | 108 | 42,208 | 0 | 0 | 0 | 0 | 0 |
| 0 | 5 | 81 | 29,472 | 341,027,616 | 90,281,266 | 86,620,273 | 48,601,395 | 0 | 0 |
| 0 | 6 | 453 | 415,502 | 732,424,347 | 11,695,864 | 11,222,853 | 834,009 | 19 | 0 |
| 1 | 4 | 19 | 982 | 162,409 | 8 | 8 | 0 | 0 | 0 |

The output lists the counts through the slot test per mode
and miss count. The indented lines give the number H of
horizontal rays, the number of sets tested and the last
three counts split by H. The optional argument
`partners` to either Python script is used only in 056bp20.

Run here with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 -march=native other_repeats.cpp -o /tmp/others
    python3 -B other_repeats.py | /tmp/others
    g++ -std=c++17 -O3 -march=native open_repeat.cpp -o /tmp/open
    python3 -B open_repeat.py | /tmp/open

The two checks took about 132 and 371 CPU seconds here.
The extra column after the number of forms for the first
check counts roots and always equals the form count.
All cases have been excluded.
