# Thirty-one contacts allow any prescribed pole on nine listed bases

Take nine distinct listed orthonormal bases in real dimension
three. Require one selection per listed basis and at most
one per perpendicular pair. The bases may share rays. Additional
perpendicular triples need not be listed. Let J count disjoint
basis pairs with a contact and E count the distinct perpendicular
ray pairs so witnessed.

**Theorem, computer-assisted.** If E = 31 then any ray X,
even externally prescribed, can take one.

Thus whenever the nine listed bases forbid X at one, **E ≤ 30**
by [056bp30](056bp30-thirty-one-contacts.md). No restriction
to active contacts is necessary. For exactly nine geometric
bases the stronger bound is 29 by
[056bp21](056bp21-thirty-contacts.md).

## 1. Reductions

Assume E = 31 with no selection at X. By
[027c](../zero-arcs/027c-nine-required.md), X is outside
the bases. Any eight among the nine have E ≤ 25 by
[056bp31](056bp31-prescribe-after-eight.md). We have
31 ≤ J ≤ 32 by 056bp30.

Form the graph D of missing pairs. These are pairs of
bases intersecting or disjoint without contact. In case
J = 32, D has four edges. It must be a matching.
Otherwise delete a vertex of degree at least two in D.
The remaining eight have J at least 26, hence exactly
26 by [056bp29](056bp29-two-extreme-eights.md). There
is at most one duplicate contact in the entire system.
Thus the eight have E ≥ 25. In the J = 26 classification
of 056bp29 §3 every example with sharing has E ≤ 24.
The eight would therefore have E = 26, impossible.

We exclude this matching in §2. Hence J = E = 31 and
**no contact has a duplicate witness**. In particular
this remains true after any deletions. The five edges
of D have maximum degree two, since deleting a vertex of
degree at least three would leave eight bases with E ≥ 26.

There is a vertex of degree two. Choose one on a triangle
of D if there is such a triangle, and otherwise any one.
Deleting that vertex leaves three edges and no triangle
in D. These are the possibilities, ignoring isolated
vertices.

* Three independent edges.
* A two-edge path and a separate edge.
* A three-edge path.

For the first we enumerate the remaining eight by
replacements of a complete five. In the other two,
delete a vertex u of degree two in the three-edge graph.
One missing edge remains. One of its endpoints v is
not adjacent to u in D, since the graph was triangle-free.
Deleting v gives a complete six. Thus the eight can be
obtained by extending the six first by v, missing one
old partner, then by u, missing two of the six but in
contact with v. In all cases restore the ninth by trying
two missing positions among the eight, each of degree
at most one in the current graph of missing pairs.

## 2. Matching calculations

Use [nine_replacements.cpp](nine_replacements.cpp) and
the signs and logarithm tests of
[056bp29 §2](056bp29-two-extreme-eights.md) and 056bp30.
A source is five disjoint bases in all ten contacts. As
before maximize the canonical unsigned source code over
the transversals. Use all 539 signed sources over the 238
unsigned codes. The following two calculations use the
same [source generation](replacement_sources.hpp)
and [logarithm tests](replacement_logs.hpp).

### Four missing pairs on nine

Use argument 4 to repeat the four replacements of 056bp30,
now allowing shared rays to occur in further contacts.
If x and its partner meet, their contacts to any third
basis still use the shared ray exactly when the targets
coincide. Requiring all sign triangles gives 1,330,654
labelled cliques. Of these 950,330 pass the remaining
transversal tests, 1,452 the pair and triple tests through
012, and **15** all four triple tests.

Identify the shared rays in those 15 and count distinct
contacts by [duplicate_witnesses.py](duplicate_witnesses.py).
The counts are

| E | 20 | 21 | 22 | 23 | 25 | 28 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Candidates | 2 | 1 | 3 | 1 | 3 | 3 | 2 |

This excludes J = 32.

### Three missing pairs on eight

Use argument 3, with no duplicate witness now allowed.
The five in a source are the two unmatched bases and one
endpoint from each missing pair. Choose a clique of three
replacements with signs as in 056bp30, now with replaced
positions at most 2,3,4 in increasing order and checking
all eight transversals. As before all three pairs and
their triple must pass the logarithm tests.

| Stage | Count |
|---|---:|
| Labelled edges in the replacement graphs | 2,049,686 |
| Signed triangles | 6,046,138 |
| After remaining transversal codes | 5,397,264 |
| Passing all tests | 5,332 |

## 3. Appending a basis

Use [contact_extension.cpp](contact_extension.cpp).
At a complete six take a single replacement from
056bp29 §2 with its exceptional transition, to obtain
the seven bases described in §1. Disallow use of a
shared ray for any further contact, since both partners
contact all five others. The 2,308 possibilities before
this restriction give 2,146 afterwards.

The remaining two stages each append a basis with two
missing positions, to seven or eight old bases. First
identify forced equalities from sharing in the old sign
matrices. Keep all basis edges and ordinary contacts.
All actual identifications are recorded since otherwise
a disjoint pair would share a ray. Exclude loops, squares
and any graph failing [squared-cosine intervals](../squared_intervals.hpp)
at depth one. The slots abandoned by identification may
remain isolated vertices in the test.

For each choice of missing positions x,y from §1, place
the contacts to all remaining old bases. Number the new
slots by first use. Try all compatible sign matrices in
the same gauge as before, using the first contacting old
basis for the column signs of the new one. An old target
cannot repeat. It lies outside the new basis, so is
perpendicular to only one new slot. Two witnesses of
that contact are impossible.

Consider two different targets.

* If the new slots are different, the targets cannot be
  perpendicular to one another by the square rule.
* If the new slot is the same, any old common normal to
  the targets would have to be that new slot itself. This
  is impossible if the common normal belongs to any of
  the old bases being contacted.

Try all compatible exceptional matrices to x and y. When
there is sharing with x, require that both partners avoid
their common ray for any contacts to a third basis
contacted by both. Their targets must also be different.
Apply the same test to y. Require all sign triangle tests,
including triangles with several exceptional matrices.
Use determinant signs only when none of the three matrices
is a full sign matrix. End with the logarithm tests on the
whole candidate.

## 4. Testing the pole

For a candidate on nine bases use
[check_contact_poles.cpp](check_contact_poles.cpp).
Identify common slots, set up all the basis edges and
perpendicular contacts and again reject loops and squares.
This includes every perpendicularity on the old rays.
Indeed a perpendicularity across intersecting bases
must be internal to one, since two different bases in
the common perpendicular plane cannot have a contact
between their nonshared rays.

Enumerate all old selections, choosing one slot per
basis and skipping bases already met. If extension
to X fails, the old rays perpendicular to X meet every
such selection. Starting with an empty set of marks,
choose an unhit selection and try each of its members
as a further mark, with the following restriction.
No two marked rays have an old common perpendicular,
since it would have to be X.

This search must find a subset of the actual marks
hitting every selection, if the obstruction exists.
At each such subset add a vertex for X with edges to
the marks and apply squared-cosine intervals. Further
perpendicularities are allowed by this test. Equal
mark sets on the same candidate need testing only once.

## 5. Reproduction

Run in this directory with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 -march=native complete_seven.cpp -o /tmp/ks-complete
    g++ -std=c++17 -O3 -march=native nine_replacements.cpp -o /tmp/ks-replace
    g++ -std=c++17 -O3 -march=native contact_extension.cpp -o /tmp/ks-append
    g++ -std=c++17 -O3 -march=native check_contact_poles.cpp -o /tmp/ks-poles
    /tmp/ks-complete 5 > /tmp/ks-sources5
    /tmp/ks-replace 4 < /tmp/ks-sources5 | python3 -B duplicate_witnesses.py
    /tmp/ks-replace 3 < /tmp/ks-sources5 > /tmp/ks-matching8
    /tmp/ks-append 8 < /tmp/ks-matching8 > /tmp/ks-matching9
    /tmp/ks-poles < /tmp/ks-matching9
    /tmp/ks-complete 6 | /tmp/ks-append 6 > /tmp/ks-path7
    /tmp/ks-append 7 < /tmp/ks-path7 > /tmp/ks-path8
    /tmp/ks-append 8 < /tmp/ks-path8 > /tmp/ks-path9
    /tmp/ks-poles < /tmp/ks-path9

The figures are counts before deduplication, except for
repeated sets of marks within the same candidate.

| Stage | Old candidates | After intervals | Choices passing signs | After logarithms |
|---|---:|---:|---:|---:|
| Matching 8 to 9 | 5,332 | 5,289 | 462,294 | 181 |
| Path 7 to 8 | 2,146 | 2,120 | 577,910 | 7,749 |
| Path 8 to 9 | 7,749 | 7,390 | 578,050 | 437 |

The pole test reports candidates, invalid graphs, valid
graphs, empty palettes, tests, those requiring a deeper
check and unresolved cases in that order. All 7,015 tests
closed at the first depth.

    181 0 181 0 2267 0 0
    437 0 437 0 4748 0 0

One run took about 23 CPU minutes in total, mostly in
the three-replacement and last extension steps. The
default run of the replacement program, without an
argument, still performs the 056bp30 calculation.
