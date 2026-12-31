# Sharp numbers of contacting basis pairs through 31 rays

Take a KS family of at most 31 distinct real rays in dimension
three. For any list of T distinct bases in the family let J count
the **pairs of disjoint bases in contact**. A contact across two
disjoint bases means a perpendicular ray pair with one member in
each basis. Each disjoint basis pair has at most one such contact.
Count all witnesses of the same ray pair separately in J.

**Theorem, computer-assisted.** The exact maxima are

| T | 8 | 9 | 10 |
|---|---:|---:|---:|
| J | 25 | 31 | 38 |

The [Conway–Kochen set](../../experiments/local-minimality/ck31.txt)
attains all three. No restriction on the remaining bases is
needed. For comparison the unrestricted eight- and nine-base
bounds in [056bp29](056bp29-two-extreme-eights.md) are 26 and
32 respectively. Counting distinct ray pairs E gives the
stronger E ≤ 30 at nine bases by
[056bp39](056bp39-nine-through-thirty-one.md).

## 1. Reductions

At T = 8 assume J = 26. The disjoint cases are impossible by
[056bp35](056bp35-extreme-eights-through-thirty-one.md).
Use the remaining **24** signatures in 056bp29 §3.

Next, at T = 9 assume J = 32 with J ≤ 25 on each eight.
There are four missing pairs, including each intersecting pair.
They must form a matching. Otherwise deleting a basis incident
to at least two missing pairs would leave eight with J ≥ 26.
Use the **15** signatures at four replacements with repeated
witnesses allowed in
[056bp32 §2](056bp32-prescription-at-thirty-one.md).

The next sections rule out all these possibilities. Finally
at T = 10 sum the nine-base bound over deletions. Each contact
is counted eight times, so 8J ≤ 310, giving J ≤ 38.

## 2. Rigid old graphs

In [shared_contacts.py](shared_contacts.py) take the full ray
graph of each signature, identifying slots at shared rays.
Put edges on the three pairs within each basis and
at every contact across disjoint bases. This gives
the entire graph because across two intersecting bases
the common ray accounts for all cross perpendicularities.

Up to isomorphism these reduce to seven old graphs from eight
bases and eleven from nine. Each has a unique realisation up
to orthogonal transformations. Apply
[056bp38 §§2–3](056bp38-rigidity-at-thirty-one.md) verbatim
to each old graph. For the equation solver also try the
relation y = (x−x²)/(x²+1) and the polynomial x²−4x−4.
As with the previous trials all uses are certified by division.
Start from contacting disjoint triples, trying available
starting positions until one succeeds. In each case exactly
one factor remains. The coordinates determined by the two
starting bases give the exact old graph.

| Source | Old rays | Squared cosines generate ℚ | Generate ℚ(√2) |
|---|---:|---:|---:|
| Eight | 22 | 1 | 0 |
| Eight | 23 | 3 | 3 |
| Nine | 24 | 3 | 2 |
| Nine | 25 | 1 | 2 |
| Nine | 26 | 3 | 0 |

## 3. Testing all small extensions

Minimize the number n of additional rays preserving
uncolourability, keeping the old graph. As in
[056bp37](056bp37-complete-seven-through-thirty-one.md), every
additional ray is covered by a basis and has total degree
at least three. Here 1 ≤ n ≤ 9 since each old graph admits
colourings.

Use the outside graph H, mixed edges M and anchors S of
056bp37. Compute the set D of all common normals to two
old rays, omitting old normals, with their old supports and
their exact perpendicularities. The arithmetic uses reduction
modulo 16007 at the verified root in the script as a quick
negative test and exact field arithmetic to confirm every
zero. Across all eighteen old graphs the support sizes are
at most four, with at most one ray of support size four.
Every such ray is an anchor. Every anchor has exactly one
old perpendicular pair in its support.

The graph generator [shared_outside.cpp](shared_outside.cpp)
uses [outside_graphs.hpp](outside_graphs.hpp) for square-free
graphs. Try every choice of M among edges off triangles
and of S covering the vertices together with M and the
triangles. Use the following filters.

* At mixed degree r there must be r distinct old supporters
  and an anchor requires two more. Thus mixed degrees are at
  most three. Vertices of mixed degree three need different
  nonanchors of support size three. Among anchors those of
  mixed degree one or more and the isolates of H need
  different anchors in D of support size at least three.
  At mixed degree two an anchor needs support size four.
* Take the anchors and vertices of H of degree at most one
  or mixed degree at least two. These vertices must lie in D.
  Their induced graph inherits its maximum degree and maximum
  number of anchor neighbours. If D has no triangle, require
  the same here, and similarly for edges between anchors.

For the resulting marked graphs apply the support assignment
and colour tests of 056bp37 §§3–5 without change. At the one
vertex normalized by symmetry, use old graph automorphisms.
Rigidity makes each an isometry, since permuting the old
labels gives another realisation of the same labelled graph.
Use at most 64 old colours, sampled at indices ⌊jL/64⌋ for
0 ≤ j < 64 in a palette of size L > 64. Use all colours for
palettes of size at most 64. Success only needs one colour. No invariance
of this smaller list is required. Any colouring of an orbit
representative can be taken back along the inverse isometry.

## 4. Verification

Run in this directory with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 -march=native complete_seven.cpp -o /tmp/ks-complete
    g++ -std=c++17 -O3 -march=native eight_replacements.cpp -o /tmp/ks-replace8
    g++ -std=c++17 -O3 -march=native nine_replacements.cpp -o /tmp/ks-replace9
    /tmp/ks-complete 6 | /tmp/ks-replace8 > /tmp/ks-eight.in
    /tmp/ks-complete 5 | /tmp/ks-replace9 4 > /tmp/ks-raw9
    g++ -std=c++20 -O3 -march=native shared_outside.cpp -o /tmp/ks-shared
    g++ -std=c++20 -O3 -march=native outside_supports.cpp -o /tmp/ks-old-supports
    python3 -B shared_contacts.py /tmp/ks-eight.in /tmp/ks-raw9 /tmp/ks-shared /tmp/ks-old-supports

The last command also checks the CK example by integer
dot products, absence of any colouring, and enumeration of
the basis sublists. It prints a witness sublist at each of
the three maxima. Optional trailing arguments restrict the
extension test to selected graph indices, zero-based.

| Graphs | Marked graphs | Search nodes | Assigned-set tests | Successes |
|---|---:|---:|---:|---:|
| 0–6 | 787,486 | 158,675,438 | 148,029,926 | 6,932,768 |
| 7–17 | 24,754 | 1,795,342 | 1,414,141 | 64,487 |

All cases close before needing any terminal interval tests.
The seven graphs from eight bases used about 110 CPU seconds
in the support search, the eleven from nine bases less than one
CPU second in total. The largest single search is graph 2
on 22 old rays, with 691,667 marked outside graphs.
