# Any nine bases in a KS set through 31 rays have at most 30 contacts

Use distinct real rays in dimension three. A contact across
disjoint orthonormal bases is a perpendicular ray pair with
one member in each. Let E count such pairs once, even
when several disjoint basis pairs witness them.

**Theorem, computer-assisted.** Every system of at most 31 rays
containing nine bases with 31 distinct contacts is colourable,
respecting all perpendicular pairs and every geometric basis.

Thus in a KS family through 31, **E ≤ 30 on any nine bases**.
The unrestricted sharp bound in
[056bp30](056bp30-thirty-one-contacts.md) is 31. This
improvement applies even to lists allowing unlisted triples
and to sublists with no prescribed pole.

## 1. Averaging over all nine-member sublists

Take T ≥ 9 distinct bases in a KS family through 31.
For each covered ray x let r(x) count its bases in this list.
Sum over perpendicular pairs xy of covered rays. Let b be 1
if the pair is in a listed basis, 0 otherwise. Put

    a = r(x)−b,    d = r(y)−b,
    w(a,d) = C(T,9)−C(T−a,9)−C(T−d,9)+C(T−a−d,9),

with C the binomial coefficient, taken as zero if its upper
argument is below its lower one. Then

    Σ w(a,d) ≤ 30 C(T,9).                                      (1)

Indeed take a basis at x other than their common basis if
any, and likewise at y. They are disjoint. A common third
ray perpendicular to x and y would make both bases equal
to the one on x and y. Conversely the common basis, if
present, cannot witness a contact between them. The pair
is therefore counted in exactly w(a,d) of the nine-member
sublists by inclusion-exclusion. Apply the theorem to each.

A weaker simple bound uses E on all T bases and the number
q of distinct contacts with at least two witnesses.

    E + q (T−9)/(T−2) ≤ (5/6) C(T,2).

For one witness count C(T−2,7) sublists, and for two count
at least twice this minus C(T−3,6). In particular E is at
most 45, 55, 65 and 75 at T = 11,12,13,14 respectively.
E counts every extra perpendicular pair of covered rays,
and also every pair in a listed basis for which both
endpoints occur in at least two listed bases.

## 2. At most four outside rays

Suppose colourability fails. An eight-member sublist with
26 contacts is impossible by
[056bp35](056bp35-extreme-eights-through-thirty-one.md).
By [056bp38](056bp38-rigidity-at-thirty-one.md) the nine
therefore give one of the 78 rigid graphs on 27 rays.
Write Q for those old rays. Keeping all of Q, minimize
the number n of outside rays preserving uncolourability.
Each remaining outside ray must occur in a basis and have
degree at least three. Otherwise restore it at zero if
uncovered or by the value needed by its only two mates.

The [geometry calculation](thirty_one_additions.py) lists
all old colours and all common normals to two old rays,
omitting normals already in Q. Let D be these outside
normals. The support of an outside ray consists of its
perpendiculars in Q. Thus any support of size at least
two determines a member of D, and equal such supports
can be merged in generating D. For each old graph the
data ranges are as follows.

| Quantity | Minimum | Maximum |
|---|---:|---:|
| Old colours | 16 | 162 |
| Size of D | 113 | 145 |
| Largest support | 3 | 4 |
| Most old perpendicular pairs in one support | 1 | 2 |
| Edges within D | 51 | 110 |

Enumerate the old colours by taking an available ray in the
first as yet unhit old triangle, forbidding its neighbours.
This covers every old ray since Q is a union of bases.
Use the coordinates in 056bp38 for D and its supports. Every
coefficient is integral in the field generator u after
clearing denominators. A nonzero dot product on substituting
a root of the monic polynomial modulo 16111 rules out
perpendicularity. Verify each zero in the number field.

## 3. Testing the outside graph

Use the [support search](thirty_one_additions.cpp).
We have 1 ≤ n ≤ 4 since the old palettes are nonempty.
Take all exact outside orthogonality graphs H up to
permutations, discarding squares. At orders 1 through 4
this gives 1, 2, 4 and 8 graphs. Each has at most one
triangle.

At each vertex choose a support, either empty, a singleton
or one from D. Require total degree at least three. All
outside bases are of the following three kinds.

* One outside vertex and an old perpendicular pair in its
  support. Call such a vertex an anchor.
* An edge of H whose endpoints share one old supporter,
  together with that supporter.
* A triangle in H.

Check coverage of every vertex as soon as its neighbours
are assigned. In particular isolates must be anchors.
Require distinct D rays and their exact adjacency in H.
Two supports with a common outside neighbour must be
disjoint by the square rule. On an edge the supports
intersect in at most one vertex and cannot contain
perpendicular rays across them.

There is one more compatibility test. Suppose a vertex
assigned to p in D is adjacent to a vertex with singleton
support {z}. This second vertex must be the unique common
normal of p,z. If any neighbour of p in D also has z in
its support then we have a contradiction, since every
member of D has at least two old supporters.

Enumerate independent sets I in H hitting its triangle
if present. For each take the intersection of masks of
old colours satisfying all the following.

1. All supports of members of I have only old zeros.
2. At each anchor outside I every perpendicular pair
   inside its support has a selected old ray.
3. At each edge of H missed by I with a common old
   supporter, that supporter is selected.

Any remaining old colour extends with I. Every surviving
support assignment admits such an extension. No choice
of positions for rays with fewer than two old neighbours
is required in this argument.

## 4. Verification

Use the two signature files of 056bp38 and run in this
directory with assertions enabled.

    python3 -B thirty_one_additions.py /tmp/ks-matching9 /tmp/ks-path9 > /tmp/ks-additions9
    g++ -std=c++20 -O3 -march=native thirty_one_additions.cpp -o /tmp/ks-additions-test
    /tmp/ks-additions-test < /tmp/ks-additions9

The two stages used about 2.4 and 1.8 CPU seconds in
one run, excluding the earlier signature generation.
The search visited 99,095,613 nodes, with **92,603,786
complete assignments** and zero failures to colour.
