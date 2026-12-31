# The cost of the all-zero clause at five or more terminals

Take r ≥ 5 pairwise nonorthogonal terminals among n distinct
real rays in dimension three. Require all perpendicular pairs
and a list of orthogonal triples, called bases. A colouring
selects an independent set hitting every listed basis. Count
extra pairs as perpendicularities in no listed basis.

Call the all-zero clause **exact** if every nonzero assignment
of the r terminals extends to a colouring, and all-zero does
not. These are hand bounds. The table continues the counts
of [056bt](056bt-three-zeros.md) and [056bu](056bu-four-zeros.md).

| Requirement | Least rays | Least bases | Extras at these counts |
|:---|---:|---:|---:|
| Forbid all-zero, no other conditions | r+5 | 5 | 0 |
| Exact, r = 5 | **14** | 5 | ≥5 |
| Exact, r = 6 | **16** | 6 | ≥5 |
| Exact, r = 7 | **19** | 7 | ≥6 |
| Exact, r ≥ 6, every basis contains a terminal | **3r−2** | r | ≥r−1 |

All the entries including the extra-pair minima are attained
together in each row, by integer coordinates with the displayed
bases the complete geometric list.

More generally, for an exact clause write s = n−2r. If any
listed basis misses the terminals then

    s ≥ 1,           r < s(s−1)/2.                                (1)

If every listed basis meets the terminals, and there are r+q
bases, then

    n ≥ 3r+q−2.                                                    (2)

Thus at r ≥ 8 we still have (1) or (2) and the upper bound
3r−2. For r = 6 equality in the ray count forces all bases
to contain terminals. At r = 7 the proof permits a basis
missing the terminals at the ray minimum.

## 1. Five unmarked rays are necessary and sufficient without exactness

After removing the terminals each basis keeps at least two
eligible rays. At least five bases are necessary by the
four-basis lemma of [027e](../zero-arcs/027e-propagating-margins.md).
Each needs a different pair of unmarked rays. With at most
four unmarked rays there are at most four perpendicular
pairs since a square is impossible.

At five unmarked rays, the perpendicularity graph must be a
pentagon. Indeed if it contains a triangle, each of the two
other rays contributes at most one edge to that triangle.
There are at most six edges in total, and the three triangle
edges support only one basis, giving at most four bases.
Without triangles the five or more edges give a cycle, which
has length at least five and admits no chord.

Use the pentagon

    (1,0,0),  (0,1,0),  (1,0,1),  (−1,−1,1),  (0,1,1).

Mark the normal of each consecutive pair, including the last
and first. Direct calculation gives five distinct pairwise
nonorthogonal marks and precisely the five bases without extras.
With the marks zero the cycle would have to alternate. Any
further marks can be generic integer rays avoiding all contacts.

## 2. A decomposition forced by exactness

For the rest assume exactness. Every terminal occurs in a
listed basis. Otherwise, in a colouring with just this terminal
positive among the marks, turning it off would work.

Call a basis through a terminal a marked basis. Represent it by
an edge between its two unmarked slots, labelled by its terminal.
There are m = r+q such edges with q ≥ 0. No two edges with the
same label meet. Every edge has an endpoint incident only with
this edge. Indeed allow just its own label to be zero and set
all other terminals to one. An endpoint in another marked
basis is forced zero.

Thus this graph consists of stars with at least two edges,
isolated edges, and isolated vertices. Write c for the number
of stars, d for the number of isolated edges and f for the
number of isolated vertices. Call the latter vertices free.
A star has a centre and leaves. Throughout, the ends of the
d isolated edges are counted separately from leaves. Counting
unmarked vertices gives

    n = r+m+c+d+f,            s = q+c+d+f.                        (3)

All leaves, even in different stars, form an **independent
set**. Suppose two leaves u,v are perpendicular, with centres
C,D and labels X,Y. Then C cannot be perpendicular to Y, as
C and v would be different common perpendiculars of u,Y.
Similarly D cannot be perpendicular to X. Hence if just X,Y
are zero among marks, each of C,D is forced zero by some
other label of its star. This would require both leaves.
The proof also works for X = Y or C = D.

Also every unmarked basis contains at least one free vertex.
This follows by setting all terminals to one.

## 3. When all bases are marked, at most two stars save a ray

Call a label unique if it occurs in exactly one marked basis.
Focus on those stars having at least two unique labels.
We claim that there are at most two such stars, each with
exactly two unique labels.

Keep all labels outside the unique ones on these stars at
zero. Outside the chosen stars, the remaining unmarked vertices
have a system of binary choices. In each other star choose
the centre or all leaves, and in each isolated edge choose
one end. Ignore free vertices. Conflicts between choices are
forbidden pairs. Call a subset of vertices in the chosen
stars *compatible* if it is independent and can coexist with
choices for those outside variables. We do not yet require
bases of the chosen stars to be met in this definition.

Compatibility is determined by subsets of size at most two.
To see this take a minimal incompatible set of size at least
three. Omit three different members one at a time and take
the majority of the resulting three solutions for every outside
variable. This respects every forbidden pair, since two
majorities intersect. A conflict with an inside member is
also impossible since that member was present in at least
two solutions. This is the elementary majority property of
2-SAT.

Suppose at least one chosen star exists. Any single leaf can
be required by activating another unique label at its star.
Two leaves of different chosen stars can be required together
by doing this at both. Within one star the same argument works
unless the leaves carry **all** its unique labels. Thus the
only possible incompatible pairs of leaves are the two uniquely
labelled leaves of a star with exactly two such labels.

Call a chosen star bad if this pair is incompatible. Its
centre must be selected whenever its labels remain zero and
only unique labels at other chosen stars are activated.
Otherwise both incompatible leaves would occur.

Try all bad centres and all leaves of the other chosen stars.
A bad centre is compatible with a leaf of any other chosen
star by activating another unique label there. A pair of
bad centres is compatible if a third chosen star exists,
by activating one unique label there. The same test with a
second chosen star handles a single bad centre.

If there are at least three chosen stars, or if any chosen
star is good, all these tests pass, including the empty test
by exactness. By the majority property the choices extend,
giving a colouring with all terminals zero. This proves the
claim.

Let the star sizes be kᵢ. The number of times a repeated
label occurs, summing over repeated labels, is at most 2q.
The claim gives

    Σ (kᵢ−1) ≤ 2+2q.

Since c+d = m−Σ(kᵢ−1), (3) gives (2). In the case q = 0,
the argument says more. There are at most two stars, each
has size two, and each requires both its leaves to be
incompatible through the outside choices.

For r = 5 and q = 0 there cannot be two such stars. Their
only outside variable would be one isolated edge with options
a,b. Each incompatible pair would have to block both options,
one leaf per option since each leaf alone is compatible.
Require the leaf blocking a from the first star and the leaf
blocking b from the second. This contradicts compatibility
across stars. Hence n ≥ 14 in this case too.

## 4. Paying for the leaves if a basis misses the terminals

Now f ≥ 1. A leaf of a unique label X must have a neighbour
in the unmarked vertices outside its star. Set only X positive
among labels. The centre is zero. If no selected vertex blocked
the leaf, we could turn X off and select this leaf. All bases
would still be met. This applies also to a leaf in an unmarked
basis.

Each outside vertex can block at most one leaf of a given
star, by uniqueness of the common perpendicular. Between two
stars there can be at most one blocking contact from a centre
to a leaf, counting both directions. Such a leaf is the
unique common perpendicular of the two centres, and cannot
be a leaf in both stars.

Moreover **one isolated edge accounts for at most one leaf
of a star of size at least three**. If the ends a,b blocked
two leaves u,v, those leaves could be forced together by
setting a third label at their star to one, with all other
labels zero. The label of a,b cannot be that third label.
Indeed if this label were perpendicular to the centre, it
and u would give two common perpendiculars of a and the
centre. So a,b would both be blocked in a required binary
choice, a contradiction.

Put t = d+f. At each star the number of uniquely labelled
leaves is at most t plus the number blocked by other centres.
This follows from the preceding counts. At a star of size
two with d positive, use simply t ≥ 2. With d zero the
ordinary one-per-outside-vertex argument suffices at all
stars.

Add at most d unique labels on isolated edges and at most
q distinct repeated labels. Then, writing C(j) = j(j−1)/2,

    r ≤ q + d + ct + C(c)
      ≤ q + C(c+t)
      ≤ C(s).

Here d ≤ t−1 ≤ C(t), and (3) gives the last step. We prove
that equality is impossible.

Equality would give q = 0 since c+t ≥ 2. Indeed the marked
bases require c+d ≥ 1 and f ≥ 1. It also gives f = 1 and
either d = 0 or d = 1, and every pair of centres must
have a blocking contact to a leaf. In particular no two
centres are perpendicular, since such a contact would
complete their basis and make one of the centres a terminal.

If d = 0, select all leaves. Every unmarked basis contains
a leaf, since at most one free vertex and one centre fit.
This is already a colouring with all terminals zero.

If d = 1, every star has a leaf blocked by the isolated edge.
For a star of size at least three this follows from equality
in the count with t = 2. For a star of size two no leaf can
be charged to another centre in equality, and the sole free
vertex can block at most one leaf.

Thus every centre can coexist with both slots a,b of the
isolated edge. Indeed a contact at a leaf prevents a contact
from that edge to its centre by uniqueness of a contact
between two disjoint bases. Select all centres. Every
unmarked basis still unmet needs the free vertex and at
least one of a,b since the leaves are independent. At most
one of a,b can be perpendicular to the free vertex, as their
common normal is their terminal. Select that option if
present, otherwise either. Again we have a colouring with
all terminals zero, proving (1).

In particular in this case r = 5 requires s ≥ 4, while
r = 6 or 7 requires s ≥ 5.

## 5. Extra pairs at the minimum number of bases

With exactly r bases, each basis uses one different terminal.
There are v = c+d binary choices when the labels are all
zero, one per star or isolated edge as in §3. Every clause is
a forbidden pair of choices, supplied by a perpendicularity
between different components. Each such pair of rays supplies
one clause, and there are no internal conflicts in either
option of a component.

The system is unsatisfiable, and removing any one variable
and its clauses makes it satisfiable. Indeed turn one terminal
of that component to one, keeping all other labels zero.
Consequently a minimal unsatisfiable set of clauses uses
all v variables.

There must be at least v+1 clauses. Here is the short matching
argument. If there are at most v clauses, take a nonempty
subset W of variables having at most |W| incident clauses,
maximising the excess of variables over incident clauses.
Those incident clauses can be matched into W. Otherwise
Hall's condition gives some clauses with fewer neighbours
in W than their number, and removing those neighbours from
W would increase the excess. The resulting W cannot be empty
since the excess would be positive. Now satisfy the incident
clauses by their distinct matched variables, and colour the
remainder by minimality. This is impossible.

At r ≥ 6, §3 gives v ≥ r−2, and at r = 5 it gives v ≥ 4.
This proves the extra-pair lower bounds.

## 6. Sharp constructions

For r = 5 use the following fourteen rays indexed from zero.

     0 = (0,0,1)     1 = (−1,−1,0)    2 = (−1,1,0)
     3 = (−4,−2,5)   4 = (1,−2,0)     5 = (2,1,2)
     6 = (0,1,2)     7 = (1,0,0)      8 = (0,2,−1)
     9 = (−5,4,1)   10 = (1,1,1)     11 = (1,2,−3)
    12 = (−1,−2,0)  13 = (−2,1,0)

Mark 1,3,6,9,12. The bases are the first four rows and
(0,12,13). The extras are 0–4, 0–7, 5–8, 2–10 and 11–13.

If both 3 and 6 are zero, ray 0 must be zero since otherwise
5 and 8 would both be selected. With 0 zero, setting 1,12
to zero would force 2,13, ruling out 9 zero. Conversely when
at least one of 1,9,12 is positive, take 0 zero. Fill 2,13
as required, and at least one of 10,11 is available if 9
is zero. Also 4,7 are both available. When 1,9,12 are zero
but at least one of 3,6 is positive, take 0 one. At most one
of 5,8 is needed, and either 10 or 11 works.

For r ≥ 6 split r = j+k with j,k ≥ 3. Use a component with
j marks and one with k marks. For j marks, put p = j−2.
Take a chordless cycle of length 2p+3 in the order

    C, A, u₁, v₁, u₂, v₂, …, uₚ, vₚ, B.

Complete the edges C–A, B–C and every uᵢ–vᵢ to bases,
marking their normals. The p+1 remaining edges are extra
pairs. Do this also for k. Between the two components require
a single extra pair at their distinguished vertices C,D.

If all marks in one component are zero, its distinguished
vertex C must be one. Otherwise both A,B would be one,
forcing every vᵢ in order and conflicting with B. Selecting
C does work, for example with all uᵢ. If any mark is one,
C can instead be zero. At an end mark this frees the
corresponding end, so the pairs can all point towards it.
At a middle mark the corresponding uᵢ,vᵢ are both zero,
and the two chains of pairs can point into that gap.
Additional positive marks only remove choices needed in
their own bases. Thus the two components give precisely
the required exact clause. They use 3r−2 rays, r bases
and r−1 extra pairs.

### Realising the cycles without accidental contacts

Take C,D to be perpendicular coordinate axes. Build the first
component avoiding D except for C, and the second avoiding
the entire first component except for C–D.

Start with A in C⊥ and its terminal C×A. Avoid coincidences
and unwanted perpendicularities with the finite outside set by
choosing a generic rational direction in C⊥. Add p−1 pairs
successively. At each step let w denote the current last
vertex A or vᵢ. Choose u perpendicular to w and then v
perpendicular to u. Include the terminal u×v. The first
choice avoids all unwanted incidences with earlier rays and
the outside set, each forbidding finitely many directions.
Likewise v and u×v both vary over u⊥, so both can avoid all
those unwanted incidences.

At the last pair also choose u neither parallel nor
perpendicular to C. Close with B = v×C and the terminal
Y = C×B. As v varies in u⊥ its projection into C⊥ is a
linear isomorphism of planes, since u·C is nonzero.
Consequently B and Y can both avoid all unwanted incidences
with the finite set before this last pair, apart from the
required ones with C. It remains to check the new rays
against one another. We may take v·C and (u×v)·C nonzero.
Now B·u is nonzero by the latter condition, and
B·(u×v) = −|v|²(C·u) is nonzero. Since Y is proportional
to the projection of v onto C⊥, its products with u and
u×v are also nonzero. All three of u,v,u×v have nonzero
C component and so are distinct from B,Y.

All choices are rational directions avoiding finite sets,
and clearing denominators gives integer representatives.
No other geometric bases occur since the prescribed graph
has no further triangles.
