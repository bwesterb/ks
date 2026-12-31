# Three generating rays and short cycles

The graph operation is to adjoin any vertex with at least two
neighbours already known. In a real perpendicularity graph in
dimension three this reconstructs a ray as the unique common
perpendicular. The operation has to stay inside the graph.

**Theorem, by hand.** In any finite simple graph of minimum
degree at least three with no four-cycle, the following are
equivalent.

1. Three vertices generate the graph.
2. Three **independent** vertices generate it.
3. A path on **five** vertices generates it, allowing chords.
4. There is a generating set of one of these forms.
   * A five-cycle.
   * A six-cycle.
   * A five-cycle and one more vertex adjacent to the cycle
     or to a triangle completion of one of its edges.

In particular it suffices to inspect short rings and their
immediate surroundings. No assertion that three generators
always exist in a minimum KS system is made. The evidence
for that question is in [071b](071b-generating-ones.md).

## 1. Three vertices give a path

For any p the closed neighbourhood N[p] is closed under the
operation, since two neighbours of p cannot have another common
neighbour. It cannot be the whole graph. Inside it, apart from
p, there is only a matching and isolated vertices. In particular
two vertices never suffice, since any first addition puts
both in a closed neighbourhood.

For an edge pv put H = N[p] ∪ N[v]. There is at most one
common neighbour, and it has no other neighbour in H. There
are no edges between the two exclusive sides, by exclusion
of four-cycles. Each side is a matching plus isolated vertices.
There is an exclusive vertex on each side by minimum degree,
so H too cannot be the whole graph.

Given three generators, let p be a first addition, using
generators a,b. Write c for the third. We have c outside
N[p]. If a and b are adjacent we have a generating triangle
and one other vertex, hence a generating pentagon by
[049f §2](../fields/049f-local-squared-cosines.md).

Otherwise we can recover a,b and any mates of a,b in the
matching at p. Write a′ for either a or its mate, likewise
b′. If c touches a′ we have a generating four-vertex path
b,p,a′,c, hence a generating pentagon by 049f. The case b′
is symmetric.

If p,c have no common neighbour, the next addition after the
mates must join c to one of a′,b′, say a′. This gives a
generating path b,p,a′,new,c.

Finally suppose p,c have a common neighbour v. Now work in H
for the edge pv. The known vertices within H can be filled
out using its internal edges. On the exclusive sides we get
only a,b and their mates on one side and c and its possible
mate c′ at v on the other. The possible common neighbour of
p,v is automatic. To see the description of the sides, an
unknown exclusive vertex sees only its centre and possibly
its mate in H. Neither a nor b can be v or the common
neighbour, since the preceding case of c touching the vertex
or its mate would apply.

The first addition outside H must join known vertices from
the two exclusive sides. Otherwise they already have a
common neighbour. Thus we get, up to interchanges,

    b, p, a′, new, c′,

where c′ may be c. This path recovers v from p and c′, and
so recovers c as well. A generating pentagon also contains
a generating five-vertex path, proving 1 ⇒ 3.

## 2. Recovering a ring

Consider a generating path 0,1,2,3,4. A chord at distance
two lets us drop the intermediate vertex and recover it
from the chord. The remaining four-vertex path gives a
generating pentagon by 049f. A chord at distance three is
forbidden, and one at distance four gives a pentagon directly.

For an induced path, add the third vertex of every triangle
on a path edge when it exists. These vertices are all new
and distinct, since a coincidence gives a chord, a second
common neighbour, or a four-cycle. Write the five successive
groups as

    {0, mate of 01}, {1}, {2}, {3}, {4, mate of 34},

with the two possible mates of 12,23 also present next to
their respective edges.

Inside this graph the only possible further edges go from
the first to the last group. In fact before such an edge
its endpoints cannot have distance two, as the intervening
edge in a triangle would get a second completion or there
would be a chord of the original path. Distance three would
make a four-cycle. The only pairs at distance four are the
stated ones. Such an extra edge gives a pentagon recovering
the original endpoints via their mates.

If there is no such edge, there must be a next addition,
since 0 still has degree at most two here. Its two old
neighbours have distance at least three, since every edge
with a triangle has been completed and distance two already
gives a common neighbour.

* Distance four gives a generating six-cycle, using one
  member of each of the five groups and the new vertex.
* At distance three, after reversing if needed, the path
  between them has form l,1,2,r where l is in the first
  group and r is 3 or the mate of 23. The new vertex
  gives a pentagon. Add vertex 4. It touches 3, which is
  on the pentagon or is the completion of its edge 2r.
  The original path is recovered.

Conversely, on a six-cycle take five consecutive vertices.
On a pentagon without the extra vertex take all five. With
an extra neighbour start the path there and take four
consecutive cycle vertices. In the remaining case let the
pentagon be u,v,w,x,y, let h complete uv and let q be the
extra neighbour of h. The path q,h,u,y,x recovers v from
h,u and w from v,x. Redundant extra vertices may be dropped.
This proves 3 ⇔ 4.

## 3. Independence and two scalar parameters

On the induced path take 0,2,4. From them we recover 1 and
3. The only other case needed for 3 ⇒ 2 is a generating
pentagon. It has a triangle completion on some edge, since
there must be a first addition by minimum degree, and every
nonconsecutive pair already has a common neighbour. With
vertices 0,…,4 cyclically and h completing 01, take

    h, 2, 4.

This is independent. The pairs h,2 and h,4 recover 1 and 0,
then 2,4 recover 3. Finally 2 ⇒ 1 is immediate.

In fact the generating pentagon case is equivalent to an
independent generating triple s,a,b such that a and b are
perpendicular to different mates of s in a single basis.
For one direction use h,2,4 above. Conversely the two mates
are recovered from s and a,b. The two mates flanked by a,b
give a generating four-vertex path. Now apply 049f §2.
For real unit representatives the configuration forces

    a · b = (a · s)(s · b).

Thus it suffices to know c(a,s) and c(b,s), where c denotes
squared cosine, as in [064h](../island-skeleton/064h-a-small-field-without-a-cap.md).
This equivalence uses the actual triangle in the graph.
The numerical identity by itself need not supply its rays.

## 4. Three local measurements and a sign

For the induced path use unit representatives a,s,b at 0,2,4.
Put

    u = c(a,s),    v = c(s,b),    w = c(1,3),
    t = (a · s)(s · b)(b · a).

The three measurements u,v,w are local, each between two
neighbours of a single ray. In the plane s⊥ the projections
of a,b are perpendicular to 1,3 respectively. Squaring their
inner product gives

    (t − uv)² = uv(1−u)(1−v)w,
    c(a,b) = t²/(uv).

The field F of all squared cosines satisfies

    F = ℚ(u,v,t),        [F : ℚ(u,v,w)] ≤ 2.

Indeed t lies in F by [049b §2](../fields/049b-the-field-of-squared-cosines.md).
The three rays span space, since otherwise closure stays in a
plane and its normal, which would violate minimum degree.
In the basis s, a/(a · s), b/(b · s) the Gram entries are
1, 1/u, 1/v and t/(uv). Every common perpendicular is then
computed by linear equations over ℚ(u,v,t). This also proves
the formulas in §3 since there t = uv.

On a generating chordless six-cycle the pair a,b has a
common neighbour as well. Then even the sign is determined
by local measurements, since

    2t = c(a,b) + uv − (1−u)(1−v)w.

This describes the inputs for a given graph. Even after
choosing three starting rays it remains to specify which
pairs produce the later rays. A program with independent
starts uses 2(n−3) different edges, two per new ray. The
unused edges impose equations, which can be dependent or
even identically satisfied. The count of starts alone gives
no bound on the number of such programs.
