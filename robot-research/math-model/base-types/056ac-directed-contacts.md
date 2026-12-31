# Which contacts are needed at each occurrence

Take distinct real rays in dimension three with all perpendicular
pairs imposed. Require one selection in each of a list of T bases.
An additional ray p is prescribed at one. Discard the bases through
p. In the remaining bases call the choices nonorthogonal to p
**active**. Each such basis has two or three active choices. Keep
the original triples for deciding whether two bases intersect.

At a particular occurrence u ∈ F count a **directed contact** for
each distinct active ray y perpendicular to u with some occurrence
in a basis disjoint from F. Write d(F,u) for this count. In
particular, contacts from another occurrence of u to mates of u
in F do not contribute here. In this note the word directed only
specifies the originating occurrence of u.

**Two results.**

* At any stage discard a basis F with some active u satisfying
  d(F,u) = 0. Recompute the counts after each discard. If p is
  impossible at one, **at least nine bases must remain**.
* If just nine bases remain, **at most two pair contexts** have
  an endpoint of directed contact degree one. The entire table
  in [056aa](056aa-repairing-active-pairs.md) applies with
  directed contact degree.

Both statements use the earlier computer-assisted bounds. No
further computation is needed.

## 1. Restoring a discarded basis

Suppose d(F,u) = 0. Take a colouring with p selected after discarding
F. If F is missed, select u and erase each conflicting selection y.
The ray p is retained since u is active.

Every remaining basis through such a y contains u. Indeed it
cannot be disjoint from F by the zero count. If it meets F at w
different from u, then w is different from y since F was missed.
The two rays u,w in F have common perpendicular y, so y itself
lies in F, impossible. No base through p can lose its one. This
proves that discarding F preserves extendibility in both directions.
Restore discarded bases in reverse order. Finally
[027c](../zero-arcs/027c-nine-required.md) handles any list of
at most eight remaining bases.

Here are two ways to use the result. Take a KS family with
twelve geometric bases and a ray p of multiplicity two. At most
one of the ten remaining bases can be discarded. If some F can
be discarded then **each active choice in every other basis**
needs a contact to a basis other than F. With p private instead
there can be at most two successive discards. For each p the
test uses the actual perpendicular pairs and a table of which
bases are disjoint.

For example, let a private ray u have just one extra neighbour t.
Here private means multiplicity one, ordinary means multiplicity
two and an extra neighbour is a perpendicular ray in no common
basis. Suppose a private mate w of u in its basis F is the only
extra neighbour of another private ray z in a different basis G.
Then **every ordinary neighbour of t lies in G and there is at
most one such neighbour**.

In fact let p be an ordinary neighbour of t. The ray p cannot
be in F since otherwise t, perpendicular to u and p, would lie in
F. Then u is active and d(F,u) = 0 at p, as t is inactive. Thus F
can be discarded. If G misses p, the ray z is active and has no
directed contact after the discard, since the only occurrence of
w is gone. This gives a second discard, impossible. Finally if t
has two ordinary neighbours in G it is the third member z. But t
cannot equal z, since z would then have u as an extra neighbour
besides w.

## 2. Pricing only the directed contacts

Use the proof of 056aa with one change. In each marked pair
context F designate endpoint u as there, and use the proposed
enlargement at u **only if F was missed before the pair repairs**.
More precisely, first perform step 1 of 056aa §2 at every ray.
This creates no simultaneous selections on perpendicular pairs.
Form the preliminary set of choices. Now apply the step 2
enlargements only for marked pairs missed by that set. Every marked
pair is still met.

Suppose u was added in the last step. No other member of F can
be chosen. Its one other active choice was absent from the
preliminary set and cannot be marked in another pair. Indeed an
active ray belongs to at most one pair context, by uniqueness of
its common perpendicular with p.

Now let y be a chosen ray with u,y a contact in the sense of
056aa. There are disjoint bases B,C with u ∈ B and y ∈ C.
In particular C misses u. If C met F at w then w differs from
both u and y. The common perpendicular of u,w is y, forcing y
into F, just excluded. Thus C is disjoint from F and y counts
in d(F,u).

Consequently on each contact we can price only the enlargements
whose endpoints count this contact in their directed counts.
Any simultaneous selection is already covered by these
enlargements, using the full widths of 056aa as upper bounds for
them. The estimates there now give exactly the same inequality
(2) with q the sum of d(F,u) over marked choices. This proves
the second result.

## 3. One low pair around a threefold ray

Under the hypotheses of [056ab](056ab-one-low-pair.md), the
one-low-pair conclusion holds with directed degree too. Indeed
its sole use of the low degree to bound a geometric count is
in §1. Each side ray at u in F supplies a directed contact since
it occurs in a basis disjoint from F and is active. The rest of
the proof uses the table above, the fact that every directed
count is positive, and that degree one in the original sense
implies directed degree one.

Here the directed degree has a particularly simple formula.
For F = (h,u,v) with h perpendicular to the threefold ray,
it counts **every extra neighbour of u and every ordinary
mate of u outside F**. All of these are active by uniqueness
of the common perpendicular of u with the threefold ray.
A private mate outside F occurs only in a basis meeting F
at u. A mate in F can never occur in a basis disjoint from F.
