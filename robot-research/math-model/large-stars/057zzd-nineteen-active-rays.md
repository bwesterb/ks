# A contradiction on at most seventeen active rays needs at least twenty in total

**Theorem, computer-assisted.** Fix any direction Y in a finite
uncolourable family of distinct real rays in dimension three.
Call the rays other than Y nonorthogonal to it active. If some
set of at most seventeen active rays admits no independent
selection meeting every orthogonal triple and every perpendicular
pair spanning Y in that set, there are **at least twenty active
rays** in the family.

Thus a member Y with such a small contradiction has perpendicularity
degree at most N−21 on N rays, giving at most eight neighbours
at order 29 and nine at order 30. The remaining possibilities
at nineteen active rays require a contradiction of minimum size
eighteen or nineteen.

## 1. Two more active vertices

We can adjoin Y if absent, with all geometric constraints.
By [030c](../active-extension/030c-eighteen-nonorthogonal.md)
and [030d](../active-extension/030d-eighteen-active-reduction.md)
there must be at least nineteen active rays. Suppose there
are exactly nineteen. Choose a smallest contradictory subset,
called old, of at most seventeen active rays. Its size must
be seventeen.

* Fewer than fifteen is impossible by
  [028](../active-rays/028-fifteen-active-rays.md).
* Fifteen would require twenty active rays by
  [030b](../active-extension/030b-extending-the-fifteen.md).
* Sixteen would require twenty-one active rays by
  [057zzb](057zzb-active-projection-matrices.md).

Take the 57 labelled representatives on seventeen vertices
from 030c. Each retains all old active triangles but can
omit some perpendicularities and some requirements on pairs
spanning Y. Discard the seven impossible representatives and
the two rigid configurations requiring at least twenty-two
active rays by 057zzb. This leaves 48 inputs.

Write z,w for the two new active vertices. Both occur in
a geometric basis. Otherwise delete one and restore it at
zero. This would give an uncolourable system on eighteen
active rays with the same old contradiction, contrary to 030d.

For each new vertex the set of its triples with two old
vertices can be read from the one-vertex enumeration of
030d. Each such triple uses an old pair, and the pairs for
one vertex have disjoint endpoints. Record **all** these
triples. A nonempty set of them is called a list below.

1. With no common context through z,w, take for each new
   vertex either a list or a pair with an old vertex spanning Y.
2. With a common triple take (i,z,w) for an old vertex i.
   Each new vertex may also have a list avoiding i.
3. With z,w paired to span Y, again allow a list for each.
   Separate out the case of two empty lists.

Use interchange of z,w. Reject a pair of vertices with
one active common neighbour and a second common neighbour,
since any horizontal label is distinct from an active vertex.
Also reject a new triangle entirely on the old vertices if
it was absent in the old graph. Filter by the depth-one
[squared-cosine test](../squared_intervals.hpp). This accounts
for every active triple. Additional perpendicularities and
pairs spanning Y may still be missing.

## 2. Simultaneous conflicts

Try to colour with Y zero. For an active ray x let h(x)
be the horizontal perpendicular common to x and Y.
Horizontals are the rays perpendicular to Y. Adjoin all
such h(x) and horizontal mates as needed. For a pair p
of active perpendiculars spanning Y, both give the same
horizontal h(p). These active pairs form a matching.
Include all potential omitted pairs passing their individual
tests as in 030c. This list can include combinations impossible
in any single placement.

Take any active selection S meeting every active triangle
exactly once and containing no known edge. In a real
placement the forced horizontal zeros are h(x) for x in S
and the forced horizontal ones are h(p) for actual pairs p
spanning Y missed by S. The only possible failures are

* perpendicular members of S,
* two perpendicular forced zeros,
* a selected active ray perpendicular to a forced one,
* two perpendicular forced ones.

Without these failures each horizontal pair admits a choice
respecting all the forced values. This proves extension,
since all bases have now been met.

For each S make a row of all possible failures, using the
enlarged list of potential pairs. Reuse exclusions already
proved on the old graph. An uncolourable placement would
realise some entry of **every row at once**. Use the
simultaneous test of 030d. Test entries of a short row
under all previously imposed failures, including the edges
of any pairs needed by such a failure. A pair together with
its normal has a single label for both h values. Reject
incompatible pairings, a label perpendicular to itself, the
common-neighbour or triangle violations from §1, and graphs
excluded by intervals. Distinct formal horizontals may
coincide.

An empty row rules out this branch. Otherwise try each
remaining entry of the chosen row. Drop rows containing
the imposed entry. Reaching no remaining rows or a search
limit is inconclusive, and must be followed by a separate
exclusion. The checker uses depth one for initial tests
and depth eight on unresolved simultaneous graphs. It also
allows the uniform selection test of 030c.

## 3. Three blockers for an isolated pair

Suppose z,w are paired to span Y and belong to no active
triple. Fix a uniform old selection S as verified in 030c.
Write H = h(z) = h(w). If H can be selected in the
horizontal completion, take z,w both zero. Otherwise H is
blocked by a selected old active vertex or by perpendicularity
to the forced one of an old pair missed by S.

Now H is already zero in a valid old completion. Either z
or w can be selected without any further horizontal restriction.
Consequently z and w must each be perpendicular to a member
of S. These two blockers are distinct, since a common one
would be H. If the blocker of H is itself active, it is
distinct from both of the others, by the basis (z,w,H).

Test all three failures together, using symmetry to order
the blockers of z,w. Apply the interval filter and continue
the simultaneous test with the three failures imposed.

## 4. Two blockers for a single shared triple

One extra reduction is useful when (i,z,w) is the only
active triple touching either new ray. In this case z,w
are interchangeable. If either has a pair spanning Y, take
it to be z, try its possible partner and use §2. There
may still be a pair through w.

Otherwise let S be the old selection again. If it contains
i we can take z,w both zero. If it avoids i, selecting z
must fail for at least one of the following reasons.

* z is perpendicular to a member of S.
* h(z) is perpendicular to h(x) for some x in S.
* z is perpendicular to a forced one h(p) from an old
  pair p missed by S.

Likewise for w. The very same reason with the same old
label cannot block both. A common perpendicular of z,w
would be i, which is active and outside S. Equal horizontal
normals would imply Y lies in the span of z,w, contrary
to Y nonorthogonal to i. Hence choose two distinct blockers
up to swapping the new vertices. Test them simultaneously,
then use §2 with the new pair possibilities removed.

## 5. Reproduction

Use the order-seventeen log or logs from 030c in their original
order. First run the checks of 057zzb with the very same logs
to verify in particular the nine representative indices skipped
here. The [checker](nineteen_active.py) compiles its own
interval filter using a C++20 compiler and needs no order-eighteen
enumeration. Run with assertions enabled.

    python3 -B projection_gram.py /tmp/ks-ctx17
    python3 -B projection_closure.py
    python3 -B nineteen_active.py /tmp/ks-ctx17

| Common context of z,w | Initial | After depth one | Solved without branching in §2 | Solved with branching in §2 | Needed §4 |
|:---|---:|---:|---:|---:|---:|
| None | 4039 | 3479 | 2356 | 1123 | 0 |
| Triple | 1981 | 1093 | 471 | 620 | 2 |
| Pair with other triples | 604 | 310 | 201 | 109 | 0 |
| Pair alone | 48 | 48 | 40 | 8 | 0 |

The last row first imposes the three blockers of §3. The
first attempts on these 4930 surviving inputs use 18,659
calls to the simultaneous test, to a maximum depth of six
successive row choices. The two cases left over both pass
the extra test of §4. None is unresolved.
