# Eighteen active rays would all have to be necessary

**Theorem, computer-assisted.** Suppose a real KS system contains
a ray v with exactly eighteen other rays nonorthogonal to it. Then
the contradiction obtained on trying v = 1 must involve **all
eighteen** active rays, even if all pairs spanning v are imposed as
contexts. In particular any KS system containing a contradictory
subset on at most seventeen active rays at v has deg(v) ≤ n − 20.

The remaining case of a minimal contradiction on eighteen active
rays is under separate computation. The theorem here uses only the
completed searches through seventeen.

## Why this leaves a single problem

Use all geometric perpendicularities and bases. A ray other than
v is horizontal if perpendicular to v and active otherwise. Keep all
active triples, all active pairs spanning v, and all perpendicularities
among active rays. Trying v = 1 forces an independent set hitting
every context. Such a set would give a colouring of the original
system by setting every horizontal ray to zero.

Every active ray must itself be in a base and have degree at least
three. Otherwise deleting it would leave an uncolourable system
with seventeen active rays, contrary to
[030c](030c-eighteen-nonorthogonal.md). Indeed a ray outside bases
can be restored at zero and a degree-two ray in a base can be
restored by its mates.

Take a smallest contradictory subset of the active rays. At least
fifteen are needed by [028](../active-rays/028-fifteen-active-rays.md).
Fifteen would require at least twenty active rays by
[030b](030b-extending-the-fifteen.md). We will construct a colouring
with v = 0 if the subset has size sixteen or seventeen.

## Two additions to sixteen

By [030](030-seventeen-nonorthogonal.md), the old sixteen have a
fixed graph, including **all** their perpendicularities. Introduce
z,w. At most one active triple contains both. The only possible
active triple containing just one of z,w uses the old edge (1,15).
By swapping the new rays assume z completes this edge whenever such
a triple occurs. As the pairs spanning v are a matching, only old
rays 10 through 15 are available as new partners.

The following list counts the initial choices, before geometric tests.

| Situation | Without (1,15,z) | With (1,15,z) |
|---|---:|---:|
| Common active triple z,w,i | 16 | 14 |
| No common triple, w paired to an old ray | 15 | 6 |
| z,w paired together | 120 | 14 |

In the middle row without the extra triple, both need partners, so
choose two of six up to swapping z,w. In the last row, each of z,w
has only one horizontal neighbour, the normal to the pair. Each
therefore has at least one further active neighbour. These neighbours
are old and different, since z,w already have their unique common
perpendicular. If z completes (1,15), choose the neighbour of w
outside that edge. Any further pairs and contacts are allowed by the
extension test below.

Of these 185 cases, 104 pass interval depth one and 100 pass depth
eight. All 100 admit a single uniform choice at depth one.

## One addition to seventeen

Use the 57 representatives of 030c. All triples on the old active
rays are present even when some pair requirements and other edges
have been dropped. Add the last vertex w.

* If w is in an active triple, enumerate all nonempty sets of such
  triples. Each uses a disjoint pair of old vertices. Insert also
  the edge of that pair, if missing.
* Otherwise w is paired to an old vertex not already paired.

Reject an augmentation creating a missing old triple. Also reject
when two active rays have a common active neighbour and a second
common neighbour, including a formal horizontal normal. These two
neighbours are distinct in every real placement, even though
different formal normals can coincide. A proposed individual
triple ruled out at interval depth one can be skipped.

This gives 719 augmentations, of which 679 survive depth one.
They record all active triples of each possible placement.

## A disjunction of extensions

Apply the four conflict tests of 030c. A proposed active selection
S hits each active triple exactly once and has no known internal
edge. Allow extra selections away from the triples. Form a row
of potential conflicts for each S, including every possible missing
pair spanning v which survived the individual test.

If any row is empty after interval exclusions, its selection works
uniformly. Otherwise an uncolourable placement would realise **at
least one conflict in every row simultaneously**. Branch on all
remaining entries of a shortest row. At each node impose the chosen
conflicts together, including all edges defining their formal
normals. Reject a further entry if the joint graph is excluded
by the interval test. A satisfied row can be dropped, as can a row
containing a still smaller unsatisfied row. When a row becomes
empty, the putative placement is impossible. A branch satisfying
every row would be inconclusive. The checker requires every branch
to close or a separate uniform witness to succeed.

For the 679 augmentations, 566 uniform choices work at depth one
and 109 more at depth eight. The four remaining cases close by
the simultaneous test. Hence none can occur.

## Reproduction

Use the complete order-17 log of 030c, or give all its pieces in
the order specified there. From this folder, with assertions enabled,

    python3 -B eighteen.py --seventeen /tmp/ks-ctx17

The [checker](eighteen.py) builds the same interval filter with
space for extra formal labels. To prepare the separate order-18
test, compile and run from this directory as follows.

    g++ -std=c++20 -O3 -march=native -DKS_ENUM18 ../active-audit/classify.cpp -o /tmp/ks-ctx18
    /tmp/ks-ctx18 18 0 4 > /tmp/ks-ctx18-04
    for i in 5 6 7 8 9
    do
        /tmp/ks-ctx18 18 "$i" "$i" > "/tmp/ks-ctx18-$i"
    done
    python3 -B eighteen.py --seventeen /tmp/ks-ctx17 \
        --eighteen /tmp/ks-ctx18-{04,5,6,7,8,9}

For the horizontal tests of [051f](../connectivity/051f-two-zero-equality.md)
and following notes use the outputs of `representatives` before
the simultaneous extension test. These are grouped by a full
adjacency matrix and filtered at depth 34. A partial set of logs
does not suffice for any of the order-18 conclusions.
