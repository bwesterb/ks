# Three forced ones need at least 25 real rays

**Theorem, computer-assisted.** On a colourable set of at
most 24 distinct real rays in dimension three, **at most two**
rays are forced to one. Impose every perpendicularity and
all geometric bases.

This removes the degree hypothesis from
[057zzs](057zzs-three-ones.md). It leaves open here whether
two, or even one, can be forced at order 24.

## Consequences at 25

Suppose a colourable 25-ray family forces a set F of at least
four ones. This includes the remaining order-31 case of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md).

* Deletion of **any** ray permits at least two members of F
  to be omitted, counting the deleted ray itself if in F.
  The two omissions may use different colourings.
* Every ray belongs to a basis and has degree at least
  three. Indeed, after deleting an uncovered ray, restore it
  zero. Restore a degree-two ray in a basis according to its
  mates. Either would preserve all the other forced ones,
  of which at least three remain.
* Fix p in F. At most one cubic ray has p as its neighbour
  outside its basis. If there were two, delete both.
  By [057zzg](057zzg-always-assign-zero-on-23.md) set p zero
  on the remaining rays. The two lost bases are different
  since p has no basis edge to either cubic ray. There is
  no edge between those rays, as each has only p outside
  its own basis. Thus one can restore both according to
  their mates, a contradiction.

## Verification

By 057zzg and [057zzw](057zzw-four-forced.md) it suffices to
check exactly three forced ones on 24 rays. Use all of
[057zzw §§1–4](057zzw-four-forced.md) with f = 3. Here are the
dependencies on f in that proof.

1. Deleting any ray still allows each other forced one to
   be omitted by 057zzg. This justifies thinning, coverage
   and the local degree tests as before. The bound of eleven
   bases and the conditions at private forced ones use a
   single forced one at a time.
2. The mate count for h star bases, ℓ private forced ones
   and b forced ones of multiplicity at least three is now

       |Z| ≥ max(h, 2ℓ−b, 2h−3+max(0,binomial(ℓ,2)−b)).

   There are three pairs of forced ones. The restriction
   on shared mates of two private forced ones applies already
   with two forced ones by
   [057zzv §3](057zzv-high-neighbours.md). The upper bound
   on f in §4 there is unnecessary. The preliminary interval
   test specific to f = 4 is skipped.
3. The intersection of all surviving good selections must be
   exactly the three marks. There is **no** requirement of
   five selected rays in a colouring. The additional tests
   on a fifth edge are the single-neighbour results of 057zzv.

The same [checker](four_forced_24.cpp) accepts this additional
value of f. Its default range is unchanged. With assertions
enabled, from this directory run

    g++ -std=c++20 -O3 -march=native four_forced_24.cpp -o /tmp/four-forced
    /tmp/four-forced 3 3

The following counts are cumulative after all triples of
multiplicities up to the displayed maximum. Columns are
as in 057zzw §5. The run used 2578 CPU seconds on one core.

| Maximum | Stars | Patterns | Starts | Nodes | Terminal | Intervals | Left |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 922786 | 910081 | 21443830 | 8 | 0 | 0 |
| 2 | 18 | 12105155 | 12040683 | 652171809 | 152645 | 1240 | 0 |
| 3 | 67 | 17963347 | 17871120 | 1384324097 | 570758 | 2448 | 0 |
| 4 | 155 | 18550061 | 18451055 | 1403226495 | 572224 | 2463 | 0 |
| 5 | 250 | 18591051 | 18490647 | 1403328318 | 572224 | 2463 | 0 |
