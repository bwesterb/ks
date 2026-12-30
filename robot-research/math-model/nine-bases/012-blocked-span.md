# Nine bases forcing zero require independent blocked directions

**Partial result.** Suppose nine specified bases missing v force it to
zero. Choose one option in each touched pair, compatibly, as in
[006](../forcing/006-one-untouched.md). At least one choice exists
by taking the highs. A ray of an untouched base is blocked if
perpendicular to a chosen option. For **every** such choice the
following conditions hold.

* Five or six untouched bases require three linearly independent
  blocked rays. In particular at least two of the chosen options
  have to block rays, since one option only blocks a plane.
* Seven untouched bases require at least two distinct blocked rays.
  If they lie in a plane, the untouched bases use at least 19 rays.
* Eight untouched bases require at least one blocked ray. If there
  is only one, every alternative in its bases must be forced zero
  by the bases missing that alternative, at least seven of them.
* Nine untouched bases would themselves be uncolourable, excluded
  by the ten-base bound.

No disjointness of bases or KS completion around v is assumed.
These results use the **computational** 20-ray forced-zero bound
of [round 32](../../notebook/32-forcing-a-zero.md), as well as the
ordinary [ten-base theorem](../../writeup/bases.md). As noted in
[round 34 §3](../../notebook/34-more-proofs-in-lean.md) the former
is not wholly checked in Lean. In particular the proof below does
not rely on attributing the general result to the special star theorem.

## Proof and generalisation to partial assignments

The 20-ray computation implies that any family using at most 18
rays admits a colouring with any single additional axis p set to 1.
Indeed adding p gives at most 19 rays. Adding every additional triple
on these rays can only restrict colourings. The resulting set is
colourable by the known small-order bound and cannot force a zero.
Triples containing p are automatically met if p is 1. This covers
any list of six required triples, even with other unrequired ones.

Remove the touched bases and call the remaining family F. No colouring
of F can avoid all blocked rays, since then its ones together with the
chosen options and v meet all nine bases without conflict. If an
untouched base contains a selected option, a colouring avoiding blocked
rays must give it 1 as well.

If the blocked rays lie in a plane, a normal p to it is therefore
forced zero by F. A colouring with p equal to 1 would avoid all the
blocked rays. This proves the 18-ray criterion. If the blocked set
is empty use ordinary colourability of fewer than ten bases. If it
is a singleton x, each alternative y in a base through x is forced
zero. Only bases missing y matter since they alone would suffice
to extend a colouring with y equal to 1. At least seven are needed.
This proves all the claims.

More generally, choose any independent partial set of ones containing
v. Delete every specified base hit by those ones. Let Z be the rays
of the remaining bases perpendicular to at least one chosen ray,
including v itself among the chosen rays. The argument applies
unchanged to Z. Thus **every compatible partial selection hitting
at least three bases must block three independent rays** in the
remaining bases. This catches partial choices even if not all touched
options have yet been set. When exactly two bases have been hit
and Z is planar with normal p, one can also apply the quantitative
bound [009](../odd-projections/009-turn-budget.md) with p as axis
after ignoring remaining bases through p.

## Additional graph check when the untouched triples are disjoint

For five untouched triples with exactly three blocked rays, one in
each of three different triples, at least eight conflicts between the
surviving options of distinct triples are needed. For six untouched
triples with the same pattern the same bound holds. Test with
[check.py](check.py). This uses only that two disjoint triples
have at most one orthogonal pair between them.

The script lower-bounds the number of forbidden pairs in an
unsatisfiable choice problem with domain sizes D. Either some
smaller subfamily already fails, or deleting any variable leaves a
solution. In the latter case each option has a conflict. For a variable
of size s try all s lists of counts of neighbours of each size
affected by each option. A neighbour can occur in just one list.
After fixing an option, delete the variable and reduce each affected
domain by one. The residual problem must still fail, so its lower
bound plus the removed degree cannot exceed the edge budget. Also
the degrees must sum to twice the budget. The elementary starting
bound Σ(d−1)+1 follows by orienting each conflict toward an endpoint
that will avoid its option. If every subset has at most Σ(d−1)
internal edges, Hall's theorem assigns all edges to such endpoints
with capacities d−1. For a minimal failing subfamily only the full
set can violate the condition. This check is a necessary condition
only and ignores geometry.
