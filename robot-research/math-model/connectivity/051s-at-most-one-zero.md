# At most one forced zero through twenty-one rays

Take at most 21 distinct real rays in dimension three. Require
at most one selection in each perpendicular pair and exactly
one in each listed basis.

**Theorem, computer-assisted.** At most one ray is impossible
to select. Thus each of at least n−1 rays can be selected in
some colouring, allowing a different colouring for each.

It suffices to impose all geometric bases. The classification
[056bl](../base-types/056bl-forced-zero.md) leaves just two
possibilities for a system with a forced zero.

* It contains the twenty-ray example of
  [051e](051e-integer-forced-zero.md).
* It is one of the two twenty-one-ray configurations A and B
  of 056bl. In each, the distinguished ray v lies in no
  geometric basis. If a second ray were forced zero, deleting
  v would leave that zero forced, since v can be restored at
  zero. This returns us to the first case.

In the first case use the exact twenty-ray coordinates of
[028b](../active-audit/028b-context-search-and-rigidity.md).
Only the last ray, 19, is forced zero. A new ray with at most
one old neighbour can always be assigned zero. It can also
be selected by giving its possible neighbour zero, possible
by [037b](../prescribed/037b-forced-one.md). If there are two
old neighbours, they determine the extra ray.

Run `python3 -B one_zero.py` here. The [check](one_zero.py)
takes the common perpendicular of each pair of old rays, removes
duplicates and known rays and obtains 79 possibilities. For each
it recomputes all new edges and triples. For each prescribed
selection it branches on the unblocked choices in an unhit
basis, until all bases are hit or some basis has no choice.
In all 79 extensions the only forced zero is again ray 19.

## A set meeting every basis through 31 rays

Let X be ray-critical and uncolourable with all geometric bases,
of size at most 31. Suppose R meets every basis and is closed
under taking common perpendiculars present in X. Each component
outside R consists of **at least seven matched pairs**, and
there is at most one such component.

Indeed, by [049h §3](../fields/049h-linear-relations.md)
every ray outside R belongs to a unique basis. This gives
a matching in each component and a normal in R per pair.
The normals span three dimensions. Four or fewer pairs have
independent representatives, so there are at least five.

With five pairs the rest of X has at most 21 rays. Each normal
would have to be forced zero there. Selecting any one of them
in a colouring of the rest would leave at most four pairs
needing representatives. There are at least three different
normals, contrary to the theorem.

With six pairs at most 19 other rays remain. Every normal can
be selected by 051e. The six-pair argument of 049h §3 now
applies verbatim. For two components we would need at least
28 outside rays and at least three inside. At equality the two
components have seven pairs each. In either component a normal
could occur at most twice. Indeed the remaining 17 rays admit
a selection of that normal, which would leave at most four
active pairs if it occurred three times. Thus at least four
different normals would be needed, impossible.

In a **minimum** system with a positive definite metric over K,
if the rays defined over K meet every basis, the whole placement
therefore needs at most one square root over K through 31 rays,
by [049h §§1–2](../fields/049h-linear-relations.md). A closed
set meeting every basis with at least n−13 members always
generates the entire system. The stronger through-thirty bounds
of [059c](../pair-components/059c-nine-pairs.md) still apply
in their original range.
