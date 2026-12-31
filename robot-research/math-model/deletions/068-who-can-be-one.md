# Which rays can be one after a single deletion?

A real KS system X here uses all geometric bases and perpendicular
pairs. A colouring selects one ray per base and at most one per
perpendicular pair. Write Dᵥ for the family of sets of selected
rays in X minus v. We assume **ray-criticality**, so each Dᵥ is
nonempty. We retain all choices, including on rays that have lost
their last base. For any x put

    H(x) = {v : some S in Dᵥ contains x}.

**Answer for inclusion-minimal sets.** H(x) can be empty. We give
an example with 61 integer rays and exactly one such x. All 61
rays are necessary. In contrast, on Conway–Kochen 31 each x has
at least 23 possible deletions, with at least two perpendicular
to x. The example leaves the question open at **minimum order**.

## 1. Three relations between the colourings

Treat the deleted ray as zero when comparing the sets of ones.
For S in Dᵥ write M(S) for the set of original bases that it
misses. M(S) is nonempty since restoring v at zero fails. Every
member contains v. S also has at least one member perpendicular
to v, since otherwise restoring v at one works.

**Exact repetitions.** The possible deletions for the very same
S are exactly the intersection of the bases in M(S). In fact S
avoids every ray of every missed base. Thus either

* S misses a single base B and occurs for exactly the three
  deletions in B, or
* S misses at least two bases and occurs for exactly one deletion.

Distinct bases cannot share two rays. In particular two deletion
families intersect exactly when the two rays occur in a common
base whose positive requirement is essential. Here the pairwise
exclusions are retained. The intersection is exactly the family
missing that one base. The three families at its corners have
equal pairwise intersections, all equal to their triple intersection.
Every base with a private ray is essential by
[056b](../base-types/056b-deleted-basis-types.md).

**A reversible exchange.** If the only member of S perpendicular
to v is u, replace u by v. The resulting set T belongs to Dᵤ.
Every base avoiding u that S already hit remains hit or contains
the new selection, and every missed base contains v. The only
member of T perpendicular to u is v, so the exchange is reversible.
More precisely these pairs of rows are in bijection with selections
meeting all bases and violating **only** the exclusion uv. Take
their union to get the selection and remove each endpoint in turn
to recover the rows. A basis requirement here is split into at
least one and the three pairwise exclusions.

Consequently any x with H(x) empty must have **at least two**
selected neighbours in every row of Dₓ. Let r count its bases
and d its neighbours. There are r disjoint pairs of mates and
d−2r other neighbours. At least one pair is missed, giving

    2 ≤ |S ∩ N(x)| ≤ r−1 + d−2r,        d ≥ r+3.

For a private x of degree four this means that the two neighbours
outside its basis are **both forced one** on X minus x. Neither
of their exclusions with x is individually necessary. Their joint
role is visible in §2.

**Alternating paths.** Take S in Dᵤ and T in Dᵥ. Form the
perpendicularity graph on their symmetric difference. It is
bipartite with sides S minus T and T minus S. On each component
we may independently take either side. Keep the common ones.
These choices respect every perpendicular pair and meet each
base originally met by both sets. Indeed two different selections
on such a base are adjacent in the same component.

If the two families of missed bases are disjoint, some component
must contain both a ray of S hitting a base missed by T and a
ray of T hitting a base missed by S. Otherwise we could choose
sides to repair all the misses at once. The connecting path has
odd length. When each misses just one different base, the two
hits determine **one** component. Every other component can be
exchanged freely with no change of either failure. In particular
a pair of such colourings minimizing the size of the symmetric
difference differs on just one connected component. This is the
deletion version of the argument of
[round 29](../../notebook/29-chains-and-switches.md).


## 2. A private ray of degree four that can never be one

Take the repository's [29 integer rays R](../../experiments/forced-rays/always-1-on-29.txt).
There are 65 perpendicular pairs, 17 bases and just two colourings.
Both select

    x = (1,0,0),    z = (1,−1,0).

Deleting any one ray of R permits a colouring without z selected,
including when z itself is deleted. This small finite fact and
the geometric contacts below are checked by [deck.py](deck.py).

Adjoin a central basis

    a = (3,3,−4),    b = (25,−9,12),    v = (0,4,3)

and a second copy R′ obtained by reflecting R in the plane
normal to q = (5,−12,16). The reflection interchanges the rays
a and b and fixes v. Use a prime for each reflected ray.
All rays are distinct. **No pair** crosses between R and R′.
The only perpendicular pairs between the central basis and the
two copies are

    a ⟂ z,    b ⟂ z′,    v ⟂ x,    v ⟂ x′.

In particular the reflection can be computed with integers by
sending u to (q·q)u−2(q·u)q, up to scale.

Both copies intact force a,b,v all zero. Deleting any one of
the three central rays permits both copies to retain their
colourings and the other central rays to stay zero. For a deletion
in R take a colouring there without z, select a, give b and v zero
and colour R′ normally. Use the reflected rule for a deletion
in R′. This proves ray-criticality.

After **any single deletion other than v** at least one of the
two copies survives intact. Its selected x or x′ forces v zero.
Thus H(v) is empty. Deleting x and x′ together does allow v to
be one. The order 61 is an upper bound for this phenomenon.

## 3. Counts for the other model

Run `python3 -B deck.py` in this directory with assertions enabled.
The checker enumerates independent selections by choosing one
possible hit on an unhit base, then trying every extension on the
vertices left free. It counts ordered pairs (deletion, selection)
and also distinct selections. The geometric inputs for the three
controls are in [profiles.py](../base-types/profiles.py) and
[cubic.py](../base-types/cubic.py).

| System | Ordered pairs | Distinct sets | Miss one | Min ∣H(x)∣ | Min ∣H(x) ∩ N(x)∣ | Exclusions admitting a swap |
|---|---:|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 350 | 218 | 66 | 23 | 2 | 37 |
| Peres 33 | 936 | 536 | 200 | 28 | 2 | 36 |
| Cubic 39 | 5,910 | 3,718 | 1,096 | 30 | 2 | 42 |
| Integer 61 | 888 | 544 | 172 | 0 | 0 | 64 |

In the last system exactly one x has H(x) empty. For the 31
rays, the sizes of H(x) are 23, 24, 25, 28 and 29 with
multiplicities 10, 8, 4, 5 and 4 respectively. None reaches 30.

For every row of the table the first count is the second plus
twice the third by §1. The last column counts individual essential
negative constraints while retaining all positive requirements.
It is a lower bound for half the sum of the neighbour counts,
since a swap gives both directions of membership.
