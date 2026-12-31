# Completing the nineteen-ray Conway–Kochen part

Let P consist of labels

    0, 2, 3, 4, 9, 10, 11, 14, 15, 16, 19, 20, 21, 23, 24, 25, 26, 27, 28

of the [31 integer rays](../../experiments/local-minimality/ck31.txt).
It has nine bases. Say P **dominates** X when P is included
and each ray of X outside P is perpendicular to at least one member of P.

**Theorem, computer-assisted.** Let X consist of at most 31 distinct
real rays in dimension three, with every perpendicularity and geometric
basis imposed. If P dominates X and X is uncolourable, **X is the
Conway–Kochen set, with the position of every ray fixed by P**.

This starts with a graph condition. An embedding of the orthogonality
graph of P suffices, even allowing extra edges. By
[049k §§3–4](049k-deleting-two.md) the part without 3 and 15 is rigid,
and each of these two rays is the common normal of two already
placed rays. No criticality, bound on the number of bases or arithmetic
hypothesis on the new rays is assumed. The actual 31 rays satisfy
domination. The theorem leaves open completions having a ray with
**no** neighbour in P.

Here is the quantitative version. P has twelve colourings. With
r additional rays write s for the number of those twelve which
extend. Except at the stated completion,

    2r + 3s > 24.                                                (1)

Consequently at most ten additional rays leave at least two
colourings of P alive. At most eight leave at least three. In
particular, in any alternative uncolourable completion take the u
rays with no P-neighbour out first. At least ⌊2u/3⌋+1 different
colourings of P must extend to the remainder if u > 0.

## 1. Three kinds of new bases

A ray in no basis can always be restored at zero. Its removal
preserves the set of extendible colourings and decreases r. We
can thus assume every additional ray occurs in a basis. For a ray
outside P call its neighbours in P its supports.

* With two members of P the new ray is fixed, as their common
  perpendicular. There are twelve possibilities C, no two
  perpendicular. Each has exactly the two indicated supports.
* With one member p of P the other two rays give a **pair** at p.
  If two different pairs share x, their two poles p,q are distinct,
  and x is the common perpendicular of p and q. Neither p nor q
  can be the other's mate through x, so p and q are nonperpendicular.
  Both new pairs together are determined. There are 32 possibilities
  G for this group of three rays.
* A basis entirely outside P will be called an outside basis.
  These too admit only finitely many positions.

The first two counts use the 44 distinct common perpendiculars of two
members of P that lie outside P. Each has just two supports. To obtain
the last list, take supports p,q,r′ for the three members x,y,z of an
outside basis. They must be distinct, since a common support would be
the third ray of this basis. They are pairwise nonperpendicular,
since two perpendicular supports would give a four-cycle. Now

    x ⊥ p,     y ∥ x × q,     z ∥ x × y,
    (x·q)(x·r′) − (x·x)(q·r′) = 0.                              (2)

The last equation is nonzero at a = p × q. With b = p × a it is
a genuine quadratic on x = ta+b, missing no root at infinity.
In particular, x,y,z are either all rational or all defined over a
single real quadratic field. Rationality here means that a ray
has some rational representative. By (2) if one is rational
all three are. Taking the two roots where distinct and removing
duplicates gives 38 rational and 112 quadratic outside bases.

## 2. Separating fields

Every nonrational ray has exactly one rational neighbour, its
support. Indeed two would make it rational. A nonrational ray in
ℚ(√d) cannot be perpendicular to a nonrational ray in a different
quadratic field. In the first field write the ray as a+b√d, with
a,b rational and independent. Perpendicularity would make the
second ray perpendicular to both a and b, hence rational.

If a nonrational quadratic outside basis occurs, work separately
with the rational outsiders and the nonrational outsiders in each
quadratic field containing such a basis. Each part is considered
together with P. No contact between distinct parts is possible.
In fact no remaining outsider can meet a part outside P. A
neighbour in the part together with its own support would
generate the outsider in that field.

The remaining rays occur only in disjoint pairs, with no outside
basis among them. Since at least three rays were put aside, there
are at most four such pairs. Any colouring of P extends over them.
Drop the pairs at selected poles and use the
[four-context lemma](../zero-arcs/027e-propagating-margins.md)
on the remaining bases with the pole unavailable. This argument
also handles separate fields containing no outside basis.

The test below proves (1) for the rational part, with the one
stated exception. For any one of the nonrational parts with r′
outsiders it proves that the number ℓ of P-colourings lost satisfies

    3ℓ ≤ 2r′.                                                   (3)

The losses add as upper bounds since any common surviving colouring
of P extends over the union. This proves (1) for the original
system. When all outside bases are rational, or absent, the rational
test applies directly with no field assumption on the remaining
pairs, as shown next.

## 3. Pairs with unknown positions

In the chosen part include P and **all** the outside bases in a known
set K. Then take a maximal collection of disjoint groups G entirely
outside K and include those too. The still unknown rays W support
only two kinds of requirements.

* A singleton w completes p,a with p in P and a in K. Its position,
  p × a, is determined.
* Two members of W form a pair at p in P. These pairs are mutually
  disjoint, by maximality for G. A pair endpoint could also occur
  as a singleton.

In particular all positions in K are known. Any group G is
rational, so it only occurs in the rational search. In the case
of a nonrational field we ignore prospective singletons given by
two members of P, which are rational.

Fix one colouring of K. We show that whenever at most four pairs
of W are active, meaning that their poles are unselected, failure
of this colouring to extend requires a small list of specific
ray positions in W. Each possible list will be an **option**.
All its positions can be determined directly from K.

First take the selected rays of K as sources. For each prospective
singleton w whose defining p,a are unselected add w as an optional
source. It is forced if it is present. In the nonrational part
the selected rays of P play no role as sources. They can only
block a nonrational ray at their own pole, which already satisfies
the corresponding bases.

Start with the actual sources, which include exactly the
optional ones present. A conflict of two sources certifies failure
immediately. Otherwise discard pairs already met by them. Whenever
one endpoint x of a remaining pair at p is blocked by a selected
ray u, select the other endpoint v. The two positions are

    x ∥ p × u,      v ∥ p × x.                                 (4)

Here u cannot equal p, which is unselected, or v, which would
already meet this pair. In particular u is nonperpendicular to
p. Mark u as the parent of the forced selection v and continue
until a conflict or no further move.

If no conflict occurs, every remaining active pair now has both
slots available. Apply the four-context lemma to those pairs.
The resulting selection meets every remaining requirement and
avoids all previously selected rays' neighbours. This gives
an extension.

**One path suffices to certify a conflict.** The forced selections
form a forest rooted at the actual sources. Each edge represents
one pair used once. Suppose y and z are selected and perpendicular.
If one is an ancestor of the other we have a path of steps (4)
from a source ending perpendicular to an earlier selection on
that path. Otherwise take the path to y and reverse the path from
z to the first common ancestor, or to the other source if the
roots differ.

To see the reversal, if z was forced by u using the pair x,z, any
selection perpendicular to z forces x by that same pair. Now x
is perpendicular to u. Thus each reversed edge continues using
(4), ending in a perpendicularity to the common ancestor or the
other source. Distinct pairs are disjoint, and pairs already met
by sources were removed. Hence the reversal never asks for a
projection when the projecting ray is itself an endpoint. Nor
can that ray be an active pole, since all active poles are in P
and unselected.

Consequently try all paths of at most four projections (4) from
each source, using active poles only. Stop at a perpendicularity
to an earlier selection on the path or to a source. For each
such ending the option consists of

* both endpoints of each traversed pair, and
* the optional sources used at the ends, counted once each.

These positions are all outside K and distinct, so at depth j
the cost is at least 2j. At a clash with an optional source keep
searching as well, as that source may be absent. At a clash with a
source in K or an earlier step the shorter option suffices.
Positions of all options stay in the field of K by (4). In
particular, **even if a remaining pair has arbitrary real
coordinates**, the existence of any obstruction forces the
positions in at least one of the computed options.

## 4. Starting with many pairs

If K contains any outsider it contains at least three, and
|W| ≤ 9 gives at most four disjoint pairs. It remains to justify
the start K = P with 10 to 12 outsiders. This can only arise in
the rational test.

With five pairs, some pole is selected by at least two of the
twelve P-colourings. This is a direct count on P. If (1) fails
then at most one P-colouring survives, so one of those two fails
with at most four active pairs. With six pairs, (1) can only
fail at zero surviving colourings. On average at least one of
the six poles is selected, counting repetitions. Some colouring
selects at least two. Otherwise every pole used would occur
in just two P-colourings, and every P-colouring would select
exactly one used pole. Directly, one of the twelve colourings
contains no ray of frequency two. Thus here too a failing
colouring has at most four active pairs. With fewer pairs take
any failing colouring.

Try all options of §3 starting on P. There are 1,696 distinct
ones. Each costs at least three rays. Indeed optional sources
here are among the twelve positions C and these are pairwise
nonperpendicular. Their two supports are both unselected when
they are forced. A cost-two option would have to be a single
pair blocked at both slots by members of P. This would give two
perpendicular outsiders both having two supports and sharing a
support. No such pair occurs among the 44 positions of §1, also checked
by direct enumeration.

Include one such option in K and restart §3. Every pair used by
the option was a whole pair of W. No new overlap of remaining
pairs can arise on enlarging K. There are now at most nine
remaining outsiders. This finishes the reduction to at most
four active pairs.

## 5. Exact computation

Run here with assertions and signed-overflow checking.

```sh
g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
    -fno-sanitize-recover=all ck_projection.cpp -o /tmp/ck_projection
python3 -B ck_projection.py | /tmp/ck_projection
```

[ck_projection.py](ck_projection.py) supplies the outside bases
and the 32 groups G. Coordinates in a quadratic field are represented
by two integer triples. To compare projective rays, multiply by
the conjugate of the first nonzero coordinate and take the primitive
integer six-tuple with that coordinate positive. The stream contains
P and the twelve remaining Conway–Kochen coordinates also, the
latter for checking the result.

[ck_projection.cpp](ck_projection.cpp) uses these steps.

1. Enumerate K as in §§3–4. All outside bases are among the supplied
   list, so try their subsets with union of size at most twelve
   outside P. Then try disjoint groups G in the remaining budget.
   Trying nonmaximal collections too adds harmless branches.
2. For each of the twelve colourings of P, enumerate extensions
   to K by branching on an unmet basis. For every extension compute
   its row of options by §3. Every additional ray in K here lies
   in a basis of K.
3. For each P-colouring either pay three to leave it alive or hit
   **all** its rows. To hit a row take one option and include all
   its rays. Use set union so the same position is paid for only
   once across all rows. Charge two per distinct ray outside P,
   including the initial positions in K. Prune when the number of such
   rays exceeds twelve or the sum of charges exceeds the allowed bound. In the
   branch starting on P with no initial option use at most nine
   outsiders as explained in §4.
4. The allowed sum is 24 in the rational case, which searches
   for a failure of (1). In a quadratic field use 35, which
   searches for \(2r′+3(12−ℓ)≤35\), precisely a failure of (3).
   When all rows have been handled within the budget, compare the
   resulting set directly with the twelve missing Conway–Kochen
   positions and recompute its number of extendible colourings.

For completeness, in a genuine counterexample choose its actual
outside bases, a maximal G collection, and an actual option in §4
when required. At every further row for a lost P-colouring, at
least one option is contained in the actual set. Following it
never exceeds the actual union cost. Thus it suffices to inspect
the successful leaves, even though no assumption is made that every
intermediate union has the proposed decomposition.

| Field parameter | Outside bases | Starting sets tested | Search nodes | Leaves |
|---:|---:|---:|---:|---:|
| rational | 38 | 920,301 | 2,349,414 | 8 |
| 2 | 20 | 6,195 | 34,181 | 0 |
| 3 | 24 | 12,950 | 71,440 | 0 |
| 5 | 28 | 24,253 | 135,994 | 0 |
| 11 | 8 | 162 | 1,103 | 0 |
| 13 | 8 | 162 | 1,118 | 0 |
| 21 | 8 | 162 | 1,249 | 0 |
| 29 | 8 | 162 | 1,082 | 0 |
| 65 | 8 | 162 | 1,082 | 0 |

Counts include duplicate branches. The eight leaves all give the
**same twelve positions**, and direct testing finds zero extendible
colourings there. These positions exhaust the entire budget. The
run took about 45 CPU seconds.
