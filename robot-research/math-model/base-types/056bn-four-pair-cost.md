# Four pair contexts cost at least 23 covered rays

Take a set R covered by exactly nine geometric bases of real rays
in dimension three. Impose these and every perpendicularity.

**Theorem, computer-assisted.** On at most 22 rays, any
coplanar subset H of R of total basis multiplicity at most
four can be given zero simultaneously.

In particular any two ordinary rays can both receive zero.
If an external ray v is prescribed at one, forbid its
perpendicular neighbours but impose no new bases at v.
If at most four of the nine bases meet v⊥, the prescription
is possible.

Consequently, in a ray-critical uncolourable family on 29 or
30 rays with all twelve geometric bases imposed, the mutual
cubic pairs of [056bh](056bh-cubic-arrows.md) form a matching
on the bases. A private target of an arrow has at most one
predecessor on 29 rays if the arrow comes from a loose basis.

## 1. Remaining cases on 22 rays

For a nonempty H let v be a common perpendicular.
Selecting v meets any eight of the bases by
[027c](../zero-arcs/027c-nine-required.md), so failure to give H
zero requires v outside R. Selecting v is then impossible
even as an external ray. Use [056bm](056bm-external-zero.md)
to assume |R| = 22.

Write h = |H|. No basis can contain two members of H,
since it would also contain v. Thus the number k of bases
containing a member of H is its total basis multiplicity.

If h = 0 the nine bases are colourable by
[036](../frame-average/036-ten-bases-always-colour.md).
If h = 1 give its member zero by
[037b](../prescribed/037b-forced-one.md). Thus

    2 ≤ h ≤ k ≤ 4.

Each basis through a member of H gives a pair context,
meaning its two remaining slots. Split the k pair contexts
into h groups by their labels in H. The 22−h other rays are
called variables. Include even those perpendicular to v.
This amounts to trying all colours with H zero and no further
prescription.

With h = 4 we have eighteen variables. Take the order-18 log
with k ≤ 4 from [056bi](056bi-two-zero-cost.md), here without
identifying any of the formal horizontal labels. As in 056bm
each context and each variable is necessary. For each
survivor count the number of pair contexts plus the variable
triangles. Keep only total nine. After relabelling and the
depth-34 test of [030c](../active-extension/030c-eighteen-nonorthogonal.md)
no graph remains.

## 2. A contact bound for a group of pairs

At h = 2 or 3 use the search of 056bm and
[056bj](056bj-nine-base-cost.md) with one more variable.
The justification of 056bj §§1–3 applies verbatim with two
or three labels in H. A variable perpendicular to v is allowed
by all inequalities. In particular any blocker of a pair
endpoint has positive height, since the unique common
perpendicular of the endpoint and v is its label in H.
The upper bound on contacts for the low-pair test in 056bj
can simply use 36 here. Three low pairs require at least 39
when k ≤ 4. The number of groups only changes the partition
step and the count of intersecting bases.
Because k ≤ 4, every group has at most three pairs.
Use the following additional cut, valid in general.

Choose a group of p pair contexts. Write G for its 2p
endpoints, A for the set of all variables and r′(w) for
multiplicity in the other 9−p bases. Count variables
outside G occurring just once among the nine bases whose
unique base contains a ray of G. Call their number c.

The number m of contacts in the sense of 056bj satisfies

    m ≤ binomial(9−p,2) − Σ_w binomial(r′(w),2) + |A|−2p−c.

The first two terms count disjoint basis pairs outside the
group, without omitting horizontal intersections. Each gives
at most one contact. Every other contact uses an endpoint
of G in one of the p bases, and a ray y outside G. Indeed
two members of G are perpendicular only when they are the
two mates of a pair, in which case every basis through either
meets that pair. Each y has at most one neighbour in G by
uniqueness of its common perpendicular with the horizontal
label of the group. A ray counted by c cannot contribute,
since its only basis meets the pair at this neighbour. This
proves the bound.

Use the minimum of these estimates for all groups and the
upper bound in 056bj §3 to limit low pairs. Every other test
is unchanged, with the key length increased to 23 to record
every adjacency.

## 3. Consequences

**Two perpendicular rays forced zero.** Let (a,u,w) be a basis
disjoint from R. Suppose neither u nor w can be selected on
the nine bases. As in 056bk §1, a basis of R cannot meet both
u⊥ and w⊥. Thus at least one of u,w has at most four pair
contexts, giving |R| ≥ 23.

**Mutual pairs.** At equality d = T−9 in 056bh §4 the two
nonendpoint slots of a leaf are perpendicular rays forced
zero and their entire basis is external. Thus the bound in
[056bk §4](056bk-costs.md) becomes

    n ≥ 29 for d = 2,       n ≥ 25 + 2d for d ≥ 3.

In particular at T = 12 through 30 rays no mutual tree can
have even three bases. This gives the matching assertion.

**A forced one in only one basis.** If ten geometric bases
force a to one and its only basis is (a,u,w), the other
nine force both u and w to zero. Neither u nor w can occur
in a second basis by [027c](../zero-arcs/027c-nine-required.md).
Thus the ten cover at least **26 rays**.

A further consequence holds at twelve geometric bases on
30 rays. If an ordinary ray has four private mates and just
one extra neighbour y, then y must occur at least twice.
Deleting both bases through the ordinary ray loses five
rays and forces y to one on the remaining ten bases.

**Private targets.** At T = 12 suppose two bases are
predecessors at a private target. By 056bh §1 the ten
remaining bases force it to one, so they cover at least
26 rays. At n = 29 neither predecessor basis can be loose,
since the three rays there and the private source of the
other would all be lost. In fact one predecessor basis has
at most one private ray. At n = 30 if one predecessor is
loose the other has exactly one private ray. These statements
also hold for an indirect predecessor.

**Large multiplicity.** In 056bm §3 the nine bases away from
a ray of multiplicity r = T−9 in a ray-critical uncolourable
family on n ≤ 30 rays meet the perpendicular plane in at
most four bases by [024d](../single-centre/024d-five-untouched.md).
Thus at least 24+2r−n of its mates occur in other bases.

| T | r | At n = 29 | At n = 30 |
|---:|---:|---:|---:|
| 12 | 3 | ≥ 1 | ≥ 0 |
| 13 | 4 | ≥ 3 | ≥ 2 |
| 14 | 5 | impossible | 4 |

In the last entry there are precisely four such mates,
each occurring twice, and no extra neighbours. The thirteen-base
row is a numerical consequence only. The separate argument
of [057zi](../large-stars/057zi-thirteen-bases.md) excludes
fourfold rays altogether in that row.

## 4. A rank test after deleting three bases

At T = 12 remove three bases A,B,C. Let R be the union of
the remaining nine bases. In each removed basis choose one
private slot. Suppose the three chosen slots are pairwise
nonorthogonal. Let S be all their neighbours in R.

**If S lies in a plane, either |R| ≥ 23, or |R| = 22 and
the total residual multiplicity of S is at least five.**
Indeed a colouring giving S zero would extend to the original
system. Set all discarded slots to zero, then in each missed
basis use its chosen private slot. Each deleted basis lost a
private slot, so the remaining nine are exactly the geometric
bases on R. Use the theorem, and for |R| ≤ 21 select the
normal to the plane by 056bm.

In particular choose three private cubic sources in these
bases, with no mutual pair among them. If at least n−22 rays
are lost and the three targets are private, **all three targets
survive and are linearly independent**. A target that disappears
would leave at most two rays in S. The same test applies with
two private targets and one ordinary target. No assumption
that the three deleted bases are disjoint is needed.

For the predecessor sets of 056bh §2 a pair of nonmutual targets
whose predecessor union consists of three bases needs **23
residual rays** whenever their combined residual multiplicity
is at most four. Here the restoration argument is the one
in 056bh, since the two targets are automatically coplanar.

In particular suppose the two-basis predecessor sets form a
triangle on A,B,C. Use the three witnessing targets of 056bh.
Each pair of them has predecessor union A,B,C. At n = 29,30
at most one ray has multiplicity above two by
[056v](056v-two-nonorthogonal-high-stars.md). Thus at least two
witnesses have combined residual multiplicity at most four.
Each of A,B,C has at least two private sources. The three
bases lose at least six rays plus one for each loose basis.
This improves the 056bj bound to **no loose basis at 29
and at most one at 30** in the triangle.


## 5. Private targets at twelve bases on 29 rays

Apply the 26-ray bound of §3. Write p(A) for the number
of private slots of a basis A. For any private nonmutual
target with predecessor set {A,B},

    p(A) + p(B) ≤ 3.                                                (1)

Here are structural consequences.

**At most one path of two nonmutual arrows between private
slots.** Draw A → B when a private cubic source of A points
to a private slot of B. For this claim omit all mutual pairs.
In any path A → B → C the target in C has predecessors
A,B by 056bh. The incoming and outgoing slots of B differ,
so (1) forces p(A) = 1, p(B) = 2. Two such paths would give
intersecting predecessor pairs by 056bh. A basis cannot
take both roles since their private counts differ. A common
first basis has just one possible source. A common middle
basis has only one possible incoming arrow, since another
basis would supply a third predecessor at the final target.
That leaves just one slot for the outgoing arrow. Thus
the paths would coincide.

**At most two private nonmutual targets have two predecessors.**
First, the same pair cannot witness two different private
targets. Take the basis A with p(A) = 1. Its unique source
either points directly at a target also hit by B, or points
into a private slot of B and B points to the target. An
indirect step into A is impossible since its only private
slot would have to be both incoming and outgoing. The direct
and indirect alternatives are incompatible, since B cannot
point to one of its own slots. In the indirect alternative
p(B) ≤ 2 leaves just one outgoing slot.

If there are two distinct pairs, they share a basis A.
By 056bh §2 this basis needs two different private sources.
Hence p(A) = 2 and each partner has just one private slot.
Both pairs are direct since A has no incoming arrow at a
private slot by 056bh and neither partner has room for an
indirect step. A third distinct pair containing A would
require another private source in A. The only possible
other pair would consist of its two partners. That is
also impossible since they have already used their sole
sources on distinct targets that cannot lie in the other
partner. Indeed a target in the other partner would have
to equal its outgoing source, contrary to nonmutuality.

In particular, when two such targets exist, both receive
two direct arrows in a star with centre of private count
two and leaves of private count one.

## 6. Reproduction

Use the order-18 log `/tmp/k04` of 056bi. From this directory
run the [driver](twenty_two.py) with assertions enabled.

    python3 -B twenty_two.py --k04 /tmp/k04
    python3 -B twenty_two.py

The second command inserts [the group bound](group_bound.hpp)
into a temporary copy of the 056bj checker. Counts follow
the conventions of 056bj.

| h | k | Bare graphs | Search nodes | Covers | After minimality | Interval tests |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 346 | 890,275,728 | 5,324,017 | 5,323,497 | 908,215 |
| 2 | 3 | 114 | 3,682,865,437 | 39,479,550 | 39,446,172 | 5,936,293 |
| 2 | 4 | 30 | 4,664,985,278 | 46,108,356 | 45,958,649 | 5,018,606 |
| 3 | 3 | 404 | 803,700,185 | 17,723,914 | 17,620,491 | 3,685,745 |
| 3 | 4 | 110 | 3,503,995,810 | 55,704,668 | 54,837,697 | 8,746,152 |

No trial survives.
