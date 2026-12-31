# Extra pairs joining ordinary rays with ordinary mates

Take 29 distinct real rays covered by exactly twelve geometric
bases. Require all perpendicular pairs and all geometric bases.
Assume uncolourability and flatness, so every ray occurs once
(private) or twice (ordinary). Call two rays mates if they
share a basis. An extra pair is perpendicular with no common basis.

**Theorem, computer-assisted.** Suppose two ordinary rays form
an extra pair and each has an ordinary mate. Then **each has
exactly one ordinary mate and no other extra neighbour**.

Consequently among the ordinary rays having ordinary mates, the
extra pairs form a matching on ends of paths or branches, at rays
whose two bases contain respectively one and zero other ordinary
rays. In particular at [flat12 lines 26 and 30](../flat-data/flat12.txt#L26)
the total number E of extra pairs satisfies **E ≥ 27** by
[066c](066c-two-paths.md). All seven ordinary rays have ordinary
mates on those lines.

## 1. Fixing the frame

The family is ray-critical. Otherwise an uncolourable proper
subset retains at most eleven bases since every ray is covered.
This contradicts [056x](../base-types/056x-twelve-through-thirty.md).

Let x,y be a pair as in the theorem. Let k(v) count bases
containing a neighbour of v but missing v. Since a foreign basis
meets its perpendicular plane at most once,

    k(v) = #{ordinary mates} + #{extra neighbours}
           + #{ordinary extra neighbours}.

Thus k(x),k(y) ≥ 3 with equality giving the conclusion at that
end. By [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
both are at most four. Assume k(x)+k(y) ≥ 7.

Use the frame x,y,z where z is their absent common perpendicular.
Write Hᵢ for the plane normal to the corresponding axis. Four
bases pass through x or y. These give two pairs of non-axis rays
in H₁, two pairs in H₂, and none in H₃. Each remaining basis
is a side with one non-axis plane ray and two interiors, or
an interior triple. Interiors have no zero coordinates. Indeed
two non-axis rays in different coordinate planes cannot be
perpendicular. For two perpendicular rays in the same plane,
the third ray of their basis would be the corresponding axis.

With sᵢ the side count at Hᵢ, we have

    k(x) = 2+s₁,     k(y) = 2+s₂.

At least four bases are interior triples and their octant words
include all four possibilities by the unlisted frame test of
[056v §2](../base-types/056v-two-nonorthogonal-high-stars.md).
Hence, exchanging x,y if needed,

    (s₁,s₂,s₃) ∈ {(1,2,0), (1,2,1), (2,2,0)}.

At H₁ and H₂ at least one side uses a member of an existing
pair, since each axis has an ordinary mate. This leaves at most
one other side in each plane. Thus every unpaired plane ray
is private. If h counts occurrences of existing pair members
on the sides, there are exactly **5−h ordinary interiors**.
Indeed there are seven ordinary rays in total, including the
two axes and the h ordinary mates.

## 2. Checking the forms

Use [056av §§2–3](../base-types/056av-ordinary-interiors.md),
with two pairs per present axis, no pair for the absent axis
and the initial extra pair xy. The only axis permutation used
exchanges x,y. The [driver](ordinary_pair.py) tracks which
sides use opposite members of one pair. Repeated interior
occurrences must have equal octants. For the projection bound
at z, adjoin z at zero before applying
[051l](../connectivity/051l-quadrant-switches.md). This adds
no new untouched bases. The only new basis is xyz, since there
is at most one non-axis ray in H₃. In the actual extra pair
search z stays absent.

Run `python3 -B ordinary_pair.py` here with assertions enabled
and a C++20 compiler supporting the GNU vector extension.
The search checks 76,861 forms in 272,743,886 nodes, with no
unresolved leaves.
