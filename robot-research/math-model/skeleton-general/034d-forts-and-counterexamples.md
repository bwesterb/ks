# How many starting rays can a critical set need?

With the graph closure of [035](../one-generator/035-reconstructing-from-one-ray.md),
write k(B) for the least number of additional rays needed from a
base B. Only vertices of the system can be used along the way.
The following are **real** KS systems, each colourable after the
deletion of any one ray. We include all geometric pairs and bases.

| Rays | Bases | k(B) |
|---:|---:|---|
| 36 | 19 | Two on 11 bases, three on 8 bases |
| 44 | 25 | Three on every base |
| 60 | 34 | Six on every base |
| 66·2ʲ−6, j ≥ 0 | 36·2ʲ−2 | 9·2ʲ−3 on every base |

Thus no constant bound can follow from ray-criticality alone, even
when the frame can be chosen freely. **The question at order 29 or
30 remains open.** [034b](034b-six-starting-rays.md) gives six at
these orders. At the end we give small *abstract* graphs showing
some limitations of purely combinatorial arguments.

Run `python3 -B forts.py` here to check the first three rows, the
initial conditions for the general proof and the small graphs. The
[checker](forts.py) uses the Python standard library. It builds the
full graph from exact coordinates, testing distinctness as well as
orthogonality. For colourability it branches on a triangle still
needing a one, excluding the neighbours of every one already chosen.
Any variables still unset at success can be zero.

## Forts

A **fort** is a nonempty vertex set U such that each of its members
has at most one neighbour outside U. Starting outside U, closure by
two known neighbours can never enter U. Conversely if closure stops
short of the whole graph the unknown vertices form a fort. Therefore
k(B) is precisely the least size of a set meeting every fort disjoint
from B. Three disjoint such forts would force k(B) ≥ 3. For the
converse one should only demand that *every pair* of starts misses
some such fort.

## Examples at 36 and 44

The [moving 36 at an integral position](../../experiments/rigidity/moving36-whole.txt)
already disproves two for every base without a size restriction.
The exceptional bases in zero-based row indices are

    (0,3,8) (4,9,21) (5,11,24) (6,10,25)
    (6,14,26) (7,14,23) (12,32,33) (17,20,28).

For 44 take the [20-ray system F](../../experiments/minimal/set20.json)
and the [25-ray system P](../../experiments/forced-rays/always-1-on-25.txt).
In F the pole at index 19 is forced to zero. In P the pole at index
16 is forced to one. Both systems are colourable and in each, deleting
any nonpole ray allows the opposite pole value. Identify the poles
and avoid all other contacts by a rotation around their common axis.
This makes the system uncolourable. After a nonpole deletion the pole
values can be matched, and after deleting the pole we can restrict
colourings on the two sides. The checker tries starts in increasing
order up through three for each base in both examples.

## Recursive construction

Call F₀ = F. Given Fⱼ, make Fⱼ₊₁ by taking two copies with poles
a and b perpendicular, completing their frame with a new ray c,
and adjoining a new pole p perpendicular only to c. Thus we add one
base and one extra pair to the constraints of the copies.

These are real configurations. With a,b,c fixed, rotate the copies
independently about a,b. A nonpole sweeps an orbit spanning at least
its pole's perpendicular plane. Thus a nonpole cannot always be
orthogonal to another frame axis, nor can two independently rotated
nonpoles always be orthogonal, since two planes in three-space cannot
be orthogonal as subspaces. Coincidences can likewise be avoided.
All the unwanted equations are nonidentically zero trigonometric
polynomials, so finitely many can be avoided at once. Finally choose
p in the plane of a,b. Each old ray other than c forbids only
finitely many choices by equality or orthogonality.

Inductively each Fⱼ is colourable, its pole is forced to zero, and
deleting any nonpole ray allows the pole to be one. Indeed a = b = 0
forces c = 1, hence p = 0. Deleting a nonpole in a child allows
that child's pole to be one. Take the other pole and c zero, and p
one. Deleting a or b removes the frame requirement. Take c and the
remaining child pole zero. Deleting c leaves p free. In each case
the other child colours or their restrictions supply the rest.

Now put three copies of Fⱼ on the three poles of a common frame,
again avoiding all other contacts. This is uncolourable because
all three poles must be zero. Deleting any nonpole allows the
corresponding pole to be one. Deleting a pole removes the frame
requirement, and the two other poles can both be zero. The orders
and base counts follow from starting with 20 rays and 11 bases,
doubling and adding two rays and one base at each step, then
tripling and adding the final frame.

## Exact cost for every frame

Put r₀ = 2 and rⱼ₊₁ = 2rⱼ+1, so rⱼ = 3·2ʲ−1. For a single Fⱼ,
give the pole for free and count starts among the nonpoles.
Call a choice **successful** if it fills the copy given the pole.
Call it **blocked** if, without the free pole, it cannot even
reach any neighbour of the pole. Include any given base in both
closure tests. The pole itself lies on no base of Fⱼ.

We prove three assertions.

1. With no given base the minimum successful cost is rⱼ, and every
   successful choice at this cost is blocked.
2. With any base given, a successful choice costs at least rⱼ−2.
   At equality it is blocked.
3. With any base given, there is a successful choice of rⱼ−1
   starts that is *not* blocked.

The checker verifies these directly for F₀. In particular even
the pole together with a base never suffices, and every pair
successful from just the pole reaches none of its four neighbours
when started alone.

For the induction put r = rⱼ. Within each child, the only ray
with any outside contacts is its pole. Thus a successful global
choice must restrict to a successful choice in each child, where
its pole is given free. If the restriction is blocked and its pole
is unseeded, that pole can activate only after **both** other
members of the frame a,b,c. In particular two children in this
condition can never activate, even if c is known.

**No base.** The two children require at least 2r starts in all.
At 2r they are both blocked with unseeded poles. At 2r+1 we can
start a as well, obtaining c from a,p and then b. In any success
at 2r+1 at least one child is still blocked with unseeded pole.
The additional start cannot be c, which would leave both children
in that condition. Without p, reaching c would first require both
a and b, impossible since the blocked child needs c. This proves 1.

**Given base.** For the base a,b,c, exactly 2r starts are necessary
and sufficient, and c is known immediately. For a base inside the
first child, the two lower bounds give (r−2)+r = 2r−2. At equality
both children are blocked with unseeded poles. At 2r−1 at least one
remains so, and the same argument as above shows that success
requires c to be unknown without p. This proves 2.

For 3 use r−1 starts of the third kind in the first child, r in
the second, and seed b. Even without p we can reach a neighbour
of a inside its child, hence a using b, then c. This costs 2r.
The induction is complete.

In the final three copies the central frame costs 3rⱼ by 1. For a
frame inside the first copy, the three lower bounds add to 3rⱼ−2.
With at most one more start, at least two copies are still blocked
with unseeded poles. Neither of these poles can activate first.
Conversely use rⱼ−1 starts from assertion 3 in the first copy,
rⱼ in each other copy, and seed the pole of the second. Its
presence and an internal neighbour activate the first pole.
The third pole follows and all three copies fill. This gives
exactly **3rⱼ** for every base.

## Allowing auxiliary rays

The exact count above uses only the graph. Even if arbitrary
auxiliary common perpendiculars and arbitrary starting directions
are permitted, the same construction at generic angles still
requires an unbounded number of starts.

Fix the central frame as coordinates. With a pole fixed, F₀ has
one free rotation. For Fⱼ₊₁ with p fixed, choose c in p's
perpendicular plane, then a in c's perpendicular plane, then
the two independent child placements. This gives t₀ = 1 and
tⱼ₊₁ = 2tⱼ+2 free scalar parameters. They can be taken algebraically
independent over the algebraic numbers. Indeed each direction in
a plane can be specified by its slope in an orthonormal basis
constructed algebraically from the plane normal. For F₀ use the
direction of a fixed neighbour of the pole. The unused discrete
signs can be fixed on an open set avoiding all unwanted contacts.
Every parameter is recoverable algebraically from the labelled
ray coordinates, so the final coordinates have transcendence degree
at least 3tⱼ = 9·2ʲ−6.

The same lower bound holds in coordinates of any other base, since
we can normalize the central frame again algebraically. Each extra
real starting ray contributes at most two to the transcendence
degree. Cross products do not increase it. Thus generic placements
need at least ceil((9·2ʲ−6)/2) extra starts even under these rules.

## Exact coordinates for the finite check

The four coefficients in F are in increasing powers of t, where
t² = √2−1 and t > 0. The pole is v = (−t³,1,2t+t³) of squared
length u² = 1+6t². The eight coordinates used by the checker are
1,t,t²,t³ and their multiples by u. They are independent over ℚ.
Over ℚ(√2), neither t² nor u² is a square because each has a
negative conjugate. Nor is u²/t² = 7+√2 a square, since its norm
is 47. Squaring a+bt with a,b in ℚ(√2) now rules out u in ℚ(t).

Use the scaled reflection x ↦ (h·h)x−2(h·x)h with h = v−u e₀
to take v to the first axis. In each of three copies follow by

    (X,Y,Z) ↦ (dX,cY−sZ,sY+cZ),
    (c,s,d) = (3,4,5), (5,12,13), (8,15,17)

respectively, then cyclically move the first axis to the desired
place. For 44 identify the first copy's pole with P's first axis.
For 60 use all three copies. The checker also exhibits the six
starts for every base of the 60-ray example.

## Abstract graphs at 29 and 30

These graphs have no 4-cycle, have minimum degree at least three,
and are uncolourable but colourable after deleting any one vertex.
Their triangles and extra pairs are in `small_examples` in the
checker. They show that even connectivity and criticality leave
room for large k(B).

| Rays | Bases | Additional property | k(B) |
|---:|---:|---|---|
| 29 | 15 | | Four on 14, five on (0,1,14) |
| 29 | 15 | 3-connected | Three on 14, four on (0,1,14) |
| 30 | 15 | 3-connected | Two on 8, three on 7 |

One device for making a fort replaces an extra pair uv by two
triples a₀,a₁,a₂ and b₀,b₁,b₂. Add a₀b₀, ua₁, ub₁, va₂, vb₂.
This permits all assignments to u,v except u = v = 1, and the six
new vertices form a fort. The first 29-vertex graph uses this twice.
The second adds just the edge (17,23).

All three fail geometric tests. For the 29-vertex graphs the
checker embeds lib1 from the [Lean library](../../lean-unembeddable/Sines/Library/L0.lean),
and for the 30-vertex graph it embeds lib0. The maps are injective
on vertices and preserve all indicated edges. The corresponding
nonembedding results in that file exclude real placements.
