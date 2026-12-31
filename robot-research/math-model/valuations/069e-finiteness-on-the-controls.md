# Finite placement spaces on 21,153 recorded graphs

**Result, computer-assisted.** For every one of the 21,153
labelled graphs in [this graph6 file](real46.g6.xz), the set
of faithful real placements by distinct rays in three dimensions
up to rotation is **finite**. All their perpendicularity graphs
are uncolourable. This checks all possible faithful placements
of each graph, including ones unrelated to the coordinates from
which the graph was extracted.

The source is the collection studied in
[round 17 §1](../../notebook/17-motions-and-left-field.md), on
31–46 rays. As there, it is a highly selected collection.
Earlier tests there concerned motions at the given positions.
The graph6 stream was made by the balance agent's
`R2/mk46.py` from `agents/minimal2/real46.npz` in the
local results archive. The extraction uses unit vectors and
absolute product below 10⁻⁹. From the graph file onwards all
the checks here are exact. They do not prove that the numerical
coordinates realise the graph. The file avoids any dependency
on that archive for reproduction.

Finiteness rules out a continuous motion through distinct
shapes. It still allows several isolated placements and
infinitesimal flexes. It does not settle rigidity for a new
minimum graph. The [36-ray motion](../fields/049c-arbitrary-fields-and-a-motion.md)
is outside these data. Its graph has neither of the starting
configurations used here.

## 1. Three scalar parameters

Run the test of [069d](069d-polygons-and-motion.md) first.
For a graph with no generating four-ray path, find an edge a,b,
two further neighbours u,w of a and one v of b. Require each
of these three neighbours to lie on just its specified side
of the edge. Require their five vertices to generate the
whole graph by common perpendiculars. The two neighbours u,w
cannot be adjacent, since otherwise u,a,b,v would already
generate.

In a faithful placement choose a,b as the first axes. Each
of u,w,v has exactly two nonzero coordinates. Scale the axes
as in 069d to write

    D = diag(A,B,1),     a = (1,0,0),    b = (0,1,0),
    u = (0,1,1),   w = (0,t,1),   v = (1,0,1),    A,B > 0, t ≠ 0.

Each remaining ray is obtained from known rays s,r as
(Ds) × (Dr). We can cancel the full polynomial gcd of the three
components since the vector before cancellation cannot vanish
at a distinct placement. Test any excess edges by dot products
in D. Remove monomial factors in A,B,t from those equations.

Two possible certificates suffice for these inputs.

* **Sign.** An equation with a single coefficient sign after
  fixing the sign of t rules out that sign. Possibly different
  equations rule out the two signs.
* **Finite.** Require that at least one equation has, as a
  polynomial in t, a coefficient with a single sign in A,B.
  Thus every fibre over positive A,B is finite. Project to
  the A,B plane by keeping equations independent of t and by
  forming pairwise resultants in t of equations involving t.
  Every solution satisfies each resultant, even if a leading
  coefficient happens to vanish. Indeed the common finite root
  makes the Sylvester matrix singular by evaluation on its
  vector of powers. Drop identically zero projections and
  remove monomial factors. As soon as the gcd of some of these
  projections has no positive zero, the only possible common
  positive zeros form a finite set. Divide out that gcd and
  apply the coprime-polynomial argument of 069d §2, using the
  whole list in Bézout's identity. To prove the gcd nonzero
  throughout the positive quadrant, it suffices to check a
  single coefficient sign on it or on each of its factors.

This test deliberately allows the projected solutions to fail
other requirements. An upper bound of a finite set suffices.

## 2. Allowing extra right angles

**The result still holds if additional perpendicularities are
allowed**, provided distinct labelled rays remain distinct.
The four-ray test already permits them. In §1, if v became
the third axis, all five starting rays would be in the closed
perpendicular neighbourhood of a. This persists under common
perpendiculars and would colour the system. The same argument
applies if u and w both lie in the neighbourhood of b, and
distinctness already prevents them both being the third axis.

If u becomes the third axis, adjoin the edge ub. The path
w,a,b,v now generates, since a and b recover u. The case w
is symmetric. If the proposed edge closes a four-cycle, discard
it immediately. No two distinct real rays have two distinct
common perpendiculars. Otherwise rerun 069d on the augmented
graph. These are all exceptions since u,w,v cannot become
one of the two present axes.

## 3. Counts and reproduction

[no_motion.cpp](no_motion.cpp) verifies the uncolourability
assumption by branching on an unhit basis with fewest available
choices. It checks the absence of four-cycles. It then uses
the tests of 069d. For five-ray starts
[three_parameters.py](three_parameters.py) tries the cheaper
expressions first. Its limits on expansion and retries can
give an unknown result. There were **no unknowns** on these
inputs. The limits are not used in any implication.

| Input | Four-ray start | Five-ray start | Sign contradictions among five-ray starts | Finite by projection |
|---|---:|---:|---:|---:|
| Recorded 31–46 | 20,883 | 270 | 0 | 270 |
| Order 28 | 152,519 | 1,472 | 397 | 1,075 |

Of the 20,883, the respective counts for codes 2,3,4 in 069d
are 15,417, 5,281, 185. For order 28 see 069d, including its
twelve second-pass cases. The order-28 graphs were already
excluded. The point of that row is to measure the applicability
of the test. The sign counts refer to the open parameter chart.
With additional edges the separate check of §2 must also be made.

The 31–46 file gives 40 cases for §2, all finite by 069d,
with codes 2,3,4 occurring 23,15,2 times respectively. On the
order-28 file there are 14 such cases, 13 impossible by sign and
one finite by code 4.

Reproduce from this directory. Keep C++ assertions enabled.
Python dependencies are SymPy for the twelve cases and
python-flint for three parameters, tested with 1.14.0 and
0.9.0 respectively.

    g++ -std=c++20 -O3 no_motion.cpp -o /tmp/no-motion
    xz -cd real46.g6.xz | /tmp/no-motion >/tmp/rest46
    gzip -cd ../../data/order28/candidates.g6.gz | /tmp/no-motion >/tmp/rest28
    python3 -B path_polynomials.py </tmp/rest28
    for n in 46 28
    do
        python3 -B three_parameters.py </tmp/rest$n >/tmp/exception$n
        /tmp/no-motion </tmp/exception$n
    done

Check the counts on standard error. The final runs of no_motion
have empty standard output. The decompressed 31–46 file has
SHA-256

    87caab90ecbb347a601ce0989fd5fcbf5c5317f6d98c5364b6203ade44920e96

The moving example of 049c has 36 vertices and 79 edges.
On its graph the generator function in
[path_polynomials.py](path_polynomials.py) has no outputs with
two or three starts beyond an edge. A graph may fail to have
such a start without having any motion.
