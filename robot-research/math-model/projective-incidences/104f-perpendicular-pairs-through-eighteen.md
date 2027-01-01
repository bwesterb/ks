# Exact maximum numbers of perpendicular pairs through 18 rays

Let M(n) be the largest number of unordered perpendicular pairs
among n distinct real rays in dimension three. No covering or
colouring assumption is imposed.

**Theorem, computer-assisted.** The following values are exact.

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| M(n) | 0 | 1 | 3 | 4 | 6 | 7 | 9 | 11 | 13 |
| n | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
| M(n) | 16 | 18 | 21 | 24 | 26 | 28 | 31 | 33 | 36 |

In particular **19 is the first order with more than 2n pairs**.
The [MathOverflow question on orthogonal pairs](https://mathoverflow.net/questions/214548/maximal-number-of-pairs-of-orthogonal-vectors-in-a-set-of-n-vectors-in-mathb)
asks about this proposed bound for noncollinear vectors. The
incidence argument in the answers explains the asymptotic failure.
Here we find the first failure and a small exact witness.

Use these numbers also on induced subgraphs, for example on
either side of a cut in a prospective KS system. The checks
through 18 use a graph generator of order **at most twelve**.

## 1. Two lists of integer vectors

One ordered list attains **every entry of the table**, by taking
prefixes. The first thirteen are the Yu–Oh rays.

    (1,1,0)    (1,-1,0)  (0,0,1)    (1,0,0)   (0,1,0)
    (1,1,-1)   (1,0,1)   (1,0,-1)   (1,-1,1)  (0,1,1)
    (1,1,1)    (0,1,-1)  (1,-1,-1)
    (2,-1,1)   (1,-1,-3) (1,-2,1)   (2,1,0)   (1,-2,-1)

For 39 pairs on 19 rays take the following list.

    (0,0,1)    (0,1,-1)  (0,1,0)    (0,2,1)   (1,-2,-2)
    (1,-2,1)   (1,-1,0)  (1,0,-1)   (1,0,0)   (1,0,2)
    (1,1,-2)   (1,1,1)   (1,2,0)    (2,-4,-1) (2,-1,-1)
    (2,-1,2)   (2,0,1)   (2,1,0)    (2,2,-1)

Appending the following in order gives **3n−18 pairs** at
each of the next seven orders.

    (1,-2,4)   (4,1,-2)  (2,-1,-4)  (5,2,2)
    (4,4,1)    (2,-3,-2) (4,-2,7)

## 2. Two tests of a graph

A pair of distinct rays has a unique common perpendicular.
Hence the graph has no four-cycle, even with chords. This
suffices for the first thirteen upper bounds.

We also use the determinant signs of
[057zzaf §4](../large-stars/057zzaf-ten-bases-twenty-five.md).
Give the rays arbitrary oriented unit representatives. For each
two-edge path u,i,j introduce a sign for det(u,i,j). It is
nonzero because u and j are distinct and both perpendicular to
i. Reversing the path negates it. For each walk u,i,j,v with
u distinct from j and v distinct from i,

    u·v = det(u,i,j) det(i,j,v).

Indeed only the components along the unit vector i × j
contribute. Thus the product signs agree across all walks
with the same unordered endpoints. At u = v the product
is positive. Use one bit per unordered pair at distance two
along a path, even if the pair itself is an edge. Code negative
signs by one and check these linear equations modulo two.

Both tests remain necessary after deleting arbitrary edges.
This lets us disprove an upper-bound violation by checking
graphs with **exactly one** edge over the bound.

## 3. Removing a large neighbourhood

Work up the table. At order n take m = M(n)+1 using the
proposed entry. In a counterexample of exactly m edges the
minimum degree is at least δ = m−M(n−1), by deleting a
vertex. At n = 13 this requires minimum degree four and
there are only 25 edges. For the next five orders the lower
bounds on the minimum degree are 3, 3, 4, 3, 4.

Take a vertex p of maximum degree d. Then

    ceil(2m/n) ≤ d ≤ floor((n−1)/(δ−1)).

For the upper bound, the other neighbours of members of N(p)
are disjoint lists on n−1 vertices. At average degree d we can
use δ = d. The graph on N(p) is a matching with a edges.
Let H be the graph on the r = n−1−d remaining vertices. Each
of them sees at most one vertex of N(p). If b vertices do so,

    e(H) = m−d−a−b,          d(δ−1)−2a ≤ b ≤ min(r, d(d−1)−2a).

H has minimum degree at least δ−1. In particular

    e(H) ≥ max(m−(n−1)−floor(d/2), ceil(r(δ−1)/2)).

Generate H first. For orders one to nine take all graphs
without four-cycles. At orders ten, eleven and twelve keep only
those with at least 13, 15 and 18 edges respectively. This
suffices by the displayed bound. Use the minimum-degree
extension in [034b](../skeleton-general/034b-six-starting-rays.md).
When a graph has e edges, deleting a vertex of least degree
leaves at least e−floor(2e/n) edges, increasing weakly with e.
Thus every required parent was retained. Check the maxima at
orders through twelve at the same time.

Regard the vertices of N(p) as labels for H. For each possible
a, pair the first 2a labels, then assign b vertices of H one
label each. Impose all degree bounds. Vertices of H with a
common neighbour may not receive the same label. Adjacent
vertices may not receive paired labels. These rules exclude
the new four-cycles, since any such cycle away from p contains
either one label or two adjacent labels. A cycle through p is
excluded by the matching and the single-label rule.

Process the vertices of H in a fixed order. The next unused
unpaired label can be taken in order, and so can the next
unused matched pair. Its two positions can be put in order of
first use. No identification of graphs produced from different
choices of p or from symmetries of H is required.

## 4. Replay

Run `python3 -B dense.py` in this folder with Python 3.10 or
later and assertions enabled. [dense.py](dense.py) checks the
coordinates, the generation thresholds and both graph tests.
The retained graphs H at orders ten to twelve number 928,
4,094 and 6,934. Here are all nonempty final counts.

| n | m | d | Rooted graphs checked | Passing signs |
|---:|---:|---:|---:|---:|
| 14 | 27 | 4 | 3 | 0 |
| 15 | 29 | 4 | 131 | 0 |
| 15 | 29 | 5 | 20 | 0 |
| 16 | 32 | 4 | 3 | 0 |
| 17 | 34 | 4 | 41 | 0 |
| 17 | 34 | 5 | 6,788 | 0 |
| 17 | 34 | 6 | 505 | 0 |
| 18 | 37 | 5 | 184 | 0 |

As a cross-check I also generated the graphs H with nauty
geng and assigned the labels with a separate C++ search, using
a variable order. The final counts agree in every row.
