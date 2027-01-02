# Nine sides among fifteen interiors force one interior triple

Fix any orthogonal coordinate frame. An interior ray is one off
all three coordinate planes. A side joins two perpendicular
interiors whose span contains an axis, whether or not the
common normal of the pair belongs to the system.

**Theorem, computer-assisted.** Every ray-critical KS system
with exactly fifteen interiors and nine sides has exactly one
interior basis. There are just **two** possibilities up to
signed permutation of the coordinates, E and F of
[095f](095f-one-interior-basis.md), of orders 34 and 35.

Thus at fifteen interiors in a ray-critical system through 32
there are at most **eight sides**. The side forest has at
least seven components counting isolates. Through order 30
this also holds without criticality, by passing to a critical
subset. It must keep all fifteen interiors by
[047f](../interior/047f-fourteen-interiors.md), and sides
depend only on those interiors and the frame.

At any basis x,y,z of an uncolourable family of order N ≤ 30
attaining d(x)+d(y)+d(z) = N−12, the number of bases entirely
nonorthogonal to x,y,z is at least

    max(2, T − 6 − r(x) − r(y) − r(z)),

where T counts all geometric bases and r counts their uses of a
ray. Indeed there are exactly fifteen interiors, and just
r(x)+r(y)+r(z)−2 bases meet the three axes. Each further
basis with a plane ray requires its own side. The bound two
is 095f.

## Calculation

Use the graph G and the plane completion of
[095b](095b-fifteen-interiors-need-four-trees.md). The graph
keeps all sides and all three edges of each interior basis.
Every interior belongs to a basis by criticality so G has no
isolated vertex. Other right angles among interiors are
allowed by the subsequent search. The root test, orders,
logarithmic relations and interval obstructions are unchanged
from [095d](095d-five-trees-and-fifteen-interiors.md).

| Stage | Count |
|---|---:|
| Graphs G | 3,854,756 |
| After roots | 3,833,525 |
| Octant assignments | 8,738,895,762 |
| Orders | 479,987,099 |
| Search leaves | 38,958,223 |
| After logs | 1,538,052 |
| After intervals | 1,029 |

In the last line the complete multiset is precisely the union of

* the 152 nine-side records with no interior triple from
  [095e](095e-fifteen-interiors-need-a-basis.md),
* the 877 nine-side records with one triple from 095f.

A graph with g interior triples here has 9+3g edges. There
are **no survivors** with g ≥ 2. At nine sides the first
list gives no critical system and the second gives E and F.
For more sides use 095b–d, which leave none through order 32.

To check the enumeration use [side_order.py](side_order.py)
with Python 3 and a C++20 compiler supporting unsigned 128-bit
integers. This is a long run. It compares all 1,029 records
including multiplicities to the earlier files. The original
run split the post-root list into consecutive batches of 6,000
and a final batch of 5,525. Regenerating the post-root list
with the public programs gave bytewise equality.

    TMPDIR="$HOME/tmp" python3 -B side_order.py --sides 9
