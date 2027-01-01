# Fifteen interiors force a basis of interiors through order 32 in a critical system

Fix any orthogonal frame in real dimension three, even with
axes absent. Call rays off all three coordinate planes interior.
A side joins perpendicular interiors whose span contains an
axis. Its normal may be absent.

**Theorem, computer-assisted.** The ray-critical KS systems
with exactly fifteen interiors and no basis of interiors are
the following four, up to permutations and reflections of the
frame. There is no upper bound on the number of plane rays in
the hypothesis.

| Sides | Rays | Pairs | Bases | Coordinates |
|---:|---:|---:|---:|:---|
| 10 | 33 | 76 | 18 | [047g, first construction](../interior/047g-three-more-interiors.md) |
| 10 | 35 | 82 | 19 | [047g, last construction](../interior/047g-three-more-interiors.md) |
| 11 | 35 | 80 | 20 | [integer list](../interior/eleven_side_35.txt) |
| 11 | 37 | 85 | 21 | [integer list](../interior/eleven_side_37.txt) |

**Corollary.** For any uncolourable family of at most 30 rays,
every frame has at least sixteen interiors or contains a basis
among its fifteen interiors. Indeed pass to a critical subset.
By [047f](../interior/047f-fourteen-interiors.md) it retains
all fifteen in the equality case. In particular at a basis
x,y,z attaining d(x)+d(y)+d(z) = N−12, there is a basis each
of whose rays is nonorthogonal to **all three** of x,y,z.

## 1. Only six smaller forests

By [095b](095b-fifteen-interiors-need-four-trees.md),
[095c](095c-four-trees-and-fifteen-interiors.md) and
[095d](095d-five-trees-and-fifteen-interiors.md), ten or
more sides give exactly the systems displayed. All four have
no interior triple by those checks.

Every interior belongs to a geometric basis by criticality.
Since no such basis is entirely interior, the side forest
covers all fifteen vertices. Thus it has at least eight edges.
At eight there are seven components of orders at least two,
hence just one three-vertex path besides edges. At nine the
six component orders have total excess three over two each.
The possibilities for this excess are 3, 2+1 and 1+1+1.
At order five only the path and the tree with degrees 3,2,1,1,1
are allowed, since the maximum degree is three. At order four
there are the path and the claw.

## 2. Each remaining record contains the twelve Peres interiors

In the method of 095b the input G contains sides and edges of
interior triples. Thus it is exactly one of the six forests
below. Other perpendicularities between interiors are still
permitted in the subsequent search. Complete the planes, take
signed orders of coordinate ratios, then apply the logarithmic
and squared-cosine interval filters of 095d §1.

| Components besides edges | After logs | After intervals |
|:---|---:|---:|
| P₃ | 1,898 | 1,227 |
| Five-vertex tree of maximum degree three | 5 | 4 |
| Claw and P₃ | 15 | 11 |
| P₅ | 27 | 10 |
| P₃ and P₄ | 158 | 61 |
| Three copies of P₃ | 177 | 66 |

Apply the affine elimination of 047f §3 in units of log(√2).
For the first row the numbers fixing 12, 13, 14 and 15 rays
are 923, 255, 48 and 1 respectively. The other rows all fix
twelve. In **every** record these include a signed permutation
of the twelve interior rays of Peres 33. By
[047g](../interior/047g-three-more-interiors.md) there is no
critical system containing those twelve at fifteen interiors.
This proves the classification.

## 3. Replay

Use Python 3 with assertions. The first command checks the
six graph encodings by their tree degree sequences and the
[1,379 records](../interior/no_triple.xz). The second also
regenerates the records from the six forests, with the C++20
compiler requirements of 095b.

~~~bash
python3 -B no_triple.py
TMPDIR="$HOME/tmp" python3 -B no_triple.py --replay
~~~
