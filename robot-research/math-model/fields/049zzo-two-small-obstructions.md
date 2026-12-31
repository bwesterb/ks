# Two small obstructions in a family of 21 rays

**Theorem, partly computer-assisted.** Let X consist of at most
21 distinct real rays in dimension three. If some subset of
at most **fifteen** rays has no proper three-colouring, then
the entire family X admits a proper three-colouring after
a single deletion. There is no covering hypothesis.

In particular this holds when X contains Yu–Oh. The common
vertex which meets every obstruction must be in the given
small subset. Any failure of the common-vertex conclusion on
21 rays would thus require every obstruction to have at
least sixteen vertices.

## Proof

Use [049zzn](049zzn-common-vertex-through-twenty.md) through
order twenty. A counterexample at 21 must already be minimal
under induced subgraphs. As in 049zzn §1 it has minimum degree
three. Choose a smallest obstruction D. By
[049zzd](049zzd-uncovered-fifteen.md) we have D equal to
Yu–Oh or to the unique fifteen-ray example over the cubic
field. Both have unique faithful placements.

Apply 049zzn §2 with the same four rules for avoiding
squares. The following two additional tests reduce the work.

1. For either D, every exterior vertex has at most two
   neighbours in D. To verify this take the cross product of
   any pair of members of D. If it is outside D, it has
   exactly these two neighbours in D. For the cubic example
   this is checked in [critical_fifteen.py](critical_fifteen.py)
   using the dual of the two vectors in its diagonal metric.
2. In the Yu–Oh case, vertices with two neighbours in D are
   the twelve possible terminal completions, represented
   up to signed permutation by \((1,1,2)\). No two are
   perpendicular. With the 2 in the same coordinate, the
   term of absolute value 4 dominates. Otherwise the dot
   product is odd.

For Yu–Oh we also use the 24 automorphisms of its graph.
Find them by assigning distinct images of like degree and
checking all earlier adjacencies. Take the next neighbourhood
mask least under the subgroup preserving each preceding mask.
The interchangeability rule of 049zzn §2 can still be imposed.
A lexicographically least list under both groups satisfies
both tests, using one fixed total order of the masks.

| Size of D | Further rays | Lists | After peeling | Fail after every deletion | Survive intervals |
|---:|---:|---:|---:|---:|---:|
| 13 | 8 | 125,573,999 | 125,573,999 | 99,991 | 0 |
| 15 | 6 | 170,890,633 | 170,869,253 | 22,648 | 0 |

## Reproduction

Use geng, C++20 with assertions and Python with SymPy in
this directory. The order-21 test has no dependence on the
expensive order-eighteen graph stream beyond the earlier
theorem.

    c++ -O3 -std=c++20 critical_double.cpp -o /tmp/double
    python3 -B critical_double.py /tmp/double --21

The [driver](critical_double.py) calls the
[checker](critical_double.cpp) once per row above.
