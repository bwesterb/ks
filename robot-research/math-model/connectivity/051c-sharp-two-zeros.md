# Exactly twenty real rays to forbid 00

**Theorem, computer-assisted lower bound.** For any two specified
distinct rays in a set of at most 19 real rays in dimension three,
there is a colouring giving both zero. There is a system on **20**
rays with a nonorthogonal boundary pair of type {10,01,11}. The
two boundary rays have absolute normalised inner product 2/11.

This sharpens item 3 in [051](051-cuts-and-types.md). We impose all
orthogonal pairs and all bases. The lower bound therefore also
applies to any sublist of constraints.

## The example by hand

Use r = √2 and the following unnormalised vectors. The last two
rays 17 and 18 are the boundary.

| i | vector | i | vector |
|---:|:---|---:|:---|
| 0 | (1,0,0) | 1 | (0,−r,3) |
| 2 | (0,1,0) | 3 | (−r,0,3) |
| 4 | (0,0,1) | 5 | (1,1,0) |
| 6 | (0,−r,1) | 7 | (0,1,r) |
| 8 | (−r,0,1) | 9 | (1,0,r) |
| 10 | (−1,1,r) | 11 | (−1,1,−r) |
| 12 | (−3,−1,−r) | 13 | (−1,−3,−r) |
| 14 | (r,r,−1) | 15 | (−3,2,−r) |
| 16 | (−2,3,r) | 19 | (1,−1,0) |
| 17 | (0,3,r) | 18 | (3,0,r) |

The eleven bases are

    0 1 17      2 3 18     0 2 4      4 5 19      5 10 11
    0 6 7       2 8 9      6 10 12    8 11 13
    7 14 15     9 14 16

and the remaining perpendicular pairs are

    1 13      1 16      3 12      3 15      14 19.

Suppose 17 and 18 are zero. Choose one ray in each of (0,1) and
(2,3). If 0 is selected, 3 is selected too. This gives zeros on
4,6,7,12,15 and ones on 10 and 14. Consequently 5 and 19 are
zero, emptying the base (4,5,19). The same contradiction follows
from selecting 2 by swapping the first two coordinates.

This leaves 1 and 3 selected. Then 12,13,15,16 are zero, 4 is one
and 5 is zero. Rays 7 and 9 have equal values, each complementary
to 14. Rays 6 and 8 therefore have equal values, so 10 and 11 have
equal values as well. This contradicts the base (5,10,11).
The exact checker verifies the graph and finds 20 colourings with
all three remaining boundary patterns realised.

The construction comes from a 17-active-ray obstruction in
[030c](../active-extension/030c-eighteen-nonorthogonal.md).
The common perpendicular v = (−r,−r,3) of the boundary pair is
also perpendicular to 19. It is absent from the example. Adjoining
it makes v forced to zero, while leaving the boundary type unchanged.
The extra contact 14 with 19 matters. Without it the first branch
above could use 19.

## Minimality

Assume a pair forbids 00 on at most 19 rays. Let v be its common
perpendicular and adjoin v if absent. In either case v = 1 is
impossible. Call the k rays in its perpendicular plane horizontal,
and the remaining m other rays active. We have k ≥ 2 and k + m ≤ 19.

As in [051b](051b-twenty-three-on-one-side.md), take a smallest
contradictory active subset for the choice v = 1. Use every active
triangle and require one endpoint of every active edge with a
horizontal completion **present**. For this reduction we do not
adjoin any extra horizontal ray. By [028](../active-rays/028-fifteen-active-rays.md)
the subset has size at least 15.

* At size 15 the four required horizontal completions are distinct,
  by [028b](../active-audit/028b-context-search-and-rigidity.md).
  Thus m = 15, k = 4. With v zero any one of these four rays can
  be the sole horizontal one by 051b §3. Choose a ray outside the
  specified pair.
* At size 16 the five required horizontal completions are distinct
  by [030](../active-extension/030-seventeen-nonorthogonal.md)
  and the twenty interval tests of 051b §1. This exceeds the budget.
* At size 17 we have m = 17, k = 2. We check that no such
  contradiction uses only two horizontal labels.

For the last check use the 1,386 graph representatives before the
depth-34 test of 030c. Its enumeration keeps all active triangles
and permits an arbitrary matching of retained pair contexts.
It applies when only some geometric pairs spanning v have their
horizontal completions present. Assign each retained pair to one
of two actual horizontal labels. Up to swapping labels, the last
pair can use the first label. Within either group, endpoints cannot
have a common active neighbour since they already share the
horizontal neighbour. An edge between two different pairs of the
same group is also impossible, since each endpoint has only one
orthogonal partner in its plane with v.

For each remaining assignment add the two labels, their contacts
with the grouped endpoints and their contacts with v. There is
no need to impose any relation between the two labels. The 98
graphs all fail the squared-cosine interval test at depth one.
This finishes the lower bound.

## Reproduction

Verify 028b and 030 and use the order-17 enumeration logs of 030c.
With Python 3.10 or later and a C++17 compiler, from this directory run

    python3 -B two_zeros.py /tmp/ks-ctx17

The [checker](two_zeros.py) also accepts the five split logs in
order. It uses exact arithmetic for the example and the order-15
case, the order-16 distinctions of 051b and the 98 exclusions just
described.
