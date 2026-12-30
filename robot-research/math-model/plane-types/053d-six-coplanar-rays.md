# At least eight types at the six-ray minimum

**Theorem, computer-assisted.** For six coplanar rays S in a
finite real system in dimension three, an irredundant requirement
to hit S first occurs at **23 rays**. There are at least eight
inequivalent types at that size, even counting only examples in
which every pair type is full. As in
[053](053-coplanar-clauses.md) the type records which bit strings
on S extend to a colouring of the whole system, with all geometric
bases and perpendicular pairs imposed.

The lower bound is [053b](053b-five-coplanar-rays.md) with k = 6.
Here are eight examples. The first seven columns count allowed
strings of a given Hamming weight. The last column counts full
colourings, including different extensions of a single string.

| 0 | 1 | 2 | 3 | 4 | 5 | 6 | Strings | Colourings |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 6 | 11 | 18 | 8 | 0 | 0 | 43 | 88 |
| 0 | 6 | 12 | 18 | 8 | 0 | 0 | 44 | 94 |
| 0 | 6 | 13 | 18 | 8 | 0 | 0 | 45 | 90 |
| 0 | 6 | 14 | 18 | 8 | 0 | 0 | 46 | 88 |
| 0 | 6 | 14 | 18 | 9 | 0 | 0 | 47 | 98 |
| 0 | 6 | 15 | 18 | 8 | 0 | 0 | 47 | 94 |
| 0 | 6 | 11 | 19 | 12 | 3 | 0 | 51 | 90 |
| 0 | 6 | 15 | 19 | 12 | 3 | 0 | 55 | 95 |

The first two columns are the definition of irredundancy in 053.
Since the seven weight counts differ between any two rows,
permuting the marked rays cannot identify these types.

## Exact existence from short coordinate lists

The [data](six.txt) contain eight blocks. Each starts with a row
of 24 adjacency masks, bit j of mask i meaning i ⟂ j. The
auxiliary pole 23 is perpendicular to precisely the marked rays
17 through 22. The next 24 rows give approximate unit vectors
as integers in units of 10⁻¹².

The [checker](six.py) certifies an exact graph for every block.
Keep vertices 0,1,17 fixed as standard coordinate axes. The other
21 vectors supply 63 scalar variables. Use the equations for
squared lengths one and inner products zero on all given edges,
omitting the equations involving only fixed axes. These form a
square polynomial system F with Jacobian J at the supplied point z.

With the maximum norm, using the row-sum norm for matrices, the
checker verifies over the rationals

    ‖F(z)‖ < 10⁻¹¹,       ‖J⁻¹‖ < 200.

On the box ‖h‖ ≤ r = 10⁻⁸, the quadratic remainder Q in
F(z+h) = F(z)+Jh+Q(h) consists of scalar products in three
coordinates. Hence ‖Q(h)‖ ≤ 3r² and its Lipschitz constant is
at most 6r. Thus the map

    h ↦ −J⁻¹ (F(z)+Q(h))

takes the box to itself and is a contraction. Its fixed point
gives exact unit vectors with every required perpendicularity.
For every nonedge the absolute scalar product at z lies strictly
between 10⁻⁶ and 1−10⁻⁶. The change is at most 6r+3r² since
all supplied coordinates have absolute value at most one.
Consequently no extra perpendicularity or coincidence can arise.

Delete 23 and run the same colouring computation as 053. This
gives the table and confirms the pair projections. Reproduce
from this directory with `python3 -B six.py`, assertions enabled.

The graphs were found among the seventeen-active-ray cases of
[030c](../active-extension/030c-eighteen-nonorthogonal.md).
Only the examples enter the existence argument. No completeness
claim is made for this list.
