# The 35 covered obstructions on eighteen rays

Use all perpendicularities and all bases of distinct real
rays in dimension three. A proper three-colouring gives
different labels to the ends of every perpendicular pair.
A KS colouring is an independent set hitting every basis.

**Theorem, computer-assisted.** On eighteen rays covered by
bases, exactly **35 graphs** fail proper three-colouring,
up to isomorphism. Of these, 31 contain Yu–Oh and four
do not. The latter four have rigid geometry with irrational
squared cosines, two with field ℚ(√5),
one quadratic with field ℚ(√2), and **one cubic**.

More precisely the four fields of squared cosines are
ℚ(√5), ℚ(√2), ℚ(u), ℚ(√5), in the order of §2,
with 2u³ + 2u² − 3u − 2 = 0 and u positive.

**Weighted form.** On any family of at most **eighteen**
rays, coverage optional, there is a distribution on KS
colourings selecting each ray with probability at most
**2/5**. For a multiset of five marked rays one can select
at most one mark unless the marks and seventeen of the rays
form precisely the exception in [073b](073b-five-marks.md).
Conversely that subsystem suffices to force two selections
on the marks.

## 1. The Yu–Oh cases

Repeat [073](073-seventeen-to-need-four.md) through
order 18. The new row is

| Rays | Covered square-free graphs | Fail proper three-colouring | Survive depth 12 |
|---|---:|---:|---:|
| 18 | 67,174,715 | 963,140 | 77 |

These are all the labelled representatives in
[colourings18.txt](colourings18.txt), one per graph, before
the bar on each line. Each entry is a neighbour mask with
vertex i represented by bit i. Use zero-based indices for
both rows and vertices below.

In 31 rows one can embed the entire Yu–Oh graph. In 41
others one can embed it with just one pair of face diagonals
missing. Section 3 of 073 forces that missing perpendicularity,
excluding all 41. It also fixes the positions of the thirteen
Yu–Oh rays Y in the 31 full rows. Starting from Y, take cross
products whenever a new ray has two known neighbours.

| Graphs | New positions beyond Y |
|---:|:---|
| 15 | Five permutations of (1,1,2), with signs |
| 9 | Three such rays and signed permutations of (1,2,3) and (1,4,5) |
| 7 | Three such rays and a free perpendicular pair at a body diagonal |

Every generated position is distinct and gives exactly the
specified contacts within the generated part, by integer dot
products. In the last row the two remaining rays are adjacent
to one another and to just the same one body diagonal. A
generic angle in the perpendicular plane works, since each
forbidden extra coincidence or perpendicularity excludes at
most finitely many angles. The other 24 rows are rigid.

## 2. Four new rigid graphs

There are five rows left to analyse. In each, start with
four labelled rays a,b,r,s with a perpendicular to b and r,
and b perpendicular to s. The remaining two cross pairs
a,s and b,r are nonorthogonal. In suitably scaled axes
the four representatives and the metric are

    a = (1,0,0),    b = (0,1,0),    r = (0,1,1),    s = (1,0,1),
    Q = diag(x,y,1),                 x,y > 0.

Indeed r and s each have two nonzero components, allowing
the first and second axes to be scaled separately. Every
other vertex is reached by taking the Q-perpendicular to
two known rays. Use the polynomial coordinates given by
the ordinary cross product multiplied by diag(y,x,xy).
Divide out the common polynomial factor. It cannot vanish
at a distinct real placement because the undivided vector
is nonzero there.

Each further required contact gives a polynomial in x,y.
Remove monomial factors and compute the lexicographic
Gröbner basis over ℚ. The table gives generating equations
for the resulting ideals and the positive branches.

| Row | a,b,r,s | Equations, each set to zero | Positive branch |
|---:|:---|:---|:---|
| 6 | 1,2,7,9 | x−y, y²+y−1 | x=y |
| 59 | 0,1,3,6 | 8x²−y−3, 8xy−8x+y²+4y−5, (y−1)(y+1)² | y=1, 2x²=1 |
| 71 | 0,1,4,5 | xy−1, 2y³+2y²−3y−2 | x=1/y |
| 72,73 | 0,2,3,12 | x²+y−2, y²−y−1 | y=x+1, x²+x=1 |

There is a unique positive solution on each row. The cubic
has one sign change, changes sign on the positive half-line
and has no rational root. Thus reducing modulo the indicated
branch is exact field arithmetic, as for the irreducible
quadratics. All squared lengths and all two-ray Gram
determinants are nonzero. All required dot products vanish.
The sole extra zero dot product is (9,17) on row 72, which
excludes that row. This proves existence and uniqueness on
the other four rows. The squared cosines of a,s and b,r
are x/(1+x) and y/(1+y), so the field is exactly ℚ(x,y).

## 3. Colourings and five marks

On a properly three-colourable family sample a colour
uniformly. Otherwise use the lists of colourings after
the bars in the same data file, sampling entries uniformly
and keeping repetitions. A colouring is given by the mask
of its ones. For the 35 geometric rows the check gives

| Number of graphs | List length | Maximum times any ray is selected |
|---:|---:|---:|
| 27 | 8 | 3 |
| 3 | 13 | 5 |
| 2 | 11 | 4 |
| 1 | 17 | 6 |
| 2 | 5 | 2 |

The first four bounds are strictly below 2/5. For five
marks the expectation is then less than two. In the last
two cases enumerate all multisets of five marks and all
colourings. Only one multiset per graph forces two selections.
On row 2 it is (6,8,10,12,17), on row 32 it is
(1,10,13,15,17). In each case deleting one unmarked ray
recovers precisely the marked 17-ray example of 073b, by
marked graph isomorphism.

For families with uncovered rays set those rays to zero
and apply 073b to the rest. If even one mark is uncovered
the expected count is at most 8/5. This proves the theorem.
The same reasoning applies to shorter lists of constraints
for the upper bound on selection probabilities.

## Reproduction

From here, using Python with SymPy and assertions enabled,
run `python3 -B eighteen_colours.py` for the classification,
field arithmetic and colouring witnesses given the 77 rows.
The full enumeration feeds the same check as follows.

    c++ -DKS_ENUM18 -std=c++20 -O3 -march=native ../connectivity/low_degree_mates.cpp -o /tmp/cogen18
    c++ -std=c++20 -O3 covered_colours.cpp -o /tmp/col18
    /tmp/cogen18 --list 18 | /tmp/col18 > /tmp/bad18
    python3 -B eighteen_colours.py /tmp/bad18

The enumerator can use several GB of memory. The optional
file argument checks the entire survivor list against the
saved masks. The classification and probability certificates
in [eighteen_colours.py](eighteen_colours.py) require no
linear programming solver.
