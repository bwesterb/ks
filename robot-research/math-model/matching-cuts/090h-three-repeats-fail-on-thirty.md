# Three repeats fail even inside a flat system on thirty rays

**Theorem, explicit construction.** In
[090g](090g-nine-bases-in-paths-and-cycles.md) the four
repeated rays cannot be replaced by three. Equivalently, the
eighteen-ray bound on the available support is sharp. The
example comes from **two choices in a flat system on 30 real
rays with 13 geometric bases**. There is no full basis and
no extra perpendicularity between twice-used rays. The
two choices meet four bases and leave five marks on the
other nine, yet can reach only eleven of the thirteen.

The system has a unique placement up to isometry. Its
squared-cosine field is ℚ(√2), but the directions have
**no placement over any totally real number field**. One
fourth root of two suffices.

This is a test of a local extension rule. The whole system
is colourable, and its last four rays have degree two.

## 1. The construction

Use homogeneous coordinates (a,b,c) in the positive metric
diag(1,1/√2,1). Ordinary Euclidean coordinates are
(a,b/⁴√2,c). Put s = √2. Write N(u,v) for the common
normal in this metric, computed by multiplying the second
entry of the usual cross product by s. In the following
table the row number denotes the ray.

    0    s, 2−s, 0          10    s, 2, s
    1   −2−s, 2, 2+s        11    s, 2, −s
    2    s−2, 2, −s         12    2+s, −2, s
    3    s, 2+s, 0          13    0, 1, 1
    4    s, −2−2s, −s       14    1, 0, 0
    5    2, −4−s, 0         15    0, 0, 1
    6   −1−2s, −2, 3+3s     16   −1, 0, 1
    7    6+5s, 4+2s, 4+3s   17    1, 0, 1
    8    1, −1, 0           18    0, 1, 0
    9    s, 2, −2−s

Complete in the following order.

    19 = N(1,2)       20 = N(3,15)      21 = N(4,17)
    24 = N(20,21)     22 = N(0,24)      23 = N(0,22)
    25 = N(19,23)
    26 = N(20,24)     27 = N(21,24)     28 = N(19,25)     29 = N(23,25)

There are exactly thirteen bases.

    0 22 23      1  2 19      3 15 20      4 17 21
    5  6  7      8  9 10     11 12 13
    14 15 18    16 17 18
    20 24 26    21 24 27     19 25 28     23 25 29

The graph of bases is a six-cycle, a four-vertex path and
three isolated vertices. The 18 further perpendicular pairs are

    0  2      0  4      0 15      1  3      1 17      2 10
    2 13      3 12      4  9      5 15      6 12      7  9
    8 11      8 15     10 16     11 17     13 14     22 24.

Check by dot products, or run `python3 -B nine_sharp.py`
from this directory. The [checker](nine_sharp.py) works in
ℤ[√2] with the metric scaled by two. An independent set
meeting all thirteen bases is

    0, 1, 5, 8, 12, 14, 16, 20, 21, 25.

## 2. Why the specified two cannot reach twelve

Select 24 and 25. They meet the last four bases. In the
first nine the marks are exactly 19 through 23. Thus the
available rays are 0 through 18. Give 15,17,18 weight two
and every other available ray weight one. We need weight
eight to reach twelve bases.

The first five available rays form the path 3,1,2,0,4.
The next nine form three triples, each of weight-one rays.
The last five form the two bases through 18.

* **Both 15 and 17 selected.** They supply four. Only 2
  remains on the path. To reach eight it and one ray in
  each triple are required. Now 15 excludes 5 and 8, and
  17 excludes 11. Ray 2 excludes 10 and 13, forcing 9 and
  12. These exclude 7 and 6.
* **15 alone among the doubled rays.** The last five supply
  at most three. On the path 0 and 3 are excluded, so two
  are needed and 4 is compulsory. We also need 16. But
  15,4,16 exclude 8,9,10.
* **17 alone.** The path loses 1 and 4, so we need 3.
  We need 14 too. Now 17,3,14 exclude 11,12,13.
* **Neither 15 nor 17.** The last five supply at most two.
  The unique independent triple on the path is 3,2,4.
  This forces 8 and 11, a perpendicular pair.

Weight seven is attained by 7,10,13,15,17.

## 3. Why the field is forced

Start with perpendicular 14 and 18 and their common normal 15
as coordinate axes. Ray 13 is in the plane of 18 and 15 and
distinct from both. Ray 17 is in the plane of 14 and 15 and
distinct from both. Rescale the axes and their signs to make
13 = (0,1,1) and 17 = (1,0,1), leaving the metric diag(x,y,1)
for some positive x,y.

Successive common normals give the following table. Here N
uses the current metric, so one divides the first two entries
of a cross product by x and y.

| Ray | Parents | Representative |
|---:|:---|:---|
| 11 | 13,17 | (y,x,−xy) |
| 15 | 14,18 | (0,0,1) |
| 16 | 17,18 | (−1,0,x) |
| 8 | 11,15 | (1,−1,0) |
| 12 | 11,13 | (y+1,−1,y) |
| 3 | 12,15 | (−y,−xy−x,0) |
| 10 | 8,16 | (−y,−x,−y) |
| 1 | 3,17 | (−y−1,1,xy+x) |
| 2 | 10,13 | (−x+y,x,−xy) |
| 9 | 8,10 | (y,x,−x²−xy) |
| 0 | 2,15 | (y,x−y,0) |
| 4 | 9,17 | (y,−x²−xy−y,−xy) |

The two contacts 1 with 2 and 0 with 4 give

    x − (x+1)y² = 0,       −x³ + (x+1)y² = 0.

Hence x = 1 and y = 1/√2. It remains to insert the triple
5,6,7. Since 5 is perpendicular to 15 and distinct from 18,
write it as (1,t,0). Take 6 = N(5,12) and 7 = N(5,6).
Using the table for 12 and 9, the remaining condition
7 perpendicular to 9 reduces to t+2+√2/2 = 0. This forces
the displayed triple. Every later ray is a common normal of
two earlier ones in the construction order, proving rigidity.

All squared cosines belong to ℚ(√2), and the one between
8 and 14 is 1/(1+y) = 2−√2. Suppose representatives existed
over a totally real number field. That field would contain √2,
and the embedding sending √2 to −√2 would extend to a real
embedding of the field. Applying it to those representatives
would give a squared cosine of 2+√2, contradicting
Cauchy–Schwarz. This obstruction uses the inner products
of the directions and is independent of the chosen frame.
