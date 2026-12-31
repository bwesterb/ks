# Six independent choices at Yu–Oh poles

Let Y be the thirteen real rays represented by nonzero vectors in
{−1,0,1}³, up to sign. Call the three axes, six plane diagonals
and four body diagonals the poles.

A pair at p in Y consists of two perpendicular rays outside Y,
both perpendicular to p. Take at most six such pairs, with all
endpoints distinct. The poles may repeat.

**Theorem, computer-assisted.** One can select one endpoint
per pair, with the selections pairwise nonperpendicular, except
possibly in the following case.

* There are six pairs. Each body diagonal occurs once as a pole.
  The two other poles are copies of one axis.
* The graph of perpendicularities on the twelve endpoints is
  isomorphic to `K?CaCCG@I_sC` in graph6 notation.
* The rays are defined over ℚ(√3) relative to Y.

In particular, avoiding **any one** body diagonal as a pole
suffices. The obstruction with all four is real. No condition
on additional triangles among endpoints is required.

## 1. The exceptional configuration

Number the endpoints 0 through 11 as in the graph6 word above.
The following table supplies a realization. Write \(s=-2+\sqrt 3\)
and use the ray through \(sA+B\).

| Endpoint | A | B | Mate | Pole |
|---:|:---|:---|---:|:---|
| 0 | (1,−2,−1) | (−2,1,−1) | 11 | (1,1,−1) |
| 1 | (−2,−1,−1) | (1,2,−1) | 10 | (1,−1,−1) |
| 2 | (1,0,−1) | (0,1,−1) | 5 | (1,1,1) |
| 3 | (0,−1,−1) | (1,0,−1) | 4 | (1,−1,1) |
| 4 | (−2,−1,1) | (−1,−2,−1) | 3 | (1,−1,1) |
| 5 | (1,−2,1) | (2,−1,−1) | 2 | (1,1,1) |
| 6 | (−1,2,0) | (2,−1,0) | 7 | (0,0,1) |
| 7 | (2,1,0) | (−1,−2,0) | 6 | (0,0,1) |
| 8 | (0,1,0) | (1,0,0) | 9 | (0,0,1) |
| 9 | (1,0,0) | (0,−1,0) | 8 | (0,0,1) |
| 10 | (0,1,−1) | (1,0,1) | 1 | (1,−1,−1) |
| 11 | (−1,0,−1) | (0,1,1) | 0 | (1,1,−1) |

Reducing dot products by \(s^2+4s+1=0\) gives the six matched edges
and eight more edges

    1–6, 0–7, 4–8, 5–9, 3–10, 9–10, 2–11, 8–11.

Choosing 8 forces 3 and 0, then 1. Choosing 9 forces 2 and 1,
then 0. Either way 0 and 1 together block both 6 and 7.

## 2. Finite reduction

Every pair endpoint has a unique neighbour in Y. Indeed the only
common normals of two members of Y which are outside Y are the
twelve signed permutations of (1,1,2) up to sign. Each has two
supports in Y which are perpendicular. If such a ray were a pair
endpoint, the mate would be the other support, contrary to its
lying outside Y. These claims follow by taking the cross products
over the 78 pairs of poles.

Suppose a smallest failure has m pairs. Its endpoint graph H
has the following properties.

* It has 2m vertices and no square, since two distinct rays have
  a unique common perpendicular. The matched edges cannot be in
  a triangle in H, since their common normal is the pole.
* It is connected, since different components could be solved
  separately. It has minimum degree at least two, since an
  endpoint with only its mate as neighbour could always be taken
  after solving the other pairs.
* It has no independent set of size m. Such a set would take
  exactly one ray per matched edge. Deleting any matched edge's
  two vertices leaves an independent set of size m−1.

Generate all candidate H by the square-free graph generator of
[047](../interior/047-twelve-interior-rays.md). Test all perfect
matchings with the stated properties. For each matching assign
poles, starting on any pair, then taking a pair with an endpoint
adjacent to an earlier one. At the first pair one may use a
representative of each pole type by signed coordinate permutations.

For edges between different pairs the poles must be distinct and
nonperpendicular. Equal poles would repeat a mate in the same
plane, and perpendicular poles would form a square. Two endpoints
with a common neighbour in H must likewise have different poles,
by uniqueness of the common perpendicular.

## 3. A single binary quadratic parameter

Choose two independent integer vectors A,B perpendicular to the
first pole p. Write the first endpoint as \(sA+tB\) for the real
projective parameter \([s:t]\). The mate comes by crossing with p.
Whenever the next endpoint is adjacent to a preceding endpoint u
and its assigned pole is q, its direction is \(u\times q\).
This is nonzero for every valid realization since u is outside Y.
Every subsequent endpoint is therefore linear in the same s,t.

Each required edge gives an integer quadratic in \(s^2,st,t^2\).
A negative discriminant rejects the assignment. Two independent
equations give their only possible projective common solution
as the cross product of their coefficient rows. It must lie on
the conic \(ac=b^2\). This forces a rational \([s:t]\), given
by \([a:b]\) when a is nonzero and \([0:1]\) otherwise. Recheck
all endpoints, supports, edges, nonedges and distinctness there.

If the nonzero equations are all proportional, solve one quadratic.
Test the rational roots directly, including infinity. At an
irrational root a rational linear form vanishes only if both
coefficients do. A rational quadratic vanishes only if proportional
to the given equation, including the zero multiple. This checks
all dot products and the three cross product components used for
distinctness. There is no case where every equation vanishes
identically. The successful cases all have discriminant 12 after
primitive reduction.

## 4. Reproduction

Use the graph files from [049n §4](049n-seven-supported-rays.md#4-verification).
From this directory, in the same shell, run

```sh
g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
    -fno-sanitize-recover=all yu_pairs.cpp -o "$work/yu_pairs"
cat "$work/graphs11" "$work/graphs12" | "$work/yu_pairs"
```

The [checker](yu_pairs.cpp) reuses the graph reader and the first
thirteen poles from [049n](ck_boundary.cpp). The columns count
H before matching, acceptable perfect matchings, pole assignments
after the elementary filters, those surviving the discriminant
and conic tests, those among these with rank one, and those
passing the final geometric checks.

| m | H | Matchings | Assignments | Conic | Rank one | Geometric |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 3 | 1 | 0 | 0 | 0 | 0 | 0 |
| 4 | 12 | 0 | 0 | 0 | 0 | 0 |
| 5 | 303 | 44 | 48,170 | 8 | 8 | 0 |
| 6 | 14,829 | 566 | 3,192,432 | 716 | 28 | 8 |

Counts include equivalent labellings. The checker verifies the
necessary pole multiplicities, field and graph for all eight
survivors. The last graph6 string uses the representative returned
by the specified generator.
