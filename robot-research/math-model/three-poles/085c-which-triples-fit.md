# Which triples of one-failure selections fit one frame?

For each of three real KS systems, use **all** its geometric bases.
A single is an independent set of rays meeting every basis except
one. Take unordered triples of disjoint singles. We ask whether
one orthonormal frame produces the three sets as its open 45° caps.
The existence result [085](085-three-perpendicular-poles.md)
addresses twelve bases. The examples below have more.

**Exact counts.** Every triple on Conway–Kochen works. On Peres,
32 triples pass even the test of fitting *each pair* into
perpendicular caps, but fail for a frame. Thus there is a genuine
three-class obstruction even for this familiar example.

| System | Bases | Singles | Triples | Sign failure | Further failure | Fit |
|---|---:|---:|---:|---:|---:|---:|
| [Conway–Kochen 31](../../experiments/local-minimality/ck31.txt) | 17 | 66 | 48 | 0 | 0 | 48 |
| [Peres 33](../../experiments/local-minimality/peres33.txt) | 16 | 200 | 1,184 | 1,024 | 32 | 128 |
| [Cubic 39](../base-types/056c-a-rigid-cubic-example.md) | 16 | 1,096 | 6,804 | 6,325 | 225 | 254 |

In **every** successful triple in the table the three missed bases
are distinct. Here is the full distribution. A gap is an uncovered
ray. The middle two columns count pairs among the three missed
bases and among the gaps respectively.

| System | Gaps | Intersecting basis pairs | Perpendicular gap pairs | Triples |
|---|---:|---:|---:|---:|
| Conway–Kochen | 1 | 3 | 0 | 8 |
| Conway–Kochen | 2 | 2 | 0 | 8 |
| Conway–Kochen | 2 | 1 | 0 | 32 |
| Peres | 3 | 0 | 0 | 128 |
| Cubic | 3 | 0 | 0 | 218 |
| Cubic | 3 | 1 | 0 | 24 |
| Cubic | 3 | 0 | 1 | 12 |

Three gaps means three private rays, two means a twice-used ray
and a private ray, and one means a triply-used ray. This follows
by counting the three missing basis occurrences. The cubic example
rules out the extra guess that the gaps must be independent.

## 1. The 32 Peres failures

Orient each class positively and fix the determinant sign with a
fully labelled basis as in [085b, §5](085b-four-constraints.md).
For every one of the 32 triples there is a choice of one ray per
class violating (6) of that note. Let L be the sum of their three
squared inner products, and Δ their signed determinant in label
order after normalisation.

| Cases | L | Δ | 4L − 12√2 Δ |
|---:|---:|---:|---:|
| 24 | 3/4 | −1/√6 | 3 + 4√3 |
| 8 | (27 + 12√2)/16 | (2 − √2)/8 | 39/4 |

The required inequality is **strictly below** 39/4. The last
eight fail exactly at the boundary of this test. Each of the 32
has three explicit rotation witnesses, one for each pair of
classes. Thus the obstruction uses all three labels. Signs
matter. The relative orientations used here are forced by the
rest of the triple.

## 2. Indices and verification

Run the following command here with standard Python.

    python3 -B certframes.py

[certframes.py](certframes.py) enumerates all independent singles
by choosing one ray of each still uncovered basis except the
omitted one. The system itself is uncolourable. Thus the omitted
basis must be missed, and since every ray is covered by some
basis, no extra ray can be added. Order singles by their integer
ray masks. For each largest single take the smaller two in
ascending order. Use this increasing order of the three masks
for labels.

After eliminating negative inner products within the oriented
classes, read one line per surviving triple from
[ck31.txt](ck31.txt), [peres33.txt](peres33.txt) or
[cubic.txt](cubic.txt). Number the labelled rays from zero in
class order, then by increasing ray bit within class.

* An `r` line gives a nonzero integer quaternion, scalar last.
  The three quadratic columns Aᵢ(q), divided by ‖q‖², give the
  frame. Every assigned projection is checked. A cap cannot
  include any extra ray since the single is maximal.
* A `d` line gives three indices for the Peres obstruction above.
  The checker uses exact square-root arithmetic for L and Δ²
  from the Gram matrix and checks the determinant sign separately.
  Read three more rotations from [pairs.txt](pairs.txt), dropping
  one class at a time in label order.
* An `s` line gives index/weight pairs for a separating quadratic
  form as in [085b, §2](085b-four-constraints.md). All 225 cubic
  exclusions use at most four indices. The checker verifies a
  strict certificate by leading principal minors.

## 3. Integer bounds

Here are details on rounding in the checker. Scale the original
unnormalised coordinates by D = 10¹². Each entry is approximated
by an integer to within one, using integer roots for √2, ∛2 and
∛4. Write X for an approximated vector and b = ⌊‖X‖⌋. The error
in Euclidean norm is below two. The true scaled vector has norm
between b−2 and b+3. Signs of dot products are certified by
expansion with that error. For determinants, telescoping one
column at a time gives error below 6 times the square of the
largest upper norm.

With l = ‖q‖², a positive witness tests

    X · Aᵢ(q) − 2l > (b+3)l/√2.

Conversely, a solution must make each of the following forms
strictly negative, with C = ⌊D/√2⌋.

    [C(b−2)−2D] l − D X · Aᵢ(q).

Indeed ‖Aᵢ(q)‖ = l. For each indicated weight s the checker
multiplies this necessary form by ⌊sD²/b⌋. If the sum is positive
definite then a solution is impossible. No accuracy assumption
on a numerical optimiser or on its choice of weights is used.
