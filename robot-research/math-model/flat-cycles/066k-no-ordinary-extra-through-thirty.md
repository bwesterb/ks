# At twelve bases every extra pair has a private end through order 30

**Theorem, computer-assisted.** On at most thirty distinct
real rays in dimension three impose all perpendicularities
and all geometric bases. If there are twelve bases and the
system is uncolourable, the rays occurring twice have **no
perpendicularities outside their bases**.

Uncovered rays can be discarded. The family on the remaining
rays is ray-critical since each deletion loses a basis and
[056x](../base-types/056x-twelve-through-thirty.md) requires
twelve. Every covered ray is private or ordinary, meaning used
once or twice, by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
Use [092c](../eight-off/092c-extra-pairs-through-twenty-nine.md)
through 29 covered rays. It remains to treat exactly 30.

This has an immediate use even before searching for extra
perpendicularities. Join the twelve bases where they share
an ordinary ray. Every matching in this graph can be selected
simultaneously. The six ordinary rays at order 30 supply six
edges. If these form a perfect matching, the family is colourable.

## 1. Six possible side counts

Suppose ordinary x,y form an extra pair, i.e. are perpendicular
with no common basis. Their common perpendicular z is absent.
Use the frame x,y,z and planes H₁,H₂,H₃ normal to the axes.
There are four bases through the first two axes. These give
two old pairs of non-axis normals in H₁ and two in H₂.

As in [066g §1](066g-high-ordinary-pair.md), the eight remaining
bases are interior triples or sides with one non-axis plane
ray and two interiors. Let sᵢ count the sides with normal in Hᵢ.
Each of x,y sees the two bases of the other plus the sides
of its label. Thus it sees at most two sides by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).

Each of x,y needs at least one side. If there is none at x,
its four basis mates are private and its only extra neighbour
is y. Remove x and the four mates. The remaining ten bases
on 25 rays admit y at zero by
[089](../ten-bases/089-no-forced-one-on-25.md). Restore x
at one and the four mates at zero, a contradiction. More
generally this proves that any ordinary ray with no ordinary
mate needs at least two extra neighbours.

All four interior words are required since z is absent, by
[056v §2](../base-types/056v-two-nonorthogonal-high-stars.md).
This leaves at most four sides in total. Up to exchanging x,y,

    (s₁,s₂,s₃) = 110, 111, 112, 120, 121 or 220.

## 2. Search

Use [066i §2](066i-ordinary-extra-matching.md) and
[066j §2](066j-no-ordinary-extra.md) with the following changes.

* At every side count allow both axes to have ordinary mates.
  There is no assumption here that a high side count has
  already been excluded in that case.
* With s sides and h distinct free normals, the number of
  interior rays is 30−10−h. There are 24−s interior slots.
  Identify exactly 4−(s−h) disjoint pairs of interior slots.
* In 112 allow the two free normals of H₃ to be perpendicular
  if distinct and of opposite signs. This extra copy of the input
  record is called type 12. The pair is imposed in the solver
  and z stays absent.
* In the extra-pair search the special cap of 066g on pairs
  of ordinary rays is disabled. At any ordinary ray with no
  ordinary mate reserve two extras by §1. The other minimum
  extra degrees and the tests on candidate pairs are unchanged.

The inputs use the sign words, normal identifications, projection
bounds and row permutations of 066i. As in 066j the type 12
projection test may use the additional basis at z after
temporarily adjoining z. The count of untouched bases there is
unchanged.

## 3. Counts and replay

| Sides | Type 11 | Type 12 |
|---:|---:|---:|
| 110 | 128,536 | 0 |
| 111 | 138,548 | 0 |
| 112 | 43,918 | 19,327 |
| 120 | 167,958 | 0 |
| 121 | 100,296 | 0 |
| 220 | 30,770 | 0 |

Use [ordinary_link.py](ordinary_link.py) here with Python 3 and
a C++20 compiler supporting the GNU vector extension.

~~~bash
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
python3 -B ordinary_link.py large --order 30
python3 -B ordinary_link.py small --order 30
~~~

Both generated streams were checked byte for byte against the
solver inputs. The two cases use identical solver code at 30.

| Case | Records | Nodes | Rows | Unresolved |
|---|---:|---:|---:|---:|
| large | 299,024 | 1,882,222,381 | 3,155,485,698 | 0 |
| small | 330,329 | 2,147,272,402 | 3,624,165,170 | 0 |
