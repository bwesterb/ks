# At least 37 contacts through thirty rays

**Theorem, computer-assisted.** An uncolourable list of distinct
orthogonal triples of real rays in dimension three covering at most
**30 rays** has at least **37 contacts**. Impose exactly one 1 per
listed base and at most one 1 per perpendicular pair. Further
geometric bases need not be listed.

As in [063b](063b-thirty-five-contacts.md) a contact is a pair of
disjoint listed bases with a perpendicular pair between them. The
new point is to count the clashes for several contacts supplied by
the **same perpendicular pair** together. The ranking still uses
a random orthonormal frame. An older matching argument now supplies
the necessary repetition.

## 1. Spinning can only switch two choices

Here is a useful exact property of the ranking

    t + ε cos(6φ),        t = |p·x|,        ε = 81/1000.

**Lemma.** A winning ray has t ≥ 1/√3. For almost every pole p
this leaves at most two possible winners per base for the entire
spin circle. When two remain, each wins on one arc, possibly empty
or full, in the variable ψ = 6φₓ modulo 2π.

By 063b §2 it suffices to show that at t = 1/√3 one of the mates
scores at least as much. In the notation of (2) there, take the
mate of higher projection magnitude, replacing ρ by π/2−ρ and ψ
by −ψ if needed so that 0 ≤ ρ ≤ π/4. Put s = sin ρ. Its raw
advantage in projection magnitude is

    (√2 cos ρ−1)/√3 = (1−2s²)/(√3 (1+√2 cos ρ)).

The spin can diminish this by at most

    2ε |sin(3v)| = 6√3 ε s (1−2s²)/(1+2s²)^(3/2),

since sin v = √3 s/√(1+2s²). The ratio for ρ < π/4 is at most

    18ε (1+√2) max_s s/(1+2s²)^(3/2)
      = 18ε (1+√2) √(2/27) < 1.

The maximum occurs at s = 1/2. At ρ = π/4 both expressions
vanish. The strict monotonicity of the score advantage of the
tested ray as t increases proves the claim below threshold.
The sum of squared projections in a base is one. Thus almost
surely only one or two rays clear the threshold, and the difference
of their scores is a constant plus one sinusoid in ψ.

## 2. A rectangle of contacts

Take a perpendicular pair x,y. Let a count the listed bases
containing x but not y, and b those containing y but not x.
Every base on the first side is disjoint from every base on the
second. Indeed any common ray would complete x,y to a basis and
force the supposedly excluded ray into each. The pair therefore
supplies exactly ab contacts.

Write P(a,b) for a uniform upper bound on the probability that
x wins some base on its side and y wins some base on its side.
This is the union event for that rectangle. We use

| a | b | Bound |
|---:|---:|---:|
| 1 | 1 | 0.029343 |
| 1 | 2 | 0.039732 |
| 1 | 3 | 0.049380 |
| 1 | any | 0.051767 |

The first row is [063b](063b-thirty-five-contacts.md). The last
three are verified below. Interchange the sides freely. In
particular a rectangle of size c = ab can be partitioned into
⌊c/2⌋ two-contact pieces with a common base in each piece and,
if c is odd, one singleton. Pair along rows, then along a single
remaining column. The union bound applies to these pieces.

## 3. Where multiplicity pays

Let N count contacts. By 063b some contact clashes for almost
every frame, so the sum of the union probabilities is at least
one. Assume N ≤ 36. Three immediate consequences hold **at any
order**.

1. Across all rectangles, at most two disjoint two-contact
   pieces are possible, since
   30·0.029343 + 3·0.039732 = 0.999486.
2. A one-by-three rectangle permits no other rectangle with
   multiple contacts, since
   31·0.029343 + 0.049380 + 0.039732 < 1.
3. No one-by-four or longer row occurs, since
   32·0.029343 + 0.051767 < 1.

Pass to an inclusion-minimal uncolourable list, discarding
uncovered rays. This cannot increase N. Let r(x) count the
bases of the new list through x. Call a ray shared for r ≥ 2
and high for r ≥ 3. An extra pair is perpendicular and in no
common listed base. A pair of mates is in a common listed base.

If there is no high ray, [041h](../matching/041h-shared-pair.md)
and its predecessors give at least three ends of extra pairs
on shared rays, using the bound of 30 covered rays. Each such
pair supplies a rectangle of size r(x)r(y). It gives one
two-contact piece for each shared end, including two pieces
for a two-by-two rectangle. This contradicts consequence 1.

Suppose x is high. A high ray without extra neighbours must
have shared mates in at least **two different bases**. Otherwise
omit the one base with such mates, or any of its bases if none.
Colour the remainder. If the omitted base is unhit, set x to
one and its private mates to zero. This preserves all other
requirements since any shared mates in the omitted base are
already zero. This contradicts minimality.

* If x has an extra neighbour, that pair supplies a rectangle
  of size at least three. If the neighbour is shared, its
  size is at least six, contradicting consequence 1. Thus
  the neighbour is private and r(x) = 3 by consequence 3.
  No further pair supplies multiple contacts by consequence 2.
* Otherwise take shared mates y in two distinct bases. Each
  supplies a rectangle of size (r(x)−1)(r(y)−1) ≥ 2. Hence
  both sizes must be two by consequences 1 and 2. Both y
  occur twice and x occurs three times. No other pair supplies
  multiple contacts.

In each case x is the only high ray. Indeed any other high ray
would either supply another repeated contact through an extra
neighbour or need two repeated contacts through shared mates.
All other shared rays have no extra neighbours. The total number
of extra neighbours and shared mates of x is at most two. This
contradicts [041i](../matching/041i-one-high-ray.md), proving
the theorem.

## 4. Checking the rectangle bounds

The proof uses the same integer grids as 063b and the common
header [grid.hpp](grid.hpp). In addition, discard a pole box if
the upper height at **either** end is below 1/√3 by §1. All
following counts use units of 1/(4DSN). Sign choices for the
two axes are averaged as before, with no interchange of the
singleton and multiple sides.

### One base against two, or against arbitrarily many

Run [pairs.cpp](pairs.cpp) with about 2.4 GB of available memory.

    g++ -std=c++20 -O3 -march=native pairs.cpp -o /tmp/ks-pairs
    /tmp/ks-pairs

Use D = S = 4096, N = 1024 spin bins, M = 512 contact bins per
quarter and R = 16384 relative mate bins as in the notation of
063b §2. Here N is a grid size, independent of the contact count.

For the first end keep the same outer intervals as before. On
the second end fold the possible angle bins modulo M and merge
them into a disjoint union G. If the two bases have angle bins
j,k at this end, a clash on the box requires j in G or k in G.
Add this union exactly, by inclusion-exclusion on the bin sets,
in a three-dimensional difference array. Average the two signs
**simultaneously** on j and k since the octant reflection affects
both. This leaves 2730335650 / 68719476736 as the maximum upper
sum, proving the second row.

For any number of bases on the second side we can instead keep
the first end condition alone on boxes clearing the two height
tests. The maximum is 3557362758 / 68719476736, proving the last
row.

### One base against three

Run [heights.cpp](heights.cpp).

    g++ -std=c++20 -O3 -march=native heights.cpp -o /tmp/ks-heights
    /tmp/ks-heights

Use D = S = 1024, N = 256, M = 128 and R = 4096. Group the pole
boxes by the upper height index j on the second side, using
⌊(j−D/2)/4⌋ as the group number. Keep the singleton angle bin
fixed. For each group separately take the smaller of

* the upper count ignoring the win on the second side,
* three times the maximum two-base upper count in that group over
  the second angle.

This allows the maximizing second angle to vary by group. The
first bound pays off high up, while the second saves near the
threshold where winning requires a restricted angle. Summing
over groups and then maximizing over the singleton angle gives
53020460 / 1073741824, proving the third row.

The same proof for k bases uses k instead of three in this last
test. The table suffices for the theorem.
