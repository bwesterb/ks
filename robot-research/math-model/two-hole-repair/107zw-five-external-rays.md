# Five external rays at weight nineteen

Take either weighted real configuration H in the theorem of
[073e](../three-colours/073e-nineteen-weighted-rays.md).
Each has weight nineteen and maximum independent weight six.

**Five-ray lemma, small exact check.** Take five distinct
external rays. Assume each has independent neighbours in H,
no two have a common neighbour in H and perpendicular pairs
among the five form a matching. Then one can take an
independent six in H and three of the five rays together.

**Theorem.** Take distinct real rays in dimension three
with positive integer weights w, total W = 26, with each
weight at least the number of geometric bases through that
ray. If there is no independent nine, the sum q(v) of
the weights of the perpendicular neighbours of v satisfies

    q(v) ≥ 2w(v)+2                 for w(v) ≥ 2,
    q(v) ≥ 3                       otherwise.

Here and below an independent nine means independent weight
at least nine. Thus the only possible equality in the
weaker bound q(v) ≥ 2w(v)+1 occurs at **unit weight**.
This particular result does not assume any list structure.

## 1. Why five rays suffice

By [107zu §1](107zu-eight-at-twenty-three.md#1-saturation-at-22-and-a-bound-at-26)
it remains only to exclude a doubled vertex X with q(X) = 5.
Its non-neighbours other than itself have weight nineteen
and maximum independent weight at most six. They inherit
the weight bound, so they give one of the two systems H.

Call the neighbours of X labels. Each has independent
neighbours in H. In fact every old perpendicular pair in
H has a covered endpoint, already in as many bases as
its weight. A label perpendicular to both would violate
the weight bound. Old neighbour sets of the labels are
pairwise disjoint because any two labels already have X as
their unique common normal. The labels themselves lie in
a plane and so form a matching with isolates.

A label of weight at least three would be compatible with
an old six by 073e §5. With all label weights at most two,
there are at least three labels. If one is doubled, it and
a compatible label fit an old six by
[107zr](107zr-weight-twenty-three.md). In either case
we obtain an independent nine. This leaves five unit
weights, handled by the lemma.

## 2. Checking the five-ray lemma

Record the old neighbours of an external ray by a bit mask.
They must be independent and their old neighbourhoods
must be disjoint by uniqueness of the common normal. On
the sixteen-ray H this leaves only masks of size at most
two. On the nineteen-ray H there are also fourteen triples.

All fourteen triples are linearly independent. Here is a
small modular check on real algebraic coordinates. Use y,z
from 073e §1, with

    y³ = 2,        z² = (y+1)²+1.

The six monomials yⁱzʲ for i < 3, j < 2 are independent
over the rationals since the field has degree six. Thus
any integer polynomial vanishing at these coordinates
reduces to the zero polynomial by these two monic relations.
In particular it vanishes after substituting

    y = 26,        z = 11        modulo 29,

since these values satisfy both relations. The determinant
of the three rows of 073e §1 is nonzero at this substitution
for every candidate triple. Thus no external ray has three
old neighbours.

Add arbitrary pairing edges to the matching on the five
external rays to obtain two pairs and one singleton. It
suffices to take the singleton and one ray from each pair.
For each mask M let B(M) be the set of old independent
sixes meeting M. A six fails this test exactly if it belongs
to

    B(M₀) ∪ (B(M₁) ∩ B(M₂)) ∪ (B(M₃) ∩ B(M₄)).

Maximise the size of that union over five disjoint masks,
allowing the empty mask repeatedly. For the singleton
fixed, order the pairs by the number of failures they add
beyond B(M₀). Skip a pair of pairs if even the sum of those
two numbers cannot improve the maximum.

| H | Old sixes | Masks | Masks through size two | Disjoint mask pairs | Least surviving sixes |
|---:|---:|---:|---:|---:|---:|
| 16 | 57 | 38 | 38 | 584 | 2 |
| 19 | 129 | 82 | 68 | 1,939 | 1 |

Run `python3 -B heavy26.py` from this directory. The
[checker](heavy26.py) uses the graphs from
[weight23.py](weight23.py).
