# Finite proof and formalisation guide for the eight-base lower bound

The theorem and certificate are in [025b](025b-seven-cannot-cover.md).
Here is a version that **uses only finite sums** once the spherical
coordinates have been introduced. It bypasses measure theory, null
sets, real lengths of unions and the real transport lemma. The integer
data and [checker](transport.cpp) stay exactly the same.

## First target

Use seven arbitrary indexed bases, allowing repetitions. Work by
contradiction. By the open cap argument, an obstruction to v = 1
implies coverage of the closed cap by the seven closed gaps. If a
basis contains v, drop it first, since it is irrelevant on the open
cap. Pad to seven by repeating any remaining basis. If none remain
the result is immediate. Thus all squared heights belong to [0,1).
A finite family of rays with fewer than eight bases missing v
admits a colouring with v = 1, whether or not it has other rays
or unrequired orthogonal triples.

All circular coordinates below use units of π/M, with W = 2M and
M = 2²⁰. The finite index set is the cyclic group of order W.

## Integer sample positions

For each of the 21 ray occurrences choose its sign with vertical
component nonnegative. It has a well-defined horizontal azimuth,
since it is not parallel to v. Choose t in [0,1) different from the
fractional parts of all 21 azimuths. Trying 0/22 through 21/22
suffices. On every circle in the table sample the W points at
azimuths t+j for j=0,…,W−1. Use the same t for both circles of a
test. The gap hypothesis covers all these points.

* For a single-circle row, an excluded arc of integer half width h
  about a true azimuth contains exactly 2h sample points. Its endpoints
  avoid the sample by construction. The three excluded arcs have
  disjoint interiors, giving the single-circle score directly.
* For a paired row, use the local coordinates of 025b. Translate the
  azimuth so that the first projected ray has angle zero, and reflect
  if necessary. At the sample points this gives the W local angles
  σ(j)+f with the same f in (0,1), where σ(j) = c+j or c−j modulo W
  for a fixed integer c. The permutation σ preserves cyclic distance.
  It is the same at the two polar radii.

In these local coordinates all **enlarged** gaps have integer
endpoints. Thus an interval [a,b] of such a gap contributes exactly
the labels a,…,b−1. Artificial cuts at integer endpoints do not
duplicate a point. The whole problem now takes place on a finite
cyclic group, even though the seven placements are arbitrary.

## Transport between integer intervals

The checker sends a length m from one interval to a length n in
another. Assume m,n > 0. Write x,p for the two starting positions.
The checked conditions are

    |x−p| ≤ d,     |(x+m)−(p+n)| ≤ d,     20m ≤ l n.

Here d and l are integers and l ≥ 20. Replicate each of the m source
labels **20 times**. The map on these copies is

    x+j, copy h  ↦  p+⌊(20j+h)n/(20m)⌋,     0 ≤ h < 20.

To check the displacement, put u=(20j+h)/(20m). Before rounding,
the difference of the two positions x+um and p+un is a convex
combination of the endpoint differences. Rounding both positions
down preserves the bound d, since d is an integer. The first
position rounds to x+j. Each target has at most l preimages,
since its possible integers 20j+h lie in a half-open interval of
length 20m/n ≤ l. Equivalently, two such integers cannot differ by
l or more. The case m=0 needs no map.

Combining interval maps preserves the bound l for one base since
the target intervals use disjoint label sets. Convert all labels
back to the common cyclic group using σ⁻¹. Each trimmed unused
interval of length b−a−2d contributes the labels a+d,…,b−d−1
when b−a>2d. Every index within cyclic distance d of one of
these labels is still in the unused part. Adjacent unused pieces
may be joined before trimming.

## Finite counting lemma

Let Hᵢ and Kᵢ be old and new covers of the group by index sets.
Base i discards Pᵢ labels from Kᵢ. Each remaining label sends 20
copies to Hᵢ, each copy moves at most d, and each target receives
at most l copies from this base. Let Eᵢ be the trimmed unused set
above, E = ⋃ Eᵢ, and U the set of indices at distance ≤ d from E.

There are at least 20|E| − 20ΣPᵢ arrivals in U by coverage of E
on the new circle. To bound arrivals above, count the pairs (i,y)
with y in Hᵢ. There are Σ|Hᵢ| pairs and each can receive at most
l copies. Remove the following disjoint groups of pairs.

1. For each y outside U, remove one pair using old coverage.
2. For each y in U outside E, remove one pair supplied by a nearby
   Eᵢ. By the trimming rule it receives nothing.
3. For each y in E, remove all pairs with y in Eᵢ, also unused.

This removes W−|E|+Σ|Eᵢ| pairs. Thus

    20|E| − 20ΣPᵢ ≤ l (Σ|Hᵢ| − W + |E| − Σ|Eᵢ|).

Using l ≥ 20 and |E| ≤ Σ|Eᵢ| gives

    l W ≤ Σᵢ (l |Hᵢ| + 20(Pᵢ−|Eᵢ|)).

This is exactly the integer inequality used by the checker. For each
base take **any** of the valid choices of retained arcs and orientations.
The minimum is attainable in a finite nonempty list.

## Splitting the work

The proof separates into four independent parts.

* Prove the cyclic counting lemma and integer interval map first.
* For a real base, produce the local azimuth coordinates. The only
  comparison involving a variable inverse cosine can instead use
  cosine monotonicity on [0,π]. For each excluded arc use just the
  lower bound on its half width. For the other two centres prove
  the two grid endpoint inequalities from their projected scalar
  products.
* Define a pure integer score checker. Soundness only needs the
  interval map postconditions. The *search* for good intervals and
  orientations can stay outside the proof. A small witness per row
  gives the chosen pair (m,n), the source and image endpoints, and
  unused intervals. Alternatively reproduce the deterministic
  three-interval calculation of the C++ checker.
* The remaining computation subdivides one simplex. A fixed depth
  can be checked in independent subtrees. Each numerical cosine
  enclosure follows from reflection and the half-angle identity,
  and each integer square root from q² ≤ t < (q+1)². All arithmetic
  can use unbounded integers. The fixed C++ sizes are for speed.

The numerical step is substantial. The present C++ run has 724217
successful cells, of maximum depth 18. A proof with a hypothesis
for this finite check still isolates the general geometry and the
transport argument from the implementation.
