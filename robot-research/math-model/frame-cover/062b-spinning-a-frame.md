# A pair of weighted coverings for every pole

Use the hypotheses and notation of [062](062-three-missing-labels.md).
Each of the following tests holds at **every** fixed pole v, including
the rays of the system, and includes the case of exact 45° ties.
Use unit representatives and put tₓ = |v·x| and c = 1/√2.

Begin by selecting all x with tₓ > c. Among the ties tₓ = c, select
all unpaired ones and exactly one of each perpendicular pair. The
pairs are disjoint, since equality in the projection bound puts
the other ray in the plane of x and v, where it is uniquely
determined. We get an independent set labelled 1. Let M be the
nonempty set of listed bases it misses and m = |M|. Put

* D equal to the number of perpendicular pairs of ties,
* J equal to the sum of min(2,r(x)) over the **unselected** ties,
* P equal to the rays with 0 < tₓ < c.

On P let K consist of the rays contained in **every** base of M,
having r(x) ≥ m+2 and with the span of their listed bases above
the bound of 062 §2. There are at most three such rays if m = 1
and at most one if m ≥ 2. In particular K is empty as soon as
two bases in M are disjoint.

Define the following two weights for 0 < t < c.

    A(t) = (2/π) asin(t²/(1−t²)),

             ⎧ 0                                    t ≤ √2−1,
    B(t) =   ⎨ (2/π) acos(√2/(1+t))                 √2−1 < t ≤ 1/2,
             ⎩ (2/π) asin(1−2u(t)²/(1−t²))          1/2 < t < c,

    u(t) = (1−√2 t² √(1−2t²))/(1+2t²).

**Theorem.** For every v and every choice within the tie pairs,

    2 ≤ D + Σ_{x in P} A(tₓ) + Σ_{x in K} B(tₓ),                 (1)
    3 ≤ J + Σ_{x in P} min(2,r(x)) A(tₓ) + Σ_{x in K} B(tₓ).     (2)

One also has the test counting every missing occurrence of label 1,

    m+2 ≤ Σ_{unselected ties} min(m+2,r(x))
          + Σ_{x in P} min(m+2,r(x)) A(tₓ).                      (3)

These are local tests on actual scalar products and the listed
bases through each ray. No distributional model of those products
is assumed.

## Proof

Hold the pole fixed as the first axis, and rotate the other two
axes about it. At almost every spin the other two labels can be
assigned by strict dominance. The only possible gaps are the
unselected ties, always gaps for these spins, and members of P.
Rays with tₓ = 0 receive a label almost surely.

In each base the number of gaps is the number of labels missing.
There must be at least one base missing label 2 and one missing
label 3. Including all m bases missing label 1 gives m+2 distinct
incidences at gaps, so weights r can be truncated to m+2. The
averaged inequality is (3), since A is the gap probability in
062 §3.

If there are at least two gaps then at least three incidences
remain even with r truncated to two. If there is a single gap x
then it is in every missed base, and the bases missing labels 2
and 3 are distinct from these and each other. In particular
r(x) ≥ m+2. With the convention at ties the determinant argument
of 062 gives the weak form of all three conditions

    2|xᵢ| + √((1−2pⱼ)(1−2pₖ)) ≥ 1.                             (4)

An unselected tie cannot be that sole gap at almost any spin.
Indeed at p₁ = 1/2, (4) requires both p₂,p₃ ≥ 1/4, so both equal
1/4. The possible spins are isolated. For a sole gap with tₓ < c,
the other two coordinates vary with spin. Equality in the lower
bound |xᵢ| ≥ √2−1 requires pⱼ = pₖ as well, again isolated.
The argument on the six mates in 062 §2 works with a closed
interval for label 1, so the strict span bound still holds almost
surely. Thus a sole gap belongs to K.

It remains to calculate the spin probability of a gap satisfying
(4). For t ≤ 1/2 the other two entries have absolute value at
least 1/2 whenever the ray is a gap. Hence the calculation of
062 §3 gives exactly B up to 1/2.

For t > 1/2 let s be the smaller absolute entry on the other two
axes. Only this entry could violate (4). For s < 1/2 the condition
after squaring becomes

    2(1+2t²)s² − 4s + 1 + (1−2t²)² ≤ 0.

The polynomial is decreasing up to 1/2, nonpositive there and
nonnegative at √(1/2−t²), the ordinary gap boundary. Its smaller
root is u(t). Hence the combined requirement is s ≥ u(t), ignoring
endpoints of measure zero. With the phase in 062 §3, the smaller
square is (1−t²)(1−|sin 2θ|)/2. This gives the stated B.
For existence of the interval, equal remaining entries have
square (1−t²)/2 ≥ 1/4. Finally give one additional unit at each
member of K satisfying the gap and (4), and average as in 062 §4.

## The version keeping the phases

One can keep the actual arc positions instead of taking their
lengths. Use the circle of spins modulo π/2. For x in P mark
the phase where its two horizontal entries have equal absolute
value. Centre an arc of length (π/2)A(tₓ) there, and for x in K
an additional arc of length (π/2)B(tₓ) at the same point. Then

* the first arcs and the additional arcs together cover each
  generic spin at least 2−D times,
* counting each first arc min(2,r(x)) times gives at least 3−J
  with the additional arcs still counted once,
* counting each first arc min(m+2,r(x)) times gives at least
  m+2 minus the tie contribution of (3), without additional arcs.

The assertions also hold at all spins if arcs are closed, by taking
limits. In particular whenever K is empty and there are no pairs of
ties the ordinary arcs **double-cover** the spin circle. A ray of
multiplicity three or more can provide an exception only if it lies
in every base missed at the given pole.
