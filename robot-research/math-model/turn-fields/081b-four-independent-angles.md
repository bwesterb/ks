# At least four independent angles besides π in the rational case

Let a finite real KS family have rational squared cosines.
Use the angles between incident frames of
[080](080-integral-turns-in-every-ring.md). Write r for
their rational rank modulo π. In other words, r is the
least number of angles needed to express all of them using
rational linear combinations and rational multiples of π.

**Theorem, by hand.** At least **four different square
classes of tan² θ** occur on turns θ irrational in units
of π. Consequently **r ≥ 4**. Both bounds are sharp on
Conway–Kochen 31. Peres 33 has irrational squared cosines
and r = 1.

This lower bound on r uses no transcendence theorem. With
the external input of [080b](080b-transcendental-turns.md),
it also gives four radian turns algebraically independent
over ℚ(π).

## 1. Labels and rational turns

Work on a ray-critical subset and use the square-class
labels of [081](081-five-norm-classes.md). If θ/π is
rational, then 2 cos 2θ = 4 cos² θ − 2 is a rational
algebraic integer and hence an integer. The two frames
differ, so cos² θ is 1/4, 1/2 or 3/4, using any choice
of their two neighbours. Thus rational turns can occur
only at **labels 1 or 3**.

Suppose at most three labels have irrational turns.
By 081 there are exactly five labels, including 1 and
3, and every turn at 1 or 3 is rational in units of π.
Section 2 of 081 then forces the ordinary rational metric.
Keep the U,V,W terminology and the parity colouring there.
We have the following restrictions.

* At a ray of label 1 all turns are 45°. In particular
  if this ray belongs to a basis with mate labels a,a,
  every neighbour outside that basis has label 2a,
  since the squared cosine to a mate is 1/2. Such a
  neighbour exists by minimum degree three.
* At label 3 the possible squared cosines between
  neighbours in different frames are 1/4 and 3/4.
  Thus if its basis has mate labels c,d with cd = 3,
  **all** its neighbours have label c or d.

A WVV basis using label 3 exists by coverage. Write
its V labels as c,d, so d = 3c. The fifth label
besides 1,3,c,d cannot be a second W label, since
with only two V labels every W has the same label.

## 2. A second U label

Suppose the fifth label a is a U label. A ray of this
label must occur in a basis of labels 1,a,a. Indeed
the product of two V labels is either 1 or 3. So 2a
must occur at the first pivot by §1. It is a V label.
The two V labels are therefore 2a and 6a. Neither
is 2, since a is neither 1 nor 3.

No two rays of label 1 can be perpendicular. At a
basis of one of them, mate labels 1,1 would require
an additional ray of label 2. A neighbour of label 1
outside the basis would require mate labels 2,2.
Neither is possible.

As in 081 §4 at least one of the V labels is not a
sum of two rational squares. Select all rays of this
label and all rays of label 1. The selections do not
conflict. Every basis avoiding 1 has labels 3,c,d,
since it cannot contain a. It is therefore met.

## 3. A third V label

The fifth label must now be a V label f. All U have
label 1, and W has label 3. A WVV basis must have
labels 3,c,d, since the V labels there determine each
other. Thus f occurs in a UVV basis with labels 1,f,f.
An outside neighbour of the first ray has label 2f
by §1. This is a U label. Indeed it is perpendicular
to U so cannot be W, and the valuation at two of its
class is even so it cannot be V. Hence 2f = 1, or f = 2.
The same reasoning shows that **every** UVV basis has
labels 1,2,2.

Select all W. They are independent and have neighbours
only of labels c,d by §1. On the rays with labels 1,2
select U of index one and the V of other indices of
positive sign, as in 081. This hits all UUU and UVV
bases without conflicts, and all WVV are already met.
This contradiction proves the square-class bound.

## 4. Independence of the angles

For a turn at label a, its doubled phase is

    exp(2iθ) = 2 cos² θ − 1 + 2i sin θ cos θ  ∈ ℚ(√−a).

An angle irrational in units of π gives a nontorsion
element. Choose one such angle per distinct label.
If an integral linear combination of the angles is a
rational multiple of π, the product of their phases to
these powers is a root of unity.

In the composite multiquadratic field, each Galois
automorphism acts on a phase by fixing or inverting it.
The corresponding sign characters are distinct for
distinct labels. Fix one character χ. Multiply the
conjugates of the product, raising each to the sign of
χ at that automorphism. The sum of any other character
times χ is zero, by pairing terms of opposite sign.
Only the chosen phase remains, to its original exponent
times the group order. This power is torsion, so the
original exponent is zero. Repeat at each label.

This is the splitting argument used in
[018](../outside-literature/018-geodetic-splitting.md).
It does not require the quadratic extensions to be
jointly independent.

## 5. Sharpness and the contrast with Peres

Up to replacing c by 1−c the exact squared cosines at
all the frame comparisons in Conway–Kochen 31 are

    1/2, 1/4, 1/5, 1/10, 9/25, 1/3, 1/9, 1/6, 4/9, 2/5, 1/25.

The labels are 1,2,3,5,6. Take four acute angles with
squared cosines 4/5, 2/3, 5/6, 3/5. Their doubles have
squared cosines 9/25, 1/9, 4/9, 1/25 respectively, and
subtracting the first angle from π/4 gives 9/10. This
covers the list modulo quarter-turns, with π/6 and π/4.
Only label 3 contributes exclusively rational turns.

For Peres 33 the corresponding list is

    1/2, 1/4, 1/3, 1/9, (3−2√2)/6.

One acute angle θ of squared cosine 2/3 suffices. Use
2θ for 1/9 and π/4+θ for the last entry. The angle
is irrational in units of π by §1.

Run `python3 -B angle_ranks.py` in this directory to
verify both lists by dot products and to check the KS
property of the two inputs. The lists are comparisons
at actual pivots, not all entries of the Gram matrix.
