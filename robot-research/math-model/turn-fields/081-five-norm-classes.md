# Rational squared cosines force five square classes

Take any finite KS family of distinct real rays in three-space.
Suppose all squared cosines between them are rational. No
rationality assumption is made on the unit representatives.

**Theorem, by hand.** Among the turns between frames sharing
a ray, the rational numbers tan² θ occupy **at least five
different square classes** in ℚ*/ℚ*². This is sharp on
Conway–Kochen 31. In fact at least **four** classes must each
contain a turn irrational in units of π, by
[081b](081b-four-independent-angles.md).

For ordinary rational directions in ℚ³ this says that at
least five squarefree parts of squared lengths are necessary.
For example **allowing an arbitrary square factor** on any
of the squared lengths 1, 2, 3, 6 still does not suffice.
The proof also treats rational squared cosines when the
rational metric on the directions is different.

## 1. The intrinsic labels

Pass to an inclusion-minimal uncolourable subset. Each ray
belongs to a basis and has at least three neighbours, by
restoration after deletion. Thus at each ray we can compare
two different incident frames, using the conventions of
[080](080-integral-turns-in-every-ring.md). The comparisons
obtained still occur in the original family. If the third
slot of an extra frame has been restored, it is the very
same frame.

By [049b §1](../fields/049b-the-field-of-squared-cosines.md) we can take
rational representatives in a positive definite rational
metric Q. Multiply Q by det Q to make its determinant a
square. Label each ray x by the square class

    a(x) = [Q(x,x)].

Changing the representative does not affect the label.
In any basis the product of the three labels is 1, by
taking determinants. At a turn through x, use as θ the
angle between neighbours y,z from the respective frames.
Then

    [tan² θ] = [(Q(y,y)Q(z,z) − Q(y,z)²) / Q(y,z)²] = a(x).

Indeed the numerator times Q(x,x) is the determinant of
the Gram matrix of x,y,z and is a square. Thus the label
is independent even of the chosen rational model. Replacing
θ by a complementary angle just inverts tan² θ, preserving
its class. We will also use

    [cos² θ] = a(y) a(z).

## 2. A metric different from the ordinary one

This argument also gives one extra case for 081b. If Q is
not rationally equivalent to I, then **at least five labels
other than 1** are required.

Say a label d can repeat if two rational perpendicular
rays of that label exist anywhere in the space. This is
equivalent to Q being rationally equivalent to diag(1,d,d),
since a rational perpendicular pair can be completed and
each representative rescaled. The same condition results
from asking for a perpendicular pair with labels 1,d.

In particular 1 cannot repeat. A basis avoiding 1 has three
different labels a,b,c with abc = 1. Among at most four
nonidentity labels there is room for at most one such
unordered triple. Two of them would have a pair in common,
which determines the third.

At least one label of such a triple cannot repeat. Otherwise
diag(1,a,a), diag(1,b,b), diag(1,c,c) are equivalent. We may
match their first unit vectors by rational reflection in
the difference of the two unit vectors if different. The
binary complements are then equivalent. It follows that
a/b is a sum of two rational squares. But a/b and c have
the same square class. Writing c = s²+t² gives two
perpendicular vectors (s,t),(−t,s) of norm c in the
ordinary plane. Thus diag(1,c,c) is equivalent to I after
all.

Now select all rays of label 1 and, if there is a triple
avoiding 1, also every ray with one fixed nonrepeating
label of that triple. There is no perpendicular pair among
these selections and they meet every basis. This proves §2.

## 3. Parity in the ordinary metric

Take primitive integer representatives. Write U,V,W for rays
with one, two or three odd coordinates respectively. These
are determined by the norm class. Indeed primitive squared
lengths are 1 or 5, 2 or 6, and 3 modulo eight, respectively.
The valuation at 2 is zero or one and odd squares are 1
modulo eight.

Call the exceptional coordinate of U or V its index, the
odd one in U and the even one in V. Give a V ray the sign
of the product of its two odd coordinates modulo four, with
residues 1,−1. By reduction modulo two and four,

* perpendicular U rays have different indices,
* perpendicular U,V have the same index,
* perpendicular V rays have the same index and opposite signs,
* W is perpendicular only to V.

So every basis has type UUU, UVV or WVV. All three are
required, as in the [arithmetic notes](../../writeup/arithmetic.md).
If UUU is absent select all V of positive sign. If UVV is
absent select all W and the U of index one. If WVV is absent
select U of index one and the V of other indices of positive
sign.

A WVV basis needs two **different** V labels since W cannot
have label 1. Thus there are at least four labels. With only
four there is one U label, necessarily 1 by UUU, a single W
label b, and two V labels c,d with cd = b.

## 4. A modified parity colouring

The W label b is not a sum of two rational squares. To see
this, an odd integer of the form 3 modulo four cannot be
such a sum. Clearing denominators and removing common
powers of two gives the contradiction modulo four. Thus
at least one of c,d, say d, is not a sum of two squares
either, by multiplicativity.

A ray of class d cannot be perpendicular to one of label 1
or to another of class d. Either pair would give a rational
unit ray with a ray of norm d in its perpendicular plane.
Move the unit ray to the first axis by rational reflection.

Choose index one and select the following rays.

* U of index one.
* V of other indices with positive sign.
* V of index one of class d, **regardless of sign**.

There is no conflict by §3 and the preceding observation.
Every UUU and UVV is met. In WVV the two V rays have
opposite signs and the same index, one of class c and one
of class d. Exactly one is selected. This proves the theorem.

In fact the last rule works whenever all U have label 1 and
there are just two V labels. Every W then has their product
as label by coverage. In particular it applies without a bound
on the primitive lengths when the allowed square classes are
1,2,3,6. The four-class case with a nonordinary metric was
already settled in §2.
