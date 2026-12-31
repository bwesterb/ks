# Four independent turns force four of the five norm classes

Continue with a ray-critical KS family with rational squared
cosines. Write r for the rational rank of all turn angles
modulo π as in [081b](081b-four-independent-angles.md).
Labels are the square classes of tan² θ, attached to
pivots as in [081](081-five-norm-classes.md).

**Theorem, by hand.** Suppose r = 4, the minimum possible.
Then the complete list of labels is

    1, 2, 3, 6, a,

where a is squarefree, **a ≡ 5 modulo 24**, and **each prime
factor of a is 1 or 5 modulo 24**. The first possibilities
are 5 and 29. Every turn at label 3 is rational in units of π.
At each other label the turns have rational rank one modulo π.
Thus any two linearly independent turns modulo π at one
pivot label, or any turn at 3 irrational in units of π,
rules out r = 4.

In particular the [five-class pattern](081c-equality-at-five-classes.md)
holds. For positive primitive norms at most 28, r = 4 forces
the squarefree parts of Conway–Kochen 31. This is a restriction
on classes and angles. No bound on primitive norms is assumed
in the theorem, and we have not established the realisability
of a second value of a.

The proof also shows that if just **four labels** contribute
irrational turns, even without the rank bound, then there are
five labels and all turns at 3 are rational in units of π.

## 1. Six labels would require two exceptional ones

Use [049i §1](../fields/049i-rational-placements.md) to work
in the ordinary rational metric. Use A,B,C,D,W and the
index and sign colouring of 081c §1 throughout. The label
sets of the five groups are disjoint by reduction modulo
eight. Every ray belongs to a basis and has at least one
further neighbour by criticality.

By 081b, at least four labels contribute irrational turns
in units of π, and their rational ranks modulo π **add**
across labels. Indeed the conjugation argument of 081b §4
can be applied to the sum of any number of turns of each
fixed label in a relation. Only the labels 1,3 can have
rational turns.

Assume just four labels contribute irrational turns.
There are five or six labels by 081. If six, 1 and 3 both
occur with all their turns rational. In this case we have
the following two rules from 081b §1.

1. At a pivot of label 1 the two mates of a basis have
   some common label h. Every other neighbour has label
   2h, and at least one exists. Thus the neighbour labels
   consist of one U label k and one C label 2k. They
   cannot involve D, and 2 times a C label gives a U
   label at this pivot.
2. At a pivot of label 3 in a WCD basis, all neighbours
   have one of its two mate labels c,d = 3c.

We rule out all six-label cases in §§2–3.

## 2. If 1 is the only U label

D must have at least two labels since otherwise D is
independent and 081c §1 requires B. The remaining labels
must include C and W. Every D ray occurs in WCD, so its
label is one of the products of a W label and a C label.
There are exactly two D labels. The counts for C,W are
1,2 or 2,1.

* With one C label, the two D labels have odd parts with
  quotient 1 modulo eight, since both W labels are 3
  modulo eight. Again D is independent by 081c §1.
* With two C labels, the sole W label is 3. Every
  neighbour of a U ray in V has label 2 by rule 1.
  In particular every UVV uses two rays of label 2.
  Use rule 2 to separate W into those with mate labels
  2,6 and the others. Select **all the others**. On
  the U rays and the rays of labels 2,6 use the modified
  parity rule of 081c §1, treating label 6 as D.
  Set every other ray to zero. This works since 6 is
  independent and the chosen W have no neighbours among
  the other selections.

## 3. Two or more U labels

If C and D each have one label, W also has only one since
it occurs only in WCD. Then there are three U labels,
1,h,k. Every UUU has label 1 and two equal labels, by
the product rule. Every UVV uses label 1 since both V
labels in it are equal. Thus h and k must each occur
in a basis with 1. By rule 1, both 2h and 2k must be
C labels, impossible.

This leaves two U labels 1,h, a single W label 3, and
three V labels. Every WCD uses the same two labels c,d.
Indeed two different such pairs would require four V
labels, as multiplication by 3 pairs them up.

**Two D labels.** Write f for the other D label. The
single C label c must be 2 or 2h by rule 1. Every UUU
has labels 1,1,1 or 1,h,h. Every UVV uses 1,c,c or
h,d,f by the product rule and 081c §1. Indeed f must occur
in h,d,f since it cannot occur in WCD. Thus h belongs to B.

* If c = 2h there is no perpendicular pair of label 1
  by rule 1. Select all rays of labels 1 and d. These
  are independent and meet every basis.
* If c = 2 no basis has labels 1,h,h by rule 1. Select
  label 1 at index one, d at index one and the V of
  positive sign at other indices. This meets 1,1,1
  by index, and each h,d,f and WCD at index one by d.
  It also meets 1,c,c. Again there is no conflict.

**Two C labels.** There is only one D label d. Thus B
occurs by 081c §1, so h is a B label. There is no BDD
basis. Every B occurs in a basis with labels 1,h,h.
Every UVV has label 1 at its U ray. Split rays of
label 1 into two groups according to their neighbour
labels in rule 1,

    group I       1, 2              group II       h, 2h.

In both cases below select all of group II, no B, and
the members of group I of index one. This meets all UUU
without conflicts. A basis of three unit labels uses
group I only. A basis with B uses group II.

* If c = 2, also select d at index one, and rays of
  labels 2 and d of positive sign at other indices.
  Leave all W off. Every WCD and every UVV through
  group I is met. Every UVV through group II has both
  V labels 2h, left off.
* If c differs from 2, also select every W and the
  rays of label 2 of positive sign at indices other
  than one. By rule 2 these V rays have no W neighbours.
  Again all UVV and WCD are met.

This exhausts the cases and excludes six labels.

## 4. The fifth label

There are five labels, and [081c](081c-equality-at-five-classes.md)
shows that 1 contributes irrational turns. Thus W has
label b = 3 and only rational turns. Now impose r = 4.
Each of the four contributing labels has rank one, so
the same note gives c = 2 or 2a and d = 3c.

We record two rational representations. First a is a sum
of two squares by 081c. Next a perpendicular pair of labels
a,d exists by the BD edge statement there. Put a ray of
label a at (s,t,0) with s²+t² = a by rational reflection
after rescaling. Its plane has rational orthogonal axes
of squared lengths 1,a. Since d is 6 or 6a, this gives

    6 = x² + a y²                                      (1)

with rational x,y. In the case 6a divide the represented
value by a and exchange the two terms, replacing the first
coordinate by its quotient by a.

The squarefree a is prime to 3, since a sum of two
rational squares has even order there. Thus (1) forces
a ≡ 2 modulo three. If a were 1 modulo three the order
of its right side at three would be even, by dividing
out the largest common power of three and reducing.

In a WCD basis the C ray is in the plane normal to a
ray of label 3. Move that normal to (1,1,1) by rational
reflection and scaling. Its plane has rational orthogonal
axes (1,−1,0) and (1,1,−2) of squared lengths 2,6. Thus
c = 2a would give a = u² + 3v² with rational u,v. The two
terms have orders of opposite parity at three, so a
unit represented in this way is 1 modulo three. This
contradicts the preceding paragraph. Therefore c = 2
and d = 6.

Finally let p be any prime factor of a. Then p ≠ 2,3.
Since a is a squarefree sum of two rational squares,
−1 is a square modulo p. In (1) the two terms again
have orders of opposite parity, this time at p. The
order of x is zero and y is integral at p. Thus 6 is
a square modulo p as well. By quadratic reciprocity
these two conditions give p ≡ 1 or 5 modulo 24.
Combining a ≡ 5 modulo eight with a ≡ 2 modulo three
proves the asserted residue of a.
