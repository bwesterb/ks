# The complete pattern at five rational norm classes

Let X be a ray-critical uncolourable family of distinct real
rays in dimension three with rational squared cosines. Use all
geometric bases and perpendicular pairs. By
[049i §1](../fields/049i-rational-placements.md) rotate to
primitive integer representatives. The rest of the argument
works directly for rational rays.

The labels in [081](081-five-norm-classes.md) are the squarefree
parts of the squared lengths. Equivalently they are the square
classes of tan² θ at the respective pivots. Products of labels
below are taken modulo squares.

**Theorem, by hand.** Suppose exactly **five labels** occur.
There is just one possible pattern. Let A,B,C,D,W denote
respectively the rays of the following five labels.

| Set | Label | Label modulo eight | Odd coordinates |
|:---:|:---:|---:|---:|
| A | 1 | 1 | 1 |
| B | a | 5 | 1 |
| C | c | 2 | 2 |
| D | d | 6 | 2 |
| W | b = cd | 3 | 3 |

The labels a,c are sums of two rational squares. The only possible
basis types are

    AAA,     ABB,     ACC,     WCD.

The last three are compulsory. For every coordinate index i
there is an extra perpendicular pair of types **B,D** of index
i, and a WCD basis of that index on its two even-norm rays.
At least two indices occur at ACC bases.

There must be **irrational turns in units of π at label 1**.
More precisely, if all such turns at label 1 together span
one dimension over ℚ modulo π, then c is **2 or 2a**.
The [next note](081d-equality-at-four-angles.md) uses this
to sharpen the equality case of the angle bound.

## 1. Parity and a useful colouring

Use U,V,W for the rays with one, two or three odd coordinates.
Split U into A and B by norms 1 and 5 modulo eight. Split V
into C and D by norms 2 and 6 modulo eight. These names make
sense with any number of labels. The norm and the squarefree
label have the same residue modulo eight since the square
removed is odd. The index of a U or V ray is the position
of its exceptional coordinate, odd at U and even at V.

In addition to [081 §3](081-five-norm-classes.md) we use

* a perpendicular U,V pair must be AC or BD,
* the possible basis types are AAA, ABB, ACC, BDD and WCD,
  before using any bound on labels.

For the first rule put the common index first, writing the
two primitive vectors as (u,2s,2t) and (2v,w,z), with u,w,z
odd. Then v ≡ s+t modulo two by orthogonality. Odd v
corresponds to B,D, even v to A,C. For a basis the product
of the three norms is a square. Thus UUU has zero or two
B members, and WVV has one member each of C and D, as
seen by reducing the latter product divided by four modulo
four. This proves the rules.

Both C and D occur since WVV is necessary. A occurs by UUU.
For **each** i, a WCD basis uses index i on C,D. Otherwise
select all U of index i and the V of other indices with
positive sign as in 081 §3. Also at least two indices occur
on UVV. Otherwise select all W and all U of the sole index
in question.

One label in D cannot repeat on perpendicular rays. Such
a pair would have a rational common perpendicular of label
1, contrary to the AC,BD rule. More generally, two D labels
whose quotient, after cancelling powers of two, is 1 modulo
eight cannot occur perpendicularly. Indeed the common normal
would be in A. The residue of an odd rational with odd
denominator is understood by inverting its denominator
modulo eight.

When D is independent, an **edge BD at every index** is
necessary. If one index i lacks this edge, select

1. all U of index i,
2. all D of index i,
3. the V of other indices with positive sign.

There is no conflict. Every basis is met, since in a WCD
basis at index i the D ray is selected. At another index
the perpendicular V pair has opposite signs. This general
argument will also be used in 081d.

## 2. Five labels

At least four of the labels are needed for A,C,D,W. If B
is absent then D needs at least two labels by §1. But every
D ray is covered by a WCD basis, forcing its label to be the
product of the sole labels in W and C. This is impossible.
Thus there is exactly one label in each part.

The product rule in UUU forces the A label to be 1. A BDD
basis would give a = 1, impossible. Every B therefore occurs
in ABB. Every UVV is ACC, and the required BD edges are
outside all bases. Both a and c are sums of two rational
squares by taking the norm in a plane perpendicular to a
rational unit ray. Use a rational reflection to put that
ray on a coordinate axis. This proves the basis statements.

## 3. What turns at label 1 must connect

Make a graph on the three labels 1,a,c. Join two different
labels when rays with those labels have a common neighbour
in A. The two neighbours of that pivot lie in different
frames, since two mates at a unit pivot have equal labels.

**This graph is connected.** We exclude each isolated label
by giving a colouring. The neighbours of any A ray are all
in A,B,C.

* If 1 is isolated, A rays with an A neighbour have only
  A neighbours. On these select index one. Select all
  remaining A and all W. This works since every AAA is in
  the first group and every ABB or ACC uses the second.
* If c is isolated, select all A with a C neighbour, all
  W and all remaining U of index one. The first group
  has only C neighbours, so every UUU is met by index.
* If a is isolated, select all A with a B neighbour.
  They have only B neighbours. On the other A select index
  one. Leave B,W off. Select D at index one and the V of
  positive sign at other indices. This hits every ABB at
  the first group, every AAA by index, and ACC and WCD
  by the indicated index and sign rules. D is independent.

For every edge of this graph take a turn θ from rays of
the corresponding labels at a common unit pivot. The
class of cos² θ is the product of those labels. By
connectivity these classes generate a subgroup containing
both a and c. They are independent modulo squares, since a
is odd and nontrivial while c is even.

## 4. A single angular generator

At a unit pivot tan θ is rational, and cos² θ and sin² θ
have the same square class. Include all integer sums and
differences of turns at unit pivots, and π/2. Their tangents
are rational or infinite. Assign to such an angle the class
of its nonzero squared cosine or squared sine. This is a
homomorphism from the additive group of angles to rational
square classes, trivial on π/2. Indeed the addition formulas
give a product of the two cosines times a rational number
for each sine and cosine of a sum, after quarter-turns if
needed. At least one output is nonzero.

The finite-order part modulo π/2 contributes at most the
class 2. In fact a rational multiple of π with rational
tangent is a multiple of π/4 by [081b §1](081b-four-independent-angles.md).
So §3 already requires an irrational turn. If the rational
rank modulo π is one, the finitely generated group modulo
π/2 is cyclic up to torsion. Its image has dimension at
most two over the binary field, and dimension two requires
the class 2 to occur. By §3 the image is then precisely
{1,a,c,ac}. Hence c = 2 or 2a.

In that rank-one case some **integer combination** of the
unit-pivot turns equals π/4 modulo π/2. The argument does
not assert that this is a single comparison.
