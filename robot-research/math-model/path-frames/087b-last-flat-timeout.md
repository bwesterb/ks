# Eliminating the last flat twelve-basis timeout on 29 rays

**Theorem, computer-assisted.** Let 29 distinct real rays in three
dimensions be covered by exactly twelve geometric bases. Join two
bases if they share a ray. If the components are paths of orders
4, 3, 3, 1, 1, there is a KS colouring respecting all perpendicular
pairs and bases.

This is [flat12 line 41](../flat-data/flat12.txt#L41), ring5 index
335 and cover31 list 336. Together with
[087](087-five-basis-path.md) and the first five exclusions of
[032c](../flat-cost/032c-inside-the-slow-patterns.md), this accounts
for **all seven flat twelve-basis timeout patterns** in that archived
29-ray run. It covers every assignment of extra perpendicularities
consistent with the hypothesis. Higher basis counts and other
twelve-basis lists require separate arguments.

## 1. The unique path of order four

Suppose uncolourability. Write the four bases as

    A — U — F — V.

As in 087, seven rays are ordinary, occurring twice, and 22 are
private, occurring once. Use F as coordinate axes x,y,z in that
order, x shared with U and y with V. Name the planes normal
to the axes H₁,H₂,H₃. The pairs in H₁,H₂ from U,V are the
only pairs of non-axis rays in a coordinate plane. Here a pair
means a perpendicular pair.

Of the nine bases disjoint from F, only A uses a member of
either pair. Its normal is in H₁. Use the sides, side counts
sᵢ and octant words of [087 §1](087-five-basis-path.md).
Again **1 ≤ sᵢ ≤ 3**. The upper bound and the lower bounds
at x,z are unchanged. At y there is just one ordinary mate x.
Hence there must be an extra neighbour by
[046f §1](../winner-backup/046f-both-mates-and-high-rays.md),
giving s₂ ≥ 1.

A free normal in H₁ is private since x has two ordinary mates.
A free normal in H₂ can be ordinary only when s₂ = 2.
Indeed it makes an extra perpendicular pair with y, which by
[066i](../flat-cycles/066i-ordinary-extra-matching.md) can have
no other extra neighbour in this case. That normal accounts
for two sides. There is no such restriction in H₃.

## 2. Counting the forms directly

After removing U,F,V the nine bases consist of A, two paths
of order three and two more isolated bases. Change the signs
of the axes to make the word of A equal to 01. The remaining
sign symmetry is translation of all octant labels by XOR 1.
The planes of x and y have different roles.

Use the ten words of 087 §2. For a three-vertex path choose
the central word and the unordered pair of leaf words, marking
which central slot each leaf shares. The two slots differ.

* For a shared interior take an octant of both words. Two
  sides in the same plane cannot share an interior, by
  uniqueness of the common perpendicular or of the completed
  basis.
* For a shared normal the two words must be identical sides
  in plane 2 or 3. In plane 2 impose s₂ = 2 by §1.

Take the two paths as an unordered pair, and likewise the two
isolated words. Impose the side counts and the octant test of
087 §2. For each octant and each plane there is an interior
triple or a side in that plane omitting that octant. Identify
the two possible sign choices. The independent enumeration
[four.py](four.py) gives **575,070** forms.

## 3. Projection search

Use [rooted.py](../flat-cycles/rooted.py) and
[rooted.cpp](../flat-cycles/rooted.cpp) as in 087 §3.
There is one marked side at H₁, none at H₂. With f repeated
free normals there are 4−f ordinary interiors. Indeed x,y
and the normal of A account for the three remaining ordinary
rays. Among the nine bases require the marked side isolated,
maximum degree two, and two vertices of degree two with all
neighbours of degree one. Since there are four edges this
gives exactly the two paths and the two other isolated words.

The group test at an unpaired normal allows 5−sᵢ ordinary
interior occurrences, at least two. This cannot remove
any of the direct forms. A side on a private normal uses
at most two. If two sides share a normal they have just
one further shared slot between them in their path.
The check below compares the complete sets, after converting
each generated record back to its two paths and isolated
words.

Use the extra pair tests of 087 §3, including 066i. The
stronger exclusion [066j](../flat-cycles/066j-no-ordinary-extra.md)
is unnecessary for this calculation. Run here with assertions
enabled, using a C++20 compiler supporting unsigned 128-bit
integers and GNU vectors.

    python3 -B ../flat-cycles/rooted.py 41 --emit | python3 -B four.py
    python3 -B ../flat-cycles/rooted.py 41

The 609 initial word lists give all 575,070 direct forms
exactly once. The extra pair search used **2,320,718,880**
rows in **553,567,079** nodes with **zero unresolved leaves**.
