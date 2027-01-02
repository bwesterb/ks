# Five forbidden slots fail at nine bases

The eight in [090d](090d-five-blocked-slots.md) is sharp even
if the marks are caused by two compatible choices in a covered
flat system on **29 real rays with thirteen geometric bases**.
There can be nine unhit bases with just five blocked slots, yet
no extension can hit more than seven of the nine.

The system below is colourable. This limits a repair argument
that keeps the initial choices fixed. It does not give a KS
system below 31. In fact [094e](../loose-thirteen/094e-two-pendant-neighbours.md)
excludes its incidence pattern in the uncolourable case.

## 1. The obstruction by hand

The nine lists of available rays are

    P = 0 1         Q = 2 3         R = 4 5         L = 6

    F = 6 8 10      A = 7 8 12      B = 9 10 14
    C = 11 12 15    D = 13 14 15.

The five triples form a pentagon in order F,A,C,D,B.
In addition to perpendicularity within each list, the following
contacts suffice.

    0 ⊥ 9,12       1 ⊥ 6,13
    2 ⊥ 7,14       3 ⊥ 6,11
    4 ⊥ 7,9        5 ⊥ 6,15

**If 6 is selected**, the first three lists can only be hit
using 0,2,4. Hitting P and R blocks all of A. Hitting Q and
R blocks all of B. Hitting P and Q also blocks both A and B.
Thus even hitting just two of P,Q,R loses a further list.
Hitting all three loses two.

**If 6 is omitted**, L is lost and all the other lists must
be hit to reach eight. By symmetry take 8 in F. The symmetry
interchanges 0 with 2, 1 with 3, 7 with 9, 8 with 10,
11 with 13 and 12 with 14. In B one must take 9 or 14.

* Taking 9 forces 1 and 5 in P and R. Now 1,9,5 block D.
* Taking 14 forces 3 in Q. Now 3,8,14 block C.

Seven is attained, for example by 1,2,5,8,9,11.

## 2. A real placement

Put t = (√5−1)/2, h = 1+t, v = 2+t. Use the diagonal metric
(t,v,1), equivalently multiply the first coordinate by √t
and the second by √v in Euclidean coordinates. This places
the **squared cosines** in ℚ(√5).

    0    (v,−1,v)          8   (0,1,0)
    1    (0,1,1)           9   (1,t,0)
    2    (1,t,−t)         10   (0,0,1)
    3    (0,1,v)          11   (1,−1,1)
    4    (v,−1,−h)        12   (−1,0,t)
    5    (0,−t,1)         13   (−1,−t,h)
    6    (1,0,0)          14   (−v,1,0)
    7    (1,0,1)          15   (−1,−t,−1)

Write N(i,j) for the common perpendicular of two rays. For a
diagonal metric G this is (Gi) × (Gj) in the displayed
coordinates. Add the following rays in the indicated order.

    16 = N(0,1)       17 = N(2,3)       18 = N(4,5)
    21 = N(16,18)     19 = N(6,21)      20 = N(6,19)
    22 = N(20,17)

The bases so far are the five in §1 and

    0 1 16      2 3 17      4 5 18      6 19 20.

Select 21 and 22. These are compatible, 21 blocks exactly
16,18,19 and 22 blocks exactly 17,20 on the nine bases.
The available lists are precisely those in §1.

## 3. Covering the two choices

Add six more rays to give both choices multiplicity two.

    23 = N(16,21)             24 = N(17,22)
    25 = N(21,(1,2,3))        26 = N(21,25)
    27 = N(22,(3,2,1))        28 = N(22,27)

The four added bases are

    16 21 23       17 22 24       21 25 26       22 27 28.

These thirteen are all the bases. The only extra pairs beyond
the twelve contacts of §1 are 18,21 and 19,21 and 20,22.
In particular there is no extra pair of ordinary rays, as
required by [094h](../loose-thirteen/094h-all-ordinary-pairs.md).
The full basis F has two nonpendant neighbours A and B, which
is why 094e excludes the pattern. A colouring takes

    4 6 12 14 16 17 25 27.

For an exact check run `python3 -B nine_example.py` from
this directory. [nine_example.py](nine_example.py) works with
integer pairs modulo t²+t−1 and checks all dot products and
all distinctions. It also examines every subset of the
sixteen available rays. Exactly 45 independent subsets hit
seven of the nine lists.
