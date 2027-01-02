# Two choices cannot cause the obstruction with two stars

Consider nine distinct bases of real rays in dimension three,
including all geometric bases on their union. Mark rays and
count a mark once per occurrence. Call the unmarked rays
available. A repair is an independent selection of available
rays meeting at least eight of the nine bases.

**Theorem.** Assume there are at most five marks.

* With **four or fewer** marks, a failure needs **at least
  eighteen** distinct available rays.
* If the marks come from **two** independent choices missing
  the nine bases, a failure on sixteen available rays has to
  be one of the **two pentagons** of
  [090f](../matching-cuts/090f-smallest-nine-basis-failures.md).
  The obstruction consisting of two three-leaf stars and an
  isolated basis cannot occur.

The arguments are by hand given the classification in 090f.
For the second assertion a ray is marked exactly when
perpendicular to at least one choice. Neither the number of
other bases nor the multiplicities of the two choices matter.

## 1. Four marks

At most three marks admit repair by 090f §2. Suppose four
marks fail with at most seventeen available rays. By 090f
there are exactly seventeen. They occur 23 times. At least
eleven occur only once. Mark **any** one of those eleven.
This gives a failed repair with five marks on sixteen available
rays. By 090f the nine available lists now have lengths

    1,2,2,2,3,3,3,3,3.

Thus all eleven or more rays of weight one had to lie in
lists of the **same** original size. Otherwise the resulting
multisets of lengths would differ. They could not all lie
in lists of size two, since then the original lengths would
be four twos and five threes, giving just eight such slots.
Deleting a singleton would leave an empty list. So they all
lay in triples, and there were originally two lists of length
two. Both of these therefore contain only repeated rays,
including after adding the fifth mark.

This is impossible in every obstruction of 090f. In the
pentagons, five of the six repeated rays are already used
twice in triples. In the two stars, three are already used
twice in triples and the other three form a triple together.
A list of size two cannot use two members of a triple since
a pair has a unique common perpendicular. Thus each list
of size two contains a weight-one ray, giving a contradiction.

## 2. A symmetric set of five marks

Here is the obstruction to using just two choices. Suppose
three marks have representatives n₁,n₂,n₃ cyclically permuted
by a rotation of order three about s. Suppose the nᵢ span
three dimensions, with s·nᵢ nonzero. Let the remaining two
marks p,q complete s to a basis. **No two independent rays
missing that basis can jointly be perpendicular to all five
marks**, meaning each mark is perpendicular to at least one
of the two rays.

Indeed one choice x must block two of the nᵢ, say n₁,n₂.
It cannot block n₃. Neither choice can block both p and q,
since that would make it s. Say x blocks p, so the other
choice y must block q and n₃. But

    p ∥ s × (n₁ × n₂) ∥ n₁−n₂,

since s·n₁ = s·n₂ ≠ 0. By cyclic symmetry
n₁·n₃ = n₂·n₃. Hence p is perpendicular to n₃ as well as
to q. These last two rays are distinct since s·n₃ ≠ 0.
Thus y would be p, which lies in the missed basis and is
perpendicular to x.

## 3. Application to the two stars

By 090f §1 the sixteen available rays in this case are
Yu–Oh and the extra golden basis. The singleton list is
one body diagonal s. Each other body occurs in a pair
list with its perpendicular golden ray. In the coordinates
of [073d](../three-colours/073d-six-among-sixteen.md)
take s = (1,1,1). The three pairs are cyclic permutations
of

    (1,t,1+t), (1,1,−1),       t = (√5−3)/2.

Their three marked completions nᵢ are cyclic permutations
of (−1−2t,2+t,1−t), whose coordinate sum is 2−2t ≠ 0.
The rotations cycle the coordinates. The three vectors
span since their sum is a nonzero multiple of s and their
projections into its perpendicular plane are nonzero and
120 degrees apart. The singleton list supplies exactly the
two remaining marks p,q. Section 2 now rules out two
choices. This proves the theorem.

## 4. Consequence for the thirteen-basis case

Use the hypotheses and notation of
[107v](107v-five-marks-at-twenty-nine.md). For **any** two
compatible ordinary rays with M ≤ 5, extension to twelve
bases is guaranteed if **ζ ≤ 2**.

For M = 5 there are at most sixteen available rays.
The pentagons are impossible by
[094e](../loose-thirteen/094e-two-pendant-neighbours.md)
as explained in 090f §1. For M ≤ 4, increase M to four on
private rays to obtain 15+ζ ≤ 17 available rays. Section 1
then applies. In particular with these hypotheses one can
drop the exception for two full bases in 090f §4.

## 5. Three choices suffice to cause the obstruction

There is a sharp example on **line 342** of
[flat13](../flat-data/flat13.txt). It has thirteen bases on
29 covered rays, no extra pair of ordinary rays, and two
full bases each with at least two pendant neighbours. It is
colourable. One ordinary choice and two private choices
together hit four bases but cannot be extended to hit twelve.

Use the coordinates in §3 and cycle by sending (a,b,c) to
(b,c,a). Take

    x = n₁ × n₂,       p = s × x,         q = s × p,
    y = n₃ × (1,2,3),  z = q × (3,2,1),   d = y × (5,3,7).

Complete the three pairs and the singleton as in §3. The four
further bases complete the pairs

    (x,p), (x,n₁), (z,q), (y,d).

The choices are independent. Of the five marks, x blocks
n₁,n₂,p, y blocks n₃, and z blocks q.
The unmarked rays on the other nine bases
are exactly the first weighted support of 090f. The
[checker](two_stars.py) verifies the coordinates, line
number, complete colouring and maximum repair with integer
arithmetic in the golden field.

    python3 -B two_stars.py
