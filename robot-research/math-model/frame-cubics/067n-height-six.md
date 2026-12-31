# Sharp order for the xyz construction through integer height six

Use rays with primitive integer coordinates of absolute value
at most six, in a common orthonormal frame. Let A be the
coordinate basis. Impose at most one selection on each
perpendicular pair and exactly one on each required basis.
Suppose every required basis except possibly A has permanent
zero, using its three columns of coordinates. Equivalently
its pairing with the harmonic cubic xyz is zero.

**Theorem, eight finite witnesses and a hand count.** The
following minima for uncolourability are attained simultaneously.

| Requirements | Minimum rays | Minimum required bases |
|---|---:|---:|
| A list of bases | **88** | **43** |
| All geometric bases | **91** | **46** |

The 91-ray set is unique up to signed coordinate permutations.
It is the system of [067l](067l-coloop.md). Both constructions
have height five. Under the permanent condition, five is the
smallest possible height as well.

The restriction on the cubic and the coordinate box matters.
The result gives no minimum over other cubics or larger boxes.

## 1. The finite part

Take the seeds A through F of 067l §1. The complete catalogue
starts with 865 rays in the box. Take A and all frames of
permanent zero. This gives **136 bases covering 277 rays**.
Their coordinate permutations and sign changes stay in
the catalogue. Uncovered rays can always be assigned zero.

The following claims refer to **required** bases in any
uncolourable subfamily of the catalogue.

1. All 16 bases in the orbits of A, B and C are required.
2. Either all three displayed seeds D, E, F are required,
   or all three with the last two coordinates interchanged
   are required. The same alternative holds after any common
   signed permutation of coordinates.

Indeed omitting A gives a colouring by [067i](067i-seven-listed-bases.md).
For the other claims use [height_six.py](height_six.py).
Run `python3 -B height_six.py` here. The script lists
primitive rays up to sign, completes every perpendicular
pair by its primitive cross product, checks membership
in the box and tests the permanent by integer arithmetic.

Each witness is a set of selected rays encoded by a bit mask
on the 277 covered rays in lexicographic order, starting at
zero. Use primitive representatives with first nonzero entry
positive. All selected pairs and all basis counts are checked
directly. Two witnesses miss just B or just C respectively.
Their orbits under the full signed permutation group are
the same as in 067l. Six more witnesses miss just one of D,
E, F and one of the interchanged D, E, F. Interchanging
the last two coordinates identifies the nine ordered choices
in pairs off the diagonal, leaving six to verify. This proves
both claims since a colouring of the larger list restricts to
every subfamily.

## 2. Sharing the added bases

The 16 required bases of A, B and C cover 25 distinct rays.
Use each of the three coordinate axes in turn as first axis,
taking the other two in cyclic order. For this fixed first
axis write

    S(a,b) = diag(1,a,b),          a,b in {−1,1}.

For each of the four choices (a,b), take one required triple
of bases from claim 2. Call its choice direct if we apply
S(a,b) to D, E, F as displayed. Call it reversed if we first
interchange the last two coordinates and then apply S(a,b).
If both triples are required, choose either.

The counts below follow directly from the three seed rows.
Each D or F supplies two new rays and each E supplies three.
Different such bases supply disjoint new rays. Indeed the
sorted absolute coordinates of the new rays are respectively
123 and 145 for D, 223 and 334 for F, and 034 and 345 for E.
Each of these rays determines its own basis from the list of
possibilities, by the coordinate signs and the position of
the entries. In particular the distinguished first axis is
read from the coordinate of magnitude 2 on 123, 4 on 145,
3 on 223, 4 on 334, 3 on 034, or 4 on 345.

* The four D bases are distinct, since the positions of 1
  and 3 in the 123 ray also distinguish the two orders.
* The reversed F basis at (a,b) equals the direct F basis
  at (−a,−b). Each F can thus be used at most twice, leaving
  at least two F bases.
* A direct E depends only on b, via its 034 ray (3,0,−4b).
  A reversed E depends only on a, via (3,−4a,0). There are
  at least two E bases. Equality requires the four choices to
  have the same order. Indeed a direct pair of sign choices
  with b fixed and a reversed pair with a fixed have one
  choice in common, so cannot cover all four.

If the four orders agree there are four F and two E, giving
ten added bases and 22 new rays. Otherwise there are at
least two F and three E, giving at least nine added bases
and 21 new rays. Over the three first axes we therefore
need at least 16+3·9 = 43 bases and 25+3·21 = 88 rays.

For equality take the direct order when a = 1 and the reversed
order when a = −1 at each first axis. This gives exactly
two F and three E there. Use all 16 bases of A, B and C.
Any colouring would choose a coordinate ray, then one sign
in each of the two remaining B bases. The contradiction of
067l §2 applies after choosing those signs, with the other
two axes interchanged if the corresponding choice is reversed.
Thus this 88-ray list is uncolourable. The function
`listed_example()` in the checker returns the 43 triples.
The rays have three further geometric bases.

## 3. Requiring all geometric bases

Count the E bases again, grouping their 034 rays by the
unordered pair of coordinates in their support. On a given
pair the four possibilities are

    (3,4),    (3,−4),    (4,3),    (4,−3).

These split into two perpendicular pairs. Either pair with
the remaining coordinate axis makes a geometric basis
of nonzero permanent, of absolute value seven in primitive
coordinates. This violates the hypothesis. Thus at most two
E bases are available per unordered coordinate pair, at most
six in total.

There must consequently be exactly two at each first axis.
All four orders at that axis agree. Draw an arrow from it
to the other coordinate in its two 034 rays. A reverse arrow
would violate the same bound of two. Thus the arrows form
a directed three-cycle, unique up to relabelling. This forces
exactly the 46 bases of 067l as a subfamily and uses its
91 rays. That note checks that the 46 are all the geometric
bases on those rays. This proves both full-family bounds and
the uniqueness assertion.

As a cross-check, `count_check()` in the script tries all
2¹² choices of orders. Only the two cyclic choices survive
the perpendicular-pair test on the 034 rays.
