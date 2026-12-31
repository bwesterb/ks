# Two additional interiors cannot replace a missing plane ray

**Theorem, computer-assisted.** Fix the coordinate frame of either
[Conway–Kochen 31 or Peres 33](047b-twelve-forces-conway-kochen-or-peres.md).
Suppose a real KS system contains its twelve interior rays and
at most two more interiors. It must contain **all** the plane rays
of the original example, including the three axes.

We allow arbitrary real coordinates on all additional rays.
This deals with a recurring partial determination of the geometry
in searches by interior count. It does not classify systems with
fourteen interiors in general.

## 1. Old and new rays

Write C for the twelve specified rays, P for the old plane rays
and O = C ∪ P. Both O's are ray-critical and equal the completion
of C from [047](047-twelve-interior-rays.md). This adds the axes
and, for each x in C and each axis a, the normal x × a and its
perpendicular mate in the plane a⊥.

We may impose all geometric bases and pairs. Keep C, and delete
other vertices while preserving uncolourability until no further
such deletion is possible. Every remaining vertex outside C has
degree at least three and occurs in a basis. Otherwise it can be
restored at zero if in no basis, or assigned the remaining value
if its only neighbours are its two mates in one basis.

Every non-axis plane ray has possible neighbours among the
axes and plane rays only at its axis and its unique plane mate.
Consequently any such ray still present has an interior neighbour,
and all the rays left are among the completion of the remaining
interiors. A plane ray outside P has no neighbour in C, and its
mate also lies outside P.

With no new interior the result follows from criticality of O.
With one, the argument and exact test of
[047c §4](047c-thirteen-interiors.md) apply. They require only
that the extra interior lies in a basis. For the rest assume two
extra interiors x and y remain.

## 2. Finite cases

First consider the case where both x and y occur in bases that
do not involve the other. Each must then complete an old edge.
Indeed two plane rays cannot complete a basis with an interior,
and any plane normal perpendicular to an old interior is old.
This covers in particular all x,y that are not perpendicular.

Otherwise x,y occur together in a basis. Their common normal
is unique. Call it h. We claim any new plane ray must be h.
If it is in a basis with two interiors, they must be x and y.
The only other possible basis uses its axis and its plane mate.
Both new plane rays would then need an interior neighbour.
These must be different, since the common normal of the two
rays is the axis. This would give perpendicular projections of
x,y in that plane. But x·y = 0 and the omitted coordinate product
is nonzero, a contradiction.

* If h is old, x and y each have at least two old neighbours by
  degree. Thus x belongs to the finite set U of interior rays
  outside O that are common normals of two old rays. For each
  such x and each old h perpendicular to it, test y = x × h in U.
* If h is new, let a be its axis. If at least one of x,y, say x,
  has two old neighbours, it lies in U. Then h = x × a determines
  y = x × h. Require at least one old neighbour of y, by degree.

The exact counts before any colouring test are as follows.

| O | Size of U | Single edge completions | Pairs of completions | Old h with x,y in U | New h as above | Union of pairs |
|---|---:|---:|---:|---:|---:|---:|
| Conway–Kochen | 116 | 20 | 190 | 16 | 20 | 226 |
| Peres | 184 | 24 | 276 | 0 | 24 | 300 |

For every pair the checker completes C ∪ {x,y}, then deletes
**each single member of P** in turn. All the resulting systems
are colourable. Thus a system in these cases missing even one
old plane ray is colourable by restriction.

## 3. The possible continuous family

It remains that h is new and x,y each have just one old neighbour.
The only additional neighbour of h can be its axis a, since
its mate cannot remain. By degree, a is present. If some p in P
is absent, colour O minus p with a prescribed zero at a. The
checker verifies such a colouring for every p and each surviving
axis. Restrict it to the old rays present. Restore h at one and
x,y at zero. This meets their only base and respects every
perpendicularity. Thus P is again present in full.

## 4. Checking

After the single-interior tests of 047c, run here with assertions
enabled

    python3 -B two_extras.py

The [checker](two_extras.py) uses the arithmetic of
[recover13.py](recover13.py) over ℚ(√2). All directions in §2
are obtained by cross products of old rays or previously computed
directions. The check in §3 only uses old rays. Each colouring
search branches on a remaining basis, trying each available
selection and blocking its perpendicular neighbours.
