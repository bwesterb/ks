# An incoming arrow at an ordinary ray with two cubic mates

Use a ray-critical KS family of n distinct real rays in dimension
three with exactly twelve geometric bases. Impose every perpendicular
pair and all twelve bases. As in [056bh](056bh-cubic-arrows.md),
a private ray occurs once, an ordinary ray twice, and a private
ray of degree three is a source. Draw an arrow from each source
to its only perpendicular neighbour outside its basis.

**Theorem.** Suppose an ordinary ray v has a source in each of
its two bases C,D. If any arrow x → v arrives at v, then

1. The basis B of x is the **only predecessor basis** of v.
   In particular there is exactly one arrow to v.
2. Writing p for the number of private slots of a basis,

       p(B) + p(C) + p(D) ≤ n − 24.

   In particular if v has four private mates then at 29 rays
   B has just one private slot. At 30 rays it has at most two.
3. No arrow can enter a private mate of v except in a mutual
   pair, and even that is impossible if its basis has a second
   source.
4. If a source in C or D points to y, every other arrow to y
   starts in B.

The first conclusion here uses only the eight-base theorem
[027c](../zero-arcs/027c-nine-required.md). Compare
[058 §4](../neighbourhood-types/058-deleting-a-closed-neighbourhood.md),
which permits two direct incoming arrows in general, and
[056bq §6](056bq-ten-forcing-one.md), which limits the total
number of private slots of two predecessors.

## 1. Restoring missed bases

Take any independent set S of private sources and delete
their bases. Write R for the union of the remaining bases and
M for the targets of the sources in S which belong to R.
The remaining bases are exactly the geometric ones on R,
since no member of S can occur there.

If M is coplanar, at least nine bases must remain. Indeed
027c selects a common normal while meeting any eight bases,
adjoining it if needed. This gives all members of M zero.
Keep this assignment on R and initially give zero to every
ray outside R. For each deleted basis **still missed**, select
its designated source. Each such source has only one extra
neighbour and that neighbour is zero. The sources are private
and independent, so this gives a colouring, a contradiction.
Using a source only if needed allows its mates to be shared.

If exactly nine bases remain then |R| ≥ 23 by
[056bz](056bz-nine-on-twenty-two.md) using the same normal.
Also **no private source in R** can have its target in
M or outside R unless it conflicts with S. Otherwise add
the source to S, leaving at most eight bases with the new
blockers still in M. This deletion rule applies to any
number of original bases.

## 2. Three sources

Choose sources c,d in C,D respectively. Write c → y and
d → z. Use S = {x,c,d}. They are pairwise nonorthogonal.
Indeed they are perpendicular to v on three different lines,
and a perpendicular pair would complete a basis through v.
The three rays are private and B,C,D are distinct.

The two targets y,z are distinct. A common target would be
the common perpendicular v of c,d. Neither target belongs
to B,C,D. For y, the basis C is excluded by definition.
Membership of D gives y perpendicular to v, so y would be
the other mate of c in C. Membership of B gives y perpendicular
to x, forcing y = v by the common perpendicular of x,c.
The same reasoning applies to z.

Consequently M = {y,z} and the nine remaining bases forbid
giving y,z zero. In particular neither y nor z occurs more
than twice by
[056by8](056by8-threefold-and-another-ray.md). The deletion
has lost v besides the private slots in the three bases, so
the size bound of §1 gives assertion 2.

## 3. Where other arrows could start

Any other source pointing to v is independent of S. It cannot
belong to C,D or B, since two mates in B perpendicular to v
would have v as the third member of B. This contradicts §1.

Now take a source pointing to a private slot t of B, C or D.
If t is one of x,c,d this is possible only in a mutual pair,
since t has just one extra neighbour. In particular it cannot
happen at x since v is ordinary. Otherwise the source is
independent of S unless it shares a basis with one of its
members. By §1 it must therefore belong to B,C,D.

There is no arrow between C and D. Two rays from the different
pairs of mates would complete a basis at v. There is also no
arrow from B to a private mate of v or from a mate of v to
a private slot of B. Indeed for any other slot b of B and
mate a of v, a ⟂ b gives the square x,v,a,b. The vertices
are distinct since a cannot belong to B, which already
contains x perpendicular to v. Contacts involving x itself
use its only arrow to v.

This proves assertion 3 by choosing a different source in
the same basis when one exists. It also excludes any further
predecessor of v through a private slot of B, proving
assertion 1 in full.

Finally another arrow to y cannot originate in C since c
already points to y. It cannot originate in D since c is
the common perpendicular of v and y. A source in R pointing
to y cannot conflict with S, and was excluded by §1. This
proves assertion 4 and its version for z.

## 4. A count at 29 rays

Consider all ordinary rays with four private mates and at
least one source in each of their two bases. **The number of
arrows arriving at these rays is at most the number of bases
with exactly two shared slots.** Indeed each such arrow uses
the only private slot of its basis by assertion 2. In
particular no arrow from a mate of one of these ordinary
rays can point to another, since its basis has two private
slots.

With the notation of §2 at such a ray with an incoming arrow,
the three targets v,y,z have just the three predecessor
bases B,C,D respectively. At y for instance assertion 4
excludes other direct predecessors since B has only one
source. No predecessor can enter the other private slot of C
by assertion 3. If an arrow enters c itself it is the mutual
arrow from y, which is disregarded when forming predecessors
of y by 056bh §1.
