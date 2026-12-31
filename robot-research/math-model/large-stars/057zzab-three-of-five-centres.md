# Three fixed centres force a regular tournament on five stars

Use the five centres of
[057zzaa](057zzaa-five-bowties.md) §5. Each centre
is the common member of a positive number of listed
bases, called wings. All mates are private and the centres
are pairwise nonorthogonal. There are no other rays or
listed bases. Impose every perpendicular pair.

Call a centre **fixed** if it cannot be omitted while
retaining at least three other centres. Draw i → j when
a wing mate of centre i is perpendicular to centre j.

**Theorem, by hand.** If three centres are fixed, every
pair has an arrow, and each centre has two incoming
and two outgoing arrows. Numbering the centres cyclically
modulo five, each points to its two immediate successors.
A fixed centre uses both mates in the same wing for its
arrows. So the five centres use **at least three distinct
right angles of projection** as in 057zzaa §1.

## 1. Two simultaneous switches

Fix three of the fixed centres. As there, a fixed centre
needs a wing with both mates blocked. Call an outgoing
arrow low at its **target** if that target has fewer than
two outgoing arrows. Write dᵢ for the number leaving i.

* A fixed i with dᵢ = 2 cannot point to a low target.
* Suppose i is fixed with dᵢ = 3, and a mate in its
  fully blocked wing is blocked by just one centre j.
  Then dⱼ is positive.

Indeed in either case omit i and j, choosing at i the
mate perpendicular to j. This mate has no conflict with
any wing at j by uniqueness of the common perpendicular.
In the first case no arrows remain at any other wing
of i, while j has at most one arrow by assumption.
In the second, if dⱼ = 0, at most one arrow remains in
the other wings of i. Thus the remaining wings on both
sides together have at most one prescribed choice.
Use the path argument of 057zzaa §5 to fill them.

## 2. Counting the arrows

At most one arrow occurs per unordered pair, and all
three fixed centres have outgoing degree at least two.
Call a centre high when its outgoing degree is at least
two and low otherwise.

**Four high centres.** Suppose k of the three designated
centres have degree two. By the first switch all k miss
the low target. The sum of the four high degrees is at
least 2k + 3(3−k) + 2 = 11−k. But the high centres have
at most six arrows among themselves and 4−k to the low
one. This is impossible.

**Three high centres.** They are the three designated
centres. If one has degree two it points to both others.
Each of these must then have degree at least three since
it cannot point back or, at degree two, to a low target.
This requires arrows in both directions between them.

So all three have degree at least three. They use all
nine pairs incident to a high centre, hence form a directed
triangle and point to both low centres. At least one low
centre A has no outgoing arrow. Call the other B.

At any high centre the mate pointing to A cannot be a
mate with just this one arrow in the fully blocked wing,
by the second switch. If two arrows from the same mate
point to different centres, that mate is their common
perpendicular. Thus **those targets cannot have an arrow
between them**. In the present case the only possible
double target is A,B, and at most one mate in the entire
system could use it.

If B also had degree zero, at a high centre without
a double target the fully blocked wing must use at least
one of A,B. This violates the second switch. So B points
to A and no double target is available. The fully blocked
wing at each high centre therefore points to B and the
next high centre in the directed triangle. As in 057zzaa
§1 the absolute overlap with B strictly decreases along
this triangle. This is impossible.

All five centres must therefore be high. The ten available
pairs give exactly two outgoing arrows per centre and
one arrow per pair. Number any centre 0 and its two
targets 1,2 with 1 pointing to 2. Number the remaining
two so 1 points to 3. This forces the cyclic order stated
in the theorem. No double target is possible, and each
fixed centre uses its two outgoing arrows in one wing.
The three opposite pairs used in the corresponding
projection identities are distinct by the cyclic order.

## 3. Consequence at ten bases

Suppose a colourable system of at most 25 real rays
with all geometric bases and pairs has ten bases and
three forced ones. Then **every ray occurs at most twice**.

Indeed by [056bq](../base-types/056bq-ten-forcing-one.md)
there are exactly 25 rays and they are covered. An
uncovered ray could be deleted and restored at zero.
By 057zzaa §4 the three forced ones are ordinary centres
with private mates. Four bases remain on ten rays, with
two excess occurrences. If a centre X occurs three times,
the four bases are a star at X and one disjoint basis.

Select X on the seven other bases by
[027c](../zero-arcs/027c-nine-required.md). The colouring
selects the three forced ones and a member of the disjoint
basis. We have five centres exactly as in the theorem.
So X must receive two arrows, including one from a forced
centre. Let v be the mate supplying that arrow. Drop its
wing. The other nine geometric bases still contain X
three times and forbid v at one, since this would give
the forced centre zero. This contradicts
[056bp10](../base-types/056bp10-no-threefold-horizontal.md).

The only remaining two shapes are two disjoint bowties
or a path of three bases with a disjoint fourth basis,
where successive bases on the path intersect once.
