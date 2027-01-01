# The exact cap threshold for five real bases

**Theorem, computer-assisted.** For any unit pole h and at most
five orthonormal bases in real dimension three, there is an
independent set of rays meeting them all with

    (h·v)² ≥ D = 1−2/√5 = 0.1055728090…

for every selected unit representative v. No perpendicular pair
may be selected, even across bases. **The constant is best possible.**
The obstruction at equality is already visible in a regular pentagon.

Consequently any closed cap of angular radius less than
asin √D ≈ 18.96071° misses at least **six** listed bases of
an uncolourable family. Indeed the rays in the cap are mutually
compatible. A perpendicular to one of them has squared height
less than D by Bessel's inequality. If at most five bases were
missed, the theorem would complete the selection. In particular
two rays missed together by at most five bases have angular
separation at least 37.92°. For exactly two prescribed rays,
[027g](../zero-arcs/027g-five-contexts.md) gives a stronger bound.

This improves the five-base guarantee 37/400 of
[027e](../zero-arcs/027e-propagating-margins.md), allows any
number of prescribed rays in the cap and adds a fifth sharp
threshold to [099b](../local-forcing/099b-sharp-angles-in-critical-systems.md).
We use the word height for a **squared** height below.

## 1. The pentagon and attainment in ray-critical systems

Put F = 1/√5, so 2F+D = 1. Take h vertical and take

    aⱼ = (√(1−F) cos(4πj/5), √(1−F) sin(4πj/5), √F)

for j modulo five. Consecutive rays are perpendicular since
cos(4π/5) = −F/(1−F). Nonconsecutive distinct rays have positive
product. Complete each edge to a basis with a ray nⱼ of height D.
If only heights above D are allowed, one must choose exactly
one end of every edge of an odd cycle, impossible.

This example also gives **attainment of the cap bound with five
misses in a ray-critical KS system** when the order is unrestricted.
Mark (aⱼ+aⱼ₊₁)/√2, of height 2F = 1−D. Each mark blocks the
corresponding nⱼ. They are compatible with one another and
cannot be extended over the five bases. Among the original
slots every geometric basis has two rays of height F and one
of height D, by the height sum. The two high rays must be
consecutive, so these are exactly the five original bases.
Any new basis involving a mark is met by the marks.

Apply the closed-cap forcing construction of 099b §§1,3
and pass to a ray-critical subset. At most five geometric bases
are missed by the cap. The exact four-base bound of
[088e](088e-sharp-four-bases.md) forces at least five since
D < 0.149. This gives equality. The construction imposes no
small order bound.

## 2. Split the obstruction into two cases

Discard repeated bases. Mark all slots of height strictly below
D unavailable. Call them low. While a still unhit basis has a
single available ray, take it and forbid every perpendicular.
Remove every basis hit. A basis with no available slot is blocked.

If a selection has been made and the process stops without a
blockage, at most four unhit bases remain. Each has at least
two options. The four-context lemma of 027e §1 finishes the job.
A forced sequence ending in blockage has to use all five bases.
Indeed the forcing bases and the blocked one would themselves
be a counterexample, and 088e covers up to four.

It remains to exclude

* four forced choices followed by a blocked basis,
* five unhit bases initially, each with at least two available
  slots, for which there is no independent transversal.

The split matters. For the first case a projection argument
alone works with some slack. In the second the sharp obstruction
survives that argument, and we need the real dimension.

## 3. Quadratic certificates and forced choices

The verifier uses the rational number R = 53/500 > D.
A projection of h onto a unit ray v is Y = (h·v)v. It has
Y·(Y−h) = 0, and projections to perpendicular slots have dot
product zero. The squared length of a projection is the height.

For a list of projections Lᵢ to low slots, we verify a positive
definite scalar quadratic form obtained from

    Σ wᵢ (‖Lᵢ‖² − R‖h‖²)

by adding multiples of zero inner products and, where specified,
subtracting a nonnegative multiple of a nonnegative inner product.
All wᵢ are nonnegative, with positive sum. Apply the scalar result
in each coordinate and add. It is impossible for all Lᵢ to have
squared lengths below D. All checks use integer arithmetic.

For the forced choices use the lists of 027e §2. A row records
the two unavailable slots of a forcing basis. The last row
records all three slots. Cause zero means low and cause j > 0
means perpendicular to choice j. A positive cause cannot occur
twice in a row since the basis would contain that choice.
Keep the cost bound and the linked-cause estimate in 027e §2,
at threshold R. There are **53** lists still requiring a check.

Use eleven variables Y in row order, one for each projection to
an unavailable slot. The last three sum to h. The two in forcing
row j sum to the projection Aⱼ of h into the plane perpendicular
to choice j. In addition to Y·(Y−h) = 0 for each variable, use
Y·(Y−Aⱼ) = 0 at each occurrence of cause j > 0. Use the zero
inner product within each forcing row. For each of the 53 lists,
one certificate as above excludes it.

## 4. Five bases with at least two options

Use the 24 patterns of 027g §2, regenerated by
[five_patterns.py](../zero-arcs/five_patterns.py). A context is
either an orthogonal pair with its third member low or a full
triple. The generator identifies repeated available slots and
keeps minimal sets of further perpendicularities obstructing
every choice. Thus it suffices to exclude each pattern even
with **only** the indicated contacts.

| Method | Pattern numbers |
|---|---|
| Both ends of a pair forced light | 0,1,2,3,4,5,14 |
| One quadratic certificate | 6,7,8,9,10,12,16,17,18,19,22,23 |
| Six quadratic certificates | 20,21 |
| Linked pairs, by hand | 11,15 |
| Six-cycle inequality | 13 |

**Light slots.** Call a slot X light if its height is strictly
below F. Suppose X blocks one end in each of two other pairs,
leaving two perpendicular choices. By
[088b (3)](088b-sharp-three-bases.md#1-two-perpendicular-choices-with-a-common-blocker)
one has

    1−(h·X)² + 2D > 3−√5,

since the omitted slots of those two pairs are low. Thus X is
light. In each pattern of the first row both ends of a single
pair are light by this test. Their heights then sum to less
than 2F, whereas the omitted slot has height below D.

**One certificate.** Use h and the projections Yⱼ at the available
slots. For each full triple eliminate one variable by summing
the three projections to h. The low projections of §3 are now
h−Yᵢ−Yⱼ at the pairs. Use the zero inner products for the
projections and all within-context and further perpendicularities.

**Six certificates.** In patterns 20 and 21 use the neighbours
1,2,4 of ray 0. For at least one of the three neighbour pairs
y,z we have

    Yᵧ·Y_z ≥ min(‖Yᵧ‖², ‖Y_z‖²).                               (1)

To see this, project h into the plane perpendicular to ray 0.
The projection is nonzero since all three neighbours have
positive height. Orient the neighbours towards it. Two lie on
the same side of its line. If they make unsigned angles
0 ≤ a ≤ b < π/2 with the projection, then
cos a cos(b−a) ≥ cos b. This proves (1).

Try each neighbour pair and each choice of which end k gives
the smaller norm. Subtract a nonnegative multiple of
Yₖ·(Y_other−Yₖ) in the certificate. These six possibilities are
exhaustive. This is the only dimension-specific addition to
the quadratic tests.

**The last three.** Use [088g](088g-four-linked-pairs.md) on
11 and 15 and [088f](088f-six-cycle-in-five-bases.md) on 13.
These use the same strict low condition. Together the rows
exhaust the list and prove the theorem.

## 5. Replay and certificate format

Use Python 3.10 or later with assertions enabled in this folder.

~~~bash
python3 -B five_cap.py
python3 -B five_hexagon.py
~~~

[The first verifier](five_cap.py) checks all 77 lines of
[five_cap.txt](five_cap.txt), including the counts in §§3–4
and the exact input patterns for 088f and 088g.
[The second](five_hexagon.py) is the interval check of 088f.
The forced lists and the residual patterns come from 027e and
027g respectively. No numerical solver is used for verification.

Each certificate begins with a key. C gives a forced list in
row order. P gives the pattern number. W gives the number,
the two neighbours, and 0 or 1 to choose the first or second
as the smaller norm. Coefficients are integers in this order.

1. The nonnegative weights in order of low occurrence, or of
   pair context. For W the nonnegative weight to subtract follows.
2. Multipliers of Y·(Y−h), in occurrence or vertex order.
3. For C use row order, slots within each row. At each slot of
   positive cause append the multiplier of Y·(Y−Aⱼ). At the
   second slot of a forcing row then append the multiplier of
   the within-row inner product. For P and W use within-context
   edges followed by the extra edges in generator order.

The verifier clears the denominator of R and forms twice the
symmetric matrix. Positive leading pivots are tested by the
fraction-free elimination of 027e. Floating-point semidefinite
optimisation was used to find the coefficients.
