# Thirty-seven contacts at eleven bases through 32 covered rays

**Theorem, computer-assisted.** Suppose a family of distinct real
rays in dimension three has exactly eleven geometric bases. Impose
all perpendicular pairs and all eleven bases. If it is uncolourable
and at most **32** rays occur in bases, then at least **37 pairs
of disjoint bases are in contact**.

Through 30 rays this follows from the more general
[063c](../winner-contact/063c-repeated-right-angles.md), which
allows any number of required bases and any number of further
geometric bases. Here we give a short extension to 31 and 32 at
eleven geometric bases. The argument combines §3 of 063c with
[057v](057v-thirty-six-contacts.md). The new calculation is an
overlap estimate at a ray in two bases. Checking two angles suffices.

## 1. Few repeated contacts

Discard rays outside the eleven bases. Assume there are 31 or 32
rays left and N ≤ 36 contacts. Each ray occurs once or twice by
[027c](../zero-arcs/027c-nine-required.md), since nine bases must
avoid any specified ray. Call the rays occurring twice centres,
the others private. There are two centres on 31 rays, one on 32.

Let e(x) count the extra neighbours of x, those perpendicular to x
in no base with x. Write z(x) for the number of centre mates of x,
here either zero or one. At every centre x,

    e(x) + z(x) ≥ 2.                                            (1)

Indeed try selecting x. Its two bases may be dropped and at most
e(x)+z(x) rays need value zero among the remaining nine bases.
A single prescribed zero is always possible by
[057c §2](../type-costs/057c-one-and-two-terminal-table.md).
Unused mates may simply receive zero.

An extra pair between a centre and a private ray supplies two
contacts. An extra pair between centres supplies a rectangle
of four contacts, which splits into two two-contact pieces with
a common base in each. By 063c §3 at N ≤ 36 there can be at most
two disjoint pieces in total. Thus Σ_centres e(x) ≤ 2. By (1)
the only cases are

* two centres in a common base, each with a single private extra
  neighbour,
* one centre with two private extra neighbours.

Each case has two duplicate marks in the notation of 057v. There
are no triples of shared rays. Therefore b = c = 0 in that note.

## 2. The remaining allowance

Use the scores in §§1–5 of 057v with allowance

    29760 + 8850(m−2)

per occurrence, where m is the number of contacts at the occurrence.
When subtracting no turn reward at a centre, we need never discard
a repeated turn at a private ray. Its middle occurrence is unique.
Thus each duplicate at a private ray saves the full 2400 before the
correction (6) of 057v. At N ≤ 36 the total savings can be at most

    36·15600 − 548970 = 12630                                   (2)

by the same sum as in 057v. We may spend the sharing credit
400(21/4−J) once for each sharing pair, as in §4 there.

With two centres in a common base, the occurrence of each centre
in that base has just one mark. At its other occurrence it has two,
counting the contact by the two centres between their outside
bases. There is no repeated turn even if we take the turn rewards
at these latter occurrences. By 057v §5 the saving is at least

    2·4920 + 2·2400 = 14640,

contrary to (2).

## 3. Counting a winner once at the sole centre

Let the two bases at the sole centre x be A,B, and its two marks
y,z. Both marks give a contact at each occurrence. For a uniform
direction use absolute projections as strengths. At x take the
**union** over its two occurrences of the winner events W of
057v. This is valid because at least one such event somewhere in
the family is still required pointwise. Keep C and the contact
prices at each occurrence as before.

Write Sₓ for the sum at x with this modification and with the
sharing credit subtracted, taking no turn reward there. We claim

    Sₓ ≤ 51000.                                                 (3)

This saves 2·29760−51000 = 8520, which with 2·2400 at the two
duplicates exceeds (2).

Use the notation q = π/2, f,h,d,X,E,Q₁ of 057v §2. Choose an
orientation of the projective circle in the plane perpendicular
to x. For an individual mark use a,b for its distances from the
preceding mates in A,B, so 0 < a,b < q. Relabel the two distances
to put a ≤ b. The sharing credit is

    1750(1−X(b−a)),           X(t) = cos²(2t).

The probability that the mark beats x while x wins **both**
bases is exactly

    f(a) + f(q−b) − f(q−b+a).

Indeed the nearest mates in the two directions around the mark
are at distances a and q−b. Inserting the mark in the circle of
all four mates splits their gap q−b+a, giving this probability
by the gap calculation of 045. Here and below we ignore any
requirement that the mark also win.

If y,z lie in different quarters of both A and B, take the union
over the two occurrences for each mark and sum over marks. Split
the sharing credit in half. The contribution for one mark is
bounded by

    T(a,b) = Q₁(a)+Q₁(b) − 875(1−X(b−a))
             − 10⁶ (f(a)+f(q−b)−f(q−b+a)).

If y,z are together in a quarter of A and together in a quarter
of B, use 2·22610 from 057v, which suffices without the sharing
or overlap corrections.

In the remaining case let the marks be together in a quarter
of A but separated in B. In A put them at u < v and write δ for
the shift, in [0,q), from A distances to B distances modulo q.
Thus their B distances are u+δ, v+δ−q. For the first mark use
(a,b) = (u,u+δ). For the second reflect the orientation and use
(a,b) = (q−v,2q−v−δ). The two differences b−a add to q.

For each of these marks replace the subtraction of d(a)+d(q−a)
in the candidate term at A by the subtraction of h(a).
This is valid because each boundary mate of the occupied quarter
can use the nearer of the two marks in that quarter. Add a
linear term that sums to zero over the two marks. The resulting
bounds are

    T(a,b) + 37000(d(a)+d(q−a)−h(a)) + 3000(b−a−q/2).

Both T and this last expression are at most 25500. This proves
(3).

## 4. Checking the two bounds

Run `python3 -B common_turns.py` with assertions enabled.
[The checker](common_turns.py) reuses the directed samples of
057v. The f terms of T combine as

    10⁶ (f(q−a)+f(b)+f(q−b+a)−2/3).

Thus all three use the midpoint upper enclosures. Recover h from
d recursively by h(t) = d(t)+h(2t)/2, using h(0) = h₀.

Check the grid 0 ≤ a ≤ b ≤ q at pitch e = π/512. Interpolate
inside the grid squares, cut into triangles along the boundary
a = b when necessary. Both variables round by at most e with
means preserved, so their difference moves by at most 2e. The
curvature bounds of §6 of 057v give an error at most 10⁶ e².
Indeed after division by 10⁶ and by e² the correction is bounded
by

    (6/15 + 4·0.037·3/(π√3) + 2·0.046 + 4·0.007)/2 < 1,

using |X″| ≤ 8 for the sharing term. The two upper bounds,
including this error and rounded up, are 25485 and 25381.
