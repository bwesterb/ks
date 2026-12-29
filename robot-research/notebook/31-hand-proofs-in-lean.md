Thirty-first round (29 December): hand proofs in Lean
=====================================================

[index](../IDEAS.md) | [previous](30-rigidity-and-loose-bases.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Six agents put hand proofs of the last rounds into Lean, looked for mistakes
and tried to generalise.  All was compiled again from nothing and the
statements were compared with the text.  Nothing here raises the bound: that
the lists of the search are complete is not in Lean.  The files are in
[`lean-structure/`](../lean-structure/README.md).

![Six drawings, one for each group of theorems](../writeup/img/six-theorems.svg)

| question | answer |
|----------|--------|
| were the hand proofs right? | yes, but for one word in [round 29](29-chains-and-switches.md) |
| does the excluded structure with 11 bases need numerical areas? | no: proved without them, and in a more general form |
| are the 1622 candidates of orders 25 to 27 out by one rule? | yes, in Lean, also for complex rays |
| can the lemma on loose bases be made sharper? | it becomes an exact count |
| is the theorem on fields proved? | over Q completely; in general with Hilbert reciprocity as a hypothesis |

1. The mistake
--------------

Round 29 said that the chain from the wrong right angle starts *more than* 45
degrees from p.  If p lies halfway between the two wrong 1s, both are at exactly
45 degrees, and there is no such chain.  "At least 45 degrees" is right.  Areas
do not see the difference, so nothing else changes.

![Left: p halfway between u and v, both at exactly 45 degrees.  Right: another p, with one of them farther away](../writeup/img/exact-45.svg)

2. Loose bases, exactly
-----------------------

> **Theorem.**  If each of n rays lies in one of the T bases, the number of
> loose bases is 2n - 5T, plus k - 2 for every ray in k > 2 bases, plus j - 1 for
> every base with j > 1 shared rays.

Also counted in 6,160 candidates of order 28, without exception.  So
for a smallest system:

 * 11 bases on 29 rays: exactly three loose ones only with four bow-ties.  A ray
   lies in at most five bases, and if in five, the other six are loose.
 * 11 bases on 30 rays: exactly five loose ones only with three bow-ties.
 * 12 bases on 30 rays and none loose: six bow-ties (by hand, from the formula).

3. One ray in many bases
------------------------

> **Theorem.**  In every system in which the bases without the ray z are loose, at
> least seven bases do not contain z.

So 11 bases on 29 rays, each ray in a base, have no ray in five bases.
The two areas of round 30 are replaced by simple estimates, and the other
bases may share rays among themselves.

*For the graph alone* a search by the agent, not in Lean, finds that six loose
bases are never enough without a ring of four.  A random search of our own for a
ray in five bases agrees.  So the solver never meets this structure and
gains nothing.  Seven loose bases can be enough: there is a graph on
30 vertices with 11 triangles (in Lean).  In space that case is open; the
argument by areas misses it by 9%.

4. Three squares and a base that fits
-------------------------------------

Let x, y, z be the cosines between three rays.  A base with one ray
perpendicular to each of them exists exactly if

    x^2 + y^2 + z^2 + 2 |xyz| <= 1.

So the rule of three squares, the same without the last term, is this
condition made linear.  The path rule is an equation: for right angles p-a, a-b, b-q,

    cos^2(p,q) = (1 - cos^2(p,b)) (1 - cos^2(a,q)).

Neither sharper form was tried in the search.  The certificates with three
squares hold for complex rays too.  That is no bound for complex systems, since the
search used rules for real rays as well.

5. Bow-ties and balance
-----------------------

 * Two fans of k and l bases, each through one ray, have at most
   k + l - 1 right angles between them, and at most 2k + 1 and 2l + 1.  For two
   bow-ties that is three.
 * A ray outside a set can only be 0 exactly if every colouring has a 1
   perpendicular to it.
 * If all colourings of n rays are balanced and there are N of them, at most
   n + 3N rays make a system.

6. Fields
---------

Over Q the statement "the form fails at 2 and at no other prime" needs no
reciprocity law: make the lattice larger, prime by prime, until its
determinant is 1; if an odd prime prevents that, it gives a colouring.
The theorem on odd primes does not hold for every field with a valuation: the
residue field must be finite, as it is for number fields.  The system on 36 rays moves:
near its position in whole numbers there is a continuous path on which all 79
right angles stay and no two positions are congruent.

A condition for rational systems: for every set P of primes there are two
perpendicular rays whose squared lengths both have an even number of prime
factors in P.  It restricts coordinates, not graphs.
