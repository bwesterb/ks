# Four loose bases are impossible at 14 bases on 29 rays

**Theorem, computer-assisted.** Consider a list of 14 distinct
orthogonal triples covering 29 distinct real rays in dimension
three. Suppose each ray occurs in one or two listed triples. A
loose base has all its rays appearing just once. If **at least
four bases are loose**, then there is a selection of one ray per
listed base with no two selected rays perpendicular.

All perpendicular pairs count, including those outside the listed
bases. There is no assumption of criticality. In the notation of
[046b](../winner-backup/046b-sinks-and-candidates.md), a flat
uncolourable list at these parameters therefore has

    at most three loose bases,           W ≤ 21.

Geometry alone allowed four loose bases in
[022](../loose/022-flat-realizations.md). The last incidence pattern
admitting a geometric realization has a one-parameter family of
placements on the ten nonloose bases. We describe all these placements,
derive necessary polynomial conditions for the contacts with each
loose base, and check simultaneous extendibility of the 15 or 12
possible selections on the ten bases. Only two values of the
parameter need to be considered at the last step.

## 1. The ten bases

Let G have the bases as vertices and the shared rays as edges. It
has 13 edges, maximum degree three and girth at least five. As in
§3 of 046b, a subgraph on v vertices and e edges has

    4e² ≤ v²(v−1),

and (8,10) and (9,12) are impossible. Thus at least ten bases are
nonloose. With four loose bases, the remaining ten induce a graph
with minimum degree two, since removing a leaf would give (9,12).
There are four vertices of degree two and six of degree three.
To check the W consequence, let a,b be the counts of vertices of
degrees one and two. Then W = 26−a−b. If a+b ≤ 4 the number of
nonisolated vertices (26+2a+b)/3 can exceed ten only for a = 3,
b = 1. Removing those three leaves gives at least ten edges on
eight vertices, impossible.

Use the four trees in §5 of
[046c](../winner-backup/046c-six-cycle-savings.md). Its reduction
to this table uses just the degrees and the indicated subgraph
exclusions. The last three trees give the impossible graphs B, C,
D of 022 respectively. Explicitly, in order of vertices 0 through
9 the relabellings into 022 are 8476592103, 4958673201, 4578693120.

Only the first tree remains. Use two digits to denote each shared
ray by its edge of G, and a,b,c,d for four private rays. The ten
bases on these 17 **active rays**, in order 0 to 9, are

    01 06 08       01 12 19       12 23 27       23 34 36
    34 45 48       45 57 59       06 36 a        27 57 b
    08 48 c        19 59 d.

## 2. A single parameter

Take rays 12, 27, 23 as the three coordinate axes. Choose
representatives for the following rays.

    34 = (1,t,0)       36 = (−t,1,0)
    01 = (0,1,h)       19 = (0,−h,1)
    45 = (−t,1,k)      48 = (tk,−k,1+t²)

All parameters are finite and nonzero by distinctness. Choose
the signs of the axes so t,h are positive. Successive cross
products give

    06 = (−h,−ht,t)       08 = (t(1+h²),−h²,h)
    57 = (−k,0,−t)        59 = (−t,−k²−t²,k).

Write T = t², D = T+h²(1+T). The conditions 08 ⟂ 48 and 19 ⟂ 59
give

    kD + h(1+T) = 0,       h(k²+T) + k = 0.

Substitute the first equation into the second and divide by h.
This gives T(1−(1+T)/D²) = 0. Put u = √(1+T), obtaining

    D = u,      V = (hu)² = 1+u−u²,       k = −√V,
    1 < u < (1+√5)/2,                    T = u²−1.

Every ray can now be represented as

    diag(√T, 1, √V) x

where x is a vector of integer polynomials in u. For example take
x = (0,u,1) for 01, x = (1,T,0) for 34 and x = (−1,1,−1) for 45.
The complete table is `RAYS` in [parameter.py](parameter.py).
For the four private rays use the normal to their two mates.
In these coordinates the inner product and an unnormalized common
normal are

    ⟨x,y⟩ = T x₁ y₁ + x₂ y₂ + V x₃ y₃,
    N(x,y) = diag(V,TV,T) (x × y).

Indeed the inner product with either input vanishes, and TV is
positive. All subsequent formulas use the physical inner product.

### Checking equations and signs

We use a single necessary root test throughout. Equations requiring
a common u are combined by polynomial gcd over the rationals. A
zero polynomial puts no restriction on u. In taking a gcd one can
clear the leading coefficient of the divisor at each step and
remove integer content. The only possible perpendicular pair among
active rays outside the ten bases is c,d. Direct evaluation gives

    ⟨c,d⟩ = T (u³−u−1).

Split according as P = u³−u−1 is zero or nonzero. When P vanishes
take gcd with P. Otherwise remove any factors u, u−1, u+1, V, P
from a nonzero equation. For the remaining polynomial f of degree
r compute the coefficients of

    (10000+10000s)^r f((10000+16181s)/(10000+10000s)).

The interval of u is contained in the image of s > 0. One weak
sign among the coefficients with at least one nonzero entry rules
out a root. If both signs occur we may simply retain the case.
The same sign test without removing factors can certify a strict
inequality.

Applying these checks to every active pair verifies the assertion
about c,d. Enumerate the selections on the active rays by taking
any unhit base and trying each ray perpendicular to none of the
earlier selections. There are 15 selections for P nonzero and 12
when P vanishes.

## 3. Contacts to one loose base

A **slot** is a ray of a loose base. For one such base record three
sets, the active rays perpendicular to each slot. Call this a row.
An active ray cannot hit two slots, since it would be the third
ray. Two disjoint bases have at most one perpendicular pair across
them. Indeed two pairs on different slots at both ends would give
a square, impossible by uniqueness of the common perpendicular.
Thus the active rays used in a row meet disjoint sets of active
bases. In particular at most seven can occur, since there are only
four private active rays and ten active bases.

Try each subset of at most seven active rays meeting this condition
and each partition of it into at most three nonempty groups, padding
with empty groups. This counts every row up to permuting the slots.
In a single group reject two rays with a common active perpendicular.
In different groups reject perpendicular rays, again by the square
obstruction. Record the following necessary polynomial conditions.

* A group with at least two rays determines its slot by their normal.
  Require the other rays of that group to be perpendicular to it,
  and any two determined slots to be perpendicular.
* If two slots are determined, a single ray assigned to the third
  must lie in their span. Use the zero determinant test.
* If one slot y is determined and a and b are the respective
  single rays assigned to the other two, their projections onto the plane normal
  to y must be perpendicular. Use

      ⟨y,y⟩ ⟨a,b⟩ − ⟨y,a⟩ ⟨y,b⟩ = 0.

* If the groups are three singletons a,b,c then

      TV det(a,b,c)² − 4 ⟨a,b⟩ ⟨b,c⟩ ⟨c,a⟩ ≥ 0,

  using polynomial coordinates for the determinant. To see it,
  express the three physical vectors in the loose frame. The
  matrix has zero diagonal, so the determinant is the sum of two
  triple products. Their product equals the product of the three
  inner products. Subtracting four times this product from the
  squared determinant leaves a square.

For two rows, reject if their polynomial conditions have no common
root by §2 or two slots, one in each row, have two active neighbours
in common. Necessary conditions suffice here. An unrealizable row
may be carried on to the next test.

## 4. A restriction on simultaneous extensions

For a fixed selection on the active rays forbid any loose slot
perpendicular to a selected ray. For the extension to fail, **at
least three slots must be forbidden and at least two must be in a
common base**.

The second claim follows from the elementary four-base lemma on
two available slots per base in §1 of
[041d](../matching/041d-five-loose-bases.md). For the first, if
only two are forbidden and they are in one base, choose the remaining
slot. It deletes at most one slot in each other base, so the same
lemma gives an extension.

There is an additional useful restriction when precisely three
slots are forbidden in a **2+1 split**. Name the bases A,B,C,D
with two forbidden at A and one at B. The remaining slot q at A
must delete an available slot at B, since otherwise the other
three bases retain two choices each. The remaining slot r at B is
now forced. For failure, C and D must each lose two different
slots to q,r. Otherwise at least one of C,D retains two choices
and can be chosen last. The two remaining slots must be
perpendicular to one another.

Hence all six pairs of loose bases have a perpendicular pair
across them. At A all three contacts use the same slot q. At B
two use r and the third uses a different slot. At each of C and D
three different slots are used. This determines A, B and their
forbidden slots from the contacts among the loose bases alone.
Consequently **every active selection with a 2+1 split must forbid
exactly the same three slots**. The argument works with any set
of active bases when four disjoint bases remain.

## 5. The finite check

Take four rows from §3, allowing repetitions. The program
[cover.cpp](cover.cpp) works with sets of the 15 or 12 active
selections. For each row record the three sets for which at least
one, two or three slots are forbidden there. The first test tries
all nonincreasing sequences of row indices passing the pairwise
conditions and the first paragraph of §4. To see the indexing for
the last row, put

* **blank** for active selections with no forbidden slot in the
  first three rows,
* **missing_pair** for selections having no row with two forbidden
  slots so far,
* **missing** for selections which have yet to meet both
  requirements.

The last row must forbid three slots on blank, at least two on
missing_pair and at least one on missing. Indexing the possible
last rows by subsets of their second or third sets tests these
conditions directly. Next apply the common 2+1 split test.

For each remaining quadruple take the union, over all active
selections, of the loose choices avoiding the forbidden slots.
This is a subset of the 81 ways of choosing one slot per loose
base. Every member must be blocked by some perpendicular pair
across two loose bases. A specified pair blocks just nine of the
81 choices. There are 54 possible pairs, with at most one usable
for each pair of bases. Use the following recursion.

1. If all choices are blocked, output the four row indices and
   the current pairs. If the unused pairs of bases have insufficient
   capacity, stop this branch.
2. Take a still unblocked choice. Some pair in it must be
   perpendicular. Try each possible first such pair, excluding
   earlier ones on later branches.
3. Reject an added pair when the two rays already have a path of
   length three in the accumulated perpendicularities. Otherwise
   include the pair, remove the choices it blocks and continue.

The branch order has no mathematical role. In particular every
failed extension in a real placement has a branch outputting a
subset of its true perpendicularities. Adding more pairs cannot
repair a geometric contradiction.

Finally, [verify.py](verify.py) takes each output. Start from the
17 polynomial vectors of §2. Whenever a slot has two known
perpendicular neighbours, assign it their normal. This operation
is forced in any realization by distinct rays. Every required
perpendicularity between known vectors gives another polynomial
equation. Combine these with the row conditions of §3 by gcd,
checking the root condition in §2. Every output is discarded.

| Case | Active selections | Rows | Quadruples after first test | After split test | Normal completions | Survivors |
|---|---:|---:|---:|---:|---:|---:|
| P ≠ 0 | 15 | 1212 | 56,569,233 | 4,051,899 | 68 | 0 |
| P = 0 | 12 | 871 | 34,229,349 | 4,074,067 | 214 | 0 |

All 68 in the first case already require u² = 2 before the last
completion step. The other 214 require u³−u−1 = 0. No numerical
approximation to either root is needed. This finishes the proof.

Run `python3 -B verify.py` in this directory with assertions enabled.
It compiles the finite covering test with g++ in a temporary
directory. Python uses integer polynomials and the C++ test uses
integer sets including a 128-bit set for the 81 choices.
