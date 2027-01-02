# A single cap is complete through 32 rays at integer height four

Work in one orthonormal coordinate frame. A ray has height ≤ h if
it has a nonzero integer representative with all coordinates of
absolute value ≤ h. Impose all perpendicular pair constraints and
an **arbitrary sublist** of the geometric bases. The colouring must
select exactly one ray of each required basis.

**Finite theorem.** Suppose every ray has height ≤ 4.

* Through **30 rays** an open 45° cap always gives a colouring.
* Through **32 rays** it does so unless the system contains
  [Conway–Kochen](../../experiments/local-minimality/ck31.txt)
  with its 17 bases, up to signed permutations of the coordinates.
  In that case the system is uncolourable.
* At **33 rays** two further uncolourable configurations and four
  colourable exceptions to the cap test appear. The table below
  gives the complete list.

Thus every ray-critical KS system through 33 rays in this box
actually has height ≤ 2 in the same frame. There is no assumption
here that an arbitrary small real KS set has an integer realisation,
or a realisation of bounded height.

## 1. The exceptional lists

The entries below are the minimal lists of required bases that
have **no single cap**. A system fails the cap test exactly when
it contains one of the lists, including its rays. Additional rays
and required bases are allowed up to the size bound. The columns
give orbit size under signed permutations, height, perpendicular
pairs, geometric bases, required bases, number of colourings, and
minimum number of rounds of majority for a colouring.

| Copies | Height | Pairs | All bases | Required | Colourings | Rounds |
|---:|---:|---:|---:|---:|---:|---|
| 6 | 2 | 71 | 17 | 17 | 0 | KS, Conway–Kochen |
| 24 | 2 | 78 | 17 | 17 | 0 | KS, [Integer 33](../interior/047f-fourteen-interiors.md) |
| 3 | 2 | 76 | 20 | 20 | 0 | KS |
| 12 | 4 | 76 | 18 | 18 | 2 | 1 |
| 24 | 3 | 76 | 19 | 19 | 1 | 1 |
| 12 | 4 | 68 | 20 | 20 | 32 | 1 |
| 1 | 2 | 78 | 14 | 13 | 12 | 3, [109e](109e-three-rounds-on-33-rays.md) |

The third row takes all signed permutations of (0,0,1), (0,1,1),
(1,1,1), (1,1,2), and also those of (0,1,2) outside the xy-plane.
For the last row the optional basis is the coordinate basis. Adding
it leaves the same colourings. The checker prints representatives
for all six 33-ray rows with the verbose option.

Every row uses all its rays in required bases. Minimality of each
list implies ray criticality in the three KS rows. Removing any one
required basis even gives an ordinary cap.

## 2. Turning poles into clauses

There are 289 primitive integer directions through height four
up to reversal. Of these, 205 occur in the 110 available bases.
A cap is independent on the entire projective plane. Consequently
rays outside the required bases never hinder a cap colouring. They
can also be set to zero when testing arbitrary colourability.

Take each of the 6,337 primitive poles p through height **12** up
to reversal. Form the set D(p) of available bases missed by its cap,
where a ray x is selected if

    2(p·x)² > (p·p)(x·x).

For a list of required bases to fail the cap test it must intersect
every D(p). There are 4,309 distinct sets. Drop supersets, leaving
1,572 clauses. This is only a necessary test. We will check the
remaining cases exactly.

First search for **ray sets** whose induced geometric bases meet
all clauses. Every counterexample to the theorem must contain such
a set. At a node we have selected some rays and forbidden some
induced bases. Remove clauses met by induced bases. Choose a remaining
clause having the fewest nonforbidden options. Branch on the first
basis from this clause present in the eventual ray set. Add its
three rays and forbid the earlier options. Discard if a forbidden
basis is now induced or more than 33 rays are used. Stop at the
first point where all clauses are met, retaining the ray set.
Every solution therefore **contains** a reported leaf. A solution
can have extra rays.

Here is a lower bound on the number of rays still needed.
Initially mark the rays already selected. For each remaining clause
take the minimum k of the number of unmarked rays in any allowed
option. Reserve k of those rays **from each option**, taking the
union as a single group. Mark that group before processing the
next clause. Each solution has to take at least k rays from this
group. Since the groups are disjoint, the sum of the minima is a
lower bound. It is harmless for options in a clause to share rays.
In the implementation we mark as we go, taking all remaining rays
if fewer than k are left in an option. Its group still contains at
least k rays of that option.

## 3. Restoring arbitrary sublists

The supplied search visits 1,174,707 nodes and returns 271 leaves,
six of size 31, six of size 32 and 259 of size 33. All but 142
contain one of the six Conway–Kochen copies. Every remaining leaf
has size 33. They form ten complete orbits.

On any fixed ray set intersect each clause with the induced bases.
A singleton intersection forces that basis to be **required**
for the samples to fail. In every case here the forced bases
already meet all clauses. This determines the unique minimal
sample obstruction on that ray set.

* For Conway–Kochen the forced bases are its 17 bases. The same
  is true with any one or two active extra rays. An active extra
  belongs to a new basis. Two extras either occur together in such
  a basis or each occurs alone with two old rays. Up to discarding
  inactive extras this gives 88 cases including the original. It
  suffices to do this for a single copy by symmetry.
* For the ten remaining orbits the forced list is the complete
  basis list except on [109e](109e-three-rounds-on-33-rays.md).
  Four orbits, with 66 copies in all, admit strict integer pole
  witnesses even for the complete list. They disappear when we
  allow poles outside the sample.
* In the remaining six orbits enumerate independent transversals
  of the forced list. They coincide with those of the complete
  list. Two orbits are uncolourable. In the other four, each
  transversal contains a certified bad triple from
  [109b §2](109b-majority-of-ordinary-caps.md). Thus even a pole
  of unrestricted height fails. A single majority is certified
  in three cases by integer poles of height ≤ 10. For the last case
  [109e](109e-three-rounds-on-33-rays.md) gives both bounds by hand.

This also proves completeness for partial basis lists. Any list
that misses a forced basis already has a sample pole. On a
33-ray leaf without Conway–Kochen all forced bases must be used
and there is no room for extra rays.

## 4. Replay

Use [height_four.cpp](height_four.cpp) and
[height_four.py](height_four.py) from this directory. The Python
checker uses only the standard library and local modules.

    mkdir -p ~/tmp
    TMPDIR=~/tmp g++ -O3 -std=c++17 height_four.cpp -o ~/tmp/height_four
    python3 -B height_four.py ~/tmp/height_four -v

The branching uses integers throughout. As in
[109d](109d-the-space-of-three-poles.md), a floating-point
proposal for a pole only counts after checking its rounded
integer coordinates by exact strict inequalities. For exclusions
it suffices that the bad-triple test certify one obstruction in
each possible selection. No completeness of an approximate test
is assumed.
