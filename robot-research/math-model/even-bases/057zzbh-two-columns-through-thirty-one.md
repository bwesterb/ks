# Distinct binary ray labels through 31 KS rays

**Theorem, computer-assisted.** For any uncolourable family of
at most **31 distinct real rays in dimension three**, its binary
basis-by-ray incidence matrix retains full row rank on deleting
**any two columns**. This applies to every sublist of the bases.

Equivalently one can prescribe all basis parities and any two
ray bits independently. In the notation of
[082b](../tensor-geometry/082b-the-code-of-unselected-rays.md)
the ray labels are nonzero and pairwise distinct. This is a
linear statement about parities. The usual requirement of exactly
one selected ray on a basis is stronger.

**Corollary.** Through 30 KS rays any three labels summing to
zero are either the labels on a geometric basis or the labels of
three pairwise nonperpendicular rays. If the rays include a
perpendicular pair, adjoin its unique completion if necessary.
This preserves uncolourability and requires at most 31 rays.
Adding the new basis row to the three-ray sum would give a
two-ray sum unless the third ray was already the completion.

## 1. Reductions

By [057zzbf](057zzbf-two-columns.md) we need only consider a KS
set of 31 rays with a binary sum of basis rows supported on two
rays. Choose such a witness with as few bases as possible,
minimising over all pairs. Let n be the number of rays covered
by it, called old. As in 057zzbf only **28, 30 and 31** remain.
Every other ray, called new, must be covered by a geometric
basis and have degree at least three. Indeed deleting it retains
the parity witness, so the remaining family is colourable by
057zzbf. A ray in no basis could be restored with bit zero. A
ray with only its two basis neighbours could take the bit
completing that basis.

The terminals 0,1 are the two odd rays of the witness. By
[057zzbc](057zzbc-thirty-one-columns.md) no basis contains both,
even an unlisted one. **An uncompleted perpendicularity of 0,1
is allowed throughout this check.** As in
[057zzbd §1](057zzbd-first-eight-pairs.md), the terminals have
no common mate in listed bases and the counting inequalities
there still apply. The only change is that at n = 31 the
multiplicities r,s of the terminals may be five as well as one
or three. Every other ray is twofold or fourfold. With k
fourfold rays and t bases we have

    n = (3t−r−s+4−2k)/2,       t even,       6 ≤ t ≤ n−5.

The [generator](pair_support.cpp) uses exactly the method of
057zzbd, including marking both terminal cliques. At n = 31
these are all the nonempty profiles. The last column counts
emitted lists. A relabelling cache is cleared at two million
keys, so repetitions are possible.

| t | r | s | k | Lists |
|---:|---:|---:|---:|---:|
| 20 | 1 | 1 | 0 | 261,546 |
| 22 | 1 | 1 | 3 | 1,709,609 |
| 22 | 1 | 3 | 2 | 33,690,361 |
| 22 | 3 | 3 | 1 | 7,284,260 |
| 24 | 3 | 3 | 4 | 445 |

Use the [affine sign test](singleton_extensions.cpp) of
[057zzbb](057zzbb-deleting-one-column.md) with capacity for 56
free signs. The maximum here is 37. For each sign assignment
write U for the unlisted pairs whose dot product could still be
zero. A **closed pass** means the following procedure with every
ray already present, as in [057zzbe](057zzbe-large-pair-supports.md).

* Enumerate colourings of the current graph, using every triangle
  as a basis. Every ray already belongs to such a basis.
* Choose a colouring and branch on every way for additional edges
  in U to invalidate it by a selected pair or an all-zero
  triangle. Reject four-cycles.
* Continue until every colouring is obstructed, emitting the
  partial graph then. Any uncolourable realisation would include
  some emitted graph. Apply the [path, sign, order and log
  tests](singleton_signs.cpp) of 057zzba to the emitted graphs,
  allowing further perpendicularities.

## 2. At most one new ray

For n = 31 use a closed pass. For n = 30 try the new bit zero
as in 057zzbb. The bases through it give a matching in U.
Enumerate this matching and require every matched pair to be
met, obstructing all remaining colourings by old edges. For the
one emitted graph surviving the geometric tests, repeat the
affine search and make a closed pass, allowing either new bit.
There are two assignments, two states and no emitted graph.

| n | Lists | Consistent paths | Affine assignments retained | Obstruction states | Emitted |
|---:|---:|---:|---:|---:|---:|
| 30 | 1,363,409 | 567,324 | 35,562 | 781,011 | 121,243 |
| 31 | 42,946,221 | 258,457 | 430,472 | 684,313 | 109,210 |

## 3. Three new rays

For n = 28 run the affine search with the additional log and
cofactor tests of 057zzba. Of 44,853 lists, 14,999 pass the
path equations. Of 12,092 assignments, 734 survive. Keep their
sign tables D for oriented unit vectors. Unknown signs may
represent zero.

We [extend](pair_three.py) each table by new edges and one or
three new rays in the three cases below. Reapplying the affine
search may change the orientation convention on the old rays.
The [lifting step](pair_lift.cpp) enforces compatibility as
follows. At an old pair with nonzero sign known both times,
the difference of the two sign bits is the sum of the sign
switches at the two rays. Along a spanning forest of these pairs
recover the switches as affine forms, fixing one switch to zero
per component. This only uses differences within a component.
On the other pairs within the component impose the same equations
whenever both signs are known, or supply the switched old sign
if known only in D. Impose every old zero and reject conflicts
of zero with nonzero. Thus actual realisations are retained.

### One new ray completes two old rays

Choose an old pair in U other than the pair 0,1. Add
its normal and the three edges of this basis. From this point
call these 29 rays old. Use the lifting step including order and
logs. The surviving partial graphs all have nineteen bases and
every edge belongs to one. Handle the two remaining new rays as
in 057zzbc §§2–3.

* With a joint basis, use the [joint search](singleton_joint.cpp).
  It tries every choice of the old ray in the basis, blocking
  each extension by additional edges respecting the projection
  tests there. If all extensions are already obstructed when one
  new ray has only its two joint-basis neighbours, the branch
  cannot be realised. Delete that ray, colour the remaining
  geometric family by 057zzbf, then restore it on the partial
  graph. This discards 35,294 terminal states.
* Without a joint basis each remaining new ray is covered by
  bases with old pairs. Enumerate their two nonempty matchings,
  setting both new bits to zero and obstructing all remaining
  old colourings. Repeat the affine search on each emitted graph
  and make a closed pass to require obstruction for all new bits.
  The first pass visits 686,575 states and emits 274,247 graphs.
  The affine search retains 130,363 assignments.

Here and below the final geometric test uses all triangles in
each emitted partial graph. It suffices to refute these necessary
conditions, even if some of the new edges considered could have
been excluded earlier.

### The three new rays form a basis

In the two remaining cases assume no basis contains one new ray
and two old ones. If the three new rays form a basis, it is the
only basis using any of them, by unique completion.

Try one colouring of the current old graph. Either some further
old edge or triangle obstructs it, or it is valid on the actual
old rays. Branch on every obstruction as in a closed pass and
repeat, stopping a branch if no colouring remains. Indeed the
actual old graph is colourable by 057zzbf. For the other option,
the chosen colouring is valid. Every new ray must then touch a
selected old ray or we could select that new ray. The contacts
are distinct by unique completion. Try each three-element subset
of the selection, assigning one member to each of the symmetric
new rays. Apply the lifting step and make a closed pass.

### A path of new rays

Otherwise every new ray needs a basis through a second new ray.
This gives a path y,z,w and bases (a,y,z), (b,z,w) with a,b old.
The third possible edge among new rays would produce the preceding
case. The old anchors a,b are distinct by unique completion. They
are nonperpendicular and have no common old neighbour, since z
is their common normal.

Try all unordered anchor pairs. Before lifting the table, bound
the possible old neighbours of y,z,w by sets Y,Z,W respectively.
If a new ray already meets an anchor, any additional old neighbour
can neither meet that anchor nor have a common old neighbour
with it. Use these further necessary tests.

* For i outside a,b in Z, the rays a,b,i are coplanar. A linear
  relation among their unit vectors has three nonzero coefficients.
  Try the four sign patterns up to overall sign. Take scalar
  products against each old ray. Whenever the three signs in D
  are known, the resulting terms must all vanish or have both signs.
* The ray y is the projection of b onto the plane perpendicular
  to a. For k outside a in Y this requires

      D_bk = D_ab D_ak ≠ 0,       D_uk D_ub = −D_vk D_vb

  for every old basis (a,u,v). The nonzero condition follows
  since k cannot be a second common normal of a,b. Compare known
  signs and zeros only. Interchange a,b for W.

Each of Y,W must contain a second ray by the degree bound.
Take any old colouring safe against all possible old pair and
triangle obstructions from U. It extends with z selected if its
selection misses Z. It extends with z unselected if a is selected
or Y is missed, **and** b is selected or W is missed. In that case
choose y,w precisely when their respective anchor is unselected.
Discard such anchor pairs. Insert both bases for each remaining
pair, apply the lifting step and make a closed pass. In both this
and the preceding case the lift needs only sign propagation,
omitting order and logs.

## 4. Checks

These counts give the successive stages starting from the 734
old tables. For the first row the final columns concern the
common-basis search. For the second row they concern the closed
pass after testing simultaneous zeros.

| Case | Partial graphs with old table | Tested assignments | Lifts retained | Final states | Emitted |
|:---|---:|---:|---:|---:|---:|
| Completion then joint basis | 11,598 | 13,526 | 2,567 | 1,880,735 | 247,782 |
| Completion then two matchings | same | same | same | 178,214 | 18,086 |
| New basis | 68,004 | 146,659 | 112,717 | 210,517 | 38,521 |
| New path | 16,011 | 41,904 | 41,142 | 1,679,892 | 989,170 |

The final geometric checks count graphs by first exclusion.
For n = 30 the one survivor is excluded by the closed pass in §2.

| Case | Path signs | Basis signs | Order | Logs | Open |
|:---|---:|---:|---:|---:|---:|
| Full support | 105,453 | 1,302 | 17 | 2,438 | 0 |
| One new ray | 81,775 | 4,584 | 154 | 34,729 | 1 |
| Completion then joint basis | 229,876 | 5,470 | 34 | 12,402 | 0 |
| Completion then two matchings | 4,210 | 203 | 149 | 13,524 | 0 |
| New basis | 36,902 | 811 | 11 | 797 | 0 |
| New path | 986,074 | 1,167 | 89 | 1,840 | 0 |

Run here with assertions enabled and a compiler supporting
unsigned 128-bit integers. All pipelines below have empty
final standard output. The large full-support pipeline streams
the generator to avoid storing its 3.4 GB output.

```sh
set -eo pipefail
for f in pair_support singleton_extensions singleton_joint singleton_signs pair_lift
do
  g++ -std=c++20 -O3 "$f.cpp" -o "/tmp/$f"
done
/tmp/pair_support 31 31 | /tmp/singleton_extensions | \
  python3 -B pair_obstacles.py closed31 | /tmp/singleton_signs
/tmp/pair_support 30 30 | /tmp/singleton_extensions | \
  python3 -B pair_obstacles.py one31 | /tmp/singleton_signs | \
  /tmp/singleton_extensions | python3 -B pair_obstacles.py closed31

/tmp/pair_support 28 28 | /tmp/singleton_extensions log-signed > /tmp/old28.txt
python3 -B pair_three.py complete < /tmp/old28.txt | \
  /tmp/pair_lift log-signed > /tmp/normal29.txt
/tmp/singleton_joint < /tmp/normal29.txt | /tmp/singleton_signs
python3 -B pair_obstacles.py dual31 < /tmp/normal29.txt | \
  /tmp/singleton_extensions | python3 -B pair_obstacles.py closed31 | \
  /tmp/singleton_signs
for mode in path triangle
do
  python3 -B pair_three.py "$mode" < /tmp/old28.txt | /tmp/pair_lift | \
    python3 -B pair_obstacles.py closed31 | /tmp/singleton_signs
done
```
