# Can several good poles miss the same basis?

Yes, even in a ray-critical real KS system. The three systems in
[085c](085c-which-triples-fit.md) each had distinct failures in
every good frame. Here are exact counterexamples to extending that
observation to all systems. There is also a local cost for each
coincidence.

## 1. Two examples on the same frame

Read the rows (a,b,c) in [miss33.txt](miss33.txt) and
[miss44.txt](miss44.txt) as rays (a,b√5,c). Index from zero.
Use the following three poles in **both** examples, dividing
by 555.

    (505,190,−130),      (−178,521,70),      (146,−22,535).

Use all perpendicular pairs and all geometric bases.

| Rays | Pairs | Bases | Gaps | Bases missed in pole order |
|---:|---:|---:|:---|:---|
| 33 | 78 | 18 | 6, 25 | (6,18,25), (6,18,25), (19,25,29) |
| 44 | 108 | 22 | 6, 35, 36 | (6,35,36) three times |

Both are ray-critical. In the first example gap 25 occurs twice.
In the second all three gaps are private. This time the entire
obstruction to properly three-colouring with these caps is in a
single loose basis. Neither example conflicts with a possible
existence theorem for *some* frame with distinct failures.

In fact the first example has a unique minimal required list of
**17 bases**, omitting (1,5,8). The second has a unique minimal
list of **20 bases**, omitting (1,3,5) and (15,24,30). The same
poles and failures work with these shorter lists. These counts
are for the given placements with all right angles imposed.

Run [repeated.py](repeated.py) with standard Python.

    python3 -B repeated.py

The checker tests every deletion and finds the bases individually
necessary by omitting one positive constraint at a time. It then
checks uncolourability on those necessary bases alone. Products
of system rays use the diagonal form (1,5,1) on file entries.
Squared projections compare A+B√5 to zero by integer arithmetic.

The starting points were the numerical controls at lines 126
and 6402 in the order of [069e](../valuations/069e-finiteness-on-the-controls.md).
The second system has been reflected in the second coordinate.
The files here give the entire exact input to the verification.

## 2. A cost in disjoint bases

Use any uncolourable list of real orthogonal triples with all
perpendicularities imposed. Suppose two perpendicular poles each
hit all required bases except the same one F. Then

* at least **seven bases are disjoint from F**, at least six of
  them sides, with at least two distinct side normals at each axis,
* if only six are sides then at least **eight** bases are disjoint
  from F,
* if all three poles of a frame miss only F, then its three rays
  are private and at least **nine** other bases are sides, with
  at least three distinct normals at each axis.

Here a side is a disjoint basis containing a ray in a coordinate
plane of F. That ray is the normal. It is the only one in the
three coordinate planes, by orthogonality. Other disjoint bases
are interior triples.

For each pole and each axis x of F, a selected ray perpendicular
to x must hit a disjoint basis. Otherwise drop all selected
neighbours of x and add x. Indeed a basis not containing x but
meeting another axis cannot contain a selected neighbour of x,
since the only common perpendicular to the two axes is the third.
So this change repairs the failure. The selected normals must be
distinct across poles, by the strict 45° threshold, and across
axes by uniqueness of the common perpendicular.

In coordinates of F all pole entries are nonzero if the poles are
generic. We may assume genericity. Since each required hit is
strict, perturb the frame slightly preserving them. A hit on F
would be a colouring. Orient each pole's chosen rays towards it.
Both nonzero entries of a chosen normal must match the pole in
sign. A single agreeing term in the dot product cannot exceed
1/√2, as the pole misses F.

Two perpendicular poles are in distinct projective octants.
Their signs in the three planes agree up to simultaneous reversal
in exactly one plane. Thus if there are only six sides, both
normals in this plane have the same sign of the product of their
two nonzero coordinates. Each of the two projective octants
requiring the opposite sign must be missing from an interior
triple, by the octant argument of
[075c, §2](../repair-average/075c-counting-the-private-ends.md).
Indeed if present in every interior triple, the closed octant
selection can be repaired by inserting this plane's axis. An
interior triple omits just one octant, so at least two interior
triples are needed. This proves the first two claims.

With three poles all three rays of F are unlabelled. If any
appeared in another basis, the three poles together could hit
at most two different rays of that basis, impossible. At each
axis the three distinct pole octants give normals of both signs,
two of one sign and one of the opposite. This proves the third
claim. In particular with twelve bases and all failures equal,
the side counts in increasing order can only be

    (3,3,3), (3,3,4), (3,3,5), (3,4,4).

The last step counts the eleven other bases. It makes no
assumption about the number of rays.
