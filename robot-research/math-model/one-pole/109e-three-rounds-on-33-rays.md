# A 33-ray placement where every colouring needs three rounds

Take all signed permutations of

    (0,0,1), (0,1,1), (0,1,2), (1,2,2)

as lines in real three-space. This gives 3 + 6 + 12 + 12 = 33 rays.
Use all perpendicular pairs and require exactly one 1 in each basis.
An ordinary cap is an open projective cap of radius 45°. One
round takes the majority of three caps, two rounds take the
majority of three one-round regions, and so on. Inputs may repeat.

**Theorem.** There are exactly 12 colourings, all equivalent by
symmetry. Each has minimum depth **three**. The result still holds
when the coordinate basis is omitted from the requirements, leaving
only 13 required bases.

In particular it is possible for the space of triples of poles in
[109d](109d-the-space-of-three-poles.md) to become empty quite
early in a search even if every basis is real and the system
remains colourable. Even replacing each pole by a triple can fail.

## 1. Forcing the colouring

Use the coordinate basis, the three pairs in each coordinate plane
completed by the remaining axis, and four interior bases. For signs
a,b = ±1 the latter consist of

    u_z = (2a, 2b, 1),    u_x = (a, −2b, 2),    u_y = (−2a, b, 2).

These are all 14 bases. Indeed in a mixed basis containing an
interior ray, its two other rays would have to be both interior,
both in coordinate planes, or one of each. Two perpendicular
interior rays occur in one of the displayed triples, by checking
the other rays against (2,2,1) and using symmetry. Two nonaxial
rays in different coordinate planes cannot be perpendicular, and
two in one plane would need its normal as third ray.

Suppose first that some axis is 1. Take it to be z and reflect x
and y to make x−z and y−z the two chosen diagonals. Write x,y,z
also for the unit coordinate vectors. For i = x,y and s = ±1 put

    p(i,s) = 1 if 2i + s z is chosen, 0 if i − 2s z is chosen.

The following are necessary conditions from perpendicular pairs.

| Choice | Necessary |
|---|---|
| u_z | p(x,a) = p(y,b) = 1 |
| u_x | b = +1 and p(x,−a) = 0 |
| u_y | a = +1 and p(y,−b) = 0 |

At (−,−) this forces u_z and both negative-subscript bits to 1.
At (+,+) the last two rows are now blocked, forcing both remaining
bits to 1. So u_z is chosen in all four bases. Orienting the
chosen rays toward z, the answer is the eleven-element set

    S = { (2i,2j,1) for i,j ∈ {−1,0,1} } ∪ { X = (−1,0,1), Y = (0,−1,1) }.

This is independent by inspection and hits every basis. The three
choices of axis and four sign choices give the 12 colourings.

For the stronger statement suppose all three axes are zero. Let
the chosen diagonals be x + d y, x + e z, y + f z, for signs d,e,f.
Then u_z requires ab = d, u_x requires b = −f and u_y requires
a = −e. At (a,b) = (e,f) we need d = ef. Reflecting x and y
we may thus take d = e = f = 1. The choices at (+,+), (+,−),
(−,+) must be u_z, u_x, u_y respectively. The same perpendicular
pairs as before force p(x,+) = p(y,+) = 1 and p(x,−) = p(y,−) = 0.
At (−,−) this blocks all three choices, a contradiction.

## 2. Why two rounds fail

Call the centre of the square grid O. Number the rim 0 through
7 counterclockwise starting at (2,0,1). In the sign matrix of
dot products on S, O has only plus signs. Two rim points give a
minus precisely at cyclic distance 3 or 4. X and Y duplicate the
rows of 4 and 6.

For any subset T count its distinct sign rows **restricted to T**
up to overall reversal, including the diagonal. Denote the result
by h(T). A one-round region can contain only T with h(T) ≤ 3
by [109b §4](109b-majority-of-ordinary-caps.md). Indeed the three
pairwise intersections of caps are connected whenever nonempty,
and on any one of them the signs against T are fixed up to reversal.

Any eight members of S include either O with five rim points or
six rim points. The following table checks all possibilities for
these smaller subsets. Record the cyclic gaps between consecutive
rim points up to rotation and reversal. To reproduce a count,
start at index 0, take successive partial sums of the gaps modulo
8, form the indicated sign matrix and make its first column positive
by row reversals.

| O and five rim points | h | Six rim points | h |
|---|---:|---|---:|
| 11114 | 5 | 111113 | 5 |
| 11123 | 5 | 111122 | 6 |
| 11213 | 5 | 111212 | 5 |
| 11222 | 6 | 112112 | 5 |
| 12122 | 6 | | |

So every one-round region contains at most seven members of S.
A majority of three such regions containing S needs 2 × 11 = 22
votes. The three regions supply at most 21.

## 3. Eleven poles suffice in three rounds

Here are integer representatives and the traces of their caps
on S. Each entry is checked by 2(p·v)² > (p·p)(v·v).

    A  (1, 1,−2)  O456XY       B  (0, 4,−1)  2567Y
    C  (1,−1,−2)  O234X        D  (3,−3, 2)  0367Y
    E  (4, 0,−1)  0345X        F  (1, 1, 2)  O012
    G  (3, 3,−2)  1456XY       H  (3,−3,−2)  2347X
    I  (4, 0, 1)  0147         J  (1,−1, 2)  O067Y
    K  (0, 4, 1)  1236

Read each three-letter word as a majority, then take the
majority along each line. The right column is the resulting
second-round trace.

    AEJ   BEH   CDJ     O034567XY
    CHJ   CFK   GHI     O12347X
    BDE   BGK   FHI     012567Y

The majority of the three results contains all of S. Every other
ray belongs to a basis already hit, so is automatically excluded
by independence.
