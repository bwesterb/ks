# A sharp bound and equality case with arbitrarily large powers of five

**Theorem.** Suppose that in one orthonormal coordinate frame every
ray has a representative in ℤ[1/5]³ of squared length **1, 2, 3,
5 or 6**. Equivalently, the primitive integer vectors have squared
lengths

    d · 5^(2a),       d ∈ {1,2,3,5,6},       a ≥ 0.

Then an uncolourable family has **at least 31 rays**. At 31 it is
[Conway–Kochen](../../experiments/local-minimality/ck31.txt)
up to a common orthogonal transformation. In fact it lies in a
single copy of the 37-ray set below. No height bound or turn-rank
hypothesis is needed.

This is a computer-assisted theorem about a restricted infinite
family. It does not treat arbitrary rational coordinates. In
particular unrestricted denominators at **both** three and five
would be a further result. Compare the finite box in
[109f](../one-pole/109f-height-four.md) and the angle conditions in
[081f](../turn-fields/081f-three-pentagon-shapes.md).

Impose all geometric perpendicular pairs and bases. A colouring
selects at most one ray of each perpendicular pair and exactly one
of each basis. The lower bound then holds for any sublist of those
constraints too.

## 1. An infinite tree of small sets

This section works at p = 3 or 5, with p in place of five in the
primitive length formula. Call a copy of the following set a cell.

    G = all primitive integer rays of squared lengths 1, 2, 3, 5, 6.

These are the signed permutations of (1,0,0), (1,1,0), (1,1,1),
(2,1,0), (2,1,1), up to reversal. There are 37 rays and 22 bases.
Write a for the **level** of a ray. For each isotropic projective
line in 𝔽ₚ³ choose a representative w of integer squared length p.
At three these are the four lines (1,±1,±1). At five use (2,±1,0)
and cyclic permutations. Indeed the only squares are 0,1 at three
and 0,1,−1 at five. Put

    M = 2wwᵀ − pI,       M² = p²I,       R = M/p.

R is the half-turn around w. Use the infinite tree on words in the
p+1 half-turns, omitting consecutive equal letters and cancelling
such a pair when stepping back. The cell of word g is gG, where
g acts by the corresponding product of matrices. At each node
use its own coordinates, so moving to a neighbour applies R to
the coordinates of a fixed ray.

For a primitive vector x, no prime different from p divides all
entries of Mx, by the square identity.

* If a > 0 then x reduces to a nonzero isotropic line. In the
  direction of that line write x = bw + pz, with b prime to p.
  The length squared divisible by p² gives b² + 2b(w·z) ≡ 0 mod p.
  Thus Mx = p((b+2w·z)w − pz) is divisible by p². It cannot be
  divisible by p³. The level goes down by one.
* Every other step at positive level raises the level by one.
  Distinct isotropic lines in this nonsingular ternary space cannot
  be perpendicular, since a two-dimensional totally isotropic
  space could not fit in its orthogonal complement. Thus Mx is
  primitive in these directions.
* At level zero the level stays zero if x·w ≡ 0 mod p, and rises
  to one otherwise. Divisibility of Mx by p² is impossible by
  the length formula.

Consequently every ray belongs to a cell. Its cells form a
connected subtree, since after leaving level zero the sole step
down goes back. Every perpendicular pair occurs in some cell.
While both levels are positive their isotropic lines agree, and
when only one is positive the other stays at zero on the descending
step. The same proof works for a whole basis.

A finite connected subtree containing each ray of a finite list
at least once suffices. Indeed, project a cell containing a given
pair or basis onto this subtree along the tree path. By connectedness
of each ray's cells, the first node reached contains the pair or
basis too.

## 2. At five only five bits can matter across a cut

From here take p = 5. In coordinates at the parent of a leaf we
can take w = (2,1,0) by signed permutation. The overlap H = G ∩ RG
consists of seven rays. Of these only the following five, denoted J,
have any neighbours in G outside H.

    J = (0,0,1), (1,−2,−1), (1,−2,1), (2,1,−1), (2,1,1)
    H ∖ J = (1,−2,0), (2,1,0).

R exchanges the last two elements of J and fixes the other rays
of H as lines. J is independent. A ray of G outside H has at most
one neighbour in H. Distinct overlaps incident to a cell meet in
just one ray. These facts follow by listing G, as checked below.

Take an uncolourable set of at most 31 rays. Pass to a ray-minimal
uncolourable subset, and trim its finite supporting tree until
each leaf has at least one selected ray **outside** its overlap with
its parent. In a one-cell tree see §5. In a larger tree let X be
these outside rays of a leaf and P the selected rays of J. We use
leaf coordinates for X,P. All neighbours of X lie in X ∪ P by §1.
Thus each member of X has degree at least three and occurs in a
basis in X ∪ P. Otherwise it can be restored at zero or according
to the other two slots of its unique basis. Call this condition
on X **eligibility**.

Record the relation

    L(X,P) = {s ⊆ P : selecting precisely s on P extends to X ∪ P}.

A replacement in the parent can use a set Y ⊆ G ∖ H of size at
most |X|. Require Y eligible with RP and

    L(Y,RP) ⊆ {Rs : s ∈ L(X,P)}.                           (1)

Here RP and Rs undo the leaf coordinate change. Allow empty Y
when the right hand side is the whole relation. If (1) holds,
delete X, add Y and trim off the leaf. The result is uncolourable.
Any colouring would restrict to a colouring of the remainder
compatible with the original X by (1). Extra constraints in the
parent can only help this implication.

## 3. What an irreplaceable leaf costs

The finite calculation in §5 proves the following statements.

1. For 1 ≤ |X| ≤ 15, if no replacement exists then

       |X| + |P| ≥ 16.

   At equality the all-zero assignment on P extends to X.
2. With just two cells, two irreplaceable leaves of size at most
   15 outside the overlap cannot give an uncolourable system
   through 31 rays. Include any subset of H ∖ J in this check.

Suppose there is no replacement. Each leaf costs at least 16
including P, even when |X| > 15. Moreover P is nonempty since
the ray graph of a minimal uncolourable set is connected. In a
two-cell tree both outside sizes must be at most 15, by the cost
of the opposite end. This is impossible by statement 2.

Otherwise choose two leaves. Their sets X ∪ P meet in at most one
ray, by connectedness of the cells of each ray and the one-ray
intersection of distinct overlaps at an intervening node. Hence

    n ≥ 16 + 16 − 1 = 31.

At equality the two sets exhaust the family, and each outside
size is at most 15. Both all-zero boundary assignments extend.
No basis is contained in the union of the two P sets, since each
is independent. Every other constraint already holds or has an
endpoint at zero. This colours the family, a contradiction.

## 4. A replacement cannot hide a new equality case

Induct on the size of the supporting tree. We prove that every
uncolourable list through 31 lies in **one of its cells**, as a
signed permutation in that cell of Conway–Kochen. The single-cell
check is below. Trimming a leaf with no outside rays just shortens
the tree. Otherwise §§2–3 give a replacement.

By induction the replacement leaves exactly 31 rays in one cell.
Thus the original set had exactly 31 rays, Y is nonempty of size
|X|, and Y is disjoint from the remainder. The cell given by
induction must be the parent. Otherwise Y and RP lie in another
overlap H′ at the parent on the path to that cell. At most one
ray of RP lies there. In H′ the only rays of degree at least
three are the two final rays listed in H ∖ J, in the coordinates
for H′. Eligibility would force Y to consist of at most these two
rays, impossible together with at most one further ray.

In the parent let Z be the other rays outside H of the resulting
Conway–Kochen copy. It is nonempty, since the original tree needed
more than the leaf alone. Every ray in Z has degree at least three
on its own side with H, since it had no neighbours in X. The same
holds for Y by eligibility.

All 17 bases of the copy are necessary even with all its pairs.
Consequently none of them can use both Y and Z. Otherwise drop
such a basis and colour the rest. The colouring still works on
the remainder and on Y ∪ RP, contradicting (1).

Join two rays outside H whenever they occur together in a basis
of the copy, even if its third ray lies in H. The six copies in
one cell give component sizes

    24 once,       23 + 2 four times,       28 + 2 once.

Thus a nontrivial split into Y and Z would have one side of size
two. Each ray there has at most one neighbour in H and one on its
own side, contradicting degree three. This proves the theorem.

## 5. Reproduction

Run `python3 -B five.py` in this directory with assertions enabled.
[The cell library](cells.py) and [the driver](five.py) use only
the standard library, integer arithmetic and the linked CK file.

* For a given list of required bases, pick a ray of the first
  unhit basis, excluding neighbours of previous choices. This is
  exact since one can set every remaining free ray to zero when
  all bases are hit.
* In one cell, start with all rays available. At an uncolourable
  node shrink the basis list greedily while preserving failure.
  Any remaining target either contains the resulting core of rays,
  or has a first deleted ray of that core. Include previously
  required rays when testing the 31-ray budget. The first case
  through 31 always gives a full CK copy. Recurse on the first
  deletion in the second case. There are **999 calls** and the
  six copies. Also test dropping each basis from each copy.
* For each nonempty X of size at most 15 use eligibility with
  every still available ray to prune. There are **2,982** eligible
  interiors when the whole overlap is available. Loop over all
  P ⊆ J and require eligibility again. For each relation keep
  the minimum cost |X|. Among **733** distinct pairs (P,L), 92
  have no replacement at minimum cost. A replacement at that
  cost also works for any dearer occurrence of that relation.
  The four cases of total cost 16 all allow zero on P.
* In two cells loop over ordered pairs of remaining relations
  with boundary sets related by R. Try each subset D of H ∖ J.
  Charge |P| + |D| once. At the two minimum costs the numbers of
  tests of total sizes 28, 29, 30 and 31 are **4, 24, 116 and
  480**. In each, both relations in the same coordinates and the
  relation from D on P have a common assignment. Using minimum
  costs here only increases the cases tested.
