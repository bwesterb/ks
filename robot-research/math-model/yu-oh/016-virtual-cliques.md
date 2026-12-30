# Yu–Oh is equivalent to four pairwise short conflicts

**Result.** In a set of distinct real rays with its full orthogonality
graph, the Yu–Oh copies are in bijection with four-cliques of the graph
below. No two such cliques can share an edge. In particular six unrelated
eight-ray gadgets cannot independently realise these conflicts. Their
internal rays must collapse to exactly the nine axes and face diagonals
of one cube.

[Yu and Oh](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.108.030402)
gave the configuration. The interpretation of the four body diagonals
as a virtual clique of six gadgets is already in
[Ramanathan et al., §5.1](https://hub.hku.hk/bitstream/10722/290246/1/content.pdf#page=14).
[Round 19](../../notebook/19-ten-ideas-worked-out.md) searched with
the 13 rays fixed. [Round 28](../../notebook/28-three-forced-ones.md)
studied rigidity with one or two diagonals absent. Here the point is
the converse, starting with no prescribed sharing among the gadgets.
I have not determined whether the converse was previously published.

## The graph to test

Join p and q if they are perpendicular or admit the following witness.

* A base a,b,c with p perpendicular to a and q perpendicular to b
  would force c to 1 from p=q=1.
* Another base aʹ,bʹ,d forces d in the same way, and c is perpendicular
  to d.

Use eight distinct rays in this witness. Call these two kinds of edges
*short*. The second is a Clifton gadget. The graph test uses no
coordinates. In a real configuration, perpendicular terminals cannot
also have such a gadget, since in the first base

    p·q = (p·c)(q·c)

and neither factor can vanish without a coincidence.

## Equality forces the internal rays

Orient unit representatives of nonorthogonal terminals so p·q=h>0.
Put M=(pqᵀ+qpᵀ)/2. Its eigenlines are p+q, p−q and their normal,
with eigenvalues (1+h)/2, (h−1)/2 and 0, respectively. The base identity
above and its mate give cᵀMc=dᵀMd=h. For a unit normal n to c,d,

    −h = tr M − 2h = nᵀMn ≥ (h−1)/2.

Thus h≤1/3, the familiar gadget bound of
[round 27](../../notebook/27-loose-bases-and-angles.md).
At equality n lies along p−q. Both c,d lie in the orthogonal plane,
and each has squared projection 1/2 on the p+q eigenline. This fixes
their two lines uniquely. The four remaining lines are determined by
cross products, for example a is perpendicular to p and c.

Now suppose four terminals form a short clique. For their frame
operator S=Σ ppᵀ,

    16/3 = (tr S)²/3 ≤ tr(S²) = 4+2Σ_{pairs}(p·q)² ≤ 4+12/9 = 16/3.

Equality forces every short edge to be a gadget edge, with overlap
1/3 in absolute value. Also S=(4/3)I. The Gram matrix is 4/3 times
a rank-three projection with diagonal 3/4. Its null vector has entries
of modulus 1/2, so switching signs makes every off-diagonal entry −1/3.
These are exactly the four body-diagonal lines of a cube.

For the pair (1,1,1), (−1,1,1), ignoring normalisations, equality
in the gadget makes c,d the y,z axes. The four other lines are
(1,0,±1) and (1,±1,0). Permuting coordinates and signs handles the
other five terminal pairs. Their union with the terminals is precisely
the 13 Yu–Oh lines. This computation also supplies all six witnesses
for the reverse direction.

For a partial orthogonality graph, a detected clique still forces
those thirteen lines and **all** the indicated extra orthogonalities
in any distinct real placement. Failure to see a clique on a partial
graph does not certify absence of Yu–Oh in the completed one.

## Further restrictions

* Every pair of body diagonals determines the other two. Orient for
  inner product −1/3. In the regular tetrahedral orientation the
  remaining two have fixed inner products −1/3 against both of the
  first two, hence are the two unit solutions on an affine line.
  This proves edge-disjointness of the short four-cliques.
* No outside vertex can be short-adjacent to three terminals. Its
  squared overlaps with the four sum to 4/3 by the frame identity.
  Three contribute at most 1/3, forcing coincidence with the fourth.
* If only five of the six edges are known short, and the missing
  edge is rs, then |r·s| ≥ 1/3. Equality forces all six absolute
  overlaps to be 1/3 by the same trace argument. The five gadgets
  already supply the full cube, so rs too is short in the full graph.
  Without Yu–Oh, a short pair with two common short neighbours must therefore
  have those neighbours strictly closer than arccos(1/3).
* If at least one of the five short edges is perpendicular then
  |r·s| ≥ 5/9. To see this let p,q be the shared short edge. If
  p⊥q, each of r,s has squared projection onto their plane at most
  2/9. Their absolute inner product is at least 7/9−2/9. Otherwise
  one of r,s has a zero overlap with p or q. The inverse Gram matrix
  of p,q bounds that ray's squared projection by (1/9)/(1−1/9)=1/8.
  The other's projection is at most (2/9)/(1−1/3)=1/3 by the least
  Gram eigenvalue. Thus |r·s| ≥ √(7/12)−√(1/24) > 5/9.
  In particular a three-move refutation of rs would contradict the
  proved bound 1/√5.

## Checks and limitations

Run `python3 check.py` with standard Python. The program finds pairs
of forced rays, enumerates short four-cliques, and checks their required
overlap. In the 50 graphs of
[real.g6](../../experiments/interval-test/real.g6) it finds 48 with
one copy, one with three copies (line 2, 33 rays), and one without
(line 10, 39 rays). The latter has 63 gadget edges. Counting gadgets
alone does not force the clique.

| graphs as supplied | short four-clique containing an orthogonal edge |
|---|---:|
| 232 graphs with eleven bases in round 38 | 14 |
| 49 graphs passing the interval test | 0 |
| order 25, 31 graphs | 0 |
| order 26, 1,067 graphs | 7 |
| order 27, 524 graphs | 4 |
| order 28, first 3,000 graphs | 58 |

These are immediate geometric contradictions, but those lists already
have other exclusions. Every remaining entry in these samples had no
short four-clique. The open question becomes whether every small real
KS system must contain such a clique. This criterion does not answer
that question or improve the minimum order.
