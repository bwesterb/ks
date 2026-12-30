# Seven bases force more than twenty degrees of separation

**Theorem, computer-assisted.** Given a real unit vector v in dimension
three and at most m required orthogonal triples, there is an independent
set meeting them all whose every member x has squared height
c(x) = |v·x|² **greater than d** for the following values of d.

| m | d | Lower bound in degrees on twice the cap radius |
|---:|---:|---:|
| 1 | any d < 1/3 | 70.5 |
| 2 | any d < 1/4 | 60 in the limit |
| 3 | 9/46 | 52.5 |
| 4 | 149/1000 | 45.4 |
| 5 | 37/400 | 35.4 |
| 6 | 1/20 | 25.8 |
| 7 | 1/33 | 20 |
| 8 | 1/3200, by [027d](027d-positive-margin.md) | 2 |

The cap radius is asin √d. Take unit representatives and d positive.
The proof for the first seven rows is below. No lower bound is imposed
on the inner products between the selected rays beyond nonorthogonality.

**Applications.** In an uncolourable family every closed cap of that
radius misses at least m+1 required triples. Otherwise select all rays
in the cap and apply the theorem at its centre to the remaining triples,
as in 027d. Thus in eleven bases **two different rays that each
occur twice make an angle greater than 20°**. In twelve bases this
holds for multiplicities three and two. Indeed the midpoint cap of two rays of angle
at most 20° would miss at most seven required triples unless they share
a triple, in which case their angle is 90°.

In general two rays missed together by at most m required triples
must be more than the displayed angle apart for m ≥ 3. This strengthens
[025c](../cap-cover/025c-angular-separation.md) for selections of
rays. For m = 1 or 2 there are stronger arguments just for pairs of
rays. For m = 1 they must be perpendicular. Otherwise take both,
since a triple through neither has at most one ray forbidden by each.
For m = 2 their absolute inner product is at most 1/3. Indeed the two
remaining triples would each have to be reduced to a singleton, with
these singletons perpendicular to each other. Indeed a compatible
ray cannot block two remaining choices of another triple, since
it would then be in that triple and could meet it. This gives the
[Clifton bound](../yu-oh/016-virtual-cliques.md).

Run `python3 -B propagation.py` with assertions enabled in this
directory. The proof uses short certificates on sequences of forced
selections and one arc table. There is no graph search.

## 1. Four contexts with two available rays apiece suffice

**Hand lemma.** Mark any subset of rays available. Suppose every one
of at most four distinct orthogonal triples contains at least two
available rays. An independent set of available rays meets them all.

If a fully available triple A has all three rays shared with other
triples, there are exactly three others. Each shares a different ray
of A. Choose one ray of A and then, in each of the two remaining
triples, any available ray other than its shared one. Each additional
ray is compatible with the choice in A by uniqueness of the common
perpendicular. The two additional rays are compatible with one another
as well. Otherwise they and the two corresponding rays of A give
a four-cycle, which is impossible by the same uniqueness.

Otherwise omit an unshared ray of each fully available triple. We
now have a graph H of at most four designated edges, the remaining
pairs, covering all remaining vertices. Write G for the graph on these
vertices of all perpendicularities. No designated edge lies in any
triangle of G, since its unique third ray is absent. Also G is free
of four-cycles. One may pad H to four edges by isolated disjoint edges
of G. We must choose an independent set hitting H. Since H is a
forest, choose one of the two colour classes in each tree.

* For one tree the only possible obstruction within a colour class
  is a G-edge at distance four in H. There is at most one such
  pair, so one class works. All smaller trees have no obstruction
  within either class.
* For trees of sizes 3 and 1, counting edges, at most three G-edges
  join the trees. A vertex in the first cannot meet both vertices
  of the second, and adjacent vertices in the first cannot both
  meet the second by the triangle and four-cycle restrictions.
  For sizes 2 and 2, each vertex has at most one neighbour in the
  other tree, again giving at most three G-edges. In both cases
  one of the four choices of classes survives.
* For sizes 2, 1, 1 at most two edges join the path to either isolated
  edge. If two occur they join the ends of the path to different
  vertices of that edge. Choose the middle of the path in this case.
  It places no restriction on that edge. Choose compatibly in the
  other edge and then in the unrestricted edge. If no two trees
  have two contacts, there are at most three contacts, each ruling
  out two of the eight choices.
* For four isolated edges each pair of edges has at most one
  contact. Regard each isolated edge as a binary variable and each
  contact as a restriction forbidding one combination. A variable
  with at most one choice used in contacts can take its other choice.
  At most three restrictions then remain on three variables, so a
  solution exists.

  With at most five contacts some variable has degree at most two.
  If both choices are used, eliminate the variable by forbidding
  the one combination of its two neighbours that blocks both choices.
  There remain at most four restrictions on three variables. To
  forbid all eight assignments, each restriction must rule out two
  assignments disjoint from the others. Three of the restrictions
  must then be on the three distinct pairs of remaining variables.
  For disjointness, at each variable these two incidences must use
  opposite choices. The fourth restriction repeats a pair and must
  use the same choices as the restriction on that pair to stay
  disjoint from those on the other two pairs. This contradicts
  disjointness.

  With six contacts and both choices used throughout, each variable
  points to the neighbour using its minority choice, the choice at
  just one incidence. Taking all minorities works unless two arrows
  are reciprocal. For just one reciprocal pair, switch to the majority
  at the endpoint with no incoming arrow from outside, if one exists.
  If both endpoints have incoming arrows from outside, switch one
  endpoint and its outside predecessor. These switches resolve the
  conflict without creating another one. For two reciprocal pairs,
  the four majority choices would form a four-cycle in G.

This proves the lemma.

## 2. Selecting forced rays

Remove repeated triples. Make rays with c ≤ d unavailable. As long as
an unmet triple has only one available ray, select it. Remove every
triple it meets and make all perpendicular rays unavailable. The choices
remain independent. We must rule out a blocked triple, meaning one left
with no available ray. Section 3 handles the case where the procedure
stops without blockage.

Number the selected rays x₁,x₂,… . Record the two unavailable rays
of each forcing triple as a row of two entries. Use a last row of
three entries for the first blocked triple. For an unavailable ray y,
write cause 0 if c(y) ≤ d. Otherwise write any earlier j with
y perpendicular to xⱼ. Positive causes in a row are distinct.
Indeed a triple with two such rays perpendicular to the same selection
would contain it and have been removed. Sort positive causes first
in increasing order, then put the zeroes.

If there are k selections and a blocked triple, k+1 ≤ m. We can
work at the larger threshold for k+1 in the table. The information
used is only that cause-zero rays have height at most this threshold,
and all other causes give perpendicularities. For k = 0 the height
sum at blockage would be at most 3d < 1. For k = 1 the selected ray
has 1−c(x₁) ≤ 2d, so the blocked height sum is at most 4d < 1.

### A bound for two linked causes

Work in units of d. Give a zero entry cost 1 and a positive entry
j cost Fⱼ bounding (1−c(xⱼ))/d. By Bessel each unavailable ray has
height divided by d at most its cost. Summing costs in a row gives
F for its selection, or an upper bound on 1/d at blockage.

There is a saving when positive causes a,b occur together and a
was itself one of the two causes that forced x_b. Put F = Fₐ and
let K be the cost of the other cause that forced x_b. Replace the
sum of the two costs by

    H(F,K) = (2√(3F+K) + √K)² / 9.

Use the least bound from the direct sum and all these replacements,
one replacement at a time.

To prove the saving, scale v by 1/√d. Let A,B be its projections
onto the planes perpendicular to xₐ,x_b respectively. The unavailable
ray n in row b with cause a lies in both planes. Thus

    B = (A·n)n + D,     D ⟂ n,     ‖D‖² ≤ K,     ‖A‖² ≤ F.

Let u,w be the two perpendicular unit representatives forbidden by
a,b in the new row. The required cost is (A·u)²+(B·w)². Orient u,w
so these scalar products are nonnegative. For s,t ≥ 0, s²+t² = 1,
put q = t √(1−(w·n)²). Then

    s(A·u)+t(B·w) ≤ √F ‖su+t(w·n)n‖ + √K q.

For t > 0 we have |u·n| ≤ q/t and s|w·n| ≤ 1−q, the latter by
(1−t²)(1−q²/t²) ≤ (1−q)². Hence the squared norm is at most
1−q²+2q(1−q) = 4/3−3(q−1/3)². This also holds at t = 0.
Cauchy–Schwarz bounds the right side by √H. Maximising over s,t
proves the formula.

### Exact certificates for the remaining rows

The [checker](propagation.py) generates all possible lists of causes
by the preceding rules, rounding H up to units of one millionth.
It needs the following numbers of extra certificates after the cost
test.

| k | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| Lists | 1 | 9 | 14 | 1 | 0 |

For each unavailable occurrence yᵢ in row order use the vector
bᵢ = (v·yᵢ)yᵢ with v once again a unit vector. Number the occurrences
starting at zero. The sum V of the last three bᵢ equals v. Write
Aⱼ for the sum in row j, the projection of v onto xⱼ's perpendicular
plane. The available identities are

* ‖bᵢ‖² = bᵢ·Aⱼ for an occurrence of positive cause j,
* bᵢ·bₗ = 0 within a row for i ≠ l,
* ‖bᵢ‖² = bᵢ·V for each occurrence before the last row.

Each line of [propagation.txt](propagation.txt) gives the cause list,
followed by coefficients in units of 10⁻⁹. Start with the quadratic
form

    Σ_{cause zero} wᵢ ‖bᵢ‖² − Σ_{last row} ‖bᵢ‖².

The first coefficients are the nonnegative wᵢ in occurrence order.
Add multiples of the displayed identities, left minus right, using
the remaining coefficients by category and occurrence order. Within
a row the pairs i > l are ordered by i then l. The checker verifies
positive definiteness by integer elimination with positive pivots.
The vector form is therefore nonnegative by summing over coordinates.
But d Σ wᵢ < 1 in every certificate, while the last row contributes
exactly one. This contradiction rules out blockage. The certificates
were found by semidefinite optimisation. Verification needs only
integer arithmetic.

## 3. Finishing the unmet triples

If there are at most four unmet triples after k forced selections,
use the hand lemma. All available rays are compatible with the forced
selections. Otherwise by discarding repetitions or extra triples
already met there are at most r = m−k unmet triples, with r ≥ 5
and k ≤ 2. Every unavailable ray in them has squared height at most
(k+1)d, by the costs 1,2,3 for causes 0,1,2.

Use the arc argument of [027d](027d-positive-margin.md) with the
new [table](margin7.txt). Rank unavailable rays last. If each
remaining triple has its own unavailability bound h, a lower bound
on its score is

    A(h) = min(L, min_{1−h ≤ c+d′ ≤ 1} U(c)+U(d′)−Q(c,d′)).

Here the two arguments are nonnegative squared heights. For fixed
sum i/N take the minimum over grid vertices on that line. Between
two consecutive such lines the linear interpolation of these minima
is a lower bound, by affine interpolation in each small triangle.
Thus only the grid lines and the cut at 1−h need to be checked.
The arc verifier of 027b gives

    L = 86679554089,     C = 313886017,     P = 100000000014.

When k = 1, use h = d for one triple if it is full or if its deleted
ray already had height at most d. If no such triple exists, all
remaining pairs span x₁, since each deleted ray is perpendicular to
x₁. Select in each pair a ray of squared overlap at least 1/2 with
x₁. No two such selections from different pairs are perpendicular.
Otherwise equality would hold in both pairs, and the other option
in each is determined uniquely by its selected ray and x₁. The two
pairs and thus their original triples would coincide.

For every other triple use h = (k+1)d. The checker verifies

    Σ A(h) > (r−1)P + (r choose 2) C

in all six cases (m,k) = (5,0), (6,0), (6,1), (7,0), (7,1), (7,2).
If there are fewer than r triples, the inequality only improves by
dropping terms since each A(h) ≤ P. The winner argument therefore
gives an independent transversal of available rays, completing the
proof.

The stated angle roundings use sin x ≤ x−x³/6+x⁵/120 on [0,1].
This is a computer-assisted mathematical proof pending independent
review and formalisation. The constants for m ≥ 3 are lower bounds.
