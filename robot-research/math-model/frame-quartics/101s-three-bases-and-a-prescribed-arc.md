# Three bases and an entire prescribed arc

**Hand theorem.** Prescribe any finite set S of real rays in
dimension three to have value one. Suppose they lie in one
projective line, in a closed arc of angular width w < π/2.
Given a list of m orthogonal triples, require an independent
selection containing S and meeting every listed triple.

With p = cos w, the following strict bounds suffice for an
extension and are **sharp**.

| m | Sufficient p | Width below |
|---:|:---:|:---:|
| 1 | p > 0 | 90° |
| 2 | p > 1/3 | 70.53° approximately |
| 3 | p > 1/√5 | 63.43° approximately |

Thus the two-terminal constants of
[027f](../zero-arcs/027f-two-terminals.md) for two and
three triples are unchanged for **any number of prescribed
rays on the arc**. At the two positive thresholds a failure
forces both endpoints to be present. The same triples
already obstruct the two endpoints alone, and their geometry
is determined up to orthogonal maps.

## 1. The endpoint inequality

Use unit vectors. Write x,y for the endpoints of the arc,
oriented with x·y = p > 0. Take w > 0 since a singleton
can be put in an arbitrarily short arc. Every prescribed
ray has a representative in the positive cone of x,y.

Consider a triple avoiding S. A blocked slot is one
perpendicular to a choice. Three blocked slots are
impossible. In fact each chosen ray can block at most one
slot. Three blockers of distinct slots would be coplanar
with positive pair products. This contradicts the calculation
in [101n §1](101n-a-unique-hexagon.md#1-zero-slots-and-labels),
which only uses orthogonality for this claim. This proves
the one-triple case.

For distinct unit choices a,b blocking two different slots,
write u for the third slot. Expansion in the triple gives

    (a·u)(b·u) − a·b = 0.                                        (1)

Define the set of rays

    K(x,y) = {u : (x·u)(y·u) ≥ x·y}.

If a,b are prescribed then u belongs to K(x,y). Indeed (1)
is bilinear in a,b. The two diagonal terms for x,x and y,y
are nonpositive. The mixed coefficient in the expansion using
nonnegative combinations of x,y is positive since a and b
are distinct. Moreover, if u differs from the endpoints and
has equality in the defining inequality of K, the diagonal
terms are strictly negative. Thus a,b must then be the two
endpoints.

Use two descriptions of K.

* Orient u towards the endpoints. Its products with them
  are each at least p. With P the unit bisector, the
  arithmetic-geometric mean gives

      u·P ≥ √(2p/(1+p)).

  In particular K is independent at p > 1/3.
* Use x as pole and representatives x+Y for y and x+U for
  u with Y,U perpendicular to x. The inequality is exactly

      U·Y ≥ |U|².

  Thus U lies in the disk of diameter from 0 to Y. This
  also works with the endpoints exchanged.

An obstruction with two triples would require each to have
a single unblocked slot, the two slots perpendicular. Indeed
any remaining triple with at least two unblocked slots is
easy to meet after a single further choice, which can block
at most one slot unless it meets the triple. With two single
slots both must be in K, proving the bound.

## 2. Three triples

Assume p ≥ 1/√5, keeping equality for the classification.
If no single slot is forced, use the hand lemma
[027e §1](../zero-arcs/027e-propagating-margins.md#1-four-contexts-with-two-available-rays-apiece-suffice)
on the remaining triples. Its independent transversal of
available slots extends S.

Otherwise choose the forced u in K(x,y). No remaining
triple can now be completely blocked. Two slots blocked
by S would leave a third in K, compatible with u. Hence
a failure requires two further single slots v,w perpendicular
to one another.

For each single slot choose two actual causes. Either both
are prescribed, putting the slot in K, or they are u and
a prescribed cause. In the latter case linearity of
(1) in that cause gives

    v ∈ K(u,x) or v ∈ K(u,y),

and likewise for w. We consider the possible choices of
these sets.

### Both single slots use u

They cannot both use the same endpoint, since u has product
at least p with it. For opposite endpoints suppose

    (u·v)(x·v) ≥ u·x,      (u·w)(y·w) ≥ u·y.

Write x = C P + D Q and y = C P − D Q with P,Q orthonormal,
C,D positive and b = D/C. Let n be a unit common normal
to v,w. Adding the two inequalities gives

    u·P + (u·n)(P·n)
        ≤ b [(u·v)(Q·v) − (u·w)(Q·w)] ≤ b.

The last step is Cauchy–Schwarz. Also
(u·n)(P·n) ≥ −|u−P|²/4 = (u·P−1)/2. Consequently

    √(1−b²) ≤ u·P ≤ (1+2b)/3.

But b² = (1−p)/(1+p) ≤ (3−√5)/2 < (5/8)².
The lower bound exceeds 3/4 and the upper bound is below
3/4, impossible.

### One single slot already belongs to K(x,y)

Both cannot belong to it. Take v in K(x,y) and w in
K(u,x) after exchanging endpoints if necessary. Use x as
pole and capital letters for the corresponding perpendicular
vectors of §1. Then

    U·W ≥ |W|²,       V·W = −1.

The two points U,V of the diameter disk satisfy

    √(1−p²)/p = |Y| ≥ |U−V| ≥ |W| + 1/|W| ≥ 2.                  (2)

This proves p ≤ 1/√5.

## 3. Equality and examples

At equality in (2), U,V are opposite endpoints of a diameter,
|W| = 1 and U−V = 2W. Also V·W = −1, so Y·W = 0. In an
orthonormal frame x,f,g the representatives must therefore be

    y = x+2f,        u = x+f+g,        v = x+f−g,        w = x+g,

with normalisation suppressed. The two diameter endpoints
u,v have equality in K(x,y) and differ from x,y. They
therefore use precisely the two prescribed endpoints as
causes. The remaining w has equality in K(u,x) and fails
the inequality for K(u,y) strictly. Its prescribed cause
must be x. The triples are determined by (1). Given two
causes distinct from the output, their projections
perpendicular to the output are nonzero and perpendicular
to each other. These are the other two slots.

Conversely force u,v this way and take the third triple
f, x+g, x−g. Its three members are blocked by x,v,u
respectively. This is the three-triple example of 027f.

At p = 1/3 the two perpendicular outputs must both attain
the bisector bound 1/√2. Hence their dot products with
x,y are equal and they attain equality in K. The outputs
are P+n and P−n up to scale, with n a unit normal to x,y.
They again require the two endpoints. Conversely those two
triples forcing P±n give the sharp example.
