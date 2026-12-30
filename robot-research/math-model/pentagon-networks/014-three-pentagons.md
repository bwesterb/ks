# Pentagon trees need more than pairwise linear tests

**Result.** A nine-ray graph admits a table of ring diagonals in the
joint closed convex hull of every pair of its pentagons. It violates
a linear inequality on the three rings together. Thus even *all*
pairwise linear inequalities on ring diagonals are insufficient on a
tree. This concerns the projections to the diagonal entries of the
rings. No claim is made about adding other coordinates or excluding
the graph itself.

There is also an exact criterion for pentagon trees in terms of
distributions, below. The issue is consistency of those distributions
between local tests. All claims use real three-space.

## The cut

Use [005's notation](../pentagon-cuts/005-pentagon-convex-hull.md)
on each ring. In particular xᵢ is the squared cosine across vertex i,
D=2−Σxᵢ, wᵢ=1−xᵢ₋₁−xᵢ₊₁−D, zᵢ=wᵢ/D. Let A and C meet B with

    x₀(A) = x₀(B),      x₀(C) = x₁(B).

Put T = 6w₀+w₂+2w₃−13D. Then

    5D(B) ≤ 2w₃(B) + 128 (T(A)+T(C)).

The coefficient 128 is convenient for proof. There is no claim of
optimality. The cut also holds when further edges are present.

### Why the outer tangents control a moment

On one ring let x=x₀, r=z₂, t=z₃. Then

    x = rt/((r+1)(t+1)) = D(1+r+t).
    T ≥ x(x−1/2)².

To prove the inequality put a=3/r and b=2/t. By 005,
z₀=1/r+1/t+1/(rt), so

    T/D = 2(a+1/a−2) + 3(b+1/b−2) + (ab+1/a+1/b−3)
        ≥ 2(r−3)²/(3r) + 3(t−2)²/(2t).

The last parenthesis is nonnegative by AM–GM. If r+t≥20, the
definition gives T/D ≥ r+t−13 ≥ (1+r+t)/4, enough. Otherwise write
x as a product of two factors in [0,1] and compare their values at
r=3,t=2.

    |x−1/2| ≤ |r−3|/(4(r+1)) + |t−2|/(3(t+1)).
    (x−1/2)² ≤ (T/D) · [3r/(32(r+1)²) + 2t/(27(t+1)²)]
              ≤ (T/D) · (3/128 + 1/54).

The second line is Cauchy–Schwarz. Multiply by 1+r+t ≤ 21 and use
21(3/128+1/54)<1. This proves the moment bound, including degenerate
limits by continuity.

### Using both moments

On B write x=x₀,y=x₁, u=x/(1−x), v=y/(1−y). The parametrisation
of 005 gives z₃=u+v+uv. With δ(s)=|s−1/2|,

    3−z₃ ≤ 2(1−u)₊ + 2(1−v)₊ ≤ 8δ(x) + 8δ(y).

For the first inequality clip u,v at 1 before expanding. For the
second, 1−u=(1−2x)/(1−x) and the denominator is at least 1/2 when
the numerator is positive. Now 8δ ≤ 1/4 + 64δ². Multiply through
by D(B), which is at most x and at most y. Substituting the two
outer moment bounds and doubling gives the cut.

## Exact example

In cyclic order take

    A = (0,1,5,6,4),    B = (0,1,2,3,4),    C = (1,2,7,8,0).
    diagonals of A and C = (6,4,3,7,9)/15
    diagonals of B       = (6,6,6,5,6)/15.

[check.py](check.py) verifies that these are the only pentagons,
there are no squares or triangles, and the shared entries agree.
All three D equal 1/15. On A and C, T=0. On B, w₃=2/15, violating
the proposed inequality by 1/15.

Here are pairwise mixtures. Write Eᵢ for the folded vertex with
wᵢ=1 and D=0, so exactly xᵢ₋₂,xᵢ₊₂ are 1. Put
P=(6,4,3,4,6)/12 and Q=(4,6,6,4,3)/12, both genuine surface points.
The entries in each column are jointly matched components.

| pair | weight 12/15 | weight 1/15 | weight 2/15 |
|---|---|---|---|
| A,B | P,P | E₁,E₀ | E₁,E₄ |
| C,B | P,Q | E₁,E₁ | E₁,E₂ |
| A,C | P,P | E₁,E₁ | E₁,E₁ |

For A,B and C,B each component has matching shared diagonal. For A,C
only an orthogonal edge is shared, so the two placements can always
be aligned. The check verifies the recurrence on every component and
all weighted averages by rational arithmetic. The next argument
justifies gluing even at boundary values.

## An exact tree criterion

Start with one pentagon. Attach each subsequent pentagon along a
two-edge path in one earlier ring, adding two fresh vertices and the
three remaining edges. Record the chosen parent. Impose no additional
edges. A table of mean diagonals is in the closed convex hull of
network placements **if and only if** one can choose for each ring
a finite mixture of genuine single-ring tuples or their limits so that

* its mean is the proposed local tuple, and
* for every parent-child join, the full probability laws of the common
  diagonal agree, including atom weights.

Necessity follows by projecting a common mixture. The closure of the
set of tuples is compact, so its convex hull is compact and finite
mixtures suffice. For sufficiency, sample the root, then sample each
child conditionally on the shared value. This constructs a finite
mixture of exactly matching tuples. It remains to realise each sample
in the limit.

At a genuine join, the two nonorthogonal end lines can be matched by
an orthogonal map, which also matches their common normal. A boundary
join needs the following fact. A single limiting tuple with designated
entry x₀=x can be approached with any prescribed sequence 0<xₙ<1
tending to x. Use [001](../pentagon-loss/001-pentagon-loss.md) to write

    uv=x,   x₂=1−u,   x₃=1−v,
    x₁=(v−x)/(1−x),   x₄=(u−x)/(1−x).

If x<1 and u>0, take uₙ in (xₙ,1) tending to u and vₙ=xₙ/uₙ.
If u=0<v interchange u,v. If both vanish take uₙ=vₙ=√xₙ.
If x=1 then u=v=1 and x₁+x₄=1. Set uₙ=xₙ+(1−xₙ)tₙ with
0<tₙ<1 tending to x₄, and vₙ=xₙ/uₙ. These choices give the required
limits. The local construction in 005 realises each approximant.

Proceed down the tree using the parent's approximating shared diagonal.
At each finite step choose the free parameter in an arbitrarily small
open interval to avoid repetitions. Indeed the first new ray moves
in the plane perpendicular to one endpoint, and the second is its
cross product with the other endpoint. This map between projective
lines is invertible since the endpoints are nonorthogonal. Each
previously chosen ray therefore forbids at most one parameter per
new ray. This proves sufficiency for distinct placements.

The criterion is structural. It supplies no efficient algorithm to
find the required marginal laws. In the example the middle ring has
two different decompositions, each compatible with one outer ring.
The moment cut proves that none works with both.
