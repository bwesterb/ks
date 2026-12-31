# Composing pair obstructions and the first failure at 45 degrees

**Theorem.** Two real rays at angle 45° can be incompatible with
**six** required orthogonal triples. Five cannot do this by
[027g](027g-five-contexts.md). In fact six suffice at any absolute
inner product up to

    2(1+√2)/(3√5) = 0.7197794… .

Either prescribed ray can separately be assigned 1 by
[027c](027c-nine-required.md). As usual require exactly one 1 per
listed triple and at most one 1 on every perpendicular pair.

The construction adds the *arcsines* of two attainable inner
products. It also gives a limit on proofs obtained purely by
composing small obstructions in a tree. **At least thirteen triple
uses** are needed to force one ray to zero this way, even allowing
arbitrary obstructions through five triples as leaves. Thirteen
uses suffice. The known [fifteen-ray proof](../active-audit/028b-context-search-and-rigidity.md)
uses eleven different contexts. A tree of the kind below proving
that example must therefore use at least two contexts again,
counting repeated occurrences beyond the first. General proofs can
also keep more than two prescriptions at once.

## 1. Adding angles

An obstruction for x,y is a list of required triples for which
selecting both x,y is impossible. The two prescribed rays themselves
need not occur in the triples. When x = y this means x is forced
zero. By orthogonal change of coordinates an obstruction at a
given overlap works for any prescribed pair at that overlap.

Suppose two available obstructions have overlaps r ≤ s with
r²+s² ≤ 1 and use a,b triples respectively. Let A,B,h be an
orthonormal basis. Specify

    x = √(1−s²) A + s B,
    y = r A + √(1−r²) (cos t B + sin t h).

Require A,B,h as a triple. Add the first obstruction for y,A
and the second for x,B. If x,y are both selected then h is
forbidden by x, and neither A nor B can be selected. Hence
a+b+1 triples suffice. Identifying coincident rays and allowing
all resulting perpendicularities preserves the contradiction.

As t varies, x·y covers the interval from zero up to

    r√(1−s²) + s√(1−r²) = sin(asin r + asin s).

Indeed the lower extreme at cos t = −1 is nonpositive by r ≤ s.
Taking r = 1/3 and s = 1/√5 from [027f](027f-two-terminals.md)
uses 2+3+1 triples and gives the claimed six-triple obstruction.
The endpoint exceeds 1/√2. Now use two such obstructions at
r = s = 1/√2 with t = 0. We get x = y and a forced zero in
6+6+1 = 13 uses.

## 2. The class of trees

At each node seek to show that selecting a given pair x,y is
impossible. The pair may consist of two copies of one ray.

* A leaf may give any obstruction for this pair within the
  specified leaf budget. In particular perpendicularity costs
  zero triples.
* An internal node uses one required triple. For each of its
  three members a, give a child proving an obstruction for a
  and **one of** x,y. The choice of parent ray may differ
  among children. The cost is one plus all three child costs.

Repeated uses of a triple count separately. Subtrees may share
rays. Every such tree proves its obstruction by induction.
The converse is not assumed.

### Bounding a node

For unit representatives, let the three child bounds on absolute
overlap be r,s,t. Write u = r²+s², w = t². If u+w ≥ 1 use only
the upper bound 1. When u+w < 1 all three children cannot use the
same parent ray, since its squared coordinates sum to one.
Reorder so the first two use x and the last uses y. Then

    |x·y| ≤ √(u(1−w)) + √(w(1−u)).                                (1)

Indeed decompose space into the plane of the first two slots and
the third line. The length of x in the plane is at most √u, and
that of y on the line at most √w. The sum of the two cross bounds
from Cauchy–Schwarz equals the sine of the sum of the arcsines
of these two actual lengths. The sum of angles is at most π/2,
giving (1). In particular the bound is monotone in u,w up to
its saturation at one.

### Five-triple leaves

For budgets 0 to 5 use the upper bounds 0, 0, 1/3, 1/√5,
0.557876 and 0.69 from 027f and 027g. These apply to whole trees
of those budgets by taking their lists of triples. At each cost
m from 6 to 12 take the maximum bound (1) over ordered splits
i+j+k = m−1, using the earlier bounds for r,s,t. These bounds
increase. The following entries are rounded upwards.

| Cost m | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper bound | .719780 | .802612 | .891809 | .940853 | .976444 | .998857 | .999984 |

In particular x = y is impossible through cost twelve. This proves
the tree lower bound. It also proves that the six-triple example
is optimal within this tree model. The six-triple upper bound for
**arbitrary** obstructions is weaker, see [027h](027h-nine-context-cuts.md).

## 3. Exact optima with leaves through four

Let p₂ = 1/3, p₃ = 1/√5 and p₄ be the sharp constants of 027f.
With leaves through four, the exact optimum through cost m ≤ 12
is the largest value of

    sin(a asin p₂ + b asin p₃ + c asin p₄)

over nonnegative integer a,b,c satisfying 3a+4b+5c ≤ m+1.
For m = 0 or 1 use zero. For the other costs the maximum occurs
at the following multisets of leaf sizes.

| m | Leaves | Attainable overlap, approximately |
|---:|---|---:|
| 2 | 2 | .333333 |
| 3 | 3 | .447214 |
| 4 | 4 | .557876 |
| 5 | 2,2 | .628539 |
| 6 | 2,3 | .719779 |
| 7 | 2,4 | .802612 |
| 8 | 3,4 | .870133 |
| 9 | 4,4 | .925989 |
| 10 | 2,2,4 | .955544 |
| 11 | 2,3,4 | .984641 |
| 12 | 2,4,4 | .998881 |

Write Rₘ for this binary maximum, calculated with saturation at
angle π/2. All candidate sums of angles are strictly below π/2
in this range, checked by repeated use of (1). The constructions
of §1 attain them. Joining k leaves uses k−1 further triples.

For the converse, the same short calculation verifies

    Rᵢ² + Rⱼ² ≤ Rᵢ₊ⱼ²                    when i+j ≤ 11.

If i or j is less than two this follows by monotonicity. Apply (1)
at an internal node of cost m ≤ 12. Group the two children on the
same side using this inequality. Then joining the budgets i+j
and k by the binary formula gives at most Rₘ, since their two
multisets together fit the budget m+1. In particular there is no
saturation at any such node. This proves the upper bound inductively.
These are optima for the specified trees. Different obstruction
patterns may attain larger overlaps.

## Arithmetic

Run `python3 -B composition.py` in this folder. The
[checker](composition.py) uses the bracket on p₄ in 027f and
integer square roots at scale 10¹². For each square root use its
floor as lower bound and that floor plus one as upper bound.
Monotonicity of the saturated expression in (1) makes it sufficient
to propagate lower and upper inputs separately. The structural
bounds are computer-assisted, pending independent review and
formalisation.
