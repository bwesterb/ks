# Widening all the sectors at once

Here is a hand method for any number of stars. It generalises
the two-column test of [064m §2](064m-five-for-one-miss.md)
and can simplify constructions like
[064r](064r-three-sectors.md) and
[064o](064o-three-points-on-one-conic.md). There is a finite
test using only bounded paths and eigenlines of two-dimensional
matrices, even for arbitrarily many stars.

## 1. Statement

Use real rays in dimension three. Fix finitely many distinct
pairwise nonorthogonal centres Aᵢ. A star is the family of
listed bases through one centre. Let P be a finite independent
set of prescribed rays disjoint from the centres. It must
already meet all listed bases outside these stars. We want
to keep P, give the centres zero and meet the stars, with
every perpendicular pair respected.

Write πᵢ for perpendicular projection onto the plane Aᵢ⊥.
An interval in this plane means a closed arc of projective
directions. Its width is the angle swept out. A singleton
has width zero. Let Hᵢⱼ be the common perpendicular of two
centres.

**Widening theorem.** Suppose each plane admits an interval
Cᵢ of width **strictly below 90°**, such that

* Cᵢ contains every Hᵢⱼ for j ≠ i and every πᵢX for X in P,
* πⱼ Cᵢ lies in Cⱼ for all i ≠ j.

All the projections here are defined on rays. Then the
desired selection exists for **arbitrarily many** bases at
the centres. Widen each Cᵢ symmetrically about its angular
midpoint to width 90°. In every basis through Aᵢ select a
noncentral slot in this wider interval. If both endpoints
are available take just one of them.

In particular it suffices to find *narrow* intervals that
contain their mutual projections. No coupled choice of
right-angle sectors remains.

## 2. Why simultaneous widening works

Fix i,j. Write H = Hᵢⱼ and use unit vectors along H and
perpendicular to H in each plane. Choose signs of the latter
two vectors Wᵢ,Wⱼ so that

    Wᵢ·Wⱼ = p = |Aᵢ·Aⱼ|,          0 < p < 1

on unit representatives. Use slopes t for the rays H+tWᵢ
and H+tWⱼ. Projection between the planes multiplies a
slope by p in **both** directions.

Since Cᵢ contains H and is narrow it has finite slope
interval [−u,v] with u,v ≥ 0 and uv < 1. Write [−U,V]
at j. Thus

    pu ≤ U ≤ u/p,        pv ≤ V ≤ v/p.

After widening, the positive endpoint at i has slope

    f(u,v) = tan(π/4 + (arctan v − arctan u)/2).

The negative endpoint is −1/f(u,v). The key strict bound is

    p f(u,v) < f(U,V) < f(u,v)/p.                              (1)

Here is an algebraic proof including u or v zero. Write
f = f(u,v). Then

    f − 1/f = 2(v−u)/(1+uv),
    f − 2v/(1+uv) = [√((1+u²)(1+v²))−(u+v)]/(1+uv) > 0.

The strict inequality follows by squaring, with difference
(1−uv)². For λ = 1/p > 1,

    λf − 1/(λf) − 2(λv−u/λ)/(1+uv)
        = (λ−1/λ)(f−2v/(1+uv)) > 0.

Monotonicity gives f(U,V) ≤ f(u/λ,λv) < λf. Exchange i,j
to get (1).

Two rays from the wider intervals have inner product
proportional to 1+p tᵢtⱼ, strictly positive by (1). In the
same plane two rays in a right-angle interval can be
perpendicular only at opposite endpoints. These form one
pair of slots and we used just one. All prescribed
projections are in the **interiors** of the wider intervals,
hence compatible with every choice. Finally any right-angle
interval meets every pair of perpendicular rays in the plane.
This proves the theorem.

The converse also holds for this particular method of
choosing sectors. Suppose closed right-angle intervals
contain the Hᵢⱼ and have strictly nonzero products across
different intervals and with P. Each projected prescription
must be interior, since at a boundary it would meet a
perpendicular endpoint. Each projection of an interval into
another must likewise be interior, since every ray outside
the open right-angle interval has its perpendicular in the
closed interval. Thus all Hᵢⱼ are interior as well. Finiteness
and compactness allow a small symmetric shrink of every
interval while preserving both conditions of §1. This says
nothing about necessity for colourings by other methods.

## 3. Testing just the projected rays

Suppose there are at least two centres. In plane i start
with the seeds Hᵢⱼ and πᵢP. Propagate each seed by projection
along paths of centres. **Omit immediate returns**, i.e.
steps i → j → i. Then the conditions of §1 are equivalent to

> In every plane the rays arriving by these paths, including
> length zero, lie in some closed interval of width less than 90°.

One direction follows by invariance. For the other, take
the smallest closed interval containing the arrivals in
each plane. Such an interval is unique for any nonempty
set contained in an interval narrower than 90°. Project an
arrival to another plane. If this would make an immediate
return to i, the new ray lies between Hᵢⱼ and the previous
arrival in plane i. This follows from multiplying the slope
by p². So every projected arrival belongs to the target
interval. The same holds for the whole interval by
continuity and monotonicity in the charts centred at Hᵢⱼ.
These charts have no point at infinity in either interval.

For two centres this proves that seeds and their projections
across once suffice. For any number, one can instead supply
a finite list of proposed endpoints. Check the widths,
containment of the seeds and projections of the endpoints.
The last test suffices by the same slope argument.

## 4. A finite test for three centres

For three centres the endpoints, if the test succeeds, can
always be chosen among the following finite candidates in
each plane.

1. Arrivals along paths of length at most **five** without
   immediate returns.
2. Real eigenlines of the square of a full turn of three
   projections ending where it began, in either cyclic order.
   Ignore scalar squares.

Indeed a path with no immediate returns proceeds cyclically.
At its last plane it is an arrival after zero, one or two
steps, followed by some number of turns in one cyclic order.
Write T for the linear operator on this last plane given by
one such turn. Each projection between the planes is invertible
since the centres are nonorthogonal. In a successful test, T
maps the smallest interval of §3 into itself. Its square is
increasing on that interval. Each sequence of even turns
and each sequence of odd turns is therefore monotone, with
extrema in the closure at its first term and its limit. The
limit is a fixed ray of T². If T² is scalar the sequence is
constant. The first terms use at most two and five steps
respectively.

There are only finitely many such sequences. Their extrema
supply all endpoints needed. Conversely, testing any proposed
intervals with these endpoints as in §3 proves sufficiency.
This is a finite decision procedure for the **strict sector
criterion** for three stars.

For example, write a,b,c for the three cyclic inner products
of unit centre representatives. The characteristic polynomial
of one turn is

    z² − (a²+b²+c²−abc)z + abc.

Expand the trace of the product of the three orthogonal
projections I−AAᵀ. The remaining eigenvalue in the ambient
space is zero. For the determinant in the plane use oriented
areas, which are scaled by the inner product of successive
unit normals. A negative discriminant prevents an invariant
narrow interval, since T itself must have a fixed point in
any such interval.


## 5. A finite test for any number of centres

There is a second way to prove finiteness which works on the
complete graph of **any m ≥ 2 centres**. Use all paths now,
including immediate returns. As in §3 take the smallest
closed intervals of arrivals, assuming a successful test.
Each endpoint is either a seed or the projection of an
endpoint from another plane.

Indeed every arrival is a seed or a projection of an arrival.
This remains true in the closure by finiteness of the planes
and compactness. If an endpoint comes from projection, a
preimage in the source interval is an endpoint there, since
projection is a local homeomorphism and maps the entire
interval into the target interval.

Trace one such predecessor per endpoint. A singleton interval
already consists of a seed. After at most **2m steps** we
therefore reach a seed or have a repeated endpoint. In the
latter case the repeated endpoint is an eigenline of a
closed walk of projections. Its operator is **not scalar**.
To see this, project the whole interval at that endpoint
round the walk. On each step the image of the whole source
interval is strictly narrower than the source, since it
contains the common normal and both slope magnitudes are
multiplied by p < 1. In particular at least one inclusion
of a projected interval into its target is proper around
the cycle. Otherwise the widths would strictly decrease
around a loop. All maps are injective, so the final image
of the starting interval is a proper subset of it. A scalar
operator could not do that.

Thus the following is a finite list containing all necessary
endpoints, with no bound on the number of rays in the stars.

* Project a seed along at most 2m−1 steps.
* Take a real eigenline of a nonscalar closed walk of length
  d ≤ 2m, then project it along at most 2m−d more steps.

For each choice of intervals with endpoints in the lists,
use §3. Only linear operations and real quadratic equations
are needed to generate the lists, even for arbitrarily many
centres. Testing a pair of proposed endpoints for width below
90° and containment of a ray also uses just signs. For
oriented endpoints u,v with u·v > 0, the shorter interval
is their positive cone up to sign.

The argument bounds the length used to **describe the
endpoints**. It does not assert that testing paths only
up to length 2m suffices without the eigenlines.
