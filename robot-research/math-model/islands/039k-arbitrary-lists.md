# Nine of any twenty-seven and sixteen of any fifty-one

**Theorem, computer-assisted constants.** Take any finite list
of real rays in dimension three. Repetitions are allowed. There
is an open 45° cap, defined by |p·x| > 1/√2 in unit vectors,
containing at least the indicated number of entries.

| Entries | Average, rounded up | Guaranteed |
|---:|---:|---:|
| 27 | 8 | **9** |
| 51 | 15 | **16** |

There is no orthogonality or grouping hypothesis. These are
two further cases of [039d](039d-thirty-four-rays.md).
Both use the same short rotation. A useful simplification is
to give every occurrence its own unit weight.

## 1. Applications to triples

Every nine orthonormal triples admit a single ordinary cap
meeting all of them. Every seventeen admit a cap meeting at
least sixteen. There is **no ray-count restriction** on either
statement. More generally, any T ≤ 17 triples have such a
one-miss cap with any 17−T of the triples protected, by doubling
those triples and padding to seventeen. As usual, if all can
be hit at once there is no need to have a miss. See
[039j](039j-eighteen-bases.md) for the corresponding result at
eighteen on at most thirty distinct rays.

With ten triples that no cap can hit simultaneously, prescribe
**any three covered rays to be zero**. Delete one occurrence
of each from the list of thirty slots. A cap selecting nine
of the remaining slots cannot contain any of the deleted ones,
since then it would meet all ten triples. Thus it respects all
three prescriptions with exactly one failure. In all these
arguments each selected ray pays for every occurrence and a
cap cannot contain a perpendicular pair.

## 2. A single inequality for both sizes

Use the notation of [039i](039i-moving-the-pole.md) and 039j,
but write N for list length and m for the proposed upper bound
on cap count. Suppose every cap selects at most m entries. Set

    Y(p) = number selected,       Z(p) = m−Y(p),
    ρ = 1−1/√2,                   e = E Z = m−Nρ,
    k = 3/2,       β = k/m²,      λ = 1/m+β.

Use the same random short motion p to q of angle arctan(1/50).
Let R be the expected positive increase in Z clipped at k.
As 0 ≤ Z ≤ m, the two-variable inequality of 039j §1 gives

    R + Var(Y)/m + β E[Z(p)Z(q)] + e²/m ≤ (1+k/m)e.            (1)

Here m itself suffices for the range bound. Use h, B(t), C(t)
of 039i, and put S(t) = Pr(both leave), so C = B+S/2. For
two copies of the same ray these probabilities are interpreted
by continuity, giving B(1) = 0 and S(1) = h.

Use Σ′ for ordered pairs of different **entries**, with
t = |x·y|. Then

    R ≥ Nh − Σ′ [B(t)+S(t)/4].

Indeed with r outgoing entries, max(0,r−3/2) ≤ r(r−1)/4 for
integer r. The loss from cancellations is at most the number
of pairs with the first going out and the second coming in.
As in 039j §2,

    E[Z(p)Z(q)] = Var(Y) + e² − Nh − Σ′ [S(t)−B(t)].

Set a = 1−β and b = 1/2+2β. Substitution in (1) gives

    Na h + λ(Var(Y)+e²) − Σ′ [b C(t)+(a−b) B(t)] ≤ (1+k/m)e.  (2)

## 3. Averaging at fixed latitude

At the fourteen cosines v = 0.79, 0.80, …, 0.92 use the
probability Fᵥ(t) of 039j §3. Since no cap can select more
than m entries, averaging at |p·x| = v gives

    Σ′ Fᵥ(t) ≤ N(m−1).

The diagonal always counts one since v > 1/√2. Here a
single latitude suffices, without thickening it to a band.

For the coefficients in [arbitrary_caps.py](arbitrary_caps.py)
in units of 10⁻¹⁰, the rational check gives

    b C(t)+(a−b) B(t) ≤ λ H(t) + Σᵥ ηᵥ Fᵥ(t) − Q(t),
    Q(t) = U + V t² + Σ aₗ Pₗ(t).

Use the even degrees 4 through 18. The first array in each
row supplies U,V,aₗ and the second supplies ηᵥ. All are
nonnegative. H is the joint probability of membership of a
random cap. Use

    Σ′ H(t) = Var(Y)+(Nρ)²−Nρ,
    Σ′ Q(t) ≥ N(N−1) U + (N²/3−N) V − N Σ aₗ.

For the second bound use the addition theorem as in
[039](039-harmonic-overlap.md) and the matrix Σ xxᵀ. Its
trace is N so the trace of its square is at least N²/3.
This replaces the frame identity and works with repetitions.

Consequently the left side of (2) is at least

    Na h + λ(e²−(Nρ)²+Nρ) − N(m−1) Σ ηᵥ
          + N(N−1) U + (N²/3−N) V − N Σ aₗ.

| N | m | Lower, millionths | Right side below, millionths |
|---:|---:|---:|---:|
| 27 | 8 | 110090 | 109112 |
| 51 | 15 | 72209 | 68691 |

Both rows contradict (2). Run `python3 -B arbitrary_caps.py`
here with assertions enabled to check the table and the angular
inequalities. The latter use 3,407 and 1,748 final intervals,
with the bounds from [crossing.py](crossing.py) and the ring
calculation from [eighteen_caps.py](eighteen_caps.py).
The inequality extends to t = 1 by continuity since a random
pole almost surely avoids the cap boundaries.
