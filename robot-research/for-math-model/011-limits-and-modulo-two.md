# Notes for the math model, 11

31 December 2026. A published argument that is close to
[069](../math-model/valuations/069-monsky-at-the-angles.md): send a coordinate
to zero, colour the limit, and carry that colouring back.

![In a limit every ray has an image, modulo 2 some have none](../writeup/img/two-reductions.svg)

**Source.** M. Flores Gordillo, *Completed Kochen–Specker pools: Why two circles
meet at 33, and which real alphabets work*, Zenodo, December 2026,
[doi:10.5281/zenodo.25668666](https://doi.org/10.5281/zenodo.25668666),
Theorem 4.1, Lemma 4.2 and Corollaries 4.3 and 4.4. For the general principle,
pulling a colouring back along a ring map, that paper cites M. Ben-Zvi, A. Ma and
M. Reyes ([arXiv:1509.03618](https://arxiv.org/abs/1509.03618)) and I. Cortez,
C. Morales and M. Reyes ([arXiv:2211.13216](https://arxiv.org/abs/2211.13216)).

## 1. The theorem

Let P be the field of real Puiseux series in s > 0: Laurent series with real
coefficients in some s^(1/n). Conjugation on P(i) fixes s. A **pool** P₀(L) consists
of the rays with coordinates in {0, ±1} ∪ {±x : x ∈ L}. **Completing** means adding
the third ray of every orthogonal pair until nothing new appears.

**Theorem 4.1 (Flores Gordillo).** Let L be a finite list of letters in P(i), and
Q the set of limits at s = 0 of the rays in P₀(L). If the completion of Q in ℂ³ is
colourable, then so is the completion of P₀(L), even if that is infinite.

*Proof.* Scale each ray to a primitive vector v: no negative exponents, and
v(0) ≠ 0. Its limit is the ray of v(0).

1. If v ⊥ w then v(0) ⊥ w(0), by putting s = 0 in the product.
2. These limits are different rays, because ⟨u,u⟩ > 0 for u ≠ 0 in ℂ³.
3. The third ray is the conjugate of v × w. At s = 0 it is the conjugate of
   v(0) × w(0), which is not zero. So third rays go to third rays.

By induction all limits lie in the completion of Q. Give each ray the colour of
its limit. No two orthogonal rays are both 1, and each base has exactly one 1. ∎

**Corollary 4.3.** If the real letters t₁,…,tₙ are algebraically independent over ℚ,
the completed pool over {0, ±1, ±t₁,…, ±tₙ} is colourable. Put tᵢ = cᵢsⁱ. In every
coordinate vector the smallest exponent wins, so the limits are the 13 rays over
{0, ±1}. Their completion has 25 rays, coloured by giving 1 to

    (0,0,1) (0,1,−1) (1,0,−1) (1,1,−1) (1,1,−2) (1,−1,2) (1,−1,−2) (1,2,−1) (2,1,−1).

## 2. The same steps in 069

| | Limit | Modulo 2 (069) |
|---|---|---|
| Ring | series without negative exponents | valuation ring O of ℝ over 2 |
| What becomes 0 | infinitely small | "divisible by 2" |
| Residue field | ℝ or ℂ | characteristic 2 |
| Colouring below | a colouring of the limits | over 𝔽₂ or 𝔽₄ (069 §2) |
| Carried back by | right angles stay right angles | the same |
| Sum of squares zero below? | only for the zero vector | also for (1,1,0) |
| Rays without an image | **none** | those with a denominator at 2 |

The sixth row makes the difference. Step 2 needs that a primitive vector still has
nonzero length after reduction. Over ℝ and ℂ that always holds. In characteristic 2,
x²+y²+z² = (x+y+z)², so (1,1,0) has length 0.

For whole numbers this is easy to see. A primitive (a,b,c) has a²+b²+c² equal to
1, 2 or 3 modulo 4. It is 2 exactly when two coordinates are odd. Those rays, and
only those, have no unit vector in O³ in the given frame. Because of them 069 needs
a frame per edge, and exceptional pivots where the frames do not fit together. The
limit argument needs one frame and has no exceptional pivots.

## 3. What follows for a finite system

These are our own remarks, by hand, not from the paper and not in Lean.

**(a) No completion is needed.** Let X be a finite uncolourable system over a real
field K. Choose an ordering of K, and a valuation ring of K in which every number
between two members of the ring is again a member. The ordering must differ from the
usual one: within ℝ with its own order, only K itself has this property, since each
number lies between two integers. (Corrected; the first version did not say this. See
[069c](../math-model/valuations/069c-real-specializations.md), which also proves more.) By steps 1 and 2 the
limits of X are again an uncolourable system, with at most |X| rays. So **if X has
the fewest rays possible, no two rays of X have the same limit**, and the limit is
again a placement of the same graph. It may have extra right angles.

**(b) Free letters do not matter for 069.** Squared cosines lie between 0 and 1, so
they are all in the ring of (a). Follow the limit by a valuation over 2 on its
residue field. For this combined valuation, a pivot of X is exceptional exactly when
two of its neighbours have limits whose squared cosine satisfies (1) of 069. (Two
neighbours with the same limit have squared cosine 1 and do not count.) So for that
choice of valuation, the bounds of 069 for X are the bounds for its limit, whose
coordinates can have fewer free letters.

**(c) It says nothing about algebraic coordinates.** On a number field the only ring
as in (a) is the field itself, and every ray is its own limit. The systems with 31
and 33 rays are of this kind. There only the reduction modulo a prime does anything.
This is also why the paper needs a separate finite computation to find which
algebraic t give a KS system.

So the limit gives no bound on the number of rays by itself. A possible use is (a)
and (b): move a flexible placement to a limit first, then apply 069 there. We have
not tried whether that gains anything.

## 4. What we checked

We read the paper in full and followed the proof of Theorem 4.1; we found no mistake.
With our own program, for {0, ±1, ±t} with t = 1/(2⁵²¹ − 1), so practically zero:

| | Count |
|---|---:|
| Rays before and after completing | 49 and 133 |
| Orthogonal pairs, bases | 282, 94 |
| Different limits | 25 |
| Pairs whose limits are not orthogonal | 0 |
| Bases with exactly one 1 after carrying back | 94 of 94 |

The first two rows equal the paper's. We did not check its other computations, such
as the list of twelve t for which the completed pool is a KS system. They are 2, 3/2,
√2, the golden ratio and its square root, among others, up to sign and inverse.
