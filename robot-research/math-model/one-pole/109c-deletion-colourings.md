# How many majorities do the deletion colourings need?

Use the ordinary 45° caps of [109b](109b-majority-of-ordinary-caps.md)
and all geometric bases and perpendicular pairs. A cap has depth
zero. A majority of three regions has depth one plus the largest
depth used as input. Poles at the leaves can be chosen independently.

**Exact minimum depth, computer-assisted.** A deletion counts
a pair consisting of the deleted ray and **any** colouring of the
remaining system. This includes all choices on rays left in no
basis. A single is an independent selection on the original rays
missing exactly one basis as in
[085c](../three-poles/085c-which-triples-fit.md).

| Configuration | Test | Number | Cap | Depth 1 | Depth 2 | Depth 3 |
|---|---|---:|---:|---:|---:|---:|
| [Conway–Kochen 31](../../experiments/local-minimality/ck31.txt) | Deletion | 350 | 248 | 88 | 14 | 0 |
| Conway–Kochen 31 | Single | 66 | 52 | 12 | 2 | 0 |
| [Peres 33](../../experiments/local-minimality/peres33.txt) | Deletion | 936 | 276 | 120 | 492 | 48 |
| Peres 33 | Single | 200 | 64 | 24 | 108 | 4 |

For each deleted ray in both systems there exists at least one
ordinary cap colouring of what remains. This last assertion concerns
existence for each deletion. The table counts how many individual
colourings can be produced.

Here is the least number h of connected pieces in **any** open
region avoiding perpendicular pairs and giving the prescribed
colouring, from the sign rows in [109b §4](109b-majority-of-ordinary-caps.md).
Unlisted counts are zero.

| Configuration | Test | h=1 | h=3 | h=5 | h=6 | h=7 | h=8 | h=10 | h=12 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | Deletion | 264 | 76 | 10 | 0 | 0 | 0 | 0 | 0 |
| Conway–Kochen 31 | Single | 52 | 12 | 2 | 0 | 0 | 0 | 0 | 0 |
| Peres 33 | Deletion | 300 | 168 | 216 | 144 | 60 | 12 | 24 | 12 |
| Peres 33 | Single | 64 | 48 | 48 | 24 | 12 | 0 | 0 | 4 |

For the Conway–Kochen singles the columns h = 1,3,5 correspond
exactly to depths 0,1,2. In Peres there are 48 singles with three
connected pieces necessary and sufficient. Exactly 24 of those
require a second majority round. There is angular information
beyond the sign rows.

## 1. Error sets

Drop all unselected rays that have a perpendicular selected
neighbour, since the final region is independent. For a fixed
target on the remaining rays record the subset where a candidate
region disagrees. **The error set of a majority is the majority
of the three error sets**, since flipping all three inputs flips
the output at a position.

Keep only the inclusion-minimal errors. This suffices at every
step because majority is monotone. Old errors persist by using
an input twice. Thus one step adds the majorities over triples
of distinct old errors, then discards supersets. Stop at the first
depth producing the empty set.

For the upper bounds start with actual pole directions given by
all primitive integer triples of maximum absolute coordinate at
most ten, up to antipodes. Skip poles with any tie even before
deletion. This supplies 420 different traces on Conway–Kochen
and 436 on Peres. No completeness assumption on the grid is
needed.

## 2. Lower bounds from partial prescriptions

Use the same procedure with a larger family of allowed errors.
Whenever three prescribed bits cannot occur together in a cap,
every cap must have at least one error there. Take the minimal
hitting sets of the triples below as the initial errors. Each
actual error contains one of these, so the first successful
depth is a lower bound. Only the following tests were needed.

* Three 1s with negative product of the three mutual dot
  products.
* Three 1s with absolute dot products 1/2, d, d in any order,
  where d = (2−√2)/4. This is equality in the bad triple test
  of 109b. Alternatively, with the smaller products at x,
  the vector √2 x + y + z for positive orientations has norm
  (√2+2)/√2. A pole strictly selecting all three would have
  a larger projection than this norm.
* Two 1s at x,y and one 0 at z. For unit representatives with
  all three products positive it suffices to find α,β > 0 with

      α + β > 1,      √2 |z − αx − βy| ≤ α + β − 1.

  Indeed orient the pole toward x. If x,y are selected it also
  faces y. By the projection inequality p·z > 1/√2, so the zero
  is impossible. The program tries a few fixed rational weights
  and uses a strict inequality for this certificate.

For **each** target the two bounds agree. In particular the
lower bound allows ties at unselected rays, and the upper
bound never needs ties.

## 3. Replay

Run the [checker](majority.py) with assertions enabled.

    python3 -B majority.py

For either system the unnormalised coordinates are in ℤ[√2]
with integer squared norms. The cap, perpendicularity, sign and
special triple tests use integer arithmetic in that ring. For
the two-positive certificate, bisection by exact squared comparisons
gives lower and upper bounds on absolute normalised products
of width 10⁻⁸. The final norm estimate rounds outwards.

The enumeration chooses each possible first hit on a remaining
basis and forbids all its perpendicular neighbours. When no
basis remains it tries every compatible subset of the loose rays.
In the single test every ray lies in a basis originally and
the system is uncolourable, so no extra ray can be added after
hitting all but one basis.
