# Three arbitrarily long failed repairs on one island

**Theorem.** For any integers k₁,k₂,k₃ ≥ 2, put K = k₁+k₂+k₃.
There is a ray-critical real KS system on **33 + 3K rays**
with 18 + K geometric bases and a single-failure island on which
the three shortest repair lengths of
[075](075-repairs-by-projection.md) are exactly k₁,k₂,k₃.
The graph has at least **K continuous parameters** of real
placements up to isometry. Use every perpendicular pair and
every geometric basis.

At k₁ = k₂ = k₃ = 2 this gives **51 rays and 24 bases**. No
axis of the missed basis has the single-step obstruction,
although in the recorded sample that obstruction always
occurs on at least one axis. Each long path below even has
the same retained selection at its two ends.

The proof uses a small finite check of the initial 30 rays.
The extension at arbitrary lengths is by hand.

## 1. Three forced rays

Take the repository's [30 integer rays](../../experiments/forced-rays/always-1-on-30.txt)
as H. Take

    s₁ = (0,2,−1),       s₂ = (1,1,−2),      s₃ = (1,2,1),
    X₁ = (17,1,2),       X₂ = (−1,9,4),      X₃ = (−1,−5,11),
    p  = (52,81,−27).

The Xᵢ form a frame. Among H precisely sᵢ is perpendicular
to Xᵢ, and none of the Xᵢ belongs to H. The 17 bases and
68 perpendicular pairs of H admit just one colouring. It
selects nine rays, including the three sᵢ. **Deleting any
ray of H permits at least one of the three sᵢ to be omitted**,
counting the deleted ray itself as omitted. The open 45°
caps of p give the specified colouring of H and miss all
three Xᵢ, with every inequality strict.

Run `python3 -B long_repairs.py` here. The
[checker](long_repairs.py) verifies all these statements by
integers, and verifies criticality directly on the graphs of
lengths (2,2,2) and (2,3,4).

## 2. The graph

Use a frame F of new rays xᵢ near Xᵢ. Require **no** right
angles between F and H. At each x = xᵢ, s = sᵢ, k = kᵢ add
k disjoint new bases (yⱼ,Pⱼ,Qⱼ), and the contacts

    x ⟂ yⱼ       for every j,
    s ⟂ Q₁,      Pⱼ ⟂ Qⱼ₊₁     for j < k,       Pₖ ⟂ s.       (1)

There are no other edges. These contacts introduce no
further triangles since k ≥ 2.

* Selecting x drops all its yⱼ. Since s is forced by H,
  P₁ and then every Pⱼ is forced, contradicting Pₖ ⟂ s.
  This happens at every x, so F cannot be met.
* Leave F unselected, use the colouring of H and take all
  yⱼ in each group. This misses just F and works also
  after deletion of any axis. In each repair from 075 the
  only source and target of a path is s and the only route
  goes through all k pairs, in one direction or the other.
* Upon deletion in H, use §1 to omit an s. Select its x,
  take every P in this group and every y in the other two.
  Upon deletion in the jth added basis, select its x,
  omit the entire affected basis, take P before j and Q
  after j, and take every y in the other two groups.

This proves criticality once the graph has been placed.

## 3. Realising one group

Use unit vectors. For x near its starting axis write

    s ∼ e + h x,       v = x × e,

where e is the unit direction of the projection of s to x⊥.
Take h positive and small. In x⊥ put

    yⱼ ∼ e + uⱼ v,                 zⱼ = v − uⱼ e.
    Pⱼ ∼ x + aⱼ zⱼ,               Qⱼ ∼ x − zⱼ/(aⱼ(1+uⱼ²)).

These give the desired bases and x ⟂ yⱼ. To satisfy all
but the last contact of (1) set

    a₁ = −u₁/(h(1+u₁²)),
    aⱼ₊₁ = aⱼ (1+uⱼ uⱼ₊₁)/(1+uⱼ₊₁²).

The last contact means aₖ uₖ = h. Write uⱼ = h rⱼ and
choose r₁ > 0. Take the intervening rⱼ strictly decreasing
between r₁ and −1/r₁. The remaining equation is

    −r₁ rₖ ∏_{j<k}(1+h² rⱼ rⱼ₊₁) = ∏_{j≤k}(1+h² rⱼ²).

At h = 0 it gives rₖ = −1/r₁ with derivative −r₁ in rₖ
of the difference of the two sides. The implicit function
theorem gives a solution at all small h with strict order
preserved. All aⱼ tend to −r₁.

Within this group the yⱼ are distinct, close to s and
perpendicular only to their own pair and x. Indeed yⱼ·zₗ
in the displayed scalings is uⱼ−uₗ. The P rays approach
one limit, the Q rays its perpendicular. Within each of
the two lists they are distinct by the different horizontal
lines. To check Pⱼ ⟂ Qₗ put

    θⱼ = atan uⱼ,      Rⱼ = |aⱼ| √(1+uⱼ²).

The condition is Rₗ = Rⱼ cos(θⱼ−θₗ). The Rⱼ decrease
strictly by precisely that rule between consecutive indices.
On an interval of two or more successive steps, the angles
turn in the same sense and the product of their cosines
exceeds the cosine of their sum, by the addition formula.
This excludes every other such contact.

With s represented by e+h x and Pⱼ,Qⱼ as displayed, the
products with s divided by h tend respectively to

    1+r₁ rⱼ,             1−rⱼ/r₁,

with the limiting values of rⱼ. Only j = k in the first
and j = 1 in the second vanish, as desired. Neither list
meets x since its horizontal components are nonzero.
They are all nonorthogonal to x.

## 4. The three groups together

Small changes to the frame permit arbitrary sufficiently
small h₁,h₂,h₃ simultaneously. Indeed an infinitesimal
rotation with vector w changes xᵢ·sᵢ at the initial frame
by w·(Xᵢ × sᵢ) up to nonzero length factors. The determinant
of the three unscaled rows Xᵢ × sᵢ is −2058. Passing to
hᵢ gives nonsingular derivatives too.

First let all three hᵢ tend to zero through a common
positive value h. Each new pair tends to a perpendicular
pair in sᵢ⊥, varying with r₁ in its group. Choose these
three parameters successively to avoid every unintended
coincidence or perpendicularity with fixed rays of H, the
axes X, and the other limiting pairs. There are finitely
many forbidden choices. A fixed ray other than sᵢ has
nonzero projection to sᵢ⊥, and the limiting lines of
the pair run through open arcs there. Each limiting pair
is required to avoid the other s rays as well.

The yⱼ of a group converge to its s. Contacts between
different groups cause no further problem since the three
s rays are distinct and mutually nonorthogonal. The only
possibility still to check is yⱼ perpendicular to an old
neighbour w of s. In the limit write e₀ = s with unit
length and v₀ = X × e₀ with unit X. The displayed yⱼ has
derivative

    −X + rⱼ v₀

at zero, since e is the normalised projection of s to
x⊥. As w is nonzero in span(X,v₀), perpendicularity
to this derivative rules out at most one value of the
limiting rⱼ. Avoid these finite lists at the same time
as the earlier choices, including for rₖ = −1/r₁.
The yⱼ cannot coincide with s as h > 0.

All the required strict inequalities now hold for small
positive h, including the cap tests. Indeed every yⱼ
is near its strictly selected s, so both other members
of its basis are strictly outside the caps. This places
the graph and gives an open island.

Finally the parameters can vary in a neighbourhood. There
are three frame parameters and kᵢ−1 free r values in
group i. All can be read locally from the labelled rays
with H fixed, and a frame in H leaves only finite isometry
freedom. This gives the claimed K parameters.
