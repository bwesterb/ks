# Four untouched bases characterize Conway–Kochen through order 31

**Theorem.** Let a set of at most 31 distinct real rays in dimension
three be uncolourable for all its orthogonal pairs and all its
orthogonal triples. Suppose that at a ray v exactly four bases remain
after deleting its neighbours. Then the system is the **31-ray
Conway–Kochen system** up to orthogonal equivalence. The equivalence
can send v to its vertical axis (0,0,1).

There is no multiplicity hypothesis. In particular every other
possible uncolourable system through order 31 must leave **at least
five bases at every ray**, by [rule 1](../../notebook/22-colouring-rules.md).
This characterizes one extremal property. It does not show that an
arbitrary uncolourable system of this size has a ray attaining four.

This computer-assisted proof extends [024c](024c-conway-kochen-rigidity.md)
and [024d](024d-five-untouched.md). It uses the geometry and word
lemma there. Run the exact checks, with standard Python and assertions
enabled, using

    python3 -B equality.py
    python3 -B paths.py
    python3 -B sectors.py
    python3 -B fourplus.py
    python3 -B fivefold.py

## Reduction

Use v as vertical axis. The quarter-turn sweep in 024d, building on
the seam argument of rule 1′, gives the nineteen core rays. These
are v, three pairs of horizontals and four untouched bases forming
a quarter-turn orbit about v. In particular an untouched base uses
one slope direction in each of the three original horizontal pairs.

Call an additional pair of horizontals relevant if each member occurs
in some base besides the base through v. When seeking a colouring
with v zero, an irrelevant pair can be settled by selecting its
member used in another base if any. Select all unpaired horizontals
too. None of these choices conflicts with a core nonhorizontal ray
or a binary option on an active line.

Each relevant pair uses at least six further rays, two horizontals
and at least one pair of noncore binary options on each of its two
lines. Thus there are at most two such pairs. If there are none,
the whole completion argument of 024c applies. At equality it uses
all twelve available rays in the prescribed positions, leaving no
room for additional horizontals. This gives exactly the claimed
example. The two remaining cases will give contradictions.

## One relevant pair

Repeat the computation of 024d with a total binary budget of **ten**
and thus a cheaper orientation of budget at most **five**. Keep the
same orders P,Q,S, placements and numbering of the active lines from
024d. In particular Q is (1,2,0). As before, in the half case c₀ = 1/2
we use only P,Q and the two mixed choices. All other cases also use
the two uniform choices.

[The checker](fourplus.py) uses the same box and simultaneous word
tests. At depth thirteen the counts in boxes A through I of 024d
remain respectively 13, 81, 45, 2, 12, 5, 11, 6, 8. There are also
22 cells in the following nonhalf box, endpoints in thousandths.

| box | g | r | t | x |
|---|---:|---|---|---|
| J | 2 | 660–670 | 495–505 | 330–340 |

Testing on the whole containing boxes again eliminates A,C,D,E.
The only mixed words for P and the two placements of Q in B are
again 1231,1031,1031 respectively. This is impossible by the same
two comparisons in 024d.

### The new box J

For P only 01 and 20132 remain, so 01 is required for a mixed choice.
Its collision equation gives

    t F = 1,   F = 1+r+rt,   r = (1−t)/(t(1+t)).

For Q in placement 1 the only words left are 031, 1202, 1312,
02131. The equation for 1202 is

    F / (t (1+t)² (1+rt)²) = 1.

Using t F = 1, its left side becomes 1/(2t)². This gives the excluded
half case. Thus 1312 is needed for the uniform choice on 1,2. Its
equation combined with that of 02131 would force H₀ = 1, again
excluded. Consequently 031 is needed for the uniform choice on 0,1.

Using t F = 1 in the equations for 031 and 1312 and taking positive
square roots gives respectively

    t − (1+t)x + (2t−1)x² = 0,
    t(1+t²)(1+x²) − (1−tx)² = 0.

The first left side increases strictly in t and decreases strictly
in x throughout J. The second increases strictly in both variables.
They vanish together at (t,x) = (1/2,1/3), hence nowhere else in J.
But t = 1/2 now means c₀ = 1/2. This excludes J.

### Half-height boxes F through I

Here the two mixed choices are tested together up to budget **six**.
Every order and placement used below needs at least four on its
cheaper orientation. Its other orientation therefore has budget
at most six and passes the same tests. A palindrome with the half
index at its middle interior position is impossible. Equation (1)
of 024c forces the middle squared length to be one, which would use
the already represented intrinsic pair.

* In F both orientations of P need 031 for both signs, hence four
  on each additional line. Both orientations of Q need at least two
  on letter 0. This costs at least twelve.
* In G both orientations of P require 031 twice, and both of Q in
  placement 0 require 132 twice. As in 024d their unordered squared
  lengths on the additional line differ, so their two costs of four
  on that line must add.
* In I both placements of Q need either 132 twice, or 1202 and 132.
  Thus each placement requires at least one pair as prescribed by
  132 on **each** additional line. The two placements again give
  different unordered squared lengths by 024d. This uses at least
  eight, leaving at most two for all original lines. But 1202 costs
  three on original lines alone. So 132 must occur twice in every
  test, taking four per placement on each additional line.

It remains to consider H. Let a₀,a₁ be the costs on the two additional
lines, each even and at least two. Let b₀,b₁ be the total costs on
the two complementary triples of original lines of Q. A placement
of Q tests both orientations, and changing placement keeps the three
original lines and exchanges the two additional lines. Thus each
bᵢ occurs once with each aⱼ.

The mixed-word table in budget six gives the following facts.

1. Placement 0 always requires at least two on original lines.
2. Placement 1, when the additional line costs two, requires at
   least three on original lines.
3. When the original lines cost three and the additional line costs
   two, placement 0 uses 1231 for at least one mixed choice. In
   placement 1 the two words are 031 and 1202.

If both a values are at least four, the first fact forces total
cost at least twelve. If just one is two, the first two facts give
b₀+b₁ ≥ 5, also too much. Hence both a values are two and both b
values are three.

Use the positive acute representatives for the three original lines
in one orientation of Q, and rotate all three by a quarter-turn R for
the other. In each orientation use the same representatives for the
two placements. The direction of letter 3 in placement 1 can be taken
as R of that in placement 0, with R in the cyclic sense of 024d.

In orientation i write sᵢ for the starting sign of 031 in placement
1. The other mixed choice has opposite sign on 0,2 and its word
1202 therefore also starts with sign sᵢ on letter 1. Its first
interior position on letter 2 is a cost-two pair because this is
the half index. The word 1231 required in placement 0 has that same
first step, with squared length different from one. There is only
room for one such pair on letter 2. Hence 1231 must start with
sign sᵢ too.

In each placement the required extra-line pair is unique. In 1231
the second interior squared length, and in 031 the first, are
both strictly less than one throughout H. Thus for a fixed choice
of original lines the shorter option on **each** of the two extra
lines must have sign sᵢ in the acute representatives. Let d be the
additional direction for orientation 0, placement 0. The ordered
representatives for the two placements in the two orientations are

    orientation 0      d,    Rd,
    orientation 1     Rd,   −d.

The common representative Rd forces s₀ = s₁. The opposite ones
d and −d force s₀ = −s₁. This excludes H and finishes the case of
one relevant pair.

## Two relevant pairs

All twelve further rays are now prescribed in kind. Each relevant
horizontal pair contributes two horizontal rays and four nonhorizontal
options, one binary pair on each of its two perpendicular planar
lines. Call these four options a group. There are two groups. On
the original six lines only the intrinsic pairs at half height
can occur, since all other binary pairs would cost another ray.

We give v zero and use the same orbit roots as before. In each group
**any one of the four options** may be selected if compatible with
the roots. It determines which horizontal to leave unselected in
that pair. The other horizontal covers its binary base. An option
has only one perpendicular horizontal, so the two groups need only
avoid conflicts with the roots and each other.

For a root choice, a group has an available option if it has one
not perpendicular to any chosen root. The following two conditions
each suffice for a completion.

* Both groups have at least two options available. No two distinct
  rays have two distinct common normals, so some cross pair works.
* One group has both options of one binary pair available and the
  other has at least one available option. The only common normal of
  that binary pair is horizontal, so a nonhorizontal option cannot
  block both.

We check that some root choice always satisfies one of these two
conditions. No actual angles need to be searched.

### Orbit coordinates and root conflicts

Use indices modulo three and orbit times modulo four. Let zᵢ be
the planar slope at index i in E, so

    zᵢ·zⱼ = −1 for i ≠ j,     |zᵢ|² = Hᵢ = (1−cᵢ)/cᵢ.

Choose horizontal coordinates so the acute lines of P have unit
directions u₀,u₁,u₂ at increasing angles 0, θ₁, θ₂ below 90°.
Choose the cyclic sense for R. Then

    z₀ along u₀,    z₁ along Ru₁,    z₂ along −u₂

with positive multipliers. This follows from the line choices of P
and the negative scalar products with z₀.

As before the half flag means c₀ = 1/2. The adjacent flag means

    c₀ c₁ = c₂.

Only opposite orbit times of the half index can conflict across a
half-turn. Across a quarter-turn only index 0 at time n and index 1
at time n+1 can conflict, and they do exactly when the adjacent flag
holds. Indeed the quarter-turn equation is cᵢ cⱼ = cₖ, which by the
ordering must use k = 2. The sign follows from z₀·Rz₁ < 0.

For each cyclic order (i,j,k) take the indices

    a, j, b, j       with a,b independently in {i,k}

at times 0 through 3, and also the same choices shifted by one
time. In the half case keep just j ≠ 0 and a ≠ b to meet the
active intrinsic pair. Discard choices containing the adjacent
conflict when that flag holds. These are precisely the choices
tested below.

### Recording one group

Let d be the unit direction of one line of a group, taken at angle
between 0 and 90°. It lies in gap g strictly between two consecutive
original directions modulo 90°. Form the six signed coordinates

    Aᵢ = d·zᵢ,       Bᵢ = d·Rzᵢ.

These are nonzero and satisfy

    Aᵢ²+Bᵢ² = Hᵢ,       Aᵢ Aⱼ + Bᵢ Bⱼ = −1  for i ≠ j.

Their signs, in order A₀,A₁,A₂,B₀,B₁,B₂, follow immediately from
the angles.

| gap g | A₀ | A₁ | A₂ | B₀ | B₁ | B₂ |
|---|---|---|---|---|---|---|
| 0 | + | + | − | + | − | + |
| 1 | + | + | − | + | − | − |
| 2 | + | − | − | + | − | + |

A binary pair along d has absolute lengths L and 1/L with L ≥ 1.
For each coordinate mark 1 if its absolute value is L, mark −1
if it is 1/L with L > 1, and 0 otherwise. Record separately whether
L = 1. This gives a six-entry signature. Use a second signature for
the binary pair along Rd, **still referring to the same six
magnitudes**.

Each signature determines which roots block each option up to a
common sign reversal. For example take options −d/L and Ld. They
are blocked respectively by projections +L and −1/L. The projections
of the orbit at index i are Aᵢ, Bᵢ, −Aᵢ, −Bᵢ in time order.
A common sign reversal shifts all blockers by two times. For the
second binary pair shift by one further time, rotating d to Rd.

### Necessary conditions on the signatures

[The finite checker](fivefold.py) uses only the following facts.

1. Within A or within B, two coordinates of like sign cannot have
   the same nonzero mark. Equality of signed projections would make
   d perpendicular to the difference of two slopes. That difference
   is perpendicular to the third slope, making the group line an
   original direction. For opposite signs, if the remaining two
   signs in the other coordinate are also opposite, the product of
   magnitudes must be below one. If they agree it must be above one.
   This follows from the scalar product −1. When both marks are
   nonzero the product is determined relative to one.
2. At half height neither coordinate of index 0 can have magnitude
   at least one. Also H₀ ≤ H₁ ≤ H₂ and H₀ ≤ 2 ≤ H₂. When both entries
   of an index are marked for L > 1, the three possible squared
   lengths in increasing order are 2/L², L²+1/L², 2L². Use these
   inequalities wherever the entries permit.
3. Equal nonzero marks on Aᵢ,Bᵢ force the group directions to make
   45° with the original line i. This can happen for at most one
   index per group, and cannot happen at the same index for both
   groups. If L = 1, the index also has cᵢ = 1/3. If this happens at
   index 0 or 2 then all three heights are equal. At index 1 with
   c₁ = 1/3 the half and adjacent flags are equivalent by summing
   the heights.
4. Signatures on d and Rd either have disjoint support or use
   the same L, in which case they must agree. Two unit signatures
   in particular must agree.
5. Under the adjacent flag, if A₂ and B₂ have opposite nonzero
   **marks** for L > 1, there can be no other nonzero mark in
   this signature. The proof follows.

For the last fact the adjacent relation gives

    H₀ H₁ = 2,       H₂ = H₀ + H₁ + 2.

Put s = 1/L². We have H₂ = s+1/s, so 1/s > H₁. Thus no other
coordinate can have magnitude L. If another index i has a coordinate
of squared magnitude s, exchange A and B if necessary so that
A₂² = s. If Bᵢ² = s, the product Bᵢ B₂ has magnitude one. This
alone is **not** a contradiction when Bᵢ B₂ = +1. In that case
Aᵢ A₂ = −2, hence Aᵢ² = 4/s > H₁, impossible. The other sign
would force Aᵢ A₂ = 0.

Thus Aᵢ² = s. By the distinct signed projections in part 1,
Aᵢ A₂ = −s. Now Bᵢ² = s(1−s)² and

    s < Hᵢ = s + s(1−s)² < 2s.

The other index among 0,1 has H value 2/Hᵢ > 1/s. This contradicts
H₂ = H₀+H₁+2 and proves the restriction.

### Finite table

For each root choice store three bits for a group, indicating at
least one available option, at least two, and both options of one
binary pair. Also record the index, if any, certified at 45° in
part 3. Merge identical records. For every two records, including
equal ones, skip only the impossible duplicate 45° index. Check
the two completion conditions above over all root choices.

| half | adjacent | root choices | distinct group records | failing pairs |
|---|---|---:|---:|---:|
| no | no | 24 | 6012 | 0 |
| no | yes | 12 | 1009 | 0 |
| yes | no | 8 | 1892 | 0 |
| yes | yes | 4 | 217 | 0 |

All real groups are included, since the restrictions were necessary
and every possible sign reversal was allowed. The table therefore
gives a colouring in the two-group case. This finishes the proof.
