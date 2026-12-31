# A rigid seven-base configuration and four arbitrary further bases

**Theorem.** The contact pattern of
[057e](057e-seven-dense-frames.md) has exactly
one realisation by real rays in dimension three up to orthogonal
transformation, with squared inner products generating precisely
ℚ(√2). This rigidity has a short algebraic proof.

**Extension theorem, computer-assisted.** Add any four more required
bases of real rays, with arbitrary sharing. There is a colouring
hitting each of the eleven bases once and selecting no perpendicular
pair. Extra rays outside the eleven bases can be set to zero.
Thus in an uncolourable list of eleven required bases, **every**
seven with at most one sharing pair and with no orthogonal triple
assembled from three pairwise disjoint bases must have a disjoint
pair without contact. The last implication also uses the classification
in 057e.

The extension theorem uses the actual geometry of the seven frames.
One can bound the probability of **any** clash among their winners,
then price a new frame only on directions still free of those clashes.
The check takes a few seconds with integer arithmetic.

## 1. Rigidity

Give frames A,B′,C,D,E,M,N the following rows of contact slots,
numbered from zero.

    -000111
    0-11022
    01-2022
    012-201
    0120-21
    00011-0
    000110-

The last two share slot zero, a ray x. All other pairs are disjoint.
Use x as the vertical axis. Represent each nonhorizontal ray by its
slope, the vector u in the representative (u,1). Two such rays are
perpendicular exactly when their slopes have dot product −1. A
horizontal ray perpendicular to one of them determines its slope
direction up to sign.

The horizontal rays of A,B′,C are respectively a₁,b₂,c₂ since
all three contact through x. There is no second horizontal ray in
one of them since that would put x in that frame. D,E have no
horizontal rays since their contacts to M,N use other slots.
No slope in these five bases is zero. Write aᵢ,bᵢ,cᵢ,dᵢ,eᵢ also for
the slopes whenever finite. By rotation and reflection in the
horizontal plane put

    a₀ = (1/t,0),    b₀ = (−t,b),    c₀ = (−t,c),    t,b > 0.

Here a₀ is perpendicular to b₀ and c₀, and b,c are nonzero since
the three horizontal rays are distinct. Put B = t²+b². In a base
with a horizontal ray, the other slopes have the form u,−u/|u|².
Thus b₁ perpendicular to c₁ gives

    B(t²+c²) + t² + bc = 0.                                    (1)

The contacts of D and E give

    d₀ = (−t,d),     e₀ = (e,0),     d₂ = λ c₀,

with λ nonzero. The two contacts through slot one of M force d₀,e₂
parallel as slopes, and those through slot one of N force d₁,e₁
parallel. Since d₀·d₂ = e₂·c₀ = −1, we have e₂ = λ d₀.
Also d₁·b₀ = B by the contact to b₁, and e₁·b₀ = −1, giving
e₁ = −d₁/B. Now e₁·e₂ = λ/B = −1, so λ = −B.
From d₂·e₀ = e₁·e₀ = −1 we obtain

    e = −1/(Bt),        d₁ = (−B²t,y).

Set W = B²t². Taking products of d₁ with b₀,c₀,d₀ in turn gives

    yb = B−W,       yc = 1/B−W,       yd = −1−W.                 (2)

In particular y ≠ 0. Also d₀·c₀ = 1/B, so B²dc = B−W.
Multiplying this identity and (1) by y² and using (2) gives

    (B−W)y² = −B²(1+W)(1/B−W),
    W y² = −B²(1/B−W)(1−W).

Cancel the nonzero factor 1/B−W = yc and eliminate y² to get
W(1+W) = (B−W)(1−W). Hence

    W = B/(B+2),       y² = 2(B−2)(B+1)/(B+2).

Thus B > 2. Finally b² = B−W/B² and y²b² = (B−W)² simplify to

    0 = 2(B−2)(B²+B−1) − B³ = (B+2)(B²−4B+2).

Consequently **B = 2+√2**. The positive t,b are determined, then
y,c,d follow from (2). The slots in M and N also follow, since
their slot-one rays are horizontal and perpendicular respectively to
d₀,d₁. This proves uniqueness.

For existence, use these same formulas and complete the bases.
[seven_exact.py](seven_exact.py) verifies distinctness, the pattern
and that the twenty rays have exactly seven orthogonal triples.
It uses coordinates (u,v,w) for the physical vector (tu,bv,w) and
the diagonal metric (t²,b²,1). All coordinates are then in ℚ(√2),
since c/b, d/b and y/b follow from (2) and b². Hence all squared
cosines belong to that field. The squared cosine between x and
b₀ is 1/(1+B), which generates the field.

## 2. Pricing a new frame

For a uniform unit direction p use the strength |p·v| with unit
representatives. Ignore ties of measure zero. A clash means **disjoint**
required bases with perpendicular winners. With no clash there is
a colouring by [044](../winner-contact/044-simultaneous-winners.md).
Indeed process the winners from weakest to strongest, taking a ray
unless some neighbour was already taken. If B is left unhit, its
winner y was refused by the weaker winner x of some A. Then x is
outside B and y outside A. A common ray z of A,B would force y,
perpendicular to x,z, to be in A. Thus A,B would supply a clash.

For a fixed blocker v perpendicular to u, the probability of u winning
one or more of r given bases through u while weaker than v is at most

    (r+1) f(πr/(2r+2)) − r f(π/2),
    f(t) = 2 asin(sin(t/2)/√2)/π.

This is the single-blocker calculation of
[046f](../winner-backup/046f-both-mates-and-high-rays.md). At strength
s of u in [1/√3,1/√2], let t = 2 acos(s/√(1−s²)). In azimuth
modulo π the blocker beats u on an interval of length t. The
winning set has period π/2 and length at most r(π/2−t) per period.
Thus the intersection has length at most min(t,r(π/2−t)).
Use s = π f′(t), uniform strength and integration by parts.
Outside this range the event has zero probability.

For r = 1,2 respectively we can use the bounds

    A = 0.01556,          B₂ = 0.02350.

For example, with a equal to A or B₂ take
z = 3.14159(a+r/3)/(2r+2). The square of
z−z³/6+z⁵/120−z⁷/5040 exceeds respectively (2−1.41421)/8 or 1/8.
Both inequalities use rational numbers only.

A single disjoint pair therefore clashes with probability at most
2A, charging the weaker winner. Call the seven frames of §1 old.
We will use two numerical results proved in §3.

1. The probability of a clash among old frames is at most **0.385**.
2. Take a new frame F making at least four contacts to old frames,
   with some slot contacting at least two **distinct old rays**.
   The probability of a clash of F with an old frame and no clash
   among old frames is at most **0.086**.

In every other case we can charge at most **5A+B₂** per new frame.
For at most three contacts use 6A. Otherwise each slot contacts at
most one distinct old ray. Only x occurs in two old bases. It can
contact F through at most one slot, since otherwise x would be in F.
Thus there are at most two single contacts at cost 2A each, and a
double contact through x. The latter costs at most A+B₂, splitting
according to which of x and its partner in F is weaker.

As 5A+B₂ = 0.1013, a union bound over the old clash, the four
new frames against old frames and the six new pairs gives

    0.385 + 4(5A+B₂) + 6·2A = 0.97692 < 1.

This proves the extension theorem. Fewer than four new bases work
as well. No completeness or criticality assumption is used.

## 3. Reproducible finite bounds

Run from this directory with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 seven_area.cpp -o /tmp/ks-seven-area
    python3 -B seven_exact.py | /tmp/ks-seven-area

### The list for the second bound

A slot p that contacts at least two distinct old rays belongs to the
88 common normals of pairs of the twenty old rays. For each such
normal the exact checker counts at most three old frames not containing
p but having a ray perpendicular to it. Hence there is a second
contacting slot r of F meeting some old ray q. We have q ≠ p since
the bases of this contact are disjoint. Thus r is the common normal
of p,q and F is determined. Try every p and q, deduplicate unordered
frames, omit old frames and retain those making at least four contacts
with old frames. This gives **97** frames with four contacts and
**three** with five. It is harmless that this list can include
frames beyond the ones needed.

The Python code computes all perpendicularities exactly. To send
unit representatives to [seven_area.cpp](seven_area.cpp), truncate
each physical coordinate towards zero at scale 10⁷. The signed
integer is found by comparing squares in ℚ(√2), so its error in
scaled units is less than one.

### Upper bounds for spherical area

Fold antipodes and use three charts, assigning the largest absolute
coordinate to the first position cyclically and rescaling it to one.
The other two coordinates s,t each range from −1 to 1. The probability
element in each chart is

    ds dt / (2π(1+s²+t²)^(3/2)).

Subdivide the square into four equal squares repeatedly. At a square
with midpoint (u/n,v/n) and half-width 1/n, let (a,b,c) be the
correspondingly cycled truncated coordinates of a ray. Up to the
same positive scale for all rays, its strength lies within

    3n + |b| + |c|    of    |an+bu+cv|.

The first term covers the three coordinate truncations throughout
the chart. Retain any winner whose upper endpoint is at least the
largest lower endpoint in its frame.

For the first bound discard a square if no old contact has both
ends still possible winners. For the second discard if no contact
between F and an old frame has both ends possible, or if an old
clash is already forced by singleton winner sets. Charge a remaining
square in full once n reaches 1024, or earlier at n ≥ 64 if a clash
in the tested group of contacts is forced. All other squares are
subdivided.

For a charged square put

    d = n² + max(|u|−1,0)² + max(|v|−1,0)².

The mass is at most 2n/(π d^(3/2)). Replace π by 3.141,
√d by its integer floor, and round up in units of 10⁻¹⁰.
All operations fit in signed 64 bits. In particular every chart
has at most 1024² leaves, each charged at most 10¹⁰ units, and
the numerator for one charge is at most 2000·1024·10¹⁰.

The first bound and the largest of the hundred second bounds,
in these units, are

    old 3845799010
    additional 853216281
