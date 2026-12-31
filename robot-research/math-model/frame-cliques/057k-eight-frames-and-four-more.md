# A rigid eight-base configuration is colourable with four further bases

**Theorem, computer-assisted.** Suppose a list of at most **twelve**
required orthonormal bases of real rays in dimension three is
uncolourable. Require at most one 1 per perpendicular pair.
Among eight pairwise disjoint bases with no orthogonal triple
assembled across three, at most **24** of the 28 pairs are in
contact. Here a contact is a perpendicular pair across the bases.

[057i](057i-nine-disjoint-bases.md) bounds the contact count by
25 and lists one necessary pattern for equality. That pattern
is realised, uniquely up to orthogonal transformation. Its field
of squared cosines is cubic. We prove that **any four further
bases** can be added while preserving colourability. There is
no restriction on the number of rays or the sharing of the four
new bases.

Compared to [057g](057g-four-more-bases.md), we can price almost
all frames that make three contacts or more by listing the actual
directions of their slots. When an individual frame is expensive,
its contacts to other expensive frames are then constrained as well.

## 1. Rigidity

Use the row numbering of [057h](057h-two-missing-contacts.md),
now with 127 log variables for the eight frames. For the unique
signed pattern of 057i, `EIGHT` in [nine.py](nine.py), form the
log equalities and eliminate columns in decreasing order. Whenever
two rows for contact variables agree, equate their complementary
rows and repeat the elimination. As before wᵢ denotes the square
of the absolute entry corresponding to variable i. The resulting
row relations give

    w₅₇ = w₅₈ = w₂/(w₁w₃),      w₀ w₁₃ = w₅₇,
    w₁₂⁵ w₀⁴ = w₁ w₅₇⁶.

Write x = w₀, y = 1−x. The pairs 0,1 and 2,3 and 12,13 and
57,58 are complementary. Thus w₅₇ = 1/2 and w₁₃ = 1/(2x),
so r = 2x−1 is positive. Since w₁₂ = r/(2x), we obtain

    2r⁵ = xy,       8r⁵ + r² − 1 = 0.

The polynomial factors as (2r²−r+1)(4r³+2r²−r−1).
Consequently **a = 2r** is the unique positive root of

    a³ + a² − a − 2 = 0.

This determines x,y and w₂/w₃, hence the first four variables.
The span test in 057h §1 now succeeds on **all fifty** complementary
pairs taken in increasing order. The contact matrices are therefore
determined, including their signs up to orientations by 057i.
The graph of contacts is connected, so placing one frame fixes all
others.

## 2. Coordinates

Put T = a²−a. Use the positive diagonal metric (T,2T,2), so
physical coordinates use the respective scale factors √T,√(2T),√2.
Number the frames from zero. The first is the coordinate frame.
Begin frame 1 with

    b₀ = (0,1,T),       b₁ = (1,−1,1),

then take their common normal b₂. For the indicated frames use
the following first rays. Take the second ray to be the common
normal of the first ray and the ray in the last column, then
complete the frame.

| Frame | First ray | Other input |
|---:|---|---|
| 2 | (0,1,−a−a²) | b₁ |
| 3 | (0,1,−T) | b₁ |
| 4 | (1,0,a²−1) | b₀ |
| 6 | (1,0,−1) | b₂ |
| 7 | (2,T−1,0) | b₀ |

Finally take slot one of frame 5 to be the common normal of
the first rays of frames 2 and 6. Slot zero is its common normal
with b₀. Complete the frame.

[eight_exact.py](eight_exact.py) checks that the 24 rays are
distinct and have exactly the stated contacts and eight triples.
All squared cosines are thus in ℚ(a), and w₀ gives equality.
The cubic has no rational root.

## 3. Covering the possible clashes

Take a uniform unit direction, the resulting strengths and the
clash events of 057g. An absence of clashes gives a colouring.
Call the eight frames just placed old. Let I be the probability
of some old clash. For a further frame F let C(F) be the
probability of a clash between F and an old frame with no old
clash.

Use the constants

    A = 0.01556,      P = 2A = 0.03112,      b = 0.065.

Recall that a fixed winner losing to a fixed perpendicular
blocker costs at most A. A single contact therefore clashes
with probability at most P. We need to list all new frames F
that may have C(F) > b. We can assume F makes at least three
contacts since 2P < b.

For a ray p write S(p) for the subset of old rays perpendicular
to p, including all old mates if p itself is old. A set of size
at least two determines p uniquely. The old rays give **131**
different common normals of pairs.

### A slot with two old perpendiculars

Assume a slot p of F satisfies |S(p)| ≥ 2. If a contact uses
another slot, its old end q differs from p since the contacting
bases are disjoint. Thus F contains p and the common normal of
p,q, and is determined. Try all 131 normals and all old q ≠ p.
Omit old frames, retain those with at least three contacts and
deduplicate by the unordered triple of sets S. Indeed, once p
is identified, q belongs to the set of another slot and determines
that slot with p. This gives **1,575** frames.

It remains possible that every contact uses p. If p is old,
a clash with no old clash requires that p win F but lose the
old frame through p. Indeed the bases whose winners can clash
with p are disjoint from that old frame. A union bound over
the two old mates gives cost at most 2A.

For p outside the old rays we need |S(p)| ≥ 3. There are exactly
five such normals, each with three old perpendiculars. The
rotation calculation of §4 handles these.

### One old perpendicular at every slot

We may now assume |S(p)| ≤ 1 at each slot. All three slots must
make contacts. Write the three old ends as y,z,w in increasing
order, and label the new slots correspondingly. The old ends
are distinct since a repeated one would belong to F. No two
are perpendicular. For example, if y,z were perpendicular,
then y and the second new slot would share two perpendiculars,
z and the first new slot.

Choose v the common normal of y,z and u the common normal of y,v.
The first new slot has representative h = s v+t u. The second
is the common normal of h,z. The last is along the projection
of z onto the plane perpendicular to h, so

    (h·z)(h·w) − (z·w)(h·h) = 0.

This is a homogeneous quadratic in s,t whose s² coefficient
is nonzero since v is perpendicular to z. Try every real root,
including any at s = 0. Reconstruct the slots and keep only
those with the three specified singleton sets S. This gives
**774** frames.

## 4. A single contacting slot

For one of the five remaining normals p choose perpendicular
mates v,w of equal length. The other slots of a frame through
p can be written

    v + t w,        w − t v,        −1 ≤ t ≤ 1

after swapping slots if necessary. Test the 48 values t = k/24
for −24 ≤ k < 24. Since the endpoints describe the same frame
and atan has derivative at most one, the angular difference
δ from a nearest test is at most 1/48.

At each test count clashes through p against **all** old frames
corresponding to S(p), even if special coincidences would make
some of them share rays with the test frame. Only p winning the
frame and the specified old end winning its frame matter here.
The extra probability where p wins the original frame and loses
the test frame is at most

    2(f(δ) + f(π/2−δ) − f(π/2))
    ≤ 2δ (1/√2 − 1/√3)/π < 0.0018,

using the gap formula and concavity from
[036 §2](../frame-average/036-ten-bases-always-colour.md) with
f(t) = 2 asin(sin(t/2)/√2)/π. Indeed each of the two test mates
lies in one of the two quarters between the actual mates.
Thus a bound of b−0.0018 at each test suffices.

## 5. The expensive frames

The area calculation gives I ≤ 0.4930861988, and the following
upper bounds. The last column counts individual upper bounds
above b.

| Group | Number | Largest bound | Above b |
|---|---:|---:|---:|
| Two old perpendiculars on one slot, another slot in contact | 1575 | 0.1037911975 | 21 |
| Three singletons | 774 | 0.0782942453 | 8 |
| Rotations before the allowance of §4 | 240 | 0.0629571591 | 0 |

Only the 29 listed expensive frames can exceed b. Write g(F)
for their individual bounds less b. Among any four distinct
new frames take the subset X of these expensive ones.

Begin with the union bound I + 4b + 6P. Add g(F) for F in X.
For any pair in X known to share a ray or lack a contact,
deduct P since such a pair cannot clash. The checker verifies

    max over |X| ≤ 4 of
      Σ_{F in X} g(F) − P · (number of certified pairs in X)
    ≤ 0.0387911975.

It can omit adding a frame whose increment is nonpositive since
that increment can only decrease as more frames are added.
The certificate for a pair uses either of two sufficient tests.

* If a slot of one frame and a slot of the other are both
  perpendicular to the same two old rays, the slots coincide.
* If all nine dot products of unit representatives are certified
  nonzero, a contact is impossible.

Thus the whole clash probability is at most

    0.4930861988 + 4b + 6P + 0.0387911975 = 0.9785973963.

This proves the theorem.

## 6. Verification

With assertions enabled run from this directory

    set -o pipefail
    g++ -std=c++17 -O3 eight_area.cpp -o /tmp/ks-eight-area
    python3 -B eight_exact.py | /tmp/ks-eight-area

The Python checker reduces cubics by a³ = 2+a−a². For each
quadratic or rotation it uses expressions u+v√d with one
nonnegative d in ℚ(a). When the terms have opposite signs the
comparison uses u²−v²d. Signs in ℚ(a) are found exactly by
reducing to degree two, then bracketing the positive root
between dyadics as needed. For the rotations take v,w
perpendicular to p and one another. Multiplying v by w·w and
w by √((v·v)(w·w)) gives equal lengths. The common normal in
the chosen metric is obtained by multiplying the ordinary
cross product componentwise by (2,1,T).

[eight_area.cpp](eight_area.cpp) uses the chart calculation of
057g §3 with up to 4096 subdivisions per side and a cutoff for
charging forced clashes at one eighth the final resolution.
Trials with side counts 128,256,…,4096 can stop upon proving
the desired threshold. The 10⁷-scaled integer vectors approximate
true unit coordinates with error below one per coordinate.
Hence the error in a scaled dot product is at most 6·10⁷
by changing one vector at a time. This verifies the second
test in §5. Signed 64-bit bounds suffice, as even charging
3·4096² squares at the full scale 10¹⁰ stays below 2⁶³.
