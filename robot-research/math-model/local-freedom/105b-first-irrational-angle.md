# Thirteen rays are necessary and sufficient to force irrationality

A rational placement uses nonzero rational vectors as representatives.
The unit vectors need not be rational. A faithful placement has
all and only the specified right angles between distinct rays.

**Theorem, computer-assisted lower bound.** Every perpendicularity
graph of at most **twelve** distinct real rays in dimension three
has a faithful rational placement. With thirteen rays even a list
of **required pairs alone**, allowing extra perpendicularities,
can force a squared cosine of

    (√5 − 1)/4.

Thirteen is therefore the first order both for failure of rational
placement and for failure to admit an entirely rational squared
cosine table. The example has **23** perpendicular pairs, one
below the maximum of [104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md).
It is rigid. The result concerns pieces, without uncolourability
or a requirement to cover all rays by bases.

## 1. The golden ratio on thirteen rays

Use the following graph. Letters are rays, a group of three is a
basis, and a group of two is a required perpendicular pair.

    chl dim ghk gij af ak am be bj bl cf de ek fj lm

Take c,h,l as coordinate axes. The following steps generate all
other rays from these axes and a. The instruction xyz means take
x perpendicular to the already known y and z.

    fac kah ghk jgf blj ekb igj dei mal

All coordinates of a are nonzero. Otherwise it and the three axes
are contained in a plane and its normal. This union is closed
under common perpendiculars of two distinct rays. Inside it, every
ray other than the normal can have at most two neighbours, whereas
the displayed graph has minimum degree three.

Rescale the coordinate axes independently to put a at (1,1,1).
The metric, up to scale, is now D = diag(A,B,1), A,B positive.
The common perpendicular to u,v is given by (Du) × (Dv). Each
row of the table gives representatives in these coordinates.

    a   ( 1, 1, 1)                b   (−B, −1, 0)
    c   ( 1, 0, 0)                d   (−A²B+A+1, −A²−A, −A²B−A²−A)
    e   ( 1,−A, 1)                f   ( 0, 1,−B)
    g   ( 1, 0, 1)                h   ( 0, 1, 0)
    i   (−B,−A−1, AB)             j   (−1, A, A)
    k   (−1, 0, A)                l   ( 0, 0, 1)
    m   ( B,−A, 0)

The remaining right angles dm and im require respectively

    A²B = (A+1)²,           B = A+1.

Hence A² = A+1 and A = φ = (1+√5)/2. Substitution gives
distinct rays with precisely the 23 specified pairs. Their
ordinary Euclidean coordinates are obtained by multiplying
the first coordinate by √φ and the second by φ.

In particular the squared cosines of a with c,h,l respectively
are A,B,1 divided by A+B+1, namely

    (√5−1)/4,          1/2,          (3−√5)/4.

The table determines the complete squared-cosine field as
ℚ(√5). This also proves uniqueness up to rotation of the
labelled placement. Arbitrary axis signs give isometric rays.

## 2. A restriction on the field of a KS extension

Suppose an uncolourable real family contains these thirteen
rays, and F is the field of all its squared cosines. **No
embedding of F in ℝ can send √5 to −√5.** Indeed the resulting
negative squared cosine contradicts the substitution theorem
[069c](../valuations/069c-real-specializations.md). The geometry
of the thirteen rays alone allows this conjugation of the field
as an abstract field map.

If F is a number field, it follows that

    4 divides [F : ℚ].

The nonidentity embedding of ℚ(√5) has [F : ℚ(√5)] extensions
to ℂ. None is real, so they pair by complex conjugation. In
particular F cannot be totally real. The same degree obstruction
holds for any number field of real Cartesian representatives
of the thirteen rays alone. In that case the formula for a
squared cosine as a square divided by two positive norms
suffices at every real embedding. The field ℚ(√φ) of degree
four attains this bound for Cartesian representatives.

## 3. Why twelve cannot suffice

Use [105](105-eleven-rays-and-two-angles.md) at orders through
eleven. At order twelve work with the full graph of the given
real placement. If a ray has degree at most two, delete it.
Use the density part of 105 to approximate the eleven remaining
rays by faithful rational ones. Restore the deleted ray by a
cross product at degree two, by a perpendicular projection at
degree one, and by a free rational approximation at degree zero.
For close enough approximations no unintended right angles or
coincidences arise.

We are left with minimum degree at least three. As in 105 §2,
enumerate graphs without four-cycles by adding a vertex of
least degree. The edge thresholds at orders 10, 11, 12 are
13, 15, 18. At order 12 this gives 6,934 graphs. Exactly 57
have minimum degree at least three, and 42 of these pass
the determinant signs of 104f. The counts also agree with
an independent generation using nauty geng with options
`-fd3D6 12 18:21`. Minimum degree three implies maximum degree
at most five by the distinct second neighbours, and 21 is the
square-free upper bound here.

| Pairs | Pass signs | Faithful integer example | Excluded below |
|---:|---:|---:|---:|
| 18 | 8 | 7 | 1 |
| 19 | 26 | 20 | 6 |
| 20 | 7 | 7 | 0 |
| 21 | 1 | 1 | 0 |

All 35 [integer examples](twelve.txt) have maximum coordinate
at most five in absolute value. No upper bound on the height
of an arbitrary input is needed.

## 4. The seven exclusions

Indices below are zero-based among the 42 graphs in the
checker's order. For the six cases with 19 pairs the following
instructions specify the entire graph, so the proof can be
checked directly. The first three letters of the start specify
the axes, the fourth is at (1,1,1), and the fifth is perpendicular
to the indicated axis. Write its two other coordinates in axis
order as (1,T). We require faithfulness, so these chart choices
are available and T ≠ 0. Use the same positive A,B as in §1.

Each later xyz uses two edges as in §1. Together with the three
edges of the axis frame, one edge at the fifth ray and the final
edge this accounts for all nineteen pairs.

| Index | Start | Axis for fifth | Steps | Final |
|---:|:---|:---|:---|:---|
| 3 | ahlie | h | cil flc jai bej keb dik gfk | dg |
| 6 | ahlkj | a | bjk ehk dke gkb flg clf ijc | di |
| 17 | agkej | g | fek dkf lae bjl cel hjb idc | hi |
| 28 | beljd | l | ajl cdl gdj ibg hci feh kja | fk |
| 32 | bglje | l | ajl hej ibj dei kad ckh fgc | fk |
| 34 | aklfc | k | dfk efl hce idh bli gcb jaf | gj |

After removing nonzero factors, the final pair requires the
corresponding expression below to vanish.

     3   B(A²−AT+T²) + A² + AB² + AB + 2AT² + T²(B−T)²
     6   AT² + BT² + B² + BT + T²
    17   AB + A + B + B² − BT + T²
    28   A + B(T²−T+1)
    32   1
    34   B−T+1

The first five are strictly positive. In case 34 already
after the steps f and g are perpendicular, an edge missing
from the graph. The computation can divide out the gcd of
the three coordinates after any cross product. A factor
vanishing at a genuine placement would make the cross product
zero, which contradicts distinctness of the two known rays.

The last case, 36, consists of

    bgl cfk dej aj ak al bi ci di eh fh gh.

The three bases all have a member x perpendicular to a, one
perpendicular to i, and one perpendicular to h. Thus for
each x among l,k,j the second member is x × i and the third
is x × (x × i). Consequently

    (x·i)(x·h) − (x·x)(i·h) = 0.

On a⊥ this is a nonzero binary quadratic. Both linear forms
are nonzero since i and h differ from a. Their product cannot
equal a nonzero multiple of the positive definite norm, or be
identically zero. There are at most two projective roots, a
contradiction.

## 5. Verification

With Python 3.10 or later, SymPy and assertions enabled, run

    python3 -B first_irrational.py

The [checker](first_irrational.py) identifies each of the 42
graphs and tests the integer placements for faithfulness.
It computes the cross products and dot-product identities as
polynomials over ℤ. For §1 it verifies every pair and checks
distinctness by substituting B = A+1 and reducing modulo
A²−A−1. No test relies on approximate angles.
