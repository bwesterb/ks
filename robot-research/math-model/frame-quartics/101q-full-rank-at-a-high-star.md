# Full quartic rank on a high star through thirty

**Theorem, computer-assisted.** Let at most thirty distinct
real rays in dimension three form an uncolourable family.
Use all geometric bases and perpendicularities. If e and
three pairwise nonperpendicular neighbours d₁,d₂,d₃ of e
each occur in at least three bases, then the geometric basis
quartics have **rank ten**. No criticality assumption is
needed.

By [101h](101h-high-rays-force-factors.md), rank loss would
require every basis to be level for

    P(X) = (e·X)(d₁·X)(d₂·X)(d₃·X),

so that P sums to zero over the three unit rays of the
basis. By [101o](101o-stars-need-a-blocked-basis.md),
selecting the leaves d₁,d₂,d₃ would leave a completely
blocked basis H. We exclude this remaining possibility by
restoring the leaf bases to the small list of residual
graphs, using the contact identities of
[101p](101p-swapping-a-leaf.md) and
[101r](101r-reflected-endpoints.md).

## 1. The residual graphs

Use the notation of 101o §1 and keep only covered rays.
Let N count rays, T count bases, and k count bases containing
a leaf. A residual basis contains no leaf. As in 101o,

    N = 4+2k−c+g+n ≤ 30,       k ≥ 9,       T ≥ 15.

Here c counts the leaf bases containing e, g the blockers
other than e in no leaf basis, and n the available rays,
meaning the rays other than the leaves and their perpendicular
neighbours. In particular n ≤ 11. All rays apart from e and
the three leaves have multiplicity at most two, and a blocker
other than e can occur in at most one residual basis. Every
multiplicity is at most five by
[030e](../active-extension/030e-nineteen-companions.md).
Also N ≥ 26 by [048f](../frame-budget/048f-twenty-five-rays.md).

The completely blocked bases have the two possible forms
in [101n](101n-a-unique-hexagon.md), so their number z is
one or two. The other residual bases give a **matching**
and full triangles on the available rays. Let a count pairs
through e, b the other available horizontal rays, and p the
nonhorizontal pairs. By
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
at least six bases have no horizontal. Each of these except
the z completely blocked ones uses at least two available
rays, each occurring at most twice. Thus

    4 ≤ 6−z+2a+b ≤ n ≤ 11.

Use [blocked_frames.py](blocked_frames.py). For each n,z
take all a,b in this range, and all p fitting among the
n−2a−b nonhorizontal vertices. Start with the p and a
matchings. Add full triangles as in 101o §§2–3, keeping
multiplicities at most two. Each triangle has at most one
horizontal. Such a triangle makes its two other rays a pair
of squared height 1/2. Enforce that these pairs form an
induced matching and the horizontal belongs to just one
such triangle. Test the homogeneous P equations of 101o.
Use the same coloured keys, now with just the four classes
of vertices,

* nonhorizontal paired vertices,
* horizontal paired vertices,
* other horizontal vertices,
* remaining vertices.

Keep all stages covering the n available rays, requiring
z+p plus the number of full triangles avoiding horizontals
to be at least six. Extra perpendicularities are left for
the final search on the whole family.

## 2. Restoring the leaves

Order one completely blocked basis as h₁,h₂,h₃ according
to the respective perpendicular leaves. Use unit signs so
that e = Σ aᵢ hᵢ with all aᵢ positive. Put Aᵢ = aᵢ² and

    mᵢ = hᵢ−aᵢ e,         Hᵢˢ = mᵢ + s aᵢ e,       s ∈ {+1,−1}.

Here mᵢ is horizontal and Hᵢ⁺ = hᵢ. If present the second
completely blocked basis consists of Hᵢ⁻. In the program
use indices 0,1 for the signs +1,−1.

At each leaf i choose its size rᵢ from three through five
and whether mᵢ is present. If present it forms a basis
with e,dᵢ. For each of the z slots Hᵢˢ choose its status.

* 0 means an extra neighbour of dᵢ.
* 1 means a mate in its own basis at dᵢ. The remaining
  slot of this basis is

      Wᵢˢ = mᵢ − s (1−Aᵢ)/aᵢ e.

* 2 means the two slots Hᵢ⁺,Hᵢ⁻ occur together with dᵢ.
  This requires Aᵢ = 1/2 and is possible at most once.

Fill each remaining free basis of dᵢ with two new rays.
Different leaves have no common blocker besides e. Check
that the count c+a at e is between three and five.

The g extra blockers are precisely those of status 0 and
any extras used on the p nonhorizontal pairs. Try all
possible g by the order formula. To each nonhorizontal
pair assign its own blocker with a label i, choosing

1. the fixed mᵢ if present,
2. a slot Wᵢˢ already present,
3. either mate in a free basis of dᵢ,
4. a new ray perpendicular to dᵢ using the extra budget.

As in 101o §2, option 1 gives another half-height pair.
It also consumes one of the provisional bases without
horizontals. Keep the lower bound of six. In option 3
two blockers from the same free basis cannot have any
contact between their pairs.

For symmetry sort the leaf data. At z = 2 allow the
simultaneous exchange of the two completely blocked
bases, including the corresponding W slots. Order free
bases and their two mates by first use. Keep the least
blocker assignment under remaining leaf symmetries and
permutations of the p pairs induced by automorphisms of
the residual graph. For the latter compare the coloured
keys giving a separate colour to each of these p pairs.

## 3. Known signs and forbidden contacts

Take the h frame right handed by choice of the ambient
orientation. Orient dᵢ as hᵢ × e, normalised. Orient each
nonhorizontal blocker other than e as mᵢ + t e up to positive
scaling. This agrees with H and W above. Let U denote
such blockers other than H,W.

Use the affine sign equations of
[101m §4](101m-four-independent-high-rays.md#4-geometric-information-in-each-record).
Every product assigned a sign is nonzero and the indicated
perpendicularity is forbidden. Write Fᵢ for the sign of
1−2Aᵢ, used only when both completely blocked bases are
present and the two Hᵢ slots are in different leaf bases
or at least one is extra. In those cases Hᵢ⁺ and Hᵢ⁻ are
nonperpendicular, since their common normal is the leaf dᵢ.

* Distinct leaves have negative product. All blockers of
  label i except e have positive product against mᵢ and
  negative against mⱼ for j ≠ i. Against dⱼ, j ≠ i, their
  product is positive for j following i cyclically, negative
  otherwise. This follows by the sign of hᵢ·(hⱼ × e).
* Products against e have sign s for Hᵢˢ and −s for Wᵢˢ.
  Orient nonhorizontal available rays positive against e.
* At label i the two H slots have product of sign Fᵢ
  if unpaired, and the two W slots have sign −Fᵢ.
  The product of Hᵢˢ with Wᵢ of the opposite sign is
  positive.
* For different labels i,j, use the following table for
  signs other than the prescribed perpendicularities.

| Factors | s = t | s ≠ t |
|:---|:---:|:---:|
| Hᵢˢ, Hⱼᵗ | perpendicular | − |
| Hᵢˢ, Wⱼᵗ | − | Fⱼ |
| Wᵢˢ, Wⱼᵗ | + | − |

Indeed mᵢ·mⱼ = −aᵢaⱼ for i ≠ j, so the middle row has
product −aᵢ(Aⱼ+st(1−Aⱼ))/aⱼ. For the last row use
(1−Aᵢ)(1−Aⱼ) > AᵢAⱼ.

For any U slot x = mᵢ+t e and either completely blocked
basis s, its products against Hⱼˢ at j ≠ i have sign

    sign(st−aᵢ).

They cannot vanish since x is distinct from Hᵢˢ. Its sign
against Wᵢˢ if present is the opposite. Use independent
bits for these signs up to the solver's capacity of 32
reserved columns including the F columns and the fixed
column. Retain the nonperpendicularities in any event.
A U slot cannot be perpendicular to Hᵢˢ of its own label
either. It would have to be its mate already assigned in
the leaf basis.

Forbid contacts of e with U, of leaves with available rays,
and of available horizontals with any blocker other than e.
At a nonhorizontal pair of label i forbid contacts with

* all m slots, except its own blocker, by 101p §1,
* all Hᵢ slots since the common normal with dᵢ is the
  given blocker,
* every H slot at a label with status 2 by
  [101r §2](101r-reflected-endpoints.md#2-exactly-when-a-blocked-basis-touches-a-pair),
* every H slot if the pair blocker is W, again by 101r §2.

## 4. Two contacts cannot use the same triangle

Here is a further hand restriction for the larger lists at
z = 2. Call a slot perpendicular to mᵢ a contact at i.

**Claim.** In a level basis of nonhorizontal available rays,
at most one slot is a contact at any of the three labels.

Two slots perpendicular to the same mᵢ would leave that
blocked ray as the third slot. A single slot perpendicular
to two m rays would be e. Suppose then that slots u,v
are contacts at i,j with i ≠ j, and let k be the remaining
label. Use the leaf signs of §3. Orient all three unit slots
u,v,w toward e and write

    u = αe + x dᵢ,        v = βe + y dⱼ,        α,β > 0.

As dᵢ·dⱼ < 0, orthogonality gives x and y the same strict
sign s. Both P(u) and P(v) have sign s. Orthogonality to
u,v gives w negative against dᵢ,dⱼ if s is positive, and
positive against both otherwise. On the other hand
dₖ·u and dₖ·v have sign −s. Expanding e·dₖ = 0 in this
basis gives dₖ·w of sign s. Thus P(w) also has sign s,
contradicting levelness.

Use [blocked_contacts.py](blocked_contacts.py) at z = 2 and
n ≥ 10. Let f count full triangles avoiding horizontals and
pᵢ count pairs with a nonhorizontal blocker of label i.
Exactly

    t = f + z + Σ pᵢ

bases contain no horizontal. Of these, z+pᵢ have a slot
perpendicular to dᵢ. By the quadrant imbalance inequality
of [051l §2](../connectivity/051l-quadrant-switches.md#2-a-local-count-at-every-group),
at least

    Lᵢ = max(0, z+pᵢ+4−t)

of the t bases have a contact at i when mᵢ is present.
If mᵢ is absent the same inequality for an unpaired dᵢ
requires Lᵢ = 0. No blocker on the nonhorizontal bases
can be perpendicular to mᵢ. Also no endpoint of any pair
in those bases is a contact by 101p §1. So the f full
triangles must supply all these contacts. In particular

    Σ Lᵢ ≤ f.

Count first any known contacts, such as endpoints of a
pair on mᵢ occurring also in one of these triangles.
Other pair endpoints cannot contribute. Neither can any
slot occurring in a triangle with an available horizontal,
since each nonhorizontal slot has at most one horizontal
neighbour. For each label, try all inclusion-minimal sets
of still eligible vertices covering the remaining demand,
counting each occurrence in the f triangles. Reject a
repeated vertex across labels or two witnesses in a single
triangle. Eligible slots with just one occurrence in the
same triangle are interchangeable, so use the first.

At a witness u of label i, its products against Hᵢˢ,Wᵢˢ
have respective signs s,−s since u is positive against e.
Its horizontal projection is a nonzero multiple of dᵢ.
Use a further sign bit if available and §3 to mark its
products with all d rays and other m rays.

### A least-height choice

One list needs a further restriction for speed. It has
eleven available rays, three disjoint full triangles and
one disjoint pair, all avoiding horizontals. Each leaf
has three bases including its basis with e. At labels
1,2 each H slot is in its own leaf basis. At label 3
the H slots are together and the pair blocker is one
of the mates from the remaining free basis of d₃.

Then A₃ = 1/2, so the first two overlap signs are positive.
Choose label 1 to have least height by symmetry. The
calculation above requires a contact at 3. In addition
[101zp §2](101zp-two-reflected-slots.md#2-a-forced-contact-with-the-horizontal)
forces a contact at 1 in a triangle having another slot
perpendicular to one of the H₁ rays. Indeed selecting
d₂,d₃, m₁ and both H₁ slots would otherwise preserve two
choices in each of the four remaining bases. Such choices
suffice for an independent transversal by
[027e §1](../zero-arcs/027e-propagating-margins.md#1-four-contexts-with-two-available-rays-apiece-suffice).
By the claim these two contacts use different triangles.
Name them first and second. Permute slots inside them and
exchange the two blocked bases to specify the witnesses
and the sign + of the indicated H₁ ray. Forbid contacts
of both H₁ rays with the pair by 101p.

## 5. Search and replay

Impose all bases and the extras already specified. In
particular each available horizontal is perpendicular to e,
and all extra blockers have their label edge. Use the
contact solver of 101m §5. Its bounds apply since T ≥ 15,
N ≤ 30, and T ≤ 24 from at most five occurrences at each
of four high rays and two at all other rays.

For a node without a transversal, apply
[squared-cosine intervals](../squared_intervals.hpp)
at depth 34 on the current graph before leaving the node
unresolved. This is the only solver change in
[build_blocked.py](build_blocked.py). The intervals start
at zero for the squared cosines of edges and [0,1] otherwise.
Use sums on triangles and the analogous upper bounds on
edges. On paths x,u,v,y use

    (x·y)² = (1−(x·v)²)(1−(u·y)²).

These conditions are necessary also for completions with
further contacts. The interval bisections use both closed
halves, as in
[030](../active-extension/030-seventeen-nonorthogonal.md).

Use Bash, Python 3.10 or later, a C++20 compiler and
assertions enabled from this directory.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/blocked.XXXXXXXX")
python3 -B build_blocked.py "$w"
for z in 1 2
do
    for n in 4 5 6 7 8 9 10 11
    do
        if (( z == 2 && n >= 10 ))
        then
            python3 -B blocked_contacts.py "$n" | "$w/blocked_edges"
        else
            python3 -B blocked_frames.py "$z" "$n" | "$w/blocked_edges"
        fi
    done
done
~~~

Profiles count the graphs at the end of §1. Records count
the graphs sent to the contact solver, rows its branching
nodes. The interval column counts nodes reaching that test.
To replay a subrange of the largest two cases give
`blocked_contacts.py` two more arguments, the one-based
first and last assignment numbers inclusive before imposing
§4. At n = 10 and 11 there are respectively 72,180 and
32,336 such assignments.

| z | n | Profiles | Records | Nodes | Rows | Intervals | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4–7 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 8 | 5 | 2,292 | 148,435 | 110,656 | 0 | 0 |
| 1 | 9 | 24 | 9,729 | 5,051,837 | 3,590,722 | 0 | 0 |
| 1 | 10 | 108 | 23,596 | 63,332,042 | 46,423,713 | 312 | 0 |
| 1 | 11 | 392 | 23,595 | 230,795,949 | 162,592,765 | 96 | 0 |
| 2 | 4–5 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 6 | 1 | 2,530 | 15,940 | 10,459 | 0 | 0 |
| 2 | 7 | 4 | 6,406 | 486,126 | 364,289 | 0 | 0 |
| 2 | 8 | 20 | 35,394 | 19,416,215 | 14,028,734 | 64 | 0 |
| 2 | 9 | 68 | 60,789 | 290,252,692 | 195,250,144 | 2,462 | 0 |
| 2 | 10 | 220 | 67,759 | 341,207,615 | 235,654,179 | 9,206 | 0 |
| 2 | 11 | 639 | 34,284 | 518,182,960 | 383,093,967 | 7,416 | 0 |

Thus no record admits an uncolourable completion passing
the necessary tests. This excludes the completely blocked
basis forced by rank loss.
