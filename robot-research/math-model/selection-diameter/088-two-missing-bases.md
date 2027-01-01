# Diameter of an independent selection with two bases missing

Let S be a finite set of pairwise nonorthogonal real rays in
dimension three. Require one ray from each of a list of orthogonal
bases and forbid choosing perpendicular rays. Suppose S already
meets all but at most two of the bases. Write overlap for the
absolute dot product of unit representatives, and put

    27μ³ + 63μ² + μ − 27 = 0,       μ = 0.5795929846… ,

taking the positive root.

**Theorem, hand proof.** If the selection S cannot be extended,
there are at most four rays in S witnessing this. In particular
the following bounds hold.

* For one missed basis some pair in S has overlap at most 1/2.
* For two missed bases some pair has overlap at most μ.
  If every pair has overlap at least μ, three rays in S
  have all their overlaps equal to μ. One of them blocks
  a choice in each basis.
* If only two rays suffice as witnesses, their overlap is
  at most 1/3.

All three bounds are sharp for extension. In an uncolourable
system the non-extension hypothesis is automatic. For two
missed bases this gives an angular diameter of at least
acos μ, about 54.58°. There is no assumption of criticality,
coverage by bases, or a particular number of rays.

## 1. Extracting the obstruction

A slot is available when it has no perpendicular in S. If
an entire basis is blocked, take one blocker from S per slot.
The three blockers are distinct since any ray perpendicular
to two slots would be the third slot and meet the basis.

In coordinates of that basis the blockers have the form

    (0,a,b),       (c,0,d),       (e,f,0).

The product of the three overlaps is |ab cd ef| ≤ 1/8
by the unit lengths. This proves the first bound. Equality
is attained with all displayed letters equal to 1/√2.

Otherwise two bases must remain. Every available ray in one
must be perpendicular to every available ray in the other,
since a compatible pair would complete the selection. This
includes the possibility that the same ray would meet both.
Two available slots in one basis are impossible. A ray of
the other perpendicular to both would coincide with the
third, making that slot available too, a contradiction.

Thus there are two single available rays x,y with x ⟂ y.
Name the bases and blockers

    (x,u,v),          (y,w,z),
    p ⟂ u,     q ⟂ v,     s ⟂ w,     t ⟂ z,      p,q,s,t ∈ S.

We have p ≠ q and s ≠ t. The two-basis case with only two
distinct blockers is the last assertion of
[049zl](../fields/049zl-repeated-supports.md), including
attainment. With four distinct blockers
[057zzq](../large-stars/057zzq-four-angles.md)
gives an overlap strictly below μ.

## 2. Equality for three blockers

Suppose there is a repetition, say p = s, and all overlaps
are at least μ. Orient the blockers to have all dot products
positive. This is possible since the Gram determinant of
three unit vectors with negative triple product would be
at most 1−3μ²−2μ³ < 0.

Use the positive semidefinite matrix Q of 057zzq §1.
Its proof also applies to a repeated blocker. Put

    λ = √((3μ+1)/(12μ)),       r = 3(2λ−1).

The diagonal of Q is one. Within a pair its entries are the
dot products multiplied by −(1−2λ²), across the pairs by −λ.
Both multipliers are strictly negative. At the comparison
values p·s = 1 and all other dot products μ the vector
(1,r,1,r) lies in its kernel, by 057zzq §3. Every increase
in any of the five remaining entries of the Gram matrix
would give a negative value on this vector. Thus all five
dot products equal μ.

Conversely, 057zzq §4 before the perturbation gives just
this example. Use the three blockers p,q,t as S and the
two indicated bases. Neither x nor y is perpendicular to
any blocker, and they are perpendicular to each other.
This proves sharpness. Since the three blockers are linearly
independent, 049zl also gives uniqueness of the two forced
directions for this assignment of blockers. Indeed in (1)
there equality holds by substitution of A = B = C = μ
and the cubic.

## 3. A field obstruction at equality

Suppose the blockers in §2 have projective coordinates in a
number field K contained in the reals. Their squared overlap
μ² is in K. The equation

    μ = (27−63μ²)/(27μ²+1)

puts the whole cubic field F = ℚ(μ) in K. The defining
polynomial is irreducible modulo 5 and has a root below −2.
Under the corresponding embedding of F, μ² goes above 4.
That embedding cannot extend to a real embedding of K, since
a squared overlap of real nonzero vectors is at most one.

Consequently K cannot be totally real, and [K:F] is even.
Indeed an odd degree extension has a real embedding over
every real embedding of its base, by complex conjugation
on the extensions. In particular 6 divides [K:ℚ].

This is sharp even with the two bases included. By
8λ³ = 1/μ²−1 and the formula for λ² we have λ ∈ F.
The coordinates in 057zzq §4 after dropping scalar factors
lie in F(L) with L = √(2λ−1), hence the degree is exactly
six. Changing the sign of L acts by a reflection in the
third coordinate on the rays, so **all squared overlaps**
of the nine rays lie in F itself.

For example, if the system has rational projective coordinates
or coordinates in a totally real field, the two-miss result
for any nonextendible S in it is strict. This field statement
only concerns equality.

## 4. A matching test on twelve bases

Suppose a real KS system on 29 covered rays has twelve
geometric bases. A shared ray occurs twice by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
Join the two bases by an edge. Any matching in this graph
gives an independent set of rays. Two of its rays cannot
occur in one basis by the matching property and cannot
be perpendicular outside a basis by
[066j](../flat-cycles/066j-no-ordinary-extra.md).

A perfect matching is therefore impossible, ruling out
[flat12 line 45](../flat-data/flat12.txt#L45) immediately
given 066j. **Every** matching of size five must contain
a pair with overlap at most μ. For each of these matchings
one can also test the two unmatched bases as in §1. Every
shared slot in them is blocked, either because it is a mate
of a selected ray at its other basis, or else the matching
could be enlarged. Each blocked private slot requires an
extra perpendicularity to a selected ray.

The sharpness examples above are local obstructions with a
prescribed partial selection. [099b](../local-forcing/099b-sharp-angles-in-critical-systems.md)
shows both diameters can also be attained in ray-critical KS
systems when the order is unrestricted.
