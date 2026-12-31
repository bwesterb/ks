# Four stars across two orthogonal pairs force Conway–Kochen

In real dimension three take two distinct orthonormal bases
sharing H,

    {H,X,Y},    {H,C,D}.

Take three further bases through X and three through Y,
two further through C and two through D. All bases are
distinct. Call these ten further bases wings, each with
two new rays called leaves. The 25 rays are necessarily
distinct since any two centres in H⊥ have common normal H.

Count K, the number of perpendicular pairs between leaves
on the X,Y side and leaves on the C,D side. Equivalently
count the contacting pairs among the 6 × 4 pairs of wings
across the sides. Extra geometric bases are allowed.

**Theorem.** K ≤ 16. At equality the 25 positions are
unique up to orthogonal maps. These assertions are by hand.
Moreover, in a KS family through order 31, **K ≥ 13 forces
the full Conway–Kochen 31**, and necessarily K = 16.
The second assertion uses a computer check on 47 graphs.

In particular through order 30, if H has two such bases
with opposite multiplicities at least 4,4 and 3,3, every
choice of ten wings as above has at most twelve contacts
across the sides. No assumption of criticality is needed.
One can count in the full geometric graph of an uncolourable
partial specification.

This gives a different test from
[056bp42](056bp42-thirty-one-forces-conway-kochen.md).
Indeed the twelve old bases here have at most 24 contacts
on any nine. To check this take a,b,c,d wings on X,Y,C,D
respectively and let h,j be the indicators of taking
the first and second central bases. Use P of
[056bp46 §2](056bp46-acyclic-contact-colouring.md).
The bound is the maximum of

    ab + cd + h(c+d) + j(a+b) + P(a,c) + P(a,d) + P(b,c) + P(b,d)

for the six nonnegative integers of sum nine bounded
respectively by 3,3,2,2,1,1. Direct substitution gives 24.

## 1. Hand proof of the sharp geometry

Use unit vectors

    H = (0,0,1),    X = (1,0,0),    Y = (0,1,0),
    C = (c,d,0),    D = (−d,c,0),    c,d > 0, c²+d² = 1.

Use [056bp46 §2](056bp46-acyclic-contact-colouring.md).
In each wing with centre W let U = H × W. The two leaves
in order are

    U + t H,     U − H/t,    t > 0.

Write z = log t, λ = −log c and μ = −log d. A contact
between two wings in each specified block occurs exactly
under the indicated condition.

| Block | Condition |
|---|---|
| X,C | absolute difference of z values is λ |
| X,D | absolute sum of z values is μ |
| Y,C | absolute difference of z values is μ |
| Y,D | absolute difference of z values is λ |

For X,D the orientation of U at D must be reversed to get
a positive horizontal dot product, replacing t by 1/t.

Each three-by-two block has at most four edges by 056bp46.
At four it is one alternating path with the three on the
larger side at the even positions. Their log values,
in increasing order, are equally spaced at twice the
step size. The smaller side fills the two midpoints,
after the possible sign reversal.

If K ≥ 15, at least three blocks have four edges. One
triple of wings thus has two spacing requirements, so
λ = μ and c = d = 1/√2. Divide logs by λ. Both triples
are translates of (−2,0,2), both pairs translates of
(−1,1). At K = 16 three of the blocks equate their two
translation parameters, while the fourth X,D makes them
opposite. All are zero.

The slopes at X and Y are therefore 1/2,1,2. Those at C
and D are 1/√2,√2. Substitution gives precisely positions
0 through 22 and 29,30 of
[Conway–Kochen](../../experiments/local-minimality/ck31.txt)
using indices from zero, with H,X,Y,C,D at 0,15,3,20,10.
This also exhibits equality. At K = 15 one may label the
deficient block X,D. The four offsets are then equal and
the last block needs an offset difference of two in absolute
value after reversing one offset. Thus they all equal 1 or
all equal −1, equivalent by reflection in H⊥.

## 2. Enumerating signed contacts

[The checker](crossed_stars.py) orders each of the four
lists of log values strictly increasingly. In X,D use
the reversed order with negated D values. For each block
record zero for no contact and ±1 for the signed difference
of the second value minus the first, divided by its step.
Keep at most four contacts and compare any two differences
whose order follows immediately from those in the lists.
For 0,1,2,3,4 contacts there remain 1,12,24,12,1 possibilities.

Take four such blocks. Every signed contact has equation

    s zⱼ − zᵢ = a λ + b μ,

where s is negative in X,D only, and exactly one of a,b
is nonzero, equal to 1 or −1. In each component of the
ten wings write each log as a signed root variable plus
an integer combination of λ,μ, using tree edges. The
remaining equations give either twice the root or a
homogeneous equation in λ,μ. Also compare any two values
obtained for twice the same root.

For K ≥ 13 a nonzero homogeneous equation always remains.
Require all of them to give the same positive ratio
λ/μ = A/B in lowest terms. Write λ = A L, μ = B L. Check
the required strict orders and absence of other contacts
whenever the root variables cancel. No choice of a
remaining real root variable is made here.

These records specify the entire old perpendicularity
graph on 25 vertices. Indeed in a contacting pair the
first wing uses its first leaf just if a+b = 1, the
second wing its second leaf just if s(a+b) = 1. Across
wings at X and Y, or C and D, there are no perpendicular
leaves since the vertical components are nonzero and the
horizontal components orthogonal. No leaf sees another
centre or H. Deduplicate as unlabelled graphs.

## 3. Extending the 25 positions

The old graphs are colourable, checked when forming the
old colouring lists. Minimise the number of further rays
of an uncolourable extension keeping all 25 old rays.
Every new vertex lies on a triangle and has degree at
least three, as in 056bp42 §2. There are one to six new
vertices. Use the same marked graph and support searches
as in 056bp42 §§3–4. A support of a new vertex is its
set of old neighbours.

Use [repeated_nine.py](repeated_nine.py) and the exact
field tests of [056bp41 §§3–4](056bp41-repeated-nine.md)
to reconstruct the old positions. Forty graphs have
fixed positions up to field embeddings and orthogonal
transformations. Six graphs have a 23-vertex closure
with just a free pair at a fixed centre. In the first
case use the fixed support test of 056bp42, in the second
its moving test.

One graph at K = 13 has a free parameter affecting all ten
wings. Retain all signed records giving this graph. For
each record the computation in §2 gives A = B = 1, so
L = log √2, and all log values are of the form

    zᵢ = sᵢ w + uᵢ L/2,     sᵢ = ±1.

Here w is free, while uᵢ is divisible by four at X,Y and
is two modulo four at C,D. Put r = exp(2w). Multiply
vertical coordinates by √r and use the metric diag(r,r,1).
At C,D multiply the whole leaf vectors also by √2.
All old rays now have representatives

    (x,y,a+b r)      with rational x,y,a,b.

The central H can be represented by (0,0,1) throughout.
Use all r > 0, even ignoring the sorted orders in §2.

A new ray with at least two old neighbours is the common
normal of some old pair i,j having no old common neighbour.
A third old ray also belongs to this support precisely if
its determinant with i,j vanishes. The determinant is
linear in r. Take the support of all identities and also
the enlarged supports at the finitely many positive roots.
At a root require that old positions remain distinct and
have exactly the old graph. Map these lists to a common
labelling by verified isomorphisms and take the union.

This gives 109 possible two-member and 18 three-member
supports. In this case feed the moving test an empty
fixed core, identity symmetry only and **no** geometric
restrictions on adjacency between these new vertices.
Thus even mixing supports coming from different values
of r is allowed. The old graph, square exclusion and
colouring tests still apply. The test on the full graph
uses the usual [squared-cosine intervals](../squared_intervals.hpp).

## 4. Replay

From this directory with assertions enabled, use GNU C++20.

    g++ -std=c++20 -O3 -march=native repeated_shapes.cpp -o /tmp/st-shapes
    g++ -std=c++20 -O3 -march=native -DKS_DENSE_NINE -DKS_REPORT outside_supports.cpp -o /tmp/st-fixed
    g++ -std=c++20 -O3 -march=native -DKS_DENSE_NINE -DKS_REPORT -DKS_MOVING outside_supports.cpp -o /tmp/st-moving
    python3 -B crossed_stars.py /tmp/st-shapes /tmp/st-fixed /tmp/st-moving

KS_REPORT leaves the final unresolved-graph check to
the Python driver. It checks the number of records and
reconstructs the complete graph in every such case.
Columns in the output after graph number and mode are
the same as in 056bp42 §5. A replay took about 11 CPU
seconds after compilation.

| K | Signed records | Old graphs | Marked outside graphs | Terminal assignments | Survivors |
|---:|---:|---:|---:|---:|---:|
| 16 | 1 | 1 | 1,183 | 2 | 2 |
| 15 | 8 | 1 | 1,197 | 0 | 0 |
| 14 | 60 | 9 | 11,307 | 0 | 0 |
| 13 | 368 | 36 | 44,002 | 12,699 | 0 |

At 13, all 12,699 terminals are in the variable case and
fail the first interval test. Both survivors at 16 have
six new rays and the full orthogonality graph of
Conway–Kochen 31. This determines all positions by
[049q](../fields/049q-nineteen-fixed-vertices.md).
Thus all six additional rays were required and the
original family is precisely this one.
