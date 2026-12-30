# Small obstructions in a plane cannot force a one nearby

Use the full perpendicularities and bases of distinct real rays in
dimension three. A system forces one if some specified ray cannot
receive zero. The extension tests below also exclude a system with
no colouring at all.

**Verified extension theorem.** Each of the following systems
continues to permit zero at every specified ray, including new rays,
after adjoining at most five arbitrary real rays.

* The unique 20-ray system with an irredundant three-ray requirement
  in a plane, from [053](../plane-types/053-coplanar-clauses.md).
* The unique 21-ray system with an irredundant five-ray requirement
  in a plane, from [053b](../plane-types/053b-five-coplanar-rays.md).

The second case covers systems of order up to 26.

**Conditional consequence.** Assume the two-terminal uniqueness
test of [051f](051f-two-zero-equality.md) succeeds. In a system
forcing a one on at most 25 rays, no subsystem of at most 21 rays
can force a zero. In particular every neighbour of a forced one
requires at least 22 rays to force its zero. For order at most 24
there is a version allowing an arbitrary plane, with its normal
possibly absent. On every subsystem of at most 20 rays all the rays
of that subsystem in the given plane can simultaneously receive zero.

## Proof of the consequence

Suppose v is forced to zero in a subsystem of size at most 21.
On deleting v it must be impossible to give all its neighbours
zero together, since otherwise we can restore v at one. Take an
inclusion-minimal set of neighbours with this property. They lie
in a plane and constitute an irredundant requirement in the sense
of 053. Its size must be two, three or four.

* Two requires exactly twenty rays after deletion. Under 051f
  these form the explicit example of
  [051c](051c-sharp-two-zeros.md). Apply
  [051h](051h-five-more-rays.md).
* Three again requires twenty rays after deletion, now the first
  example of the extension theorem. Apply that theorem.
* Four necessarily uses the nineteen-ray example from 053 §2
  as a subsystem, with the marked four as its horizontal rays.
  Indeed there are at most sixteen active rays and a minimal
  contradiction on sixteen would need five horizontal labels.
  Restoring v gives the twenty-ray system of
  [051e](051e-integer-forced-zero.md). Apply 051h again.

Thus in each case every specified zero on the full system of at most
25 rays is possible, a contradiction. Only the two-ray case needs
051f. For the arbitrary plane claim, adjoin its normal v to the full
system if absent. This preserves the impossibility of giving the
specified ray zero. A plane obstruction in any twenty-ray subsystem
would force v zero in that subsystem together with v, now excluded.

## Exact extension check

Use the reduction of 051h §§1–3. The only required input about
the starting set, apart from its coordinates, is the list of
colouring properties in 051h §1. In both examples here **every**
pair of rays can jointly receive zero. Therefore the special
two-event test of 051h §1 is vacuous. After one addition by a
common perpendicular this pair property still holds, and after
two such additions a ray has at most one partner that cannot
receive zero together with it. These are stronger than the bounds
needed in 051h. The finite construction and tests on the last
one or two rays are unchanged. They use the actual starting
size throughout.

Run `python3 -B quadratic_additions.py` from this folder, with
assertions enabled. The [checker](quadratic_additions.py)
reconstructs the two systems from the frames of 053 and 053b
and checks their full orthogonality graphs, including the
auxiliary pole before removing it. In a diagonal metric D it
takes the ordinary cross product of Dx and Dy to obtain the
common perpendicular of x and y. Coordinates in ℚ(√d) are
represented by integer coefficient pairs up to scale. Multiply
the three coordinates by the conjugate of the first nonzero
entry, divide out the gcd and choose the sign making that
entry positive. This gives a unique key for each projective ray.

| Additions | Three terminals, constructed groups | Colour tests | Five terminals, constructed groups | Colour tests |
|---:|---:|---:|---:|---:|
| 1 | 1 | 5 | 1 | 1 |
| 2 | 66 | 133 | 95 | 192 |
| 3 | 2,914 | 1,010 | 5,764 | 1,525 |
| 4 | 112,056 | 7,388 | 292,961 | 10,993 |
| 5 | 112,056 | 100,602 | 292,961 | 156,625 |

As in 051h, groups count the choices before computing the last ray
or the last two rays. Among the two-addition groups just 3 and 5
respectively have any pair that cannot both receive zero.
