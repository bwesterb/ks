# A density restriction at high base counts

**Theorem.** Take distinct real rays in dimension three covered
by T listed orthogonal triples. Each ray occurs in one or two
listed triples. Require one selected ray per listed base and
forbid selecting any two perpendicular rays. Write n for the
number of rays. A loose base contains three rays appearing
just once. For an uncolourable list we have

* **At most three loose bases** if n ≤ 30 and T ≥ 15.
* **At most two loose bases** if n ≤ 29 and T ≥ 16.

Together with [046d](046d-four-loose-bases.md) the first assertion
holds from T = 14 when n ≤ 29. Only the case n = 30, T = 15 with
four loose bases needs a new finite covering check. The rest
follows from density bounds on small subsets of bases.

## 1. Removing one base

Use the graph G on the bases with shared rays as edges. It has
3T−n edges. For any v vertices the induced graph satisfies the
following upper bounds.

| v | 9 | 10 | 11 | 12 | 13 |
|---:|---:|---:|---:|---:|---:|
| Edges at most | 11 | 13 | 15 | 16 | 18 |

These bounds use only the incidence geometry. They do not require
uncolourability or a bound on n. On taking any subset of bases,
rays appearing once in the subset are called private there.

The first entry is §3 of
[046b](../winner-backup/046b-sinks-and-candidates.md). On ten
vertices, 14 edges leave a vertex of degree at most two and 15
edges give a cubic graph. In either case removing a minimum
degree vertex contradicts the first entry. On eleven vertices,
16 edges require a vertex of degree at most two, giving the same
contradiction on ten vertices.

### The equality case on eleven vertices

With 15 edges on eleven vertices, the minimum degree must be two.
Remove a degree-two base. The other ten induce 13 edges. By §§1–2
of 046d the only possible pattern has 17 rays including four
private rays a,b,c,d, with a single real parameter

    1 < u < (1+√5)/2.

This application uses only the ten bases. The four loose bases
in 046d were absent from the analysis of the ten.

To put back the deleted base, it must use two perpendicular private
rays of the ten. Only c,d can be perpendicular, and then only at

    P = u³−u−1 = 0.

The remaining ray e of this base is the normal to c,d. Thus all
equality cases on eleven vertices have the ten bases of 046d
together with **{c,d,e}**, at the unique root of P in the interval.
The remaining private rays a,b,e are pairwise nonperpendicular.

For the last statement, apply the normal operation of 046d to
c,d. The polynomial for the inner product of e with any of the
other fifteen old rays has gcd one with P. The checker verifies
this for all fifteen. The pair a,b was already checked in 046d.
In particular the eleven bases have no other perpendicular pairs
on their 18 rays.

### Twelve and thirteen vertices

On twelve vertices, either 17 or 18 edges would give fifteen
edges on eleven vertices after deleting a minimum degree vertex.
The deleted base must use at least two of the remaining private
rays a,b,e, which is impossible. On thirteen vertices, 19 edges
would give 17 on twelve by deleting a degree-two vertex. This
proves the table.

## 2. Four loose bases next to the equality case

Suppose n = 30 and T = 15 with four loose bases. The eleven other
bases induce 15 edges. We have just shown that their geometry is
fixed up to isometry. The check of §§3–5 of 046d applies directly
to these eighteen active rays. In particular it still suffices to
consider at most seven active rays perpendicular to slots in any
one loose base. There are just three private active rays, so k
such contacts use at least 2k−3 of the eleven active bases.

The checker adds e by taking the normal to c,d, requires its new
base and uses only the exceptional polynomial P. Run
`python3 -B verify.py --extended` here. The original 046d command
still checks the previous two cases.

| Active selections | Contact rows | Quadruples after first test | After split test | Normal completions | Survivors |
|---:|---:|---:|---:|---:|---:|
| 12 | 1127 | 173,565,712 | 25,295,386 | 1062 | 0 |

In every output of the loose covering test, taking forced cross
products requires a polynomial equation coprime to P. This rules
out the four loose bases in an uncolourable list at these parameters.

## 3. Consequences

If at least l bases are loose, the other T−l induce all 3T−n edges,
giving

    2(3T−n) ≤ 3(T−l),     so     3T ≤ 2n−3l.

For n ≤ 30, T ≥ 15 and l = 4 this leaves only T = 15 or 16. At
16 there are at least 18 edges on twelve vertices, excluded by
the table. At 15 there must be exactly fifteen on eleven vertices,
hence n = 30. Section 2 excludes this case. At T = 14 and n ≤ 28
there would be at least fourteen edges on ten vertices, so 046d
extends to all n ≤ 29.

For n ≤ 29, T ≥ 16 and l = 3, only T = 16 remains. It requires
at least 19 edges on thirteen vertices, again impossible.
