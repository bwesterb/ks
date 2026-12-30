Certificate: 31 extra right angles
==================================

Three loose bases and four bow-ties need at least 31 extra right angles ([round 37](../../notebook/37-squeezing.md)).  By an agent.

![The most blame possible against the number of extra right angles](../../writeup/img/extra-31.svg)

`./run.sh 8` unpacks the certificate, recomputes every bound (about one CPU-hour) and does the final sum in fractions.

| file | what |
|------|------|
| `cert30.tar.gz` | per interval of the angle s between the bases: boxes for the neighbours of the common ray, and how to charge each cell |
| `check.cpp` | recomputes the bound of each box |
| `final.py` | checks that the boxes cover all positions, and adds up |

Why it is valid.

 1. A further neighbour never makes the set of failures smaller.  So a bound for a type holds for all smaller types.
 2. Give every direction p a label: the constant, the common ray c, or one outer ray per base.  If one of the two bases fails at p, then the ray of
    its label has a neighbour nearer to p.  So the share of failures is at most the constant part plus, for each ray, the part of
    its cells where it has a nearer neighbour.  On the right each ray stands alone, so each may be put at its worst.
 3. The labels may be chosen in any way.  A bad choice makes the bound weak, not wrong.
 4. The angles are cut in boxes.  A cell counts as failing if some point of it can fail for some position in the box:
    the test allows for the radius of the cell and the turn of the bases.
 5. By symmetry s from 0 to 45 degrees is enough.

Not a formal proof: the geometry is in floating point with margins of 10⁻⁹, far above the rounding errors.  It also uses the take-over theorem (in Lean,
`lean-structure/TakeOver`) and the table in [`../few-bases/`](../few-bases/greedy-table-safe.json).
