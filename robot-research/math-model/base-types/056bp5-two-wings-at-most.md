# A forced one at ten geometric bases occurs at most twice

**Theorem, computer-assisted.** Use ten geometric bases of
distinct real rays in dimension three, with every perpendicular
pair imposed. If u is forced to one, then u belongs to at
most two bases.

Among other consequences, **forcing a threefold to one
requires at least eleven geometric bases**. Any nine listed
bases allow a prescribed zero by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
For ten, [056bp](056bp-four-wings.md) already excludes
multiplicity at least four, even for listed bases. The
geometric hypothesis here is used for multiplicity three.

## 1. Completing the seven-row calculation

Suppose u belongs to exactly three bases, called wings.
The other seven bases are rows. An anchor joins a mate of u
in a wing to a perpendicular slot in a row. At u zero try
selecting a mate in each wing and a slot in each row, avoiding
simultaneous selections on contacts between disjoint original
bases. The formal problem is impossible by
[056bp2](056bp2-central-row.md), even with repeated slots
allowed separate choices.

Thin the contacts to an inclusion-minimal set still
preventing success. By [056bp4](056bp4-seven-rows.md)
the number A of retained anchors lies between twelve
and fourteen. Complete the same calculation with these
values. All arguments of 056bp4 §§1–5 apply unchanged.
In particular that proof uses the contact bounds in
[056bp3](056bp3-three-wing-budgets.md) for all A and
makes no assumption on multiplicity beyond the three wings.

Run the [program](three_wing_slots.cpp) with assertions
enabled, using the [sign tests](three_wing_signs.hpp).
The counters are as in 056bp4 §5.

    g++ -std=c++17 -O3 -march=native three_wing_slots.cpp -o /tmp/wings3
    /tmp/wings3 12 14

| A | Multisets | Representatives | Searches | Nodes | Interval tests | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 10,985,053 | 2,927 | 2,898 | 213,265,471 | 0 | 0 |
| 13 | 9,600,792 | 9,039 | 8,711 | 147,935,206 | 0 | 0 |
| 14 | 5,684,364 | 19,671 | 16,081 | 77,542,949 | 14 | 0 |

These runs took about 29 minutes in total on one core.
All three remaining cases are excluded.

## 2. At twelve bases

Consider a ray-critical KS family of distinct real rays with
exactly twelve geometric bases. Use the predecessor rule of
[056bh §1](056bh-cubic-arrows.md). A ray in three or more
bases has **at most one predecessor basis**, even counting
indirect predecessors.

Indeed two predecessors leave ten geometric bases forcing
that ray to one. Neither removed basis can contain the ray
by 056bh §1. A direct predecessor has the ray as the sole
extra neighbour of its source. For an indirect predecessor
use the square argument there. The multiplicity stays at
least three, contradicting the theorem.

More generally for T ≥ 11 bases in such a family, if T−10
predecessor bases are removed and their target belongs to
at least three bases originally, at least one of the removed
bases contains the target. In particular at most T−11 bases
can point directly to such a target.
