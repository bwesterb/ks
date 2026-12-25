Twelfth round (23 December): order 28, timing the sparse structures
===================================================================

[index](../IDEAS.md) | [previous](11-solver-review.md)

The conclusion is in [cost.md](../writeup/cost.md).

**Changed since:**

 * 1310 instead of 940 hours for 13 bases, so at least 2400 in all; see
   [round 14](14-hubs-and-covers.md).

New solver (`../experiments/bulk-solver/`), 22 threads, 2.5 hours.  The
structures of order 28 with 11, 12 and 13 bases are listed in seconds:
46, 1007 and 27,473.  Run: all with 11 bases, limit 1 h; 80 random ones
with 12 and 80 with 13, limit 30 min.

| bases | run | finished | hit the limit | CPU-hours for all, lower bound |
|-------|-----|----------|---------------|-------------------------------|
| 11 | 46 | 17 | 29 | 32 |
| 12 | 80 | 58 | 22 | 180 (138 to 234) |
| 13 | 80 | 77 | 3 | 940 (370 to 1590) |

![CPU time of each timed structure of order 28 with 11, 12 and 13 bases, and which ones hit the limit](../writeup/img/order-28-times.svg)

 * A structure that hit the limit counts for the limit only, so these are
   lower bounds; the ranges are 95% bootstrap for the sampling alone.
 * With 13 bases the median is under 2 s; the mean comes from a few
   structures over half an hour.
 * With the 850 h projected for the rest: about 2000 CPU-hours at least
   (the 850 may include some structures with 13 bases).  A guess of one
   to two weeks on this machine.
 * 159 candidates, all refuted by the sign test.
 * The projections for orders 29 and 30 leave out the sparse structures
   and are too low.

Not pursued: too long for this machine.  Before a full run the new solver
should be made resumable, and the slow structures run without a limit.
Lists, logs and times: ~/ks-results/order28/timing.
