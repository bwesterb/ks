Take-over in the search
=======================

A test for the solver of [order 28](../order28-run/README.md): the right angles that are still possible must leave the bases enough blame
(take-over theorem, [round 35](../../notebook/35-taking-over.md)).  Results: [round 37](../../notebook/37-squeezing.md).

![Time with the test against the time in the run of order 28](../../writeup/img/take-times.svg)

| file | what |
|------|------|
| `greedy.h` | the test: `init` for a structure, `sum(av)` for the largest total blame if `av` holds the neighbours still possible |
| `bow-ties.txt` | three certified bounds for bow-ties ([`../bow-ties/`](../bow-ties/README.md)) |
| `candidates.py` | which candidates on 25 to 28 rays the test rejects (39, all known not to be embeddable) |

In the solver: call `sum` after each completed propagation.  If it is below 0.9999, one of the excluded right angles is needed: that is a clause.  It is
made shorter by allowing excluded pairs again, the latest first, as long as the sum stays below.

Environment: `TAKE=1` switches take-over on (without it the older, weaker test), `BOW=bow-ties.txt` the bounds for bow-ties.
Useful for 11 bases only.
