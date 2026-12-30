The interval test
=================

Is there a position in space for a graph?  Give the squared cosine of every pair an interval and shrink the intervals with exact equations until one is empty.
[Round 38](../../notebook/38-all-angles-at-once.md) explains it.

![Which test excludes which graphs](../../writeup/img/which-test.svg)

`python3 interval.py FILE.g6 ..` (needs numpy) prints how many graphs each test excludes.  Floating point; no certificates.

`python3 one-split.py FILE.g6 ..` tries one case distinction without any bound from colourings, and counts graphs that break rule 2.  About half a minute for all files together.

| file | what |
|---|---|
| `eleven.g6` | 232 graphs with 11 bases on 29 rays, from the searches of rounds 30 to 36 |
| `built.g6` | 19 graphs with 10 to 16 bases, made to survive another test |
| `one-ray-one-base.g6` | 11 bases on 29 rays; no single ray and base gives a contradiction (least sum 1.049); also in `built.g6` |
| `cap-passes.g6` | 200 graphs on 26 and 27 rays that the cap rule does not exclude |
| `order28-linear.g6` | the 43 candidates of order 28 that satisfy all linear equations with the bound 1/9 |
| `angle-passes.g6` | 49 graphs with 17 and 18 bases on 29 and 30 rays, made to pass the interval test; excluded by [`../ring-of-five/`](../ring-of-five/README.md) |
| `real.g6` | 50 real systems, which no test may exclude (the program does not check again that those above 60 rays have no colouring) |
| `lean-certificates.py` | writes the certificates of three halves as a Lean file (`../../lean-structure/Interval/Crit.lean`) |
| `linear-solution.json` | exact solution of the linear equations for a graph with 11 bases on 27 rays |
