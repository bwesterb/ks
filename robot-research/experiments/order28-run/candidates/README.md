Testing the candidates
======================

The run prints graphs that cannot be coloured.  Each has to be shown not
embeddable.  There are tens of thousands, but they look alike: one part of
the run gave more than six thousand by itself.

The method is that of [the paper](../../../../paper/main.tex): a graph that contains
a graph that is not embeddable is not embeddable itself.  Arends used it
too (2009, figure 4.5).

```mermaid
flowchart TD
  C[new candidate] --> K{contains a known core?}
  K -- yes --> X[not embeddable]
  K -- no --> S{refuted by the sign test?}
  S -- yes --> R["remove rays and pairs while the test still refutes it"]
  R --> N[a new core] --> K
  S -- no --> Q{refuted by the sine relations?}
  Q -- yes --> X
  Q -- no --> O[open: look at it by hand]
```

A *core* is what is left when nothing more can be removed that way, or when
the time for it is up.  So a core need not be minimal.

 * `test.py`: the scheme above, for every candidate without a verdict.
   When only few are left, or they have little in common, it tests them
   one by one instead of looking for cores.
 * `auto.sh`: does so every five minutes during the run.
 * `core.py`, `contain.cpp`: make a core; look for the cores in a graph.
 * `real.g6`: graphs of real directions.  If a core occurs in one of them,
   the program stops.

The paths are those of the machine of the run, and the sign test and the
sine relations are elsewhere in [the notes](../../../README.md), so this
does not run as it is.
