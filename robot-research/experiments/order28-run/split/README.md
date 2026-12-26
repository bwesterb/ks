Slow parts, taken apart
=======================

A part that goes over the time limit often hangs on one structure.  Then
there is nothing left to divide in the ordinary way, so the structure
itself is split.  Take a ray v that lies in one base.  Go through its
possible partners w1, w2, ... outside that base:

```mermaid
flowchart TD
  S[one structure] --> A["v is orthogonal to w1"]
  S --> B["not to w1, but to w2"]
  S --> C["not to w1 or w2, but to w3"]
  S --> D["to none of them"]
  B --> E["still too slow: the same again with another ray"]
```

These cases cover everything, whatever the list of partners is, so
nothing rests on the list being right.  The formula of a structure,
clauses against symmetry included, is fixed before the first choice.
Adding "this pair is orthogonal" or "it is not" therefore loses nothing.

 * `cube.patch`: the change to `../solver` (`patch -p1` in a copy): the
   environment variable `CUBE="+3-14,-3-15"` adds such conditions.  The
   run itself uses the unchanged solver.
 * `split.py`: decides one structure; cases that take too long are split
   again.  Its log is enough to go on after a stop.
 * `hard.py`: watches the run, lists the structures of every part over the
   limit and gives them to `split.py`.  It expects to live next to the
   directory `run`, with the patched solver as `kb.cube`.
 * `opt`, `opt14`: options for at most 13 bases and for more; put the
   path of the library in the place of `LIBRARY`.
 * `compare.py`: do two runs give the same minimal candidates?

Tests, on a busy machine:

| structure | in one go | split |
|---|---|---|
| of four candidates | 0, 2, 4, 3 candidates | the same graphs |
| 10 bases | 180 s | 105 s on 4 cores, 224 s of CPU time |
| 11 bases | 1,105 s | 491 s on 5 cores, 1,674 s of CPU time |

So splitting costs a quarter to a half more CPU time.  It saves waiting for
one core at the end, keeps the memory small, and a stop loses little.

Not written yet: the final check of the run (`../runner/final.py`) does not
know about parts that were taken apart.
