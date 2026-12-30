The ring-of-five test
=====================

Three linear rules for squared cosines; if no numbers satisfy them, the graph is not embeddable.  [Round 39](../../notebook/39-rings-of-five.md) explains it.

![A ring of five right angles; the five other pairs have squared cosines that add up to at most 2](../../writeup/img/ring-sum.svg)

`python3 check.py` checks the certificates for all candidates on 25, 26 and 27 rays, in whole numbers and without other packages.  A few seconds.

`python3 certify.py FILE.g6 .. [-o OUT.jsonl.gz]` runs the test and writes certificates (needs numpy and scipy).
Graphs to try: `../interval-test/*.g6`, about a minute.  For the candidates on 28 rays the result is 71 MB: check it with
`python3 check.py OUT.jsonl.gz ../../data/order28/candidates.g6.gz`.

| file | what |
|---|---|
| `order25.jsonl.gz`, `order26.jsonl.gz`, `order27.jsonl.gz` | one line per candidate: the graph and its certificate, a list of [rule, rays, multiplier] |
| `counterexample.g6`, `counterexample.txt` | a graph with 29 rays and 11 bases without a colouring that satisfies the three rules, with the solution in 0, ½, 1 |
| `no-three-colours.g6` | a graph with 29 rays and 11 bases that has no three-colouring and satisfies the three rules; it has a colouring with 0 and 1 |

Rules: `R` v and a base (sum 1), `E` v and a right angle (at most 1), `P` a ring of five (at most 2).
