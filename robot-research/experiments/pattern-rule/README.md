The pattern rule
================

Programs and certificates of [round 33](../../notebook/33-the-pattern-rule.md) ,
[round 35](../../notebook/35-taking-over.md) and [round 36](../../notebook/36-the-cap-rule.md).

![A base that goes wrong is weighed by which of its neighbours are in the circle](../../writeup/img/pattern-rule.svg)

| file | what it does |
|------|--------------|
| `three-numbers.py` | the value of a graph with three numbers from space; needs numpy and scipy, up to two minutes per graph |
| `three-numbers.g6` | the 39 graphs with 11 bases, Conway-Kochen and Peres |
| `certificates/` | 39 graphs with 11 bases: the weights as fractions and a bound per term |
| `check.py` | checks a certificate: the condition on the weights exactly, the areas in padded floating point, rounded to the safe side; needs numpy, about 10 seconds |
| `sample.py` | compares the certified bounds with random positions |
| `gen.py`, `lp2.py` | make a certificate: `gen.py FILE.g6 INDEX OUT.json 45 120 720 4 2000`; needs scipy |
| `one-mistake.py` | all colourings that fail at exactly one base, and the test that the mistake can be moved; try `one-mistake.py < conway-kochen.g6` |
| `every-ray-needs-seven.jsonl` | for each of the 17 open structures of 11 bases on 29 rays, a graph without a colouring in which every ray needs seven bases or more to be forced to 0; not embeddable |
| `cap-rule.py` | the cap rule with two numbers: `cap-rule.py FILE.g6 all` gives the cheapest ray; needs numpy and scipy |
| `cap-hard.g6` | the hardest graphs found on 29 rays: three each with 11, 12 and 13 bases |
| `two-branches.g6` | 31 extra right angles: excluded; one k and ten h at ray 12, two branches at ray 1 ([round 37](../../notebook/37-squeezing.md)) |
| `take-over.py` | how often a base fails in a real system, with take-over and with half payment; needs numpy, a few seconds |
| `extra-pairs.py` | the largest total blame for three loose bases and four bow-ties, by the number of extra right angles |
| `loose-base.py` | whether a loose base is needed to keep its neighbours at 0 |

`f26` and `f27` are candidates found on 26 and 27 rays, with their number in the
list they came from; `e29_0` to `e29_14` are the graphs of `../rigidity/eleven-29.g6`, `seven_0` to `seven_16` those of `every-ray-needs-seven.jsonl`.
