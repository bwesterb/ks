Forcing a 0
===========

Programs and certificates of [round 32](../../notebook/32-forcing-a-zero.md).

![Without the bases through v, the ray v is always 0](../../writeup/img/cut-at-a-ray.svg)

| file | what it does |
|------|--------------|
| `always0.cpp` | removes bases at random while a ray stays always 0; the least number of bases found per graph (graph6 on standard input) |
| `cap.cpp` | places bases so that they cover a cap of 45 degrees, or the sphere, as well as possible |
| `nine-bases.txt`, `nine-bases.py` | nine bases that cover the cap and do not force a 0 |
| `ten-on-25.txt`, `check-ten.py` | ten bases on 25 rays that force a 0, in a field of degree 8; exact check, standard library ([round 38](../../notebook/38-all-angles-at-once.md)) |
| `price-19-20.jsonl.gz` | 3,436 certificates for graphs that would force a 0 on fewer than 20 rays; check with `../three-squares/check-cert.py` |
| `four-graphs/` | the four graphs without such a certificate: formulas, certificates (also in Lean: `../../lean-structure/FourGraphs/`), `check.py` (exact, standard library) and `sample.py` (random positions, needs numpy) |
| `extra-pairs.py` | the least number of extra right angles, 27 and 29 (25 and 27 with `CENTRE=0`) |
| `three-loose.py` | the score lemma for three loose bases, by trying everything |
| `degree-three.py` | rays with three right angles never close a ring, on the candidates |
| `bisector-tree.py` | the failure of a base when the table looks further |
| `graph26.txt` | the extra right angles of a graph with 26 of them and no colouring; not embeddable |

The C++ programs need `g++ -O3 -std=c++20`; the numbers of bases and the
coverings are results of random searches, not proofs.
