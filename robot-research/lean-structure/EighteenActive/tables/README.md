# The tables Certs1.lean to Certs12.lean

![The tables are made by a program and checked by Lean](../../../writeup/img/tables-and-lean.svg)

`Listed.lean` needs twelve more files, `Certs1.lean` to `Certs12.lean` (34 MB together). They are not in the repository because of their size. This command writes them into the folder above this one:

    ./make-tables.sh 5

The number is the number of processes, 4 if it is left out. It needs bash, g++ and python3 (standard library only).

**What they are.** The search with 17 active rays leaves 57 graphs. For each of them a set of rays is given that can take the value 1 without a conflict. That there is no conflict means: certain further right angles cannot be added to the graph. There are 2207 such tests. Each has a certificate, a list of steps. A step gives a new upper or lower bound for the squared cosine of the angle between two rays, from earlier bounds and the right angles, or it splits a case into two. A case is closed when a lower bound is larger than an upper bound.

**What has to be trusted.** Not these programs. Lean checks every step with whole numbers, in its kernel, and `Cert.lean` proves that a certificate that passes is a proof. A wrong table makes Lean stop with an error; it cannot make a false theorem. That the 57 graphs are all there are is a different matter: it comes from the search and is a hypothesis in `Listed.lean`.

**Files.**

| file | what it does |
| --- | --- |
| `cases.json` | the 57 graphs (rows of right angles as bit masks), the chosen rays and the pairs that may span p |
| `cert.cpp` | searches a certificate for one test |
| `tables.py` | makes the tests from the cases, runs `cert.cpp`, adds the value of every bound and writes the Lean files |
| `make-tables.sh` | compiles and runs the two |
| `SHA256SUMS` | check sums of the tables; in the folder above: `sha256sum -c tables/SHA256SUMS` |

The search is limited by counting its steps, not by a clock, so every run gives the same tables, for every number of processes. Another compiler should give the same tables too, but this was not tried; other tables are just as good if Lean accepts them. If a certificate is not found, the script names the test, writes nothing and stops.

**Times.** With 5 processes the script took 18 minutes (78 minutes of processor time) on a desktop computer that was busy with other work; one process needed at most 0.9 GB. Lean then checks the twelve files in about 9 minutes with one thread. It stays below 4 GB, of which at most 2.3 GB are its own memory; the rest are library files.
