# The tables Seven1.lean to Seven14.lean, Eighth1.lean to Eighth5.lean, Ninth1.lean

![The tables are made by a program and checked by Lean](../../../writeup/img/tables-and-lean.svg)

*The same idea as for `EighteenActive`; the numbers in the picture are of those tables. Here there are twenty tables, 20 MB together.*

`Full.lean` needs twenty more files (20 MB together). They are not in the repository because of their size. This command writes them into the folder above this one:

    ./make-tables.sh

It needs bash, g++ and python3 (standard library only) and runs at most two processes at a time; `./make-tables.sh 1` runs one.

**What they are.** Bases without a common ray are looked at, up to nine of them. Two bases are in contact if a ray of one is at a right angle to a ray of the other. Which ray it is, for every pair, is a small table of numbers. The files show that certain tables are impossible. Each file contains search trees: a tree tries the nine ways in which one pair of bases can be in contact, then the next pair, and so on, until every branch is closed. A branch is closed by a certificate, a short list of equations between the scalar products that cannot all be true, either because of the signs or because of the sizes.

| files | what they show | size |
| --- | --- | --- |
| `Seven1` to `Seven14` | seven bases with exactly one pair not in contact have one of the nine tables in `SevenList.lean`, in some order | 15 MB |
| `Eighth1` to `Eighth5` | none of the nine can be extended by an eighth base that misses at most two contacts | 4.4 MB |
| `Ninth1` | the table of eight bases in `Statement.lean` (`shown8`) cannot be extended by a ninth base that misses at most two | 0.7 MB |

**What has to be trusted.** Not these programs. Lean checks every step in its kernel, and `TreeSound.lean` proves that a tree that passes is a proof. A wrong table makes Lean stop with an error; it cannot make a false theorem.

**Which theorems need them.** Only those in `Full.lean`. Without any hypothesis: at most 25 contacts between eight bases and 32 between nine (`eightTheorem`, `nineTheorem`, `contactBound_nine_32`), at most 25/28 of all pairs for eight or more bases (`density_eight`), at most 40, 48 and 57 contacts between ten, eleven and twelve (`contactBound_ten`, `contactBound_eleven`, `contactBound_twelve`), and that the graph of the centres is not two disjoint edges (`noTwoPairs`). Everything else builds without the tables; there the three facts above are written as hypotheses (`SevenTable`, `EighthExcluded`, `NinthExcluded`).

**Files.**

| file | what it does |
| --- | --- |
| `search.cpp` | the searches |
| `certs.h` | finds the certificates |
| `complements.py` | exact arithmetic with fractions, for the few tables where `certs.h` finds nothing, and for the ten certificates in `SevenList.lean` |
| `tables.py` | runs the searches, compares all counts with the expected ones and writes the Lean files |
| `make-tables.sh` | compiles and runs them |
| `SHA256SUMS` | check sums of the tables; in the folder above: `sha256sum -c tables/SHA256SUMS` |

The only inputs are the tables in `SevenList.lean` and `Statement.lean`. The search does not use a clock, so every run gives the same tables, with one process or two (tried). If a certificate is not found or a count is different, the script says so, writes nothing and stops. Another compiler or processor may give other tables and then stop at the counts; this was not tried.

**Times.** The script took under 8 minutes with two processes and 11 minutes with one (11 minutes of processor time) on a desktop computer that was busy with other work; it needs about 100 MB of memory. Lean then checks the twenty files in about 34 minutes with one thread and stays below 4 GB.
