The run of order 28
===================

The solver of [round 23](../../notebook/23-sharper-rules.md) and the
scripts that divide the work.  Ran from 26 to 29 December 2026: **no system
with 28 rays**, see [round 24](../../notebook/24-the-run-of-order-28.md).  The run writes no certificates.

![What the bound of 29 rests on](../../writeup/img/bound-29-rests-on.svg)

| file | what |
|------|------|
| `solver/` | the solver (`kbH.cpp` and headers); needs AVX-512 for full speed, nauty and CaDiCaL |
| `gate/` | 150 checks that must pass on a machine before its first job (`gate.sh`); `build.sh` compiles |
| `runner/` | `mkrun.sh` makes a run directory, `run.sh` starts or resumes it, `final.py` decides whether it is complete |
| `conf.sh`, `layers.txt` | settings and division: 3 parts with 10 bases, 81 with 11, 30,000 with 12 or more |
| `status.py` | progress of a run on one screen (`-w` keeps it up to date); only reads |
| `final-all.py`, `splitcheck.py` | the check at the end: as `runner/final.py`, plus the parts done by other machines and those taken apart |
| `candidates/` | [tests the candidates](candidates/README.md) as they come in |
| `split/` | takes parts over the time limit apart, [case by case](split/README.md) |
| `mac/` | lets Macs on the home network help: server, worker and [instructions](mac/README.md) |
| `sample.txt` | the 240 random parts behind the [estimate of the cost](../../writeup/cost.md) |

The check says COMPLETE only if every part has exactly one record, with
the right program, library, options and exit code.  A part that was taken
apart has no record; for those `splitcheck.py` lets the solver list the
structures again and walks through the cases.  The check cannot see a
structure that the solver itself misses.  For 10 to 14 bases the number
of structures can be compared with separate lists: 3, 46, 1007, 27,473
and 644,561, less the 5 and 1,363 with 13 and 14 bases that contain a
forbidden graph and are dropped.

**Not included:** the library of 7257 graphs that are not embeddable,
because part of it is the library of Li and Ganesh, which is not copied
here (SHA-256 of the file used: `80a0e17a20a55557992b11432f988cdf16eeaffe699cf915c74f18cfe5fb7c73`), and the inputs
of `gate/`.  So the scripts do not run elsewhere as they are.

The rules the solver uses are proved in [Lean](../../lean-rules/README.md).
That the program applies them correctly was checked by separate
readers and tests, not proved.
