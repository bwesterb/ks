Helping with the run of order 28 from a Mac
===========================================

The main machine runs a small server on the home network.  A Mac fetches
parts of the search from it, runs the solver and sends the results back.
Nobody needs access to the Mac.

```mermaid
flowchart LR
  subgraph main machine
    R[run.sh, 21 workers] -- starts at the front --> L[(30,000 parts)]
    S[server.py] -- starts at the back --> L
  end
  M1[Mac: worker.py] <-- parts, results --> S
  B[browser] -- status page --> S
```

Quick start
-----------

Needs Apple's command line tools (`xcode-select --install`), which
Homebrew has installed already.  In a clone of this repository:

    cd robot-research/experiments/order28-run/mac
    python3 worker.py http://ADDRESS:8028 TOKEN --bench     # build, compare, measure
    python3 worker.py http://ADDRESS:8028 TOKEN             # join the run

ADDRESS and TOKEN come from the owner of the main machine.  The token must
not get into the repository.  `http://ADDRESS:8028/` shows the status.

 * **Building** takes a few minutes the first time.  The solver is
   `../solver`, unchanged; nauty, CaDiCaL and the library of forbidden
   graphs come from the server and are checked against fixed hashes.
 * **Joining**: the Mac first repeats finished parts, one of them with
   candidates, and must find the same structures, the same division and
   the same candidates.  Later one part in 40 is such a check.  After one
   difference it gets no more work.
 * **Interruptions** do no harm.  The worker reports every minute; after 15
   silent minutes its parts can be given to others.  A late result still
   counts if nobody else has the part.  Ctrl-C gives parts back at once.
 * **Laptops**: on battery the worker pauses (`--battery` prevents that).
   On mains power it keeps the Mac awake, unless the lid is closed.
 * **Updating**: `git pull` does not disturb a worker that is running.
 * `--workers N` sets the number of parts at a time; the default is the
   number of fast cores.  Take fewer to keep the Mac pleasant to use.

A second client for the slow parts
----------------------------------

A few parts take more than two hours.  The main machine
[takes them apart](../split/README.md) into cases, and those can be done here
too.  Leave the first client running and start a second one next to it:

    git pull
    python3 worker.py http://ADDRESS:8028 TOKEN --cases

```mermaid
flowchart LR
  P[slow part] --> Q[split.py on the main machine]
  Q -- case --> H[a core there]
  Q -- case --> S[server.py] --> C["Mac: worker.py --cases"]
  H -- decided --> Q
  C -- decided, or stopped at the limit --> Q
  Q -- stopped cases are split again --> Q
```

 * It has its own name (`NAME-cases`), so the first client keeps its work.
 * While the first client has parts, the second uses only as many cores as
   that one leaves free.  When the parts are gone, the first stops by itself
   and the second takes all fast cores.
 * It builds its own solver: `../solver` with `../split/cube.patch`.
 * Its first four cases are ones the main machine has decided.  The number of
   conflicts must be exactly the same.  Later one case in 40 is a check.
 * When nothing is on offer it waits.  Ctrl-C stops it.

Instructions for a Claude session on the Mac
--------------------------------------------

You are asked to check that the solver works on this Mac, and to find out
what limits its speed.  Work in this order and report after each step.

**1. Build and compare.**  Run `worker.py ... --bench`.  It must end with
`ALL THE SAME as on the main machine`.  It has been tested on Linux, for
x86 and, emulated, for ARM; **never on macOS**, so the build is where to
expect trouble.  The log is `~/.ks-worker/build.log`.
 * If something does not compile, fix it in `compat/` or `worker.py`, not in
   `../solver`.  If that is impossible, make the smallest change that
   leaves Linux as it is (`#ifdef __APPLE__`), and say so.
 * If results differ, stop.  Do not join the run.  Report the part, the
   two outputs and the compiler version.

**2. Measure.**  `--bench` prints CPU time here and on the main machine per
part.  The main machine had 21 workers on 12 cores at the time, so compare
with all workers of the Mac busy: `--bench --bench-parts 24`.  Try
`--workers` equal to the fast cores, to all cores, and a few less.  What
counts is parts per hour: workers times speed of one worker.  Note the
model, macOS version, mains or battery, and what else was running.

**3. Find the bottleneck.**  Run one part by hand (the `cmd=` arguments are
in the job; `ps` shows them) and profile it with `sample` or Instruments.
On the main machine most of the time goes to the ring test (`ring2.h`),
the pattern matching (`trie.h`) and propagation (`mini.h`).  All three have
an AVX-512 path and a plain one; ARM takes the plain one.  Candidates:
 * the plain branches after `#ifdef __AVX512F__` in `trie.h`, `ring2.h` and
   `mini.h`, written with NEON;
 * `nzLanes` in `vec.h`;
 * compiler flags (`--cxxflags`), profile-guided optimisation.

**What must not change.**  A faster version has to take exactly the same
path through the search.  For a set of parts, these lines of the error
output must be identical before and after, apart from times and `Gcycles`:
`SPLIT`, `LIB`, `WORK` (conflicts, decisions, propagations), `REQ`, the
counts in the `T` lines and the last line.  The `CAND` lines on standard
output must be identical too.  So: no other order of choices, no other
limits, no other options, no other version of nauty.  `--bench` with 24
parts must still say `ALL THE SAME`.

**Limits.**  Do not change the server or anything on the main machine.  Do
not join the run with a changed solver before the owner has agreed.  Put
changes on a branch and show them; do not push to `master`.

Report: does it work, parts per hour for the best number of workers,
where the time goes, and what a change would gain.

For the main machine
--------------------

`server.py ADDRESS [PORT]` on the machine that has the run.  It must listen
on the address of the home network only.  Results from other machines go to
`remote/res` and are not mixed with those of `run.sh`.  `../final-all.py`
checks both together.  `remote/cases.log` says which cases were done by
which machine; `remote/cube-source` holds the hash of the sources that a
second client must have.
