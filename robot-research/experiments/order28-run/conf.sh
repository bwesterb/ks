# Settings of the run of order 28 (no certificates), as used on 26 December 2026 except for the paths.
# Paths must be absolute: replace /PATH.  The library (7257 graphs) is not in the repository, see README.md.
N=28
SOLVER=/PATH/order28-run/bin/kb.base
LIB=/PATH/library.txt
OPT="-T -Q 20 -G -ri 50 -lo 1 -lt 1000 -M 1000000000000 -4 6 -ring 30,12 -pick 3 -mc 3,12 -QT"
SCERT=0
ECERT=0
CHKLINE=0
HARDENED=1
LIMITS="7200"
HARDLIMITS="86400 604800"
MAXFAIL=3
JOBS=21
MEMCMD="systemd-run --user --scope -q -p MemoryMax=1G -p MemorySwapMax=0 --"
GATE="/PATH/order28-run/gate/gate.sh /PATH/order28-run/solver"
