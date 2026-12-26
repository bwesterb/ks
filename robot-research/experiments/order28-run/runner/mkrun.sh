#!/bin/bash
# mkrun.sh RUNDIR CONF LAYERS : make a run directory.  Copies conf and layers, records checksums of solver, checkers, library,
# the scripts and both files (SHA256SUMS, absolute paths; job.sh checks it before every job, final.py at the end).
H=$(cd "$(dirname "$0")" && pwd); [ $# = 3 ] || { echo "usage: mkrun.sh RUNDIR CONF LAYERS"; exit 1; }
[ -e "$1" ] && { echo "$1 exists"; exit 1; }
mkdir -p "$1/res" "$1/tmp" "$1/lease" && cp "$2" "$1/conf.sh" && cp "$3" "$1/layers.txt" || exit 1
cd "$1"; R=$(pwd); . ./conf.sh
for f in "$SOLVER" "$LIB" ${SCHK:+"$SCHK"} ${ECHK:+"$ECHK"}; do [ -f "$f" ] && [ "${f#/}" != "$f" ] || { echo "not an absolute path of a file: $f"; exit 1; }; done
sha256sum "$SOLVER" "$LIB" ${SCHK:+"$SCHK"} ${ECHK:+"$ECHK"} "$H/job.sh" "$H/fp.sh" "$H/run.sh" "$H/final.py" "$R/conf.sh" "$R/layers.txt" > SHA256SUMS || exit 1
{ echo "made=$(date -Is)"; echo "host=$(hostname)"; echo "kernel=$(uname -sr)"; echo "cpu=$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2-)"; echo "threads=$(nproc)"
  echo "sums=$(sha256sum < SHA256SUMS | cut -c1-64)"; } > RUN.txt
echo "run directory $R, bundle $(sha256sum < SHA256SUMS | cut -c1-16)"
