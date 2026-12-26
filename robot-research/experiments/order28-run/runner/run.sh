#!/bin/bash
# run.sh RUNDIR [JOBS] : start or resume a run.  Safe to call again after a kill or a reboot: finished jobs are skipped,
# interrupted ones start again from their beginning (the solver cannot resume).  One instance per run (lock).
# Stop: kill -TERM -- -$(cat RUNDIR/run.pgid)   (its own process group; nothing is killed by name)
# STOP_AT=epoch : no job is started that could not finish before that time.
# Bounded: at most (number of limits + MAXFAIL) passes; a pass without progress ends the run.
H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$1" && pwd) || { echo "usage: run.sh RUNDIR [JOBS]"; exit 1; }
[ "$(ps -o pgid= $$ | tr -d ' ')" = $$ ] || exec setsid "$H/run.sh" "$R" ${2:+"$2"} ${3:+"$3"}      # own process group
cd "$R"; . ./conf.sh; J=${2:-${JOBS:-20}}
exec 8> run.lock; flock -n 8 || { echo "already running"; exit 1; }
sha256sum -c --status SHA256SUMS || { echo "bundle does not fit SHA256SUMS: not started"; exit 2; }
echo $$ > run.pgid; mkdir -p res tmp lease
# GATE (conf.sh): a test command that must pass once on every machine before its first job (V8's gate.sh, about 70 s)
if [ -n "$GATE" ] && [ ! -e "gate.$(hostname).ok" ]; then
  timeout ${GATELIMIT:-600} $GATE > "gate.$(hostname).log" 2>&1 && mv "gate.$(hostname).log" "gate.$(hostname).ok" || { echo "gate failed on $(hostname): see gate.$(hostname).log; not started"; exit 2; }
fi
read -a LIM <<< "$LIMITS"; np=$(( ${#LIM[@]} + ${MAXFAIL:-3} ))
# "run.sh RUNDIR JOBS hard": only the parts that used up LIMITS, with HARDLIMITS (give few JOBS: these run for days)
if [ "$3" = hard ]; then export HARD=1; read -a HL <<< "$HARDLIMITS"; np=$(( ${#HL[@]} + ${MAXFAIL:-3} )); elif [ -n "$3" ]; then echo "third argument: hard"; exit 1; else unset HARD; fi
state() { echo "$(ls res | grep -c '\.rec$') $(cat res/*.tries 2>/dev/null | wc -l)"; }
open() { while read -r l p rest; do [ -n "$l" ] || continue; for ((i = 0; i < p; i++)); do [ -e "res/$l.$i.rec" ] || echo "$l $i"; done; done < layers.txt; }
echo "$(date -Is) start ${3:-normal} jobs=$J records=$(ls res | grep -c '\.rec$') host=$(hostname)" >> run.log
for ((pass = 1; pass <= np; pass++)); do
  n=$(open | wc -l); [ "$n" = 0 ] && break
  b=$(state)
  open | shuf --random-source=<(yes 28) | setpriv --pdeathsig TERM xargs -P "$J" -n 2 setpriv --pdeathsig TERM "$H/job.sh" "$R" 8>&-
  echo "$(date -Is) pass $pass: open before $n, records now $(ls res | grep -c '\.rec$')" >> run.log
  [ "$(state)" = "$b" ] && break
done
echo "$(date -Is) stopped; open $(open | wc -l)" >> run.log
