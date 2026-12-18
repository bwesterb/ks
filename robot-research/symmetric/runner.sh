#!/bin/bash
# runner.sh JOBFILE MAXK : starts the jobs of JOBFILE, keeping at most MAXK kssym processes of this directory alive
cd /tmp/claude-1016/s/944439037767/scratchpad/agentE
count() { c=0; for p in $(pgrep -u $(id -u) -x kssym); do [ "$(readlink /proc/$p/cwd)" = "$PWD" ] && c=$((c+1)); done; echo $c; }
while read -r job; do
  while [ $(count) -ge $2 ]; do sleep 3; done
  ./run1.sh $job &
  sleep 1
done < $1
wait
