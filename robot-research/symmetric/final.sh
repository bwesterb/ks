#!/bin/bash
# final.sh : per class: parts finished, raw candidates, canonical candidates, and how many survive the final library
cd /tmp/claude-1016/s/944439037767/scratchpad/agentE; source ../w/env.sh
sort -u lib/shared.txt > /dev/shm/final_lib.txt
for c in 30.5.0 30.3.3 30.3.0 28.2.0 28.2.2 28.2.4 28.2.6 28.2.8 28.2.10; do
  d=runs; [ $c = 30.3.3 ] && d=runsA
  tot=$(ls $d/$c.p*.err 2>/dev/null | wc -l); dn=$(grep -l "structures=" $d/$c.p*.err 2>/dev/null | wc -l); to=$(cat $d/$c.p*.err 2>/dev/null | grep -c TIMEOUT)
  raw=$(cat $d/$c.p*.out 2>/dev/null | wc -l)
  cat $d/$c.p*.out 2>/dev/null | sed 's/CAND //' | nauty-labelg -q | sort -u > emb/final.$c.g6
  can=$(wc -l < emb/final.$c.g6)
  ./match /dev/shm/final_lib.txt -1 < emb/final.$c.g6 | awk 'NF==1' > emb/open.$c.g6
  orc=$(cat $d/$c.p*.err 2>/dev/null | grep -o "oracle=[0-9]*" | cut -d= -f2 | awk '{s+=$1} END{print s+0}')
  cpu=$(cat $d/$c.p*.err 2>/dev/null | grep -o "cpu=[0-9.]*" | cut -d= -f2 | awk '{s+=$1} END{print s+0}')
  echo "$c parts=$dn/$tot timeouts=$to raw=$raw canonical=$can open_after_final_lib=$(wc -l < emb/open.$c.g6) oraclecalls=$orc kssym_cpu=$cpu"
done
cat emb/open.*.g6 | sort -u > emb/open_all.g6; wc -l emb/open_all.g6
