#!/bin/bash
# auto.sh : tests new candidates every 5 minutes until the file cand/stop exists; one log, auto.log
cd ~/ks-results/order28/cand; . ~/ks-results/agents/minimal2/env.sh
exec 8> auto.lock; flock -n 8 || exit 0
while [ ! -e stop ]; do python3 test.py 5 > auto.now 2>&1 8>&-; { date '+%F %T'; cat auto.now; } >> auto.log; grep '^OPEN' auto.now | sort -u > open.now; mv open.now open.txt; for k in $(seq 30); do [ -e stop ] && break; sleep 10; done; done
