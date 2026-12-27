#!/bin/bash
# slots.sh : gives the splitter every place the main run on this machine leaves free, 22 together, never less than 8
cd ~/ks-results/order28
while :; do
    n=$(pgrep -fc '^[^ ]*merged-2/bin/kb.base 28 '); s=$((22 - n)); [ $s -lt 8 ] && s=8
    [ "$(cat split/slots)" = $s ] || { echo $s > split/slots.new; mv split/slots.new split/slots; echo "$(date '+%F %T') $n workers of the main run, $s slots" >> split/slots.log; }
    kill -0 -- -$(cat run/run.pgid) 2>/dev/null || [ $n -gt 0 ] || exit
    sleep 20
done
