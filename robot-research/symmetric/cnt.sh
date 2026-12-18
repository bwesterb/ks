#!/bin/bash
# cnt.sh n P [extra flags]: run all cycle types
n=$1; P=$2; shift 2
for F in $(seq 0 $((n-P))); do if [ $(( (n-F)%P )) = 0 ]; then ./kssym $n -P $P -F $F "$@" 2>&1 | sed 's/precheck.*nauty/nauty/'; fi; done
