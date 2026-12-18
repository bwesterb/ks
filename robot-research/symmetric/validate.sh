#!/bin/bash
# validate.sh n : compare symmetric search (no library, -a) with the symmetric part of full search
n=$1
for P in 2 3 5 7; do
  for F in $(seq 0 $((n-P))); do if [ $(( (n-F)%P )) = 0 ]; then ./kssym $n -P $P -F $F -a 2>> val/sym$n.$P.err; fi; done | nauty-labelg -q | sort -u > val/sym$n.$P.g6
  ./aut < val/full$n.g6 | awk -v p=$P '$1 % p == 0 {print $2}' | sort -u > val/fullsym$n.$P.g6
  if cmp -s val/sym$n.$P.g6 val/fullsym$n.$P.g6; then echo "n=$n p=$P EQUAL ($(wc -l < val/sym$n.$P.g6) graphs)"; else echo "n=$n p=$P DIFFER sym=$(wc -l < val/sym$n.$P.g6) full=$(wc -l < val/fullsym$n.$P.g6)"; fi
done
