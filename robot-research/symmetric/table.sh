#!/bin/bash
# table.sh : per (n, p) totals over completed cycle types
for n in 22 23 24 25 26 27 28 29 30; do for P in 2 3 5 7 11 13; do
  fs=$(ls runs/$n.$P.*.err 2>/dev/null); [ -z "$fs" ] && continue
  ./summ.sh $fs | awk -v n=$n -v p=$P '{s+=$4; c+=$5; t+=$7; F[$3]=1} END{l=""; m=asorti(F,G,"@ind_num_asc"); for(i=1;i<=m;i++) l=l (i>1?",":"") G[i]; printf "%d %d F={%s} structures=%d cand=%d cpu=%.0fs\n", n,p,l,s,c,t}'
done; done
