#!/bin/bash
# run.sh PROCS : unpack the certificate, recompute every bound (1 to 2 CPU-hours) and do the final sum
cd "$(dirname "$0")"; g++ -O3 -march=native -std=c++20 -o check check.cpp || exit 1
mkdir -p work && tar xzf cert30.tar.gz -C work
one(){ f=work/$1; b=${1%.in}; IFS=_ read t lo hi <<< "$b"; [ -s work/$b.chk ] || { ./check ${t:0:1} ${t:1:1} ${t:2:1} ${t:3:1} ${t:4:1} $lo $hi 600 3600 $f > work/$b.tmp && mv work/$b.tmp work/$b.chk; }; }
export -f one; (cd work; ls *.in) | nice -n 10 xargs -P ${1:-4} -I{} bash -c 'one {}'
python3 final.py work 30 "2,2,2,2,2=0.1735;2,2,2,3,2=0.186;2,2,2,2,3=0.186"
