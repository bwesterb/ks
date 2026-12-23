#!/bin/sh
# seeded.sh mode units drop : start from the 13-base cover split into units, `drop` units removed
M=$1; N=$2; K=$3; T=s_m${M}_n${N}
case $M in 0|2) A=2.5e7; G2=100000; B=8e6;; *) A=1.2e7; G2=50000; B=3e6;; esac
python3 split.py $M $K 1 < u_m1_n13_s1.b.txt > $T.init.txt
./free3 $N 20000 7 $A $M $T.init.txt 2e-9 0.3 0.0005 > $T.a.txt 2> $T.a.log
./free3 $N $G2 7 $B $M $T.a.txt 1e-10 0.03 0.00025 > $T.b.txt 2> $T.b.log
./ev3 $N 400000 $M $T.b.txt > $T.res
