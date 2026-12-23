#!/bin/sh
# unit.sh mode units seed : staged run; local modes (0, 2) get more moves and a finer second grid
M=$1; N=$2; S=$3; T=u_m${M}_n${N}_s${S}
case $M in 0|2) A=2.5e7; G2=100000; B=8e6;; *) A=1.2e7; G2=50000; B=3e6;; esac
./free3 $N 20000 $S $A $M - 2e-9 0.5 0.0005 > $T.a.txt 2> $T.a.log
./free3 $N $G2 $S $B $M $T.a.txt 1e-10 0.03 0.00025 > $T.b.txt 2> $T.b.log
./ev3 $N 400000 $M $T.b.txt > $T.res
