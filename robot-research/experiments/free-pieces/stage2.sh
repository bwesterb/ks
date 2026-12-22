#!/bin/sh
# stage2.sh N seed init mu0 : 20k grid, then 100k grid, then evaluation on 400k points
N=$1; S=$2; T=g_${N}_s${S}
./free2 $N 20000 $S 4e7 0 $3 2e-9 $4 0.0005 > $T.a.txt 2> $T.a.log
./free2 $N 100000 $S 1.5e7 0 $T.a.txt 1e-10 0.03 0.00025 > $T.b.txt 2> $T.b.log
./ev $N 400000 0 $T.b.txt > $T.res
