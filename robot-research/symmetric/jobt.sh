#!/bin/bash
# jobt.sh T n P F : one cycle type with library, time limit T seconds
cd /tmp/claude-1016/s/944439037767/scratchpad/agentB
T=$1; n=$2; P=$3; F=$4
timeout $T ./kssym $n -P $P -F $F -l /tmp/claude-1016/s/944439037767/scratchpad/w/lib26.txt > runs/$n.$P.$F.out 2> runs/$n.$P.$F.err || echo "TIMEOUT n=$n P=$P F=$F" >> runs/$n.$P.$F.err
