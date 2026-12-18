#!/bin/bash
# jobp.sh T n P F id parts : one part of one cycle type with library, time limit T seconds
cd /tmp/claude-1016/s/944439037767/scratchpad/agentB
T=$1; n=$2; P=$3; F=$4; id=$5; parts=$6
o=runs/$n.$P.$F.p$id
timeout $T ./kssym $n -P $P -F $F -p $id/$parts -s 4 -l /tmp/claude-1016/s/944439037767/scratchpad/w/lib26.txt > $o.out 2> $o.err || echo "TIMEOUT n=$n P=$P F=$F part=$id/$parts" >> $o.err
