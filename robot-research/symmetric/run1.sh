#!/bin/bash
# run1.sh n P F [id parts] : one class (or part) with the base library, the shared grown library and the oracle
cd /tmp/claude-1016/s/944439037767/scratchpad/agentE
source ../w/env.sh
n=$1; P=$2; F=$3; id=${4:-0}; parts=${5:-1}
o=runs/$n.$P.$F.p$id
SH=${SHARED:-lib/shared.txt}
timeout ${TLIMIT:-1700} ./kssym $n -P $P -F $F -p $id/$parts -s 4 -l ../w/lib26.txt -L $SH \
   -X "python3 oracle.py $SH $o.oracle $OOPT" > $o.out 2> $o.err || echo "TIMEOUT n=$n P=$P F=$F part=$id/$parts" >> $o.err
