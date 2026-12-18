#!/bin/sh
# Usage: run.sh <n> <library> <outdir> [parts] [jobs]
# Runs the order-n search split in parts; logs go to <outdir>.  Extra flags
# for ks (such as "-s 12") may be passed in KSFLAGS.
n=$1; lib=$2; out=$3; parts=${4:-240}; jobs=${5:-$(nproc)}
mkdir -p "$out"
seq 0 $((parts-1)) | xargs -P "$jobs" -I{} sh -c \
    "$(dirname "$0")/ks $n -l $lib $KSFLAGS -p {}/$parts > $out/part{}.out 2> $out/part{}.err"
cat "$out"/part*.err | awk '{for(i=3;i<=NF;i++){split($i,a,"=");s[a[1]]+=a[2]}}
    END{for(k in s) printf "%s=%d ", k, s[k]; print ""}'
grep -h CAND "$out"/part*.out | sort -u > "$out/candidates.txt"
wc -l < "$out/candidates.txt"
