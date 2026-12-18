#!/bin/bash
# summ.sh files... : table of n P F structures candidates cpu
cat "$@" | grep -h structures= | awk '{for(i=1;i<=NF;i++){split($i,a,"=");v[a[1]]=a[2]} print v["n"],v["P"],v["F"],v["structures"],v["candidates"],v["hard"],v["cpu"]}' | sort -k2,2n -k3,3n -k1,1n
