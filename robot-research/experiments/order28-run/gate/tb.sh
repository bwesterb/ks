#!/bin/bash
# tb.sh SRC OUTDIR : builds the three unit tests against the source SRC
R=${KSPFX:?set KSPFX to the prefix with nauty and CaDiCaL}; A=$HOME/ks-results/agents; H=$(cd $(dirname $0); pwd); s=$(cd $1; pwd); o=$2
g++ -O1 -march=native -std=c++17 -w -I$R/include -I$s -o $o/long $H/t/long.cpp -L$R/lib/x86_64-linux-gnu -l:libnautyL1.a -l:libcadical.a || exit 1
g++ -O2 -march=native -std=c++17 -w -DOLDH="\"$A/kbtest/src/ring2.h\"" -DNEWVEC="\"$s/vec.h\"" -DNEWH="\"$s/ring2.h\"" -o $o/ringdiff $H/t/ringdiff.cpp || exit 1
g++ -O2 -march=native -std=c++17 -w -DTRUTH=1 -DOLDH="\"$A/kbtest/src/trie.h\"" -DNEWVEC="\"$s/vec.h\"" -DNEWPLAN="\"$s/plan.h\"" -DNEWH="\"$s/trie.h\"" -o $o/triediff $H/t/triediff.cpp || exit 1
