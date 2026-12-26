#!/bin/bash
# build.sh OUT SRCDIR [flags]   (as A/wave/code/build.sh; MARCH=x86-64-v3 for the paths without AVX-512)
R=${KSPFX:?set KSPFX to the prefix with nauty and CaDiCaL}; o=$1 d=$2; shift 2
g++ -O3 -march=${MARCH:-native} -std=c++17 "$@" -I$R/include -o $o $d/kbH.cpp -L$R/lib/x86_64-linux-gnu -l:libnautyL1.a -l:libcadical.a
