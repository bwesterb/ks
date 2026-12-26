#!/bin/bash
# gate.sh SRCDIR [WORKDIR]     one test of the fast solver, about two minutes, ONE process at a time, under 1 GB
#   exit 0 = every check passed; 1 = at least one FAIL (lines "FAIL ..." say which).
#   FAST=1   stop at the first failure          SKIP="6 5"  leave sections out (6 = loud failures: only a hardened source passes it)
#   MAKEREF=1  write ref.txt from this source (do this only with a source you trust; the values of the non-pick cases
#              were compared with the REVIEWED solver A/kbtest/kbR, see NOTES.txt)
# Sections: 1 long clauses (unit test)   2 ring test against the plain ring2.h   3 trie against the plain trie.h
#           4 enumeration: full lists, parts, -G    5 solver: candidates and counters of 12 runs (AVX-512 and x86-64-v3 builds)
#           6 loud failures: full disk, damaged -f, bad -p, n, library, environment, digests
H=$(cd "$(dirname "$0")"; pwd); A=$HOME/ks-results/agents; SRC=$(cd "$1" && pwd) || { echo "usage: gate.sh SRCDIR [WORKDIR]"; exit 1; }
W=${2:-$(mktemp -d /tmp/v8gate.XXXXXX)}; mkdir -p "$W"; W=$(cd "$W"; pwd); cd "$W" || exit 1
L27=$HOME/ks-results/order27/lib/final.txt; L25=$H/in/lib25.txt; REF=$H/ref.txt
O="-Q 20 -G -ri 50 -lo 1 -lt 1000 -M 1000000000000 -4 6"
nfail=0; npass=0; T0=$(date +%s)
[ -n "$MAKEREF" ] && : > "$REF.new"
fail() { echo "FAIL $*"; nfail=$((nfail+1)); [ -n "$FAST" ] && { echo "RESULT: FAIL (stopped at the first failure, $(( $(date +%s)-T0 )) s)"; exit 1; }; }
pass() { npass=$((npass+1)); [ -n "$VERBOSE" ] && echo "ok   $*"; return 0; }
# ck NAME VALUE : compare with ref.txt
ck() { if [ -n "$MAKEREF" ]; then echo "$1 $2" >> "$REF.new"; return; fi
       local r; r=$(awk -v k="$1" '$1==k{print $2; exit}' "$REF"); [ -z "$r" ] && { fail "$1: no reference value"; return; }
       [ "$r" = "$2" ] && pass "$1 $2" || fail "$1$BIN: got $2, reference $r"; }
skip() { case " $SKIP " in *" $1 "*) return 0;; esac; return 1; }
# expect NAME WANTED_RC command... : the status must be the wanted one ("nz" = any status but 0)
expect() { local n=$1 w=$2; shift 2; env -i timeout 60 "$@" > x.out 2> x.err; local rc=$?
           if [ "$w" = nz ]; then [ $rc != 0 ] && [ $rc != 124 ] && pass "$n rc=$rc" || fail "$n: status $rc, wanted an error"
           else [ $rc = "$w" ] && pass "$n rc=$rc" || fail "$n: status $rc, wanted $w ($(tail -1 x.err | cut -c1-80))"; fi; }

echo "gate: source $SRC, work $W"
# ---------------------------------------------------------------- build
$H/build.sh $W/kb $SRC 2> build.err || { fail "build (native)"; cat build.err | head -5; echo "RESULT: FAIL"; exit 1; }
MARCH=x86-64-v3 $H/build.sh $W/kb3 $SRC 2>> build.err || fail "build (x86-64-v3)"
$H/tb.sh $SRC $W 2>> build.err || fail "build (unit tests)"
echo "built in $(( $(date +%s)-T0 )) s"

# ---------------------------------------------------------------- 1 long clauses
if ! skip 1; then
  r=$(timeout 60 ./long 2>&1 | tail -1); [ "$r" = "LONG clauses of 126 to 300 literals: ok" ] && pass "1 long" || fail "1 long clauses: $(timeout 60 ./long 2>&1 | head -1)"
fi
# ---------------------------------------------------------------- 2 ring test, fast against plain
if ! skip 2; then
  r=$(timeout 100 ./ringdiff 40000 | tail -1); case "$r" in *"finddiff 0 "*"verdictdiff 0 nodediff 0") pass "2 ring";; *) fail "2 ring test differs from the plain one: $r";; esac
  r=$(timeout 100 ./ringdiff 6000 1 | tail -1); case "$r" in *"finddiff 0 "*"verdictdiff 0 nodediff 0") pass "2 ring32";; *) fail "2 ring test (32 rays) differs: $r";; esac
fi
# ---------------------------------------------------------------- 3 trie, fast against plain
if ! skip 3; then
  for e in 0 1; do r=$(timeout 100 ./triediff $L25 20 4000 $((7+e)) $e 2>&1 | tail -1)
    case "$r" in queries=*" bad=0 | mem "*" bad=0") pass "3 trie extra=$e";; *) fail "3 trie differs from the plain one (extraOnly=$e): $(echo "$r" | cut -c1-100)";; esac; done
fi
# ---------------------------------------------------------------- 4 enumeration
if ! skip 4; then
  for b in kb kb3; do
    env -i timeout 60 ./$b 22 -e -d > e22.$b 2> e22.$b.err || fail "4 enumeration 22 ($b): status $?"
    ck 4.list22 $(md5sum < e22.$b | cut -c1-12)
    ck 4.count22 $(grep -o 'structures=[0-9]*' e22.$b.err | tail -1)
  done
  # parts: disjoint and complete, for two splits; the digest of the split list is the same in every part
  for sp in "8 7" "12 5"; do set -- $sp; : > parts; dg=
    for ((i = 0; i < $2; i++)); do env -i timeout 60 ./kb 22 -e -d -s $1 -p $i/$2 >> parts 2> p.err || fail "4 part $i/$2: status $?"
      ck 4.part.$1.$i.$2 $(grep -o ' structures=[0-9]*' p.err | tail -1 | tr -d ' ')
      dg="$dg$(grep '^SPLIT' p.err)"$'\n'; done
    [ "$(sort parts | md5sum)" = "$(sort e22.kb | md5sum)" ] && pass "4 union -s $1" || fail "4 parts -s $1 /$2: their union is not the full list ($(wc -l < parts) lines against $(wc -l < e22.kb))"
    if grep -q 'V8 hardening' $SRC/kbH.cpp; then [ "$(echo -n "$dg" | sort -u | wc -l)" = 1 ] && pass "4 split digest" || fail "4 split digest differs between parts"; fi
  done
  # -G (pruning by 20 library graphs) on the full lists of 21 and 22 rays, and order-25 parts with the options of the run (enumeration only)
  for n in 21 22; do env -i timeout 60 ./kb $n -e -d -s 0 -T -l $L27 -Q 20 -G > g$n 2> g$n.err || fail "4 -G $n: status $?"
    ck 4.G$n $(md5sum < g$n | cut -c1-12); ck 4.G$n.pruned $(grep -o 'pruned=[0-9]*' g$n.err | tail -1); done
  for i in 0 1 177 500; do env -i timeout 60 ./kb 25 -e -d -s 10 -T -l $L25 -Q 20 -G -p $i/1000 > g25 2> g25.err || fail "4 25 part $i: status $?"
    ck 4.p25.$i $(md5sum < g25 | cut -c1-12); ck 4.p25.$i.pruned $(grep -o 'pruned=[0-9]*' g25.err | tail -1); done
fi
# ---------------------------------------------------------------- 5 solver: candidates and counters
# hash = CAND lines, FOUR, WORK, PICK, n= (without nauty=), RING (without time=)
hs() { (cat $1.out; grep -hE '^(FOUR|WORK|PICK|n=)' $1.err | sed 's/nauty=[0-9]*//'; grep -h ^RING $1.err | sed 's/time=[0-9.]*//') | md5sum | cut -c1-12; }
one() { local b=$1 name=$2; shift 2; env -i timeout ${LIM:-90} ./$b "$@" > s.out 2> s.err; local rc=$?
        [ $rc = 0 ] || { fail "5 $name ($b): status $rc"; return; }
        BIN=" ($b)"; ck 5.$name "$(hs s)"; BIN=; ck 5.$name.conf "$(grep -oP '^WORK \Kconf=[0-9]+' s.err)"; ck 5.$name.cand "$(grep -c CAND s.out)"; }
if ! skip 5; then
  P="-pick 3 -mc 3,12"
  one kb 27.100   27 -T -l $L27 $O -ring 30,12 -f $H/in/27.100
  one kb 27.37    27 -T -l $L27 $O -ring 30,12 -f $H/in/27.37
  one kb 27.20    27 -T -l $L27 $O -ring 30,12 -f $H/in/27.20
  one kb 27.37p   27 -T -l $L27 $O -ring 30,12 -f $H/in/27.37 $P
  one kb 25.0     25 -s 10 -T -l $L25 $O -p 0/1000
  one kb 25.0p    25 -s 10 -T -l $L25 $O -p 0/1000 $P
  one kb 25.7     25 -s 10 -T -l $L25 $O -p 7/1000
  one kb3 25.7    25 -s 10 -T -l $L25 $O -p 7/1000
  one kb3 25.0p   25 -s 10 -T -l $L25 $O -p 0/1000 $P
  one kb 13.23550  28 -T -l $L27 $O -ring 30,12 -f $H/in/13.23550
  one kb 13.23550p 28 -T -l $L27 $O -ring 30,12 -f $H/in/13.23550 $P
  one kb 11.00004p 28 -T -l $L27 $O -ring 30,12 -f $H/in/11.00004 $P
  one kb 12.00406p 28 -T -l $L27 $O -ring 30,12 -f $H/in/12.00406 $P
fi
# ---------------------------------------------------------------- 6 loud failures
if ! skip 6; then
  S1="S 27 17 0,1,2 0,3,4 1,5,6 2,10,11 3,7,8 4,12,13 5,7,9 6,13,15 8,16,17 9,19,20 10,12,14 11,16,18 14,20,21 15,17,19 17,25,26 18,21,22 19,23,24"
  [ "$S1" = "$(cat $H/in/27.100)" ] || fail "6 test input changed"
  F="27 -e -f"
  printf '%s\n%s\n' "$S1" "$S1" > f.ok;                 expect 6.f.ok 0 ./kb $F f.ok
  grep -q ' structures=2 ' x.err && pass "6.f.ok count" || fail "6 -f: two good lines, but not structures=2"
  grep -q '^FILE structures=2 digest=' x.err && pass "6.f digest" || fail "6 -f: no FILE digest line"
  # full disk
  env -i timeout 60 ./kb 27 -T -l $L27 $O -ring 30,12 -f $H/in/27.37 > /dev/full 2> x.err; rc=$?
  [ $rc = 2 ] && pass "6.full" || fail "6 full disk: candidates lost, status $rc (wanted 2)"
  expect 6.full.d 2 sh -c "./kb 14 -e -d > /dev/full"
  expect 6.full.err 2 sh -c "./kb 14 -e 2> /dev/full"
  # damaged -f
  printf '%s\ngarbage\n%s\n' "$S1" "$S1" > f.1;         expect 6.f.garbage nz ./kb $F f.1
  printf '%s\n%s\n' "$S1" "${S1% *} 19,2"  > f.2;       expect 6.f.cut nz ./kb $F f.2
  printf '%s\n%s' "$S1" "${S1%?}" > f.3;                expect 6.f.cutdigit nz ./kb $F f.3
  printf '%s\n%s' "$S1" "$S1" > f.3b;                   expect 6.f.nonewline nz ./kb $F f.3b
  printf 'S 40 1 0,1,39\n' > f.4;                       expect 6.f.40rays nz ./kb 40 -e -f f.4
  printf 'S 27 1 0,1,39\n' > f.5;                       expect 6.f.ray39 nz ./kb $F f.5
  (printf 'S 27 30'; for i in $(seq 0 29); do printf ' 0,1,2'; done; echo) > f.6;  expect 6.f.30bases nz ./kb $F f.6
  printf 'S 27 2 0,1,2 0,1,3\n' > f.7;                  expect 6.f.notlinear nz ./kb $F f.7
  printf 'S 27 4 0,1,2 0,3,4 1,5,6 3,5,7\n' > f.8;      expect 6.f.square nz ./kb $F f.8
  : > f.9;                                              expect 6.f.empty nz ./kb $F f.9
  printf 'S 26 1 0,1,2\n' > f.10;                       expect 6.f.othern nz ./kb $F f.10
  printf 'S 27 1 0,1,1\n' > f.11;                       expect 6.f.twice nz ./kb $F f.11
  printf '%s extra\n' "$S1" > f.12;                     expect 6.f.trailing nz ./kb $F f.12
  printf 'S 27 2 0,1,2\n3,4,5\n' > f.13;                expect 6.f.twolines nz ./kb $F f.13
  expect 6.f.missing nz ./kb $F f.none
  # -p
  for p in 7/7 3 1,7 -1/7 1/0 1/7x 8/7 /7 1/ ""; do expect "6.p.$p" nz ./kb 14 -e -s 3 -p "$p"; done
  expect 6.p.ok 0 ./kb 14 -e -s 3 -p 6/7
  expect 6.p.f nz ./kb 27 -e -p 0/1 -f f.ok
  # n and option values
  for n in 40 33 2 0 -5 27x x ""; do expect "6.n.$n" nz ./kb "$n" -e -m 3; done
  expect 6.n.32 0 ./kb 32 -e -m 2
  expect 6.s.none nz ./kb 14 -e -s;  expect 6.s.x nz ./kb 14 -e -s x;  expect 6.s.40 nz ./kb 14 -e -s 40;  expect 6.M.x nz ./kb 14 -e -M 10x;  expect 6.l.none nz ./kb 14 -e -l
  # library
  head -40 $L25 > l.ok;                                  expect 6.l.ok 0 ./kb 14 -e -l l.ok
  d0=$(grep '^LIB' x.err); case "$d0" in "LIB graphs=40 digest="*) pass "6.l digest";; *) fail "6 library: no LIB line";; esac
  : > l.1;                                               expect 6.l.empty nz ./kb 14 -e -l l.1
  head -c 1000 $L25 > l.2;                               expect 6.l.cut nz ./kb 14 -e -l l.2
  (head -5 $L25; echo garbage; tail -5 $L25) > l.3;      expect 6.l.garbage nz ./kb 14 -e -l l.3
  (head -5 $L25; echo "10 2 0-3 0-12") > l.4;            expect 6.l.vertex nz ./kb 14 -e -l l.4
  (head -5 $L25; echo "10 3 0-3 0-6") > l.5;             expect 6.l.short nz ./kb 14 -e -l l.5
  (head -5 $L25; echo "40 1 0-39") > l.6;                expect 6.l.40 nz ./kb 14 -e -l l.6
  (head -5 $L25; printf '10 2 0-3 0-6') > l.7;           expect 6.l.nonewline nz ./kb 14 -e -l l.7
  (head -5 $L25; echo "10 2 0-3 0-3") > l.8;             expect 6.l.double nz ./kb 14 -e -l l.8
  (head -5 $L25; echo; tail -5 $L25) > l.9;              expect 6.l.blank nz ./kb 14 -e -l l.9
  expect 6.l.missing nz ./kb 14 -e -l l.none
  head -39 $L25 > l.10;                                  expect 6.l.39 0 ./kb 14 -e -l l.10
  [ -n "$d0" ] && [ "$(grep '^LIB' x.err)" != "$d0" ] && grep -q '^LIB graphs=39 ' x.err && pass "6.l digest changes" || fail "6 library with one graph less: LIB line does not show it"
  # environment
  for v in LAW=4 SPL=1 PL=0,1 ALLP=1 PH=1; do
    env -i $v timeout 60 ./kb 14 -e > x.out 2> x.err; rc=$?; [ $rc != 0 ] && pass "6.env.$v" || fail "6 environment $v accepted silently"
    env -i $v timeout 60 ./kb 14 -e -env > x.out 2> x.err; rc=$?; [ $rc = 0 ] && grep -q "^ENV $v\$" x.err && pass "6.env.$v -env" || fail "6 environment $v with -env: status $rc or no ENV line"
  done
  # digest of the split list: equal in all parts, other for another depth, last line still n=
  env -i ./kb 20 -e -s 8 -p 0/3 2> d.0 > /dev/null; env -i ./kb 20 -e -s 8 -p 2/3 2> d.2 > /dev/null; env -i ./kb 20 -e -s 9 -p 2/3 2> d.9 > /dev/null
  a=$(grep '^SPLIT depth=8 roots=[0-9]* digest=[0-9a-f]*$' d.0); b=$(grep ^SPLIT d.2); c=$(grep ^SPLIT d.9)
  [ -n "$a" ] && [ "$a" = "$b" ] && [ "$a" != "$c" ] && pass "6.split" || fail "6 split digest: '$a' '$b' '$c'"
  tail -1 d.0 | grep -q '^n=20 part=0/3 structures=' && pass "6.lastline" || fail "6 last line of stderr is not the n= line"
  grep -q 'unsigned stamp\[MV\] = {0}, st = 0;' $SRC/mini.h && pass "6.stamp" || fail "6 stamp of the LBD count is signed"
fi
if [ -n "$MAKEREF" ]; then mv "$REF.new" "$REF"; echo "reference written: $(wc -l < $REF) values, $(( $(date +%s)-T0 )) s"; exit 0; fi
echo "checks passed: $npass, failed: $nfail, $(( $(date +%s)-T0 )) s"
[ $nfail = 0 ] && { echo "RESULT: PASS"; exit 0; } || { echo "RESULT: FAIL"; exit 1; }
