#!/bin/bash
# job.sh RUNDIR LAYER I : one job = part I of layer LAYER, solver piped into its checkers.  Y5, 26 Dec 2026.
# Result: res/LAYER.I.rec (written last, by rename) + .err .out .schk .echk; nothing else counts.  Every try that does not
# end in a record leaves one line in res/LAYER.I.tries.  Exit status always 0 (xargs must go on).
# Cannot hang: every child runs under "timeout -k", gets SIGTERM when this script dies (pdeathsig), and the pipes are
# held open here, so no open() blocks; a checker that stops early stops the solver.
H=$(cd "$(dirname "$0")" && pwd) || exit 0
R=$1; L=$2; i=$3
cd "$R" 2>/dev/null || exit 0
. ./conf.sh || exit 0
mkdir -p res tmp lease
case "$i" in ''|*[!0-9]*) echo "$(date -Is) bad job '$L' '$i'" >> res/BAD; exit 0;; esac
case "$L" in ''|*[!0-9a-z+]*) echo "$(date -Is) bad layer" >> res/BAD; exit 0;; esac
# the layer must be a line of layers.txt: NAME PARTS solver-arguments
set -- $(awk -v l="$L" '$1==l{print; exit}' layers.txt); [ "$1" = "$L" ] && [ -n "$2" ] || { echo "$(date -Is) bad layer '$L'" >> res/BAD; exit 0; }
P=$2; shift 2; SA="$*"; EX=
case "$SA" in *" | "*) EX=${SA#* | }; SA=${SA%% | *};; esac        # "solver-arguments | extra options of this layer"
[ "$i" -lt "$P" ] 2>/dev/null || { echo "$(date -Is) bad part $L $i/$P" >> res/BAD; exit 0; }
r=res/$L.$i
[ -e $r.rec ] && exit 0
# lease: a kernel lock, gone when this process is gone (no stale leases after a kill or a reboot)
exec 9>> lease/$L.$i; flock -n 9 || exit 0
[ -e $r.rec ] && exit 0
echo "host=$(hostname) pid=$$ at=$(date -Is)" >&9
# the files of a job live in one directory tmp/LAYER.I.PID and have fixed names; only these are ever removed
FILES="pf ef out err schk schk.err echk echk.err rec tm"
wipe() { local d=$1 f; [ -d "$d" ] || return 0; for f in $FILES; do rm -f "$d/$f"; done; rmdir "$d" 2>/dev/null; }
for d in tmp/$L.$i.[0-9]*; do wipe "$d"; done          # left by a killed try of this job (we hold its lease)
# ladder of time limits: rung = number of earlier time-outs; other failures are counted separately and bounded
read -a LIM <<< "$LIMITS"
rung=0; fails=0
[ -e $r.tries ] && { rung=$(grep -c 'result=timeout' $r.tries); fails=$(grep -c 'result=fail' $r.tries); }
case "$rung$fails" in ''|*[!0-9]*) exit 0;; esac
nl=${#LIM[@]}
# hard parts: when the ordinary limits are used up the part goes on only in a run started as "run.sh RUNDIR JOBS hard" (HARD=1), with HARDLIMITS
[ "$HARD" = 1 ] && [ "$rung" -ge $nl ] && { read -a HL <<< "$HARDLIMITS"; LIM=("${LIM[@]}" "${HL[@]}"); }
[ "$HARD" = 1 ] && [ "$rung" -lt $nl ] && exit 0
[ "${rung:-0}" -ge ${#LIM[@]} ] && exit 0            # all limits used; final.py lists it as HARD
[ "${fails:-0}" -ge ${MAXFAIL:-3} ] && exit 0          # broken: final.py lists it as BROKEN
lim=${LIM[${rung:-0}]}
case "$lim" in ''|0|*[!0-9]*) echo "$(date -Is) bad limit '$lim' in conf.sh" >> res/BAD; exit 0;; esac     # "timeout 0" would mean no limit
[ -n "$STOP_AT" ] && [ $(( $(date +%s) + lim )) -gt "$STOP_AT" ] && exit 0
try() { echo "$(date -Is) rung=$rung lim=$lim result=$1 $2" >> $r.tries; }
sha256sum -c --status SHA256SUMS || { try fail "why=checksum-of-bundle"; exit 0; }
SUMS=$(sha256sum < SHA256SUMS | cut -c1-64)
t=tmp/$L.$i.$$; mkdir $t || exit 0
spid=; cpid=; epid=
cleanup() { for p in $spid $cpid $epid; do kill -TERM $p 2>/dev/null; done; exec 3>&- 4>&- 2>/dev/null; wait 2>/dev/null; wipe "$t"; }
trap cleanup EXIT; trap 'try stopped "why=signal"; exit 0' TERM INT HUP      # a stop is not a failure of the part: not counted
PD="setpriv --pdeathsig TERM"; CAP=${MEMCMD:-}
env="env -i LC_ALL=C"; xa=
if [ "$SCERT" = 1 ]; then mkfifo $t/pf; exec 3<> $t/pf; env="$env PROOF=$t/pf"
  $PD timeout -k 20 $((lim + lim / 2 + 60)) $CAP $SCHK $LIB $SCHKOPT -N $N < $t/pf > $t/schk 2> $t/schk.err 3>&- 4>&- 9>&- & cpid=$!; fi
if [ "$ECERT" = 1 ]; then mkfifo $t/ef; exec 4<> $t/ef; xa="-cert $t/ef"
  $PD timeout -k 20 $((lim + lim / 2 + 60)) $CAP $ECHK $N $SA -p $i/$P -l $LIB -c $t/ef < /dev/null > $t/echk 2> $t/echk.err 3>&- 4>&- 9>&- & epid=$!; fi
CMD="$SOLVER $N $OPT${EX:+ $EX} -l $LIB $SA -p $i/$P"       # the recorded command; $xa (pipe of the certificate) is added below
mono() { local a b; read a b < /proc/uptime; echo ${a%.*}; }          # monotonic: the system clock may be set or run unevenly
s0=$(mono)
$PD timeout -k 30 $lim $CAP $env $CMD $xa > $t/out 2> $t/err < /dev/null 3>&- 4>&- 9>&- & spid=$!
# wait for the solver; if a checker ends first, the solver has nobody to write to: stop it
early=
while kill -0 $spid 2>/dev/null; do
  wait -n $spid $cpid $epid 2>/dev/null
  if kill -0 $spid 2>/dev/null; then
    for p in $cpid $epid; do kill -0 $p 2>/dev/null || { early=1; kill -TERM $spid 2>/dev/null; }; done
    [ -n "$early" ] && break
  fi
done
wait $spid; rc=$?; spid=
wall=$(( $(mono) - s0 ))
# A checker that has not opened its pipe yet would wait for ever once we close our end (seen with a solver that ended
# at once): give it a second, then close; and a checker gets at most twice the solver's time + 2 minutes after the solver.
[ $wall -lt 1 ] && sleep 1
exec 3>&- 4>&-                                       # end of file for the checkers
late=
grace() { local p=$1 n=$(( 2 * wall + 120 )) k; for ((k = 0; k < 50; k++)); do kill -0 $p 2>/dev/null || return 0; sleep 0.1; done
          for ((k = 5; k < n; k++)); do kill -0 $p 2>/dev/null || return 0; sleep 1; done; kill -TERM $p 2>/dev/null; late=1; }
rc2=-; rc3=-
[ -n "$cpid" ] && { grace $cpid; wait $cpid; rc2=$?; cpid=; }
[ -n "$epid" ] && { grace $epid; wait $epid; rc3=$?; epid=; }
last=$(tail -n 1 $t/err); want="n=$N part=$i/$P "
num() { echo "$1" | sed -nE "s/.*(^| )$2=([0-9a-f]+)( .*|\$)/\2/p"; }
why=
if [ -n "$late" ]; then why="checker-did-not-end"
elif [ $rc != 0 ]; then why="solver-rc=$rc"
elif [ "${last#$want}" = "$last" ]; then why="final-line"
elif grep -aq TERMINATED $t/err; then why="terminated"
fi
st=$(num "$last" structures); cd_=$(num "$last" candidates); nc=$(grep -ac '^CAND ' $t/out); nl=$(wc -l < $t/out)
[ -z "$why" ] && { [ -n "$st" ] && [ -n "$cd_" ] && [ "$nc" = "$cd_" ] && [ "$nc" = "$nl" ] || why="candidate-count($cd_,$nc,$nl)"; }
[ -z "$why" ] && [ -n "$(tail -c 1 $t/out)" ] && why="candidate-file-cut"
chk=$(grep -a '^CHK ' $t/err | tail -n 1)
if [ -z "$why" ] && [ "$CHKLINE" = 1 ]; then [ -n "$chk" ] || why="no-CHK-line"; fi
if [ -z "$why" ] && [ "$HARDENED" = 1 ]; then [ "$(grep -ac '^LIB ' $t/err)" = 1 ] && [ "$(grep -ac '^SPLIT ' $t/err)" = 1 ] || why="no-LIB-or-SPLIT-line"; fi
if [ -z "$why" ] && [ "$SCERT" = 1 ]; then
  # the solver checker (Y1's repaired chk): exit 0 = no candidate, 10 = candidates seen and printed; it gets N and must
  # have read the same leaves (count and digest) as the solver handed to the search
  c=$(grep -a '^CHECK ' $t/schk | tail -n 1); ncc=$(grep -ac '^CANDIDATE ' $t/schk); ccl=$(echo "$c" | sed -nE 's/.* with-candidates=[0-9]+ \(([0-9]+) clauses\).*/\1/p')
  if [ "$rc2" != 0 ] && [ "$rc2" != 10 ]; then why="solver-checker-rc=$rc2"
  elif [ "$(grep -ac '^CHECK ' $t/schk)" != 1 ]; then why="solver-checker-no-line"
  elif [ "$(num "$c" structures)" != "$st" ] || [ "$(num "$c" good)" != "$st" ] || [ "$(num "$c" bad)" != 0 ] || [ "$(num "$c" unfinished)" != 0 ]; then why="solver-checker-counts"
  elif [ "$SLEAVES" = 0 ]; then :                     # sample of a plain run with -m: the solver digests leaves it then skips
  elif [ -z "$(num "$chk" leafdigest)" ] || [ "$(num "$c" leaves)" != "$(num "$chk" leaves)" ] || [ "$(num "$c" leafdigest)" != "$(num "$chk" leafdigest)" ] || [ "$(num "$c" leaves)" != "$st" ]; then why="solver-checker-read-other-leaves"
  fi
  if [ -n "$why" ]; then :
  elif [ "$ccl" != "$nc" ] || [ "$ncc" != "$nc" ]; then why="solver-checker-candidates($ccl,$ncc,solver:$nc)"
  elif { [ "$rc2" = 10 ] && [ "$nc" = 0 ]; } || { [ "$rc2" = 0 ] && [ "$nc" != 0 ]; }; then why="solver-checker-candidate-code"
  fi
fi
if [ -z "$why" ] && [ "$ECERT" = 1 ]; then
  c=$(grep -a '^ACCEPTED ' $t/echk | tail -n 1)
  if [ "$rc3" != 0 ]; then why="enum-checker-rc=$rc3"
  elif [ -z "$c" ]; then why="enum-checker-no-line"
  else for k in s splitnodes splitdigest leaves leafdigest; do [ -n "$(num "$chk" $k)" ] && [ "$(num "$chk" $k)" = "$(num "$c" $k)" ] || why="enum-checker-differs($k)"; done
       [ "$(num "$c" leaves)" = "$st" ] || why="enum-checker-leaves"
  fi
fi
if [ -n "$why" ] && [ "${nc:-0}" != 0 ] && [ "$nc" != 0 ]; then cat $t/out >> res/CANDIDATES-OF-FAILED-TRIES 2>/dev/null; fi   # never lose a printed candidate
if [ -n "$why" ]; then
  kind=fail; { [ $rc = 124 ] || [ $rc = 137 ]; } && [ $wall -ge $((lim - 1)) ] && [ -z "$early" ] && kind=timeout
  say=$(for f in schk.err schk echk.err echk; do [ -s $t/$f ] && { tail -n 1 $t/$f | cut -c1-70; break; }; done)
  try $kind "why=$why rc=$rc/$rc2/$rc3 wall=$wall last=$(echo "${last:0:50} | checker: $say" | tr -c 'A-Za-z0-9=/:| \n' '?')"
  exit 0
fi
[ "$SCERT" = 1 ] || : > $t/schk; [ "$ECERT" = 1 ] || : > $t/echk
JOB="$L $i $P | ${CMD#$SOLVER }"       # without the path of the binary: a build with log hooks must give the same fingerprint
fp=$("$H/fp.sh" "$JOB" $t/err $t/out) && [ ${#fp} = 64 ] || { try fail "why=fingerprint"; exit 0; }
h() { sha256sum < "$1" | cut -c1-64; }
times > $t/tm; cpu=$(tail -n 1 $t/tm | tr ' ' '+')
{ echo "layer=$L"; echo "part=$i"; echo "parts=$P"; echo "cmd=$CMD"; echo "rc=$rc/$rc2/$rc3"; echo "structures=$st"; echo "candidates=$nc"
  echo "chk=s=$(num "$chk" s) splitnodes=$(num "$chk" splitnodes) splitdigest=$(num "$chk" splitdigest) leaves=$(num "$chk" leaves) leafdigest=$(num "$chk" leafdigest)"
  echo "fp=$fp"; echo "err=$(h $t/err)"; echo "out=$(h $t/out)"; echo "schk=$(h $t/schk)"; echo "echk=$(h $t/echk)"; echo "sums=$SUMS"
  echo "rung=$rung"; echo "limit=$lim"; echo "wall=$wall"; echo "cpu=$cpu"; echo "host=$(hostname)"; echo "at=$(date -Is)"; echo "end=1"; } > $t/rec || { try fail "why=write"; exit 0; }
# a full disk must not give a result: every file is compared after the copy; the record comes last
for e in err out schk echk; do
  cp $t/$e $r.$e.tmp && cmp -s $t/$e $r.$e.tmp && mv $r.$e.tmp $r.$e || { for x in err out schk echk; do rm -f $r.$x.tmp $r.$x; done; try fail "why=write"; exit 0; }
done
cp $t/rec $r.rec.tmp && cmp -s $t/rec $r.rec.tmp && mv $r.rec.tmp $r.rec || { rm -f $r.rec.tmp; try fail "why=write"; }
exit 0
