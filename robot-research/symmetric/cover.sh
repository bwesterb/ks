#!/bin/bash
# cover.sh n : which cycle types (p, F) are done for order n
n=$1
for P in 2 3 5 7 11 13 17 19 23 29; do
  line="p=$P:"
  for F in $(seq 0 $((n-P))); do
    [ $(( (n-F)%P )) = 0 ] || continue
    c=$(( (n-F)/P ))
    if [ -f runs/$n.$P.$F.err ] && grep -q structures= runs/$n.$P.$F.err && ! grep -q TIMEOUT runs/$n.$P.$F.err; then s=ok
    elif ls runs/$n.$P.$F.p0.err >/dev/null 2>&1; then
      k=$(ls runs/$n.$P.$F.p*.err | wc -l); d=$(grep -l structures= runs/$n.$P.$F.p*.err | wc -l); tot=$(grep -o "part=[0-9]*/[0-9]*" runs/$n.$P.$F.p0.err | head -1 | cut -d/ -f2)
      if [ "$d" = "$tot" ] && ! grep -q TIMEOUT runs/$n.$P.$F.p*.err; then s=ok; else s="PARTIAL($d/$tot)"; fi
    elif [ $c = 1 ] && [ $P -le 7 ] && [ $P -ge 3 ]; then s=lemma
    elif [ $c = 2 ] && [ $P = 3 ]; then s=lemma
    elif [ $c -le 2 ] && [ $P = 2 ]; then s=lemma
    else s=MISSING; fi
    line="$line F=$F:$s"
  done
  echo "$line"
done
