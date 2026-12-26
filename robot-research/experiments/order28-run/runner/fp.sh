#!/bin/bash
# fp.sh JOBLINE ERR OUT : fingerprint = sha256 over the job, the counters that do not depend on the machine and the sorted CAND lines
# (after A/wave/C4/runner/fp.sh; final.py computes the same with its own code).  Prints nothing and returns 1 if a step fails.
set -o pipefail
c=$(LC_ALL=C sort "$3") || exit 1
h=$({ echo "$1"; grep -aE '^(FOUR|WORK|FRAME|PICK|ANCHORS|RING|REQ|CHK|n=)' "$2" | sed -E 's/ (time|Gcycles)=[0-9.]+//g' || exit 1; [ -z "$c" ] || echo "$c"; } | sha256sum) || exit 1
echo ${h:0:64}
