"""Cross-check 080c §4 against the earlier degree and pattern tests."""
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'base-types'))
import blocked_candidates as b

out = defaultdict(list)
for i,h in enumerate(b.family(29),1):
    if i in (21,22) or any(sum(len(h[x])-1 for x in t)>1 for t in h if len(t)==3):
        continue  # 066f
    bound = max(26, next(b.allowed(29,h,True))[0])
    if i in (26,30):
        bound = max(27,bound)  # 066g
    out[bound].append(i)
for lower,lines in sorted(out.items()):
    print(lower,lines)
assert sum(map(len,out.values())) == 31
assert out[27] == [26,30,31,32,33,40,41,44,48,50,51]
assert out[28] == [45,49,52,53]
assert len(out[26]) == 16
