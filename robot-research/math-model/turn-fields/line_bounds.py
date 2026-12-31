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
    if i in (26,30,39,43,46,47):
        bound = max(27,bound)  # 066g, 066e
    if i in (33,41,44,51):
        bound = max(28,bound)  # 066h
    if i in (45,52,53):
        bound = max(29,bound)  # 066h
    out[bound].append(i)
for lower,lines in sorted(out.items()):
    print(lower,lines)
assert sum(map(len,out.values())) == 31
assert out[27] == [26,30,31,32,39,40,43,46,47,48,50]
assert out[28] == [33,41,44,49,51]
assert out[29] == [45,52,53]
assert len(out[26]) == 12
