"""extra-pairs.py : largest sum of blames under the take-over rule for three loose bases and four bow-ties, by the number E of
extra right angles.  Below 1: impossible.  Uses the certified table ../few-bases/greedy-table-safe.json.  Round 35."""
import json, os
from itertools import combinations_with_replacement as cwr
t = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../few-bases/greedy-table-safe.json')))
G = {tuple(sorted(map(int, k.replace('inf', '7').split(',')))): v for k, v in t.items()}; M = 7; N = 92   # 7: seven or more extra right angles at a ray
g = lambda *k: 0 if 0 in k else G[tuple(sorted(k))]
loose, bow = [-1] * N, [-1] * N
for k in cwr(range(M + 1), 3): loose[sum(k)] = max(loose[sum(k)], g(*k))
for c in range(M + 1):
    h = [-1] * (2 * M + 1)
    for a in range(M + 1):
        for b in range(M + 1): h[a + b] = max(h[a + b], g(a, b, c))
    for i in range(2 * M + 1):
        for j in range(2 * M + 1): bow[c + i + j] = max(bow[c + i + j], h[i] + h[j])
top = lambda a: [max(a[:i + 1]) for i in range(N)]   # fewer right angles never mean more blame
loose, bow = top(loose), top(bow)
S = [0] + [-1] * (N - 1)
for u in [loose] * 3 + [bow] * 4: S = [max([u[i] + S[s - i] for i in range(s + 1) if u[i] >= 0 and S[s - i] >= 0] or [-1]) for s in range(N)]
for E in range(24, 37): print('E = %d: %.4f' % (E, S[2 * E]), 'impossible' if S[2 * E] < 1 else 'open')
