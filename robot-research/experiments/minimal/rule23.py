"""orthogonal pairs - bases - rays of every real critical set and candidate; the counts are in
writeup/figures/data.json (rule23: [rays, value, number of graphs]).  Reads the raw sets, which are not in the repository."""
import sys, numpy as np
from collections import Counter
d = np.load(sys.argv[1], allow_pickle=True)                        # real46.npz: one array of rays per set
C = Counter()
for k in d.files:
    V = np.array(d[k], float); V /= np.linalg.norm(V, axis=1)[:, None]; M = (abs(V @ V.T) < 1e-9).astype(int)
    C[len(V), int(M.sum() // 2 - np.trace(M @ M @ M) // 6 - len(V))] += 1
for (n, v), c in sorted(C.items()): print(n, v, c)
