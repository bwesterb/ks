"""Cone family: n rays equally spaced on a cone, n not divisible by 3, k = n // 3.
Rays i and i+k, i+k+1 are within tolerance eps(n) of orthogonal; the n triangles {i, i+k, i+2k+1}
(n = 3k+1) cover every ray three times, so no 010-colouring exists (3 does not divide n).
Checks: closed form against the configuration, uncolourability by search, optimiser against closed form."""
import sys; sys.argv = ['x']
from eps import *
from math import cos, pi, sqrt
def cone(n):
    k = n // 3
    c1, c2 = cos(2 * pi * k / n), cos(2 * pi * (k + 1) / n)
    e = (c1 - c2) / (2 - c1 - c2); s = 2 / (2 - c1 - c2)
    U = np.array([[sqrt(s) * cos(2 * pi * i / n), sqrt(s) * np.sin(2 * pi * i / n), sqrt(1 - s)] for i in range(n)])
    G = np.abs(U @ U.T)
    E = [(i, j) for j in range(n) for i in range(j) if G[i, j] <= e + 1e-12]
    return e, E, sorted(set((j - i) % n for i, j in E) | set((i - j) % n for i, j in E))
for n in [4, 5, 7, 8, 10, 11, 13, 16, 19, 22, 25, 26, 28, 31]:
    e, E, off = cone(n)
    line = '%2d eps %.6f  n*eps %.4f  edges %d offsets %s colourable %s' % (n, e, n * e, len(E), off, colourable(n, E))
    if n in (13, 16, 25): line += '  optimiser on this graph: %.6f' % eps(n, E, 20)[0]
    print(line, flush=True)
print('limit n*eps -> pi/sqrt(3) =', pi / sqrt(3))
