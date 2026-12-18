import numpy as np
def numembed(n, edges, tries=200, seed=0, tol=1e-9, par=1e-3):
    """Levenberg-Marquardt search for unit vectors with adjacent ones orthogonal.
    Returns (best_min_sin, vectors) of the best non-degenerate exact solution found, or (0, None)."""
    rng = np.random.default_rng(seed)
    E = np.array(edges, dtype=int).reshape(-1, 2)
    m = len(E)
    best = (0.0, None)
    iu = np.triu_indices(n, 1)
    for t in range(tries):
        x = rng.normal(size=(n, 3)); x /= np.linalg.norm(x, axis=1)[:, None]
        lam = 1e-2
        def res(x):
            return np.concatenate([np.einsum('ij,ij->i', x[E[:, 0]], x[E[:, 1]]), (x * x).sum(1) - 1])
        r = res(x); f = r @ r
        for it in range(200):
            J = np.zeros((m + n, 3 * n))
            for c in range(3):
                J[np.arange(m), 3 * E[:, 0] + c] = x[E[:, 1], c]
                J[np.arange(m), 3 * E[:, 1] + c] = x[E[:, 0], c]
                J[m + np.arange(n), 3 * np.arange(n) + c] = 2 * x[:, c]
            A = J.T @ J; g = J.T @ r
            while True:
                d = np.linalg.solve(A + lam * np.eye(3 * n), -g)
                x2 = x + d.reshape(n, 3); r2 = res(x2); f2 = r2 @ r2
                if f2 < f: x, r, f = x2, r2, f2; lam = max(lam / 3, 1e-12); break
                lam *= 4
                if lam > 1e8: break
            if f < tol * tol or lam > 1e8: break
        if f < 1e-16:
            G = np.abs(x @ x.T)[iu]
            s = np.sqrt(max(0.0, 1 - G.max() ** 2)) if n > 1 else 1.0
            if s > best[0]: best = (s, x.copy())
            if s > 0.05: break
    return best
if __name__ == '__main__':
    import sys, time
    from kslib import g6dec
    for l in sys.stdin:
        g = l.split()[-1]; n, e = g6dec(g)
        t = time.time(); s, x = numembed(n, e, int(sys.argv[1]) if len(sys.argv) > 1 else 200)
        print(g, 'minsin=%.4g' % s, '%.1fs' % (time.time() - t)); sys.stdout.flush()
