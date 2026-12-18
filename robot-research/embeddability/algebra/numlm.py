import numpy as np
def solve(n, edges, rng, iters=80):
    E = np.array(edges)
    m = len(edges)
    X = rng.normal(size=(n, 3))
    X /= np.linalg.norm(X, axis=1)[:, None]
    lam = 1e-2
    ar = np.arange(m)

    def res(X):
        return np.concatenate([np.sum(X[E[:, 0]] * X[E[:, 1]], axis=1),
                               np.sum(X * X, axis=1) - 1])
    r = res(X)
    f = r @ r
    for _ in range(iters):
        J = np.zeros((m + n, 3 * n))
        for c in range(3):
            J[ar, 3 * E[:, 0] + c] = X[E[:, 1], c]
            J[ar, 3 * E[:, 1] + c] = X[E[:, 0], c]
            J[m + np.arange(n), 3 * np.arange(n) + c] = 2 * X[:, c]
        A = J.T @ J
        g = J.T @ r
        while True:
            d = np.linalg.solve(A + lam * np.eye(3 * n), -g)
            X2 = X + d.reshape(n, 3)
            r2 = res(X2)
            f2 = r2 @ r2
            if f2 < f:
                X, r, f = X2, r2, f2
                lam = max(lam / 3, 1e-12)
                break
            lam *= 4
            if lam > 1e8:
                return f, X
        if f < 1e-26:
            break
    return f, X


def mincross(X):
    X = X / np.linalg.norm(X, axis=1)[:, None]
    G = np.abs(X @ X.T)
    np.fill_diagonal(G, 0)
    return float(np.sqrt(max(0.0, 1 - G.max() ** 2)))


