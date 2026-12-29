"""Conditional expected accuracy certificates. Run with python3 verify.py."""
from fractions import Fraction as R
from itertools import product
import numpy as np
from scipy.optimize import linprog


def lower(c, H, lo, hi):
    """c[t,y] includes normalization. H rows flatten (round,label)."""
    T, m = c.shape
    D = np.vstack((H, -H))
    h = np.r_[hi, -lo]
    out = linprog(c.ravel(), A_ub=D, b_ub=h,
                  A_eq=np.kron(np.eye(T), np.ones(m)), b_eq=np.ones(T),
                  bounds=(0, None), method="highs")
    if not out.success:
        raise ValueError(out.message)
    z = np.maximum(0, -out.ineqlin.marginals)
    cert = (c.ravel() + D.T @ z).reshape(T, m).min(axis=1).sum() - h @ z
    assert abs(cert - out.fun) < 1e-8
    return cert


def fair(f, votes):
    n, T = votes.shape
    u = (votes == f).sum(axis=1)
    for mask in range(1, 1 << n):
        group = [i for i in range(n) if mask >> i & 1]
        threshold = sum(max(np.bincount(col)) for col in votes[group].T) // n
        if max(u[group]) < threshold:
            return False
    return True


if __name__ == "__main__":
    votes = np.array([[0]*5]*3 + [[1]*5]*2)
    schedules = [f for f in product(range(2), repeat=5) if fair(f, votes)]
    assert len(schedules) == 10 and all(sum(f) == 2 for f in schedules)
    assert all(sum(f[t] for f in schedules) == 4 for t in range(5))
    x = np.eye(3)[schedules].mean(axis=0)
    B = np.eye(3)[votes[0]]
    H = np.array([B.ravel(), np.tile([0, 0, 1], 5)]) / 5
    lo, hi = np.array([.30, 0]), np.array([.35, .05])
    s = R(2, 5)
    l, u, v = R(3, 10), R(7, 20), R(1, 20)
    A = (1-2*s)*l + s*(1-v)
    G = s*(1-2*u-v)
    assert A == R(11, 25) and G == R(1, 10)
    for c, exact in [(x, A), (x-B, G)]:
        value = lower(c/5, H, lo, hi)
        assert abs(value-float(exact)) < 1e-9
        print("LP", round(value, 8), "exact", exact)
    for f in schedules:
        assert abs(lower(np.eye(3)[list(f)]/5, H, lo, hi)) < 1e-9
        q = [(R(7,8), 0, R(1,8)) if y else (0, 1, 0) for y in f]
        assert sum(p[0] for p in q)/5 == u and sum(p[2] for p in q)/5 == v
        assert all(p[y] == 0 for p,y in zip(q,f))
    print("32 schedules, 31 groups, 10 fair schedules, all checks passed")
