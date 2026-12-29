"""Symbolic identities for the critical cancellation bounds. Requires SymPy."""
from sympy import Rational, diff, exp, limit, oo, simplify, sqrt, symbols


def check():
    u, t, k, c, v, x, g, s = symbols("u t k c v x g s", positive=True)
    half = Rational(1, 2)
    # Worst normal tail at the minimum admissible variance for u < c <= k.
    z = (u - c) / sqrt(1 - u / k)
    dz = (2*k - u - c) / (2*k * (1 - u/k)**(3*half))
    assert simplify(diff(z, u) - dz) == 0

    # A variance correction when k = c.
    lower = (1 - v/g) * c * sqrt(g) / (1 - c/sqrt(g))
    assert simplify(lower - c*sqrt(g) - (c*c - c*v/sqrt(g))/(1 - c/sqrt(g))) == 0

    # In the tie construction, 1 - gamma tends to x - 1/2.
    miss = (1 - x/g)**g + (x - half)*x*(1 - x/g)**(g-1)
    curve = exp(-x) * (1 + x*x - x/2)
    assert simplify(limit(miss, g, oo) - curve) == 0
    assert simplify(diff(curve, x) + exp(-x)*(x - 1)*(x - 3*half)) == 0
    assert simplify(curve.subs(x, 1) - 3*half*exp(-1)) == 0

    # Gaussian smoothing with c = t sqrt(1+s^2).
    lower_z = (t - c*sqrt(1 + s*s))/s
    assert simplify((lower_z + sqrt(c*c - t*t)).subs(c, t*sqrt(1+s*s))) == 0
    print("Critical cancellation identities passed")


if __name__ == "__main__":
    check()
