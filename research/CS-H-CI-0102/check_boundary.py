"""Appendix H. Exact finite checks without data, simulation or floating point."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import prod, comb

ONE = F(1)


def require(ok):
    if not ok:
        raise ArithmeticError("Boundary check failed")


def law(t):
    return [prod(((1 + z*v)/2 for z, v in zip(y, t)), start=ONE)
            for y in product((-1, 1), repeat=len(t))]


def mix(t):
    p = law(t)
    return [(u+v)/2 for u, v in zip(p, reversed(p))]


def chi(p, q):
    require(all(y or not x for x, y in zip(p, q)))
    return sum(((x-y)**2/y for x, y in zip(p, q) if y), F(0))


def check(pairs):
    e, d = zip(*pairs)
    n = len(e)
    r = [a-b for a, b in zip(d, e)]
    v = [1-u*u for u in e]
    S = sum(t*t for t in d)
    disc = [min(ONE, S-t*t) for t in d]
    D = sum(a*a*b for a, b in zip(r, disc))
    B = [prod(v[:i]+v[i+1:], start=ONE) for i in range(n)]
    c = min([F(1, 2)] + [max(u, b) for u, b in zip(v, B) if u])
    P, R = mix(d), mix(e)
    if S <= F(1, 2):
        require(chi(P, R) <= 6*D and chi(R, P) <= 6*D)
        return "small"
    if max(d) <= F(1, 2):
        for t in (d, e):
            require(sum(y*y/(1-z*z) for y,z in zip(r,t)) <= 6*D)
    exceptions = [i for i in range(n) if 0 < v[i] < c]
    require(len(exceptions) <= 1)
    k = exceptions[0] if exceptions else d.index(max(d))
    M = mix(tuple(d[i] if i == k else e[i] for i in range(n)))
    require(all(not p or m for p, m in zip(P, M)))
    cost = chi(M, R)
    others = e[:k]+e[k+1:]
    positive = law(others)
    negative = positive[::-1]
    posterior = [((x+y)/2, (x-y)/(x+y))
                 for x, y in zip(positive, negative) if x+y]
    require(sum(q*t*t for q, t in posterior) <= 1-B[k] <= disc[k])
    if v[k]:
        require(cost == sum(q*(r[k]*t)**2/(1-(e[k]*t)**2) for q, t in posterior))
        require(cost*v[k] <= r[k]**2*disc[k])
    else:
        require(cost == 0 and M == R)
    if B[k]:
        info = chi(positive, negative)
        require(info == 4*sum(q*t*t/(1-t*t) for q, t in posterior))
        require(info == prod(((1+3*t*t)/(1-t*t) for t in others), start=ONE)-1)
        require(cost*B[k]**4 <= r[k]**2*disc[k])
    upper = cost + 2*sum(r[i]**2/v[i] for i in range(n) if i != k and v[i])
    require(upper <= max(8/c, c**-4)*D)
    # Monotone direction predictor, tied scores contribute zero.
    pred = [int(x > y)-int(x < y) for x, y in zip(positive, negative)]
    m = sum(a*b for a, b in zip(positive, pred))
    require((1-m)**2 <= B[k])
    def expect(t):
        return sum(a*b for a, b in zip(law(t), pred))
    for t in product(*[set((-z, z)) for z in others]):
        require(abs(expect(t)) <= m)
    for t in product(*[set((z, ONE)) for z in others]):
        require(expect(t) >= m)
    if exceptions:
        return "exceptional"
    return "saturated" if not v[k] else "regular"


def example():
    # m = k^2 leaves of cap and target 1/2, k^3 groups. Cap of the
    # remaining coordinate is 1-1/m and its target is 1. Reject when
    # every predicted direction agrees with the remaining coordinate.
    # Bound the null by its independent cap product and
    # the alternative miss by the union bound, with fair ties.
    for k in (4, 8, 16, 32):
        m, G = k*k, k**3
        a = ONE/m
        err = F(sum(comb(m, i)*3**i*(1 if 2*i == m else 2)
                    for i in range(m//2+1)), 2*4**m)
        null = (1-a/2)**G
        # For the smallest design use the exact complement because
        # the union bound on the miss probability exceeds one.
        bound = null + (1-(1-err)**G if k == 4 else G*err)
        require(G*a*a == ONE/k)
        require(bound < F(1,k) if k >= 8 else bound < 1)
        if m == 64:
            require(G == 512 and bound < F(23,1000))
        print("m", m, "groups", G, "D", ONE/k,
              "risk upper (ceil, units 1e-9)", -((-bound*10**9)//1))


if __name__ == "__main__":
    values = [(F(x), F(y)) for x, y in [
        ("0", ".1"), (".25", ".25"), (".25", ".5"), (".5", ".75"),
        (".5", "1"), (".9", ".95"), (".99", "1"), ("1", "1")]]
    counts = {}
    for n in range(1, 5):
        for g in combinations_with_replacement(values, n):
            key = check(g)
            counts[key] = counts.get(key, 0)+1
    require(sum(counts.values()) == 494 and len(counts) == 4)
    print("Group designs", counts)
    example()
