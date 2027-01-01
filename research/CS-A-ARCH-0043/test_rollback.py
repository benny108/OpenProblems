"""Exhaustive reference tests for rollback.py."""
from fractions import Fraction as F
from itertools import combinations, product
from rollback import geometric, tree


def choices(n, m):
    for i in range(m):
        for tail in combinations(range(1, n), i):
            yield (0,) + tail


def check_geom():
    tests = 0
    for k in range(1, 10):
        for m, q, fee in product(range(1, k+1), [F(1,5), F(1,2), F(9,10)],
                                 [F(1,100), F(1,4), F(2)]):
            weights = [q**i for i in range(k+1)]
            def score(c):
                return fee*len(c) + sum(w*(i-max(a for a in c if a <= i))
                                        for i,w in enumerate(weights))/sum(weights)
            val, cuts = geometric(k,m,q,fee)
            assert cuts in choices(k+1,m)
            assert val == score(cuts) == min(map(score,choices(k+1,m)))
            tests += 1
    return tests


def check_tree():
    tests = 0
    for n in range(1, 7):
        for tail in product(*(range(i) for i in range(1,n))):
            par = (-1,) + tail
            leaves = set(range(n))-set(par)
            for m, fee in product(range(1,n+1), [F(1,3), F(3,2), F(3)]):
                def time(c,v):
                    t = fee*len(c)
                    while v not in c:
                        t += 1
                        v = par[v]
                    return t
                plans = list(choices(n,m))
                opt = {v:min(time(c,v) for c in plans) for v in leaves}
                for ratio in (False,True):
                    def score(c):
                        return max(time(c,v)/(opt[v] if ratio else 1) for v in leaves)
                    val, cuts = tree(par,m,fee,ratio)
                    assert cuts in plans
                    assert val == score(cuts) == min(map(score,plans)),(par,m,fee,ratio,cuts)
                    tests += 1
    return tests


if __name__ == '__main__':
    print(check_geom(), check_tree())
