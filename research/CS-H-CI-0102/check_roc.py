"""Deterministic unit checks. No audit data, sampling or third-party packages."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
import folded_roc
from folded_roc import FoldedROC


def signs(means):
    row = defaultdict(F)
    for z in product((-1, 1), repeat=len(means)):
        row[abs(sum(z))] += prod((1+s*t)/2 for s, t in zip(z, means))
    return row


def joint(blocks):
    rows = [signs(ts) for ts in blocks]
    return {k: prod(row[j] for row, j in zip(rows, k)) for k in product(*rows)}


def oracle(p, r):
    # Enumerate all count vectors and compute the uncompressed test directly.
    ties = defaultdict(F)
    for k, x in p.items():
        if x:
            ties[r[k]/x] += x
        else:
            assert r[k] == 0
    low = {}
    a = b = F(0)
    curve = [(a, b)]
    for value in sorted(ties, reverse=True):
        low[value] = a, a+ties[value]
        a += ties[value]
        b += ties[value]*value
        curve.append((a, b))
    assert a == b == 1
    return tuple(curve), {k: low[r[k]/x] for k, x in p.items() if x}


def vertices(group, alt):
    if alt:
        for t in product(*[(d, F(1)) for _, d in group]):
            yield t
            yield tuple(-x for x in t)
    else:
        yield from product(*[(-e, e) for e, _ in group])


def check(groups, corners=False):
    groups = [[(F(e), F(d)) for e, d in g] for g in groups]
    p, r = (joint([[x[j] for x in g] for g in groups]) for j in range(2))
    truth, bins = oracle(p, r)
    exact = FoldedROC(groups)
    assert exact.roc == truth and exact.factor == 1
    assert all(exact.p_interval(k) == v for k, v in bins.items())
    n = 0
    for budget in (F(0), F(1, 3), F(1)):
        plan = FoldedROC(groups, budget)
        assert 1 <= plan.factor <= 1+budget
        levels = sorted({a for a, _ in plan.roc + truth})
        # Curves and both inequalities are affine between successive knots.
        for a in levels:
            best, _ = exact.power_bounds(a)
            b, hi = plan.power_bounds(a)
            assert b <= best <= hi <= 1
            assert best-a <= plan.factor*(b-a)
            assert 1-b <= plan.factor*(1-best)
        # Check endpoint masses without using the transition probabilities.
        hit = defaultdict(F)
        size = defaultdict(F)
        for k in p:
            v = plan.p_interval(k)
            for j, m in enumerate(plan.sizes):
                if k[j] < m:
                    h = k[:j]+(k[j]+2,)+k[j+1:]
                    assert plan.p_interval(h)[1] <= v[0] or plan.p_interval(h) == v
            size[v] += p[k]
            hit[v] += r[k]
        for (a, x), (b, y) in zip(plan.roc, plan.roc[1:]):
            assert size[a, b] == b-a and hit[a, b] == y-x
        if corners:
            for alt in (False, True):
                for t in product(*(vertices(g, alt) for g in groups)):
                    law = joint(t)
                    for a, b in plan.roc:
                        prob = sum(w*plan.rejection_probability(k, a) for k, w in law.items())
                        assert prob >= b if alt else prob <= a
        n += len(levels)
    return n, plan


def main():
    cases = [
        [[(0, 1)]],
        [[(1, 1), (1, 1), (1, 1)], [(0, 1), (0, 1)]],
        [[(0, '1/3'), ('1/3', '1/3')], [('1/2', 1)]],
        [[('3/4', '1/4'), (0, '7/8'), ('1/4', '1/3')], [(0, '1/3'), (0, 1)]],
        [[(0, '1/2')]*2]*3,
        [[(0, '1/1000000000000000000000000000000')]*2],
        [[(0, F(j, 41))]*2 for j in range(1, 8)],
        [[(0, F(j, 27))]*8 for j in (1, 3, 5)],
        [[(0, F(j, 35))]*6 for j in (1, 3, 4)] + [[(0, 1)]*2]
    ]
    count = 0
    compressed = lost = before_last = False
    for i, groups in enumerate(cases):
        n, plan = check(groups, corners=i < 5)
        count += n
        widths = FoldedROC(groups).widths
        compressed |= plan.widths[-1] < widths[-1]
        before_last |= any(a < b for a, b in zip(plan.widths[:-1], widths[:-1]))
        lost |= plan.factor > 1
    assert compressed and lost and before_last
    for args in [([],), ([[]],), ([[(1, '1/2')]],), ([[(0, 0)]],),
                 ([[(0.1, 1)]],), (cases[0], '-1/3')]:
        try:
            FoldedROC(*args)
        except (ValueError, TypeError):
            continue
        raise AssertionError(args)
    for bad in [(), (-1,), (0,), (2,), (1.0,)]:
        try:
            FoldedROC(cases[0]).p_interval(bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    # A singleton has a single tie interval [0,1]. Enumerate the exact draw
    # grid for repeated, unordered levels, including both endpoints.
    original = folded_roc.randbelow
    try:
        plan = FoldedROC(cases[0])
        levels = [F(2, 3), F(1, 4), F(2, 3), F(1), F(0)]
        for draw in range(12):
            def choose(n):
                assert n == 12
                return draw
            folded_roc.randbelow = choose
            assert plan.reject_many([1], levels) == tuple(draw < 12*a for a in levels)
    finally:
        folded_roc.randbelow = original
    print(len(cases), "designs, 3 budgets,", count, "knot checks, intermediate merges verified")


if __name__ == "__main__":
    main()
