"""Exact finite-family quantile designs. Bin Huang (@benny108), Codex assisted."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import ceil


def design(rows,k,delta):
    rows = tuple(tuple(F(str(x)) for x in row) for row in rows)
    delta = F(str(delta))
    if not rows or not 0<delta<1:
        raise ValueError
    n = len(rows[0])
    if not 1<=k<n or any(len(row)!=n or any(not 0<=x<=1 for x in row) for row in rows):
        raise ValueError
    q = ceil((1-delta)*(n-k))
    budget = n-k-q
    best = None
    for K in combinations(range(n),k):
        U = tuple(i for i in range(n) if i not in K)
        fibers = {}
        for h,row in enumerate(rows):
            fibers.setdefault(tuple(row[i] for i in K),[]).append(h)
        edges = [(abs(rows[h][i]-rows[g][i])/2,h,g,i)
                 for ids in fibers.values() for h,g in combinations(ids,2) for i in U]
        edges.sort(reverse=True)
        radii = sorted({F(0)}|{e[0] for e in edges})

        def feasible(e):
            @lru_cache(None)
            def search(dropped):
                for gap,h,g,i in edges:
                    if gap<=e:
                        break
                    bit = 1<<i
                    if (dropped[h]|dropped[g])&bit:
                        continue
                    for j in (h,g):
                        if bin(dropped[j]).count('1')<budget:
                            state = list(dropped)
                            state[j] |= bit
                            answer = search(tuple(state))
                            if answer is not None:
                                return answer
                    return None
                return dropped
            out = search((0,)*len(rows))
            search.cache_clear()
            return out

        lo,hi = 0,len(radii)-1
        while lo<hi:
            mid = (lo+hi)//2
            if feasible(radii[mid]) is None:
                lo = mid+1
            else:
                hi = mid
        e = radii[lo]
        if best is not None and best[0]<=e:
            continue
        dropped = feasible(e)
        table = {}
        for obs,ids in fibers.items():
            preds = {}
            for i in U:
                values = [rows[h][i] for h in ids if not (dropped[h]>>i)&1]
                preds[i] = (min(values)+max(values))/2 if values else F(1,2)
            table[obs] = preds
        best = e,K,table
        if e==0:
            break
    return best


def threshold(rows,eps,delta):
    rows = tuple(tuple(r) for r in rows)
    for k in range(1,len(rows[0])):
        ans = design(rows,k,delta)
        if ans[0]<=F(str(eps)):
            return k,ans
    return None
