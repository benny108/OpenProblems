"""Exact finite-scenario deterministic minimax scheduler. Bin Huang, Codex assisted."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil, inf


def plan(arrivals, scenarios, buy, base, batch, q=1, limits=(inf,inf)):
    """Known arrivals and lengths. Observe head cost of every ready tenant.
    Return worst slowdown, observation policy tree and offline elapsed times.
    """
    n = len(arrivals)
    q = F(str(q))
    if not (n and scenarios and n==len(buy) and 0<q<=1 and 1<=batch<=len(base)):
        raise ValueError
    end = tuple(map(len, scenarios[0]))
    if len(end)!=n or min(end)<1 or any(tuple(map(len,s))!=end for s in scenarios):
        raise ValueError
    if any(type(x)!=int or x<0 for s in scenarios for row in s for x in row):
        raise ValueError
    if any(type(x)!=int or x<0 for x in arrivals) or any(type(x)!=int or x<=0 for x in (*buy,*base)):
        raise ValueError
    allowed = tuple(size-ceil(q*size) for size in (n,sum(end)-n))
    origin = min(arrivals)
    benchmarks = []

    @lru_cache(None)
    def solve(ids,pos,mask,clock,last,miss,offline):
        if any(x>y for x,y in zip(miss,allowed)):
            return inf, None
        if pos==end:
            cost = clock-origin
            return (cost if offline else max(F(cost,benchmarks[i]) for i in ids)), None
        active = [i for i in range(n) if pos[i]<end[i]]
        now = max(clock,min(arrivals[i] for i in active))
        ready = tuple(i for i in active if arrivals[i]<=now)
        groups = {}
        for j in ids:
            obs = tuple(scenarios[j][i][pos[i]] for i in ready)
            groups.setdefault(obs,[]).append(j)
        tree = {}
        worst = 0
        for obs,group in groups.items():
            fee = dict(zip(ready,obs))
            best = inf
            for size in range(1,min(batch,len(ready))+1):
                for team in combinations(ready,size):
                    cold = [i for i in team if not mask>>i&1]
                    for bits in product((0,1),repeat=len(cold)):
                        copy = tuple(i for i,b in zip(cold,bits) if b)
                        t = now+base[size-1]+sum(buy[i] if i in copy else fee[i] for i in cold)
                        count = list(miss)
                        for i in team:
                            metric = int(pos[i]>0)
                            count[metric] += t-last[i]>limits[metric]
                        value,child = solve(tuple(group),
                            tuple(p+(i in team) for i,p in enumerate(pos)),
                            mask | sum(1<<i for i in copy),t,
                            tuple(t if i in team else last[i] for i in range(n)),tuple(count),offline)
                        if value<best:
                            best = value
                            tree[obs] = (team,copy,child)
            if best==inf:
                return inf,None
            worst = max(worst,best)
        return worst,tree

    start = ((0,)*n,0,origin,tuple(arrivals),(0,0))
    for j in range(len(scenarios)):
        opt,_ = solve((j,),*start,True)
        if opt==inf:
            raise ValueError("offline SLO infeasible",j)
        benchmarks.append(opt)
    value,tree = solve(tuple(range(len(scenarios))),*start,False)
    return value,tree,tuple(benchmarks)
