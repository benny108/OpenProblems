"""Finite trace minimax completion slowdown. Bin Huang, OpenAI Codex assisted."""
from functools import lru_cache
from itertools import product
from fractions import Fraction
from math import inf


def solve(arrivals, worlds, B, c0=1, c1=1, zero=False):
    """A world is a tuple of rows of (increment, pause) pairs, as in schedule.py.
    Use the same fixed arrivals and unknown rows, and measure time from zero.
    zero restricts the online side alone. No drain condition is imposed.
    """
    n = len(arrivals)
    if not n or not worlds or any(type(x)!=int or x<0 for x in (*arrivals,B,c0,c1)) or not c1:
        raise ValueError
    for rows in worlds:
        if len(rows)!=n or any(not row or sum(d for d,_ in row)>B for row in rows):
            raise ValueError
        if any(type(d)!=int or type(z)!=int or d<=0 or z<0 for row in rows for d,z in row):
            raise ValueError
    def standalone(i,row):
        return arrivals[i]+sum(c1*d for d,_ in row)+sum(z for _,z in row[:-1])
    upper = [sum(standalone(i,row) for i,row in enumerate(rows)) for rows in worlds]
    opt = []

    @lru_cache(None)
    def visit(ids,now,hist,live,offline):
        if any(now>(upper[j] if offline else n*opt[j]) for j in ids):
            return inf,None
        groups = {}
        for j in ids:
            obs = []
            for a,h,row in zip(arrivals,hist,worlds[j]):
                k = len(h)
                start = a if not k else h[-1]+row[k-1][1]
                obs.append(-1 if k==len(row) else row[k][0] if start<=now else 0)
            groups.setdefault(tuple(obs),[]).append(j)
        worst,tree = 0,{}
        for obs,group in groups.items():
            if max(obs)==-1:
                val = now if offline else max(Fraction(now,opt[j]) for j in group)
                tree[obs] = None
                worst = max(worst,val)
                continue
            resident = tuple(i for i in live if obs[i]!=-1)
            prefix = [sum(x for x,_ in row[:len(h)]) for row,h in zip(worlds[group[0]],hist)]
            best = inf
            for i,d in enumerate(obs):
                if d<=0:
                    continue
                others = [k for k in resident if k!=i]
                for flags in product((0,) if zero and not offline else (0,1),repeat=len(others)):
                    drop = tuple(k for k,f in zip(others,flags) if f)
                    keep = tuple(k for k in others if k not in drop)
                    if sum(prefix[k] for k in keep)+prefix[i]+d>B:
                        continue
                    dt = c1*d
                    if prefix[i] and i not in resident:
                        dt += c0+c1*prefix[i]
                    h = list(hist)
                    h[i] += (now+dt,)
                    v,child = visit(tuple(group),now+dt,tuple(h),tuple(sorted((*keep,i))),offline)
                    if v<best:
                        best,tree[obs] = v,(i,drop,child)
            # With no pending release, idling reveals nothing. For other
            # states even a clairvoyant waiter pays all remaining delta work.
            if 0 in obs:
                floor = 0
                for j in group:
                    left = sum(d for row,h in zip(worlds[j],hist) for d,_ in row[len(h):])
                    ticks = now+1+c1*left
                    floor = max(floor,ticks if offline else Fraction(ticks,opt[j]))
                if floor<best:
                    v,child = visit(tuple(group),now+1,hist,resident,offline)
                    if v<best:
                        best,tree[obs] = v,(None,(),child)
            if best==inf:
                return inf,None
            worst = max(worst,best)
        return worst,tree

    start = (0,((),)*n,())
    for j in range(len(worlds)):
        opt.append(visit((j,),*start,True)[0])
    ratio,tree = visit(tuple(range(len(worlds))),*start,False)
    return ratio,tree,tuple(opt)
