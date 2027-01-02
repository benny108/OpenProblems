"""Exact finite-deadline lease planner. Bin Huang (@benny108), OpenAI Codex assisted."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


def trim(pool):
    best = -1
    out = {}
    for cost, gain in sorted(pool,key=lambda x:(x[0],-x[1])):
        if gain>best:
            out[cost,gain] = pool[cost,gain]
            best = gain
    return out


def mix(front, eps):
    """Return success, two policy keys, probability of the second."""
    eps = F(str(eps))
    if not 0<=eps<=1:
        raise ValueError
    choices = [(s,(r,s),(r,s),F(0)) for r,s in front if r<=eps]
    for a,b in product(front,repeat=2):
        if a[0]<eps<b[0]:
            t = (eps-a[0])/(b[0]-a[0])
            choices.append((a[1]+t*(b[1]-a[1]),a,b,t))
    return max(choices)


def policies(arrivals, scenarios, B, M, D, c0=1, c1=1, prune=True):
    """scenarios = [(probability, tuple of sessions)], each session is
    ((delta, pause_after_turn), ...). Last pause ignored. Arrival dates known.
    Return (probability ever spilled, deadline CDF) -> observation policy.
    """
    n = len(arrivals)
    if not n or not 0<M<=B or min(arrivals)<0 or D<0 or c0<0 or c1<=0:
        raise ValueError
    if any(type(x)!=int for x in (*arrivals,B,M,D,c0,c1)):
        raise ValueError
    probs = [F(str(p)) for p,_ in scenarios]
    if sum(probs)!=1 or min(probs)<=0:
        raise ValueError
    jobs = [rows for _,rows in scenarios]
    for rows in jobs:
        if len(rows)!=n:
            raise ValueError
        for row in rows:
            if not row or sum(d for d,z in row)>M or any(
                    type(d)!=int or type(z)!=int or d<1 or z<0 for d,z in row):
                raise ValueError
    stop = max(arrivals)+D
    keep = trim if prune else lambda x:x

    @lru_cache(None)
    def go(ids, now, history, resident, spilled):
        # history contains public completion timestamps only. Reconstruct
        # the observable requests without revealing sleeping finish dates.
        groups = {}
        for j in ids:
            obs = []
            for a,row,h in zip(arrivals,jobs[j],history):
                t = len(h)
                if t==len(row):
                    obs.append(-1)
                elif now >= (a if not h else h[-1]+row[t-1][1]):
                    obs.append(row[t][0])
                else:
                    obs.append(0)
            groups.setdefault(tuple(obs),[]).append(j)
        aggregate = {(F(0),F(0)): {}}
        for obs,group in groups.items():
            sample = jobs[group[0]]
            length = [sum(d for d,_ in row[:len(h)]) for row,h in zip(sample,history)]
            live = tuple(i for i in resident if obs[i]!=-1)
            if now>=stop or max(obs)==-1:
                mass = sum(probs[j] for j in group)/n
                wins = sum(x==-1 and history[i][-1]<=arrivals[i]+D
                           for i,x in enumerate(obs))
                options = {(mass*len(spilled),mass*wins): None}
            else:
                options = {}
                for i,delta in enumerate(obs):
                    if delta<=0:
                        continue
                    others = [v for v in live if v!=i]
                    for flags in product((0,1),repeat=len(others)):
                        evict = tuple(v for v,b in zip(others,flags) if b)
                        parked = tuple(v for v in others if v not in evict)
                        # All possible post-turn live sets must remain drainable.
                        y = length[i]+delta
                        sizes = [length[v] for v in parked]
                        if sum(sizes)+y>B:
                            continue
                        if any(len(history[i])+1<len(jobs[j][i]) for j in group):
                            if sum(sizes)+y-max(sizes+[y])+M>B:
                                continue
                        dt = c1*delta
                        if length[i] and i not in live:
                            dt += c0+c1*length[i]
                        h = list(history)
                        h[i] += (now+dt,)
                        sub = go(tuple(group),now+dt,tuple(h),tuple(sorted((*parked,i))),
                                 spilled.union(evict))
                        options.update({k:(i,evict,v) for k,v in sub.items()})
                sub = go(tuple(group),now+1,history,live,spilled)
                options.update({k:(None,(),v) for k,v in sub.items()})
                options = keep(options)
            aggregate = keep({(a+c,b+d):{**tree,obs:action}
                              for (a,b),tree in aggregate.items()
                              for (c,d),action in options.items()})
        return aggregate
    return go(tuple(range(len(jobs))),0,((),)*n,(),frozenset())


def delays(scale,horizon):
    """Discrete survival scale/(scale+z+1), all larger waits pooled."""
    for z in range(horizon+1):
        yield z,F(scale,(scale+z)*(scale+z+1))
    yield horizon+1,F(scale,scale+horizon+1)
