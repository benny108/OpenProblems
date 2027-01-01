"""Residual interval cover. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F
from math import gcd,ceil


def cover(jobs,free):
    """Return kept intervals, certified omitted cost, ratio bound, dual log."""
    if not jobs:
        return [],0,F(1),[]
    unit=gcd(*(s for a,b,s,c in jobs))
    sizes=[s//unit for a,b,s,c in jobs]
    rows=[[] for _ in free]
    for j,(a,b,_,_) in enumerate(jobs):
        for t in range(a,b):
            rows[t].append(j)
    residual=[sum(sizes[j] for j in row)-free[t]//unit for t,row in enumerate(rows)]
    slack=[F(c) for a,b,s,c in jobs]
    order=[]
    out=set()
    log=[]
    dual=F(0)
    charge=F(0)
    while max(residual)>0:
        t=max(range(len(rows)),key=residual.__getitem__)
        d=residual[t]
        live=[j for j in rows[t] if j not in out]
        ratio,j=min((slack[j]/min(d,sizes[j]),j) for j in live)
        for i in live:
            slack[i]-=ratio*min(d,sizes[i])
        dual+=ratio*d
        m=max(min(d,sizes[i]) for i in live)
        limit=min(sum(min(d,sizes[i]) for i in live),2*(d-1+m))
        charge+=ratio*limit
        log.append((t,d,j,ratio,limit))
        out.add(j)
        order.append(j)
        a,b,_,_=jobs[j]
        for v in range(a,b):
            residual[v]-=sizes[j]
    for j in reversed(order):
        a,b,_,_=jobs[j]
        if max(residual[a:b])+sizes[j]<=0:
            out.remove(j)
            for v in range(a,b):
                residual[v]+=sizes[j]
    assert sum(jobs[j][3] for j in out)<=charge
    return [q for j,q in enumerate(jobs) if j not in out],ceil(dual),charge/dual if dual else F(1),log
