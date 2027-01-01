"""Exact strict cycle-ratio tests. Bin Huang (@benny108), assisted by OpenAI Codex."""
from fractions import Fraction

def project(load, placement, synapses, latency):
    """Integer units. Edges are (source, destination, duration, logical lag)."""
    p=len(latency)
    if len(load)!=len(placement) or p<1: raise ValueError
    costs=[0]*p
    for c,i in zip(load,placement):
        if not 0<=i<p or c<0: raise ValueError
        costs[i]+=c
    lags={}
    for a,b,d in synapses:
        if d<1: raise ValueError
        u,v=placement[a],placement[b]
        if u!=v:
            lags[u,v]=min(d,lags.get((u,v),d))
    edges=[(i,i,c,1) for i,c in enumerate(costs)]
    edges.extend((u,v,costs[v]+latency[u][v],d) for (u,v),d in lags.items())
    return edges

def strict(p,edges,target,extra=0):
    """Return a feasible integer phase vector, or None for a blocking cycle."""
    target=Fraction(target)
    a,b=target.numerator,target.denominator
    if p<=0 or extra<0: raise ValueError
    arcs=[(u,v,p*(b*t-a*(d+extra*(u!=v)))+1) for u,v,t,d in edges]
    x=[0]*p
    for _ in range(p):
        y=x.copy()
        for u,v,w in arcs:
            y[v]=max(y[v],x[u]+w)
        if y==x:return x
        x=y
    return None

def minimum(p,edges,target):
    """Least uniform extra integer lookahead on cross arcs for strict improvement."""
    edges=tuple(edges)
    target=Fraction(target)
    if target<=0: raise ValueError
    if any(u==v and t>=target*d for u,v,t,d in edges):return None
    lo=-1
    hi=max((t//target for u,v,t,d in edges if u!=v),default=0)
    while hi-lo>1:
        mid=(hi+lo)//2
        if strict(p,edges,target,mid) is None:lo=mid
        else:hi=mid
    return hi,strict(p,edges,target,hi)
