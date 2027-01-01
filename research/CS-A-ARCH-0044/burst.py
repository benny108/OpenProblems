"""Finite-horizon causal schedules. Bin Huang (@benny108), assisted by OpenAI Codex."""
from collections import Counter
from fractions import Fraction

def trace(rows, arcs):
    """Rows are nonnegative service vectors. Arcs are (source,target,lag,latency)."""
    if not rows or not rows[0]:raise ValueError
    p=len(rows[0])
    arcs=tuple(arcs)
    if any(len(row)!=p or min(row)<0 for row in rows):raise ValueError
    if any(not(0<=u<p and 0<=v<p and d>=1 and L>=0) for u,v,d,L in arcs):raise ValueError
    end=[]
    start=[]
    for t,row in enumerate(rows):
        times=end[-1].copy() if t else [0]*p
        for u,v,d,L in arcs:
            if t>=d:times[v]=max(times[v],end[t-d][u]+L)
        start.append(times)
        end.append([x+y for x,y in zip(times,row)])
    # Only tokens consumed within the horizon. Half-open lifetimes include transit.
    peaks=[]
    for u,v,d,L in arcs:
        delta=Counter()
        for t in range(len(rows)-d):
            delta[end[t][u]]+=1
            delta[start[t+d][v]]-=1
        current=peak=0
        for time in sorted(delta):
            current+=delta[time]
            peak=max(current,peak)
        peaks.append(peak)
    return start,end,peaks

def provision(scenarios,arcs,coverage=Fraction(1)):
    """Each scenario is (integer mass, service rows). One common depth per link."""
    coverage=Fraction(coverage)
    if not 0<=coverage<=1:raise ValueError
    hist=Counter()
    arcs=tuple(arcs)
    for mass,rows in scenarios:
        if not isinstance(mass,int) or mass<0:raise ValueError
        hist[max(trace(rows,arcs)[2],default=0)]+=mass
    total=sum(hist.values())
    if total<=0:raise ValueError
    if not coverage:return 0
    left=total*coverage
    for depth in sorted(hist):
        left-=hist[depth]
        if left<=0:return depth
