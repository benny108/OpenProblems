"""Exact exponential certificates for one shared link. Bin Huang, OpenAI Codex assisted."""
from fractions import Fraction as Q
from itertools import product
from region import basic


def certificate(rows, r, slack):
    """rows[s] lists (probability, next mode, net input in ticks).
    A missed joint deadline must imply prearrival backlog > slack.
    Return None when this base fails the strict drift test.
    """
    r = Q(str(r))
    n = len(rows)
    if not n or r<=1 or type(slack)!=int or slack<0:
        raise ValueError
    K = [[Q(0)]*n for _ in rows]
    R = [[Q(0)]*n for _ in rows]
    for s,row in enumerate(rows):
        mass = 0
        for p,t,x in row:
            p = Q(str(p))
            if p<0 or type(x)!=int or type(t)!=int or not 0<=t<n:
                raise ValueError
            mass += p
            K[s][t] += p*r**x
            R[s][t] += p*max(0,1-r**x)
        if mass!=1:
            raise ValueError
    # Solve (I-K)h=1. Check the resulting witness directly.
    eqs = [[int(i==j)-x for j,x in enumerate(row)]+[Q(1)] for i,row in enumerate(K)]
    sol = basic(eqs,n)
    if not sol or len(sol)!=n:
        return None
    h = tuple(row[-1] for row in sol)
    if min(h)<=0:
        return None
    def dot(row):
        return sum(x*y for x,y in zip(row,h))
    alpha = max(dot(row)/h[i] for i,row in enumerate(K))
    if alpha>=1:
        return None
    b = max(map(dot,R))
    M = max(max(h),b/(1-alpha))
    return dict(h=h,alpha=alpha,b=b,M=M,tail=min(Q(1),M/(min(h)*r**(slack+1))))


def synthesize(actions, bases, slack):
    """Enumerate stationary deterministic choices. Minimize certified risk."""
    best = None
    bases = tuple(bases)
    for policy in product(*(range(len(opts)) for opts in actions)):
        rows = [actions[s][a] for s,a in enumerate(policy)]
        for r in bases:
            cert = certificate(rows,r,slack)
            if cert and (best is None or cert['tail']<best[2]['tail']):
                best = policy,r,cert
    return best
