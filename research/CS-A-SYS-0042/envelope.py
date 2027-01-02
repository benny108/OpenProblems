"""Mode-conditioned queue tail bounds. Bin Huang, OpenAI Codex assisted."""
from fractions import Fraction as Q
from itertools import combinations
from region import basic


def certify(rows, base, stationary=None):
    """Return least exponential majorant for the specified boundary.
    Each edge is (probability, destination, net work, joint slack).
    The initial workload is zero. If stationary is provided it must be
    the initial invariant mode distribution, otherwise any mode is allowed.
    """
    n = len(rows)
    r = Q(str(base))
    if not n or r<=1:
        raise ValueError
    b = [Q(1)]*n if stationary is None else [Q(str(x)) for x in stationary]
    if len(b)!=n or min(b)<0 or (stationary is not None and sum(b)!=1):
        raise ValueError
    K = [[Q(0)]*n for _ in rows]
    incoming = [Q(0)]*n
    for i,row in enumerate(rows):
        mass = Q(0)
        for p,j,x,slack in row:
            p = Q(str(p))
            if p<0 or type(j)!=int or not 0<=j<n or type(x)!=int or type(slack)!=int:
                raise ValueError
            mass += p
            incoming[j] += p*b[i]
            K[j][i] += p*r**x
        if mass!=1:
            raise ValueError
    if stationary is not None and incoming!=b:
        raise ValueError("nonstationary mode law")
    constraints = [[Q(i==j) for j in range(n)]+[b[i]] for i in range(n)]
    constraints += [[int(i==j)-K[i][j] for j in range(n)]+[Q(0)] for i in range(n)]
    best = None
    for active in combinations(constraints,n):
        sol = basic([a[:] for a in active],n)
        if not sol or len(sol)!=n:
            continue
        h = tuple(a[-1] for a in sol)
        if all(sum(x*y for x,y in zip(h,a))>=a[-1] for a in constraints):
            if best is None or sum(h)<sum(best):
                best = h
    if best is None:
        return None
    risk = sum(Q(str(p))*min(b[i],best[i]*r**(-slack-1))
               for i,row in enumerate(rows) for p,j,x,slack in row)
    return best,min(Q(1),risk)
