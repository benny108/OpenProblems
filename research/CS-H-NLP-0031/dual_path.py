"""Exact checks for the OPE matching relaxation. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F


def verify(labels,h,v,dual):
    """Check primal and dual equality from labels alone. No numerical solver needed."""
    n=len(labels)
    keys=list(dict.fromkeys(labels))
    if type(h)!=int or h<0 or len(v)!=n+len(keys) or len(dual)!=2*n+1:
        raise ValueError("invalid dimensions or budget")
    if any(type(t) not in (F,int) for row in (v,dual) for t in row):
        raise ValueError("exact rationals required")
    if any(t<0 or t>1 for t in v) or any(t<0 for t in dual):
        raise ValueError("invalid signs or box bounds")
    y=dict(zip(keys,v[n:]))
    if sum(y.values())>h:
        raise ValueError("label budget")
    price=dual[-1]
    cost=price*h
    coeff={p:price for p in keys}
    for i,p in enumerate(labels):
        a,b=dual[2*i:2*i+2]
        if v[i]>y[p] or (not i and b):
            raise ValueError("activation or dummy multiplier")
        coeff[p]-=a
        if i:
            same=p==labels[i-1]
            if v[i-1]+v[i]>(y[p] if same else 1):
                raise ValueError("adjacency")
            if same:
                coeff[p]-=b
            else:
                cost+=b
        cost+=max(0,1-a-b-(dual[2*i+3] if i+1<n else 0))
    cost+=sum(max(0,-a) for a in coeff.values())
    if cost!=sum(v[:n]):
        raise ValueError("nonzero duality gap")
    return cost
