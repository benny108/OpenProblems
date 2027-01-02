"""All payloads occupied, no extra endpoint. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F
from itertools import product
from tail import local


def top(n,f):
    return (1<<n)-F(1<<n,2<<f)


def correction(n,f,p):
    L = F(1<<n)
    return (2*(2/(L+top(n,f)))**p-L**(-p))/(p+1)


def objective(path,p):
    n = len(path)
    risk = sum(local(f,p)/(1<<(i*p)) for i,f in enumerate(path))
    # A singleton last bin contributes no internal gap.
    peak = max((F(1,2*(1<<f)+1) for i,f in enumerate(path)
                if i<n-1 or f),default=F(0))
    return top(n,path[-1]),peak,risk+correction(n,path[-1],p)


def optimize(bits,n,p):
    """Return all nondominated triples (-range, in-range peak, mean) and witnesses."""
    if any(type(x) is not int or x<=0 for x in (bits,n,p)):
        raise ValueError
    if n==1:
        L,e,r = objective((bits,),p)
        return {(-L,e,r):(bits,)}
    budget = 1<<bits
    if n>budget:
        return {}
    states = {(0,bits-1):(F(0),())}
    for i in range(n-1):
        nxt = {}
        for (cost,prev),(risk,path) in states.items():
            for f in range(prev+1):
                new = cost+(1<<f)
                if new+n-i-1>budget:
                    break
                candidate = risk+local(f,p)/(1<<(p*i)),path+(f,)
                if (new,f) not in nxt or candidate<nxt[new,f]:
                    nxt[new,f] = candidate
        states = nxt
    rows = {}
    for (cost,_),(_,path) in states.items():
        left = budget-cost
        if left & (left-1):
            continue
        full = path+(left.bit_length()-1,)
        L,e,r = objective(full,p)
        rows[-L,e,r] = full
    return {k:v for k,v in rows.items() if not any(
        j!=k and all(a<=b for a,b in zip(j,k)) for j in rows)}


def independent(path,p):
    levels = [F(j*(1<<i),1<<f) for i,f in enumerate(path)
              for j in range(1<<f,2<<f)]
    total = F(0)
    for i,c in enumerate(levels):
        def primitive(x):
            return -x**(-p)+F(p,p+1)*c*x**(-p-1)
        lo = (levels[i-1]+c)/2 if i else c
        upper = primitive((levels[i+1]+c)/2) if i+1<len(levels) else F(0)
        total += primitive(lo)+upper-2*primitive(c)
    peak = max(((b-a)/(a+b) for a,b in zip(levels,levels[1:])),default=F(0))
    return -levels[-1],peak,total


if __name__=='__main__':
    count = 0
    for bits,n,p in product(range(1,6),range(1,6),range(1,4)):
        keys = set()
        for path in product(range(bits+1),repeat=n):
            if sum(1<<f for f in path)!=1<<bits:
                continue
            count += 1
            k = independent(path,p)
            L,e,r = objective(path,p)
            assert k==(-L,e,r)
            keys.add(k)
        expected = {k for k in keys if not any(
            j!=k and j[0]<=k[0] and j[1]<=k[1] and j[2]<=k[2] for j in keys)}
        assert set(optimize(bits,n,p))==expected
    print(count,'allocations and 75 frontier comparisons passed')
    for p in (1,2,3):
        for path in ((3,2,2),(2,2,3)):
            L,e,r=objective(path,p)
            print(p,path,L,e,float(r))
