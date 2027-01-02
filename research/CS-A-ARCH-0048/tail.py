"""Pareto-law saturated relative-error frontier. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from taper import pareto


def gap(a,b,p):
    a,b = F(a),F(b)
    return (a**(-p)+b**(-p)-2*((a+b)/2)**(-p))/(p+1)


@lru_cache(None)
def local(f,p):
    q = 1<<f
    return sum(gap(F(i,q),F(i+1,q),p) for i in range(q,2*q))


def optimize(bits,n,p):
    """Return (in-range worst error, unconditional mean) -> optimal widths."""
    if any(type(x) is not int or x<1 for x in (bits,n,p)):
        raise ValueError
    budget = (1<<bits)-1
    if n>budget:
        return {}
    # For strictly decreasing bin weights, an optimal allocation is nonincreasing.
    # Index by cost and last width. Only the smallest risk survives at each key.
    states = {(0,bits-1):(F(0),())}
    for i in range(n):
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
    tail = F(1,(p+1)*(1<<(p*n)))
    return dict(pareto({(F(1,2*(1<<f)+1),risk+tail):path
                        for (_,f),(risk,path) in states.items()}))


def direct(path,p):
    # Independent integral by Voronoi regions, including the infinite final ray.
    levels = [F(j*(1<<i),1<<f) for i,f in enumerate(path)
              for j in range(1<<f,2<<f)]+[F(1<<len(path))]
    total = F(0)
    for i,c in enumerate(levels):
        def primitive(x):
            return -x**(-p)+F(p,p+1)*c*x**(-p-1)
        lo = (levels[i-1]+c)/2 if i else c
        upper = primitive((levels[i+1]+c)/2) if i+1<len(levels) else F(0)
        total += primitive(lo)+upper-2*primitive(c)
    return total


if __name__ == '__main__':
    count = 0
    for bits,n,p in product(range(1,6),range(1,5),range(1,4)):
        expected = {}
        for path in product(range(bits),repeat=n):
            if sum(1<<f for f in path) >= 1<<bits:
                continue
            count += 1
            expected[F(1,2*(1<<min(path))+1),direct(path,p)] = path
        actual = optimize(bits,n,p)
        assert set(actual)==set(dict(pareto(expected)))
        for (peak,risk),path in actual.items():
            assert risk==direct(path,p)
    print(count,'feasible allocations, 60 frontier checks passed')
    for (peak,risk),path in optimize(5,7,1).items():
        print(path,peak,float(risk))
    print('static',float(direct((2,)*7,1)))
