"""Exact prefix allocation with a shared upper endpoint. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F
from itertools import product


def cell(f, x):
    """Nearest dyadic grid point on [1,2], ties upward."""
    x = F(x)
    if not 1 <= x <= 2 or f < 0:
        raise ValueError
    q = 1 << f
    return abs(F(int(x*q+F(1,2)),q)-x)/x


def profile(f, samples):
    return F(1,2*(1<<f)+1), sum((mass*cell(f,x) for x,mass in samples),F(0))


def pareto(rows):
    # Keys are worst error and weighted absolute relative error.
    best = None
    for key in sorted(rows):
        if best is None or key[1] < best:
            yield key,rows[key]
            best = key[1]


def frontier(bits, bins):
    """bits excludes sign. Reserve one payload for the right endpoint."""
    if bits<1 or not bins or any(m<0 for b in bins for _,m in b):
        raise ValueError
    budget = (1<<bits)-1
    states = {0:{(F(0),F(0)):()}}
    for b in bins:
        nxt = {}
        for f in range(bits):
            e,r = profile(f,b)
            for cost,rows in states.items():
                c = cost+(1<<f)
                if c>budget:
                    continue
                dest = nxt.setdefault(c,{})
                for (peak,risk),path in rows.items():
                    dest[max(peak,e),risk+r] = path+(f,)
        states = {c:dict(pareto(rows)) for c,rows in nxt.items()}
    return dict(pareto({k:v for rows in states.values() for k,v in rows.items()}))


def prefix(bits, widths):
    """Assign aligned dyadic blocks by descending size, then reserve endpoint."""
    offset = 0
    result = [None]*len(widths)
    for i in sorted(range(len(widths)),key=lambda i:-widths[i]):
        f = widths[i]
        if not 0<=f<bits:
            raise ValueError
        result[i] = format(offset>>f,'0%db' % (bits-f))
        offset += 1<<f
    if offset >= 1<<bits:
        raise ValueError
    return result,format(offset,'0%db' % bits)


if __name__ == '__main__':
    for bits,n in product(range(1,7),range(1,6)):
        bins = [[(F(x,8), F(1,2**i)) for x in range(8,16)] for i in range(n)]
        rows = {}
        for path in product(range(bits),repeat=n):
            if sum(1<<f for f in path) >= 1<<bits:
                continue
            risk = F(0)
            for b,f in zip(bins,path):
                q = 1<<f
                for x,m in b:
                    risk += m*min(abs(x-F(j,q)) for j in range(q,2*q+1))/x
            rows[F(1,2*(1<<min(path))+1),risk] = path
        actual = frontier(bits,bins)
        assert set(actual) == set(dict(pareto(rows)))
        for path in actual.values():
            labels,last = prefix(bits,path)
            strings = labels+[last]
            assert all(not y.startswith(x) for i,x in enumerate(strings)
                       for j,y in enumerate(strings) if i!=j)
    print('30 exhaustive frontier comparisons passed')
