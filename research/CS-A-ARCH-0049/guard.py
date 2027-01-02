"""Certified finite-horizon refinement policies. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F
from itertools import product
from math import ldexp


def safe(y,r):
    if r<0:
        raise ValueError
    return (r==0 and y==0) or (2**52+1)*r<abs(y)


def policy(nodes):
    """Children precede parents. Node = (output intervals, fallback cost, actions).
    An action maps its modulus count to (incremental cost, [(weight,child)]).
    None as fallback means no certified fallback. All costs and weights exact.
    """
    result = []
    for i,(bounds,backup,actions) in enumerate(nodes):
        opts = []
        if bounds and all(safe(y,r) for y,r in bounds):
            opts.append((F(0),'return'))
        if backup is not None:
            if backup<0:
                raise ValueError
            opts.append((F(backup),'fallback'))
        for s,(cost,branches) in actions.items():
            if cost<0 or not branches or any(w<=0 or not 0<=j<i for w,j in branches):
                raise ValueError
            if any(result[j] is None for _,j in branches):
                continue
            total = sum(F(w) for w,_ in branches)
            value = F(cost)+sum(F(w)*result[j][0] for w,j in branches)/total
            opts.append((value,('refine',s)))
        result.append(min(opts,key=lambda z:z[0]) if opts else None)
    return result


if __name__=='__main__':
    x = F(ldexp(1.,-537))*F(ldexp(1.,-538))
    assert 2*x == F(ldexp(1.,-1074)) and float(x)==0
    assert policy([([(0,x)],None,{})])==[None]
    assert not safe(2**52+1,1) and safe(2**52+2,1)
    assert safe(0,0) and not safe(0,1)
    def good(y,z):
        return y==z==0 or abs(y-z)*2**52<abs(z)
    count = 0
    for r,k,d in product(range(5),(-1,1),range(-5,6)):
        y = k*((2**52+1)*r+d)
        probes = [y-r,y,y+r]+([0] if abs(y)<=r else [])
        assert safe(y,r)==all(good(y,z) for z in probes)
        count += 1
    # Compare to complete deterministic policy enumeration on a branching DAG.
    trials = 0
    for a,b,c,d,w in product(range(1,6),repeat=5):
        nodes = [([(1,0)],None,{}), ([(1,1)],a,{16:(b,[(1,0)])}),
                 ([],c,{12:(d,[(1,0),(w,1)]),18:(b,[(1,0)])})]
        expected = min([F(c),F(b)]+[d+F(w*t,w+1) for t in (a,b)])
        assert policy(nodes)[-1][0]==expected
        trials += 1
    print(count,'boundary checks,',trials,'policy checks passed')
