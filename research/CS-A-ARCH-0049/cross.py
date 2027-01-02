"""Strict bandwidth windows for finite roofline menus. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F
from itertools import product


def windows(fused,separate):
    """Exact open intervals. None denotes an unbounded upper end."""
    if not fused or not separate or any(min(c,b)<=0 for menu in (fused,separate) for c,b in menu):
        raise ValueError('positive nonempty menus required')
    pieces = []
    for c,b in fused:
        lo,hi = F(0),None
        for d,a in separate:
            if c>=d:
                cap = F(a)/F(c)
                hi = cap if hi is None else min(hi,cap)
            if b>=a:
                lo = max(lo,F(b)/F(d))
        if hi is None or lo<hi:
            pieces.append((lo,hi))
    result = []
    for l,h in sorted(pieces,key=lambda z:z[0]):
        if result and result[-1][1] is None:
            break
        if result and l<result[-1][1]:
            old,end = result.pop()
            result.append((old,None if h is None else max(end,h)))
        else:
            result.append((l,h))
    return result


if __name__=='__main__':
    assert windows([(5,1),(2,5)],[(3,3),(1,7)])==[(0,F(3,5)),(F(5,3),F(7,2))]
    plans = list(product(range(1,4),repeat=2))
    count = 0
    for a,b,c,d in product(plans,repeat=4):
        f,u = [a,b],[c,d]
        pieces = windows(f,u)
        cuts = sorted({F(y,x) for x,_ in f+u for _,y in f+u})
        probes = cuts+[cuts[0]/2,cuts[-1]*2]+[(l+h)/2 for l,h in zip(cuts,cuts[1:])]
        for x in probes:
            def best(menu):
                return min(max(k,v/x) for k,v in menu)
            assert (best(f)<best(u))==any(l<x and (h is None or x<h) for l,h in pieces)
            count += 1
    print('6561 menu pairs,',count,'checks passed')
