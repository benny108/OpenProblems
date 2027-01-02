"""Independent radius scan with graph search. Bin Huang, Codex assisted."""
from churn import threshold, graph, Q, inf
from itertools import product


def check(rows):
    edges = list(graph(rows))
    def reaches(x,y,r):
        seen = {x}
        for _ in rows:
            seen |= {v for u,v,c,_,_ in edges if u in seen and c<=r}
        return y in seen
    oracle = min((r for r in {e[2] for e in edges} if any(
        m and c<=r and reaches(0,u,r) and reaches(v,u,r)
        for u,v,c,m,_ in edges)),default=inf)
    r,w = threshold(rows)
    assert r==oracle
    if w is None:
        assert r==inf
        return
    pre,i,back = w
    u,v,c,m,_ = edges[i]
    assert m and c<=r
    for x,ids,y in [(0,pre,u),(v,back,u)]:
        for k in ids:
            a,b,c,_,_ = edges[k]
            assert x==a and c<=r
            x=b
        assert x==y


for cells in product(range(4),repeat=6):
    rows = [[(i,0,False)] for i in range(3)]
    for (u,v),x in zip(((u,v) for u in range(3) for v in range(3) if u!=v),cells):
        if x:
            rows[u].append((v,x,x==3))
    check(rows)
check([[(0,0,False),(0,1,True)]])
check([[(1,7,True)],[(0,4,False)]])
print('4098 graphs matched')
