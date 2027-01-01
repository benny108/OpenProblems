from itertools import product
from planar import F, depth, document, query, dot

points = [(0,0),(1,0),(0,-1),(-1,0),(0,1),(F(3,5),F(4,5)),(F(-2,3),F(1,3)),(F(1,2),F(-1,2))]
pairs = list(product(points,repeat=2))
checks = 0
for eps in [F(2),F(1,3),F(1,32)]:
    L = depth(2,eps)
    docs = [(v,document(v,L)) for v in pairs]
    for u in pairs:
        q = query(u,eps)
        assert len(q) <= 2*(2+L)
        for v,d in docs:
            ref = sum(max(x*a+y*b for a,b in v) for x,y in u)
            assert 0 <= dot(q,d)-ref <= eps
            assert len(d) <= 8+4*L
            checks += 1
print(checks, 'exact comparisons passed')
