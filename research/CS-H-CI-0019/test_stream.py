from stream import Stream,F
from itertools import product
s=Stream(8)
assert s.update('1/2',1,0,1,1)==(-1,1)
for _ in range(100):
    lo,hi=s.update('1/2',1,0,0,0)
assert 0<lo<hi==1
for p,q,u,v in [(F(1,3),F(1,3),0,1),(F(1,4),F(1,1000),F(3,4),F(1,4))]:
    for side in ['plus','minus']:
        total=0
        for a,y in product(range(2),repeat=2):
            m=F(3,4) if a else F(1,4)
            s=Stream(4)
            s.update(q,u,v,a,y)
            total+=(p if a else 1-p)*(m if y else 1-m)*getattr(s,side)[3]
        assert total==1
print('Exact coverage-process identities and endpoint checks passed')
