"""Exact propagation and stationary special cases."""
from collections import defaultdict
from envelope import Q,certify
from drift import certificate


def verify(rows,base,initial,stationary=False):
    h,limit = certify(rows,base,initial if stationary else None)
    dist = {(i,0):p for i,p in enumerate(initial)}
    for _ in range(51):
        new = defaultdict(Q)
        risk = 0
        for (i,w),mass in dist.items():
            for p,j,x,s in rows[i]:
                new[j,max(0,w+x)] += mass*p
                if w>s:
                    risk += mass*p
        assert risk<=limit and sum(new.values())==1
        for i,row in enumerate(rows):
            for k in {0,1,4,10,21}:
                assert sum(p for (j,w),p in dist.items() if i==j and w>=k)<=h[i]*Q(base)**(-k)
        dist = new
    return limit


for m in range(2,9):
    p = Q(1,m+1)
    row = [(p,0,1,5),(1-p,0,-1,5)]
    assert verify([row],m,[Q(1)])==Q(1,m**6)
    assert certificate([[(p,0,1),(1-p,0,-1)]],m,5) is None
rows = [[(Q(1),1,1,20)],[(Q(1,4),0,0,20),(Q(3,4),0,-2,20)]]
bound = verify(rows,2,[Q(1),Q(0)])
assert verify(rows,2,[Q(0),Q(1)])==bound
assert verify(rows,2,[Q(1,2),Q(1,2)],True)==bound/2
old = certificate([[e[:3] for e in row] for row in rows],2,20)['tail']
assert bound<old
print('old',old,'new',bound,'factor',old/bound)
rows[0] = [(Q(1),1,1,5)]
verify(rows,2,[Q(1,2),Q(1,2)],True)
assert certify([[(1,0,1,3)]],2) is None
print('561 epochs checked, seven exact stationary geometric tails')
