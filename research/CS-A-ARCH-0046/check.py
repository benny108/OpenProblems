from banks import *
from itertools import product
from math import log2

count = 0
for n in range(1,5):
    pairs = list(combinations(range(n),2))
    for bits in product((0,1),repeat=len(pairs)):
        pools = [[e for e,b in zip(pairs,bits) if b] or [(0,)], [tuple(range(min(n,2)))]]
        for k,(value,phi) in frontier(n,pools).items():
            def score(f):
                return max(Q(sum(replay(f,e) for e in p),len(p)) for p in pools)
            assert score(phi)==value==min(map(score,product(range(k),repeat=n)))
            count += 1
print(count,'bank optima')
# Three pairwise conflicts across pools require three banks despite width two.
assert frontier(3,[[(0,1),(1,2)],[(0,2)]])[2][0]==Q(1,2)
# Two equally likely futures, indistinguishable at the first decision.
for penalty in range(5):
    for switch in range(5):
        for gamma in (Q(0),Q(1,8),Q(1)):
            def service(shape,m,f):
                return 1+4*(shape>0 and m!=shape)+replay(f,[(0,1),(0,2),(1,2)][shape])
            def drain(a,b):
                return switch*(a!=b)
            x,menu,policy=optimize(3,2,[1,2],{(0,1):1,(0,2):1},service,drain,penalty,gamma)
            candidates=[]
            for ms in ((1,),(2,),(1,2)):
                acts=list(product(ms,product(range(2),repeat=3)))
                def path(a,b,i):
                    return service(0,*a)+service(i,*b)+drain(a[0],b[0])+penalty*(a[1]!=b[1])
                best=min(path(a,b,1)+path(a,c,2) for a,b,c in product(acts,repeat=3))
                candidates.append(Q(best,2)*(1+gamma*(len(ms)-1)))
            first=policy[(0,),None]
            assert sum(path(first,policy[(0,i),first],i) for i in (1,2))==2*x
            assert x*(1+gamma*(len(menu)-1))==min(candidates)
print('75 online policy optima')
for m,n in product(range(1,9),repeat=2):
    for x,y in product(range(1,8),repeat=2):
        d=x*(1+log2(m)/4)-y*(1+log2(n)/4)
        assert compare((x,m),(y,n),Q(1,4))==(d>1e-10)-(d< -1e-10)
print('3136 clock comparisons')
