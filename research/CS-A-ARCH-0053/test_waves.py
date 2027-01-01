from itertools import combinations_with_replacement,product
from waves import *

count=improved=exact=0
worst=F(1)
for b in range(1,5):
    for ns in combinations_with_replacement(range(1,7),b):
        for w in range(1,5):
            plans=list(product(*(range(1,n+1) for n in ns)))
            for k in plans:
                blocks=sorted((up(n,j) for n,j in zip(ns,k) for _ in range(j)),reverse=True)
                assert features(ns,w,k)[:2]==(up(len(blocks),w),sum(blocks[::w]))
            k0,r=oblivious(ns,w)
            for p in [(1,1,1,1),(1,100,1,1),(7,13,4,2),(100,1,1,1)]:
                opt=min(cost(ns,w,k,p) for k in plans)
                a,k=schedule(ns,w,p)
                base=cost(ns,w,k0,p)
                assert opt<=a<=base<=r*opt
                assert F(a,opt)<=2+F(2,8)
                worst=max(worst,F(a,opt))
                improved+=a<base
                exact+=a==opt
                count+=1
print(count,improved,exact,worst)
print(schedule([4096,256,128,32],32,(1,10,5,2)))
