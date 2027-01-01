from clipped import profile_schedule
from waves import cost,schedule
from itertools import product,combinations_with_replacement
from fractions import Fraction as F

total=exact=better=worse=0
worst=F(1)
for size in range(1,5):
    for ns in combinations_with_replacement(range(1,7),size):
        for w in (1,2,3,4):
            plans=list(product(*(range(1,n+1) for n in ns)))
            for p in [(1,1,1,1),(1,100,1,1),(7,13,4,2),(100,1,1,1)]:
                opt=min(cost(ns,w,k,p) for k in plans)
                for precision in (None,2):
                    c,k=profile_schedule(ns,w,p,2,precision)
                    assert c==cost(ns,w,k,p)
                    assert opt<=c<=F(3,2)*(1+(F(1,precision) if precision else 0))*opt
                    if precision is None:
                        old=schedule(ns,w,p)[0]
                        better+=c<old
                        worse+=c>old
                        exact+=c==opt
                        worst=max(worst,F(c,opt))
                total+=1
print(total,exact,better,worse,worst)
