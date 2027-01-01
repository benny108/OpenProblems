from cache import schedule
from itertools import product
from functools import lru_cache
from random import Random


def oracle(pages,r,K):
    @lru_cache(None)
    def visit(i,resident):
        if i==len(r):
            return 0
        p=r[i]
        charge=0 if p in resident else pages[p][1]
        keep=sorted(set(resident)-{p})
        feasible=[]
        for mask in range(1<<len(keep)):
            t=tuple(sorted([p]+[j for a,j in enumerate(keep) if mask>>a&1]))
            if sum(pages[j][0] for j in t)<=K:
                feasible.append(visit(i+1,t))
        return charge+min(feasible)
    return visit(0,())


def cases():
    for r in product(range(3),repeat=6):
        for K in (3,4,5):
            yield [(1,2),(2,3),(3,7)],r,K
    rng=Random(379)
    for _ in range(400):
        K=rng.randint(3,12)
        yield [(rng.randint(1,K),rng.randrange(12)) for _ in range(6)],rng.choices(range(6),k=18),K
    yield [(10**30,7),(10**30+1,6),(1,0)],(0,1,2,0,1),2*10**30+1
    yield [],[],1


count=closed=peak=baseline=better=tighter=0
worst=0
from fractions import Fraction
for pages,r,K in cases():
    optimum=oracle(pages,r,K)
    for depth in (0,None):
        cost,lower,trace,nodes=schedule(pages,r,K,depth)
        prev=set()
        paid=0
        assert len(trace)==len(r)
        for i,t in zip(r,trace):
            assert i in t and t<=prev|{i} and sum(pages[j][0] for j in t)<=K
            paid+=0 if i in prev else pages[i][1]
            prev=t
        assert paid==cost and lower<=optimum<=cost
        if depth is None:
            assert cost==lower
        else:
            a,b,_,_=schedule(pages,r,K,single=True)
            assert b<=lower<=cost<=a
            baseline+=a==b
            better+=cost<a
            tighter+=lower>b
            if cost:
                worst=max(worst,Fraction(cost,lower))
            closed+=cost==lower
        peak=max(peak,nodes)
    count+=1
print(count,closed,peak,baseline,better,tighter,worst)
