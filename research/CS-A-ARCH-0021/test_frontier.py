from test_cache import cases,oracle
from cache import schedule
from random import Random
from frontier import frontier
from itertools import product

def check(p,r,k):
    a,b,_,_=schedule(p,r,k,hybrid=True)
    opt=oracle(p,r,k)
    results=[]
    for width in (1,2,4,8,16,32):
        c,l,trace,_=schedule(p,r,k,hybrid=True,width=width)
        assert b<=l<=opt<=c<=a
        assert len(trace)==len(r)
        prev=set()
        paid=0
        for x,t in zip(r,trace):
            assert x in t and t<=prev|{x} and sum(p[i][0] for i in t)<=k
            paid+=0 if x in prev else p[x][1]
            prev=t
        assert paid==c
        results.append(int(c==l))
    return [int(a==b)]+results


def more():
    rng=Random(381)
    for _ in range(256):
        yield [(rng.randint(1,5),rng.randint(1,15)) for _ in range(7)],rng.choices(range(7),k=26),rng.randint(6,12)


for batch in (cases(),more()):
    rows=[check(*case) for case in batch]
    print(len(rows),list(map(sum,zip(*rows))),flush=True)

rng=Random(382)
for _ in range(200):
    free=rng.choices(range(1,10),k=8)
    jobs=[]
    for j in range(8):
        a=rng.randrange(8)
        jobs.append((a,rng.randint(a+1,8),rng.randint(1,5),rng.randint(1,9)))
    def fits(sub):
        return all(sum(s for a,b,s,c in sub if a<=t<b)<=cap for t,cap in enumerate(free))
    opts=[[j for j,keep in zip(jobs,mask) if keep] for mask in product((0,1),repeat=8)]
    opt=max(sum(j[3] for j in sub) for sub in opts if fits(sub))
    for width in (1,2,4,256):
        v,u,p=frontier(jobs,free,width)
        assert v<=opt<=u and fits(p) and sum(j[3] for j in p)==v
        if width==256:
            assert v==u
print("200 direct interval checks passed")
