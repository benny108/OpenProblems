from itertools import product
from joint import *
from rounding import solve_path
from pairs import gain,optimum

cases=better=tight=0
for n in range(9):
    for s in product(range(2),repeat=n):
        for k in range(5):
            u=max(profile(s,k))
            opt=optimum(s,k)
            plan=solve_path(s,k,0)
            a=gain(s,plan)
            assert a<=opt<=u<=slots(s,k)
            assert 6144*a>=3149*(opt-sum(bonuses(s)[:k]))
            cases+=1
            better+=u<slots(s,k)
            tight+=u==opt
print(cases,better,tight)
labels=[(0,1),(1,0),(0,1)]
v,d=certificate(labels,1)
assert verify(labels,1,v,d)==2
for vv,dd in [([0]*len(v),d),(v,d[:-1]+[d[-1]+10]),(v,[-1]+d[1:]),(v,[0.0]+d[1:])]:
    try:
        verify(labels,1,vv,dd)
    except ValueError:
        continue
    raise AssertionError("bad certificate accepted")
labels=list(zip(range(130),range(1,131)))
v,d=certificate(labels,64)
assert verify(labels,64,v,d)==64
print("mutation and h=64 LP checks passed")
