from itertools import product
from collections import Counter
from pairs import optimum,gain
from joint import profile
cases=[]
for n in range(9):
    for s in product(range(2),repeat=n):
        for k in range(5):
            opt=optimum(s,k)
            old=max(profile(s,k))
            if old>opt:
                cases.append((s,k,opt,old))
print(len(cases),Counter((k,u-o) for s,k,o,u in cases),cases[:4],flush=True)
from forest_lp import forest
stats=Counter()
for n in range(9):
    for s in product(range(2),repeat=n):
        for k in range(5):
            p,u=forest(s,k)
            t=s
            assert len(p)<=k
            for a,b,c,z in p:
                assert c not in t and len(z)<len(t)
                assert tuple(x for y in z for x in ((a,b) if y==c else (y,)))==t
                t=z
            o=optimum(s,k)
            assert gain(s,p)<=o<=u,(s,k,p,o,u)
            stats['exact']+=u==o
            stats['both']+=gain(s,p)==u
            if (s,k,o,o+1) in cases or (s,k,o,o+2) in cases:
                stats['closed']+=u==o
print(stats)
s=(0,0,0,1,0,0,0,0,1,0)
p,u=forest(s,3)
assert gain(s,p)==optimum(s,3)==u==6
extended=Counter()
for n in (9,10):
    for s in product(range(2),repeat=n):
        for k in (2,3,4):
            p,u=forest(s,k)
            a=gain(s,p)
            extended['total']+=1
            assert a<=optimum(s,k)<=u
            if a<u:
                o=optimum(s,k)
                assert a<=o<=u
                extended['upper loose']+=u>o
                extended['plan suboptimal']+=a<o
                extended['gap']+=1
print(extended)
