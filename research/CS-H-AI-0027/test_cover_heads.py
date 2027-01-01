from cover_heads import compile_bank,fit,gap
from itertools import combinations
from random import Random


def smallest(d):
    target=(1<<(1<<d))-1
    masks=[sum(1<<(x^i) for i in [0]+[1<<j for j in range(d)]) for x in range(1<<d)]
    for count in range(1,1+(1<<d)):
        for rest in combinations(range(1,1<<d),count-1):
            covered=masks[0]
            for i in rest:
                covered|=masks[i]
            if covered==target:
                return (0,)+rest


rng=Random(383)
tested=0
for n in range(1,6):
    N=1<<n
    C=smallest(n-1)
    p,cols=compile_bank(n,C)
    assert len(set(cols))==N
    assert all(c^(1<<i)==x for x,(c,i) in enumerate(cols))
    for mask in (range(1<<N) if n<=3 else [0,1,rng.getrandbits(N)]):
        table=[mask>>x&1 for x in range(N)]
        q,heads=fit(table,C)
        assert 0<q<=1 and len(heads)<=2*len(C)
        assert all(gap(x,q,heads)==1-2*t for x,t in enumerate(table))
        tested+=1
    print(n,C,len(heads),tested)
try:
    compile_bank(4,[0])
except ValueError:
    pass
else:
    raise AssertionError
