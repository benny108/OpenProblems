from tight import realize,gap
from random import Random
rng=Random(382)
count=0
for n in range(1,7):
    N=1<<n
    for mask in range(1<<N) if n<=3 else (0,1,rng.getrandbits(N)):
        table=[mask>>x&1 for x in range(N)]
        heads=realize(table)
        assert len(heads)==(N+n-2)//n
        assert all(gap(x,heads)==1-2*t for x,t in enumerate(table))
        count+=1
print(count)
