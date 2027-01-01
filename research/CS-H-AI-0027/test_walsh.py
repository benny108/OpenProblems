from random import Random
from heads import columns,synthesize,gap
from walsh import centers,fast,transform

rng=Random(376)
total=0
for n in range(1,10):
    N=1<<n
    m=1<<(n.bit_length()-1)
    C=centers(n,m)
    assert len(C)==N//m and set(C)=={c for c,i in columns(n)}
    assert all(C[i^j]==x^y for i,x in enumerate(C) for j,y in enumerate(C))
    for mask in (range(1<<N) if n<=3 else [rng.getrandbits(N)]):
        table=[mask>>x&1 for x in range(N)]
        p,h=fast(table)
        if n<=5:
            assert (p,h)==synthesize(table)
        assert all(gap(x,p,h)==1-2*t for x,t in enumerate(table))
        total+=1
    print(n,total,flush=True)
