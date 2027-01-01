from heads import gap
from bank import choose,lower
from random import Random
rng=Random(378)
count=improved=0
for n in range(1,7):
    N=1<<n
    m=1<<(n.bit_length()-1)
    for mask in (range(1<<N) if n<=3 else [0,1,(1<<N)-1,rng.getrandbits(N)]):
        table=[mask>>i&1 for i in range(N)]
        p,h,e=choose(table)
        assert 0<=e<1 and 1<=len(h)<=N//m
        assert all(abs(gap(x,p,h)-(1-2*t))<=e for x,t in enumerate(table))
        improved+=len(h)<N//m
        count+=1
print(count,improved)
for n in (4,6,8,10):
    N=1<<n
    print(n,lower(n,N),N//(1<<(n.bit_length()-1)))
