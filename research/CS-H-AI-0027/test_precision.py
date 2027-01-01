from walsh import fast
from sympy import Rational
from random import Random

rng=Random(377)
total=0
worst=0
for n in range(1,10):
    N=1<<n
    for mask in (range(1<<N) if n<=3 else [rng.getrandbits(N)]):
        table=[mask>>i&1 for i in range(N)]
        p,values=fast(table,dyadic=True)
        L=len(values)
        unit=1+Rational(p-1,n+1)
        assert all((L*L*v)%1==0 for row in values.values() for v in row)
        for x,t in enumerate(table):
            score=0
            for c,row in values.items():
                z=c^x
                score+=unit*sum(v for j,v in enumerate(row) if z>>j&1)/(p-1+bin(z).count('1'))
            err=abs(score-(1-2*t))
            assert err<=Rational(1,2)
            worst=max(worst,err)
        total+=1
print(total,worst)
