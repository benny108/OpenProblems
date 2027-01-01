from quotient import layout,periodic
from cover_heads import gap
from random import Random
from fractions import Fraction
rng=Random(384)
count=0
worst=0
for n in range(1,11):
    N=1<<n
    for m in dict.fromkeys([None]+[1<<j for j in range(n.bit_length()) if n//(1<<j)<=5]):
        H,R,C=layout(n,m)
        assert sorted(x^h for x in R for h in H)==list(range(N))
        assert all((c^x)==1<<i for x,(c,i) in zip(R,C))
        assert len({(c^h,i) for c,i in C for h in H})==N
        assert all(H[a^b]==x^y for a,x in enumerate(H) for b,y in enumerate(H))
        if n>8 or len(R)>16:
            continue
        for mask in range(1<<N) if n<=3 and m is None else [rng.getrandbits(N)]:
            table=[mask>>i&1 for i in range(N)]
            for dyadic in (True,False):
                d,B=periodic(table,m,dyadic=dyadic)
                if dyadic:
                    assert all((N*len(H)*v)%1==0 for row in B.values() for v in row)
                for x,t in enumerate(table):
                    err=abs(gap(x,d,B)-(1-2*t))
                    assert err<=(Fraction(1,2) if dyadic else 0)
                    worst=max(worst,err)
            count+=1
print(count,worst)
for n in range(1,17):
    H,R,C=layout(n)
    assert len(H)*len(R)==1<<n
    assert len(R)<=n*max(16,2*(n.bit_length()-1))
    assert len({x^h for x in R for h in H})==1<<n
    assert len({c^h for c,i in C for h in H})<=(1<<n)//(1<<(n.bit_length()-1))
print("layout checks through n=16 passed")
