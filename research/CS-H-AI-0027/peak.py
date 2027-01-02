"""Parity margin, exact rational tensors. Bin Huang, Codex assisted."""
from fractions import Fraction as Q
from itertools import product
from math import prod, factorial, comb
from random import Random

def sign(x):
    return (-1)**sum(x)

def limit(n,R):
    assert n>=2 and R>1
    m=n-1
    a=Q(m)/(R-1)
    return Q(factorial(m),2**m)/prod(a+j for j in range(1,m+1))

def heads(n,R,eps):
    """Yield (query mass, query value, mass pairs, value pairs), anchor first."""
    assert 0<eps<1 and R>1 and n>=2
    b=Q(eps)/n
    delta=(Q(R)-1)/(n-1)
    for y in product((0,1),repeat=n-1):
        s=sign(y)
        yield b,0,[(1-eps,1-eps)]+[(b+delta*j,b+delta*(1-j)) for j in y],[(s,-s)]+[(0,0)]*(n-1)

def score(h,x):
    q,v,m,z=h
    return (q*v+sum(m[i][j]*z[i][j] for i,j in enumerate(x)))/(q+sum(m[i][j] for i,j in enumerate(x)))

def check():
    rng=Random(672)
    examples=checks=0
    for n in range(2,8):
        rows=list(product((0,1),repeat=n))
        for R in (Q(3,2),Q(2),Q(7,2)):
            eps=Q(1,71)
            hs=list(heads(n,R,eps))
            target=(1-eps)*limit(n,R)
            for x in rows:
                assert sign(x)*sum(score(h,x) for h in hs)==len(hs)*target
                examples+=1
            if R==2:
                assert limit(n,R)==Q(1,2**(n-1)*comb(2*n-2,n-1))
        for _ in range(20):
            q=Q(rng.randrange(1,10))
            mass=[(Q(rng.randrange(1,12)),Q(rng.randrange(1,12))) for _ in range(n)]
            if all(a==b for a,b in mass):continue
            R=(q+sum(map(max,mass)))/(q+sum(map(min,mass)))
            coeff=[Q(0)]*(1+2*n)
            for x in rows:
                w=sign(x)/(q+sum(mass[i][j] for i,j in enumerate(x)))
                coeff[0]+=w*q
                for i,j in enumerate(x):coeff[1+2*i+j]+=w*mass[i][j]
            assert sum(map(abs,coeff))<=len(rows)*limit(n,R)
            checks+=1
    print(examples,checks)
if __name__=='__main__':check()
