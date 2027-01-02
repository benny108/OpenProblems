"""Grouped parity heads. Bin Huang (@benny108), OpenAI Codex assisted."""
from fractions import Fraction as Q
from math import comb
from peak import limit

def coefficient(n,R):
    if n<3 or R<=1:
        raise ValueError("require n>=3, R>1")
    b=n//3
    a=Q(n-1)/(Q(R)-1)
    l=n-2*b
    # I_j = beta(a+j,l) / beta(a,l)
    moments=[Q(1)]
    for j in range(2*b):
        moments.append(moments[-1]*(a+j)/(a+j+l))
    B=sum(comb(2*b,j)*moments[j] for j in range(2*b+1))
    J=sum(comb(2*b-2,j)*moments[j+1] for j in range(2*b-1))
    return B*a/(4*b*J)

def syndrome(x,b):
    y=0
    for j in range(3*b):
        if x>>j&1:
            y^=1<<(j%3)
    return y

def parity(x):
    return (-1)**bin(x).count('1')

def bank(n,R,eps):
    """Each record gives free bit, center, and mismatch signs by group."""
    c=coefficient(n,R)
    if not (0<eps<1 and c<=1):
        raise ValueError("inadmissible parameters")
    for i,y,s in [(0,0,(0,-1,1)),(1,4,(-1,0,1)),(2,3,(-1,1,0))]:
        for z in range(0,1<<n,8):
            yield i,z^(syndrome(z,n//3)^y),s

def gap(n,R,eps,h,x,c):
    i,z,s=h
    delta=Q(R-1,n-1)
    b=Q(eps,n)
    v=c*(1-eps)*delta/(b+delta)
    diff=x^z
    num=(1-eps)*(-1)**((diff>>i)&1)
    den=1
    for j in range(n):
        if j!=i and diff>>j&1:
            den+=delta
            if j<3*(n//3):
                num+=(b+delta)*v*s[j%3]
    return parity(z)*num/den

if __name__=='__main__':
    # Exhaust all truth-table rows by summing a translated template per coset.
    for n in range(3,14):
        R=17
        b=n//3
        c=coefficient(n,R)
        assert 0<c<=(4*Q(n-1,R-1)+n-2*b)/(4*b)<=1
        eps=Q(1,37)
        heads=list(bank(n,R,eps))
        assert len(heads)==3*2**(n-3)
        target=(1-eps)*limit(n,R)*len(heads)
        totals=[Q(0)]*8
        for x in range(1<<n):
            for h in heads[::1<<(n-3)]:
                totals[syndrome(x,b)]+=parity(x)*gap(n,R,eps,h,x,c)
        assert totals==[target]*8
        if n<=7:
            for x in range(1<<n):
                assert parity(x)*sum(gap(n,R,eps,h,x,c) for h in heads)==target
        print(n,len(heads),float(c))
