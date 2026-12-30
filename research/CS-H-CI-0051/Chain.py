"""Rational lower certificate for the finite chain in CS-H-CI-0051."""
from fractions import Fraction as F
from math import isqrt
D = 10**24
def lower_sqrt(x):
    return isqrt(x.numerator * D**2 // x.denominator)

def lower_power(x, m):
    a = D
    for bit in bin(m)[2:]:
        a = a*a//D
        if bit == '1':
            a = a*x//D
    return a

def certificate(k, c):
    odds = [F(5,3)-(k-i)*F(1000001,10**9) for i in range(k+1)]
    t = [(g-1)/(g+1) for g in odds]
    for u in t:
        a = 1/(32*u)
        assert 0 < u <= F(1,4) and F(1,8) <= a <= F(1,4)
        assert abs(a*a-F(1,64)) <= F(1,250)
    A = [sum(lower_sqrt((1+s*u)*(1+s*v)/4) for s in [-1,1])
         for u,v in zip(t,t[1:])]
    assert all(0 < a < D for a in A)
    limit = (2*k+(c*c-1)*F(k+1,10))/(2*c)
    def excluded(m):
        return sum(lower_power(a,m) for a in A) > D*limit
    lo,hi = 0,10**9
    while lo+1 < hi:
        mid = (lo+hi)//2
        if excluded(mid):
            lo = mid
        else:
            hi = mid
    assert excluded(lo)
    print(k,c,hi,limit,sum(lower_power(a,lo) for a in A))
if __name__ == '__main__':
    for k in [2,5,10,20,28,30,40,50]:
        certificate(k,F(43,10))
