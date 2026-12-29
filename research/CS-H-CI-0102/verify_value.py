"""Exact finite bounds in Appendix V. No sampled or stored observations."""
from fractions import Fraction as F
from math import comb, factorial, isqrt

def finite(size, a, b, threshold):
    if threshold > size:
        return F(0)
    if threshold <= 0:
        return F(1)
    # Bin(size, a/b) upper tail, summing integer numerators.
    term = comb(size, threshold)*a**threshold*(b-a)**(size-threshold)
    total = term
    for j in range(threshold, size):
        term, remainder = divmod(term*(size-j)*a,(j+1)*(b-a))
        assert not remainder
        total += term
    return F(total, b**size)

def bracket(n=100):
    # t=k=1, G=n² with n even.
    g=n*n
    a=(g+n)//2
    r=(g+n-2)//(n-1)
    assert n%2==0 and n>=4 and r<=g and (r-1)*(n-1)<g<=r*(n-1)
    size=F(1,20)
    base=finite(g,1,2,a)
    assert base>size
    power=size*finite(g,a,g,a)/base
    hit=finite(g,1,2,(g+r+1)//2)+finite(g,1,2,(g+r)//2+1)
    assert power<=size/hit
    return power,size/hit

def moving_bound():
    # G=10000, tau=100, kappa=1/100. At step j one needs S_j >= 100
    # and 99*S_j >= j. Up to m the required height is exactly 100.
    m, g, r = 9900, 10000, 100
    initial = finite(m,1,2,5000) + finite(m,1,2,5001)
    # Count surviving prefixes by reflection at 100. A prefix ending
    # below zero cannot reach 100 in the remaining 100 steps.
    state = {s: comb(m,(m+s)//2) - comb(m,(m+2*r-s)//2)
             for s in range(0,r,2)}
    # Separate verification by the hit probability for a constant barrier
    # at 101 through time 9999. To reach 102 on the last step the path
    # would already have had to hit 101, so that step adds nothing.
    second = initial
    for s, mass in state.items():
        d = 101-s
        second += F(mass,1<<m) * (finite(99,1,2,(99+d+1)//2)
                                 + finite(99,1,2,(99+d)//2+1))
    crossed = 0
    for j in range(m+1,g+1):
        crossed *= 2
        dest = {}
        for s, mass in state.items():
            for a in (s-1,s+1):
                if a >= r and 99*a >= j:
                    crossed += mass
                elif a+g-j >= r:
                    dest[a] = dest.get(a,0)+mass
        state = dest
    first = initial + F(crossed,1<<g)
    assert first == second
    return F(1,20)/first

def atan(inv, n):
    return sum(F((-1)**j,(2*j+1)*inv**(2*j+1)) for j in range(n))
def integral(n):
    return sum(F((-1)**j,2**j*factorial(j)*(2*j+1)) for j in range(n))
# Alternating series and Machin's identity.
pi_lo=16*atan(5,18)-4*atan(239,19)
pi_hi=16*atan(5,19)-4*atan(239,18)
scale=10**19
def sqrtfloor(q):
    return F(isqrt(q.numerator*scale**2//q.denominator),scale)
lower=F(1,20)/(1-2*integral(18)/(sqrtfloor(2*pi_hi)+F(1,scale)))
upper=F(1,20)/(1-2*integral(19)/sqrtfloor(2*pi_lo))
assert F(15757435937671,10**14)<lower<upper<F(15757435937673,10**14)
print('Limiting power and randomization probability',float(lower),float(2*upper))
lo,hi=bracket()
assert F(15643,100000)<lo<=hi<F(16247,100000)
print('Finite bounds',float(lo),float(hi))

tight = moving_bound()
assert lo < tight < F(15776,100000) < hi
print('Moving-boundary upper bound',float(tight))

# At the lower cutoff accept one third of ties before scaling.
tail = finite(10000,1,2,5050)
mass = F(comb(10000,5050),1<<10000)
H = tail - mass/3
assert H == (2*tail + finite(10000,1,2,5051))/3
q = F(1,20)/H
assert 0 < q < 1 and q*H == F(1,20)
assert lo < F(15676,100000) < q/2 < tight < F(15776,100000)
print('Tie-weighted guarantee and moving upper bound',float(q/2),float(tight))
