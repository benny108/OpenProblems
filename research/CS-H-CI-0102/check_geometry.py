"""Appendix I. Exact checks on the full assignment and label space."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod, comb

def require(ok):
    if not ok:
        raise ArithmeticError("Geometry check failed")

def rectangle(d,u):
    return [(0,0),(d,u),(d,0),(0,u)]

def smooth(z,p):
    return all((p[i]-p[j])**2 <= sum((a-b)**2 for a,b in zip(z[i],z[j]))
               for i,j in combinations(range(len(z)),2))

def centered(t):
    return [(1+x*v)/2 for v in t for x in (-1,1)]

def law(v):
    mass=[]
    for x,y in product(product((0,1),repeat=2),repeat=2):
        def probability(s):
            p=centered([s*v]*2)
            return prod(p[2*i+x[i]] if y[i] else 1-p[2*i+x[i]] for i in range(2))/4
        r=(probability(1)+probability(-1))/2
        agree=(x[0]==y[0])==(x[1]==y[1])
        require(r==(1+(1 if agree else -1)*v*v)/16)
        mass.append(r)
    require(sum(mass)==1)
    return mass

def binomial(n,v):
    q=(1+v*v)/2
    return [comb(n,k)*q**k*(1-q)**(n-k) for k in range(n+1)]

def overlap(a,b):
    return sum(map(min,a,b))

def check(u,d):
    z=rectangle(d,u)
    for sign in (-1,1):
        require(smooth(z,centered([sign*u]*2)))
        require(not smooth(z,centered([sign*d]*2)))
    # All centered vertices at the smaller cross-distance cap.
    for t in product((-u,u),repeat=2):
        require(smooth(z,centered(t)))
    a,b=law(u),law(d)
    require(overlap(a,b)==1-(d*d-u*u)/2)
    for n in (1,2,3):
        direct=sum(min(prod(a[i] for i in seq),prod(b[i] for i in seq))
                   for seq in product(range(16),repeat=n))
        require(direct==overlap(binomial(n,u),binomial(n,d)))

if __name__=='__main__':
    for u,d in combinations([F(i,8) for i in range(1,8)],2):
        check(u,d)
    print("21 rectangles, 1 to 3 copies, full observation overlap verified")
