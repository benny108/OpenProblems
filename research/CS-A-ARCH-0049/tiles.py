"""Steady-state panel menu, exact rational costs. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F
from itertools import product
from cross import windows


def divisors(n):
    return [i for i in range(1,n+1) if n%i==0]


def schedule(m,v,prices):
    a,b,c = prices
    z = min(m,v) if c<=a+b else 0
    return (m-z)*a+(v-z)*b+z*c,z


def candidates(shape,s,cap1,cap2,bw1,rm,rv,prices,fused,bound=127,carry=127):
    """Return (tile, compute/L1 floor, L2 traffic, paired work).
    Time normalized by multiplying seconds by nominal matrix rate.
    """
    M,N,K = shape
    if min(M,N,K,s,cap1,cap2,bw1,rm,rv,*prices)<=0 or min(bound,carry)<0:
        raise ValueError
    for m,n,k in product(*map(divisors,shape)):
        for r in divisors(k):
            if carry+r*bound**2>2**31-1:
                continue
            staging = 0 if fused else 4*m*n
            if (m+n)*r+4*m*n+staging>cap1 or (m+n)*k+4*m*n+staging>cap2:
                continue
            reductions = s*M*N*(K//r)
            matrix = s*M*N*K
            vector = F(reductions*rm,rv)
            a,b,c = prices
            compute,z = schedule(matrix,vector,prices) if fused else (matrix*a+vector*b,0)
            # Panels are reloaded for each output block. A partial tile
            # stays resident across the K traversal, then writes out once.
            traffic = s*M*N*K*(F(1,m)+F(1,n))+4*s*M*N
            if not fused:
                traffic += 8*reductions
            yield (m,n,k,r),max(compute,traffic*F(rm,bw1)),traffic,z


def best(menu,x):
    if x<=0:
        raise ValueError
    return min((max(c,b/F(x)),tile) for tile,c,b,_ in menu)


if __name__=='__main__':
    tests = 0
    for m,v,a,b,c in product(range(9),range(9),range(1,5),range(1,5),range(1,10)):
        value,z = schedule(m,v,(a,b,c))
        assert value==min((m-i)*a+(v-i)*b+i*c for i in range(min(m,v)+1))
        # For exact workloads the dual prices may be signed.
        u,w = ((a,b) if c>=a+b else ((c-b,b) if m<=v else (a,c-a)))
        assert u<=a and w<=b and u+w<=c and m*u+v*w==value
        tests += 1
    print(tests,'overlap checks')
    for cap1,cap2,c in product((32,64,128),(128,256),(F(3,2),F(5,2))):
        args = ((8,8,8),2,cap1,cap2,64,16,4,(1,1,c))
        f,u = [list(candidates(*args,mode)) for mode in (True,False)]
        intervals = windows([(a,b) for _,a,b,_ in f],[(a,b) for _,a,b,_ in u])
        for x in (F(1,8),F(1,2),F(1),F(2),F(4)):
            assert (best(f,x)[0]<best(u,x)[0])==any(
                l<x and (h is None or x<h) for l,h in intervals)
        assert not list(candidates(*args,True,bound=46341))
    print('60 menu comparisons and 12 overflow checks')
