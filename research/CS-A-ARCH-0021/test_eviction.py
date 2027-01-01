from test_cache import cases,oracle
from cache import schedule
from fractions import Fraction as F
from math import gcd


def check(p,r,k):
    c,l,trace,_=schedule(p,r,k,hybrid=True)
    a,b,_,_=schedule(p,r,k)
    opt=oracle(p,r,k)
    assert b<=l<=opt<=c<=a
    prev=set()
    paid=0
    for x,t in zip(r,trace):
        assert x in t and t<=prev|{x} and sum(p[i][0] for i in t)<=k
        paid+=0 if x in prev else p[x][1]
        prev=t
    assert paid==c
    if p:
        sizes=[s for s,_ in p]
        M=max(sizes)//gcd(*sizes)
        assert M*c<=(4*M-2)*opt
    return a,b,c,l,opt


better=stronger=exact=0
for p,r,k in cases():
    a,b,c,l,opt=check(p,r,k)
    better+=c<a
    stronger+=l>b
    exact+=c==l
print(better,stronger,exact)
for p,k in [([(11,9),(12,10),(13,11)],35),([(100,10),(50,1),(51,100)],200)]:
    print(check(p,[0,1,2]*125,k))
