"""Exhaustive small cube matching checks. Bin Huang, Codex assisted."""
from itertools import combinations_with_replacement
from fractions import Fraction as Q
from peak import limit

def edge_vectors(n,R):
    m=n-1
    for i in range(n):
        for y in range(2**n):
            if y & (1<<i): continue
            def val(x):
                d=bin((x^y)&~(1<<i)).count('1')
                return (-1)**d/(1+(Q(R)-1)*d/m)
            yield y,y^(1<<i),[val(x) for x in range(2**n)]

def matchings(unused,edges):
    if not unused:
        yield []
        return
    x=min(unused)
    for e in edges:
        a,b,_=e
        if a==x and b in unused:
            for rest in matchings(unused-{a,b},edges):
                yield [e]+rest

def check(n,R,selection):
    deg=[0]*2**n
    g=[Q(0)]*2**n
    for a,b,v in selection:
        deg[a]+=1
        deg[b]+=1
        g=[s+t for s,t in zip(g,v)]
    assert sum(g)==len(selection)*2**n*limit(n,R)
    assert (len(set(g))==1)==(len(set(deg))==1)
    return len(set(g))==1

if __name__=='__main__':
    for n in (2,3,4):
        R=Q(2)
        edges=list(edge_vectors(n,R))
        count=sum(check(n,R,m) for m in matchings(set(range(2**n)),edges))
        assert count=={2:2,3:9,4:272}[n]
        print(n,count)
        if n==3:
            for k in range(1,6):
                flat=sum(check(n,R,s) for s in combinations_with_replacement(edges,k))
                assert flat==(9 if k==4 else 0)
                print(k,flat)
