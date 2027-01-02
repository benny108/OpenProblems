"""Lift the parity edge separation to additional bits. Bin Huang, Codex assisted."""
from itertools import product
from fractions import Fraction as Q
from peak import limit,score,sign

def coefficient(n,R):
    assert n>=3 and R>1
    a=Q(n-1)/(R-1)
    return (3*a+n-2+a*(a+1)/(a+n-1))/4

def bank(n,R,eps):
    c=coefficient(n,R)
    if not (0<eps<1 and c<=1):
        raise ValueError("invalid perturbation or mismatch values exceed one")
    delta=(Q(R)-1)/(n-1)
    base=Q(eps)/n
    for y in product((0,1),repeat=n-3):
        for i,(center,u) in enumerate([((0,0),-c),((0,1),c),((1,1),-c)]):
            mass=[(base+delta*j,base+delta*(1-j)) for j in center+y]
            val=[(v*j,v*(1-j)) for j,v in zip(center,(u,-u))]+[(0,0)]*(n-3)
            mass.insert(i,(1-eps,1-eps))
            val.insert(i,(sign(center),-sign(center)))
            beta=sign(y)*(1-eps)*delta/(base+delta)
            val=[tuple(w*(sign(y) if j==i else beta) for w in pair) for j,pair in enumerate(val)]
            yield base,0,mass,val

if __name__=='__main__':
    count=0
    for n,R in [(3,5),(4,7),(5,17),(5,33)]:
        for eps in [Q(1,10),Q(1,1000)]:
            h=list(bank(n,R,eps))
            assert len(h)==3*2**(n-3)
            for _,_,mass,val in h:
                assert min(map(min,mass))>0
                assert all(abs(w)<=1 for pair in val for w in pair)
                assert eps/n+sum(map(min,mass))==1
                assert eps/n+sum(map(max,mass))==R
            for x in product((0,1),repeat=n):
                assert sign(x)*sum(score(t,x) for t in h)==len(h)*(1-eps)*limit(n,R)
                count+=1
        print(n,R,coefficient(n,R),len(h))
    print(count,'exact scores')
