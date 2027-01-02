"""Exact check of Table 1. Bin Huang, OpenAI Codex assisted."""
from itertools import product
from fractions import Fraction as Q

def gaps(bits,eps=Q(0)):
    for i,(center,u) in enumerate([((0,0),-7),((0,1),7),((1,1),-7)]):
        y=bits[:i]+bits[i+1:]
        s,t=[int(a!=b) for a,b in zip(y,center)]
        numerator=(1-eps)*(-1)**(bits[i]+sum(center))+(2+eps/3)*Q(u,10)*(s-t)
        yield numerator/(1+2*(s+t))

for bits in product((0,1),repeat=3):
    signed=[(-1)**sum(bits)*x for x in gaps(bits)]
    assert sum(signed)==Q(2,5)
    print(''.join(map(str,bits)),*map(str,signed))
    for j in range(1,11):
        e=Q(1,10**j)
        assert abs((-1)**sum(bits)*sum(gaps(bits,e))/3-Q(2,15))<=2*e
