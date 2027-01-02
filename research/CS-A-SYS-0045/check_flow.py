"""Check a two-world nonclairvoyance example and the prefix charge."""
from throughput import solve
from fractions import Fraction
from itertools import combinations

for M in range(1,10):
    for L in range(1,M+1):
        for k in range(L):
            for xs in combinations(range(1,L),k):
                for base,unit in ((0,1),(3,2)):
                    work = unit*(L+sum(xs))+base*k
                    rhs = (M*(M+1)*unit+2*(M-1)*base)*L
                    assert 2*M*work<=rhs
                    if L==M and k==L-1:
                        assert 2*M*work==rhs

for z in (1,4,7):
    worlds = [(((1,z),(d,0)),((1,z),(d,0))) for d in (1,2)]
    v,tree,opt = solve((0,0),worlds,3)
    assert v==1 and opt==(z+3,min(2*z+6,z+7))
    a,_,other = solve((0,0),worlds,3,zero=True)
    assert other==opt and a==Fraction(2*z+3,z+3)
print('charge and two-world examples passed')
