from itertools import product
from reuse import core
from pairs import optimum,gain


def verify(s,k):
    plan,n=core(s,k)
    g=gain(s,plan)
    assert len(plan)<=k and g==optimum(s,k),(s,k,plan)
    for a,b,c,t in plan:
        assert c not in s and len(t)<len(s)
        assert tuple(x for y in t for x in ((a,b) if y==c else (y,)))==s
        s=t
    return n,g


cases=nodes=solved=0
for alphabet,limit in [(2,9),(3,6)]:
    for length in range(limit+1):
        for s in product(range(alphabet),repeat=length):
            for k in range(5):
                visited,g=verify(s,k)
                cases+=1
                if alphabet==2 and length==9 and k==3:
                    nodes+=visited
                    solved+=visited<=16
print('cases, total core states for binary length 9 k=3, within 16:',cases,nodes,solved)
for s in ('0001100111','010010110','001011110','000000000000'):
    print(s,verify(tuple(map(int,s)),3))
