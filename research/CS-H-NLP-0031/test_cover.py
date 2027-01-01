from itertools import product
from cover import cover
from pairs import gain,optimum


count=extra=high=eligible=0
for alphabet,limit in [(2,10),(3,7)]:
    for n in range(limit+1):
        for s in product(range(alphabet),repeat=n):
            for k in range(5):
                p,d,e=cover(s,k)
                val=gain(s,p)
                opt=optimum(s,k)
                assert val<=opt and 8*val>=5*(opt-d-e)
                assert len(p)<=k
                t=s
                for a,b,c,z in p:
                    assert c not in t and len(z)<len(t)
                    assert tuple(x for y in z for x in ((a,b) if y==c else (y,)))==t
                    t=z
                count+=1
                if d+e==0:
                    eligible+=1
                if 5*(d+e)<opt:
                    extra+=1
print(count,eligible,extra)
