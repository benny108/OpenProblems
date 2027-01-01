from itertools import product
from slot_bound import packing,slots
from pairs import gain,optimum
from packing import pack

count=extra=high=eligible=0
for alphabet,limit in [(2,10),(3,7)]:
    for n in range(limit+1):
        for s in product(range(alphabet),repeat=n):
            for k in range(5):
                p,u,groups=packing(s,k)
                val=gain(s,p)
                opt=optimum(s,k)
                assert val<=opt<=u<=slots(s,k)
                assert len(p)<=k
                t=s
                for a,b,c,z in p:
                    assert c not in t and len(z)<len(t)
                    assert tuple(x for y in z for x in ((a,b) if y==c else (y,)))==t
                    t=z
                bonus=sum(x-2 for x in groups)
                if 5*u<=10*min(k,max(0,n-1))+6*bonus:
                    assert 7*opt<=12*val
                    eligible+=1
                    if k and pack(s,k)[2]>2:
                        extra+=1
                        if u>2*k:
                            high+=1
                count+=1
print(count,eligible,extra,high)
