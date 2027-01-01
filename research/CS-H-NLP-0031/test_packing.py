from itertools import product
from pairs import optimum,gain
from packing import pack

def check(s,k):
    plan,upper,cap,g=pack(s,k)
    val=gain(s,plan)
    opt=optimum(s,k)
    assert val<=opt<=upper and len(plan)<=k
    if cap<=2:
        assert 12*val>=7*opt,(s,k,val,opt)
    for a,b,c,t in plan:
        assert c not in s and len(t)<len(s)
        assert tuple(x for y in t for x in ((a,b) if y==c else (y,)))==s
        s=t
    return cap<=2, opt>0 and 12*val>=7*upper

total=covered=0
for alphabet,limit in [(2,10),(3,7)]:
    for length in range(limit+1):
        for s in product(range(alphabet),repeat=length):
            for k in range(5):
                ok,_=check(s,k)
                total+=1
                covered+=ok
print(total,covered)
