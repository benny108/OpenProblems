from bounded import certified
from itertools import product
from pairs import gain,optimum


def check(s,k,limit):
    plan,upper,width,peak=certified(s,k,limit)
    g=gain(s,plan)
    opt=optimum(s,k)
    assert g<=opt<=upper and 2*g>=opt and len(plan)<=k,(s,k,limit,g,opt,upper)
    if limit is not None:
        assert width<=limit
    for a,b,c,t in plan:
        assert c not in s and len(t)<len(s)
        assert tuple(x for y in t for x in ((a,b) if y==c else (y,)))==s
        s=t
    return g==opt,g==upper,2*g>upper,peak


for limit in (0,1,2,None):
    results=[check(s,3,limit) for s in product(range(2),repeat=9)]
    print(limit,*(sum(row[i] for row in results) for i in range(3)),max(row[3] for row in results))
total=0
for alphabet,n in [(2,8),(3,6)]:
    for length in range(n+1):
        for s in product(range(alphabet),repeat=length):
            for k in range(5):
                check(s,k,None)
                total+=1
print(total)
