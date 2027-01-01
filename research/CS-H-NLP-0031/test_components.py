from itertools import product
from components import encode
from pairs import gain,optimum


def check(s,k,expected):
    plan,groups,count=encode(s,k)
    assert gain(s,plan)==expected and len(plan)<=k,(s,k,expected,plan)
    for a,b,c,t in plan:
        assert len(t)<len(s) and c not in s
        assert tuple(x for y in t for x in ((a,b) if y==c else (y,)))==s
        s=t
    return groups,count


total=multiple=0
for alphabet,limit in [(2,9),(3,7)]:
    for length in range(limit+1):
        for s in product(range(alphabet),repeat=length):
            for k in range(5):
                groups,count=check(s,k,optimum(s,k))
                multiple+=len(groups)>1
                total+=1
print(total,multiple)
for m in (2,8,32,128):
    s=tuple(x for i in range(m) for x in (3*i,3*i+1,3*i,3*i+1,3*i+2))
    groups,count=check(s,m,2*m)
    assert groups==[1]*m and count==2*m
    print(m,count)
blocks=[(0,1,0,1),(0,0,0,0),(0,1,0,1,0,1),(1,0,0,1,0,0)]
mixed=0
for left,right in product(blocks,repeat=2):
    s=left+(7,)+tuple(2+x for x in right)
    for k in range(1,5):
        groups,count=check(s,k,optimum(s,k))
        assert len(groups)>=2
        mixed+=1
print('mixed budget cases',mixed)
