from itertools import product
from sweep import encode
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
                multiple+=groups>1
                total+=1
print(total,multiple)
for m in (2,8,32,128):
    s=tuple(x for i in range(m) for x in (3*i,3*i+1,3*i,3*i+1,3*i+2))
    groups,count=check(s,m,2*m)
    assert groups==1
    print(m,count)
blocks=[(0,1,0,1),(0,0,0,0),(0,1,0,1,0,1),(1,0,0,1,0,0)]
mixed=0
for left,right in product(blocks,repeat=2):
    s=left+(7,)+tuple(2+x for x in right)
    for k in range(1,5):
        groups,count=check(s,k,optimum(s,k))
        assert groups>=1
        mixed+=1
print('mixed budget cases',mixed)
from components import families
for m in (4,10,32,128):
    chain=tuple(x for i in range(m+1) for x in (i,i+1,i+2,m+3+i))
    assert list(map(len,families(chain)))==[m]
    # Each triple permits one disjoint pair. Every internal pair occurs twice.
    # m even: m/2 alternating pairs save m, remaining m/2 single-use merges.
    # With j active pairs the net saving beyond budget is <= min(j,m+1-j).
    width,peak=check(chain,m,m+m//2)
    assert width==1
    print('chain',m,width,peak)
