from rounding import *
from itertools import product
from pairs import optimum
from cover import cover
count=frac=0
for n in range(1,8):
    for s in product(range(2),repeat=n):
        labels=list(zip(s,s[1:]))
        for h in range(1,len(set(labels))):
            x,y=relax(labels,h)
            chosen,cert=rounded(labels,h,x,y)
            assert sum(len(a) for _,a in match(labels,chosen,h))>=cert
            frac+=any(0<t<1 for t in y.values())
        for k in range(5):
            plan=solve_path(s,k)
            e=cover(s,k)[2]
            assert optimum(s,k)-e<=gain(s,plan)<=optimum(s,k)
            t=s
            for a,b,c,z in plan:
                assert c not in t and len(z)<len(t)
                assert tuple(x for y in z for x in ((a,b) if y==c else (y,)))==t
                t=z
            count+=1
print(count,frac)
# Distinct alternating labels, including adjacent fractional edges.
labels=list(range(128))
y={i:F(1) if i<60 else F(1,2) if i<68 else F(0) for i in labels}
x=[F(1) if i<59 and i%2==0 else F(1,2) if 60<=i<68 else F(0) for i in labels]
allowed,cert=rounded(labels,64,x,y)
g=match(labels,allowed,64)
assert 6144*cert>=3149*sum(x)
assert sum(len(a) for _,a in g)>=cert and len(g)<=64
print("large",cert,len(g))
