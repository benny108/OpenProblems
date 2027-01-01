from itertools import product
from pairs import solve,disjoint,greedy,gain,optimum

def check(s,k,plan):
    assert len(plan)<=k
    for a,b,c,t in plan:
        assert c not in s
        assert tuple(v for z in t for v in ((a,b) if z==c else (z,)))==s
        s=t

n=hits=improved=0
worst=(1,None)
for length in range(10):
    for s in product(range(2),repeat=length):
        for k in range(4):
            plan=solve(s,k)
            check(s,k,plan)
            g=gain(s,plan)
            opt=optimum(s,k)
            ref=max(gain(s,list(greedy(s,k,True))),gain(s,list(greedy(s,k))),gain(s,disjoint(s,k,'parity')))
            assert ref<=g<=opt<=2*g
            n+=1
            hits+=g==opt
            if g>ref:
                if not improved:print('first strict gain',s,k,ref,g,opt)
                improved+=1
            if opt and g/opt<worst[0]:
                worst=(g/opt,(s,k,g,opt))
print(n,hits,improved,worst)
