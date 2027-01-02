"""Compare against explicit policy trees. Bin Huang, OpenAI Codex assisted."""
from fractions import Fraction as F
from itertools import product
from flash import menus,capacity,renewal


def all_plans(s,children,step,reset):
    actions = []
    for t in range(2):
        opts = {(reset(s,t),1)}
        for u in children(s,t):
            for c,l in all_plans(u,children,step,reset):
                opts.add((step(s,t,u)+c,l+1))
        actions.append(opts)
    return {((a+2*b)/F(3),(x+2*y)/F(3)) for (a,x),(b,y) in product(*actions)}


count = 0
for flags in product((0,1),repeat=6):
    risks = [flags[:3]+(0,),flags[3:]+(0,)]
    reset = lambda s,t: 3+s+t
    step = lambda s,t,u: bin(s^u).count('1')+t+risks[t][u]
    for cap in (1,2):
        start,children = menus(2,1,0,cap,risks,0)
        g,policy,_ = renewal(start,children,[F(1,3),F(2,3)],reset,step)
        assert g==min(c/l for c,l in all_plans(start,children,step,reset))
        win = set(range(4))
        depth = 0
        while True:
            win = {s for s in range(4) if all(any(u in win and u!=s and u&s==u and
                   bin(u^s).count('1')<=cap and risks[t][u]==0 for u in range(4)) for t in range(2))}
            if start not in win:
                break
            depth += 1
        assert capacity(start,children,2)[0]==depth
        count += 1
for cap in (0,1):
    start,children = menus(2,2,2,cap,[[0]*64],0)
    assert capacity(start,children,1)[0]==(6 if cap else 2)
print(count,'capacity and renewal cases, plus two auxiliary cases passed')
