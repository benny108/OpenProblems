"""Replay the same policy against each possible future. Bin Huang, Codex assisted."""
from dispatch import plan
from batch import pareto
from fractions import Fraction as F
from itertools import product
from math import inf

def replay(args,tree):
    arrivals,rows,buy,base,batch = args
    ticks = [[] for _ in rows]
    resident = set()
    now = min(arrivals)
    while tree:
        active = [i for i,r in enumerate(rows) if len(ticks[i])<len(r)]
        now = max(now,min(arrivals[i] for i in active))
        ready = [i for i in active if arrivals[i]<=now]
        fees = {i:rows[i][len(ticks[i])] for i in ready}
        team,copy,tree = tree[tuple(fees.values())]
        assert 0<len(team)<=batch and set(team)<=set(ready) and set(copy)<=set(team)-resident
        resident.update(copy)
        now += base[len(team)-1]+sum(buy[i] for i in copy)+sum(fees[i] for i in team if i not in resident)
        for i in team:
            ticks[i].append(now)
    assert list(map(len,ticks))==list(map(len,rows))
    return now-min(arrivals)

# Same observed first request. A gap deadline of 3 forces a first-step purchase
# to protect against the expensive second request.
cases = (((2,0),), ((2,6),))
assert plan((0,),cases,(4,),(1,),1)[0]==F(4,3)
assert plan((0,),cases,(4,),(1,),1,limits=(5,3))[0]==F(3,2)
count = 0
for delay,cap,m in product((0,1,7),(1,2),(2,4,8)):
    cases = tuple(((2,x),(1,y)) for x,y in product((0,6),repeat=2))
    arrivals,buy,base = (0,delay),(m,m),(1,1)
    value,tree,opts = plan(arrivals,cases,buy,base,cap)
    ratios = []
    for rows,opt in zip(cases,opts):
        args = (arrivals,rows,buy,base,cap)
        # Independently retain makespan as a fourth metric via a separate
        # offline enumeration for these tiny integer instances.
        schedules = pareto(*args,prune=False,elapsed=True)
        assert opt == min(key[-1] for key in schedules)
        ratios.append(F(replay(args,tree),opt))
        count += 1
    assert max(ratios)==value
print(count,'policy paths replayed')
