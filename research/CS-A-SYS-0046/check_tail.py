"""Compare to full latency histories reconstructed from schedule witnesses."""
from fractions import Fraction as F
from itertools import product
from math import ceil
from batch import pareto


def replay(args, trace, q):
    arrivals, remote, buy, base, batch = args
    resident = set()
    clocks = [[] for _ in arrivals]
    busy = 0
    now = min(arrivals)
    for start, team, copies, finish in trace:
        remaining = {i for i,row in enumerate(remote) if len(clocks[i])<len(row)}
        assert start == max(now,min(arrivals[i] for i in remaining))
        assert set(team)<=remaining and all(arrivals[i]<=start for i in team)
        assert 0 < len(team) <= batch and set(copies)<=set(team)-resident
        resident.update(copies)
        read = sum(remote[i][len(clocks[i])] for i in team if i not in resident)
        busy += read
        now = start + base[len(team)-1] + read + sum(buy[i] for i in copies)
        assert now == finish
        for i in team:
            clocks[i].append(now)
    assert list(map(len,clocks)) == list(map(len,remote))
    def rank(samples):
        return sorted(samples)[ceil(q*len(samples))-1] if samples else 0
    return (rank([c[0]-t for c,t in zip(clocks,arrivals)]),
            rank([y-x for c in clocks for x,y in zip(c,c[1:])]),
            F(busy,now-min(arrivals)))


count = 0
for remote, arrivals, batch, q in product(
        [((1,), (5,)), ((3,1,4),(1,5,2)), ((1,2),(3,4),(2,))],
        [0,2,9], (1,2), (F(1,3),F(1,2),F(2,3),F(99,100),F(1))):
    n = len(remote)
    args = ((0,)*(n-1)+(arrivals,), remote, (4,)*n, (1,2), batch)
    full = pareto(*args, prune=False, q=q)
    assert all(key==replay(args,path,q) for key,path in full.items())
    result = pareto(*args,q=q)
    assert all(key==replay(args,path,q) for key,path in result.items())
    assert set(result)=={x for x in full if not any(
        y!=x and all(u<=v for u,v in zip(y,x)) for y in full)}
    count += 1
print(count, 'quantile frontiers matched')
