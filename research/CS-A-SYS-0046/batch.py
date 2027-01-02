"""Bin Huang (@benny108), OpenAI Codex assisted. Integer tick service model."""
from itertools import combinations, product
from fractions import Fraction


def pareto(arrivals, remote, buy, base, batch, prune=True, *, q=1, elapsed=False):
    """Nearest-rank TTFT and TBT at q, CXL duty fraction (all minimized) to a schedule.
    Set elapsed=True to append makespan as a fourth minimized metric.
    remote[i][t] is the serialized cost of a coalesced sparse line request.
    base[s-1] is the shared nontransfer time for s simultaneous decodes.
    """
    n = len(arrivals)
    if not (n == len(remote) == len(buy) and n and 1 <= batch <= len(base)):
        raise ValueError
    if any(not row for row in remote) or any(type(x)!=int or x<0 for row in remote for x in row):
        raise ValueError
    if any(type(x)!=int or x<0 for x in arrivals) or any(
            type(x)!=int or x<=0 for x in (*buy,*base)):
        raise ValueError
    end = tuple(map(len, remote))
    q = Fraction(str(q))
    if not 0 < q <= 1:
        raise ValueError("q must be in (0,1]")
    # Retain exactly the largest N-ceil(q*N)+1 observations per metric.
    def width(size):
        return int((1-q)*size)+1
    a, b = width(n), width(sum(end)-n)
    def extend(label, ft, tb, read):
        first = sorted((*label[:a], *ft), reverse=True)[:a]
        gaps = sorted((*label[a:a+b], *tb), reverse=True)[:b]
        return (*first, *gaps, label[-1]+read)
    states = [{} for _ in range(sum(end)+1)]
    states[0][((0,)*n,0,min(arrivals),tuple(arrivals))] = {(0,)*(a+b+1): ()}

    def insert(pool, key, trace):
        def dominates(a,b):
            return all(x<=y for x,y in zip(a,b))
        if prune:
            if any(dominates(a,key) for a in pool):
                return
            for a in list(pool):
                if dominates(key,a):
                    del pool[a]
        pool[key] = trace

    result = {}
    for level, layer in enumerate(states):
        for (pos,mask,now,last), labels in layer.items():
            if pos == end:
                for label, trace in labels.items():
                    duration = now-min(arrivals)
                    key = (label[a-1],label[a+b-1],Fraction(label[-1],duration))
                    insert(result,key+(duration,) if elapsed else key,trace)
                continue
            active = [i for i in range(n) if pos[i]<end[i]]
            now = max(now,min(arrivals[i] for i in active))
            ready = [i for i in active if arrivals[i]<=now]
            for s in range(1,min(batch,len(ready))+1):
                for team in combinations(ready,s):
                    cold = [i for i in team if not mask>>i&1]
                    for flags in product((0,1),repeat=len(cold)):
                        copy = tuple(i for i,f in zip(cold,flags) if f)
                        read = sum(remote[i][pos[i]] for i in cold if i not in copy)
                        finish = now+base[s-1]+read+sum(buy[i] for i in copy)
                        nxt = tuple(p+(i in team) for i,p in enumerate(pos))
                        bits = mask | sum(1<<i for i in copy)
                        times = tuple(0 if nxt[i]==end[i] else finish if i in team else last[i]
                                      for i in range(n))
                        pool = states[level+s].setdefault((nxt,bits,finish,times),{})
                        ft = tuple(finish-last[i] for i in team if not pos[i])
                        tb = tuple(finish-last[i] for i in team if pos[i])
                        for label,trace in labels.items():
                            insert(pool,extend(label,ft,tb,read),
                                   trace+((now,team,copy,finish),))
    return result
