"""Surjective placement gap. Bin Huang (@benny108), assisted by Codex."""
from itertools import combinations,chain

def construct(sizes,b,H):
    if not sizes or min(sizes)<1 or b<1 or sum(sizes)%b or H<2:raise ValueError
    owner=list(chain.from_iterable([i]*x for i,x in enumerate(sizes)))
    n=len(owner)
    latency=[[0 if i==j else 1 if i//b==j//b else H for j in range(n)] for i in range(n)]
    arcs=[(i,j,1) for i in range(n) for j in range(n) if i!=j and owner[i]==owner[j]]
    return [1]*n,arcs,latency

def pack(sizes,b):
    """Exact search over whole items. A successful answer maps vertices to slots."""
    if not sizes or min(sizes)<1 or b<1 or sum(sizes)%b:raise ValueError
    offsets=[sum(sizes[:i]) for i in range(len(sizes))]
    def rec(items):
        if not items:return []
        first,*rest=items
        for k in range(len(rest)+1):
            for part in combinations(rest,k):
                group=(first,)+part
                if sum(sizes[i] for i in group)!=b:continue
                tail=rec([i for i in rest if i not in group])
                if tail is not None:
                    return [j for i in group for j in range(offsets[i],offsets[i]+sizes[i])]+tail
    order=rec(list(range(len(sizes))))
    return None if order is None else [order.index(j) for j in range(len(order))]
