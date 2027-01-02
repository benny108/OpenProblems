"""Exact bottleneck order and a strict-sublevel cut. Bin Huang, Codex assisted."""
from heapq import heappop, heappush


def children(mask):
    left = mask
    while left:
        bit = left & -left
        yield mask ^ bit
        left ^= bit


def solve(n, loss):
    """Bits set in mask are pending. Return peak, bit indices, lower cut.
    The loss oracle must return finite totally ordered numbers.
    """
    if type(n)!=int or n<0:
        raise ValueError
    start = (1<<n)-1
    parent = {start:None}
    frontier = [(loss(start),start)]
    seen = {}
    while frontier:
        cost,x = heappop(frontier)
        seen[x] = cost
        if x==0:
            order = []
            while parent[x] is not None:
                y = parent[x]
                order.append((x^y).bit_length()-1)
                x = y
            return cost,tuple(reversed(order)),frozenset(i for i,c in seen.items() if c<cost)
        for y in children(x):
            if y not in parent:
                parent[y] = x
                heappush(frontier,(max(cost,loss(y)),y))


def verify(n, loss, result):
    cost,order,cut = result
    x = (1<<n)-1
    if sorted(order)!=list(range(n)) or 0 in cut or (x not in cut and loss(x)<cost):
        return False
    peak = loss(x)
    for i in order:
        x ^= 1<<i
        peak = max(peak,loss(x))
    if peak!=cost:
        return False
    return all(0<y<1<<n and all(z in cut or loss(z)>=cost for z in children(y))
               for y in cut)
