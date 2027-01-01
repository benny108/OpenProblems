"""Ordered block placement. Bin Huang (@benny108), assisted by OpenAI Codex."""

def place(weights, p):
    """Minimize peak load over contiguous partitions of topologically ordered blocks."""
    if type(p) is not int or p < 1 or any(type(x) is not int or x < 0 for x in weights):
        raise ValueError
    def greedy(cap):
        group = cost = 0
        result = []
        for x in weights:
            if cost + x > cap:
                group += 1
                cost = 0
            cost += x
            result.append(group)
        return result

    lo, hi = max(weights, default=0), sum(weights)
    while lo < hi:
        mid = (lo + hi) // 2
        if greedy(mid)[-1] < p:
            hi = mid
        else:
            lo = mid + 1
    return greedy(lo), lo

if __name__ == '__main__':
    from itertools import product, combinations_with_replacement
    from threshold import project, strict
    count = 0
    for n in range(6):
        for p in range(1,5):
            latency = [[10**9 * (i != j) for j in range(p)] for i in range(p)]
            edges = [(i,j,1) for i in range(n) for j in range(i+1,n)]
            for w in product(range(4),repeat=n):
                a, cap = place(w,p)
                opt = min(max(sum(x for x,k in zip(w,b) if k == i) for i in range(p))
                          for b in combinations_with_replacement(range(p),n))
                assert cap == opt and p*cap <= sum(w)+(p-1)*max(w, default=0)
                arcs = project(w,a,edges,latency)
                assert strict(p,arcs,cap) is None and strict(p,arcs,cap+1) is not None
                count += 1
    print(count, 'ordered placement cases passed')
