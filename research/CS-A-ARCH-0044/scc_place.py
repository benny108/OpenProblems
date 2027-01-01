"""Idle-allowed SNN placement. Bin Huang (@benny108), assisted by OpenAI Codex."""
from ordered import place


def partition(weights, edges, p):
    """Return vertex assignment, period, and topologically ordered SCCs."""
    n = len(weights)
    if any(type(x) is not int or x < 0 for x in weights):
        raise ValueError("nonnegative integer loads required")
    out = [[] for _ in weights]
    rev = [[] for _ in weights]
    for u, v, lag in edges:
        if not (0 <= u < n and 0 <= v < n and lag >= 1):
            raise ValueError("invalid synapse")
        out[u].append(v)
        rev[v].append(u)

    # Iterative Kosaraju with a suspended neighbor iterator per DFS frame.
    seen, finish = set(), []
    for root in range(n):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(out[root]))]
        while stack:
            u, children = stack[-1]
            v = next(children, None)
            if v is None:
                finish.append(u)
                stack.pop()
            elif v not in seen:
                seen.add(v)
                stack.append((v, iter(out[v])))

    blocks = []
    seen.clear()
    for root in reversed(finish):
        if root in seen:
            continue
        block = [root]
        seen.add(root)
        for u in block:
            for v in rev[u]:
                if v not in seen:
                    seen.add(v)
                    block.append(v)
        blocks.append(block)
    ids, cap = place([sum(weights[v] for v in b) for b in blocks], p)
    assignment = [None] * n
    for i, block in zip(ids, blocks):
        for v in block:
            assignment[v] = i
    return assignment, cap, blocks


if __name__ == "__main__":
    from itertools import permutations, product
    from fractions import Fraction
    from threshold import project, strict
    count = 0
    for n in range(5):
        pairs = list(permutations(range(n), 2))
        w = [2, 0, 3, 1][:n]
        for mask in range(1 << len(pairs)):
            edges = [(i,j,1+i%2) for k,(i,j) in enumerate(pairs) if mask >> k & 1]
            reach = [{i} for i in range(n)]
            for i,j,_ in edges:
                reach[i].add(j)
            for k,i in product(range(n), repeat=2):
                if k in reach[i]:
                    reach[i].update(reach[k])
            p = 2
            a, cap, blocks = partition(w, edges, p)
            idx = {v:i for i,b in enumerate(blocks) for v in b}
            assert all((idx[u] == idx[v]) == (v in reach[u] and u in reach[v])
                       for u,v in pairs)
            assert all(idx[u] <= idx[v] and a[u] <= a[v] for u,v,_ in edges)
            latency = [[0,12],[12,0]]
            arcs = project(w,a,edges,latency)
            assert strict(p,arcs,cap) is None and strict(p,arcs,cap+1) is not None
            # Every assignment has period >= cap/(2-1/p) under this metric.
            for b in product(range(p),repeat=n):
                assert strict(p,project(w,b,edges,latency),Fraction(2*cap,3)) is None
            count += 1
    print(count, "graphs passed")
