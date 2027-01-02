"""Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted."""
from fractions import Fraction as Q
from math import inf


def graph(rows):
    """rows[u] lists (next_state, true_score, marks_route_eviction)."""
    for u, actions in enumerate(rows):
        if not actions:
            continue
        low = min(Q(str(c)) for v,c,m in actions)
        for j,(v,c,m) in enumerate(actions):
            if v not in range(len(rows)):
                raise ValueError(v)
            yield (u,v,(Q(str(c))-low)/2,m,j)


def threshold(rows, start=0):
    """Return least independent calibration radius and a lasso of edge IDs."""
    edges = list(graph(rows))
    n = len(rows)
    if start not in range(n):
        raise ValueError(start)
    d = [[0 if i==j else inf for j in range(n)] for i in range(n)]
    first = [[None]*n for _ in range(n)]
    for i,(u,v,c,_,_) in enumerate(edges):
        if c<d[u][v]:
            d[u][v],first[u][v] = c,i
    for k in range(n):
        for u in range(n):
            for v in range(n):
                alt = max(d[u][k],d[k][v])
                if alt<d[u][v]:
                    d[u][v],first[u][v] = alt,first[u][k]
    def path(u,v):
        out = []
        while u!=v:
            i = first[u][v]
            out.append(i)
            u = edges[i][1]
            assert len(out)<=n
        return tuple(out)
    value,i = min(((max(d[start][u],c,d[v][u]),i)
                   for i,(u,v,c,m,_) in enumerate(edges) if m),default=(inf,None))
    if value==inf:
        return inf,None
    u,v = edges[i][:2]
    return value,(path(start,u),i,path(v,u))
