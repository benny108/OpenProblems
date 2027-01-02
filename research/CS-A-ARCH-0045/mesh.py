"""Exact 256-site routing witnesses. Bin Huang, assisted by OpenAI Codex."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations

sites = list(product(range(16),repeat=2))


def bridge(edge):
    a,b = edge
    return (a[0]<8)!=(b[0]<8)


def xy(a,b):
    x,y = a
    for dim in (0,1):
        while (x,y)[dim]!=b[dim]:
            step = 1 if (x,y)[dim]<b[dim] else -1
            dest = (x+step,y) if dim==0 else (x,y+step)
            yield (x,y),dest
            x,y = dest


def rank(edge):
    (x,y),(u,v) = edge
    if x!=u:
        return x if x<u else 15-x
    return 16+(y if y<v else 15-y)


def all_pairs():
    loads = Counter()
    for a,b in permutations(sites,2):
        path = list(xy(a,b))
        assert len(path)==sum(abs(i-j) for i,j in zip(a,b))
        assert sum(map(bridge,path))<=1
        assert all(rank(e)<rank(f) for e,f in zip(path,path[1:]))
        loads.update(path)
    assert max(loads.values())==1024
    assert len(loads)==960
    assert [loads[e] for e in loads if bridge(e)]==[1024]*32
    return loads


def tree(row):
    # Root (7,row). Each half has a vertical spine and eight-site rows.
    parent = {}
    for x,y in sites:
        spine = 7 if x<8 else 8
        if x!=spine:
            parent[x,y]=(x+(1 if x<spine else -1),y)
        elif y!=row:
            parent[x,y]=(x,y+(1 if y<row else -1))
        elif x==8:
            parent[x,y]=(7,row)
    assert sum(map(bridge,parent.items()))==1
    for u in sites:
        visited = set()
        while u in parent:
            assert u not in visited
            visited.add(u)
            v = parent[u]
            assert sum(abs(i-j) for i,j in zip(u,v))==1
            u = v
        assert u==(7,row)
    return parent


def striped():
    loads = Counter()
    for row in range(16):
        for u,v in tree(row).items():
            loads[u,v] += F(1,16)
            loads[v,u] += F(1,16)
    assert max(loads.values())==1
    assert [loads[e] for e in loads if bridge(e)]==[F(1,16)]*32
    return loads


def rate(loads,b,h):
    return min(h,min((b if bridge(e) else 1)/w for e,w in loads.items()))


if __name__=='__main__':
    a,r = all_pairs(),striped()
    assert rate(a,1,1)==F(1,1024)
    count = 0
    for k,j in product(range(4,21),range(25)):
        b,h = F(1,2**k),F(1,2**j)
        assert rate(a,b,h)==min(h,b/1024)
        assert rate(r,b,h)==min(h,16*b)
        count += 1
    print('65280 XY paths, 16 trees,',count,'thermal/bandwidth pairs passed')
