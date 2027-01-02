"""Fixed-demand remapping with dedicated VCs. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F
from itertools import permutations, product
from collections import Counter


def widest(graph,src,dst,limit,bridges):
    """Directed graph maps (u,v) to (positive capacity, 0/1 bridge charge)."""
    vertices = {x for e in graph for x in e}
    if src==dst or min(limit,bridges)<0:
        raise ValueError
    best = None
    layer = {(src,0):(None,())}
    for _ in range(min(limit,len(vertices)-1)):
        nxt = {}
        for (u,v),(cap,b) in graph.items():
            if cap<=0 or b not in (0,1):
                raise ValueError
            for (a,j),(width,path) in layer.items():
                if a!=u or j+b>bridges:
                    continue
                k = (v,j+b)
                val = cap if width is None else min(cap,width)
                if k not in nxt or nxt[k][0]<val:
                    nxt[k] = val,path+((u,v),)
                if v==dst and (best is None or val>best[0]):
                    best = nxt[k]
        layer = nxt
    if best is None:
        return None
    # Remove closed subwalks without increasing bridge or length budgets.
    nodes = [src]
    for _,v in best[1]:
        if v in nodes:
            nodes = nodes[:nodes.index(v)+1]
        else:
            nodes.append(v)
    return best[0],tuple(zip(nodes,nodes[1:]))


def congestion(graph,paths):
    used = Counter(e for route in paths for e in route)
    return max(F(n,graph[e][0]) for e,n in used.items())


def choose(graph,placements,demands,length,hops):
    best = None
    for p in placements:
        paths = []
        for a,b in demands:
            w = widest(graph,p[a],p[b],length,hops)
            if w is None:
                break
            paths.append(w[1])
        else:
            score = max(F(1,graph[e][0]) for path in paths for e in path)
            actual = congestion(graph,paths)
            if best is None or (score,actual)<best[:2]:
                best = score,actual,p,paths
    return best


if __name__=='__main__':
    def simple(g,u,v,L,H,seen=()):
        if u==v:
            yield ()
        elif L:
            for (a,b),(_,j) in g.items():
                if a==u and b not in seen and j<=H:
                    for rest in simple(g,b,v,L-1,H-j,seen+(u,)):
                        yield ((a,b),)+rest
    sites = list(product(range(3),range(2)))
    links = [(a,b) for a,b in permutations(sites,2) if sum(abs(x-y) for x,y in zip(a,b))==1]
    demands = [(0,1),(1,2),(2,0)]
    count,worst = 0,F(1)
    for defect,L,H in product([None]+links[::2],(2,3,4),(0,1,2)):
        g = {e:(1+i%4,int(e[0][0]!=e[1][0])) for i,e in enumerate(links) if e!=defect}
        # Exclude placements where both hot actors occupy the left two columns.
        places = [p for p in permutations(sites,3) if max(p[0][0],p[1][0])==2]
        result = choose(g,places,demands,L,H)
        opt = min((congestion(g,paths) for p in places for paths in product(
            *(simple(g,p[a],p[b],L,H) for a,b in demands))),default=None)
        assert (result is None)==(opt is None)
        if result:
            assert result[0]<=opt<=result[1]<=len(demands)*opt
            worst = max(worst,result[1]/opt)
        count += 1
    print(count,'instances passed, maximum observed factor',worst)
    # A strict counterexample on a 3-by-2 mesh: two sources-to-sink routes
    # share the wider final link, although a nearly equal detour is available.
    s,t,u,v,z = (0,0),(1,0),(0,1),(1,1),(2,0)
    g = {(s,t):(100,0),(t,v):(100,0),(s,u):(99,0),(u,v):(99,0),(z,t):(100,0)}
    p = (s,z,v)
    chosen = choose(g,[p],[(0,2),(1,2)],2,0)
    opt = min(congestion(g,paths) for paths in product(simple(g,s,v,2,0),simple(g,z,v,2,0)))
    assert chosen[1]/opt==F(99,50)
    print('two-demand counterexample ratio',chosen[1]/opt)
