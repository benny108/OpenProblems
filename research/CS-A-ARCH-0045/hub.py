"""Radial channel sharing and independent dependency checks.
Bin Huang (@benny108), assisted by OpenAI Codex.
"""
from collections import defaultdict, deque
from itertools import permutations
from mesh import sites, xy, rank


def distances(vertices,edges):
    graph = defaultdict(list)
    for u,v in edges:
        graph[u].append(v)
        graph[v].append(u)
    for root in vertices:
        d = {root:0}
        q = deque([root])
        while q:
            u = q.popleft()
            for v in graph[u]:
                if v not in d:
                    d[v] = d[u]+1
                    q.append(v)
        yield root,d


def radial(path,d):
    outward = False
    for u,v in path:
        if u not in d or v not in d or abs(d[u]-d[v])!=1:
            return False
        if d[v]>d[u]:
            outward = True
        elif outward:
            return False
    return True


def greedy(paths,roots):
    cover = {}
    for root,d in roots:
        cover[root] = {i for i,path in enumerate(paths) if radial(path,d)}
    left = set(range(len(paths)))
    groups = {}
    while left:
        root = max(cover,key=lambda r:len(left & cover[r]),default=None)
        if root is None or not left & cover[root]:
            return None
        for i in left & cover[root]:
            groups[i] = root
        left -= cover[root]
    return groups


def verify(paths,groups):
    successors = defaultdict(set)
    incoming = defaultdict(int)
    used = defaultdict(set)
    for i,path in enumerate(paths):
        h = groups[i]
        for e in path:
            used[e].add(h)
            incoming[h,e] += 0
        for a,b in zip(path,path[1:]):
            if (h,b) not in successors[h,a]:
                successors[h,a].add((h,b))
                incoming[h,b] += 1
    q = deque(v for v,n in incoming.items() if not n)
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for v in successors[u]:
            incoming[v] -= 1
            if incoming[v]==0:
                q.append(v)
    assert seen==len(incoming)
    return max(map(len,used.values()),default=0)


if __name__=='__main__':
    paths = [tuple(xy(a,b)) for a,b in permutations(sites,2)]
    dedicated = verify(paths,range(len(paths)))
    # For shortest paths use the source itself without running set cover.
    src = [p[0][0] for p in paths]
    ds = dict(distances(sites,{e for p in paths for e in p}))
    assert all(radial(p,ds[r]) for p,r in zip(paths,src))
    shared = verify(paths,src)
    assert all(all(rank(a)<rank(b) for a,b in zip(p,p[1:])) for p in paths)
    print('XY peak copies: dedicated, source, dimension order',
          dedicated,shared,verify(paths,[0]*len(paths)))
    # Perimeter of a 3x3 mesh with the center site missing.
    ring = [(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)]
    edges = list(zip(ring,ring[1:]+ring[:1]))
    roots = list(distances(ring,edges))
    paths = [tuple(edges[i:]+edges[:i])[:2] for i in range(8)]
    assert all(not all(radial(p,d) for p in paths) for _,d in roots)
    groups = greedy(paths,roots)
    assert verify(paths,groups)==2
    print('ring: two copies, one impossible by the directed cycle')
    # All Manhattan shortest routes: every legal consecutive turn appears
    # already in the shortest two-edge paths, including straight turns.
    vertices = set(sites)
    turns,labels = [],[]
    for x,y in sites:
        for sign in (-1,1):
            moves = [(sign,0),(0,1),(0,-1)]
            for a,b in moves:
                for c,d in moves:
                    u,v,w = (x-a,y-b),(x,y),(x+c,y+d)
                    if u in vertices and w in vertices and u!=w:
                        turns.append(((u,v),(v,w)))
                        labels.append(sign)
    assert verify(turns,labels)==2
    print(len(turns),'signed Manhattan turns certified')
