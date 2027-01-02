"""Exact static channel-order synthesis. Bin Huang, assisted by OpenAI Codex."""
from functools import lru_cache
from itertools import product


def embed(route,word):
    it = iter(enumerate(word))
    positions = []
    for edge in route:
        for i,label in it:
            if edge==label:
                positions.append(i)
                break
        else:
            return None
    return tuple(positions)


def solve(groups,native=None):
    """Each demand supplies alternative resource sequences. Return extra VCs,
    a global order of distinct copies and one embedding per demand.
    """
    native = native or {}
    groups = tuple(tuple(tuple(r) for r in g) for g in groups)
    if any(not g for g in groups):
        return None
    alphabet = tuple(dict.fromkeys(x for g in groups for r in g for x in r))
    if any(type(c) is not int or c<0 for c in native.values()):
        raise ValueError
    index = {x:i for i,x in enumerate(alphabet)}
    start = tuple(g for g in groups if () not in g)

    @lru_cache(None)
    def search(state,left):
        if not state:
            return ()
        for x in dict.fromkeys(r[0] for g in state for r in g):
            i = index[x]
            if not left[i]:
                continue
            after = []
            for g in state:
                paths = tuple(r[1:] if r[0]==x else r for r in g)
                if () not in paths:
                    after.append(paths)
            rem = left[:i]+(left[i]-1,)+left[i+1:]
            result = search(tuple(after),rem)
            if result is not None:
                return (x,)+result
        return None

    # Layer j lists every resource once, enough for any route up to that length.
    upper = max((min(map(len,g)) for g in groups),default=0)
    lo,hi = 0,upper
    def trial(k):
        return search(start,tuple(native.get(x,0)+k for x in alphabet))
    while lo<hi:
        mid = (lo+hi)//2
        if trial(mid) is None:
            lo = mid+1
        else:
            hi = mid
    word = trial(lo)
    assert word is not None
    paths = [next((r,embed(r,word)) for r in g if embed(r,word) is not None)
             for g in groups]
    return lo,word,paths


def oracle(groups,extra,native):
    # Independently assign physical copies and eliminate zero-indegree vertices.
    for routes in product(*groups):
        labels = sum(routes,())
        for ids in product(*(range(native.get(x,0)+extra) for x in labels)):
            it = iter(zip(labels,ids))
            arcs = set()
            for r in routes:
                path = [next(it) for _ in r]
                arcs.update(zip(path,path[1:]))
            while arcs:
                heads = {v for _,v in arcs}
                rest = {(u,v) for u,v in arcs if u in heads}
                if rest==arcs:
                    break
                arcs = rest
            if not arcs:
                return True
    return False


if __name__=='__main__':
    paths = list(product(range(3),repeat=2))
    count = 0
    for a,b,c in product(paths,repeat=3):
        for native in ({},{0:1,1:1},{0:1,1:1,2:1}):
            for groups in (((a,),(b,),(c,)),((a,b),(c,))):
                k,word,witness = solve(groups,native)
                assert all(word.count(i)<=native.get(i,0)+k for i in range(3))
                assert oracle(groups,k,native) and (not k or not oracle(groups,k-1,native))
                count += 1
    assert solve([[]]) is None and solve([[()]])[0]==0
    ring = [[(i,(i+1)%8)] for i in range(8)]
    assert solve(ring)[0]==2
    assert solve(ring[:-1])[0]==1
    print(count,'channel minima checked, ring and empty cases passed')
