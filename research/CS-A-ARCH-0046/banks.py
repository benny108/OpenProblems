"""CS-A-ARCH-0046. Bin Huang (@benny108), assisted by OpenAI Codex."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import lcm

def layouts(n, banks):
    """One representative per partition under simultaneous bank relabeling."""
    if n < 0 or banks < 1:
        raise ValueError
    def visit(prefix, used):
        if len(prefix) == n:
            yield prefix
            return
        for b in range(min(used + 1, banks)):
            yield from visit(prefix + (b,), max(used, b+1))
    yield from visit((), 0)

def replay(phi, bundle):
    # A bundle contains distinct logical addresses after broadcast coalescing.
    return max(Counter(phi[j] for j in bundle).values(), default=1) - 1

def frontier(n, pools):
    """Each pool is a nonempty sequence of simultaneous request bundles."""
    if not pools or not all(pools) or n < 1:
        raise ValueError
    def loss(phi):
        return max(Q(sum(replay(phi, b) for b in pool), len(pool)) for pool in pools)
    best = {}
    for phi in layouts(n,n):
        k = max(phi)+1
        best[k] = min(best.get(k,(Q(n+1),())),(loss(phi),phi))
    for k in range(2,n+1):
        best[k] = min(best[k],best[k-1])
    return best

def compare(a,b,gamma):
    """Exact sign of cost(a)-cost(b) for rational gamma, integer mode counts."""
    x,m = a
    y,n = b
    terms = (x-y,gamma*x,-gamma*y)
    den = lcm(*(q.denominator for q in terms))
    lhs = rhs = 1
    for base,q in zip((2,m,n),terms):
        exponent = int(q*den)
        if exponent >= 0:
            lhs *= base**exponent
        else:
            rhs *= base**(-exponent)
    return (lhs>rhs)-(lhs<rhs)

def optimize(n,banks,modes,scenarios,service,drain,reorg,gamma):
    """scenarios maps shape tuples to positive rational masses. Free initial layout."""
    if not scenarios or not modes or any(w<=0 for w in scenarios.values()):
        raise ValueError
    mass = Counter()
    children = {}
    for seq,w in scenarios.items():
        for i in range(len(seq)+1):
            h = seq[:i]
            mass[h] += Q(w)
            if i:
                children.setdefault(h[:-1],set()).add(h)
    configs = tuple(layouts(n,banks))
    def solve(menu):
        actions = tuple((m,f) for m in menu for f in configs)
        policy = {}
        @cache
        def step(h,prev):
            if h not in children:
                return Q(0)
            total = Q(0)
            for u in sorted(children[h]):
                def cost(action):
                    m,f = action
                    transition = 0 if prev is None else drain(prev[0],m)+reorg*(prev[1]!=f)
                    return mass[u]*(service(u[-1],m,f)+transition)+step(u,action)
                chosen = min(actions,key=cost)
                policy[u,prev] = chosen
                total += cost(chosen)
            return total
        return step((),None)/mass[()],policy
    best = None
    for k in range(1,len(modes)+1):
        for menu in combinations(modes,k):
            x,policy = solve(menu)
            if best is None or compare((x,k),(best[0],len(best[1])),gamma)<0:
                best = x,menu,policy
    return best
