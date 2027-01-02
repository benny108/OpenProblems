"""Finite monotone update games. Bin Huang (@benny108), OpenAI Codex assisted."""
from fractions import Fraction as F
from functools import lru_cache


def menus(d,b,a,cap,risks,eps):
    """a is the total number of auxiliary bits. cap counts changed weight words."""
    if not risks or min(d,b)<1 or min(cap,a)<0 or cap>d:
        raise ValueError
    start = (1<<(d*b+a))-1
    @lru_cache(None)
    def children(s,t):
        if not s:
            return ()
        u = (s-1)&s
        out = []
        while True:
            diff = s^u
            changed = sum(bool((diff>>(i*b))&((1<<b)-1)) for i in range(d))
            if changed<=cap and risks[t][u]<=eps:
                out.append(u)
            if u==0:
                return tuple(out)
            u = (u-1)&s
    return start,children


def capacity(start,children,tasks):
    policy = {}
    @lru_cache(None)
    def value(s):
        v = []
        for t in range(tasks):
            depth,u = max(((1+value(u),u) for u in children(s,t)),default=(0,None))
            policy[s,t] = u
            v.append(depth)
        return min(v)
    return value(start),policy


def renewal(start,children,probs,reset,step):
    """reset(s,t) includes erase, service and rewrite. step(s,t,u) includes
    programming wear and weighted excess loss. Observed tasks are iid."""
    probs = tuple(F(str(p)) for p in probs)
    if min(probs)<=0 or sum(probs)!=1:
        raise ValueError
    g = F(0)
    iterations = 0
    while True:
        policy = {}
        @lru_cache(None)
        def values(s):
            cost,length = F(0),F(0)
            for t,p in enumerate(probs):
                best = F(str(reset(s,t))),1,None
                for u in children(s,t):
                    c,l = values(u)
                    c += F(str(step(s,t,u)))
                    if c-g*(l+1)<best[0]-g*best[1]:
                        best = c,l+1,u
                policy[s,t] = best[2]
                cost += p*best[0]
                length += p*best[1]
            return cost,length
        c,l = values(start)
        iterations += 1
        values.cache_clear()
        if c==g*l:
            return g,policy,iterations
        g = c/l
