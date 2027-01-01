"""Exact prefix distortion. Bin Huang (@benny108), assisted by OpenAI Codex."""
from fractions import Fraction as Q
from itertools import combinations
from functools import cache

# Twice the represented value. Preserve both signed zero labels.
X=(0,1,2,3,4,6,8,12,0,-1,-2,-3,-4,-6,-8,-12)
def moments(group,w):
    return (sum(w[i] for i in group),sum(w[i]*X[i] for i in group),
            sum(w[i]*X[i]**2 for i in group))

def optimal(order,w,width):
    """Optimize a common positive scalar and one native output per prefix."""
    assert sorted(order)==list(range(16)) and len(w)==16 and min(w)>=0
    assert width in range(1,5)
    k=1<<(4-width)
    stats=[moments(order[i:i+k],w) for i in range(0,16,k)]
    energy=sum(t for _,_,t in stats)
    assert energy
    levels=X[:8]
    cuts=sorted({Q(2*abs(s),m*(x+y)) for m,s,_ in stats if s
                 for x,y in zip(levels,levels[1:])})
    best=None
    for lo,hi in zip([Q(0)]+cuts,cuts+[None]):
        test=(lo+hi)/2 if hi else lo+1
        out=tuple(min(X,key=lambda y:m*y*y*test-2*s*y) for m,s,_ in stats)
        a=sum(m*y*y for (m,_,_),y in zip(stats,out))
        c=sum(s*y for (_,s,_),y in zip(stats,out))
        scale=max(lo,Q(c,a)) if a else test
        if hi: scale=min(hi,scale)
        val=((energy-2*c*scale+a*scale**2)/energy,scale,out)
        if best is None or val<best: best=val
    return best

def nested(w,scales=(1,1),weights=(1,1)):
    """Exact scalarized [2,1,1] search at fixed scales. Each quadruple has two pairs."""
    @cache
    def loss(g,t):
        m,s,e=moments(g,w)
        return weights[t]*min(e-2*s*y*scales[t]+m*(y*scales[t])**2 for y in X)
    @cache
    def local(g):
        def split(i):
            p=(g[0],g[i])
            q=tuple(j for j in g if j not in p)
            return loss(p,1)+loss(q,1),p+q
        v,o=min(split(i) for i in range(1,4))
        return v+loss(g,0),o
    @cache
    def dp(rest):
        if not rest: return 0,()
        def take(t):
            g=(rest[0],)+t
            v,o=local(g)
            u,p=dp(tuple(i for i in rest if i not in g))
            return v+u,o+p
        return min(map(take,combinations(rest[1:],3)))
    return dp(tuple(range(16)))
