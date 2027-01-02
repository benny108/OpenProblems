"""Exact small-instance checks. Bin Huang (@benny108), OpenAI Codex assisted."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product


def survives(B, M, xs):
    # Is there a choice of next turn that works against every legal append?
    @lru_cache(None)
    def win(state):
        if not state:
            return True
        for i, x in enumerate(state):
            rest = state[:i]+state[i+1:]
            if sum(rest)+M>B:
                continue
            if win(rest) and all(win(tuple(sorted(rest+(y,)))) for y in range(x+1,M)):
                return True
        return False
    return win(xs)


def inverse(cdf, p):
    if not 0<p<1:
        raise ValueError
    low,high = -1,1
    while cdf(high)<p:
        high *= 2
    while high-low>1:
        mid = (low+high)//2
        if cdf(mid)>=p:
            high = mid
        else:
            low = mid
    return high


def lease(cdf, p, eps, d, c, r):
    a,q = inverse(cdf,1-eps),inverse(cdf,p)
    if a<q and max(q,a+d)+r<q+d:
        return a,max(q,a+d)+r+c
    return max(a,q),q+c+d


def verify():
    caps = trials = 0
    for M,n in product(range(2,7),range(1,5)):
        for xs in combinations_with_replacement(range(1,M),n):
            for B in range(max(M,sum(xs)),n*M+1):
                assert survives(B,M,xs)==(B>=sum(xs)-max(xs)+M)
                caps += 1
    for length,d,p,eps in product(range(1,5),range(1,9),
                                  (F(1,2),F(4,5),F(9,10)),(F(1,4),F(1,2))):
        c,r = 2,length+1
        def cdf(z):
            return 1-F(length,length+z+1)
        t,value = lease(cdf,p,eps,d,c,r)
        assert 1-cdf(t)<=eps
        q = inverse(cdf,p)
        def score(tau):
            mass = F(0)
            times = []
            for z in range(q+1):
                end = z+c+d if z<=tau else max(z,tau+d)+r+c
                times.append((end,cdf(z)-cdf(z-1)))
            for end,prob in sorted(times):
                mass += prob
                if mass>=p:
                    return end
        assert score(t)==value==min(score(i) for i in range(max(q,t)+1) if 1-cdf(i)<=eps)
        trials += 1
    print(caps, 'capacity games and', trials, 'lease decisions matched')


if __name__=='__main__':
    verify()
