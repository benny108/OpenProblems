"""Exact scale compression for positive attention masses. Bin Huang, Codex assisted."""
from fractions import Fraction as Q
from itertools import product

def encode(masses, r):
    r = Q(r)
    if not 0 < r < 1 or not masses or len(masses)%2 != 1 or min(masses) <= 0:
        raise ValueError("expected query, token pairs and relative tolerance in (0,1)")
    base = 1 + r/2
    def exponent(x):
        lo, hi = -1, 1
        while base**lo > x:
            lo *= 2
        while base**hi <= x:
            hi *= 2
        while hi-lo > 1:
            mid = (hi+lo)//2
            if base**mid <= x:
                lo = mid
            else:
                hi = mid
        return lo
    cutoff = exponent((len(masses)+1)*base/r)+1
    levels = list(map(exponent,masses))
    unique = sorted(set(levels))
    code = {unique[0]:0}
    for a,b in zip(unique,unique[1:]):
        code[b] = code[a]+min(b-a,cutoff)
    return base, cutoff, [code[e] for e in levels], [base**(-e) for e in levels]

def decode(base, cutoff, code, active):
    leader = max(active,key=code.__getitem__)
    c = sum(base**(code[i]-code[leader]) for i in active
            if code[leader]-code[i] < cutoff)
    return leader,c

if __name__ == '__main__':
    count = 0
    for r in (Q(1,2),Q(1,8)):
        for m in product((Q(1,10**30),Q(1),Q(5,4),Q(10**30)), repeat=5):
            base,L,code,z = encode(m,r)
            assert max(code) <= 4*L
            for a,b in product((1,2),(3,4)):
                active = [0,a,b]
                i,c = decode(base,L,code,active)
                d = sum(m[j] for j in active)
                assert 0 < c/z[i] <= d <= (1+r)*c/z[i]
                count += 1
    print(count, "exact checks")
