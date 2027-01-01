"""Target-adaptive choice from the full shell bank. Bin Huang, assisted by OpenAI Codex."""
from math import comb
from walsh import fast
from sympy import Rational


def lower(n,B):
    """Necessary number from the union bound, or None if this bank cannot suffice."""
    if n<1 or B<1:
        raise ValueError
    N=1<<n
    target=1<<N
    def possible(k):
        d=min(N,n*k+1)
        total=term=1
        ways=comb(B,k)
        for j in range(1,d+1):
            term=term*(N-j+1)//j
            total+=term
            if ways*total>=target:
                return True
        return False
    hi=min(B,(N+n-2)//n)
    if not possible(hi):
        return None
    # The actual union of families grows with k. The bound may decrease past B/2.
    # Test each k so no monotonicity assumption is needed.
    return next(k for k in range(1,hi+1) if possible(k))


def choose(table):
    """Try each coset and prune with an exact uniform per-head error budget."""
    N=len(table)
    if N<2 or N&(N-1) or any(v not in (0,1) for v in table):
        raise ValueError
    n=N.bit_length()-1
    m=1<<(n.bit_length()-1)
    best=None
    for r in range(m):
        shift=0 if r==0 else 1<<r
        p,h=fast([table[x^shift] for x in range(N)])
        kept={c^shift:v for c,v in h.items()}
        def bound(c):
            # A distance-d mismatch sum is bracketed by the d smallest/largest entries.
            v=sorted(kept[c])
            return max(Rational(max(abs(sum(v[:d])),abs(sum(v[-d:]))),p-1+d)
                       for d in range(1,n+1))
        used=0
        for err,c in sorted((bound(c),c) for c in kept):
            if used+err>=1:
                break
            del kept[c]
            used+=err
        if best is None or (len(kept),used)<(len(best[1]),best[2]):
            best=p,kept,used
    return best
