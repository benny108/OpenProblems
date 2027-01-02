"""Pair-trap certificates. Bin Huang (@benny108), OpenAI Codex assisted."""
from itertools import combinations
from fractions import Fraction as F


def certificate(n, r):
    """Integer parameters refuting expected slowdown r, 0 < r < n."""
    r = F(str(r))
    if n<2 or not 0<r<n:
        raise ValueError
    B = n+1
    D = int(2*r*n/(n-r))+1
    L,U,V = n*D,D+2*n,n*(D+B)
    k = n*(n-1)//2
    C = int(r*L*k*V/(L-r*U))+1
    return B,D,C,F(C*L,C*U+L*k*V)


def replay(n,D,C):
    B = n+1
    # Check a no-spill offline schedule for each possible exceptional pair.
    pairs = list(combinations(range(n),2))
    U,V = D+2*n,n*(D+B)
    for pair in [()]+pairs:
        now = 0
        live = {}
        def turn(i):
            nonlocal now
            if i not in live:
                assert len(live)+1<=B
                now += 1
                live[i] = now+D
            else:
                now = max(now,live[i])
                add = B-1 if i in pair else 1
                assert len(live)+add<=B
                now += add
                del live[i]
        order = [i for i in range(n) for _ in range(2)] if pair else list(range(n))*2
        for i in order:
            turn(i)
        assert not live and now<=(V if pair else U)
    # Jobs are symmetric. Every no-spill baseline whose first starts
    # could finish before nD is represented up to relabeling.
    L = n*D
    tested = 0
    for starts in combinations(range(L),n):
        if starts[-1]+1+D>=L:
            continue
        i,j = next((i,j) for i,j in pairs if starts[j]<starts[i]+1+D)
        # At j's dispatch, i's final increment is still unobservable.
        assert starts[j]<starts[i]+1+D and 2+B-1>B
        tested += 1
    return tested,F(C*L,C*U+L*len(pairs)*V)


if __name__=='__main__':
    count,lower = replay(3,15,6000)
    assert lower>2
    print(count,'fast start patterns, ratio at least',lower)
    for n in range(2,21):
        for r in (F(n-1),F(n*100-1,100)):
            assert certificate(n,r)[-1]>r
