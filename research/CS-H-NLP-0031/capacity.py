"""Fractional rule budget bound. Bin Huang (@benny108), assisted by OpenAI Codex."""
from math import lcm


def ceiling(s, known, remaining, capacity):
    """Upper bound on utility after extending a dictionary by remaining rules."""
    n=len(s)
    if not n:
        return 0
    unit=lcm(*range(1,n+1))
    budget=unit*remaining
    inf=budget+1
    # tile[i][j] lower-bounds the cost of making s[i:j] a single token.
    tile=[[inf]*(n+1) for _ in range(n)]
    for i in range(n):
        tile[i][i+1]=0
    for size in range(2,n+1):
        for i in range(n-size+1):
            j=i+size
            word=s[i:j]
            if word in known:
                tile[i][j]=0
                continue
            charge=unit//capacity(word)
            split=min(tile[i][m]+tile[m][j] for m in range(i+1,j))
            tile[i][j]=min(inf,split+charge)
    # Prefix DP, one row per exact number of resulting tokens.
    row=[0]+[inf]*n
    for length in range(1,n+1):
        out=[inf]*(n+1)
        for i in range(length-1,n):
            if row[i]>budget:
                continue
            for j in range(i+1,n+1):
                out[j]=min(out[j],row[i]+tile[i][j])
        if out[n]<=budget:
            return n-length
        row=out
    raise AssertionError("Singleton tiling must be feasible")
