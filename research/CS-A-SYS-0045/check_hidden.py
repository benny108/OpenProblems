"""Hidden pause family. Bin Huang (@benny108), OpenAI Codex assisted."""
from fractions import Fraction
from throughput import solve

for n,d in ((2,1),(2,2),(3,1),(4,1)):
    worlds = [tuple(((d,(n-1)*d),(1,0)) if i==j else ((d,0),)
                    for i in range(n)) for j in range(n)]
    ratio,_,offline = solve((0,)*n,worlds,2*d)
    assert offline==(n*d+1,)*n
    assert ratio==Fraction((2*n-1)*d+1,n*d+1)
    print(n,d,ratio,flush=True)
