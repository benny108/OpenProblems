"""Sorted synchronous waves, maximum reduction. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F
from collections import Counter


def up(n,d):
    return (n+d-1)//d


def check(lengths,w):
    if not lengths or any(type(t)!=int or t<1 for t in (*lengths,w)):
        raise ValueError


def features(lengths,w,splits):
    check(lengths,w)
    if len(lengths)!=len(splits) or any(type(k)!=int or not 1<=k<=n for n,k in zip(lengths,splits)):
        raise ValueError
    bins=Counter()
    for n,k in zip(lengths,splits):
        bins[up(n,k)]+=k
    count=tiles=0
    for height in sorted(bins,reverse=True):
        end=count+bins[height]
        tiles+=height*(up(end,w)-up(count,w))
        count=end
    m=max(splits)
    return up(count,w),tiles,int(m>1),m if m>1 else 0


def cost(lengths,w,splits,params):
    if len(params)!=4 or any(type(x) not in (int,F) or x<=0 for x in params):
        raise ValueError
    return sum(a*b for a,b in zip(features(lengths,w,splits),params))


def oblivious(lengths,w):
    k=(1,)*len(lengths)
    return k,F(features(lengths,w,k)[1],up(sum(lengths),w))


def schedule(lengths,w,params,precision=8):
    check(lengths,w)
    if type(precision)!=int or precision<1:
        raise ValueError
    a,b,_,_=params
    base=(1,)*len(lengths)
    best=(cost(lengths,w,base,params),base)
    choices=[set() for _ in lengths]
    h=1
    while True:
        for n,row in zip(lengths,choices):
            row.add(up(n,h))
        # Enumerate a common height and a cap on the maximum reduction fan-in.
        for cap in sorted(set().union(*choices)):
            if any(min(row)>cap for row in choices):
                continue
            splits=tuple(min((k for k in row if k<=cap),
                             key=lambda k:(k*(a+b*up(n,k)),k))
                         for n,row in zip(lengths,choices))
            best=min(best,(cost(lengths,w,splits,params),splits))
        if h>=max(lengths):
            return best
        h+=up(h,precision)
