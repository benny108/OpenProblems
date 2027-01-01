"""Bounded-width encoding with a posteriori guarantees.
Bin Huang (@benny108), assisted by OpenAI Codex.
"""
from itertools import accumulate
from components import families
from sweep import _sweep
from pairs import solve,gain


def select(s,width):
    items=[]
    for group in families(s):
        for w in group:
            L=len(w)
            hits=[i+L for i in range(len(s)-L+1) if s[i:i+L]==w]
            cap=end=0
            for j in hits:
                if j-L>=end:
                    cap+=1
                    end=j
            items.append((-cap,L,w,hits[0],hits[-1]))
    load=[0]*(len(s)+1)
    allowed=set()
    surplus=[]
    for neg,L,w,start,last in sorted(items):
        if (L==2 or (w[:-1] in allowed and w[1:] in allowed)) and max(load[start:last+1])<width:
            allowed.add(w)
            for j in range(start,last+1):
                load[j]+=1
        else:
            surplus.append(-neg-1)
    return allowed,list(accumulate(surplus,initial=0))


def certified(rows,k,width=None):
    s=tuple(rows)
    baseline=solve(s,k)
    if width is None:
        width=len(s).bit_length()
    if type(width)!=int or width<0:
        raise ValueError("Nonnegative integer width required")
    if not baseline:
        return [],0,0,1
    k=min(k,len(s)-1)
    allowed,extra=select(s,width)
    plan,live,peak,frontier=_sweep(s,k,allowed)
    if gain(s,baseline)>gain(s,plan):
        plan=baseline
    upper=max(v+k-j+extra[min(k-j,len(extra)-1)] for j,v in frontier.items())
    return plan,min(upper,len(s)-1),live,peak
