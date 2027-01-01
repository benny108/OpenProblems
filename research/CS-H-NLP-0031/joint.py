"""Budgeted trigram charge. Bin Huang, assisted by OpenAI Codex."""
from rounding import certificate
from dual_path import verify
from slot_bound import slots
from collections import defaultdict
from math import floor


def bonuses(s):
    starts=defaultdict(list)
    for i in range(len(s)-2):
        starts[s[i:i+3]].append(i)
    weights=[]
    for positions in starts.values():
        last=-3
        c=0
        for i in positions:
            if i>=last+3:
                c+=1
                last=i
        if c>=2:
            weights.extend((c-1,max(0,len(positions)-c-1)))
    return sorted(weights,reverse=True)


def profile(s,k):
    s=tuple(s)
    if type(k)!=int or k<0:
        raise ValueError
    labels=list(zip(s,s[1:]))
    k=min(k,len(labels))
    weights=bonuses(s)
    top=slots(s,k)
    result=[]
    for h in range(min(k,len(set(labels)))+1):
        v,d=certificate(labels,h)
        bound=floor(verify(labels,h,v,d))
        result.append(min(top,bound+k-h+sum(weights[:k-h])))
    return result
