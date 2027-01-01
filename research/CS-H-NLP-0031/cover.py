"""Short-run coverage for OPE. Bin Huang, assisted by OpenAI Codex."""
from collections import defaultdict
from pairs import merge,gain
from itertools import groupby


def cover(rows,k):
    s=tuple(rows)
    if type(k)!=int or k<0 or any(type(x)!=int or x<0 for x in s):
        raise ValueError
    k=min(k,max(0,len(s)-1))
    def repeated(w):
        pos=defaultdict(list)
        for i in range(len(s)-w+1):
            pos[s[i:i+w]].append(i)
        return {p:a for p,a in pos.items() if a[-1]-a[0]>=w}
    triples=sum(len(a)-1 for a in repeated(3).values())
    starts=sorted(i for a in repeated(2).values() for i in a)
    blocks=defaultdict(dict)
    loss=0
    for _,run in groupby(enumerate(starts),lambda x:x[1]-x[0]):
        for j,(_,i) in enumerate(run):
            if j%3==2:
                loss+=1
            else:
                blocks[s[i:i+2]][i-j%3]=i
    chosen=defaultdict(list)
    seen=set()
    def emit():
        t=s
        pos=list(range(len(s)))
        c=max(s,default=0)+1
        plan=[]
        for p,occ in chosen.items():
            take=set(occ)
            t=merge(t,p,c,{j for j,i in enumerate(pos) if i in take})
            pos=[i for i in pos if i-1 not in take]
            plan.append((*p,c,t))
            c+=1
        for _ in range(min(k-len(plan),len(t)-1)):
            a,b=t[:2]
            t=(c,)+t[2:]
            plan.append((a,b,c,t))
            c+=1
        return plan
    best=emit()
    for _ in range(min(k,len(blocks))):
        p=max(blocks,key=lambda q:len(blocks[q].keys()-seen))
        new=blocks[p].keys()-seen
        if not new:
            break
        chosen[p]=[blocks[p][x] for x in sorted(new)]
        seen.update(new)
        candidate=emit()
        if gain(s,candidate)>gain(s,best):
            best=candidate
    return best,loss,triples
