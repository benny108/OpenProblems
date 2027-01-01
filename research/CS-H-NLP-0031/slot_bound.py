"""Capacity profile for partial pair encoding. Bin Huang (@benny108), assisted by OpenAI Codex."""
from collections import Counter, defaultdict
from pairs import solve,gain


def slots(s,k):
    """Upper bound by the first and residual capacity per original boundary type."""
    freq=Counter(zip(s,s[1:]))
    last={}
    cap=Counter()
    for i,p in enumerate(zip(s,s[1:])):
        if i>last.get(p,-2)+1:
            last[p]=i
            cap[p]+=1
    weights=[v for p in freq for v in (cap[p],freq[p]-cap[p])]
    return sum(sorted(weights,reverse=True)[:k])


def packing(rows,k):
    """Reserve all nonoverlapping occurrences of the largest remaining type."""
    s=tuple(rows)
    if type(k)!=int or k<0 or any(type(x)!=int or x<0 for x in s):
        raise ValueError("Expected nonnegative integer symbols and budget")
    k=min(k,max(0,len(s)-1))
    blocked=set()
    groups=[]
    upper=slots(s,k)
    for _ in range(k):
        choices=defaultdict(list)
        for i,p in enumerate(zip(s,s[1:])):
            if i in blocked or i+1 in blocked:
                continue
            if not choices[p] or choices[p][-1]+1<i:
                choices[p].append(i)
        largest=max(choices.values(),key=len,default=[])
        touched={i for x in blocked for i in (x-1,x) if 0<=i<len(s)-1}
        upper=min(upper,len(touched)+k*len(largest))
        if len(largest)<2:
            break
        groups.append(largest)
        for i in largest:
            blocked.update((i,i+1))
    plan=[]
    current=list(enumerate(s))
    fresh=max(s,default=0)+1
    for group in groups:
        starts=set(group)
        current=[(i,fresh if i in starts else x) for i,x in current if i-1 not in starts]
        plan.append((*s[group[0]:group[0]+2],fresh,tuple(x for _,x in current)))
        fresh+=1
    t=tuple(x for _,x in current)
    for _ in range(min(len(t)-1,k-len(plan))):
        a,b=t[:2]
        t=(fresh,)+t[2:]
        plan.append((a,b,fresh,t))
        fresh+=1
    return plan,upper,tuple(map(len,groups))


def portfolio(rows,k):
    s=tuple(rows)
    p,u,sizes=packing(s,k)
    return max((p,solve(s,k)),key=lambda a:gain(s,a)),u,sizes
