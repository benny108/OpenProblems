"""Paired boundary packing. Bin Huang (@benny108), assisted by OpenAI Codex."""
from pairs import gain,solve


def pack(rows,k):
    s=tuple(rows)
    if type(k)!=int or k<0 or any(type(i)!=int or i<0 for i in s):
        raise ValueError("Expected natural numbers")
    n=len(s)
    k=min(k,max(0,n-1))
    blocked=set()
    groups=[]
    waiting={}
    for i,p in enumerate(zip(s,s[1:])):
        if len(groups)==k:
            break
        if i in blocked or i+1 in blocked:
            continue
        j=waiting.get(p)
        if j is None or j in blocked or j+1 in blocked:
            waiting[p]=i
        elif i>=j+2:
            groups.append((j,i))
            blocked.update((j,j+1,i,i+1))
            del waiting[p]
    # Each productive step can remove at most the maximum disjoint pair count.
    last={}
    counts={}
    for i,p in enumerate(zip(s,s[1:])):
        if i>=last.get(p,-2)+2:
            counts[p]=counts.get(p,0)+1
            last[p]=i
    cap=max(counts.values(),default=0)
    touched={i for x in blocked for i in (x-1,x) if 0<=i<n-1}
    upper=min(max(0,n-1),cap*k)
    if len(groups)<k:
        upper=min(upper,k+len(touched))
    plan=[]
    current=list(enumerate(s))
    fresh=max(s,default=0)+1
    for j,i in groups:
        out=[]
        for pos,x in current:
            if pos in (j,i):
                out.append((pos,fresh))
            elif pos not in (j+1,i+1):
                out.append((pos,x))
        plan.append((*s[j:j+2],fresh,tuple(x for _,x in out)))
        current=out
        fresh+=1
    t=tuple(x for _,x in current)
    for _ in range(min(len(t)-1,k-len(plan))):
        a,b=t[:2]
        t=(fresh,)+t[2:]
        plan.append((a,b,fresh,t))
        fresh+=1
    return plan,upper,cap,len(groups)


def portfolio(s,k):
    s=tuple(s)
    plan,upper,cap,g=pack(s,k)
    baseline=solve(s,k)
    return max((plan,baseline),key=lambda p:gain(s,p)),upper,cap,g
