"""Live-rule dynamic program. Bin Huang (@benny108), assisted by OpenAI Codex."""
from components import families
from dictionary import parse, recover


def _sweep(rows,k,allowed=None):
    s=tuple(rows)
    if type(k)!=int or k<0 or any(type(x)!=int or x<0 for x in s):
        raise ValueError("Expected nonnegative integer symbols and budget")
    n=len(s)
    if k==0 or n<2:
        return [],0,1,{0:0}
    k=min(k,n-1)
    starts=[[] for _ in range(n+1)]
    ends=[[] for _ in range(n+1)]
    expire=[set() for _ in range(n+1)]
    longest=1
    for group in families(s):
        for w in group:
            if allowed is not None and w not in allowed:
                continue
            L=len(w)
            longest=max(longest,L)
            hits=[j for j in range(L,n+1) if s[j-L:j]==w]
            starts[hits[0]].append(w)
            expire[hits[-1]].add(w)
            for j in hits:
                ends[j].append(w)

    # Key: live chosen words, total rules spent, unoccupied suffix length.
    # Value: maximum saving and one complete recipe for reconstruction.
    states={(frozenset(),0,0):(0,())}
    width=active=0
    peak=1
    for j in range(1,n+1):
        active+=len(starts[j])
        width=max(width,active)
        for w in sorted(starts[j],key=len):
            nxt=states.copy()
            for (live,used,gap),(value,recipe) in states.items():
                if used==k:
                    continue
                for i in range(1,len(w)):
                    a,b=w[:i],w[i:]
                    if (len(a)==1 or a in live) and (len(b)==1 or b in live):
                        nxt[live|{w},used+1,gap]=(value,recipe+((w,a,b),))
                        break
            states=nxt
            peak=max(peak,len(states))
        nxt={}
        for (live,used,gap),(value,recipe) in states.items():
            kept=live-expire[j]
            key=kept,used,min(longest,gap+1)
            if key not in nxt or nxt[key][0]<value:
                nxt[key]=(value,recipe)
            # Among available suffixes, the longest dominates all shorter ones.
            length=max((len(w) for w in ends[j] if w in live and len(w)<=gap+1),default=0)
            key=kept,used,0
            if length and (key not in nxt or nxt[key][0]<value+length-1):
                nxt[key]=(value+length-1,recipe)
        states=nxt
        peak=max(peak,len(states))
        active-=len(expire[j])

    key=max(states,key=lambda key:states[key][0]-key[1])
    saving,recipe=states[key]
    lookup={(x,):x for x in s}
    rules=[]
    first=max(s)+1
    for j,(w,a,b) in enumerate(recipe):
        rules.append((lookup[a],lookup[b],first+j))
        lookup[w]=first+j
    t=parse(s,{w:lookup[w] for w,_,_ in recipe})
    assert n-len(t)==saving
    plan=recover(t,rules)
    for j in range(min(len(t)-1,k-len(recipe))):
        a,b=t[:2]
        c=first+len(recipe)+j
        t=(c,)+t[2:]
        plan.append((a,b,c,t))
    frontier={}
    for (_,j,_),(v,_) in states.items():
        frontier[j]=max(frontier.get(j,0),v)
    return plan,width,peak,frontier


def encode(rows,k):
    return _sweep(rows,k)[:3]
