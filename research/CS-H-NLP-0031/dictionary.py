"""Exact parameterized partial pair encoding. Bin Huang (@benny108), assisted by OpenAI Codex."""
from collections import Counter
from functools import lru_cache
from pairs import gain, solve
from capacity import ceiling as fractional


def parse(s, words):
    """Shortest tiling with the current dictionary, by prefix length."""
    cost=[0]
    back=[None]
    for j,x in enumerate(s,1):
        cost.append(cost[j-1]+1)
        back.append((j-1,x))
        for w,c in words.items():
            i=j-len(w)
            if i>=0 and cost[i]+1<cost[j] and s[i:j]==w:
                cost[j]=cost[i]+1
                back[j]=(i,c)
    out=[]
    j=len(s)
    while j:
        j,c=back[j]
        out.append(c)
    return tuple(reversed(out))


def recover(t,rules):
    steps=[]
    for a,b,c in reversed(rules):
        if c in t:
            steps.append((a,b,c,t))
            t=tuple(x for y in t for x in ((a,b) if y==c else (y,)))
    return steps[::-1]


def _search(rows,k,limit,tight=True):
    """Track remaining upper bounds when the state cap is reached."""
    s=tuple(rows)
    best=solve(s,k)
    if len(s)<2 or not k:
        return best,0,0
    n=len(s)
    k=min(k,n-1)
    first=max(s)+1
    leaves={(x,):x for x in s}
    freq=Counter(zip(s,s[1:]))
    seen=set()
    unresolved=0

    @lru_cache(None)
    def capacity(word):
        end=count=0
        for i in range(n-len(word)+1):
            if i>=end and s[i:i+len(word)]==word:
                count+=1
                end=i+len(word)
        return count

    def bound(words,labels,cap):
        left=k-len(words)
        ceiling=sum(freq[x] for x in labels)+sum(sorted(
            (v for x,v in freq.items() if x not in labels),reverse=True)[:left])
        ceiling=min(ceiling,cap+left*max(freq.values()))
        # No token can span more than twice the previous maximum length.
        longest=max(map(len,words),default=1)
        span=longest<<left
        ceiling=min(ceiling, n-(n+span-1)//span)
        if tight and ceiling>gain(s,best):
            ceiling=min(ceiling,fractional(s,words,left,capacity))
        return ceiling

    def visit(words,rules,labels,cap):
        nonlocal best,unresolved
        key=frozenset(words)
        if key in seen:
            return
        if limit is not None and len(seen)>=limit:
            unresolved=max(unresolved, bound(words,labels,cap))
            return
        seen.add(key)
        t=parse(s,words)
        if n-len(t)>gain(s,best):
            best=recover(t,rules)
        left=k-len(words)
        if not left:
            return
        ceiling=bound(words,labels,cap)
        if gain(s,best)>=ceiling:
            return
        pool=leaves|words
        options={}
        for u,a in pool.items():
            for v,b in pool.items():
                w=u+v
                if len(w)<=n and w not in words and w not in options and capacity(w):
                    options[w]=(a,b,(u[-1],v[0]))
        for w in sorted(options,key=capacity,reverse=True):
            a,b,label=options[w]
            c=first+len(words)
            visit(words|{w:c},rules+[(a,b,c)],labels|{label},cap+capacity(w))
            if gain(s,best)>=ceiling:
                break

    visit({},[],set(),0)
    return best,len(seen),max(gain(s,best),unresolved)


def exact(rows,k):
    """Uncapped search for small budgets."""
    plan,n,_=_search(rows,k,None)
    return plan,n


def certified(rows,k,limit=256):
    """Return a valid plan, visited dictionary count, and upper bound on OPT."""
    if type(limit)!=int or limit<1:
        raise ValueError("Use a positive state limit")
    return _search(rows,k,limit)
