"""Decompose partial pair encoding by overlapping repeat families.
Bin Huang (@benny108), assisted by OpenAI Codex.
"""
from dictionary import parse, recover


def families(s):
    # Two occurrences count only when their original token intervals are disjoint.
    repeated=set()
    for width in range(2,len(s)//2+1):
        seen={}
        before=len(repeated)
        for i in range(len(s)-width+1):
            w=s[i:i+width]
            if i-seen.setdefault(w,i)>=width:
                repeated.add(w)
        if len(repeated)==before:
            break
    parent={p:p for p in repeated if len(p)==2}

    def root(p):
        while parent[p]!=p:
            parent[p]=parent[parent[p]]
            p=parent[p]
        return p

    for i in range(len(s)-2):
        a,b=s[i:i+2],s[i+1:i+3]
        if a in parent and b in parent:
            parent[root(a)]=root(b)
    groups={}
    for w in sorted(repeated,key=lambda x:(len(x),x)):
        groups.setdefault(root(w[:2]),[]).append(w)
    return list(groups.values())


def frontier(s,group,k):
    # Enumerate each constructible subset once in increasing length order.
    pool={(x,):x for x in s}
    start=max(s)+1
    states=[(0,{},())]
    best={}
    count=0
    while states:
        pos,words,rules=states.pop()
        count+=1
        j=len(words)
        saving=len(s)-len(parse(s,words))
        if j not in best or saving>best[j][0]:
            best[j]=(saving,rules)
        if j==k:
            continue
        known=pool|words
        for t in range(pos,len(group)):
            w=group[t]
            for i in range(1,len(w)):
                a,b=w[:i],w[i:]
                if a in known and b in known:
                    states.append((t+1,words|{w:start+j},rules+((w,a,b),)))
                    break
    return best,count


def encode(rows,k):
    """Exact plan, with component sizes and number of local dictionaries visited."""
    s=tuple(rows)
    if type(k)!=int or k<0 or any(type(x)!=int or x<0 for x in s):
        raise ValueError("Expected nonnegative integer symbols and budget")
    if k==0 or len(s)<2:
        return [],[],0
    k=min(k,len(s)-1)
    groups=families(s)
    dp={0:(0,())}
    count=0
    for group in groups:
        choices,visited=frontier(s,group,k)
        count+=visited
        new={}
        for i,(a,prev) in dp.items():
            for j,(b,extra) in choices.items():
                if i+j<=k and (i+j not in new or a+b>new[i+j][0]):
                    new[i+j]=(a+b,prev+extra)
        dp=new
    used=max(dp,key=lambda j:dp[j][0]-j)
    saving,recipe=dp[used]
    lookup={(x,):x for x in s}
    rules=[]
    first=max(s)+1
    for j,(w,a,b) in enumerate(recipe):
        rules.append((lookup[a],lookup[b],first+j))
        lookup[w]=first+j
    t=parse(s,{w:lookup[w] for w,_,_ in recipe})
    assert len(s)-len(t)==saving
    plan=recover(t,rules)
    for j in range(min(len(t)-1,k-used)):
        a,b=t[:2]
        c=first+used+j
        t=(c,)+t[2:]
        plan.append((a,b,c,t))
    return plan,list(map(len,groups)),count
