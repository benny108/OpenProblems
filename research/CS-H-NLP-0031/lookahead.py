"""Exact two-step partial merges. Bin Huang (@benny108), assisted by OpenAI Codex."""
from pairs import rank, solve, gain


def two(s):
    """Return an optimal plan using at most two fresh symbols."""
    s=tuple(s)
    n=len(s)
    if n<2:
        return []
    fresh=max(s)+1
    baseline=rank(s)
    best=[]
    for pair in baseline:
        # A second rule is old-old, fresh-old, old-fresh, or fresh-fresh.
        candidates=dict.fromkeys(baseline)
        for i in range(n-1):
            if s[i:i+2]!=pair:
                continue
            if i:
                candidates[s[i-1],fresh]=None
            if i+2<n:
                candidates[fresh,s[i+2]]=None
            if s[i+2:i+4]==pair:
                candidates[fresh,fresh]=None
        for second in candidates:
            word=tuple(x for token in second for x in (pair if token==fresh else (token,)))
            size=len(word)
            cost=[0]*(n+1)
            back=[None]*(n+1)
            for i in range(1,n+1):
                cost[i],back[i]=cost[i-1]+1,(i-1,s[i-1])
                if i>=2 and s[i-2:i]==pair and cost[i-2]+1<cost[i]:
                    cost[i],back[i]=cost[i-2]+1,(i-2,fresh)
                if i>=size and s[i-size:i]==word and cost[i-size]+1<cost[i]:
                    cost[i],back[i]=cost[i-size]+1,(i-size,fresh+1)
            if n-cost[n]<=gain(s,best):
                continue
            out=[]
            i=n
            while i:
                i,t=back[i]
                out.append(t)
            final=tuple(reversed(out))
            mid=tuple(x for t in final for x in (second if t==fresh+1 else (t,)))
            plan=[]
            if fresh in mid:
                plan.append((*pair,fresh,mid))
            if fresh+1 in final:
                plan.append((*second,fresh+1,final))
            best=plan
    return best


def encode(rows,k):
    """Compare the original portfolio against repeated exact two-rule windows."""
    s=tuple(rows)
    best=solve(s,k)
    if k<2:
        return best
    plan=[]
    t=s
    while len(plan)+2<=k and len(t)>1:
        window=two(t)
        if not window:
            break
        plan.extend(window)
        t=window[-1][-1]
    if len(plan)<k:
        plan.extend(solve(t,k-len(plan)))
    return plan if gain(s,plan)>gain(s,best) else best
