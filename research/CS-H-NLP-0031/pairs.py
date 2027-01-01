"""Partial pair encoding. Bin Huang (@benny108), assisted by OpenAI Codex."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import groupby


def rank(s):
    return [p for p,_ in Counter(zip(s,s[1:])).most_common()]


def merge(s,p,c,starts):
    out=[]
    i=0
    while i<len(s):
        if i in starts:
            assert s[i:i+2]==p
            out.append(c)
            i+=2
        else:
            out.append(s[i])
            i+=1
    return tuple(out)


def feasible(s):
    counts=Counter()
    last={}
    for i,p in enumerate(zip(s,s[1:])):
        if last.get(p,-2)<i-1:
            counts[p]+=1
            last[p]=i
    return counts.most_common(1)[0][0]


def greedy(s,k,adjust=False):
    s=tuple(s)
    for _ in range(k):
        if len(s)<2:
            return
        p=feasible(s) if adjust else rank(s)[0]
        c=max(s)+1
        s=merge(s,p,c,{i for i in range(len(s)-1) if s[i:i+2]==p})
        yield (*p,c,s)


def disjoint(s,k,mode):
    """Schedule original nonoverlapping positions by label, adjusting offsets."""
    chosen=set(rank(s)[:k])
    starts=[i for i in range(len(s)-1) if s[i:i+2] in chosen]
    groups=defaultdict(list)
    if mode=='parity':
        even=[i for i in starts if i%2==0]
        use=even if 2*len(even)>=len(starts) else [i for i in starts if i%2]
    else:
        use=[]
        for _,run in groupby(enumerate(starts),lambda t:t[1]-t[0]):
            block=[j for _,j in run]
            use.extend(block[int(mode=='right' and len(block)%2==0)::2])
    for i in use:
        groups[s[i:i+2]].append(i)
    fresh=max(s,default=0)+1
    positions=list(range(len(s)))
    steps=[]
    for p,indices in groups.items():
        wanted=set(indices)
        loc={j for j,i in enumerate(positions) if i in wanted}
        s=merge(s,p,fresh,loc)
        positions=[i for j,i in enumerate(positions) if j-1 not in loc]
        steps.append((*p,fresh,s))
        fresh+=1
    return steps


def gain(s,steps):
    return len(s)-len(steps[-1][-1]) if steps else 0


def solve(rows,k):
    s=tuple(rows)
    if type(k)!=int or k<0 or any(type(i)!=int or i<0 for i in s):
        raise ValueError("Expected nonnegative integer symbols and budget")
    k=min(k,max(0,len(s)-1))
    best=[]
    for adjust in (False,True):
        prefix=list(greedy(s,k,adjust))
        for j in range(len(prefix)+1):
            cur=prefix[j-1][-1] if j else s
            for mode in ('left','right','parity'):
                plan=disjoint(cur,k-j,mode)
                tail=plan[-1][-1] if plan else cur
                trial=prefix[:j]+plan+list(greedy(tail,k-j-len(plan),adjust))
                if gain(s,trial)>gain(s,best):
                    best=trial
    return best


@lru_cache(None)
def optimum(s,k):
    """Exponential oracle for short inputs only. Enumerate all path matchings."""
    if k==0 or len(s)<2:
        return 0
    ans=0
    for p in rank(s):
        idx=[i for i in range(len(s)-1) if s[i:i+2]==p]
        for mask in range(1,1<<len(idx)):
            pick={j for bit,j in enumerate(idx) if mask>>bit&1}
            if any(j+1 in pick for j in pick):
                continue
            t=merge(s,p,max(s)+1,pick)
            ans=max(ans,len(pick)+optimum(t,k-1))
    return ans
