"""Repeated-rule core for partial pair encoding. Bin Huang (@benny108), assisted by OpenAI Codex."""
from dictionary import parse, recover
from pairs import gain, solve
from capacity import ceiling
from functools import lru_cache


def core(rows,k):
    """Exact search parameterized by disjointly repeated substrings."""
    s=tuple(rows)
    best=solve(s,k)
    n=len(s)
    if n<2 or k==0:
        return best,0
    k=min(k,n-1)
    leaves={(x,):x for x in s}
    first=max(s)+1
    seen=set()
    # All shorter prefixes of a repeated substring are themselves repeated.
    repeated=set()
    for size in range(2,n//2+1):
        starts={}
        before=len(repeated)
        for i in range(n-size+1):
            w=s[i:i+size]
            if i-starts.setdefault(w,i)>=size:
                repeated.add(w)
        if len(repeated)==before:
            break
    @lru_cache(None)
    def capacity(w):
        end=count=0
        for i in range(n-len(w)+1):
            if i>=end and s[i:i+len(w)]==w:
                count+=1
                end=i+len(w)
        return count

    def visit(words,rules):
        nonlocal best
        key=frozenset(words)
        if key in seen or gain(s,best)==n-1:
            return
        seen.add(key)
        t=parse(s,words)
        left=k-len(words)
        if min(n-1,n-len(t)+left)>gain(s,best):
            plan=recover(t,rules)
            for i in range(min(len(t)-1,left)):
                c=first+len(words)+i
                a,b=t[:2]
                t=(c,)+t[2:]
                plan.append((a,b,c,t))
            best=plan
        if not left or gain(s,best)==n-1:
            return
        if ceiling(s,words,left,capacity)<=gain(s,best):
            return
        pool=leaves|words
        c=first+len(words)
        for w in sorted(repeated-key,key=lambda x:(len(x),x)):
            for i in range(1,len(w)):
                if w[:i] in pool and w[i:] in pool:
                    visit(words|{w:c},rules+[(pool[w[:i]],pool[w[i:]],c)])
                    break
    visit({},[])
    return best,len(seen)
