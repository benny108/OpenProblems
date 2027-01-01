"""Exact scalar prefix gap for finite rational alphabets. Bin Huang, assisted by Codex."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations

def solve(values, counts, width, balanced):
    """Return normalized error, scale, and (label set, output label) pairs."""
    x=tuple(map(F,values))
    w=tuple(map(F,counts))
    n=len(x)
    if not n or n&(n-1) or len(w)!=n or min(w)<0 or 0 not in x:
        raise ValueError("need a power-of-two native alphabet containing zero")
    k=1<<width
    if k>n: raise ValueError("too many prefix bits")
    energy=sum(m*v*v for m,v in zip(w,x))
    if not energy: raise ValueError("zero energy")
    def stats(g):
        return tuple(sum(w[i]*x[i]**j for i in g) for j in range(3))
    @cache
    def cell(g):
        m,s,t=stats(g)
        return t-s*s/m if m else F(0)
    def evaluate(groups):
        moments=list(map(stats,groups))
        # Sorted native grid. Nearest neighbors switch only at midpoints.
        grid=sorted(set(x))
        cuts=sorted({2*s/(m*(a+b)) for m,s,_ in moments
                     for a,b in zip(grid,grid[1:]) if s*(a+b)>0})
        best=None
        for lo,hi in zip([F(0)]+cuts,cuts+[None]):
            test=(lo+hi)/2 if hi else lo+1
            labels=[min(range(n),key=lambda i:m*x[i]**2*test-2*s*x[i])
                    for m,s,_ in moments]
            A=sum(m*x[i]**2 for i,(m,_,_) in zip(labels,moments))
            C=sum(s*x[i] for i,(_,s,_) in zip(labels,moments))
            alpha=max(lo,C/A) if A else test
            if hi: alpha=min(alpha,hi)
            if alpha==0: continue  # all-zero reconstruction is always feasible
            row=(energy-2*C*alpha+A*alpha**2,alpha,tuple(zip(groups,labels)))
            if best is None or row<best: best=row
        return best
    order=tuple(sorted(range(n),key=x.__getitem__))
    size=n//k
    best=evaluate(tuple(order[i:i+size] for i in range(0,n,size)))
    def visit(rest,left,groups,lower):
        nonlocal best
        if left==1:
            if lower+cell(rest)<best[0]:
                best=min(best,evaluate(groups+(rest,)))
            return
        if balanced:
            candidates=((rest[0],)+part for part in combinations(rest[1:],size-1))
        else:
            candidates=(rest[:j] for j in range(1,len(rest)-left+2))
        for g in candidates:
            nxt=lower+cell(g)
            if nxt>=best[0]: continue
            remain=tuple(i for i in rest if i not in g)
            visit(remain,left-1,groups+(g,),nxt)
    visit(order,k,(),F(0))
    return (best[0]/energy,)+best[1:]

def gap(values,counts,width):
    a=solve(values,counts,width,True)
    b=solve(values,counts,width,False)
    return a[0]-b[0],a,b
