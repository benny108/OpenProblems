from threshold import blocker,Fraction,strict,minimum,project
from itertools import permutations,product

def cycles(n,edges):
    arcs={(u,v):(t,d) for u,v,t,d in edges}
    for k in range(1,n+1):
        for c in permutations(range(n),k):
            if c[0]!=min(c):continue
            pairs=list(zip(c,c[1:]+c[:1]))
            if all(e in arcs for e in pairs):
                yield sum(arcs[e][0] for e in pairs),sum(arcs[e][1] for e in pairs),k if k>1 else 0

def oracle(n,edges,T):
    ans=0
    for cost,lag,k in cycles(n,edges):
        if cost>=lag*T:
            if not k:return None
            ans=max(ans,(cost/T-lag)//k+1)
    return ans

count=0
for ds in product(range(3),repeat=6):
    edges=[(i,i,i+1,1) for i in range(3)]
    edges+=[(i,j,4+i+j,d) for (i,j),d in zip(permutations(range(3),2),ds) if d]
    for target in (3,4,Fraction(9,2),5,6,7):
        T=Fraction(target)
        ans=minimum(3,edges,T)
        assert (ans[0] if ans else None)==oracle(3,edges,T)
        if ans:
            h,x=ans
            assert all(x[v]-x[u]>=3*(T.denominator*t-T.numerator*(d+h*(u!=v)))+1
                for u,v,t,d in edges)
            if h:assert strict(3,edges,T,h-1) is None
        boundary=ans[0] if ans else 0
        if ans:assert blocker(3,edges,T,boundary) is None
        if not ans or boundary:
            h=max(0,boundary-1)
            cycle=blocker(3,edges,T,h)
            assert cycle and len(cycle)<=3
            steps=[edges[i] for i in cycle]
            assert all(a[1]==b[0] for a,b in zip(steps,steps[1:]+steps[:1]))
            assert sum(t-T*(d+h*(u!=v)) for u,v,t,d in steps)>=0
        count+=1
print(count,'thresholds checked')
# A balanced 2+2 cut crosses the fast pair, while a 3+1 cut internalizes it.
links=[(1,2,1),(2,1,1),(2,3,4),(3,2,4)]
for layout in ((0,0,1,1),(0,0,0,1)):
    edges=project([1]*4,layout,links,[[0,6],[6,0]])
    print(layout,max(Fraction(t,d) for t,d,_ in cycles(2,edges)))
