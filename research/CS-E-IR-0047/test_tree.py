from tree import TreeIndex
from retrieval import Index,F,exact

checks=0
for d in (1,2,3,4,7):
    zero=(0,)*d
    points=[zero]+[tuple(s*int(i==j) for i in range(d)) for j in range(d) for s in (-1,1)]
    points += [tuple(F((-1)**(i+j),d) for j in range(d)) for i in range(2)]
    docs=[[a] for a in points]+[[a,b] for a in points for b in points]
    orders=[range(d),[*range(0,d,2),*range(1,d,2)]]
    for L in (0,3):
        index=Index(docs,d,L,orders)
        tree=TreeIndex(docs,d,L,orders)
        for a in points:
            for u in ([a],[a,a,points[-1]]):
                gold=[exact(u,v) for v in docs]
                assert all(s<=b for s,b in zip(gold,index._bounds(u)))
                ranking=sorted(enumerate(gold),key=lambda x:(-x[1],x[0]))
                for k in (1,3,len(docs)):
                    got,n=index.topk(u,k)
                    result,stats=tree.topk(u,k)
                    assert result==ranking[:k] and stats["exact"]==n
                    assert got==ranking[:k] and k<=n<=len(docs)
                    checks+=1
print(checks,'rankings match exhaustive scoring')
idx=Index([[(1,0)],[(0,1)],[(-1,0)],[(1,0)]],2)
assert idx.topk([(1,0)],1)==([(0,F(1))],1)
for size in (1,2,3,17,63,64,65):
    tree=TreeIndex([[(1,0)]]+[[(-1,0)]]*(size-1),2)
    result,counts=tree.topk([(1,0)],1)
    assert result==[(0,F(1))] and counts['exact']==1
    assert counts['leaf_bounds']<=2
    print(size,counts)
