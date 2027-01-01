from itertools import combinations,combinations_with_replacement
from packing import construct,pack
from threshold import strict,project

count=0
for b in range(2,7):
    n=2*b
    for k in range(1,n):
        for sizes in combinations_with_replacement(range(1,b+1),k):
            if sum(sizes)!=n:continue
            w,links,L=construct(sizes,b,11)
            ans=pack(sizes,b)
            if ans is not None:
                assert sorted(ans)==list(range(n))
                assert strict(n,project(w,ans,links,L),3) is not None
            # All distinct assignments of vertices to two clusters up to symmetry.
            # Permuting slots within either cluster preserves every arc duration.
            seen=False
            for part in combinations(range(1,n),b-1):
                order=[0,*part]+[i for i in range(1,n) if i not in part]
                pi=[order.index(i) for i in range(n)]
                edges=project(w,pi,links,L)
                local=all(pi[i]//b==pi[j]//b for i,j,_ in links)
                expected=2 if local else 12
                assert strict(n,edges,expected) is None
                assert strict(n,edges,expected+1) is not None
                seen|=local
                count+=1
            assert seen==(ans is not None)
print(count,'cluster assignments')
