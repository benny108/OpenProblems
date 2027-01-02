"""Check all determinant maximizers, including ties, on short frontiers."""
from design import threshold, F, combinations

for m in range(2,6):
    n = 4*m
    x = range(2,n+2)
    D = n+2
    rows = [tuple(int(i>=j*m) for i in range(n)) for j in (1,2,3)]
    k,ans = threshold(rows,F(1,4),F(1,10))
    assert k==2 and ans[0]==0
    def det(K):
        A = sum((D-i)**2 for i in K)
        B = sum(i*(D-i) for i in K)
        C = sum(i*i for i in K)
        return A*C-B*B
    for size in range(2,m+1):
        best = max(map(det,combinations(x,size)))
        for K in combinations(x,size):
            if det(K)==best:
                assert all(i<2+m or i>=2+3*m for i in K)
    print(n,'configs, optimal',ans[1],'D-opt fails through',m)
