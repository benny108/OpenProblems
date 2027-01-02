"""Independent exhaustive midpoint enumeration on small response families."""
from design import design,threshold,F,ceil,combinations
from itertools import product
from random import Random


def oracle(rows,k,delta):
    n = len(rows[0])
    rank = ceil((1-delta)*(n-k))-1
    def cost(K):
        U = [i for i in range(n) if i not in K]
        groups = {}
        for row in rows:
            groups.setdefault(tuple(row[i] for i in K),[]).append(row)
        def fiber(group):
            options = [{(a[i]+b[i])/2 for a in group for b in group} for i in U]
            return min(max(sorted(abs(row[i]-x) for i,x in zip(U,p))[rank]
                           for row in group) for p in product(*options))
        return max(map(fiber,groups.values()))
    return min(map(cost,combinations(range(n),k)))


rng = Random(653)
count = 0
for n in range(2,6):
    for trial in range(12):
        rows = [tuple(F(rng.randrange(3),2) for _ in range(n)) for j in range(4)]
        for d,k in product((F(1,5),F(1,2)),range(1,n)):
            e,K,tab = design(rows,k,d)
            assert e==oracle(rows,k,d)
            for row in rows:
                preds = tab[tuple(row[i] for i in K)]
                assert sum(abs(row[i]-x)<=e for i,x in preds.items())>=ceil((1-d)*(n-k))
            count += 1
assert threshold(list(product((0,1),repeat=3)),F(1,4),F(1,10)) is None
print(count,'designs and infeasible case matched')
