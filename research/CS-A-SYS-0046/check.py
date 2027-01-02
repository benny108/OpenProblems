from batch import pareto
from itertools import product
count = 0
for ar, costs, buys, b in product([(0,0),(0,2),(0,8)],product((1,4),repeat=4),[(2,3),(6,6)],(1,2)):
    args = (ar,(costs[:2],costs[2:]),buys,(1,1),b)
    allpts = pareto(*args,prune=False)
    assert set(pareto(*args)) == {p for p in allpts if not any(
        q!=p and all(x<=y for x,y in zip(q,p)) for q in allpts)}
    count += 1
print(count, 'frontiers matched')
