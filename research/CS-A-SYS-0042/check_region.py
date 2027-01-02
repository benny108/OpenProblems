from region import vertices, joint, Q
from itertools import product

# Two ways to miss are disjoint. A third outcome violates both metrics.
assert joint([(Q(1,4),2,1),(Q(1,4),1,2),(Q(1,4),2,2),(Q(1,4),1,1)],1,1)==Q(3,4)
count = 0
for t,u,j in product(range(1,5),range(1,5),range(11)):
    eps = Q(j,10)
    # Mandatory alternation. First state chooses between a fast joint miss
    # and a slow hit. Second state always hits.
    rows = [[([0,1],1,1,1),([0,1],1+t,1,0)],[([1,0],u,1,0)]]
    rate,x,policy = max(vertices(rows,eps))
    fast = min(2*eps,1)
    assert policy[0][0]==fast and rate==Q(2)/(1+u+t*(1-fast))
    count += 1
assert not list(vertices([[([1],1,1,1)]],0))
assert max(vertices([[([1,0],2,1,0)],[([0,1],1,1,0)]],0))[0]==1
print(count,'alternating cases, infeasible case and disconnected case passed')
