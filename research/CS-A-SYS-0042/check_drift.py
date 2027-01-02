"""Check against rational finite-horizon workload distributions."""
from collections import defaultdict
from drift import certificate, synthesize, Q

def check(rows,r,slack):
    c = certificate(rows,r,slack)
    assert c is not None
    for start in range(len(rows)):
        weights = {(start,0): Q(1)}
        for t in range(41):
            assert sum(weights.values())==1
            assert sum(p for (s,w),p in weights.items() if w>slack)<=c['tail']
            moment = sum(p*r**w*c['h'][s] for (s,w),p in weights.items())
            assert moment<=c['M']
            nxt = defaultdict(Q)
            for (s,w),p in weights.items():
                for prob,u,x in rows[s]:
                    nxt[u,max(0,w+x)] += p*prob
            weights = nxt
    return c

# A burst mode with positive increment cannot contract with constant h.
rows = [[(Q(1),1,1)],[(Q(1,4),0,0),(Q(3,4),0,-2)]]
c = check(rows,Q(3,2),20)
assert c['tail']<Q(1,100)
for a in (4,5,6,7):
    row = [(Q(1,a),0,1),(Q(a-1,a),0,-1)]
    for r in (Q(3,2),Q(2)):
        c1 = check([row],r,8)
        # Birth-death stationary tail, independent of the moment recursion.
        assert Q(1,a-1)**9<=c1['tail']
assert certificate([[(1,0,1)]],2,5) is None
assert certificate([[(1,0,0)]],2,5) is None
policy,base,witness = synthesize([[[(1,0,1)],rows[0]],[rows[1]]],[Q(3,2),Q(2)],20)
assert policy==(1,0)
print('410 distributions, 8 geometric tails, policy',policy,'base',base,'bound',witness['tail'])
