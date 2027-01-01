from batch import allocate, verify
from itertools import product, permutations
from collections import Counter
from fractions import Fraction as F
from random import Random

choices = [(0,0,0),(1,1,1),(2,2,2),(0,1,0),(1,2,2),(0,2,0),(0,1,2)]
count = 0
for rows in product(choices, repeat=3):
    for target in product(range(3), repeat=3):
        opt = max(sum(a in x for x,a in zip(rows,t)) for t in permutations(target))
        for L in (1,2,4):
            out,p,bids = allocate(rows,target,L)
            hits = sum(a in x for x,a in zip(rows,out))
            dual = sum(L-min(p.get(a,L) for a in x) for x in rows)+sum(p[a] for a in target)
            assert sorted(out)==sorted(target) and bids <= 3*L
            assert L*opt <= dual <= (L+1)*hits
            count += 1
# Distinct Bernoulli laws 1/2, 1/3, 1/4. Exact target probability 2/5.
law = {}
for x in product(range(2), repeat=3):
    law[x] = F((1 if x[1] else 2)*(1 if x[2] else 3),24)
joint = Counter()
for x,y in product(law,repeat=2):
    for t in product(range(2),repeat=2):
        w = law[x]*law[y]*F((2 if t[0] else 3)*(2 if t[1] else 3),25)
        for row,a in zip((x,y),allocate([x,y],t,3)[0]):
            joint[row,a] += w/2
assert all(joint[x,0]+joint[x,1]==law[x] for x in law)
assert sum(joint[x,1] for x in law)==F(2,5)
assert verify((0,1,2),[[1,0,0],[0,1,0],[0,0,1]],[0,1,0],16,4,Random(1))==1
print(count, 'certificates; exact acceptance',sum(w for (x,a),w in joint.items() if a in x))
