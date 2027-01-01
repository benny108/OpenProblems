from exchange import appendix, assign, length
from solver import certified, matrix, solve, verify
from itertools import product
from random import Random
from fractions import Fraction as F
from collections import Counter

trees, joint = appendix()
for paths in product(['a','ba','bb','bc','ca','cb','cc'],repeat=4):
    scores = matrix(trees, paths)
    assert scores == [[length(t,x) for x in paths] for t in trees]
    a,u,v = solve(scores)
    assert certified(scores,a,u,v)
    assert sum(u)+sum(v) == sum(scores[i][j] for i,j in enumerate(assign(trees,paths)))
for values in product(range(2), repeat=9):
    scores = [values[i:i+3] for i in range(0,9,3)]
    assert certified(scores,*solve(scores))
assert not certified([[1]], (0,), (0,), (0,))
assert verify({(),(4,)}, None, lambda t,r: (4,5),1,Random(1)) == ((4,5),1)
# Undo the hand exchange, then enumerate the iid M=2 algorithm separately.
joint[0].update(a=F(15,100),bc=F(8,100))
joint[1].update(a=F(15,100),bc=F(10,100))
atoms = [(i,x,w) for i,row in enumerate(joint) for x,w in row.items()]
out = Counter()
for (i,x,w),(j,y,z) in product(atoms,repeat=2):
    paths = [x,y]
    order,_,_ = solve(matrix([trees[i],trees[j]],paths))
    for t,a in zip((i,j),order):
        out[t,paths[a]] += w*z/2
for t in range(4):
    assert sum(w for (i,x),w in out.items() if i==t)==F(1,4)
for path in set(x for _,x,_ in atoms):
    assert sum(out[i,path] for i in range(4))==sum(w for _,x,w in atoms if x==path)
mean = sum(w*length(trees[i],x) for (i,x),w in out.items())
assert mean == F(333,250)
print('2401 tree assignments, 512 binary matrices, exact two-row mean',mean)
