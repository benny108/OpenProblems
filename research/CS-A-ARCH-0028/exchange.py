"""Bin Huang, assisted by OpenAI Codex. Exact finite tree verifier components."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


def length(tree, path):
    return sum(path[:i] in tree for i in range(1, len(path)+1))


def assign(trees, paths):
    """Small-batch reference. Return indices into paths in tree order."""
    m = len(trees)
    if m != len(paths):
        raise ValueError("unequal batch sizes")
    scores = [[length(t, x) for x in paths] for t in trees]

    @lru_cache(None)
    def best(mask):
        if not mask:
            return 0, ()
        i = m-bin(mask).count("1")
        candidates = []
        for j in range(m):
            if mask & (1 << j):
                score, tail = best(mask ^ (1 << j))
                candidates.append((scores[i][j]+score, (j,)+tail))
        return max(candidates)
    return best((1 << m)-1)[1]


def improve(trees, joint, i, j, x, y):
    """Move joint mass around a positive rectangle. Return mass and gain."""
    gain = (length(trees[i], y)+length(trees[j], x)
            -length(trees[i], x)-length(trees[j], y))
    amount = min(joint[i].get(x, F(0)), joint[j].get(y, F(0))) if gain > 0 else F(0)
    if amount:
        for t, src, dst in ((i,x,y),(j,y,x)):
            joint[t][src] -= amount
            joint[t][dst] = joint[t].get(dst, F(0))+amount
    return amount, amount*gain


def appendix():
    # 'a' is an entire target cylinder. All four trees stop there.
    trees = [{'','a',s,s+'a',s+t} for s,t in product('bc',repeat=2)]
    data = [dict(a=15,ba=1,bb=1,bc=8),dict(a=15,bc=10),
            dict(a=15,ca=5,cb=5),dict(a=15,ca=5,cc=5)]
    joint = [{x:F(w,100) for x,w in row.items()} for row in data]
    target = dict(a=60,ba=1,bb=1,bc=18,ca=10,cb=5,cc=5)

    def check():
        for row in joint:
            assert min(row.values()) >= 0 and sum(row.values()) == F(1,4)
        for x,w in target.items():
            assert sum(row.get(x,0) for row in joint) == F(w,100)
        return sum(w*length(trees[i],x) for i,row in enumerate(joint)
                   for x,w in row.items())

    assert check() == F(132,100)
    assert improve(trees,joint,0,1,'bc','a') == (F(8,100),F(8,100))
    upper = sum(F(w,100)*max(length(t,x) for t in trees) for x,w in target.items())
    assert check() == upper == F(7,5)
    return trees,joint


if __name__ == '__main__':
    from itertools import permutations
    trees,joint = appendix()
    for paths in product(['a','ba','bb','bc','ca','cb','cc'],repeat=4):
        def score(order):
            return sum(length(t,paths[j]) for t,j in zip(trees,order))
        assert score(assign(trees,paths)) == max(map(score,permutations(range(4))))
    print('Appendix C: 33/25 -> 7/5. Verified 2401 assignments.')
