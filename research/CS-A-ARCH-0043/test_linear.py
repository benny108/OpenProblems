"""Compare exact costs and verify the returned witnesses independently."""
from fractions import Fraction as F
from random import Random
from rollback import tree as reference
from tree_linear import tree
import test_rollback


def compare():
    rng = Random(43)
    count = 0
    for n in range(1, 26):
        for tail in (tuple(range(n-1)), (0,)*(n-1), tuple(rng.randrange(i) for i in range(1,n))):
            par = (-1,)+tail
            leaves = set(range(n))-set(par)
            for fee in (F(1,10007), F(10007,3), F(13,7), F(1,1)):
                m = rng.randint(1, min(6,n))
                for ratio in (False, True):
                    val, cuts = tree(par,m,fee,ratio)
                    assert cuts[0] == 0 and len(set(cuts)) == len(cuts) <= m
                    def dist(v, chosen):
                        r = 0
                        while v not in chosen:
                            v = par[v]
                            r += 1
                        return r
                    def scale(v):
                        d = dist(v,{0})
                        return 1 if not ratio else fee+(min(fee,d) if m>1 else d)
                    score = max((fee*len(cuts)+dist(v,cuts))/scale(v) for v in leaves)
                    assert val == score == reference(par,m,fee,ratio)[0]
                    count += 1
    return count


if __name__ == '__main__':
    test_rollback.tree = tree
    print("brute force", test_rollback.check_tree())
    print("reference", compare())
