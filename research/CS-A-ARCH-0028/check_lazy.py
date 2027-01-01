from itertools import product
from random import Random
from solver import matrix, solve
from lazy import allocate, verify_lazy


def chain(x):
    return {x[:i] for i in range(len(x)+1)}


def check():
    trees = [chain((0,0,0)) | chain((1,0)), chain((0,1,1)) | chain((1,1,0))]
    n = 0
    for paths in product(list(product(range(2),repeat=3)), repeat=2):
        full = matrix(trees, paths)
        opt,_,_ = solve(full)
        value = sum(full[i][j] for i,j in enumerate(opt))
        for cuts in product(range(4), repeat=2):
            seeds = [x[:c] for x,c in zip(paths,cuts)]
            def extend(j,x):
                assert x == paths[j][:len(x)]
                assert any(x+(b,) in t for t in trees for b in range(2))
                return paths[j][len(x)]
            order,gains,_ = allocate(trees,seeds,3,extend)
            assert sum(gains)==value
            assert gains==tuple(full[i][j] for i,j in enumerate(order))
            n+=1
    # One tree can extend (0,), while both seeds equal (0,).
    # With deterministic continuation 1 the optimistic assignment needs only one column.
    trees = [chain((0,1)),chain((0,))]
    calls = []
    _,gains,_ = allocate(trees,[(0,),(0,)],2,lambda j,x: calls.append(j) or 1)
    assert len(calls)==1 and sum(gains)==3
    # Check distribution caching separately from draws. Both rows require a draw.
    seen,draws = [],[]
    def target(x):
        seen.append(x)
        def draw(rng):
            draws.append(x)
            return 1
        return draw
    result = verify_lazy(trees[0],lambda rng:trees[0],lambda t,rng:(0,),
                         target,2,3,Random(2))
    assert result==((0,1,1),2)
    assert seen==[(0,),(0,1)] and draws==[(0,),(0,),(0,1)]
    print(n, "prefix/full comparisons passed, caching and deferred suffix checked")


if __name__ == '__main__':
    check()
