"""Certified prefix-only assignment. Bin Huang, assisted by OpenAI Codex."""
from random import SystemRandom
from solver import matrix, solve, certified


def _depths(tree, horizon):
    if () not in tree:
        raise ValueError("empty prefix required")
    result = {}
    for prefix in tree:
        if len(prefix) > horizon or (prefix and prefix[:-1] not in tree):
            raise ValueError("invalid prefix tree")
        result[prefix] = len(prefix)
    for prefix in sorted(tree, key=len, reverse=True):
        if prefix:
            parent = prefix[:-1]
            result[parent] = max(result[parent], result[prefix])
    return result


def allocate(trees, seeds, horizon, extend):
    """Return a certified permutation, scores and revealed path prefixes.

    extend(j, prefix) produces one fresh continuation token for column j.
    Its conditional law must agree with the baseline's deferred suffix.
    """
    if horizon < 0 or len(trees) != len(seeds) or not trees:
        raise ValueError("invalid batch")
    paths = [tuple(x) for x in seeds]
    if any(len(x) > horizon for x in paths):
        raise ValueError("seed exceeds horizon")
    depths = [_depths(t, horizon) for t in trees]
    while True:
        low = matrix(trees, paths)
        high = [[table.get(x, row[j]) for j,x in enumerate(paths)]
                for table,row in zip(depths,low)]
        order,u,v = solve(high)
        if not certified(high, order, u, v):
            raise ArithmeticError("invalid upper certificate")
        pending = [j for i,j in enumerate(order) if high[i][j] > low[i][j]]
        if not pending:
            return order, tuple(low[i][j] for i,j in enumerate(order)), paths
        for j in pending:
            paths[j] += (extend(j, paths[j]),)


def verify_lazy(observed, draw_tree, seed, target, size, horizon, rng=None):
    """target(prefix) returns a sampler callable, never a cached random token."""
    if size < 1 or horizon < 0:
        raise ValueError("invalid size or horizon")
    rng = rng if rng is not None else SystemRandom()
    index = rng.randrange(size)
    trees = [observed if i == index else draw_tree(rng) for i in range(size)]
    cache = {}

    def sample(prefix):
        if prefix not in cache:
            cache[prefix] = target(prefix)
        return cache[prefix](rng)

    seeds = [seed(tree, rng) for tree in trees]
    order, gains, paths = allocate(trees, seeds, horizon, lambda j,x: sample(x))
    path = paths[order[index]]
    while len(path) < horizon:
        path += (sample(path),)
    return path, gains[index]
