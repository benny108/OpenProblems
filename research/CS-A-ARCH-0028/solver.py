"""Exact integer assignment for speculative paths. Bin Huang, assisted by OpenAI Codex."""
from random import SystemRandom


def matrix(trees, paths):
    """Input trees are prefix-closed sets of strings or tuples."""
    if len(trees) != len(paths):
        raise ValueError("unequal batch sizes")
    scores = []
    for tree in trees:
        root = {}
        for prefix in tree:
            node = root
            for token in prefix:
                node = node.setdefault(token, {})
        row = []
        for path in paths:
            depth, node = 0, root
            for token in path:
                if token not in node:
                    break
                node = node[token]
                depth += 1
            row.append(depth)
        scores.append(row)
    return scores


def solve(scores):
    """Hungarian shortest augmenting paths on negated rewards. Return primal and dual."""
    n = len(scores)
    if any(len(row) != n for row in scores):
        raise ValueError("square matrix required")
    u, v, owner = ([0]*(n+1) for _ in range(3))
    for start in range(1, n+1):
        owner[0] = start
        j = 0
        seen = set()
        slack = [None]*(n+1)
        prev = [0]*(n+1)
        while owner[j]:
            seen.add(j)
            i = owner[j]
            nxt = None
            for col in range(1, n+1):
                if col in seen:
                    continue
                reduced = -scores[i-1][col-1]-u[i]-v[col]
                if slack[col] is None or reduced < slack[col]:
                    slack[col], prev[col] = reduced, j
                if nxt is None or slack[col] < slack[nxt]:
                    nxt = col
            step = slack[nxt]
            for col in range(n+1):
                if col in seen:
                    u[owner[col]] += step
                    v[col] -= step
                else:
                    slack[col] -= step
            j = nxt
        while j:
            owner[j] = owner[prev[j]]
            j = prev[j]
    order = [None]*n
    for col in range(1, n+1):
        order[owner[col]-1] = col-1
    return tuple(order), tuple(-a for a in u[1:]), tuple(-b for b in v[1:])


def certified(scores, order, u, v):
    n = len(scores)
    return (len(u) == len(v) == n and sorted(order) == list(range(n))
            and all(len(row) == n and u[i]+v[order[i]] == row[order[i]]
                    and all(u[i]+v[j] >= value for j, value in enumerate(row))
                    for i, row in enumerate(scores)))


def verify(observed, draw_tree, baseline, size, rng=None):
    """Draw auxiliary trees and full paths with independent same-context callbacks."""
    if size < 1:
        raise ValueError("positive batch size required")
    rng = rng if rng is not None else SystemRandom()
    index = rng.randrange(size)
    trees = [observed if i == index else draw_tree(rng) for i in range(size)]
    paths = [baseline(tree, rng) for tree in trees]
    scores = matrix(trees, paths)
    order, u, v = solve(scores)
    if not certified(scores, order, u, v):
        raise ArithmeticError("invalid assignment certificate")
    return paths[order[index]], scores[index][order[index]]
