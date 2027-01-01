"""Bin Huang, assisted by OpenAI Codex. Exact integer-weight sampling."""
from collections import deque
from itertools import accumulate
from bisect import bisect_right
from random import SystemRandom


def allocate(rows, targets, levels):
    """Return assigned tokens, final token prices and bid count."""
    if len(rows) != len(targets) or levels < 1:
        raise ValueError("incompatible sizes or levels")
    slots = {}
    for a in targets:
        slots.setdefault(a, deque()).append((0, None))
    pending = deque(range(len(rows)))
    unmatched = []
    bids = 0
    while pending:
        i = pending.popleft()
        best, token = levels, None
        for a in rows[i]:
            if a in slots and slots[a][0][0] < best:
                best, token = slots[a][0][0], a
        if token is None:
            unmatched.append(i)
            continue
        queue = slots[token]
        _, old = queue.popleft()
        queue.append((best + 1, i))
        bids += 1
        if old is not None:
            pending.append(old)
    result = [None] * len(rows)
    for a, queue in slots.items():
        for _, owner in queue:
            result[unmatched.pop() if owner is None else owner] = a
    return result, {a: queue[0][0] for a, queue in slots.items()}, bids


def sampler(weights, rng):
    if any(type(w) is not int or w < 0 for w in weights) or not sum(weights):
        raise ValueError("expected nonnegative integer weights with positive sum")
    cdf = list(accumulate(weights))
    return lambda: bisect_right(cdf, rng.randrange(cdf[-1]))


def verify(observed, drafts, target, size, levels, rng=None):
    """Observed must be drawn independently across coordinates from drafts."""
    if (size < 1 or len(observed) != len(drafts) or
            any(len(q) != len(target) for q in drafts)):
        raise ValueError("invalid size or dimensions")
    rng = rng or SystemRandom()
    draw = [sampler(q, rng) for q in drafts]
    output = sampler(target, rng)
    index = rng.randrange(size)
    rows = [observed if i == index else tuple(f() for f in draw)
            for i in range(size)]
    return allocate(rows, [output() for _ in rows], levels)[0][index]
