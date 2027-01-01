"""Finite receiver scheduling games. Bin Huang (@benny108), assisted by OpenAI Codex.
An action has nonempty outcomes (successor, completed switch). Each step costs
one cycle. Missing actions model stalls with no legal move. Include a flagged
self-loop at a correctly terminated state. Exclude incorrect matches.
"""


def synthesize(game, deadline):
    """Largest restart region and a stationary policy with bounded progress gaps."""
    if type(deadline) is not int or deadline < 1:
        raise ValueError("positive deadline required")
    region = set(game)
    while True:
        rank, policy = {}, {}
        for k in range(1, deadline + 1):
            layer = {}
            for state in region - rank.keys():
                for action, outcomes in game[state].items():
                    if outcomes and all(t in (region if done else rank)
                                        for t, done in outcomes):
                        layer[state] = action
                        break
            if not layer:
                break
            policy.update(layer)
            rank.update(dict.fromkeys(layer, k))
        if len(rank) == len(region):
            return rank, policy
        region = set(rank)


def optimum(game, initial):
    """Minimum worst number of ticks between completions, or None."""
    if initial not in game:
        raise ValueError("unknown start")
    lo, hi = 1, len(game)+1
    while lo < hi:
        mid = (lo + hi)//2
        if initial in synthesize(game, mid)[0]:
            hi = mid
        else:
            lo = mid + 1
    if lo > len(game):
        return None
    return lo, *synthesize(game, lo)


def oracle(game, deadline):
    # Explicit safety game on state x time remaining.
    safe = {(s,k) for s in game for k in range(1,deadline+1)}
    while True:
        subset = {(s,k) for s,k in safe if any(
            outcomes and all((t,deadline if done else k-1) in safe
                             for t,done in outcomes)
            for outcomes in game[s].values())}
        if subset == safe:
            return safe
        safe = subset


if __name__ == "__main__":
    from itertools import product
    arcs = list(product(range(2), (False,True)))
    options = [tuple(e for i,e in enumerate(arcs) if mask >> i & 1)
               for mask in range(16)]
    count = 0
    for a,b,c,d in product(options,repeat=4):
        g = {0:{0:a,1:b},1:{0:c,1:d}}
        for h in (1,2,3):
            r, pi = synthesize(g,h)
            assert oracle(g,h) == {(s,k) for s in r for k in range(r[s],h+1)}
            for s in r:
                assert g[s][pi[s]] and all(t in r and (done or r[t]<r[s])
                                           for t,done in g[s][pi[s]])
        count += 1
    print(count, "games passed")
