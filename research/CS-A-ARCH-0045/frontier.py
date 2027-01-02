"""Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted."""
from collections import Counter
from fractions import Fraction as Q
from math import inf
from escape import solve


def frontier(scenarios, temperature, hops):
    """Yield (minimum extra copies, robust rate, per-scenario certificates).

    Each scenario lists (fixed routes, native counts, capacities, heat rows,
    maximum bridge count). Each heat row is (idle, slope). Use exact inputs.
    """
    if type(hops) is not int or hops < 0:
        raise ValueError("invalid hop budget")
    events = []
    n = 0
    for n, plans in enumerate(scenarios, 1):
        for j, (routes, native, caps, heat, bridges) in enumerate(plans):
            if type(bridges) is not int or bridges < 0:
                raise ValueError("invalid bridge count")
            if bridges > hops:
                continue
            paths = tuple(map(tuple, routes))
            loads = Counter(x for path in paths for x in path)
            rows = [(Q(temperature)-Q(idle), Q(slope)) for idle, slope in heat]
            rows.extend((Q(caps[x]), count) for x, count in loads.items())
            if any(a < 0 for _, a in rows) or any(Q(c) < 0 for c in caps.values()):
                raise ValueError("negative slope or capacity")
            if any(b < 0 for b, _ in rows):
                continue
            rate = min((b/a for b, a in rows if a), default=inf)
            k, order, slots = solve([(p,) for p in paths], native)
            events.append((k, n-1, rate, (j, order, slots)))
    if not n:
        yield 0, inf, ()
        return
    from itertools import groupby
    best = [-1]*n
    witnesses = [None]*n
    previous = -1
    key = lambda event: event[0]
    for k, batch in groupby(sorted(events, key=key), key):
        for _, i, rate, cert in batch:
            if rate > best[i]:
                best[i], witnesses[i] = rate, cert
        guaranteed = min(best)
        if guaranteed > previous:
            yield k, guaranteed, tuple(witnesses)
            previous = guaranteed
