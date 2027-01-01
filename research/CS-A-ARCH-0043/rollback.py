"""CS-A-ARCH-0043. Bin Huang, ORCID 0009-0003-6759-8393. Codex assisted.
Exact rational arithmetic. Count the root as one charged checkpoint.
"""
from collections import deque
from fractions import Fraction as F


def geometric(k, m, q, fee):
    """Return (expected cost, checkpoints) for ordered prefix replay.
    O(m k) arithmetic operations. q and fee should be rational.
    """
    q, fee = F(q), F(fee)
    if not (1 <= m <= k and 0 < q < 1 and fee > 0):
        raise ValueError("invalid horizon, budget, probability or price")
    n = k + 1
    mass, moment = [F(0)], [F(0)]
    w = F(1)
    for i in range(n):
        mass.append(mass[-1] + w)
        moment.append(moment[-1] + i*w)
        w *= q
    prev = [F(0)] + [None]*n
    back = []
    best = None
    for count in range(1, m+1):
        hull = deque()
        curr, parents = [None]*(n+1), [None]*(n+1)
        for b in range(count, n+1):
            a = b-1
            if prev[a] is not None:
                z = prev[a] - moment[a] + a*mass[a]
                while len(hull) >= 2:
                    i, u = hull[-2]
                    j, v = hull[-1]
                    if (v-u)*(a-j) < (z-v)*(j-i):
                        break
                    hull.pop()
                hull.append((a, z))
            while len(hull) >= 2:
                i, u = hull[0]
                j, v = hull[1]
                if v-u > (j-i)*mass[b]:
                    break
                hull.popleft()
            i, u = hull[0]
            curr[b] = moment[b] + u - i*mass[b]
            parents[b] = i
        back.append(parents)
        candidate = (curr[n]/mass[n] + fee*count, count)
        if best is None or candidate < best:
            best = candidate
        prev = curr
    cost, count = best
    cuts = []
    b = n
    for row in reversed(back[:count]):
        b = row[b]
        cuts.append(b)
    return cost, tuple(reversed(cuts))


def tree(parent, m, fee, competitive=True):
    """Known tree, leaf hidden until all writes. Return exact value and cuts.
    Competitive compares each outcome against a leaf-aware offline writer.
    Otherwise minimize absolute worst cost. Root parent is -1.
    """
    fee = F(fee)
    if not (1 <= m <= len(parent) and parent[0] == -1 and fee > 0):
        raise ValueError("invalid budget, root or price")
    depth = [0]
    for i, p in enumerate(parent[1:], 1):
        if not 0 <= p < i:
            raise ValueError("parents must precede children")
        depth.append(depth[p]+1)
    leaves = sorted(set(range(len(parent))) - set(parent))
    scale = {v: (fee + (min(fee, depth[v]) if m > 1 else depth[v]))
             if competitive else F(1) for v in leaves}

    def stab(value, count):
        paths = []
        for v in leaves:
            radius = int((value*scale[v] - fee*count) // 1)
            if radius < 0:
                return None
            if radius >= depth[v]:
                continue
            path = [v]
            for _ in range(radius):
                path.append(parent[path[-1]])
            paths.append((depth[path[-1]], path))
        cuts = {0}
        for _, path in sorted(paths, reverse=True):
            if cuts.isdisjoint(path):
                cuts.add(path[-1])
                if len(cuts) > count:
                    return None
        return tuple(sorted(cuts))

    best = None
    for count in range(1, m+1):
        values = sorted({(fee*count+r)/scale[v] for v in leaves
                         for r in range(depth[v]+1)})
        lo, hi = 0, len(values)-1
        while lo < hi:
            mid = (lo+hi)//2
            if stab(values[mid], count) is None:
                lo = mid+1
            else:
                hi = mid
        cuts = stab(values[lo], count)
        candidate = (values[lo], len(cuts), cuts)
        if best is None or candidate < best:
            best = candidate
    return best[0], best[2]
