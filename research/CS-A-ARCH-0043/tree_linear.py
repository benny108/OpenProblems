"""CS-A-ARCH-0043. Bin Huang (0009-0003-6759-8393), assisted by Codex.
Exact tree scheduling using one integer deadline per subtree.
"""
from fractions import Fraction


def tree(parent, m, fee, competitive=True):
    """Return the optimum and an attaining set, including the charged root.

    parent[0] must be -1. All other parents precede their children.
    Arithmetic uses a positive rational fee. For exact decimals pass strings.
    """
    n = len(parent)
    price = Fraction(fee)
    if not (1 <= m <= n and parent[0] == -1 and price > 0):
        raise ValueError("invalid budget, root or fee")
    a, b = price.numerator, price.denominator
    depth = [0]*n
    leaf = [True]*n
    for i in range(1, n):
        p = parent[i]
        if not 0 <= p < i:
            raise ValueError("parent must precede child")
        depth[i] = depth[p]+1
        leaf[p] = False
    # Scores have the form (a*t + b*r) / scale[v].
    scale = {v: (a + (min(a, b*depth[v]) if m > 1 else b*depth[v]))
             if competitive else b for v in range(n) if leaf[v]}
    grid = max(scale.values())**2 + 1

    def decide(z):
        """First feasible charged count at score <= z/grid."""
        limits = {v: z*s//grid for v,s in scale.items()}
        max_count = min(m, min(limits.values())//a)
        for count in range(1, max_count+1):
            need = [0]*n
            for v,cap in limits.items():
                need[v] = max(0, depth[v] - (cap - a*count)//b)
            cuts = {0}
            for u in range(n-1, 0, -1):
                if need[u] == depth[u]:
                    cuts.add(u)
                    if len(cuts) > count:
                        break
                elif need[u] > need[parent[u]]:
                    need[parent[u]] = need[u]
            else:
                return cuts
        return None

    # Root-only schedule supplies a feasible upper endpoint.
    lo = 0
    hi = max(((a+b*depth[v])*grid+s-1)//s for v,s in scale.items())
    while lo+1 < hi:
        mid = (lo+hi)//2
        if decide(mid) is None:
            lo = mid
        else:
            hi = mid
    cuts = decide(hi)
    # Return the actual rational score of the witness, never a rounded price.
    distance = [0]*n
    for v in range(1,n):
        if v not in cuts:
            distance[v] = distance[parent[v]]+1
    value = max(Fraction(a*len(cuts)+b*distance[v], s) for v,s in scale.items())
    return value, tuple(sorted(cuts))
