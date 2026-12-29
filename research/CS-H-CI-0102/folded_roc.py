"""Appendix L. Exact or compressed optimal folded-count tests.

Public interface: FoldedROC(groups, epsilon). Groups contain (cap,target)
pairs. Use integers, decimal strings or fractions, not binary floats.
Calibration and certificates are rational. No data or external libraries.
"""
from bisect import bisect_left
from fractions import Fraction as F
from itertools import groupby
from math import lcm
from secrets import randbelow


def _unit(value):
    if isinstance(value, (float, bool)):
        raise TypeError("Use an integer, fraction or decimal string")
    q = F(value)
    if not 0 <= q <= 1:
        raise ValueError("Expected a probability in [0,1]")
    return q


def _fold(means):
    """Unnormalized masses at K = m%2, m%2+2, ... , m."""
    v = [1]
    for t in means:
        a, b = t.denominator - t.numerator, t.denominator + t.numerator
        v = [a * x + b * y for x, y in zip(v + [0], [0] + v)]
    m = len(means)
    return [v[i] + (v[m-i] if 2*i != m else 0)
            for i in range((m+1)//2, m+1)]


def _factor(group):
    if not group:
        raise ValueError("Empty group")
    caps, targets = zip(*group)
    if min(targets) <= 0 or any(x > y for x, y in zip(sorted(caps), sorted(targets))):
        raise ValueError("Need positive targets dominating sorted caps")
    return tuple(zip(_fold(caps), _fold(targets)))


def _multiply(states, column):
    # Descending likelihood ratio. All cells share one denominator per law.
    cells = []
    for i, (p, r) in enumerate(states):
        for j, (u, v) in enumerate(column):
            if u:
                cells.append((F(r*v, p*u), i*len(column)+j, p*u, r*v))
            elif v:
                raise ArithmeticError("Support inclusion failed")
    cells.sort(key=lambda c: c[0], reverse=True)
    vertices = [(0, 0)]
    slots = []
    for _, block in groupby(cells, key=lambda c: c[0]):
        p, r = vertices[-1]
        indices = []
        for _, index, u, v in block:
            p, r = p + u, r + v
            indices.append(index)
        vertices.append((p, r))
        slots.append(indices)
    return vertices, slots


def _partition(vertices, q):
    """Greedily advance by a factor q on both ROC axes. Keep long edges."""
    i = 0
    total = vertices[-1][1]
    while i < len(vertices)-1:
        j = i+1
        left, hit = vertices[i]
        while q > 1 and j+1 < len(vertices):
            right, end = vertices[j+1]
            if (q.denominator * right > q.numerator * left or
                q.denominator * (total-hit) > q.numerator * (total-end)):
                break
            j += 1
        yield i, j
        i = j


def _local_factor(vertices, i, j):
    """Largest relative loss on one chord, testing its interior knots."""
    P, R = vertices[-1]
    a, x = vertices[i]
    b, y = vertices[j]
    d = b-a
    worst = F(1)
    for k in range(i+1, j):
        t, z = vertices[k]
        h = (b-t)*x + (t-a)*y  # compressed hit mass times d
        gain = z*P - t*R
        if gain:
            worst = max(worst, F(d*gain, h*P-t*R*d))
        if z != R:
            worst = max(worst, F(d*R-h, d*(R-z)))
        elif h != R*d:
            raise ArithmeticError("Lost a point of unit power")
    return worst


class FoldedROC:
    """Compile once before labels. Counts supplied to methods are absolute sums."""

    def __init__(self, groups, epsilon=0):
        groups = tuple(tuple((_unit(e), _unit(d)) for e, d in g) for g in groups)
        if not groups:
            raise ValueError("Empty design")
        eps = _unit(epsilon)
        q = 1 + eps/(2*len(groups))
        self.sizes = tuple(map(len, groups))
        states = [(1, 1)]
        self.factor = F(1)
        self._layers = []
        self.widths = []
        for group in groups:
            column = _factor(group)
            vertices, slots = _multiply(states, column)
            mapping = [-1] * (len(states)*len(column))
            states = []
            worst = F(1)
            for i, j in _partition(vertices, q):
                worst = max(worst, _local_factor(vertices, i, j))
                for k in range(i, j):
                    for slot in slots[k]:
                        mapping[slot] = len(states)
                a, x = vertices[i]
                b, y = vertices[j]
                states.append((b-a, y-x))
            if worst > q:
                raise ArithmeticError("Chord bound failed")
            self.factor *= worst
            # Counts below the endpoint support go to the least rejecting state.
            self._layers.append(tuple(k if k >= 0 else len(states)-1 for k in mapping))
            self.widths.append(len(states))
        if self.factor > 1+eps:
            raise ArithmeticError("Product bound failed")
        P, R = vertices[-1]
        p = r = 0
        curve = [(F(0), F(0))]
        for u, v in states:
            p, r = p+u, r+v
            curve.append((F(p, P), F(r, R)))
        self.roc = tuple(curve)
        self._levels = tuple(t for t, _ in curve)

    def power_bounds(self, alpha):
        """Attained worst-case power and an upper bound on the optimum."""
        a = _unit(alpha)
        k = max(1, bisect_left(self._levels, a))
        l, x = self.roc[k-1]
        h, y = self.roc[k]
        b = x + (y-x)*(a-l)/(h-l)
        return b, min(a + self.factor*(b-a), 1-(1-b)/self.factor)

    def p_interval(self, counts):
        """Conditional randomized p-value is uniform on this interval."""
        counts = tuple(counts)
        if len(counts) != len(self.sizes):
            raise ValueError("One folded count per group is required")
        state = 0
        for k, m, layer in zip(counts, self.sizes, self._layers):
            if type(k) is not int or k < 0 or k > m or (m-k) % 2:
                raise ValueError("Invalid folded count")
            state = layer[state*(m//2+1) + k//2]
        return self._levels[state], self._levels[state+1]

    def rejection_probability(self, counts, alpha):
        """Exact probability over the tie draw, conditional on observations."""
        low, high = self.p_interval(counts)
        return min(F(1), max(F(0), (_unit(alpha)-low)/(high-low)))

    def reject(self, counts, alpha):
        """Single prespecified level. Use a common tie draw across levels."""
        p = self.rejection_probability(counts, alpha)
        return randbelow(p.denominator) < p.numerator

    def reject_many(self, counts, levels):
        """Exactly simulate a single p-value against a finite list of levels."""
        low, high = self.p_interval(counts)
        ps = [min(F(1), max(F(0), (_unit(a)-low)/(high-low))) for a in levels]
        denominator = lcm(*(p.denominator for p in ps))
        draw = randbelow(denominator)
        return tuple(draw < p.numerator*(denominator//p.denominator) for p in ps)
