"""Exact finite check of Appendix D's weighted calibration criterion."""
from itertools import product, combinations_with_replacement
from fractions import Fraction

def witness(weights):
    """Return None on success, else a pattern (zero means fair) and threshold."""
    w = tuple(map(Fraction, weights))
    if not w or min(w) <= 0:
        raise ValueError("Use a nonempty list of positive rational weights")
    for pattern in product((0, 1, -1), repeat=len(w)):
        if 1 not in pattern or -1 not in pattern:
            continue
        fair = [a for a, b in zip(w, pattern) if not b]
        fixed = [a*b for a, b in zip(w, pattern) if b]
        residual = [sum(a*b for a,b in zip(fair,z))
                    for z in product((1,-1),repeat=len(fair))]
        def outcomes(offset):
            return sorted(abs(offset+y) for y in residual)
        for x,y in zip(outcomes(sum(fixed)),outcomes(sum(map(abs,fixed)))):
            if x > y:
                return pattern, x
    return None

if __name__ == '__main__':
    count = 0
    for c,b,a in combinations_with_replacement(range(1,17),3):
        assert (witness([a,b,c]) is None) == (a == b)
        count += 1
    assert witness([2,1,1]) == ((0,1,-1),2)
    assert all(witness([1]*m) is None for m in range(1,8))
    print(count, "sorted triples, weighted failure and seven equal-weight cases verified")
