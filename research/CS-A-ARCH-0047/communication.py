"""Classical MAC schedule bounds for CS-A-ARCH-0047. Bin Huang, Codex assisted."""
from math import isqrt


def ceildiv(a, b):
    return (a+b-1)//b


def lower_bits(s):
    """Lower bound with cold inputs, final stores, and no coded intermediates."""
    a, w, m = s.activation, s.weight, s.capacity
    jobs = s.batch*s.live
    # At least half the activation rows in the reduction dimension are live.
    k_live = s.k//2 if s.sparse else s.k
    cold = a*s.batch*(s.n+k_live) + s.payload*(s.k//s.group)*s.n
    weighted = isqrt((a*a*w*jobs*jobs-1)//(108*m))+1
    return max(cold,weighted,ceildiv(a*a*jobs,18*m))


def construct(s):
    """Constant-time tile choice for m >= 32*a. Returns (rows, cols)."""
    a, w, m = s.activation, s.weight, s.capacity
    if m < 32*a:
        raise ValueError("construction needs at least 32 activation words")
    n = min(m//(16*a),isqrt(m//(32*w)))
    i = m//(8*a*n)
    return min(s.batch,i), min(s.n,n)
