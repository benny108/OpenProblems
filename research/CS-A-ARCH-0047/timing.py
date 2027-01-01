"""Two-regime analytical scheduler. Bin Huang, ORCID 0009-0003-6759-8393.
CS-A-ARCH-0047, assisted by OpenAI Codex. No measured device timings.
"""
from fractions import Fraction as Q
from math import isqrt
from communication import ceildiv, lower_bits


def schedule(s, hbm, sram, macs, decoder):
    """Rates per tick: two bit throughputs, MAC throughput, decoded values.
    Return constructive work, a certified lower bound and a serial upper bound.
    """
    h, r, f, d = map(Q, (hbm, sram, macs, decoder))
    if min(h,r,f,d) <= 0:
        raise ValueError("positive rates required")
    b,k,n,a,w,m = s.batch,s.k,s.n,s.activation,s.weight,s.capacity
    if m < 32*a:
        raise ValueError("construction needs at least 32 activation words")
    j = b*s.live
    e = h/d
    p = max(w,min(a,int(e)))
    groups = k//s.group
    if e < a:
        mode = 'output'
        cols = min(m//(16*a), isqrt(m//(32*p)))
        rows = m//(8*a*cols)
        shape = min(rows,b),min(cols,n)
        bits,_,decodes = s.work(*shape)
        footprint = s.footprint(*shape)+a
    else:
        mode = 'weight'
        side = isqrt(m//(32*a))
        ng,nc = shape = min(groups,side),min(n,side)
        # Each packed group decoded once. Retain positional metadata.
        footprint = (a*(s.group//2 if s.sparse else 1)+(4 if s.sparse else 0))*ng*nc
        footprint += a*(s.group*ng+nc)+s.payload
        bits = (s.payload*groups*n+a*b*k*ceildiv(n,nc)
                +a*b*n*(2*ceildiv(groups,ng)-1))
        decodes = s.live
    assert footprint <= m
    # Every product consumes one activation port transaction. The construction
    # budgets at most 5A per product, 4A per decode, and one SRAM bit per DMA bit.
    port = 5*a*j + 4*a*decodes+bits
    coupled = isqrt((a*a*p*j*j-1)//(108*m))+1
    lower = max(lower_bits(s)/h, s.live/d, j/f, a*j/r,
                coupled/(h if p == w else h+p*d))
    serial = bits/h + port/r + j/f + decodes/d
    return dict(mode=mode,shape=shape,footprint=footprint,hbm_bits=bits,
                decoded=decodes,sram_budget=port,lower=lower,serial=serial)
