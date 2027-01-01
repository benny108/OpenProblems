from itertools import product
from fractions import Fraction as Q
from tiles import Layer
from timing import schedule


def replay(s,plan):
    """Count DMA and decoder operations by explicit tile traversal."""
    i,c = plan['shape']
    bits = decoded = 0
    g = s.group
    for col in range(0,s.n,c):
        width = min(c,s.n-col)
        if plan['mode'] == 'weight':
            for start in range(0,s.k,i*g):
                steps = min(i*g,s.k-start)
                bits += steps//g * width * s.payload
                decoded += steps//g * width * (2 if s.sparse else 1)
                bits += s.activation*s.batch*(steps+width*(1+(start>0)))
        else:
            for start in range(0,s.batch,i):
                rows = min(i,s.batch-start)
                bits += s.activation*rows*(width+s.k)
                bits += s.k//g * width * s.payload
                decoded += s.k//g * width * (2 if s.sparse else 1)
    return bits,decoded


def check():
    count = 0
    for b,k,n,a,sp,units in product([1,7,91],[4,28],[1,13,37],[8,16,128],
                                    [False,True],[32,199,2048]):
        for w in (1,a//2,a-1):
            s = Layer(b,k,n,a,w,a*units,sp)
            for e in (Q(1,3),Q(w)+Q(1,2),Q(a)-Q(1,3),Q(a),Q(a)*100):
                p = schedule(s,1,7,13,1/e)
                assert replay(s,p) == (p['hbm_bits'],p['decoded'])
                assert p['lower'] <= p['serial'] <= 3483*p['lower']
                count += 1
    return count


if __name__ == '__main__':
    print(check())
