"""Independent integer checks of all terms, including very low weight precision."""
from itertools import product
from math import isqrt
from communication import construct, lower_bits
from tiles import Layer


def check():
    total = 0
    for b,k,n,a,units,sp in product([1,3,64,129],[4,32,1024],[1,7,64,1025],
                                     [8,16,128],[32,65,512,8192],[False,True]):
        for w in (1,a//2,a-1):
            s = Layer(b,k,n,a,w,units*a,sp)
            rows, cols = construct(s)
            bits = s.work(rows,cols)[0]
            cap = min(units//16,isqrt(s.capacity//(32*w)))
            base = a*b*(n+k)+s.payload*(k//s.group)*n
            assert (bits-base)*cap <= 2*a*b*k*n
            lb = lower_bits(s)
            best = min(s.work(*tile)[0] for tile in s.candidates())
            assert lb <= best <= bits <= 2306*lb
            total += 1
    return total


if __name__ == '__main__':
    print(check())
