"""Compare the reduced search against every feasible rectangular tile."""
from fractions import Fraction as Q
from itertools import product
from tiles import Layer,plan


def check():
    total = 0
    for b,n,k,s,w in product(range(1,19),range(1,11),(4,12),(False,True),(2,4)):
        for capacity in (128,511,1024):
            layer = Layer(b,k,n,16,w,capacity,s)
            all_work = [layer.work(i,j) for i in range(1,b+1) for j in range(1,n+1)
                        if layer.footprint(i,j) <= capacity]
            reduced = [layer.work(*t) for t in layer.candidates()]
            assert all(any(all(x<=y for x,y in zip(r,p)) for r in reduced) for p in all_work)
            rates = (7,3,2)
            value,work,tile,_ = plan(layer,*rates)
            assert layer.work(*tile) == work
            assert (value,work) == min((max(Q(x,y) for x,y in zip(p,rates)),p) for p in all_work)
            total += 1
    return total


if __name__ == '__main__':
    print(check())
    for d in (8,16):
        print(d, plan(Layer(3,d,d,16,4,65536),1,Q(1,4),1))
