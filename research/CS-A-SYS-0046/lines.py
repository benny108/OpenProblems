"""Contiguous KV record layout, exact ticks. Bin Huang, OpenAI Codex assisted."""
from fractions import Fraction
from math import ceil


def prices(L, size, B, selected, rho, hbm, rdma, setup=0, startup=0):
    if any(type(x)!=int or x<=0 for x in (L,size,B)):
        raise ValueError
    rho,hbm,rdma,setup,startup = map(lambda x: Fraction(str(x)),(rho,hbm,rdma,setup,startup))
    if min(rho,hbm,rdma)<=0 or min(setup,startup)<0:
        raise ValueError
    lines = set()
    for i in selected:
        if type(i)!=int or not 0<=i<L:
            raise ValueError
        lines.update(range(i*size//B, ((i+1)*size-1)//B+1))
    return ceil(setup+len(lines)*B/(rho*hbm)),ceil(startup+L*size/rdma)


if __name__=='__main__':
    assert prices(4,32,64,[0,1],1,32,64,startup=1)==(2,3)
    assert prices(4,32,64,[0,2],1,32,64,startup=1)==(4,3)
    assert prices(4,96,64,[0,1],1,32,64)==(6,6)
