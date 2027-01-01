from itertools import product
from pairs import solve, gain, optimum
from lookahead import two, encode


def verify(s,k,steps):
    assert len(steps)<=k
    for a,b,c,t in steps:
        assert c not in s and len(t)<len(s)
        assert tuple(x for z in t for x in ((a,b) if z==c else (z,)))==s
        s=t

n=hits=better=checked=0
worst=(1,None)
for alphabet,limit in [(2,9),(3,6)]:
    for length in range(limit+1):
        for s in product(range(alphabet),repeat=length):
            w=two(s)
            verify(s,2,w)
            assert gain(s,w)==optimum(s,2)
            checked+=1
            if alphabet!=2:
                continue
            for k in range(4):
                steps=encode(s,k)
                verify(s,k,steps)
                old=gain(s,solve(s,k))
                val=gain(s,steps)
                opt=optimum(s,k)
                assert old<=val<=opt
                n+=1
                hits+=val==opt
                better+=val>old
                if opt and val/opt<worst[0]:
                    worst=(val/opt,(s,k,val,opt))
print(checked,n,hits,better,worst)
s=tuple(map(int,'0001100111'))
assert optimum(s,3)==6
assert 5<=gain(s,encode(s,3))<=6
