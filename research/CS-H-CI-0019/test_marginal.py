from fractions import Fraction as F
from marginal import Marginal
from stream import Stream

# Equally likely contexts, effects +1 and -1. True marginal target is 0.
for rare in (F(1,10), F(1,1000000)):
    policy={0:(F(1,2),1,0), 1:(rare,0,1)}
    for side in ('plus','minus'):
        old=new=F(0)
        for j,(q,u,v) in policy.items():
            for a in (0,1):
                w=(q if a else 1-q)/2
                y=u if a else v
                m=Marginal(2)
                m.prepare(policy)
                m.observe(j,a,y)
                s=Stream(2)
                s.update(q,u,v,a,y)
                old+=w*getattr(s,side)[1]
                new+=w*getattr(m._stream,side)[1]
        assert new==1 and old!=1
        print(rare,side,old,new)
try:
    m.observe(0,1,1)
    raise AssertionError
except RuntimeError:
    pass
