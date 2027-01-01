from fractions import Fraction as F
from continuous import Continuous

s=Continuous()
for i in range(4096):
    s.prepare({0: ('1/2',0,0)})
    l,u=s.observe(0,i%2,0)
    assert l<=0<=u and l==-u
assert u<F(1,4)
print('zero path half-width:',float(u))
for q in (F(1,10), F(1,1000000)):
    for t in [F(j,8) for j in range(-8,9)]:
        s=Continuous()
        plus=minus=F(1)
        for i in range(100):
            s.prepare({0:(q,1,0),1:(F(1,2),0,1)})
            old=s.total
            interval=s.observe(i%2,1,1-i%2)
            delta=s.total-old-s.increment*t
            assert abs(delta)<=F(1,2)
            plus*=1+delta
            minus*=1-delta
            if max(plus,minus)>=40:
                break
            assert interval and interval[0]<=t<=interval[1]
print('inversion checks passed')
