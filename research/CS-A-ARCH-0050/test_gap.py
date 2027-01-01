from gap import F,gap
from planes import X
from itertools import product

def brute(x,w,balanced):
    energy=sum(m*t*t for m,t in zip(w,x))
    best=F(1)
    for codes in product(range(2),repeat=len(x)):
        if balanced and sum(codes)!=len(x)//2: continue
        for y in product(x,repeat=2):
            a=sum(m*y[c]**2 for m,c in zip(w,codes))
            d=sum(m*t*y[c] for t,m,c in zip(x,w,codes))
            if a and d>0:
                best=min(best,1-F(d*d,a*energy))
    return best

cases=0
for x in [(-3,0,1,5),(0,1,0,-1),(-4,-2,0,0)]:
    for w in product(range(3),repeat=4):
        if not sum(m*t*t for m,t in zip(w,x)): continue
        delta,a,b=gap(x,w,1)
        assert delta>=0
        for result,flag in [(a,True),(b,False)]:
            assert result[0]==brute(x,w,flag)
            cases+=1
print(cases,'small optima')
w=(512,384,288,192,128,64,32,1)*2
for width in (2,3):
    delta,a,b=gap(X,w,width)
    for loss,scale,groups in (a,b):
        assert sorted(i for g,j in groups for i in g)==list(range(16))
        assert sum(w[i]*(X[i]-scale*X[j])**2 for g,j in groups for i in g)==19616*loss
    assert delta=={2:F(38662097,4882964905),3:F(33756123,3171370825)}[width]
    print(width,delta,float(delta))
