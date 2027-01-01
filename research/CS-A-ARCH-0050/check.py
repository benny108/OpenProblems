from planes import X,Q,moments,nested,optimal
w=(512,384,288,192,128,64,32,1)*2
v,order=nested(w)
assert v==4817 and order==(0,8,1,2,3,4,5,6,7,9,10,11,12,15,13,14)
energy=sum(m*x*x for m,x in zip(w,X))
assert energy==19616
for k,scale,outputs in [(2,Q(2,3),(1,6,-3,-8)),(3,Q(1,2),(0,3,6,12,-2,-4,-8,-12))]:
    size=16>>k
    bound=0
    for i in range(0,16,size):
        m,s,t=moments(range(i,i+size),w)
        bound+=t-Q(s*s,m)
    assert set(outputs)<=set(X)
    score=sum(w[i]*(X[i]-scale*outputs[j//size])**2 for j,i in enumerate(order))
    opt,a,y=optimal(order,w,k)
    assert opt*energy==sum(w[i]*(X[i]-a*y[j//size])**2 for j,i in enumerate(order))
    assert opt<=score/energy<bound/energy<=optimal(tuple(range(16)),w,k)[0]
    print(k,score/energy,bound/energy)
assert optimal(order,w,4)[0]==0
