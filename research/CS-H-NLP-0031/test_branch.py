from forest_lp import forest
from pairs import optimum,gain
from random import Random
rng=Random(372)
cases=[('11001010001011',3),('01100001111010',4)]
cases.extend((''.join(rng.choices('01',k=14)),rng.choice([2,3,4])) for _ in range(128))
cases=list(dict.fromkeys(cases))
gaps=left=0
for i,(word,k) in enumerate(cases):
    s=tuple(map(int,word))
    p,u=forest(s,k)
    q,v=forest(s,k,2)
    a,b=gain(s,p),gain(s,q)
    if i<2 or a<u:
        opt=optimum(s,k)
        print(word,k,a,u,b,v,opt,flush=True)
        assert b<=opt<=v
    if i<2:
        assert b==v==opt
    assert a<=b<=v<=u and len(q)<=k
    t=s
    for x,y,c,z in q:
        assert c not in t and len(z)<len(t)
        assert tuple(j for j0 in z for j in ((x,y) if j0==c else (j0,)))==t
        t=z
    gaps+=a<u
    left+=b<v
print(len(cases),gaps,left)
