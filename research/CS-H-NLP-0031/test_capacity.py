from itertools import product
from dictionary import _search
from pairs import gain, optimum

for limit in (1,4,16):
    old_closed=new_closed=old_nodes=new_nodes=0
    for s in product(range(2),repeat=9):
        opt=optimum(s,3)
        a,i,u=_search(s,3,limit,False)
        b,j,v=_search(s,3,limit,True)
        assert gain(s,a)<=opt<=u and gain(s,b)<=opt<=v
        old_closed+=gain(s,a)==u
        new_closed+=gain(s,b)==v
        old_nodes+=i
        new_nodes+=j
    print(limit,old_closed,new_closed,old_nodes,new_nodes)
