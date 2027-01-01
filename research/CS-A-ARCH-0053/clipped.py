"""Prefix capacities and clipped work. Bin Huang, assisted by OpenAI Codex."""
from itertools import combinations_with_replacement
from waves import check,cost,up


def profile_schedule(lengths,w,params,depth=3,precision=8):
    """Return (cost,splits). precision=None uses all integer heights."""
    check(lengths,w)
    if type(depth)!=int or depth<1 or (precision is not None and
                                  (type(precision)!=int or precision<1)):
        raise ValueError
    base=(1,)*len(lengths)
    best=(cost(lengths,w,base,params),base)
    a,b,_,_=params
    grid=[1]
    while grid[-1]<max(lengths):
        grid.append(grid[-1]+(1 if precision is None else up(grid[-1],precision)))
    options=[sorted({up(n,h) for h in grid}) for n in lengths]
    caps=sorted(set().union(*options))
    # Height zero is a dummy wave after the last occupied one.
    for increasing in combinations_with_replacement([0]+grid,depth):
        heights=increasing[::-1]
        if not heights[0]:
            continue
        cutoff=a+b*heights[-1] if heights[-1] else 0
        for cap in caps:
            states={(0,)*(depth-1):(0,())}
            for n,row in zip(lengths,options):
                menu={}
                for k in row:
                    if k>cap:
                        break
                    t=up(n,k)
                    if t>heights[0]:
                        continue
                    delta=tuple(k if t>h else 0 for h in heights[1:])
                    item=(k*min(cutoff,a+b*t),k)
                    menu[delta]=min(item,menu.get(delta,item))
                nxt={}
                for state,(work,plan) in states.items():
                    for delta,(unit,k) in menu.items():
                        key=tuple(x+y for x,y in zip(state,delta))
                        if any(z>j*w for j,z in enumerate(key,1)):
                            continue
                        item=(work+unit,plan+(k,))
                        nxt[key]=min(item,nxt.get(key,item))
                states=nxt
                if not states:
                    break
            if states:
                _,plan=min(states.values())
                best=min(best,(cost(lengths,w,plan,params),plan))
    return best
