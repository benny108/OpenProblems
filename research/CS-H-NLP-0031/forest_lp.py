"""Repeated grammar forest LP. Bin Huang, assisted by OpenAI Codex."""
from collections import defaultdict
from fractions import Fraction as F
from math import floor
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from dictionary import parse,recover
from pairs import gain,solve


def forest(rows,k,depth=0):
    if type(depth)!=int or depth<0:
        raise ValueError("invalid branch depth")
    return _visit(tuple(rows),k,depth,{},None)


def _visit(rows,k,depth,fixed,parent_bound):
    s=tuple(rows)
    n=len(s)
    if type(k)!=int or k<0 or any(type(a)!=int or a<0 for a in s):
        raise ValueError
    k=min(k,max(n-1,0))
    best=solve(s,k)
    if not k or gain(s,best)==n-1:
        return best,gain(s,best)
    loc=defaultdict(list)
    for size in range(2,n//2+1):
        for i in range(n-size+1):
            loc[s[i:i+size]].append(i)
    words={w:a for w,a in loc.items() if a[-1]-a[0]>=len(w)}
    if not words:
        return best,k
    obj=[]
    def var(c):
        obj.append(c)
        return len(obj)-1
    constraints=[]
    def add(plus,minus=(),b=0):
        constraints.append((list(plus),list(minus),b))
    active=defaultdict(list)
    parent=defaultdict(list)
    node=defaultdict(list)
    rules={}
    for w,starts in words.items():
        for j in range(1,len(w)):
            y=var(-1)
            rules[w,j]=y
            active[w].append(y)
            for child in (w[:j],w[j:]):
                if len(child)>1:
                    add([y],active[child])
            occ={}
            for i in starts:
                x=var(1)
                occ[i]=x
                node[i,w].append(x)
                parent[i,w[:j]].append(x)
                parent[i+j,w[j:]].append(x)
                add([x],[y])
            add([y,y],occ.values())
            for i in starts:
                add([x for a,x in occ.items() if i<=a<i+len(w)],[y])
        add(active[w],b=1)
    add(rules.values(),b=k)
    for key,uses in parent.items():
        if len(key[1])==1:
            add(uses,b=1)
        else:
            add(uses,node[key])
    # Each occurrence is either consumed by a parent or starts a final tile.
    for t in range(n):
        covering=[key for key in node if key[0]<=t<key[0]+len(key[1])]
        add([x for key in covering for x in node[key]],
            [x for key in covering for x in parent[key]],1)
    for w,present in fixed.items():
        if present:
            add([],active[w],-1)
        else:
            add(active[w],b=0)
    rr,cc,aa,bb=[],[],[],[]
    for r,(plus,minus,b) in enumerate(constraints):
        bb.append(b)
        for cols,sign in ((plus,1),(minus,-1)):
            for c in cols:
                rr.append(r)
                cc.append(c)
                aa.append(sign)
    mat=coo_matrix((aa,(rr,cc)),shape=(len(bb),len(obj))).tocsr()
    out=linprog([-a for a in obj],A_ub=mat,b_ub=bb,bounds=(0,1))
    if not out.success:
        if parent_bound is not None:
            return best,parent_bound
        raise ArithmeticError(out.message)
    # Any nonnegative dual vector yields a safe exact upper bound.
    residual=list(obj)
    cost=F(k)
    for (plus,minus,b),value in zip(constraints,out.ineqlin.marginals):
        z=max(F(0),F(-float(value)).limit_denominator(10**6))
        cost+=z*b
        for c in plus:
            residual[c]-=z
        for c in minus:
            residual[c]+=z
    upper=min(n-1,floor(cost+sum(max(0,x) for x in residual)))
    names={(a,):a for a in s}
    fresh=max(s)+1
    grammar=[]
    for _ in range(k):
        ready=[(w,j) for w,j in rules if w not in names and
               w[:j] in names and w[j:] in names]
        if not ready:
            break
        w,j=max(ready,key=lambda r:(sum(out.x[a] for a in active[r[0]]),out.x[rules[r]],len(r[0])))
        grammar.append((names[w[:j]],names[w[j:]],fresh))
        names[w]=fresh
        fresh+=1
        t=parse(s,names)
        plan=recover(t,grammar)
        for _ in range(min(k-len(plan),len(t)-1)):
            a,b=t[:2]
            t=(fresh,)+t[2:]
            plan.append((a,b,fresh,t))
            fresh+=1
        if gain(s,plan)>gain(s,best):
            best=plan
        if gain(s,best)==upper:
            break
    if parent_bound is not None:
        upper=min(upper,parent_bound)
    if depth and gain(s,best)<upper:
        mass={w:sum(out.x[a] for a in ids) for w,ids in active.items() if w not in fixed}
        fractional=[w for w,t in mass.items() if 1e-8<t<1-1e-8]
        if fractional:
            w=min(fractional,key=lambda v:abs(mass[v]-.5))
            bounds=[]
            for bit in (False,True):
                plan,bound=_visit(s,k,depth-1,{**fixed,w:bit},upper)
                bounds.append(bound)
                if gain(s,plan)>gain(s,best):
                    best=plan
                if gain(s,best)>=upper:
                    return best,upper
            upper=min(upper,max(bounds))
    return best,upper
