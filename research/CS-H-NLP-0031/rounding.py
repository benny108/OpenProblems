"""Path matching with a label budget. Bin Huang, assisted by OpenAI Codex."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from scipy.optimize import linprog
from pairs import gain,merge


from dual_path import verify


def certificate(labels,h):
    if not labels:
        return [],[0]
    names=list(dict.fromkeys(labels))
    n=len(labels)
    idx={p:n+j for j,p in enumerate(names)}
    rows=[]
    rhs=[]
    def row(edges,p=None):
        r=[0]*(n+len(names))
        for i in edges:
            r[i]=1
        if p is not None:
            r[idx[p]]=-1
        rows.append(r)
        rhs.append(int(p is None))
    for i,p in enumerate(labels):
        row([i],p)
        if i:
            row([i-1,i],p if labels[i-1]==p else None)
    rows.append([0]*n+[1]*len(names))
    rhs.append(h)
    res=linprog([-1]*n+[0]*len(names),A_ub=rows,b_ub=rhs,bounds=(0,1))
    if not res.success:
        raise ArithmeticError(res.message)
    v=[F(float(x)).limit_denominator(10**6) for x in res.x]
    dual=[F(-float(t)).limit_denominator(10**6) for t in res.ineqlin.marginals]
    dual.insert(1,0)
    verify(labels,h,v,dual)
    return v,dual


def relax(labels,h):
    v,_=certificate(labels,h)
    n=len(labels)
    return v[:n],dict(zip(dict.fromkeys(labels),v[n:]))


def rounded(labels,h,x,y):
    # Conditional expected matching lower bound minus a truncation charge.
    mass={p:F(0) for p in y}
    for i,p in enumerate(labels):
        if y[p]:
            mass[p]+=x[i]/y[p]
    def score(z):
        q=[z[p]*x[i]/y[p] if y[p] else F(0) for i,p in enumerate(labels)]
        base=F(0)
        for i,p in enumerate(labels):
            a=q[i-1] if i and labels[i-1]!=p else 0
            b=q[i+1] if i+1<len(q) and labels[i+1]!=p else 0
            base+=q[i]*(1+(1-a)*(1-b))/2
        prob=[F(1)]
        weight=[F(0)]
        for p,t in z.items():
            prob.append(F(0))
            weight.append(F(0))
            for j in range(len(prob)-1,0,-1):
                weight[j]=(1-t)*weight[j]+t*(weight[j-1]+mass[p]*prob[j-1])
                prob[j]=(1-t)*prob[j]+t*prob[j-1]
            prob[0]*=1-t
            weight[0]*=1-t
        return base-sum(weight[j]*(j-h)/h for j in range(h+1,len(weight)))
    z=y.copy()
    # For equal left/right labels the product is convex in their probability.
    # Endpoint interpolation therefore still dominates the current score.
    initial=score(z)
    for p,t in y.items():
        if 0<t<1:
            z[p]=F(0)
            lo=score(z)
            z[p]=F(1)
            if score(z)<lo:
                z[p]=F(0)
    return {p for p in z if z[p]},initial


def match(labels,allowed,h):
    groups=defaultdict(list)
    last=-2
    for i,p in enumerate(labels):
        if p in allowed and i>last+1:
            groups[p].append(i)
            last=i
    return sorted(groups.items(),key=lambda t:-len(t[1]))[:h]


def select(labels,h,cutoff=4):
    names=list(dict.fromkeys(labels))
    if h>=len(names):
        return match(labels,names,h)
    if h<=cutoff:
        return max((match(labels,set(a),h) for a in combinations(names,h)),
                   key=lambda g:sum(len(v) for _,v in g))
    x,y=relax(labels,h)
    chosen,cert=rounded(labels,h,x,y)
    result=match(labels,chosen,h)
    value=sum(len(a) for _,a in result)
    if value<cert:
        raise ArithmeticError("rounding certificate failed")
    if 6144*value<3149*sum(x):
        if h>=64:
            raise ArithmeticError("large-budget guarantee failed")
        return select(labels,h,h)
    return result


def solve_path(rows,k,cutoff=4):
    s=tuple(rows)
    if type(k)!=int or k<0 or any(type(x)!=int or x<0 for x in s):
        raise ValueError
    labels=list(zip(s,s[1:]))
    k=min(k,len(labels))
    best=[]
    for h in range(min(k,len(set(labels)))+1):
        t=s
        pos=list(range(len(s)))
        c=max(s,default=0)+1
        plan=[]
        for p,occ in select(labels,h,cutoff):
            take=set(occ)
            t=merge(t,p,c,{j for j,i in enumerate(pos) if i in take})
            pos=[i for i in pos if i-1 not in take]
            plan.append((*p,c,t))
            c+=1
        for _ in range(min(k-len(plan),len(t)-1)):
            a,b=t[:2]
            t=(c,)+t[2:]
            plan.append((a,b,c,t))
            c+=1
        if gain(s,plan)>gain(s,best):
            best=plan
    return best
