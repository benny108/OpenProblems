"""Forced offline caching with multiscale circulation bounds.
Bin Huang (@benny108), assisted by OpenAI Codex.
"""
from collections import Counter
from fractions import Fraction
from math import lcm
import networkx as nx
from eviction import cover


def relax(jobs,free,unit):
    """Round sizes and remaining capacities down together. Return an upper
    bound on savings, a feasible subset and suggested branching priorities."""
    graph=nx.MultiDiGraph()
    for i,b in enumerate(free):
        graph.add_edge(i,i+1,key=-1,capacity=b//unit,weight=0)
    scale=lcm(*(s//unit for _,_,s,_ in jobs if s>=unit))
    for j,(a,b,s,c) in enumerate(jobs):
        z=s//unit
        if z:
            graph.add_edge(b,a,key=j,capacity=z,weight=-c*(scale//z))
    cost,flow=nx.network_simplex(graph)
    bound=Fraction(-cost,scale)
    used=[]
    priority=[]
    for j,(a,b,s,c) in enumerate(jobs):
        z=s//unit
        if not z:
            bound+=c
            amount=0
        else:
            amount=flow[b][a][j]
        if z and amount==z:
            used.append(j)
        priority.append((int(0<amount<z),int(s%unit!=0),c))
    left=free.copy()
    keep=[]
    for j in sorted(used,key=lambda j:jobs[j][2]%unit!=0):
        a,b,s,c=jobs[j]
        if min(left[a:b])>=s:
            keep.append(j)
            for t in range(a,b):
                left[t]-=s
    return int(bound),keep,priority


def schedule(pages,requests,K,depth=0,*,single=False,hybrid=False,width=None):
    """Return (paid, lower_bound, trace, nodes). depth=None exhausts exceptions."""
    if type(K)!=int or K<=0 or (depth is not None and (type(depth)!=int or depth<0)):
        raise ValueError
    if any(type(s)!=int or not 1<=s<=K or type(c)!=int or c<0 for s,c in pages):
        raise ValueError
    if any(type(i)!=int or not 0<=i<len(pages) for i in requests):
        raise ValueError
    if single and depth!=0:
        raise ValueError("single-scale comparison uses depth zero")
    free=[K-pages[i][0] for i in requests]
    last={}
    jobs=[]
    mandatory=[]
    base=sum(pages[i][1] for i in requests)
    for t,i in enumerate(requests):
        s,c=pages[i]
        if i in last:
            a=last[i]+1
            if a==t:
                mandatory.append((a,t,s,c))
            elif c and min(free[a:t])>=s:
                jobs.append((a,t,s,c))
        last[i]=t
    common=Counter(j[2] for j in jobs).most_common(1)
    modal=common[0][0] if common else 1
    nodes=0

    def visit(todo,rem,d):
        nonlocal nodes
        nodes+=1
        todo=[j for j in todo if min(rem[j[0]:j[1]])>=j[2]]
        if not todo:
            return 0,0,[]
        best=0
        plan=[]
        upper=sum(j[3] for j in todo)
        for unit in [1] if single else dict.fromkeys([modal,1]+[j[2] for j in todo]):
            u,chosen,rank=relax(todo,rem,unit)
            if unit==modal:
                priorities=rank
            upper=min(upper,u)
            value=sum(todo[j][3] for j in chosen)
            if value>best:
                best=value
                plan=[todo[j] for j in chosen]
            if best==upper:
                return best,upper,plan
        if hybrid:
            kept,lb,_,_=cover(todo,rem)
            upper=min(upper,sum(j[3] for j in todo)-lb)
            value=sum(j[3] for j in kept)
            if value>best:
                best,plan=value,kept
            if best==upper:
                return best,upper,plan
        if width is not None:
            from frontier import frontier
            v,u,kept=frontier(todo,rem,width)
            upper=min(upper,u)
            if v>best:
                best,plan=v,kept
            if best==upper:
                return best,upper,plan
        if d==0:
            return best,upper,plan
        idx=max((j for j,x in enumerate(todo) if x[2]!=modal),key=priorities.__getitem__)
        job=todo[idx]
        a,b,s,c=job
        rest=todo[:idx]+todo[idx+1:]
        child=None if d is None else d-1
        reduced=rem.copy()
        for t in range(a,b):
            reduced[t]-=s
        l,u,p=visit(rest,reduced,child)
        if l+c>best:
            best,plan=l+c,p+[job]
        if best==upper:
            return best,upper,plan
        l2,u2,p2=visit(rest,rem,child)
        if l2>best:
            best,plan=l2,p2
        return best,min(upper,max(c+u,u2)),plan

    saved,upper,chosen=visit(jobs,free,depth)
    fixed=sum(j[3] for j in mandatory)
    trace=[{i} for i in requests]
    for a,b,_,_ in chosen:
        for t in range(a,b):
            trace[t].add(requests[b])
    return base-fixed-saved,base-fixed-upper,trace,nodes
