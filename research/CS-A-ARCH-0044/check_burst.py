from burst import trace,provision,Fraction
from itertools import product
from functools import cache

def oracle(rows,arcs):
    @cache
    def finish(t,i):
        # Independent recursive longest-path evaluation
        base=finish(t-1,i) if t else 0
        return rows[t][i]+max([base]+[finish(t-d,u)+L for u,v,d,L in arcs if i==v and t>=d])
    H=len(rows)
    ends=[[finish(t,i) for i in range(2)] for t in range(H)]
    peaks=[]
    for u,v,d,L in arcs:
        spans=[(finish(t,u),finish(t+d,v)-rows[t+d][v]) for t in range(H-d)]
        peaks.append(max(sum(a<=x<b for a,b in spans) for x in range(max(ends[-1])+1)))
    return ends,peaks

checked=0
for d,e,L in product((1,2,3),(1,2),(0,2)):
    arcs=[(0,1,d,L),(1,0,e,1)]
    cases=[]
    for flat in product((0,3),repeat=8):
        rows=[flat[i:i+2] for i in range(0,8,2)]
        starts,ends,peaks=trace(rows,arcs)
        assert (ends,peaks)==oracle(rows,arcs)
        cases.append((sum(flat)+1,rows,max(peaks)))
        checked+=1
    for q in (Fraction(0),Fraction(1,2),Fraction(9,10),Fraction(1)):
        n=provision([(w,x) for w,x,_ in cases],arcs,q)
        assert n==min(i for i in range(5) if sum(w for w,_,b in cases if b<=i)>=q*sum(w for w,_,_ in cases))
print(checked,'schedules and 48 provisioning decisions')
