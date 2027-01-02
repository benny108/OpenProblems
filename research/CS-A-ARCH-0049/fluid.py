"""Continuous power-capped tile selection. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction as F
from itertools import combinations, product
from tiles import candidates


def ray(m,v,planes,cap):
    """Clock min(a-b*x-c*y), normalized work m,v, linear power bound."""
    m,v = F(m),F(v)
    u,w,p = map(F,cap)
    if min(m,v,u,w)<0 or max(m,v)==0 or p<=0 or not planes:
        raise ValueError
    limit = 1/max(m,v,(u*m+w*v)/p)
    lines = [(F(a),b*m+c*v) for a,b,c in planes]
    if any(a<=0 or a<=b*limit for a,b in lines):
        raise ValueError("nonpositive frequency on feasible ray")
    points = {limit}
    for a,b in lines:
        if b>0:
            points.add(a/(2*b))
    for (a,b),(c,d) in combinations(lines,2):
        if b!=d:
            points.add((a-c)/(b-d))
    def rate(t):
        return min(t*(a-b*t) for a,b in lines)
    throughput,t = max((rate(t),t) for t in points if 0<t<=limit)
    return 1/throughput,(t*m,t*v)


def menu(shape,s,cap1,cap2,bw1,rm,rv,planes,cap,fused):
    """Fused allows simultaneous workloads. Separate serializes the two phases."""
    M,N,K = shape
    for tile,_,traffic,_ in candidates(shape,s,cap1,cap2,bw1,rm,rv,(1,1,1),fused):
        m = s*M*N*K
        v = F(m*rm,tile[-1]*rv)
        if fused:
            compute = ray(m,v,planes,cap)[0]
        else:
            compute = ray(m,0,planes,cap)[0]+ray(0,v,planes,cap)[0]
        yield tile,max(compute,traffic*F(rm,bw1)),traffic


if __name__=='__main__':
    checks = 0
    for m,v,b,c,p in product(range(5),range(5),range(4),range(4),range(1,5)):
        if m==v==0:
            continue
        planes = [(6,b,1),(5,0,c),(4,1,1)]
        time,(x,y) = ray(m,v,planes,(1,2,p))
        t = x/m if m else y/v
        assert x==m*t and y==v*t and 0<t and max(x,y)<=1 and x+2*y<=p
        # Each active concave quadratic supplies a global tangent upper bound.
        slopes = [F(a)-2*t*(i*m+j*v) for a,i,j in planes
                  if t*(a-i*x-j*y)==1/time]
        assert max(slopes)>=0
        assert min(slopes)<=0 or max(x,y)==1 or x+2*y==p
        checks += 1
    print(checks,'tangent certificates passed')
    for fused in (True,False):
        rows = list(menu((8,8,8),2,128,256,64,16,4,[(6,2,1),(5,0,2)],(1,2,2),fused))
        print(fused,len(rows),min((max(c,b),tile) for tile,c,b in rows))
