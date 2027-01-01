"""Blockwise shell interpolation. Bin Huang, assisted by OpenAI Codex."""
from sympy import Matrix,Rational,nextprime


def transform(row):
    a=list(row)
    h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h):
                a[j],a[j+h]=a[j]+a[j+h],a[j]-a[j+h]
        h*=2
    return a


def centers(n,m):
    # Independent coordinates exclude indices 1,2,4,...,m/2.
    result=[0]
    for j in range(n):
        if 0<j<m and j&(j-1)==0:
            continue
        move=(1<<j)
        if j<m:
            r=j
            while r:
                bit=r&-r
                move^=1<<bit
                r-=bit
        result+= [c^move for c in result]
    return result


def fast(table,*,dyadic=False):
    """dyadic=True returns mismatch values directly, not numerator weights."""
    N=len(table)
    if N<2 or N&(N-1) or any(t not in (0,1) for t in table):
        raise ValueError
    n=N.bit_length()-1
    p=int(nextprime(n))
    m=1<<(n.bit_length()-1)
    C=centers(n,m)
    L=len(C)
    targets=[]
    kernel=[]
    for i in range(m):
        masks=[c^(1<<i) for c in C]
        targets.append(transform([1-2*int(table[x]) for x in masks]))
        scale=[Rational(p,p-1+bin(x).count('1')) for x in masks]
        kernel.append([transform([v if x>>j&1 else 0 for x,v in zip(masks,scale)])
                       for j in range(m)])
    unit=Rational(p-1,n+1)+1
    w=[[] for _ in range(m)]
    for r in range(L):
        A=Matrix(m,m,lambda i,j:kernel[i][j][r])
        solution=A.LUsolve(Matrix([t[r] for t in targets]))
        for j,v in enumerate(solution):
            if dyadic:
                # Nearest integer, ties to positive infinity.
                v=int((L*p*v/unit+Rational(1,2))//1)
            w[j].append(v)
    heads={c:[0]*n for c in C}
    for j,row in enumerate(w):
        for c,v in zip(C,transform(row)):
            heads[c][j]=Rational(v,L*L) if dyadic else Rational(p,L)*v
    return p,heads
