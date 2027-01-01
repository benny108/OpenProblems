"""Periodic shell compiler. Bin Huang, assisted by OpenAI Codex."""
from itertools import combinations
from sympy import Matrix,Rational,nextprime
from cover_heads import compile_bank
from walsh import transform


def minimum_cover(bits):
    # Translating a center to zero preserves coverage.
    total=1<<bits
    balls=[sum(1<<(x^i) for i in [0]+[1<<j for j in range(bits)])
           for x in range(total)]
    for size in range((total+bits)//(bits+1),total+1):
        for rest in combinations(range(1,total),size-1):
            covered=balls[0]
            for i in rest:
                covered|=balls[i]
            if covered==(1<<total)-1:
                return (0,)+rest
    raise ArithmeticError


def layout(n,m=None):
    if type(n)!=int or n<1:
        raise ValueError
    if m is None:
        limit=max(4,(n.bit_length()-1).bit_length())
        choices=[1<<r for r in range(n.bit_length()) if n//(1<<r)<=limit]
        def score(step):
            groups=n//step
            block=step*(1<<groups)
            return (2*len(minimum_cover(groups-1))*((1<<n)//block),block)
        m=min(choices,key=score)
    if type(m)!=int or not 1<=m<=n or m&(m-1):
        raise ValueError
    d=n//m
    C=minimum_cover(d-1)
    _,owners=compile_bank(d,C)
    # Quotient coordinates: block parity vector and XOR of within-block indices.
    def section(y,j):
        x=sum(1<<(g*m) for g in range(d) if y>>g&1)
        while j:
            bit=j&-j
            x^=1^(1<<bit)
            j-=bit
        return x
    kernel=[0]
    for i in range(n):
        g,j=divmod(i,m)
        if g<d and (j==0 or (g==0 and j&(j-1)==0)):
            continue
        v=(1<<i)^(section(1<<g,j) if g<d else 0)
        kernel+=[x^v for x in kernel]
    rows=[]
    cols=[]
    for y,(_,g) in enumerate(owners):
        for j in range(m):
            x=section(y,j)
            i=g*m+j
            rows.append(x)
            cols.append((x^(1<<i),i))
    return kernel,rows,cols


def periodic(table,m=None,*,dyadic=True):
    N=len(table)
    if N<2 or N&(N-1) or any(t not in (0,1) for t in table):
        raise ValueError
    n=N.bit_length()-1
    H,rows,cols=layout(n,m)
    L=len(H)
    Q=len(rows)
    p=int(nextprime(n+1))
    delta=Rational(n+1,p-1)
    targets=[transform([1-2*int(table[x^h]) for h in H]) for x in rows]
    K=[]
    for x in rows:
        row=[]
        for c,i in cols:
            masks=[x^c^h for h in H]
            row.append(transform([Rational((z>>i)&1,p-1+bin(z).count('1')) for z in masks]))
        K.append(row)
    coeff=[[] for _ in cols]
    for r in range(L):
        A=Matrix(Q,Q,lambda i,j:K[i][j][r])
        sol=A.LUsolve(Matrix([t[r] for t in targets]))
        for j,v in enumerate(sol):
            a=v*delta/(1+delta)
            coeff[j].append(int((N*a+Rational(1,2))//1) if dyadic else a)
    heads={}
    for (c,i),freq in zip(cols,coeff):
        for h,v in zip(H,transform(freq)):
            heads.setdefault(c^h,[0]*n)[i]=Rational(v,L*N if dyadic else L)
    return delta,heads
