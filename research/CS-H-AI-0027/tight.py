"""Exact rank certificates for universal shared attention banks.
Bin Huang, assisted by OpenAI Codex.
"""
from math import isqrt
import numpy as np
from math import lcm
from sympy import Rational,Matrix

P=65521


def bank(n):
    """Deterministic positive integer masses. Query mass 1, baseline token mass 1."""
    if type(n)!=int or not 1<=n<=12:
        raise ValueError
    k=((1<<n)-1+n-1)//n
    index=np.arange(1,1+k*n,dtype=np.int64).reshape(k,n)
    return 1+(index**3+317*index**2+101*index)%4001


def features(n):
    weights=bank(n)
    bits=((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int64)
    D=1+n+bits@weights.T
    assert 0<D.min()<=D.max()<P
    inv=np.array([pow(int(x),-1,P) for x in D.flat],dtype=np.int64).reshape(D.shape)
    cols=(inv[:,:,None]*bits[:,None,:]).reshape(len(bits),-1)
    return np.column_stack((np.ones(len(bits),dtype=np.int64),cols))


def pivots(n):
    """Return columns of a full-rank minor and its determinant modulo P."""
    assert all(P%i for i in range(2,isqrt(P)+1))
    A=features(n)
    r=0
    det=1
    selected=[]
    for j in range(A.shape[1]):
        nonzero=np.flatnonzero(A[r:,j])
        if not len(nonzero):
            continue
        i=r+int(nonzero[0])
        if i!=r:
            A[[r,i]]=A[[i,r]]
            det=-det
        pivot=int(A[r,j])
        det=det*pivot%P
        selected.append(j)
        scale=(A[r+1:,j]*pow(pivot,-1,P))%P
        for start in range(r+1,len(A),64):
            v=scale[start-r-1:start-r-1+64]
            block=A[start:start+len(v),j:]
            block[:]=(block-v[:,None]*A[r,j:])%P
        r+=1
        if r==len(A):
            return selected,det
    raise ArithmeticError("rank certificate failed")


def realize(table):
    N=len(table)
    n=N.bit_length()-1
    weights=bank(n).tolist()
    cols,_=pivots(n)
    def row(x):
        bits=[x>>i&1 for i in range(n)]
        v=[1]
        for h in weights:
            den=n+1+sum(b*w for b,w in zip(bits,h))
            v.extend(Rational(b,den) for b in bits)
        return [v[j] for j in cols]
    A=Matrix([row(x) for x in range(N)])
    scale=[lcm(*(int(q.q) for q in r)) for r in A.tolist()]
    C=Matrix([[int(q*d) for q in r] for r,d in zip(A.tolist(),scale)])
    rhs=Matrix([(1-2*t)*d for t,d in zip(table,scale)])
    num,den=C.to_DM().solve_den(rhs.to_DM())
    w=num.to_Matrix()/int(den)
    coeff=dict(zip(cols,w))
    # Append the constant to every value of head zero, including its query.
    heads=[]
    for j,h in enumerate(weights):
        base=coeff[0] if j==0 else 0
        heads.append((base,[(1+s,base+coeff.get(1+n*j+i,0)/(Rational(1+s)))
                            for i,s in enumerate(h)]))
    return heads


def gap(x,heads):
    answer=0
    for base,row in heads:
        numerator=Rational(base)
        denominator=1
        for i,(mass,value) in enumerate(row):
            a,b=(mass,value) if x>>i&1 else (1,base)
            numerator+=a*b
            denominator+=a
        answer+=numerator/denominator
    return answer


if __name__=='__main__':
    residues=[2950,14192,55699,21905,54867,3806,35037,61439,17355,13918,64933,9870]
    for n,expected in enumerate(residues,1):
        cols,det=pivots(n)
        assert cols==list(range(1<<n)) and det==expected
        print(n,len(bank(n)),det,flush=True)
