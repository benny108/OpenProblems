"""Exact one-layer truth-table interpolation. Bin Huang, assisted by OpenAI Codex."""
from sympy import Matrix,Rational,nextprime


def columns(n):
    m=1<<(n.bit_length()-1)
    for x in range(1<<n):
        i=0
        for j in range(m):
            if x>>j&1:
                i^=j
        yield x^(1<<i),i


def synthesize(table):
    N=len(table)
    if N<2 or N&(N-1) or any(t not in (0,1) for t in table):
        raise ValueError
    n=N.bit_length()-1
    p=int(nextprime(n))
    cols=list(columns(n))
    def entry(x,j):
        c,i=cols[j]
        return Rational(p*((x^c)>>i&1),p-1+bin(x^c).count('1'))
    A=Matrix([[entry(x,j) for j in range(N)] for x in range(N)])
    weights=A.LUsolve(Matrix([1-2*int(t) for t in table]))
    heads={}
    for (c,i),w in zip(cols,weights):
        heads.setdefault(c,[0]*n)[i]=p*w
    return p,heads


def gap(x,p,heads):
    n=len(next(iter(heads.values())))
    base=Rational(p-1,n+1)
    result=0
    for c,weights in heads.items():
        numerator=0
        denominator=base
        for j,w in enumerate(weights):
            bit=(x^c)>>j&1
            mass=base+bit
            value=w*bit/mass
            numerator+=mass*value
            denominator+=mass
        result+=numerator/denominator
    return result


if __name__=='__main__':
    count=0
    for n in range(1,6):
        N=1<<n
        for mask in (range(1<<N) if n<=3 else [0,1,2**N-1,0x69696969,0x39ab0537]):
            table=[mask>>x&1 for x in range(N)]
            p,heads=synthesize(table)
            assert len(heads)==N//(1<<(n.bit_length()-1))
            assert all(gap(x,p,heads)==1-2*t for x,t in enumerate(table))
            count+=1
    print(count)
