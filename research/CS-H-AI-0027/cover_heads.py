"""Compile a closed cube cover into a universal attention bank.
Bin Huang, assisted by OpenAI Codex.
"""
from sympy import Rational,Matrix,nextprime


def compile_bank(n,cover):
    if type(n)!=int or n<1:
        raise ValueError
    C=sorted(set(cover))
    if any(type(c)!=int or not 0<=c<1<<(n-1) for c in C):
        raise ValueError
    owner={}
    for c in C:
        for j in range(n):
            z=c if j==0 else c^(1<<(j-1))
            owner.setdefault(z,c)
    if len(owner)!=1<<(n-1):
        raise ValueError("uncovered word")
    columns=[]
    for x in range(1<<n):
        c=owner[x>>1]
        center=2*c+((x&1)^int(c==x>>1))
        columns.append((center,(x^center).bit_length()-1))
    return int(nextprime(n+1)),columns


def fit(table,cover):
    N=len(table)
    if N<2 or N&(N-1) or any(v not in (0,1) for v in table):
        raise ValueError
    n=N.bit_length()-1
    p,columns=compile_bank(n,cover)
    # Divide the interpolation matrix by p and absorb scaling into values.
    A=Matrix([[Rational(((x^c)>>i)&1,p-1+bin(x^c).count("1"))
               for c,i in columns] for x in range(N)])
    w=A.inv(method='DM')*Matrix([1-2*int(v) for v in table])
    delta=Rational(n+1,p-1)
    heads={}
    for (c,i),v in zip(columns,w):
        heads.setdefault(c,[0]*n)[i]=delta*v/(1+delta)
    return delta,heads


def gap(x,delta,heads):
    total=0
    for c,row in heads.items():
        num=0
        den=1
        for j,v in enumerate(row):
            mismatch=(x^c)>>j&1
            den+=1+delta*mismatch
            num+=(1+delta)*mismatch*v
        total+=Rational(num,den)
    return total
