"""Standalone exact checker. Bin Huang, assisted by OpenAI Codex."""
import json, gzip
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")


def levels(n, r):
    # For each support size, sort the complete list of symmetric subset scores.
    subsets = list(combinations(range(n), r))
    envelope = [Fraction(0)]*len(subsets)
    for k in range(1,n+1):
        scores = sorted((sum(i<k for i in s) for s in subsets), reverse=True)
        envelope = [max(a, Fraction(b,k)) for a,b in zip(envelope,scores)]
    assert len(envelope)==comb(n,r) and envelope[-1]==Fraction(r,n)
    for i,q in enumerate(envelope):
        if not i or q!=envelope[i-1]:
            yield q,i+1


def verify(n,r,q,target,cuts):
    rows = []
    for s in combinations(range(n),r):
        z = 0
        a = []
        for i in range(n):
            z += (q.denominator if i in s else 0)-q.numerator
            a.append(z)
        if max(a)>0:
            rows.append(a)
    full = (1<<len(rows))-1
    above,below,conflict=[],[],[]
    # Coordinate lookups for prefix dominance and pair certificates.
    tables=[]
    for col in zip(*rows):
        table={}
        for val in set(col):
            table[val] = (sum(1<<j for j,x in enumerate(col) if x>=val),
                          sum(1<<j for j,x in enumerate(col) if x<=val),
                          sum(1<<j for j,x in enumerate(col) if x<=-val))
        tables.append(table)
    for row in rows:
        a=b=c=full
        for val,table in zip(row,tables):
            ge,le,ban=table[val]
            a &= ge
            b &= le
            c &= ban
        above.append(a)
        below.append(b)
        conflict.append(c)
    def pop(a):
        return bin(a).count('1')
    rank=sorted(range(len(rows)),key=lambda i:-pop(above[i])*pop(below[i]))
    bounds=[pop(a)*pop(b) for a,b in zip(above,below)]
    stack=[(0,full)]
    nodes=0
    used=set()
    while stack:
        win,avail=stack.pop()
        nodes+=1
        assert not win&avail
        if pop(win|avail)<target:
            continue
        key=hex(win)
        if key in cuts:
            terms=cuts[key]
            used.add(key)
            assert terms
            for idx,mult in terms:
                assert type(idx) is int and 0<=idx<len(rows) and win&(1<<idx)
                assert type(mult) is int and mult>0
            for j in range(n):
                assert sum(mult*rows[idx][j] for idx,mult in terms)<=0
            continue
        assert pop(win)<target and avail
        high=-1
        for i in rank:
            if bounds[i]<high:
                break
            if not (avail>>i)&1:
                continue
            value=pop(avail&above[i])*pop(avail&below[i])
            if value>high or (value==high and i<pivot):
                high=value
                pivot=i
        assert high>0
        assert above[pivot]&~(win|avail)==0
        assert not conflict[pivot]&(win|above[pivot])
        stack.append((win,avail&~below[pivot]))
        stack.append((win|above[pivot],avail&~(above[pivot]|conflict[pivot])))
    assert used==set(cuts)
    return nodes


def run(limit, data):
    cases=nodes=count=0
    for n in range(1,limit+1):
        for r in range(1,n+1):
            for q,target in levels(n,r):
                if q==1:
                    continue
                if 2*r==n:
                    assert q==Fraction(1,2) and 2*(target-1)==comb(n,r)
                    continue
                key=f'{n}-{r}-{target}'
                cuts=data[key]
                nodes+=verify(n,r,q,target,cuts)
                cases+=1
                count+=len(cuts)
        print(n,cases,nodes,count,flush=True)
    assert len(data)==cases


if __name__=='__main__':
    data=json.loads(gzip.decompress(Path(__file__).with_name('cuts.json.gz').read_bytes()))
    run(14, data)
