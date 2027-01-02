"""Direct physical-copy and inequality checks. Bin Huang, OpenAI Codex assisted."""
from itertools import product
from fractions import Fraction as Q
from math import inf
from escape import oracle
from frontier import frontier


def fits(plan, k, r, temp, hops):
    paths, native, caps, heat, bridges = plan
    return (bridges <= hops and
            all(idle+slope*r <= temp for idle, slope in heat) and
            all(sum(path.count(x) for path in paths)*r <= c for x,c in caps.items()) and
            oracle([(p,) for p in paths], k, native))


def check():
    plans = [((('a','b'),('b','a')), {}, dict(a=5,b=6), [(0,1)], 1),
             ((('a',),), dict(a=1), dict(a=1), [(1,0)], 0),
             ((('b',),), {}, dict(b=3), [(0,2)], 1),
             ((('a','a'),), dict(a=1), dict(a=4), [(2,1)], 0)]
    menus = [[p for p, flag in zip(plans, mask) if flag]
             for mask in product([0,1], repeat=len(plans))]
    count = 0
    for a,b,t,h in product(menus, menus, (0,1,2,5), range(2)):
        points = list(frontier([a,b],t,h))
        for k in range(3):
            got = max((r for budget,r,_ in points if budget<=k), default=-1)
            for r in (Q(i,2) for i in range(8)):
                assert (got >= r) == all(any(fits(p,k,r,t,h) for p in m) for m in (a,b))
                count += 1
        for k,r,certs in points:
            for m,(j,word,slots) in zip((a,b),certs):
                assert fits(m[j],k,r,t,h)
                assert all(word.count(x)<=m[j][1].get(x,0)+k for x in word)
                assert len(slots)==len(m[j][0])
                for path,(_,indices) in zip(m[j][0],slots):
                    assert tuple(sorted(set(indices)))==indices
                    assert tuple(word[i] for i in indices)==path
    assert list(frontier([],0,0))==[(0,inf,())]
    assert list(frontier([[([],{}, {},[(0,0)],0)]],0,0))[0][1]==inf
    print(count, 'decisions matched')


if __name__ == '__main__':
    check()
