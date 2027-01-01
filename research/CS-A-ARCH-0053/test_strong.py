"""Exact arithmetic checks on the reduction. No GPU access."""
from strong import compile_instance, primes
from waves import cost
from math import isqrt


def verify(x):
    ps = x.heights[:-1]
    assert len(ps) == len(x.edges) == len(set(ps))
    assert x.heights[-1] == 3 and 3 not in ps
    assert all(p>3 and all(p%i for i in range(2,isqrt(p)+1)) for p in ps)
    W = x.width
    K = max(row[0] for row in x.rows)
    assert [r[0] for r in x.rows] == sorted((r[0] for r in x.rows),reverse=True)
    assert sum(l*m for l,m,_,_ in x.rows) == W*sum(x.heights)
    assert x.params == (K+2,(len(ps)+2)*(K+2),1,1)
    assert x.deadline == x.params[1]*sum(x.heights)+(len(ps)+1)*(K+2)+K+1
    def charges(role):
        pairs = [(i,l*m) for l,m,r,i in x.rows if r==role]
        assert len(dict(pairs))==len(pairs)
        return dict(pairs)
    elements, dummy, anchors = map(charges,('element','dummy','anchor'))
    assert set(elements) == {v for edge in x.edges for v in edge}
    assert set(dummy) == set(range(len(ps)))
    assert set(anchors) == set(range(len(ps)+1))
    assert min(anchors.values())>W
    U, s, v = max(ps), len(ps), len(elements)
    M = U**3*(2+12*s)
    assert all(length % 3 == 1 and length <= M for length in elements.values())
    assert W <= 3*v*M+1
    assert sum(row[1] for row in x.rows) <= v+s+(s+1)*W
    assert K <= v*M+U+3
    for j,edge in enumerate(x.edges):
        assert dummy[j] == sum(elements[v] for v in edge)
        assert anchors[j]+dummy[j] == ps[j]*W
    assert anchors[len(ps)]+sum(elements.values()) == 3*W
    for length, mult, role, tag in x.rows:
        assert length>0 and mult>0 and (role=='anchor' or mult==1)
        allowed = {h for h in x.heights if length % h == 0}
        if role == 'element':
            assert allowed == {ps[j] for j,e in enumerate(x.edges) if tag in e}
        if role == 'dummy':
            assert allowed == {3, ps[tag]}
        if role == 'anchor':
            assert length == x.heights[tag] and allowed == {x.heights[tag]}


def check():
    assert primes(0) == []
    assert primes(4) == [17, 19, 23, 29]
    for n in range(1, 33):
        ps = primes(n)
        assert len(ps) == n and ps == sorted(set(ps))
        assert 4*n < ps[0] and ps[-1] <= 128*(n+1)**2
        assert ps == [x for x in range(4*n+1, ps[-1]+1)
                      if all(x % d for d in range(2, x))]
    for a,t,groups in [([2]*3,6,[(0,1,2)]),([2]*6,6,[(0,1,2),(3,4,5)]),
                       ([4,5,6]*2,15,[(0,1,2),(3,4,5)]),
                       ([4,5,6]*2,15,[(0,4,5),(1,2,3)])]:
        x = compile_instance(a,t)
        verify(x)
        witness = x.witness(groups)
        assert x.decode(witness) == groups
        if len(a)==3:
            lengths = tuple(l for l,m,_,_ in x.rows for _ in range(m))
            splits = tuple(k for k,(_,m,_,_) in zip(witness,x.rows) for _ in range(m))
            assert cost(lengths,x.width,splits,x.params) == x.evaluate(witness)
            assert x.evaluate([1]*len(x.rows)) > x.deadline
    # No exact cover despite every index belonging to a candidate triple.
    a = [4]*4 + [5] + [6]*4
    x = compile_instance(a,15)
    verify(x)
    assert x.edges and all(4 in e for e in x.raw)
    # Missing occurrence sends the compiler to the fixed no instance.
    x = compile_instance([4,4,4,6,6,6],15)
    assert not x.edges and x.evaluate([1]) > x.deadline
    print('four witness round trips, two negative source cases and divisibility checks passed')


if __name__ == '__main__':
    check()
