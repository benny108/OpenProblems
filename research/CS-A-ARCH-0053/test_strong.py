"""Exact arithmetic checks on the reduction. No GPU access."""
from strong import compile_instance
from waves import cost


def verify(x):
    ps = x.heights[:-1]
    for length, _, role, tag in x.rows:
        allowed = {h for h in x.heights if length % h == 0}
        if role == 'element':
            assert allowed == {ps[j] for j,e in enumerate(x.edges) if tag in e}
        if role == 'dummy':
            assert allowed == {3, ps[tag]}
        if role == 'anchor':
            assert allowed == {x.heights[tag]}


def check():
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
