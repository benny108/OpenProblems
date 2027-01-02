"""Generate and verify unary regime prefix circuits. Bin Huang, assisted by OpenAI Codex."""


def build(r, parallel):
    if r < 1:
        raise ValueError
    outputs = list(range(r))
    gates = []
    stride = 1
    while stride < r:
        old = outputs.copy() if parallel else outputs
        for i in range(stride,r):
            gates.append((old[i-stride],old[i]))
            outputs[i] = r+len(gates)-1
        if not parallel:
            break
        stride *= 2
    return gates,outputs


def certify(r, parallel):
    gates,outputs = build(r,parallel)
    # Each wire is the AND of a half-open contiguous interval.
    spans = [(i,i+1,0) for i in range(r)]
    for a,b in gates:
        lo,mid,x = spans[a]
        cut,hi,y = spans[b]
        assert mid==cut
        spans.append((lo,hi,1+max(x,y)))
    for i,o in enumerate(outputs):
        assert spans[o][:2]==(0,i+1)
    depth = max(spans[o][2] for o in outputs)
    k = (r-1).bit_length()
    assert (len(gates),depth)==((k*r-(1<<k)+1,k) if parallel else (r-1,r-1))
    return len(gates),depth


if __name__=='__main__':
    for width in range(4,1025):
        r = width-1
        serial = certify(r,False)
        parallel = certify(r,True)
        if width in (4,16,64,1024):
            print(width,serial,parallel)
    print('2042 circuits certified')
