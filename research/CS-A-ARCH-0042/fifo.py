"""Finite mapped FIFO rules. Bin Huang (@benny108), assisted by OpenAI Codex."""
from joint import solve


def compile_game(program, start, initial, depth):
    """One rule per issue choice. Branches are adversarial after issue.
    program[control][issue] = (required head words by queue, branches).
    Branch = (next control, completed, emitted messages).
    Message = (receiver-visible context, identity, multicast queue tuple).
    A queue stores identities in arrival order. Reads precede writes.
    """
    root = (start, tuple(map(tuple,initial)))
    n = len(initial)
    if depth < 0 or any(len(q)>depth for q in root[1]):
        raise ValueError("initial capacity")
    states, game = [root], {root:{}}
    for s in states:
        ctrl, queues = s
        for action,(reads,branches) in program.get(ctrl,{}).items():
            if any(not 0<=i<n for i in reads):
                raise ValueError("read port")
            if any(queues[i][:len(word)]!=tuple(word) for i,word in reads.items()):
                continue
            residual = [q[len(reads.get(i,())):] for i,q in enumerate(queues)]
            peak = max(map(len,queues),default=0)
            outcomes, demands = [], []
            for target,done,messages in branches:
                after = residual.copy()
                for context,identity,ports in messages:
                    destinations = tuple(sorted(ports))
                    if not destinations or len(set(destinations)) != len(destinations):
                        raise ValueError("invalid multicast")
                    demands.append((context,identity,destinations))
                    for i in destinations:
                        if not 0<=i<n:
                            raise ValueError("write port")
                        after[i] += (identity,)
                        peak = max(peak,len(after[i]))
                outcomes.append(((target,tuple(after)),done))
            # A single overflowing outcome disables the entire issue choice.
            if not outcomes or peak>depth:
                continue
            game[s][action] = (outcomes,demands,peak)
            for successor,_ in outcomes:
                if successor not in game:
                    states.append(successor)
                    game[successor] = {}
    return game,root


def run(program, initial, tags, depth):
    game,root = compile_game(program,0,initial,depth)
    result = solve(game,root,tags,depth)
    return None if result is None else result[0]


def burst(n):
    # Producer cannot yield to the drain until n consecutive writes complete.
    p = {i:{'send':({},[(i+1,False,[(0,'x',(0,))])])} for i in range(n)}
    for i in range(n,2*n):
        p[i] = {'take':({0:['x']}, [((i+1)%(2*n),i+1==2*n,[])])}
    return p


def routes(n):
    # One issue may send any of n identities on a shared link.
    p = {0:{'dispatch':({},[(i+1,False,[(0,i,(i,))]) for i in range(n)])}}
    for i in range(n):
        p[i+1] = {'consume':({i:[i]},[(0,True,[])])}
    return p


if __name__ == '__main__':
    for n in range(1,9):
        for k in range(10):
            assert run(burst(n),[()],1,k) == (2*n if k>=n else None)
            assert run(routes(n),[()]*n,k,1) == (2 if k>=n else None)
    # Same two operands and sink. Issue together on independent lanes with
    # shared decoder context, or in two distinct visible time slots.
    p = {0:{'parallel':({},[(2,False,[(0,'x',(0,)),(0,'y',(1,))])]),
            'first':({},[(1,False,[(0,'x',(0,))])])},
         1:{'second':({},[(2,False,[(1,'y',(1,))])])},
         2:{'join':({0:['x'],1:['y']},[(0,True,[])])}}
    assert run(p,[(),()],1,1)==3 and run(p,[(),()],2,1)==2
    # FIFO head mismatch, multicast backpressure and adverse branch overflow.
    assert run({0:{0:({0:['b']},[(0,True,[])])}},[('a','b')],1,2) is None
    q = {0:{0:({},[(0,True,[]),(0,True,[(0,'x',(0,1))])])}}
    assert not compile_game(q,0,[(),('a',)],1)[0][(0,((),('a',)))]
    print('160 resource thresholds, 2 switching periods, 2 hazard checks passed')
