"""Joint receiver synthesis. Bin Huang (@benny108), assisted by OpenAI Codex."""
from itertools import product
from switch import optimum


def color(needs, tags):
    """Triples (visible context, message identity, required operation)."""
    domains = {}
    for c,i,d in needs:
        if c in domains.setdefault(i,{}) and domains[i][c] != d:
            return None
        domains[i][c] = d
    names = sorted(domains, key=lambda i: -len(domains[i]))
    table, code = {}, {}

    def assign(k, used):
        if k == len(names):
            return True
        i = names[k]
        for t in range(min(tags, used+1)):
            if any(table.get((c,t),d) != d for c,d in domains[i].items()):
                continue
            new = {(c,t):d for c,d in domains[i].items() if (c,t) not in table}
            table.update(new)
            code[i] = t
            if assign(k+1,max(used,t+1)):
                return True
            for key in new:
                del table[key]
            del code[i]
        return False
    return (code,table) if assign(0,0) else None


def solve(model, start, tags, depth):
    """Each action gives (outcomes, needs, peak occupancy) over all its outcomes.
    State includes queue contents. Actions must already preserve FIFO order.
    Unknown successors lose. Only reachable actions constrain decoding.
    """
    best = None
    choices = [[a for a,(out,_,peak) in actions.items() if out and peak <= depth]
               or [None] for actions in model.values()]
    for selected in product(*choices):
        policy = dict(zip(model,selected))
        queue, seen, constraints, game = [start], {start}, [], {}
        for u in queue:
            if u not in model or policy[u] not in model[u]:
                break
            action = policy[u]
            out, needs, peak = model[u][action]
            if not out or peak > depth:
                break
            game[u] = {action:out}
            constraints.extend(needs)
            for v,_ in out:
                if v not in seen:
                    queue.append(v)
                    seen.add(v)
        else:
            allocation = color(constraints,tags)
            if allocation is None:
                continue
            result = optimum(game,start)
            if result and (best is None or result[0]<best[0]):
                best = (*result,*allocation)
    return best


if __name__ == '__main__':
    # A fast switch may require more tags or a deeper operand FIFO.
    wait = ([(1,False)],[(0,0,0)],1)
    finish = ([(0,True)],[(1,1,1)],1)
    quick = ([(0,True)],[(0,0,0),(0,1,1)],1)
    buffered = ([(0,True)],[(0,0,0),(1,1,1)],2)
    model = {0:{'wait':wait,'quick':quick,'buffered':buffered},1:{'finish':finish}}
    assert solve(model,0,1,1)[0] == 2
    assert solve(model,0,2,1)[0] == solve(model,0,1,2)[0] == 1
    assert solve(model,0,0,2) is None and solve(model,0,2,0) is None
    # Compare against exhaustive static decoder assignments for all four-node graphs.
    from itertools import combinations
    pairs = list(combinations(range(4),2))
    for mask in range(64):
        edges = [e for k,e in enumerate(pairs) if mask >> k & 1]
        demands = [(e,i,i) for e in edges for i in e]+[(i,i,i) for i in range(4)]
        for t in range(5):
            witness = color(demands,t)
            assert bool(witness) == any(all(a[i]!=a[j] for i,j in edges)
                                        for a in product(range(t),repeat=4))
            if witness:
                code, table = witness
                assert all(table[c,code[i]] == d for c,i,d in demands)
    print("320 coloring checks and 5 joint cases passed")
