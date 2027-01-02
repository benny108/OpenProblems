"""Independent static-table and countdown enumeration. Bin Huang, assisted by OpenAI Codex."""
from itertools import product
from joint import solve
from switch import oracle


def reference(model, tags, depth):
    # Two active identities, two dispatch results and one visible context.
    best = None
    for code in product(range(tags),repeat=2):
        for table in product(range(2),repeat=tags):
            g = {s:{a:out for a,(out,needs,peak) in actions.items()
                    if peak<=depth and all(table[code[i]]==d for _,i,d in needs)}
                 for s,actions in model.items()}
            for h in range(1,len(g)+1):
                if (0,h) in oracle(g,h):
                    best = h if best is None else min(best,h)
                    break
    return best


if __name__ == '__main__':
    count = 0
    for x,y,z,w in product(range(8),repeat=4):
        model = {0:{},1:{}}
        for k,m in enumerate((x,y,z,w)):
            s,a = divmod(k,2)
            out = [(1-s,bool(m&1))]
            if m&2:
                out.append((s,True))
            model[s][a] = out,[(0,a,s)],1+(m>>2)
        for t,b in product((1,2),repeat=2):
            r = solve(model,0,t,b)
            assert (r[0] if r else None)==reference(model,t,b), (model,t,b)
            count += 1
    print(count, 'joint optima matched')
