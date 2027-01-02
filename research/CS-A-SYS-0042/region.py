"""Small rational occupation-measure solver. Bin Huang, OpenAI Codex assisted."""
from fractions import Fraction as Q
from itertools import combinations


def basic(rows, size):
    # Remove redundant constraints before enumerating independent columns.
    pivot = 0
    for j in range(size):
        i = next((k for k in range(pivot,len(rows)) if rows[k][j]),None)
        if i is None:
            continue
        rows[pivot],rows[i] = rows[i],rows[pivot]
        p = rows[pivot]
        rows[pivot] = [x/p[j] for x in p]
        for k,r in enumerate(rows):
            if k!=pivot:
                rows[k] = [x-r[j]*y for x,y in zip(r,rows[pivot])]
        pivot += 1
    if any(r[-1] for r in rows[pivot:]):
        return None
    return rows[:pivot]


def vertices(model, eps):
    """model[s] lists (transition probabilities, time, requests, joint misses).
    Return (rate, occupation, randomized policy) for every feasible basis.
    """
    eps = Q(str(eps))
    n = len(model)
    if not n or not 0<=eps<=1 or not all(model):
        raise ValueError
    cols,weights = [],[]
    for s,actions in enumerate(model):
        for p,t,r,m in actions:
            p = [Q(str(x)) for x in p]
            t,r,m = map(lambda x:Q(str(x)),(t,r,m))
            if len(p)!=n or min(p)<0 or sum(p)!=1 or t<=0 or not 0<=m<=r:
                raise ValueError
            cols.append([int(s==i)-x for i,x in enumerate(p)]+[t,m-eps*r])
            weights.append(r)
    cols.append([Q(0)]*(n+1)+[Q(1)])
    size = len(cols)
    rhs = [Q(0)]*n+[Q(1),Q(0)]
    rows = basic([list(row)+[b] for row,b in zip(zip(*cols),rhs)], size)
    if rows is None:
        return
    k = len(rows)
    for basis in combinations(range(size),k):
        ans = basic([[row[i] for i in basis]+[row[-1]] for row in rows],k)
        if not ans or len(ans)!=k or any(row[-1]<0 for row in ans):
            continue
        x = [Q(0)]*size
        for i,row in zip(basis,ans):
            x[i] = row[-1]
        assert all(sum(a*b for a,b in zip(x,row))==target for row,target in zip(zip(*cols),rhs))
        policy = []
        offset = 0
        for actions in model:
            values = x[offset:offset+len(actions)]
            total = sum(values)
            policy.append(tuple(v/total for v in values) if total else
                          (Q(1),)+(Q(0),)*(len(values)-1))
            offset += len(actions)
        yield sum(a*b for a,b in zip(weights,x)),tuple(x[:-1]),tuple(policy)


def joint(outcomes, first, token):
    """Each outcome is (probability, TTFT, TPOT) for one request."""
    outcomes = [(Q(str(p)),a,b) for p,a,b in outcomes]
    if sum(p for p,a,b in outcomes)!=1 or any(p<0 for p,a,b in outcomes):
        raise ValueError
    return sum(p for p,a,b in outcomes if a>first or b>token)
