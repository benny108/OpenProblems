"""Unary 3-PARTITION to sorted synchronous waves. Bin Huang, assisted by OpenAI Codex.

The compiler returns run-length encoded lengths. Expanding the anchor rows is
polynomial in the source size but intentionally avoided here.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from math import isqrt, prod


def triples(items, target):
    """Label repeated occurrences separately. Return a bounded-degree cover."""
    if not items or len(items) % 3 or type(target) is not int or target <= 0:
        raise ValueError("expected positive target and 3m items")
    if (any(type(x) is not int or not target < 4*x or not 2*x < target for x in items)
            or sum(items) != target*(len(items)//3)):
        raise ValueError("invalid 3-PARTITION promise")
    raw = [t for t in combinations(range(len(items)), 3)
           if sum(items[i] for i in t) == target]
    occurrences = [[] for _ in items]
    edges = []
    for t in raw:
        row = []
        for i in t:
            row.append((i, len(occurrences[i])))
            occurrences[i].append(row[-1])
        edges.append(tuple(row))
    for i, clones in enumerate(occurrences):
        if not clones:
            return raw, []
        for j, (left, right) in enumerate(zip(clones, clones[1:])):
            pair = ((i, j, 0), (i, j, 1))
            edges.extend([(left, *pair), (right, *pair)])
    return raw, edges


def primes(m):
    result = []
    if type(m) is not int or m < 0:
        raise ValueError("expected a nonnegative label count")
    if not m:
        return result
    for p in range(4*m+1, 128*(m+1)**2+1):
        if all(p % d for d in range(2, isqrt(p)+1)):
            result.append(p)
            if len(result) == m:
                return result
    raise ArithmeticError("prime supply bound exhausted")


def labels(edges, ps):
    incident = defaultdict(list)
    for j, edge in enumerate(edges):
        for v in edge:
            incident[v].append(j)
    # For (j,i), check D_j mod p_i at the last element of E_j outside E_i.
    rank = {v:r for r,v in enumerate(incident)}
    closing = defaultdict(list)
    for j, edge in enumerate(edges):
        for i, p in enumerate(ps):
            if i != j:
                last = max((v for v in edge if i not in incident[v]), key=rank.get)
                closing[last].append((j,p))
    weights = {}
    for v, js in incident.items():
        assert 1 <= len(js) <= 3
        factor = prod(ps[j] for j in js)
        start = pow(factor, -1, 3)
        tests = [(p, sum(weights.get(u,0) for u in edges[j])) for j,p in closing[v]]
        for t in range(4*len(ps)+1):
            value = factor * (start+3*t)
            if any(value % p == 0 for i, p in enumerate(ps) if i not in js):
                continue
            if any((value+old) % p == 0 for p, old in tests):
                continue
            weights[v] = value
            break
        else:
            raise AssertionError("residue bound violated")
    return weights


@dataclass
class Instance:
    raw: list
    edges: list
    heights: list
    width: int
    # (tile length, multiplicity, role, label), descending length
    rows: list
    params: tuple
    deadline: int

    def evaluate(self, splits):
        """One common split per row. Any feasible plan must agree within anchors."""
        if len(splits) != len(self.rows):
            raise ValueError("wrong number of rows")
        bins = Counter()
        for (length, mult, _, _), k in zip(self.rows, splits):
            if type(k) is not int or not 1 <= k <= length:
                raise ValueError("illegal split")
            bins[(length+k-1)//k] += k*mult
        a, b, g, d = self.params
        blocks = time = 0
        for h in sorted(bins, reverse=True):
            end = blocks+bins[h]
            time += ((end+self.width-1)//self.width -
                     (blocks+self.width-1)//self.width)*(a+b*h)
            blocks = end
        return time + (g+d*max(splits) if max(splits)>1 else 0)

    def witness(self, selected):
        """Convert a partition of original indices to a feasible compressed plan."""
        chosen = {self.raw.index(tuple(sorted(t))) for t in selected}
        if not self.edges or sorted(i for j in chosen for i in self.raw[j]) != list(
                range(3*len(chosen))) or len(chosen)*3 != len({i for t in self.raw for i in t}):
            raise ValueError("not a partition")
        owner = {v:j for j in chosen for v in self.edges[j]}
        for j in range(len(self.raw), len(self.edges), 2):
            left, right = self.edges[j][0], self.edges[j+1][0]
            use = j if left not in owner else j+1
            chosen.add(use)
            for u in self.edges[use]:
                if u in owner:
                    raise ValueError("overlap")
                owner[u] = use
        def split(row):
            length, _, role, label = row
            if role == 'anchor':
                return 1
            if role == 'element':
                return length//self.heights[owner[label]]
            return length//(3 if label in chosen else self.heights[label])
        plan = [split(row) for row in self.rows]
        assert self.evaluate(plan) <= self.deadline
        return plan

    def decode(self, splits):
        if self.evaluate(splits) > self.deadline or not self.edges:
            raise ValueError("infeasible")
        chosen = {j for (l, _, role, j), k in zip(self.rows, splits)
                  if role == 'dummy' and l == 3*k}
        if Counter(v for j in chosen for v in self.edges[j]) != Counter(
                {v:1 for e in self.edges for v in e}):
            raise AssertionError("invalid cover")
        return [t for j,t in enumerate(self.raw) if j in chosen]


def compile_instance(items, target):
    raw, edges = triples(items, target)
    if not edges:
        return Instance(raw, [], [], 1, [(1,1,'anchor',0)], (1,1,1,1), 1)
    m = len(edges)
    ps = primes(m)
    w = labels(edges, ps)
    dummy = [sum(w[v] for v in e) for e in edges]
    assert sum(w.values()) % 3 == 0
    slots = [d//p for d,p in zip(dummy, ps)] + [sum(w.values())//3]
    W = 3*max(slots)+1
    H = sum(ps)+3
    rows = [(v,1,'element',i) for i,v in w.items()]
    rows += [(d,1,'dummy',j) for j,d in enumerate(dummy)]
    rows += [(p,W-s,'anchor',j) for j,(p,s) in enumerate(zip(ps+[3], slots))]
    rows.sort(key=lambda row:-row[0])
    assert sum(l*n for l,n,_,_ in rows) == W*H
    K = rows[0][0]
    a = K+2
    b = (m+2)*a
    return Instance(raw, edges, ps+[3], W, rows, (a,b,1,1), b*H+(m+1)*a+K+1)
