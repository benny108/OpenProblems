"""Certified MaxSim top-k, Bin Huang (@benny108), assisted by OpenAI Codex."""
from fractions import Fraction as F
from heapq import heappush, heapreplace
from planar import document, query


def _read(rows, dim):
    rows = tuple(tuple(map(F, row)) for row in rows)
    if not rows or any(len(x) != dim or sum(v*v for v in x) > 1 for x in rows):
        raise ValueError("Expected nonempty token list in the common unit ball")
    return rows


def _blocks(rows, order):
    for i in range(0, len(order), 2):
        yield [(x[order[i]], x[order[i+1]] if i+1 < len(order) else F(0)) for x in rows]


def exact(u, v):
    return sum(max(sum(a*b for a,b in zip(x,y)) for y in v) for x in u)


class Index:
    """Ranks by descending exact score, breaking ties by ascending input position."""
    def __init__(self, corpus, dim, levels=5, orders=None):
        if type(dim) is not int or dim < 1 or type(levels) is not int or levels < 0:
            raise ValueError("Invalid dimension or depth")
        self.dim, self.levels = dim, levels
        self.docs = tuple(_read(doc,dim) for doc in corpus)
        if not self.docs:
            raise ValueError("Empty corpus")
        orders = [range(dim)] if orders is None else orders
        self.orders = tuple(tuple(order) for order in orders)
        if not self.orders or any(sorted(o)!=list(range(dim)) for o in self.orders):
            raise ValueError("Each order must permute all dimensions")
        self.postings = {}
        for j,doc in enumerate(self.docs):
            for p,order in enumerate(self.orders):
                for b,block in enumerate(_blocks(doc,order)):
                    for key,value in document(block,levels).items():
                        self.postings.setdefault((p,b,key),[]).append((j,value))

    def _bounds(self, u):
        best = None
        for p,order in enumerate(self.orders):
            scores = [F(0)]*len(self.docs)
            for b,block in enumerate(_blocks(u,order)):
                for key,value in query(block,F(len(u),2**self.levels)).items():
                    for j,weight in self.postings.get((p,b,key),()):
                        scores[j] += value*weight
            best = scores if best is None else list(map(min,best,scores))
        return best

    def topk(self, rows, k):
        if type(k) is not int or not 1 <= k <= len(self.docs):
            raise ValueError("Invalid k")
        u = _read(rows,self.dim)
        bounds = self._bounds(u)
        heap = []
        evaluated = 0
        for j in sorted(range(len(bounds)),key=lambda j:(-bounds[j],j)):
            if len(heap)==k and (bounds[j],-j) <= heap[0]:
                break
            item = (exact(u,self.docs[j]),-j)
            evaluated += 1
            if len(heap)<k:
                heappush(heap,item)
            elif item>heap[0]:
                heapreplace(heap,item)
        return [(-idx,score) for score,idx in sorted(heap,reverse=True)], evaluated
