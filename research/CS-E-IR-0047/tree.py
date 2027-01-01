"""Exact sparse MaxSim tree. Bin Huang (@benny108), assisted by OpenAI Codex."""
from heapq import heappush, heappop, heapreplace
from retrieval import Index, F, _read, _blocks, exact, query


class TreeIndex:
    def __init__(self, corpus, dim, levels=5, orders=None):
        base = Index(corpus, dim, levels, orders)
        self.docs, self.orders = base.docs, base.orders
        self.dim, self.levels = dim, levels
        self.nodes = {}
        self.first = {}
        self.size = 1 << (len(self.docs)-1).bit_length()
        for j in range(len(self.docs)):
            self.nodes[self.size+j] = {}
            self.first[self.size+j] = j
        for key, postings in base.postings.items():
            for j, weight in postings:
                self.nodes[self.size+j][key] = weight
        for i in range(self.size-1,0,-1):
            if 2*i not in self.nodes:
                continue
            self.first[i] = self.first[2*i]
            left = self.nodes[2*i]
            right = self.nodes.get(2*i+1)
            if right is None:
                self.nodes[i] = left
                continue
            # Absent coordinates have weight zero, even for signed postings.
            self.nodes[i] = {k: v for k in left.keys() | right.keys()
                             if (v := max(left.get(k,0),right.get(k,0)))}

    def topk(self, rows, k):
        if type(k) is not int or not 1 <= k <= len(self.docs):
            raise ValueError("Invalid k")
        u = _read(rows,self.dim)
        features = [{(p,b,key):v for b,block in enumerate(_blocks(u,order))
                     for key,v in query(block,F(len(u),2**self.levels)).items()}
                    for p,order in enumerate(self.orders)]
        pending, best = [], []
        stats = dict(bounds=0,leaf_bounds=0,exact=0)
        def visit(i):
            table = self.nodes[i]
            score = min(sum((v*table.get(c,0) for c,v in f.items()),F(0)) for f in features)
            stats['bounds'] += 1
            stats['leaf_bounds'] += int(i>=self.size)
            if len(best)<k or (score,-self.first[i])>best[0]:
                heappush(pending,(-score,self.first[i],i))
        visit(1)
        while pending:
            neg,j,i = heappop(pending)
            if len(best)==k and (-neg,-j)<=best[0]:
                break
            if i<self.size:
                visit(i*2)
                if i*2+1 in self.nodes:
                    visit(i*2+1)
                continue
            pair = (exact(u,self.docs[j]),-j)
            stats['exact'] += 1
            if len(best)<k:
                heappush(best,pair)
            elif pair>best[0]:
                heapreplace(best,pair)
        return [(-j,s) for s,j in sorted(best,reverse=True)],stats
