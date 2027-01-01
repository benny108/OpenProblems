"""CS-A-ARCH-0047. Bin Huang, ORCID 0009-0003-6759-8393. Codex assisted.
Analytic output-stationary tile planner. Rates count bits, MACs and values per tick.
"""
from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class Layer:
    batch: int
    k: int
    n: int
    activation: int
    weight: int
    capacity: int
    sparse: bool = False

    def __post_init__(self):
        if min(self.batch,self.k,self.n,self.weight,self.capacity) <= 0 or self.activation <= self.weight:
            raise ValueError("require positive dimensions and capacity, activation > weight > 0")
        if self.sparse and self.k % 4:
            raise ValueError("2:4 groups must be complete")

    @property
    def group(self):
        return 4 if self.sparse else 1

    @property
    def payload(self):
        return 2*self.weight+3 if self.sparse else self.weight

    @property
    def live(self):
        return self.k*self.n//(2 if self.sparse else 1)

    def footprint(self, rows, cols):
        return self.activation*rows*(cols+self.group)+self.payload*cols

    def maxcols(self, rows):
        return min(self.n,(self.capacity-self.activation*rows*self.group)//
                   (self.activation*rows+self.payload))

    def work(self, rows, cols):
        if not (1 <= rows <= self.batch and 1 <= cols <= self.n and
                self.footprint(rows,cols) <= self.capacity):
            raise ValueError("infeasible tile")
        nr = (self.batch-1)//rows+1
        nc = (self.n-1)//cols+1
        hbm = (self.activation*self.batch*(self.n+self.k*nc)
               + self.payload*(self.k//self.group)*self.n*nr)
        mac = self.batch*self.live
        decode = self.live*nr
        return hbm, mac, decode

    def candidates(self):
        # Smallest row count in each ceil(batch/rows) class.
        i = 1
        while i <= self.batch:
            j = self.maxcols(i)
            if j < 1:
                break
            yield i,j
            q = (self.batch-1)//i
            if not q:
                break
            i = (self.batch-1)//q+1


def plan(layer, bandwidth, throughput, decoder):
    rates = tuple(map(Q,(bandwidth,throughput,decoder)))
    if min(rates) <= 0:
        raise ValueError("positive rates required")
    def evaluate(tile):
        work = layer.work(*tile)
        times = tuple(v/r for v,r in zip(work,rates))
        return max(times),work,tile,times
    return min(map(evaluate,layer.candidates()))
