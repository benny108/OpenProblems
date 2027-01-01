"""Bin Huang (@benny108), assisted by OpenAI Codex. Exact rational endpoints."""
from fractions import Fraction as F


class Continuous:
    """95% sequence for a stable marginal contrast. Call prepare before context."""
    def __init__(self):
        self.table = None
        self.info = self.total = self.rate = self.cost = F(0)
        self.scale = F(1)
        self.lo, self.hi = F(-1), F(1)

    def prepare(self, policy):
        if self.table is not None:
            raise RuntimeError("Observation pending")
        table = {j: tuple(map(F, row)) for j, row in policy.items()}
        if not table or not all(0 < q < 1 and 0 <= u <= 1 and 0 <= v <= 1
                                for q,u,v in table.values()):
            raise ValueError("Invalid policy")
        h = min(q*(1-q) for q,_,_ in table.values())
        self.info += h*h
        while self.scale**2 < self.info:
            self.scale *= 2
        self.increment = h*h/self.scale
        self.table = table

    def observe(self, context, treatment, outcome):
        if self.table is None:
            raise RuntimeError("Prepare policy first")
        q,u,v = self.table[context]
        a,y = F(treatment), F(outcome)
        if a not in (0,1) or not 0 <= y <= 1:
            raise ValueError("Invalid observation")
        r = self.increment
        s = r/(q*(1-q))
        z = s*(a-q)*(y-((1-q)*u+q*v))
        self.total += z
        self.rate += r
        self.cost += (abs(z)+r)**2
        slack = 4 + 2*self.cost
        self.lo = max(self.lo, (self.total-slack)/self.rate)
        self.hi = min(self.hi, (self.total+slack)/self.rate)
        self.table = None
        return None if self.lo > self.hi else (self.lo,self.hi)
