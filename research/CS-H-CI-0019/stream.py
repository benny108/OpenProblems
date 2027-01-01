"""Bin Huang (@benny108). Assisted by OpenAI Codex. Exact rational reference."""
from fractions import Fraction as F


class Stream:
    """Supply predictable q, treated/control predictions and stake before observing a,y."""
    def __init__(self, bins=40, alpha=F(1,20)):
        if not isinstance(bins,int) or bins < 1 or not 0 < F(alpha) < 1:
            raise ValueError("Invalid grid or risk")
        self.cut = 2/F(alpha)
        self.grid = [F(2*i,bins)-1 for i in range(bins+1)]
        self.plus = [F(1)]*(bins+1)
        self.minus = self.plus.copy()
        self.lo, self.hi = self.grid[0], self.grid[-1]

    def update(self, q, u, v, a, y, stake=F(1,4)):
        q,u,v,a,y,s = map(F,(q,u,v,a,y,stake))
        if not (0 < q < 1 and a in (0,1) and 0 < s <= F(1,2)
                and all(0 <= z <= 1 for z in (u,v,y))):
            raise ValueError("Invalid stream input")
        residual = (a-q)*(y-((1-q)*u+q*v))
        for i,t in enumerate(self.grid):
            step = s*(residual-q*(1-q)*t)
            self.plus[i] *= 1+step
            self.minus[i] *= 1-step
            if self.plus[i] >= self.cut:
                if i == len(self.grid)-1:
                    self.lo = F(2)
                self.lo = max(t,self.lo)
            if self.minus[i] >= self.cut:
                if i == 0:
                    self.hi = F(-2)
                self.hi = min(t,self.hi)
        return None if self.lo > self.hi else (self.lo,self.hi)
