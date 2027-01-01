"""Bin Huang (@benny108), assisted by OpenAI Codex. Finite-context marginal ATE."""
from fractions import Fraction as F
from stream import Stream


class Marginal:
    def __init__(self, bins=40, alpha=F(1,20)):
        self._stream = Stream(bins, alpha)
        self._policy = None

    def prepare(self, policy, stake=F(1,4)):
        """Before the context draw, freeze every context's (q,u,v) and base stake."""
        if self._policy is not None:
            raise RuntimeError("Finish pending observation first")
        table = {j: tuple(map(F, values)) for j, values in policy.items()}
        s = F(stake)
        if not table or not 0 < s <= F(1,2) or not all(
                0 < q < 1 and 0 <= u <= 1 and 0 <= v <= 1 for q,u,v in table.values()):
            raise ValueError("Invalid policy or stake")
        self._rate = s * min(q*(1-q) for q,_,_ in table.values())
        self._policy = table

    def observe(self, context, treatment, outcome):
        if self._policy is None:
            raise RuntimeError("Call prepare before drawing context")
        q,u,v = self._policy[context]
        interval = self._stream.update(q,u,v,treatment,outcome,self._rate/(q*(1-q)))
        self._policy = None
        return interval
