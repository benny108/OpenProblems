"""Exact synchronous Split-KV calibration. Bin Huang, assisted by OpenAI Codex."""
from fractions import Fraction


def calibrate(width, gamma0, probe):
    """probe(lengths, width, splits) returns exact total cost, not a measured float."""
    if type(width) is not int or width <= 0:
        raise ValueError("expected a positive integer width")

    def exact(value):
        if type(value) not in (int, Fraction) or value <= 0:
            raise ValueError("expected a positive rational")
        return Fraction(value)

    g = exact(gamma0)
    t1, t2, t3 = (exact(probe((length,), width, (count,)))
                  for length, count in ((1, 1), (2, 1), (2, 2)))
    w = 2 if width == 1 else 1
    return tuple(map(exact, (2*t1-t2, t2-t1, g, (t3-w*t1-g)/2)))
