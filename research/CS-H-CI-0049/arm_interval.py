"""Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex."""
from math import sqrt


def arm_interval(rows, target):
    """Pointwise 95% treated-minus-control interval for a prespecified stratum.

    Input triples are (stratum, treatment, outcome), binary treatment and
    outcome in [0,1]. Requires conditional Trial moments given strata and
    assignments. A causal interpretation requires identification within strata.
    """
    count, score = [0, 0], [0., 0.]
    for key, treatment, y in rows:
        if key != target:
            continue
        if treatment not in (0, 1) or not 0 <= y <= 1:
            raise ValueError("Expected binary treatment and outcome in [0,1]")
        j = int(treatment)
        count[j] += 1
        score[j] += 2*y - 1

    def bounds(j):
        n = count[j]
        margin = 1 + sqrt(40*n)
        return (score[j]-margin)/(1+n), (score[j]+margin)/(1+n)

    l0, u0 = bounds(0)
    l1, u1 = bounds(1)
    return max(-1., (l1-u0)/2), min(1., (u1-l0)/2)
