"""Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex."""
from math import sqrt


def point_interval(rows, target):
    """95% interval for one prespecified stratum, balanced randomized binary trial.

    Rows are (stratum, treatment, outcome). Require independent units and
    independent fair treatment assignment conditional on the fixed strata.
    Uses O(1) extra storage and one pass. No simultaneous coverage claim.
    """
    n = total = 0
    for stratum, treatment, outcome in rows:
        if stratum != target:
            continue
        if treatment not in (0, 1) or outcome not in (0, 1):
            raise ValueError("Expected binary treatment and outcome")
        n += 1
        total += 1 if treatment == outcome else -1
    margin = 1 + sqrt(20 * n)
    return max(-1., (total - margin)/(1+n)), min(1., (total + margin)/(1+n))
