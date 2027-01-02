# When can a calibrated cache router repeatedly evict a prefix?

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
Partial result for [OP](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-SYS-0042)
motivated by [Ling](https://arxiv.org/abs/2612.48021).

## Finite state, independent score errors

Use states containing placement, queue and hazard information. Supply one
row per state. Each feasible action has a deterministic successor and a
true score in time units, including eviction service, predicted reuse
savings and link contention. Mark a transition if it causes the eviction
event of interest. For a particular prefix include its identity in state
and only mark its repeated eviction. A terminal row may be empty.

A controller minimizes score plus independently selectable error in
[-d,d] per action per visit. The value below is the first radius at which
some error sequence and some resolution of ties allow infinitely many
marked transitions. This is a possibility threshold, not a statement
about almost-sure recurrence, load stability or arbitrary controller laws.

An edge with score c and row minimum m becomes possible at (c-m)/2.
Necessity follows by comparing errors. For sufficiency lower its score
by d and raise every other score by d. Fixed correlated errors may not
permit this construction. For strict tie preferences the boundary itself
may be excluded.

Let D(u,v) be the minimum over paths of the largest edge threshold, with
zero diagonal and infinite unreachable cost. For each marked edge u→v of
weight w compute max(D(start,u),w,D(v,u)). Take the least such value.
Indeed some marked edge occurs infinitely often on any violating path,
giving an entry path and a return path. Conversely concatenate these
paths with the edge and repeat the closed portion. Removing repeated
vertices from either connector cannot increase the bottleneck. Hence
a finite list of simple connectors suffices. With no reachable marked
cycle the answer is infinity.

churn.py computes D by allowing one additional internal vertex at each
Floyd-Warshall step, combining segments by maximum and alternatives by
minimum. Time O(states³ + actions), storage O(states² + actions). It
returns entry, marked edge and return edge IDs indexing list(graph(rows)).
Churn.lean proves the score gap, path and loop thresholds and minimum
over supplied candidates. Graph generation and reduction to simple
connectors are external. Run python3 check_churn.py to compare with
an independent reachability scan on 4,098 graphs, including marked
self-loops and ties. The joint TTFT/TPOT throughput region remains open.
