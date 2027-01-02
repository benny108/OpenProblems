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
self-loops and ties. The stationary service model is given below.

## Stationary throughput with a joint miss constraint

In a separate finite semi-Markov model specify the state at each decision
epoch and all feasible combinations of node assignment and block placement.
Include retention ages or sufficient hazard statistics, queue state and
link occupancy. A discrete survival law S gives wake probability
1-S(t+1)/S(t) conditional on surviving age t. If state truncation changes
this law the resulting region applies only to the truncated model.

Each action row supplies its next-state probabilities, strictly positive
mean holding time including eviction cost, expected requests completed and
expected number missing either deadline. Count a double miss once. Use
finite rational data and stationary operation, allowing mixtures of closed
classes. In particular, do not apply a disconnected optimum to a fixed
unreachable initial state. For offered-load interpretations count drops
as misses and require conservation of arrivals and departures. This is a
stationary service-rate region, not a recurrence test for infinite queues.

region.vertices enumerates basic feasible occupations per unit time. Set
incoming equal to outgoing at every state, normalize mean time to one,
and bound joint miss intensity by epsilon times request intensity. Their
projection on request intensity is the attainable interval. Compactness
follows from positive durations and finiteness. Extremes occur at vertices.
Region.realize proves the two directions of stationary policy recovery,
including a legal fallback at zero-mass states. Run python3 check_region.py
for 176 alternating-state optima and boundary tests. Enumeration is exponential.

## Shared link and a competitive obstruction

Use a fluid unit-capacity link. Both transfers are available at time zero.
Fetch work must finish by f, handoff by g≥f. Sending fetch first succeeds
exactly when fetch≤f and fetch+handoff≤g. Independent additive upper
errors d require headroom d and 2d respectively, assuming nonnegative
realized service. The deadlines here are link budgets after fixed compute
and eviction overhead. Map f to the first-token budget and g to the
absolute deadline for a subsequent decode token in a fixed playback
schedule with first token released at f. This makes the allowed gap g-f.

For each round let one of m previously prepared prefixes return after
a placement decision, with k hot slots, 1≤k≤m. No post-reveal migration
can bypass the link. Set f=2, g=3, handoff=2, fetch=1 on a hit and 2 on
a miss. Either request meets the first budget alone. Only a hit meets both.
Preparation occurs before measurement with enough time for the same
positive migration overhead for all policies. Clairvoyance gives success
one. For any distribution over placement choices the hit probabilities
sum to at most k, so some fixed next request has probability at most k/m.
Choosing the start of a cyclic k-slot window uniformly attains k/m on
each prefix. Thus no positive parameter-independent guaranteed fraction
of offline joint successes exists. Repeated independent uniform returns
also have expected success at most k/m. This comparison concerns joint
goodput and excludes a uniform tail guarantee when 1-epsilon exceeds k/m.
Prefix.worst and Prefix.uniform verify the counting arguments. Full.lean
collects the results. Physical trace generation remains external.
