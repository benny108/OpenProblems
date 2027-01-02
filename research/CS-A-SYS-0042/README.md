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

## Unbounded shared-link backlog certificate

This supplement removes the queue cap on one serialized link. At arrival
epochs use W' = max(0,W+X) with W initially zero. A finite mode can encode
the current placement, hazard class and hardware condition. Each action
specifies a finite conditional law of (next mode, integer net work X),
including both fetch and handoff traffic minus interarrival service.
The guarantee only needs a common moment bound for the conditional rows.
For unbounded negative X a conservative option is to cap the service
credit, provided the conditional mode law is preserved.

For rational r>1 let K[s,t] sum p r^X for transitions to t from s.
The solver seeks positive h by solving (I-K)h=1 and checks K h ≤ α h
for α<1. For each row also bound the sum of p h[t] max(0,1-r^X) by b.
Writing z=r^W, reflection increases z r^X by at most max(0,1-r^X).
Consequently the expected value of h[mode] r^W at the next epoch is at
most α times its present expectation plus b. It stays bounded by
M=max(max h,b/(1-α)) from any initial mode. Backlog.step, invariant and
joint in Drift.lean check these algebraic steps for finite sums.

For a joint deadline that is guaranteed when W≤s, either miss implies
W≥s+1. A sufficient integer slack s is the floor of the smaller of
f-fetch-d and g-fetch-handoff-2d, minimized across supported requests,
using the residual convention above and nonnegative slack. The per-epoch
joint miss probability is at most M/(min(h) r^(s+1)). This is a sufficient
tail bound, not an exact stationary probability or a necessity test.
synthesize enumerates stationary deterministic mode choices and supplied
bases. Failure of the search is inconclusive.

Run python3 check_drift.py to propagate exact probabilities without a
workload cap for 41 epochs from each tested initial mode, including a
burst mode with strictly positive one-step input. The checks cover 410
distributions and eight independent birth-death stationary tail values.

## Direct tail propagation without strict contraction

For the same reflected workload let T(t,j,k) be the probability of mode j
and backlog at least integer k. Assume the transition and net input law
depends on the current mode alone. When k>0, reflection does not affect
the threshold event. An incoming edge from i with increment x and
probability p contributes p T(t,i,k-x) to T(t+1,j,k).

For r>1 put K[j,i] equal to the sum of p r^x over those edges. This is
the transpose of the earlier moment matrix. Choose h≥b with K h≤h,
where b bounds each mode probability at every time. Use all ones for
arbitrary initial mode or the invariant law when initialized in that law.
Starting empty, T(t,j,k)≤h[j] r^(-k) by induction. For k≤0 this is the
boundary condition. For positive k the incoming recursion and K h≤h
prove the next step. With integer slack s specific to each outgoing edge,
the contribution to joint miss probability is at most
p min(b[i],h[i] r^(-s-1)). Sum over all edges and cap at one.

envelope.py minimizes sum h by exact vertex enumeration at fixed r.
If feasible, a minimizing point exists because sublevel sets are bounded
and closed. Componentwise minima of feasible points remain feasible,
so any minimizer is coordinatewise least. This minimizes the bound for
the specified boundary and base. Envelope.lean checks reflection, the
inductive step and its iteration, closure under minima and weighted risk.
The workload law and vertex enumeration are outside those Lean proofs.

For one mode with increments +1 and -1 of probabilities 1/(m+1) and
m/(m+1), m>1, take r=m. The multiplier equals one, so the strict drift
test fails. Yet h=1 works and gives m^(-s-1), the exact stationary tail by
adjacent-state balance. Run python3 check_envelope.py for seven such cases
and 561 finite-time distribution checks in total. On the two-mode example
of check_drift.py with r=2, slack 20 and arbitrary initial mode, the upper
bound moves from 81/6029312 to 3/2097152. These are mathematical bounds
on the same model. No hardware performance was measured.
