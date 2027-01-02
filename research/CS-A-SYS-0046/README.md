# Sparse KV placement with persistent prefix copies

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.

Partial work on [OP-AS3648](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-SYS-0046), motivated by [SAC](https://arxiv.org/abs/2606.19746).
This uses the classical ski-rental rule for a reserved HBM slot per tenant.

Assume immutable remote prefixes. New tokens remain local. For a request
union of q distinct B-byte lines, round setup plus qB/(rho times HBM
bandwidth) up to integer ticks. Compute q from the actual selected byte
intervals. Even k=2 can touch one or two lines with half-line aligned
records, depending on which records are adjacent within a line. Copying
all L records by RDMA costs m positive ticks including setup. Bandwidth
and setup for RDMA are additional inputs. The five catalog parameters
alone cannot fix the crossover. Coalesced remote reads expire each step.
Full copies persist. Transfers and shared batch compute serialize.

## Online policy

Before serving a selected request, observe its remote cost x. Buy when
past rent plus x reaches m. Otherwise pay x. For total rent S, offline
pays min(S,m) because delaying a purchase cannot save anything. Switch.lean
proves exact agreement below m and at most 2m-1 ticks otherwise. Summing
over tenants preserves the factor 2-1/m for common m and adding the same
nonnegative compute cost preserves it for a fixed batch sequence without
idle gaps. This bounds inverse throughput on a fixed saturated workload.

For unit requests and deterministic policies, stop at the first purchase
after j rentals or after 2m-1 rentals if earlier. The two inequalities in
Switch.lean yield the matching transfer-only ratio. This requires that unit
requests be possible. It does not prove an optimal joint online batcher.

## Offline scheduling

batch.pareto returns worst first delay, worst consecutive token gap and
remote busy fraction of elapsed time, all minimized, with schedule witnesses.
Pick any nonempty subset of ready tenants up to the batch limit. Each cold
member may rent or buy. No voluntary idle or background transfers. Advance
to the next arrival only when none are ready. Each transition emits one
token per selected tenant at a common completion time.

States retain progress, placement bits, clock and last completion times
for unfinished tenants. Equal states have identical continuations. For
each continuation the two delay accumulators compose by maximum and
remote busy ticks by addition, with identical final denominator. Thus
coordinatewise pruning at equal states cannot remove a necessary outcome.
Induction on total emitted tokens gives the exact finite frontier under
these conventions. Runtime may be exponential. A tail deadline on every
token can be applied to the returned points. Lower quantiles require more
state. Run python3 check.py for small comparisons against unpruned traversal.

## Exact nearest-rank tails

Pass q=Fraction(99,100) to pareto for empirical p99. For each metric with
N observations and requested rank k=ceil(qN), only the largest N-k+1 samples
need survive. A missing gap metric is zero. Zero padding is harmless for
nonnegative delays. Tail.keep proves that retaining this suffix of the
ascending order (stored largest first) preserves counts above every deadline
capped at width. Tail.append and Tail.prune show why componentwise dominance
remains valid under the same future delays. Tail.deadline converts the capped
counts into rank feasibility. Sorted order, batch enumeration and Python
implementation are outside these Lean lemmas. Run python3 check_tail.py for
90 small comparisons including replay from complete timestamps.

## Online joint placement and batching

dispatch.plan accepts a finite family of dynamic cost traces. Arrival
times and per-tenant token counts are common and known. At dispatch, only
the current head costs of ready tenants are revealed, including the
counterfactual sparse cost of a local hit. No future costs or scenario ID
are shown. Select a team and the cold members to copy. The returned policy
is a tree indexed solely by successive observations. It minimizes the
worst ratio of elapsed time to clairvoyant elapsed time for each trace.
Since token counts agree this maximizes the minimum fraction of offline
throughput. It need not match clairvoyant throughput on each trace.

For each trace first solve the singleton problem with terminal cost equal
to elapsed time. Reject inputs with any infeasible offline trace. In the
joint problem track remaining scenario IDs consistent with observations,
token positions, resident mask, clock, last timestamps and counts of TTFT
and TBT deadlines exceeded. For each metric discard paths with more than
N-ceil(qN) misses. At completion divide elapsed time by each surviving
trace's offline optimum and take the maximum. At dispatch take the maximum
over observation groups of the minimum continuation cost over team/copy
actions. An infinite value indicates no common SLO-feasible strategy.

Every child emits at least one token. A chosen path retains nested nonempty
scenario sets, so the adversary's entire observation sequence is realized
by one initial trace. Conversely every trace follows one such path.
Backward induction therefore optimizes against fixed traces. Game.lean
proves attainment and a lower bound against every legal deterministic
policy for the finite-branching Bellman model. Encode an observed group
as a state, a team/copy pair as an action, and next groups as successors.
Use a dummy initial action before the first observation and pad terminals
by self loops to horizon 1 plus total tokens. In the rational model replace
failure by a penalty above all finite ratios, e.g. 1 plus arrival span
plus total tokens times (maximum base cost plus batch limit times maximum
single transfer cost), since every denominator is at least one tick.
The trace-to-game translation is mathematical, not verified Python.

For one tenant, two tokens, unit base, copy cost 4, and traces (2,0) and
(2,6), offline elapsed times are 4 and 6. Renting first then acting
optimally yields 4 and 8. Buying first gives 6 and 6. No deterministic
first action beats worst slowdown 4/3. With TTFT limit 5 and TBT limit 3,
renting first violates the second trace's gap bound even with a later
copy. The attainable optimum rises to 3/2. Run python3 check_dispatch.py
for both values and 72 policy replays with offline makespan comparisons.
The algorithm can take exponential time and assumes reserved local slots.

## Crossover and finite frontier

Run python3 lines.py for the layout witness. With four contiguous 32-byte
records, two selected indices, 64-byte lines, one tenant, equal CXL and HBM
rates of 32 bytes/tick, and RDMA at 64 bytes/tick plus one tick startup,
indices 0 and 1 cost two ticks remotely while 0 and 2 cost four. A full copy
costs three in either case. Thus even the direction of the comparison
can reverse at fixed L, k, b, B and rho. Pool.crossover uses unrounded
service times. For rounded scheduling, pass prices per tenant to batch.py.

Pool.cohort compares always reading against copying at the first round.
For a synchronous fixed cohort, use one observation per round for gaps
(each tenant has the same gap), compute c, initial read x, subsequent
reads xs and copy cost m. Given sparse feasibility, sparse wins exactly
when x plus the sum of xs is below m or the initial copy misses the first
deadline. For example c=1, x=2, xs=[6], m=4, first limit 3 and gap limit
7 admit sparse even though copying would save four ticks in total.

Full.lean contains the combined statement and proof. Pool.merge recursively
combines alternative schedule frontiers, starting with singleton terminal
triples. Pool.envelope shows that testing the resulting points suffices for
every simultaneous upper bound on the three metrics.
