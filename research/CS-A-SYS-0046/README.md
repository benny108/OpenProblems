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
