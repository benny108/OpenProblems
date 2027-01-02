# Prefix reservation with and without turn backpressure

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.

Partial results for [CS-A-SYS-0045](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-SYS-0045),
motivated by [AgentSession](https://arxiv.org/abs/2612.48137). Assume integer
tokens, a known final bound 2 ≤ M ≤ B, positive appends, finite pauses and
immediate release on completion. A turn atomically materializes its full
prefix before release. No partial spill or foresight about future appends.

## Three different reserves

For n live unfinished sessions the uniform capacity for any next turn
and any unfinished prefix configuration is n(M-1)+1. The other n-1
prefixes occupy at most M-1 each and the chosen one reaches at most M.
Equality is witnessed by all prefixes at M-1 and one final token.
Thus admit up to floor((B-1)/(M-1)) unfinished sessions. For total
current usage S the required free fraction under this uniform rule is
(n(M-1)+1-S)/B. Concurrent peak materialization before any release
would require nM. Reserve.lean verifies the uniform threshold and gap.

When waiting on any selected tenant is allowed and new admission stops,
the exact state-dependent test is S-max_i L_i+M ≤ B. Park all other
prefixes, focus exclusively on a longest prefix until completion, then
finish the others serially. No parked total ever increases. Conversely
if this fails every possible first choice can be forced to append to M
immediately. A policy must make progress. The required free fraction
is (M-max_i L_i)/B. Lease.focus and Lease.invariant verify the numerical
test and preservation. With B=4, M=3 and prefixes [2,1], capacity four
suffices despite a uniform bound of five. Run python3 check.py for
2,272 small adversarial games and 192 discrete lease checks.

## Throughput and work need different comparators

With unrestricted gateway waiting, serial service attains the mandatory
delta work exactly. For positive per-token charge its work ratio is one.
Against an eviction-capable oracle, universally zero-eviction policies
have no constant makespan ratio independent of N even with B=M=3.
Release N jobs together. Each has one initial token, a delay D and one
final token. A second unfinished prefix of length one alongside the
first would be unsafe since either could still require M. Thus a safe
policy cannot overlap their pauses. This uses hidden future increments
and no advance termination signal. Its time is at least ND. The oracle
serves each first turn and immediately evicts it, waits D after the
last such turn, then restores and completes each serially. With c0=c1=1
this takes at most D+4N. Let D grow for fixed N. Conversely serial
work-conserving service with simultaneous arrivals takes at most N
times the longest standalone duration, a lower bound on offline time.
Thus N is the sharp supremum for this zero-eviction class at B=M=3.
This does not settle arbitrary policies trading resync for throughput.

## One lease with a waiting job

Condition on the observed prefix and history. Let Z be the remaining
integer delay, F its conditional CDF, c final service, r restore time
and d the waiting job's duration. Wait until t. On a tie serve the
returning tenant first. If it has not returned, evict and run the waiting
job nonpreemptively. Minimize the p-quantile of time until both finish.
For 0<p,epsilon<1 let a and q be the first CDF crossings of 1-epsilon and
p. Resync probability is at most epsilon exactly when t≥a. Completion is
nondecreasing in Z, so its quantile is finish(t,q). If a<q and
max(q,a+d)+r<q+d, expire at a. Otherwise wait until at least max(a,q).
Expiry.lean verifies the image quantile and minimizer. No finite mean is
needed. check.py uses survival L/(L+z+1) correlated with prefix L.
General multi-session tail optimization remains open in this note.

## Multiple sessions and a resync budget

schedule.py computes an exact deadline decision for a uniformly sampled
session in a finite workload. Measure delay from its own arrival and risk
as the probability it ever needs resynchronization. Assume known arrivals,
integer service ticks, a known joint law and a common final bound M. Ready
requests reveal their next increment. Sleepers reveal no wake date. Active
prefixes remain leased until a dispatch evicts them. Deferring a gratuitous
eviction until space is needed loses no service opportunity. Dispatch is
nonpreemptive. Each decision can wait one tick or choose a ready session
and a subset of parked prefixes to evict. Require the remaining resident
set to pass the longest-prefix drain test after every possible outcome.
This is an explicit safety restriction on the policy class.

For deadline D stop decisions at the last arrival plus D. Finish any
in-flight service, drain residents without further spills and complete
others serially. Every earlier spill then leads to a resync. Later
completions cannot improve deadline success. All delays beyond this
horizon may be pooled without changing a decision. With bounded positive
integer appends the possible truncated paths are finite even with
unbounded delays. Use their joint masses, preserving correlations.
The delays helper gives one heavy-tailed marginal, not an independence
assumption. The planner expects exact rational probabilities.

At each history partition possible worlds by visible requests. Take the
union over actions within each observed group, then sum the selected
unconditional (risk,success) pairs across disjoint groups. By induction on
remaining ticks every selectable policy has a corresponding pair and
each stored pair has a witness. Coordinatewise dominated pairs can be
discarded since both coordinates add. The observation tree specifies
admission and lease expiry dynamically. Search integer deadlines for the
first whose best success reaches the requested quantile, rebuilding the
censored law at each deadline. A zero-spill serial policy finishes almost
surely for finite pauses, so targets strictly below one are eventually met.
The implementation is exponential and intended for small exact instances.

For randomization sample a complete policy tree before dispatch. Every
randomized behavior in this finite tree induces a distribution on pure
trees by fixing its random tape. Compare each feasible point and each
segment crossing the risk budget. For endpoints i,j with risks below and
above e, the weight on j is (e-r_i)/(r_j-r_i). Mixture.upper proves that
a bound on these tests bounds every feasible finite rational mixture via
a supporting line of nonnegative slope. The same line bounds real mixtures
by summation. The Python tree expansion is external to Lean.

Run python3 check_schedule.py. With B=M=2, unit delta price, zero setup,
two simultaneous sessions, the first appending one token twice around
a scale-one heavy-tailed delay and the second appending two once, D=5
gives (0,5/6) and (1/4,7/8). Equal mixing gives risk 1/8 and success
41/48. The checks compare pruning to unpruned traversal and replay the
resulting policies, including a separate three-session correlated example.
