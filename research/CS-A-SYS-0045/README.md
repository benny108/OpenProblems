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

## Eviction-capable comparison

For each restore, require a positive append before another eviction.
Restored lengths are then a subset of 1 through L-1. Summing the affine
charges gives a work factor at most (M+1)/2 + (M-1)c0/(M c1) relative
to mandatory work for c1 positive. Equality in the charge occurs at L=M
with every intermediate prefix restored. This is a worst-case accounting
bound, not a lower bound on all algorithms. A non-idling engine that can
evict to execute any ready request spends idle time only before the last
finisher arrives or during that session's pauses. These intervals total
at most the offline makespan. Thus its slowdown is at most one plus the
charge factor. Serial service gives the separate N bound.

throughput.solve computes the sharp deterministic minimax slowdown for
a specified finite set of hidden traces with common known arrivals.
Current ready increments, completion flags and past history are visible.
The clock begins at zero. Use unit waits or run any ready turn, dropping
any subset of other resident sessions that leaves the turn feasible.
Since eviction costs nothing until resumption, it can be deferred until
a dispatch. No resident drain invariant is imposed here.

First optimize each singleton trace for elapsed time. Serial service
finishes by the sum of standalone finish times including arrival offsets.
Each standalone time lower-bounds offline elapsed time. Hence N times
the trace optimum is a valid cutoff in the online tree even when spills
are forbidden. Replace overrun by failure. Group surviving worlds by
current observation and minimize over a common action in each group.
Maximize over observations. Consistent groups shrink along each path,
so every terminal adversarial path has an actual trace witness. Actions
advance at least one tick. Binary expansion of choices and observations
gives Policy.exactValue in Full.lean, with failure represented by a
dominating finite penalty. This proves attainment and optimality for
the supplied tree. Its Python construction is not verified by Lean.

Run python3 check_flow.py. In a two-world example with B=3, two first
tokens followed by equal pauses of seven ticks and either both final
increments one or both two, eviction-capable online service attains both
offline times (10 and 14). Forbidding spills online raises worst slowdown
to 17/10. The solver is exponential and intended for small exact examples.

## From finite trace sets to unknown, arbitrarily long pauses

Fix N, integer costs with positive delta price, capacity, common known
arrival dates and final bound. Let R(F) be the exact deterministic
minimax slowdown from throughput.solve for a nonempty finite trace set F.
For all finite traces with these parameters, the optimal worst-case
slowdown equals sup_F R(F), and one policy attains this value. In particular a candidate
factor fails precisely when a finite family refutes it.

To see this, index decisions by observable histories, including the
scheduler's own past actions. The common finite action alphabet contains
unit wait and every tenant/eviction-mask pair. Illegal actions fail a test.
The serial bound gives sup_F R(F) ≤ N. For a trial factor r, each trace w
requires legal completion by floor(r OPT(w)). Its test needs only finitely
many table entries because time advances at least one tick and actions
branch finitely. The set of passing policies is therefore closed in the
compact product of finite discrete alphabets. For r equal to the supremum,
every finite set of tests passes by finite optimality. UniversalLease.uniform proves simultaneous feasibility, and restriction
to each F gives the reverse bound. This also works with zero spills if
the offline comparator is held fixed. This characterization gives increasing
lower bounds by enumeration, not a finite stopping rule for the supremum
or an efficient construction of the infinite policy.

## A lower bound even with eviction

Use N≥2 simultaneous sessions, unit delta cost and capacity at least 2d.
Every initial increment is d≥1. All but one session terminate immediately.
The exceptional session pauses (N-1)d ticks and appends one token. Pick
the exceptional one last in the deterministic order observed when every
earlier session terminates. This fixes one consistent trace. The completion
time is at least (2N-1)d+1. Serving initial turns in any fixed order and
keeping the exceptional prefix until it returns attains the bound. Offline
starts it first and fills the pause with the remaining initial turns,
meeting mandatory work Nd+1. Thus the exact ratio on this family is
2-(d+1)/(Nd+1). With d=1 and B=2 it approaches two as N grows, so no
uniform deterministic factor below two works. This is not a matching
upper bound on arbitrary families. UniversalLease.hidden checks the
arithmetic identity. Run python3 check_hidden.py for four finite games.

The solver skips idle actions when every remaining tenant is ready.
Such a wait reveals no information and can be removed by shifting the
continuation earlier, preserving all relative future arrival offsets
because no sleeper or unarrived job remains. Otherwise the remaining
mandatory work after a unit wait lower-bounds its completion time. Prune
when even this lower bound cannot improve the incumbent.

## Sharp parameter-uniform slowdown with unrestricted evictions

Under the serial atomic model the smallest uniform expected makespan
factor for N sessions is N when the capacity and restore setup price
may vary across instances. This includes randomized online policies
against an oblivious choice of input. The price is known to the policy.
Earlier fixed-parameter bounds still apply. This statement concerns
expected completion time divided by offline completion time, not the
expectation of its reciprocal. Serial admission gives the upper bound
and also minimizes work. For N=1 it is exact. Assume N≥2 below.

Set B=M=N+1, c1=1, c0=C. Release all sessions at zero. Each first turn
appends one token, then sleeps D ticks. Every second turn is final.
In the baseline all second increments are one. In each of K=N(N-1)/2
alternative worlds just the two members of one pair append B-1 instead.
Reveal these increments only at wakeup. Foreknowledge of the family,
the common delay and the number of turns does not identify the pair.

Offline can finish the baseline in U=D+2N ticks by serving first turns
then second turns in the same order, waiting if needed. At most N+1
tokens coexist. Serial service costs at most V=N(D+B) in any pair world.

Fix a random tape. Write X for the baseline makespan and Y_i for the
makespan in world i. If X<L=ND, two first turns must overlap in the
following sense. The later turn starts strictly before the earlier
session wakes. Otherwise consecutive first starts differ by at least
D+1 and the last wake alone takes at least N(D+1). Select that pair i.
Up to the later dispatch both histories agree, including any observations
of other sessions. If either prefix is evicted, eventual completion pays
at least C. Otherwise both one-token prefixes coexist. Neither can finish
first without eviction since a full B-token prefix plus the other token
exceeds B. The atomic dispatch remains committed even if a wake occurs
during service. Thus Y_i ≥ C. Noncompletion has infinite cost.

Consequently C X + L sum_i Y_i ≥ C L on every tape. Taking expectations
over the same random tape distribution, the worst expected ratio across
these fixed worlds is at least C L / (C U + L K V). The selected pair
need not be the same on every tape. Averaging precedes the choice of a
single hard input. For any 0<r<N take D>2rN/(N-r), then choose
C>r L K V/(L-rU). The bound exceeds r. In particular N=3, B=4, D=15
and C=6000 give at least 6000/2971, strictly above two. This construction
does not show that the factor approaches N at fixed small C.

PairTrap.lean checks separation, capacity incompatibility, the weighted
inequality, finite rational averaging, the lower-bound test and parameter
choice. Coupling by histories and extension to general random tapes by
linearity of expectation are mathematical arguments above. Run
python3 check_pair.py to verify the offline schedules, 3,654 possible
fast first-start patterns up to relabeling, and 38 parameter choices.

### Formal history coupling

Coupling.lean verifies the pathwise alternative used above. For a fixed
tape, causal decisions agree whenever earlier action ticks and all
increments revealed through the current tick agree. Coupling.indistinguishable
uses strong induction to include the later first dispatch itself. Only
the exceptional increments differ, and neither has been revealed then.
PairWorld records the necessary physical constraints at the second
dispatches. An unspilled peer contributes at least one token until its
own final dispatch. Coupling.forced derives the restore cost from these
constraints. Coupling.overlap extracts two starts from a fast baseline.
Coupling.dichotomy combines the three results. Instantiate both orders
of each pair with the same physical run when counting unordered worlds.
The construction of runs satisfying the record from a concrete engine,
offline schedules and integration over general random tapes remain
external to Lean.
