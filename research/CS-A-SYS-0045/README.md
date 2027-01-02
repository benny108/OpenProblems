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
