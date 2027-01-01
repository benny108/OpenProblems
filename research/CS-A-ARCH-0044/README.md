# Strict speedup tests for asynchronous placements

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial result for [CS-A-ARCH-0044](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0044), motivated by [the cited asynchronous simulation paper](https://arxiv.org/abs/2612.48624). The model below specifies the timing convention. No measured hardware timings are used.

## Static model

Take integer nonnegative task costs, nonnegative integer communication times, positive integer synaptic delays and a fixed placement on p processors. Each processor has a self arc with logical lag one and duration equal to its load. A cross arc from u to v uses the minimum synaptic delay across the ordered pair as lag and the communication time plus v's load as duration. This models completion after waiting for all required arrivals and then computing. Local dependencies are covered by serial execution. Define the static objective as the largest cycle ratio of total duration to total lag.

For any positive rational target a/b, increase every cross lag by an integer h at least zero, leaving local lags unchanged. This is a sensitivity parameter. It can represent extra guaranteed lookahead only when justified by the underlying dynamics. Allocating memory alone cannot increase synaptic delays.

## Exact test and certificate

Assign each adjusted arc of duration t and lag d the integer weight p(bt−ad)+1. All cycle ratios are strictly below a/b precisely when there is no positive-weight cycle. Indeed, a simple cycle of length k at most p with ratio below target has integer residual at most −1 and hence weight at most −p+k. Equality with the target instead produces positive weight k. General closed walks split into simple cycles.

Start phases at zero and synchronously relax each arc by maximization. After j rounds each entry equals the maximum weight of a walk of length at most j ending there, with arbitrary starting point. If all cycles are nonpositive, deleting repetitions cannot decrease weight, so p−1 rounds suffice. A change on round p therefore detects failure. Conversely a fixed vector certifies every arc by a phase difference at least its weight. Summing around a cycle certifies strict speedup. This is the standard difference-constraints argument with an integer strictness margin.

For a candidate placement, use the previous placement's exact cycle ratio as target. A local loop at or above target rules out improvement even with unlimited additional cross lookahead. Otherwise floor(maximum cross duration divided by target) suffices since every initial lag is at least one. Binary search yields the first feasible h in O(p times the arc count times log(2 + upper bound)) arithmetic operations. With h fixed at zero this directly tests a proposed imbalance without modifying delays.

Run python3 check.py. The test compares 4374 cases against independent enumeration of simple cycles. In the four-task example the 2+2 layout has ratio 8 and the 3+1 layout has ratio 3. This comparison concerns these two placements only. It does not prove optimal partitioning, a best polynomial approximation ratio, or a buffer bound for stochastic bursts.

## Machine-checked stopping rule and failure certificates

StrictCycles.lean takes incoming edges labeled by integer residuals b times duration minus a times adjusted lag. Walk accumulates residuals and length. The theorem exactTest equates negativity of all nonempty closed walks to feasibility of the phases after p−1 rounds. The theorem stop identifies feasibility with no change on the next relaxation. The theorem blocker yields a closed walk of length 1 through p with nonnegative residual whenever the final test fails. Each theorem passed the Lean axiom audit with propext, Classical.choice and Quot.sound.

The proof traces strict improvements backward. In the absence of a short blocking walk an improvement in round k forces k+1 distinct processors. A repeated processor would close a segment whose adjusted weight is positive, contradicting the integer margin. The Python function blocker tracks maximizing walks using the same synchronous recurrence and returns edge indices for the first repeated vertex. A nonpositive segment could be removed to obtain an equally good shorter walk, contradicting strict improvement. The test script verifies connectivity and the target inequality independently. The Lean result verifies the mathematical recurrence, not the Python runtime.
