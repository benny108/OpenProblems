# Finite-sample certificates for fair voting

Bin Huang (@benny108) · OpenAI Codex assisted derivation, implementation and checks. Unreviewed research extension. Results below use synthetic counts.

## Population and data contract

Freeze the models, prompts, label mapping, truth adjudication and stratum before calibration. In one stratum every batch has the same n by T vote matrix after deterministic relabeling using votes alone. Answer identities can change across questions. Preserve model identities, include OTHER for unproposed correct answers, and allow only actual candidates in the lottery. Example: 0 denotes the answer shared by the first three models and 1 the distinct answer shared by the remaining two. Use independently labeled ground truth, not the voting result.

Take N independent identically distributed historical **batches** from that stratum, representative of a future batch. Arbitrary dependence across models and rounds within one batch is allowed. A batch may be a cluster if that is the independent sampling unit. Overlapping windows or reused questions can invalidate this assumption. Do not select a stratum using calibration outcomes. For K predeclared strata use delta/K per stratum for simultaneous coverage. If there are no matching observations, abstain from certification. Mixing unrelated vote patterns can hide conditional errors.

## Simultaneous theorem

Let q[t,y] be the population probability of truth y at position t conditional on this stratum. For each model i take the binary error indicator e_i(t,y). For each distinct pair add the product e_i(t,y)e_j(t,y). Divide each resulting table by T and flatten to form the rows of H. Remove identical rows using the fixed votes alone, leaving d rows, at most n(n+1)/2.

For each row h and historical batch b compute Z[b,h] by summing the row entries at the T observed true labels. It is in [0,1], with expectation (Hq)[h]. Let m be the sample mean vector. Set

    r = sqrt(log(2d/delta)/(2N))
    L = max(0,m-r), U = min(1,m+r)
    Q = {q >= 0 : each round sums to one, L <= Hq <= U}.

By [Hoeffding's inequality and the union bound](https://nanjiang.cs.illinois.edu/files/cs542f22/note2.pdf), each row fails with probability at most 2 exp(-2Nr²), hence all rows hold with probability at least 1-delta. No independence between rows is needed. The empirical marginal truth distribution witnesses feasibility. To achieve radius at most eta, N >= ceil(log(2d/delta)/(2 eta²)) suffices.

On this one event, for **every** lottery over fair schedules with marginal selection probabilities x, including one optimized on these same counts, and plurality matrix B,

    expected accuracy >= min_{q in Q} x·q/T
    expected gain     >= min_{q in Q} (x-B)·q/T.

Proof: substitute the true q, which belongs to Q simultaneously for both objectives and all x. The draw must use fresh randomness independent of future truths. Fairness holds on each draw by support. A positive second bound certifies improvement. A nonpositive result is inconclusive. Confidence refers to repeated calibration samples and future population means, not the realized score of an individual batch. The theorem does not cover adapting the underlying models or choosing schedules based on extra question features outside the stratum.

## Estimating dependence

For a uniformly sampled position in a random batch let p_i be the error rate and p_ij the joint error rate. Plug their sample means into

    rho_ij = (p_ij - p_i p_j) / sqrt(p_i(1-p_i)p_j(1-p_j)).

The covariance lies in [L_ij-U_i U_j, U_ij-L_i L_j]. Bound each variance by evaluating p(1-p) at both interval ends and also at 1/2 if included. Divide using all four endpoint combinations of covariance and positive standard deviation product, then intersect with [-1,1]. This conservative interval inherits simultaneous coverage. When zero variance is possible, report no correlation interval. The LP uses raw joint errors directly, so it still works in that case. Pooled correlation is distinct from within-question causal dependence.

## Reproduction

Run `python3 confidence.py` alongside `verify.py` with NumPy and SciPy. For new data, call `calibrate(votes, truth, labels, delta)` then `correlation(cal, i, j)`. Call `certify(votes, truth, labels, lottery, delta)` with integer votes [n,T], historical canonical truths [N,T], total label count and a list of (schedule, probability) pairs. Indices start at zero. Plurality breaks ties by smallest label. The caller specifies feasible candidate schedules. The verifier enumerates voter subsets. Numerical LP outputs are floating-point approximations, not formally verified bounds.

Synthetic example: 1,000 batches of five rounds, each with the 3-vs-2 pattern in the [original note](README.md). All five truths coincide within each batch. Counts for A, B and OTHER are 320, 640 and 40. Only three rows are distinct. At delta=0.05, r=0.0489259223. The cross-bloc correlation estimate is -0.91466, interval approximately [-1,-0.45268]. Draw two B positions uniformly, using A elsewhere. Write a,b,j for average probabilities of A,B,OTHER. The constraints bound each within r of its empirical frequency and require a+b+j=1.

    accuracy = .6a + .4b = .4(1-j) + .2a >= .448 - .6r
    gain = .4(b-a) >= .128 - .8r

The first bound is attained at (.32-r,.64,.04+r), the second at (.32+r,.64-r,.04). Thus the 95% simultaneous lower bounds are approximately 0.41864445 and 0.08885926. In this example positive certified gain requires r < .16 for these frequencies. These are hypothetical calibration data, not measured language-model performance.
