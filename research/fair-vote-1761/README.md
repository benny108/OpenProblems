# Fair voting with arbitrarily dependent errors

Bin Huang (@benny108) · AI-assisted research note and reproducible mathematical example (OpenAI Codex). Unreviewed. No empirical claims.

This extends the **fairness criterion** of [temporal voting, equation (2)](https://arxiv.org/abs/2609.35826) discussed in [proposal 1761](https://github.com/BoundlessResearch/OpenProblems/pull/1761). It does not resolve the general polynomial-time question. The robust optimization uses the classical [moment bounds approach](https://web.mit.edu/~dbertsim/www/papers/ioana/Optimal-inequalities-in-probability-theory-A-convex-optimization-approach-SIAM15.pdf). No priority claim.

## Setup and guarantee

Fix an observed batch of T questions with n models, each casting one vote per question. Treat semantically equivalent answers as one label. Each round has exactly one true label, possibly OTHER (no model correct). Let b be plurality with fixed tie breaking. For schedule f, let u_i count rounds matching model i. Require for each nonempty S

    max_{i in S} u_i >= floor(sum_t max_a count_{i in S}(vote_it = a) / n).

Call this set of schedules F. Check only S = {i : u_i < k} for k=1,...,T, skipping empty sets. Any violating group lies inside one of these sets at its violated level, and enlarging it cannot decrease the right side. A lottery over F guarantees fairness for every draw. If b violates the condition, the maximum positive deficit over groups drops strictly to zero. This is representation of model votes, not demographic fairness.

Let q_ty be the conditional probability that label y is correct given the entire observed batch. Define Q by nonnegativity, round sums one, and any valid linear bounds L <= Hq <= U. For example, write e_ity = 1[vote_it != y]. Rows of H may be e_ity / T or e_ity e_jty / T across all t,y for batch-average individual or joint error rates. These are raw joint probabilities, not Pearson coefficients. Include only defensible bounds. Reject empty Q. Unconditional historical rates alone do not justify conditional bounds on a new batch. With no informative constraints, strict improvement generally cannot be guaranteed.

Draw f independently of hidden truths conditional on the votes using probabilities w over F. Write x_ty = Pr(f_t=y), B_ty = 1[b_t=y]. Then the sharp lower bounds for expected accuracy and expected gain over plurality are

    A = min_{q in Q} x·q / T
    G = min_{q in Q} (x-B)·q / T.

**Proof.** Conditional independence of the private draw and truth gives these linear expectations by summation. Each feasible q can be realized by sampling labels independently across rounds with those marginals. Arbitrary temporal dependence with the same marginals gives the same expectations. Within a round all errors are induced by the same label, so no independence of models is required. Compactness gives attainment. Thus G > 0 is necessary and sufficient for uniform strict expected improvement under these constraints. Comparing separate worst-case accuracies would not prove it.

**Computation.** Stack H and -H as D with right side h=(U,-L). For either objective c=x/T or (x-B)/T, any nonnegative multiplier z certifies the lower bound

    sum_t min_y [c_ty + (D^T z)_ty] - h·z.

Indeed adding z·(Dq-h) can only decrease the objective, then minimization over simplices separates by round. LP duality gives equality at the best z. To optimize the lottery, maximize this expression for gain using one variable per round bounded above by every corresponding bracket, with w in the simplex over fair schedules. A second multiplier vector can impose an accuracy floor. Enumeration of F can be exponential. A nonempty subset yields sound achievable bounds but may miss better lotteries. This argument covers within-round pair moments and linear marginal constraints only. For extra cross-time moment constraints one may instead enumerate joint truth strings.

## A closed-form robust result

Suppose the same strict majority bloc always votes A and the remaining bloc of fraction r always votes B, distinct from A each round. Labels denote local choices. Put k=floor(rT), s=k/T. Choose k rounds uniformly without replacement for B and use A elsewhere.

**Fairness proof.** B-only groups require at most k. A-only groups need at most floor((1-r)T) <= T-k. Mixed groups have maximum satisfaction T-k and their largest identical vote count never exceeds the size of the majority bloc. Plurality fails when k>0.

Let a be average A correctness and j the average probability both blocs are wrong. Their answers differ, so average B correctness is 1-a-j. Suppose l <= a <= u and j <= v with 0 <= l <= u, v >= 0 and u+v <= 1. Each round has B-selection probability s. Therefore

    accuracy = (1-2s)a + s(1-j) >= (1-2s)l + s(1-v)
    gain     = s(1-2a-j)       >= s(1-2u-v).

Both bounds are sharp separately by constant per-round probabilities (a,1-a-v,v) at the appropriate endpoint, allowing OTHER. Thus k>0 and 2u+v<1 suffice for strict joint improvement. In this regime the lottery is minimax optimal for gain among fair schedules choosing only A or B when rT is an integer: the majority requires T-k wins, forcing exactly k B selections, and the constant worst-case distribution bounds every lottery from above.

## Five-round example

Three models vote A, two vote B, T=5. Assume a in [0.30,0.35] and j <= 0.05. Plurality gives satisfactions (5,5,5,0,0). Every draw gives (3,3,3,2,2). Expected accuracy is at least **44%**, and expected gain is at least **10 percentage points**. These minima occur at different distributions.

For any fixed pair of B rounds, an adversary can put (A,B,OTHER) probabilities (7/8,0,1/8) on those rounds and (0,1,0) elsewhere. This satisfies the bounds but makes that fixed schedule score zero. Randomization protects against this concentration only when the adversary cannot observe the private draw before choosing truths. There is no realized-accuracy guarantee per draw.

Run `python3 verify.py` with NumPy and SciPy. The example is synthetic. The program checks every group and schedule, solves the two marginal LPs and independently verifies the example with rational arithmetic.

## Finite historical data

See [the simultaneous confidence theorem and worked example](CONFIDENCE.md). Run `python3 confidence.py` for the synthetic checks. This extension targets a future batch drawn from a specified population, conditional on its canonical voting pattern.
