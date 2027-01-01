# Honest intervals on finite fixed designs

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial result for [CS-H-CI-0049](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0049.json). Compile the Lean files in order Mod336, Fixed337, Pair337, Length337, Trial342 with Mathlib and the current directory on LEAN_PATH.

For a compact symmetric convex response class in the unit cube in absolute value, maximize L(f)/(1+sum_j f(x_j)^2) to obtain R. The fixed-design construction uses an unbiased pseudo-outcome with uncorrelated errors of variance at most one. Fixed337.upper (namespace Honest) gives 95% coverage with width 22R. Trial342 proves the matching order lower bound R/6 in expected length using independent signs of means f/4 and -f/4. No minimum cell count is imposed. A point target uses a single coordinate weight, and a regional average uses normalized regional weights.

## Binary potential outcomes

Compile RCT342 and Random343 next. Take potential outcomes (1 + sign(a) Z)/2 with Z in {-1,1} of conditional mean g. Their mean contrast equals g. Under any assignment law independent of the latent signs, the observed label and outcome recover Z. Honest.observedUpper gives the interval on observed data. Honest.randomized proves the lower bound for any endpoints computed from labels and outcomes, since tensoring both laws with the same assignment law preserves affinity. Apply it to the upper witness with L(f) >= R.

The result covers a complementary binary potential-outcome model conditional on fixed design. General observational CATE with unknown nuisance functions and random design remains open.

## Random design

Compile Design344 after Random343. The finite design distribution may be arbitrary. Honest.adaptive selects a certificate for each realized design before quantifying over design probabilities and assignment laws. This gives unconditional 95% coverage without using the design density. Honest.randomLower allows even endpoints with access to the latent signs. A single f in the class with nonnegative contrast and expected sum of squared evaluations at most one forces worst-case expected length at least L(f)/6. The proof averages conditional affinities before applying the two-law inequality. Assignment may depend on design but is conditionally independent of the signs.

The upper width depends on realized counts. Comparing its expectation to the lower modulus needs further design assumptions or a sharper argument. These results do not handle general unknown observational nuisance functions.

## Missing target strata

Compile Missing345 after Design344. For two allowed response surfaces differing only at k by a nonnegative gap G, Honest.unseen gives expected length at least G times (Pr[no observation at k] - 0.10) under the higher surface. The two 5% error allowances are subtracted from the probability mass shared on missed designs. Honest.iidMissing computes this probability as (1-p(k))^n under independent sampling.

Honest.cluster considers a single fair coin assigning the entire sample to one of two covariate strata. Each stratum has expected count n/2. Yet for every positive sample size, the worst expected length is at least 4/5 for honest point intervals over the full bounded response class. This rules out a uniformly shrinking width based solely on growing expected counts under dependent sampling. It does not rule out shrinking widths under independent sampling.

## One-pass point interval

Call point_interval(rows, target) in point_interval.py with (stratum, treatment, outcome) triples. For independent units with binary outcomes and independent fair assignment, the signed score (2A-1)(2Y-1) has conditional expectation equal to the treatment contrast, variance at most one, and zero cross-unit noise covariance. Choose the target before seeing the data. Do not apply this score to observational or imbalanced assignment without adjustment.

Count N matching rows and sum their scores S. Return (S plus or minus (1+sqrt(20N)))/(1+N), intersected with [-1,1]. Empty strata return the full range. One pass, constant auxiliary storage. Compile Point346 after Design344. Honest.direct certifies the raw interval given Trial moments. Clipping preserves inclusion for bounded contrasts. Honest.expectedRadius bounds the expected raw half-width by 10/sqrt(1+m) when the count has mean m and variance at most m. Lean verifies the real-valued formulas under stated hypotheses, not floating-point arithmetic. No empirical performance claim.

## Matching pointwise rates

Compile Match347 after Point346. In the complementary binary model, take any finite random design with target count N of mean m and variance at most m. Allow any probability law for assignment conditional on design, independent of latent signs. For a fixed target and unrestricted contrasts in [-1,1], Honest.pointUpper gives 95% coverage and expected raw length at most 20/sqrt(1+m). Honest.pointLower gives worst-case expected length at least 1/(6 sqrt(1+m)) for every uniformly honest interval, even when latent signs are supplied. The latter uses a single-coordinate perturbation and needs only the count mean. Consequently the one-pass construction has optimal order in this model. The constants differ by a factor of 120. Neither theorem asserts an optimal constant or resolves general observational CATE.

## Unequal allocation

Compile Arms348 after Match347. Use arm_interval.py for one prespecified target, with the design indexed by (stratum, treatment). The two signed outcome means use Y'=2Y-1. Their difference divided by two is the original outcome contrast. For each arm use margin 1+sqrt(40N) on the signed sum and denominator 1+N. Subtract opposite endpoints and divide by two. Honest.contrastCoverage combines two 2.5% error budgets without assuming independence between the interval events. Conditioning on the design requires the Trial moment assumptions for signed outcomes. No propensity estimate enters. A causal reading still requires consistency, exchangeability and support. The code intersects the raw interval with [-1,1]. This cannot remove an admissible true contrast. The proof concerns real arithmetic. No general observational optimality claim.
