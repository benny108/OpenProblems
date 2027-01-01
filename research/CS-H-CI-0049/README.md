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
