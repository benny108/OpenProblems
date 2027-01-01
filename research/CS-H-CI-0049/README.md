# Honest intervals on finite fixed designs

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial result for [CS-H-CI-0049](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0049.json). Compile the Lean files in order Mod336, Fixed337, Pair337, Length337, Trial342 with Mathlib and the current directory on LEAN_PATH.

For a compact symmetric convex response class in the unit cube in absolute value, maximize L(f)/(1+sum_j f(x_j)^2) to obtain R. The fixed-design construction uses an unbiased pseudo-outcome with uncorrelated errors of variance at most one. Fixed337.upper (namespace Honest) gives 95% coverage with width 22R. Trial342 proves the matching order lower bound R/6 in expected length using independent signs of means f/4 and -f/4. No minimum cell count is imposed. A point target uses a single coordinate weight, and a regional average uses normalized regional weights.

This establishes a finite regression subproblem. A causal interpretation requires an identified treatment contrast and a valid observation model for both bounds. Random-design adaptation and the full original question remain open.
