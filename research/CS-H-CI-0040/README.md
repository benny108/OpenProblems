# Measurement error without validation · CS-H-CI-0040

Bin Huang ([@benny108](https://github.com/benny108)) · [ORCID](https://orcid.org/0009-0003-6759-8393). Developed with OpenAI Codex.

[Question](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0040.json) · [Background: Shu and Yi](https://doi.org/10.1002/sim.8073)

This result covers a binary model only. The latent covariate U is fair, treatment and outcome are binary, and both conditional treatment probabilities are at least 1/4. The target is the standardized conditional mean contrast, interpreted as ATE under consistency and conditional exchangeability given U. Only the proxy W, treatment and outcome are sampled. W independently flips U at an unknown rate e with mean squared error divided by Var(U) equal to 4e, bounded above by r in [0,1]. Knowing e exactly would change the problem.

For n independent observations, n positive, minimax squared risk lies between (r² + 1/n)/1056 and 8192(r² + 1/n). Mis.lowerBound combines observational equivalence at two flip rates with a finite-sample testing bound in the clean submodel. Mis.upperBound uses empirical proxy cell frequencies with joint denominators floored at 1/8. Each affected population cell shifts by at most r/8. Stability of the clipped ratios controls this bias and sampling variation together.

Run Lean on Measurement.lean with Mathlib. Both bounds use only the standard Lean axioms. This independent research branch does not establish platform acceptance.
