# Measurement error without validation · CS-H-CI-0040

Bin Huang ([@benny108](https://github.com/benny108)) · [ORCID](https://orcid.org/0009-0003-6759-8393). Developed with OpenAI Codex.

[Question](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0040.json) · [Background: Shu and Yi](https://doi.org/10.1002/sim.8073)

This result covers a binary model only. The latent covariate U is fair, treatment and outcome are binary, and both conditional treatment probabilities are at least 1/4. The target is the standardized conditional mean contrast, interpreted as ATE under consistency and conditional exchangeability given U. Only the proxy W, treatment and outcome are sampled. W independently flips U at an unknown rate e with mean squared error divided by Var(U) equal to 4e, bounded above by r in [0,1]. Knowing e exactly would change the problem.

For n independent observations, n positive, minimax squared risk lies between (r² + 1/n)/1056 and 8192(r² + 1/n). Mis.lowerBound combines observational equivalence at two flip rates with a finite-sample testing bound in the clean submodel. Mis.upperBound uses empirical proxy cell frequencies with joint denominators floored at 1/8. Each affected population cell shifts by at most r/8. Stability of the clipped ratios controls this bias and sampling variation together.

Run Lean on Measurement.lean with Mathlib. Both bounds use only the standard Lean axioms. This independent research branch does not establish platform acceptance.

## Why a noise budget alone cannot guarantee a vanishing rate

Bounds.lean includes the binary result and a second, four-point model. For independent fair signs V and U let X = V + tU and W = V, with t = min(r,1/2) for any positive budget r. X identifies both signs. The error has mean zero and its second moment divided by Var(X) is t²/(1+t²) ≤ r. This is deterministic coarsening, not independent additive noise.

Given U, the treated success and failure probabilities (joint with treatment) are 1/4 and 1/4 + bU. Controls always fail and have mass 1/2 − bU. Both arms have probability at least 1/4. Changing b from 0 to 1/4 keeps the full observed law fixed but changes ATE from 1/2 to 2/3. Coarse.obstruction gives worst-case squared risk at least 1/144 for every sample size. Coarse.upper gives risk at most 1 for the zero estimator throughout the four-point class. The lower bound also applies to any larger class containing these examples with the same observation scheme. The rate contrast depends on the measurement model.
