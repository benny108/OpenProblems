# Conditional sensitivity bounds with profile-specific odds

Bin Huang · ORCID 0009-0003-6759-8393 · OpenAI Codex assisted with derivation and verification.

[CS-H-CI-0106](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0106.json) builds on [interaction-specific Rosenbaum bounds](https://arxiv.org/abs/2004.00766). For units i, let aᵢ and bᵢ be positive treatment odds at opposite ends of an unobserved covariate. Under a logistic interaction they can be exp(ηᵢ) and exp(ηᵢ+γ+δxᵢ). Allow each unit its own hidden value. The odds interpolate between the endpoints, in either order. A log-linear interpolation traces the same interval as the affine parameterization in the proof.

Under independent Bernoulli assignment conditional on covariates, the probability of a treated set S is proportional to the product of its odds. Conditioning on the observed treatment count in each matched stratum restricts S to a nonempty family A. For any fixed statistic f, its conditional expectation is the sum of f(S) times these products divided by the sum of products. A rejection indicator gives an upper tail probability.

Matched.interaction proves that a binary endpoint assignment attains the largest conditional expectation. At any starting vector with value t, the weighted sum for f−t is zero. This polynomial is affine in each coordinate separately. Move each coordinate to the endpoint that does not decrease this polynomial. The denominator stays positive, hence the final expectation is at least t. Taking the best of the finite endpoint vectors gives a simultaneous maximizer across all admissible starting vectors for this fixed statistic.

## Conditioning and strict improvement

Matched.condition starts with independent assignment probabilities w/(1+w). For a treated subset S, the joint probability equals its odds product divided by the common product of (1+w) over all units. Every nonempty family has positive probability and this common factor cancels under conditioning. Matched.conditionalSharp applies the endpoint argument directly to these conditional expectations. Negating the statistic gives the corresponding lower bound.

For one pair conditioned on exactly one treatment, let U be the larger endpoint odds of the focal unit and L the smaller endpoint odds of the other unit. Matched.pairSharp gives the greatest conditional probability of treating the focal unit as U/(U+L). Compared with the conventional Γ/(Γ+1) for a valid uniform Γ≥1, Matched.tighter shows strict improvement exactly when U<ΓL. For example, if both units have odds ranging from 1 to 2 and the study-wide Γ is 4, the sharp pair bound is 2/3 instead of 4/5.

The construction assumes freely varying unit-level latent values with fixed endpoint profiles. It does not optimize over unknown shared interaction coefficients or guarantee polynomial running time. The logistic reparameterization is a paper argument. The Lean proof works directly on the odds scale.
