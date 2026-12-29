# Fair OP-A2 · Passive comparisons and group-fair document ranking

Bin Huang (@benny108). OpenAI Codex assisted with formulation, mathematical derivations, Lean implementation, verification and drafting.

[Catalogue problem](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0024.json) · [Statement under review](https://github.com/BoundlessResearch/OpenProblems/pull/1630) · [Full.lean](Full.lean)

## Result and scope

The file proves the exact Lean proposition proposed at [68a768ff](https://github.com/benny108/OpenProblems/blob/68a768ffb61e36cb9ca93987713cda4221298554/formalizations/CS-J-FAIR-0024/Statement.lean). The catalogue leaves the statistical experiment open. The theorem concerns balanced pools, passive independent uniform ordered pairs sampled with replacement, reciprocal noisy preferences and attention-weighted Borda utility. The [model notes](https://github.com/benny108/OpenProblems/blob/68a768ffb61e36cb9ca93987713cda4221298554/formalizations/CS-J-FAIR-0024/README.md) explain the choices and related work. The proof makes no claim about general logging distributions, adaptive comparisons or arbitrary ranking utility.

For K = kg displayed positions, N = Km documents, m and g at least two, and n positive observations, write D = N floor(log₂ m). Let R be min(1,D/n). The squared expected utility gap has minimax order R. The constants in the file are 1/1,048,576 and 9,437,184. They are loose. The square is outside the expectation. The lower bound holds even with an exactly fair comparator that is globally optimal among all policies. The upper bound holds against every policy satisfying the same fairness tolerance as the learner.

## Lower bound

1. In each block, one hidden index identifies a preferred document. Pairwise win probabilities are one half plus δ times the difference of the two preference indicators. A cyclic shift achieves exact group balance at each rank and displays only preferred documents. The gap is δ times the expected missing fraction of attention. See `oracleFair`, `oracleOptimal` and `regretIdentity`.
2. Changing a single hidden index affects only comparisons touching one of two documents. The quadratic comparison in `Lower.transfer` propagates a bound on changes of expectation for any statistic in [0,2]. The per-observation factor is at most B = 1 + 128δ²/N by `Lower.localDrift`.
3. For a document's expected attention H, changing one coordinate from key a to key b gives m H(b) ≤ (m + m²/8) H(a) + 4(Bⁿ − 1). The tuning in `Lower.tune` gives 32(Bⁿ − 1) ≤ m and R ≤ 65,536δ². Injectivity ensures each document gets at most two units of attention. Total attention is K.
4. Averaging uniformly over all hidden indices preserves the distribution under redrawing any coordinate. Summing the inequalities and using the attention budget yields a key with expected preferred attention at most 3K/4. Hence the gap is at least δ/4. See `Lower.redraw`, `Lower.scarce` and `Lower.fullLower`.

## Upper bound

1. Count wins W for a document when sampled first. Its mean is n times its Borda score divided by N. Select a fair policy within one unit of the optimum of m times the expected attention-weighted sum of counts. `Upper.learn` establishes existence by classical choice. This is a statistical result without an efficient implementation guarantee.
2. A fixed comparator has unbiased empirical utility after scaling. For the data-dependent learner only the positive estimation error needs control. For each document, subtract (η + 40η²) times the expected count from ηW. A rational power potential of this balance has expectation at most one by `Upper.expectedWealth`. The power estimates adapt Bin Huang's supporting proof for [CS-J-FAIR-0032](https://github.com/BoundlessResearch/OpenProblems/pull/1435).
3. The pointwise inequality in `Upper.cap`, the total attention K and the per-document bound two control adaptive selection without a union bound over rankings. For η in (0,1/128], `Upper.risk` yields ηn times the expected gap at most 5N(floor(log₂ m)+1) + η + 40η²n.
4. When n ≥ D choose an integer t with n ≤ t²D ≤ 4n and take η = 1/(128t). For n < D use bounded utility. See `Upper.optimize` and `Upper.fullUpper`.

## Verification

The standalone file imports only Init. Run `lean Full.lean` with Lean 4.36.0. The final declaration is `BR.solution`. Local checks reported only propext, Classical.choice and Quot.sound. The statement PR and the supporting proof have separate verification scopes. The proof awaits an upstream curated target before submission through the proof pipeline.
