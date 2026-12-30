# Screening and false discoveries in finite causal experiments

Bin Huang ([@benny108](https://github.com/benny108)) · [ORCID](https://orcid.org/0009-0003-6759-8393)

[Proposed formal statement #1969](https://github.com/BoundlessResearch/OpenProblems/pull/1969) for [TST-2](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0038.json). OpenAI Codex assisted with derivation, formalization and writing. The underlying question is credited to Boundless Research (boundlessresearchteam@gmail.com).

Target259.lean matches the statement proposed at e7682a9. Full259.lean proves its three conjuncts with Lean 4.36.0 and Mathlib. Compile Target259.lean to Target259.olean, include this directory in LEAN_PATH, then run Lean on Full259.lean. The local axiom audit of BR.solution reports propext, Classical.choice and Quot.sound. This is a proof against the proposed formulation, pending upstream review. CausalScreening.lean is the earlier independent treatment of two components.

## Sharp global-null inflation

For m candidates and k selected tests, let r=min(1,mα/k). A false report implies at least one marginal threshold crossing. The union bound gives r without independence. To attain it, for each label i choose a k-set containing i and give probability r/m to selecting this set with i the sole crossing. Assign the remaining mass to a fixed k-set with no crossing. Each marginal has size r/m ≤ α/k. All crossing outcomes produce a false report, including at saturation. For example, with 100 candidates, 5 selections and α=0.05 the worst-case probability is one. The construction allows dependence of screening and testing.

## Minimax frontier

Any randomized rule is a row-stochastic kernel supported on subsets of the screen. Maximize worst-alternative expected recall subject to FDR constraints for every model including the global null. Averaging recall with a prior and pricing FDR constraints gives the dual upper bound. Nonnegative elimination proves the reverse feasibility implication. The empty report handles a zero prior mass. A second elimination argument proves attainment of the minimum dual cost. The result is exact for finite experiments and does not fix a universal sample-size rate.

## Matched causal laws
Let U be a fair binary baseline variable and let natural treatment be X=U. Under the null Y=U. Under the alternative Y equals one if U=1 or if X=1 and an independent Bernoulli responder R equals one. Write q=Pr(R=0)<1. Both models yield X=Y=U observationally. Setting X to one versus zero changes the alternative population mean by (1−q)/2, whereas the null effect is zero. This is an example without observational overlap.

Screen for an empirical association by requiring both treatment groups and a positive difference of sample means. In n+1 independent observations the screen fails only for the two constant sequences, with probability e=2^(−n). Thus b=1−e is the common pass probability. Conditional on passing, validate on m independent baseline-zero units under do(X=1). Any response certifies the alternative. The probability of no response under the alternative is r=q^m. Under the null it is one. The available decisions are to report the causal association or abstain, with reporting forbidden on screen failure.

There is no loss from reducing observations to failure, pass without response, and pass with a response. On pass without response the conditional observational data have the same law under both hypotheses whenever the event has positive probability in both. On a response one can always report. With one candidate, null FDR equals type I error and alternative FDR is zero. Reporting with conditional probability p on pass without response costs bp under the null and gains brp in power. The largest feasible bp is min(α,b), including b=0. Thus the optimal missed fraction is

    e + max(b−α,0) q^m.

With no validation and b≥α this equals 1−α. With m=n and q=1/2 it lies between 2^(−n) and twice that amount for 0≤α≤1. Even with the same fixed causal effect, observational law and screen, the information allowed at stage two changes the rate. A naive report on every passing screen has null FDR b.

The causal interpretation is a paper argument. Lean proves the reduced experiment. The discovery criterion is distinct from effect-size estimation in the motivating [Jia and Chen study](https://arxiv.org/abs/2607.10755).
