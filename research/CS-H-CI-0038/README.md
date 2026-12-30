# Finite screening under FDR control

Bin Huang ([@benny108](https://github.com/benny108)) · [ORCID](https://orcid.org/0009-0003-6759-8393)

Partial work on [Boundless Research CS-H-CI-0038](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0038.json). The motivating study by [Jia and Chen](https://arxiv.org/abs/2607.10755) concerns Mendelian randomization. Here the objective is discovery recall, not mean squared error in effect estimation. OpenAI Codex assisted with derivations, Lean and writing.

## A causal example with matched observational laws

Let U be a fair binary baseline variable and let natural treatment be X=U. Under the null Y=U. Under the alternative Y equals one if U=1 or if X=1 and an independent Bernoulli responder R equals one. Write q=Pr(R=0)<1. Both models yield X=Y=U observationally. Setting X to one versus zero changes the alternative population mean by (1−q)/2, whereas the null effect is zero. This is an example without observational overlap.

Screen for an empirical association by requiring both treatment groups and a positive difference of sample means. In n+1 independent observations the screen fails only for the two constant sequences, with probability e=2^(−n). Thus b=1−e is the common pass probability. Conditional on passing, validate on m independent baseline-zero units under do(X=1). Any response certifies the alternative. The probability of no response under the alternative is r=q^m. Under the null it is one. The available decisions are to report the causal association or abstain, with reporting forbidden on screen failure.

There is no loss from reducing observations to failure, pass without response, and pass with a response. On pass without response the conditional observational data have the same law under both hypotheses whenever the event has positive probability in both. On a response one can always report. With one candidate, null FDR equals type I error and alternative FDR is zero. Reporting with conditional probability p on pass without response costs bp under the null and gains brp in power. The largest feasible bp is min(α,b), including b=0. Thus the optimal missed fraction is

    e + max(b−α,0) q^m.

With no validation and b≥α this equals 1−α. With m=n and q=1/2 it lies between 2^(−n) and twice that amount for 0≤α≤1. Even with the same fixed causal effect, observational law and screen, the information allowed at stage two changes the rate. A naive report on every passing screen has null FDR b.

## Verification scope

The self-contained Lean file proves the general finite multi-signal recall optimum under simultaneous FDR constraints (Screen256.sharp), the exact three-outcome optimum (Screen257.exactPower), the missed fraction (Screen257.missed) and the no-validation case (Screen257.noValidation). The causal construction and its reduction to the three outcomes above are paper arguments. The file uses the Mathlib environment of BoundlessResearch/OpenProblems. It does not settle rates for unrestricted causal estimators.
