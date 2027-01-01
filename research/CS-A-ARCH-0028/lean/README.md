# CS-A-ARCH-0028 independent theorem check

Bin Huang (ORCID 0009-0003-6759-8393), assisted by OpenAI Codex.

[TreeContract.lean](TreeContract.lean) states a closed proposition independently of the solution. It imports the official reserve definitions and specifies the output law directly. [TreeCheck.lean](TreeCheck.lean) proves it using the [PR proof](https://github.com/benny108/OpenProblems/blob/bf2ea92cf72829a42b6117424720ada7f758d692/proofs/CS-A-ARCH-0028/Proof.lean), included unchanged as Match395.lean.

The batch reward is the sum of accepted lengths. Every maximizing permutation dominates the identity and the witness used by the convergence theorem. The bound uses the entire path alphabet and can be loose. The original proof also allows smaller reward-equivalence alphabets.

This is a proposed mathematical check, separate from the repository comparator. It does not replace the official target or certify runtime or model access costs. Any tie-breaking rule must depend on the visible batch alone, independently of the hidden slot.

With Lean 4.36.0 and the repository Mathlib environment, hydrate the reserve module from site/data/p/CS-A-ARCH-0028.json (leanSources) as in tools/prepare_comparator.py. Make the compiled module and this directory available on LEAN_PATH. Run from this directory in order.

```sh
lean -o TreeContract.olean TreeContract.lean
lean -o Match395.olean Match395.lean
lean TreeCheck.lean
```

The checked theorem uses only propext, Classical.choice and Quot.sound.
