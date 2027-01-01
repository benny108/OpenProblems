# CS-A-ARCH-0027 independent theorem check

Bin Huang (ORCID 0009-0003-6759-8393), assisted by OpenAI Codex.

[DraftContract.lean](DraftContract.lean) states a closed proposition independently of the solution. It imports the official reserve definitions and specifies the output law directly. [DraftCheck.lean](DraftCheck.lean) proves it using the [PR proof](https://github.com/benny108/OpenProblems/blob/b11dbbe034bc0ffee3c010b8607c0cbb174ee874/proofs/CS-A-ARCH-0027/Proof.lean), included unchanged as Import393.lean.

The batch reward is the number of hits. Any maximum-hit assignment dominates the bounded auction on every batch, so the same additive guarantee holds. The exact matching variant can cost more than the auction.

This is a proposed mathematical check, separate from the repository comparator. It does not replace the official target or certify runtime or model access costs. Any tie-breaking rule must depend on the visible batch alone, independently of the hidden slot.

With Lean 4.36.0 and the repository Mathlib environment, hydrate the reserve module from site/data/p/CS-A-ARCH-0027.json (leanSources) as in tools/prepare_comparator.py. Make the compiled module and this directory available on LEAN_PATH. Run from this directory in order.

```sh
lean -o DraftContract.olean DraftContract.lean
lean -o Import393.olean Import393.lean
lean DraftCheck.lean
```

The checked theorem uses only propext, Classical.choice and Quot.sound.
