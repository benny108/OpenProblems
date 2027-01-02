# Static bridge channel synthesis

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
Partial result for [CS-A-ARCH-0045](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0045),
motivated by [Toward Panel-Scale AI Systems](https://arxiv.org/abs/2612.48458).

Each demand supplies candidate sequences of directed channel resources after
filtering by defects, protocol compatibility, bridge count and stretch.
A resource e has n(e) freely assignable compatible copies and k additional
escape copies. The model requires a static route per demand and an acyclic
union of consecutive hold/request dependencies. Native protocol dependencies
must not be omitted if present. This is an ordering certificate, not a
necessity theorem for all adaptive or buffered protocols.

A topological order of channel copies spells a word containing a candidate
from each group as a subsequence, with each letter used at most n(e)+k
times. Conversely each occurrence defines a distinct copy and all dependencies
point forward. Copies may be shared across demands. The theorem Escape.residual in
Greedy.lean proves the residual step: on reading a letter, consuming every
matching route head simultaneously preserves feasibility of the suffix.
An unused first letter can be deleted, so branching on current heads suffices.
Memoize remaining budgets and residual demands, then binary search k.
Repeating the whole alphabet once per hop of the longest shortest candidate
suffices. A demand without a candidate cannot be repaired by extra copies.

Run python3 escape.py for 4,374 comparisons to independent copy assignment
and directed cycle elimination. Eight clockwise two-hop demands on an
eight-edge ring force two copies per resource as a uniform budget with
no native credits. One copy makes a directed cycle, and a second occurrence
of the first edge closes the last route. Removing one demand permits one
copy. This is a synthetic dependency example. The search is exponential
and does not address thermal placement yet.
