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

## An exact family with no positive uniform throughput fraction

Take a defect-free 16 by 16 mesh. Columns 0–7 use one vendor, 8–15
another. Full-duplex directed capacity is one except at the central cut,
where each direction has capacity b in (0,1]. A simple path may cross
at most one bridge. Assume fluid steady state, independent directions,
and no endpoint bottleneck. For a fixed placement with linear hotspot
temperatures T_i(r)=a_i+d_i r and feasible idle temperatures, impose
h=min_i (Tmax−a_i)/d_i over positive slopes. Thus r≤h. This family
can realize any positive h with one active hotspot. This fixed-placement
calculation does not optimize the placement itself.

All-to-all sends r units per ordered pair. There are 128² left-to-right
pairs, so 16384r ≤ 16b. XY routing attains min(h,b/1024). Each directed
horizontal edge after column j carries (j+1)(15−j)16 demands in its
direction and vertical loads have the same formula. The maximum is
1024 and channel rank increases along every route. The homogeneous
unconstrained optimum is 1/1024 by the same cut. The retained fraction
is exactly min(1024h,b).

For all-reduce, use unit-volume vectors and an exact sum with one vector
of information required in each direction across the cut. For example,
fix all but one input on the other side and vary it over a finite field
vector space. The output distinguishes every value, forcing that much
communication in a fixed-length protocol. Thus r≤16b. Stripe each vector
into 16 parts. One spanning tree per stripe crosses in its own row,
with reduction to the root followed by broadcast. Each directed internal
load is at most one per vector and bridge load is 1/16. Use independent
tree channels with upward dependencies before downward dependencies,
and buffer at endpoints between phases. For b≤1/16 this attains min(h,16b).
An unconstrained homogeneous panel sustains at least one vector per unit
time by a single tree. Consequently the retained fraction is at most
16b. Both collectives can lose arbitrarily close to 100% even on connected
panels if bridge rates lack a positive lower bound.

Cut.lean checks the aggregate cut inequalities and the striped rate
criterion. Run python3 mesh.py to check the actual 65,280 ordered routes,
16 spanning trees and 425 pairs of thermal caps and bridge capacities.
