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

## Fixed-demand remapping under dedicated virtual channels

For n candidate sites, enumerate injective placements of 256 actors,
discarding defective sites and thermally infeasible mappings. Assume a
polynomial placement test, explicit directed capacities and unit demands.
For each ordered demand find a widest path under its length and bridge
budgets. Dynamic programming stores the best bottleneck by endpoint,
length and bridge count. Cycles can be removed, so both bounds can be
capped at n−1. The length can encode stretch by multiplying the surviving
shortest distance by the stretch bound and rounding down. Reserve one
compatible VC per demand on every used edge. Since every route is simple,
the resulting dependencies are disjoint chains. Select the placement
minimizing the largest individual normalized load, breaking ties by total
congestion (the maximum summed load on any link).

For D positive demands the largest individual load at this choice is
at most the optimum congestion by comparison to the optimal paths at
their own placement. Summing over at most D contributions gives factor D.
Remap.select proves the finite optimization bound for nonnegative loads.
The Python path DP and complexity argument are external. Enumeration
takes at most n^256 placements times polynomial routing work. For directed
all-to-all D=65,280 is constant but very large. Neither runtime nor the
factor is a practical scalability claim. This does not settle the case
with a smaller fixed VC budget or a growing number of logical actors.

Run python3 remap.py for 72 small directed grid cases compared against
all admissible simple paths and placements. A separate two-demand example
has congestion ratio 99/50. Replacing 100 and 99 by m and m−1 makes
the ratio approach two. Thus the guarantee for two demands is sharp.

## Sharing channels without rerouting

Hub.lean proves acyclicity for a family of routes labeled by a hub.
On each route the integer distance to that hub decreases in unit steps
and then increases in unit steps, allowing either segment to be empty.
Rank an inward edge by negative tail distance and an outward edge by
positive head distance. Ranks strictly increase on every dependency.
Every shortest route in an undirected surviving graph qualifies for its
source hub. Thus a budget equal to the number of sources suffices even
with detours that are shortest in the surviving graph. A demand group
can instead use any common qualifying hub. This changes no link loads.

On a grid, if the routes are Manhattan shortest even after deletions,
two copies per directed edge suffice regardless of demand count. Label
by horizontal sign (choose either for pure vertical paths), reflecting
westbound x coordinates. In n rows the rank at tail (x,y) is (n+1)x
plus y for north, n−1−y for south and n for east. Hub.gridTurn verifies
strict increase for all allowed turns. The four clockwise two-edge paths
around a unit square are individually shortest and force a cycle with
one copy if all must be supported. This proves tightness for a prescribed
route family, not for the choice of one path per pair. The same rank
works for any horizontal-monotone path with no vertical reversal on
consecutive vertical edges. Consequently the fixed-actor approximation
also works with two VCs when each menu is restricted to Manhattan
shortest paths: impose the Manhattan length in the widest-path search.

Run python3 hub.py. On the 16 by 16 XY instance, dedicated, source and
dimension-order assignments use peak counts 1024, 240 and 1 respectively.
The two-copy construction passes directed cycle elimination on all 3,144
signed two-edge turns. The eight-edge ring around one missing site uses
two copies under greedy hub selection. Native channels count only if
available to the ordered bridge paths without additional dependencies.

## Exact budget decision

Search.lean includes the greedy lemmas and an executable search. Each
step consumes one available resource copy. Search fuel equal to the
total number of copies suffices because every witness uses a submultiset
of the budget. Escape.hardware proves both directions between acceptance
and a numbered slot assignment. Different demands may share a slot.
Every selected route is a subsequence of slots with strictly increasing
numbers. Escape.minimum proves a least feasible threshold for monotone
budgets when any feasible level exists, and Escape.missing rules out an
empty route menu at every budget. These results are about the static
order model. Generating the legal route menus is external.

Run python3 compare.py with Lean and Mathlib available. It compares
11,178 decisions for three resources with total budget at most four
against both the memoized Python solver and independent enumeration
of copy assignments followed by directed cycle elimination.

### Joint decision procedure

In Full.lean, Design.robust tests each defect scenario separately. Enumerate legal placements and path choices first. Keep a plan only when its maximum bridge count is within budget and the very same paths fit the channel order and all capacity and temperature rows. A zero slope requires nonnegative slack. Every other row supplies a rational upper endpoint. A scenario takes the union over feasible plans and the adversary takes the intersection over scenarios. Restrict to nonnegative rates. Empty plan lists fail even at zero. Panel.loss exhibits arbitrarily small normalized cut bounds with strictly positive bridge capacity. These are finite-model results, conditional on complete input enumeration.

### Extracting the robust frontier

Run python3 check_frontier.py for 49,152 finite threshold comparisons with
direct copy assignment and row evaluation. The four plans include a cyclic
dependency, a repeated link, zero thermal slope and a native-only option.

For fixed temperature and hop bound, frontier.py computes each eligible
plan's least extra-copy budget and exact rate ceiling once. Sweep the
distinct budgets in increasing order. After processing all events at k,
each scenario retains its best ceiling among plans feasible at k, because
extra copies never invalidate an order. Their minimum is attainable with
the returned plan indices and slot witnesses, and a larger rate fails in
a minimizing scenario. Only strict improvements survive. No output means
infeasible even at zero. Infinity denotes an unbounded rate. Supply integers
or Fractions, all traversed capacities, and a common extra-copy increment.
This Python extraction is checked separately from the Lean decision theorem.
