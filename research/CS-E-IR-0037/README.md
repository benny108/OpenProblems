# BlitzRank on a transitive tournament with two-item queries

Bin Huang (@benny108), assisted by OpenAI Codex in derivation, writing and verification. AI-assisted research note pending independent review. [CS-E-IR-0037](https://boundlessresearch.github.io/OpenProblems/data/p/CS-E-IR-0037.json), [discussion #1440](https://github.com/BoundlessResearch/OpenProblems/issues/1440), [Boundless Research licence](https://github.com/BoundlessResearch/OpenProblems/blob/main/LICENSE).

## Result

For k=2, every hidden total order and every 1≤m≤n, the number of queries of the ascending in-reach, ascending out-reach scheduler in [Agrawal, Nguyen and Kiela, Algorithm 1 and Conjecture 63, pp. 36–37](https://arxiv.org/pdf/2602.05448) is at most

    n + (m−1)(3 floor(log₂ n)+1) + floor(log₂ n).

This gives the conjectured order for k=2. Indeed m log₂(n/m) ≤ n/ln 2, and for m≥2 we have m≤2(m−1). For m=1 the sharper n−1 follows directly and is already known. The argument below permits arbitrary tie-breaking among equal smallest sizes.

## Why the scheduler is a forest process

Orient comparisons from better to worse. Conceptually remove the unique root whenever the remaining comparison forest has one, stopping after m removals. These removals are bookkeeping and cost no queries. Start with isolated vertices. Maintain the invariant that reachability on the remaining vertices is the ancestor order in a rooted forest, and that each removed vertex precedes all remaining ones. No path between remaining vertices can run through a removed one.

A unique root reaches all remaining vertices, is resolved, and comes first among them by in-reach. Removing it exposes its child subtrees, preserving the invariant. With two or more components every remaining vertex is incomparable with a vertex outside its component. Thus all remaining vertices are unresolved. The minimum in-reach is the number already removed, and precisely the roots attain it. Each root's out-reach is its tree size minus one. The two queried vertices must therefore be roots of two smallest trees. Linking the losing root under the winner preserves the invariant. This proves the correspondence by induction, including runs with several consecutive cost-free removals. The procedure terminates because a query reduces the number of trees and a removal reduces the number of vertices.

## Amortization

For a link let a be the winner's current tree size and b the loser's. Call the link fast when a≤2b. Each fast win multiplies the winner's subtree size by at least 3/2. While that vertex survives, losing to another root and later being exposed cannot shrink its own subtree. Equivalently the recursive tree identity gives 2^f ≤ size² for the count f of fast wins at its root. Thus f≤2L+1 with L=floor(log₂ n).

For a slow link, b is the minimum and every untouched tree has size at least a>2b, because two smallest trees were chosen. The merged tree is also larger than 2b. Other links never decrease the minimum. Consequently in each interval without removals at most L slow links occur. This counts slow links across all winners in an interval and fast links across all intervals for one winner.

For precise accounting let Φ be the number of roots plus the number of surviving slow edges. A fast link reduces Φ by one. A slow link preserves Φ. Removing a unique root changes Φ by its fast child count minus one, at most 2L. Let s count slow links since the last removal, q all queries and d all removals. Initially Φ=n. The previous observations imply

    q + Φ ≤ n + d(3L+1) + s,      minimum size ≥ 2^s

by induction, since s≤L just before each removal. Apply this before the m-th removal, where d=m−1, the forest is nonempty and s≤L. This proves the displayed bound.

## Verification scope

Pairing.lean defines ordered link trees, free permutations of the forest, links constrained to two smallest trees and unique-root removal. Pairing.queries proves the finite bound for every such trace with fewer than m removals and a nonempty forest. The Lean 4.36.0 repository CLI check passed with propext, Classical.choice and Quot.sound. The mapping from the catalogue's reachability code to forest traces and the asymptotic simplification are paper proofs. This does not settle the uniform conjecture for larger arities. In particular a larger query may include non-roots and destroy the forest representation.
