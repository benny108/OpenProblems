# BlitzRank on a transitive tournament with arbitrary query sizes

Bin Huang (@benny108), assisted by OpenAI Codex in derivation, writing and verification. AI-assisted research note pending independent review. [CS-E-IR-0037](https://boundlessresearch.github.io/OpenProblems/data/p/CS-E-IR-0037.json), [Boundless Research licence](https://github.com/BoundlessResearch/OpenProblems/blob/main/LICENSE).

## Adjustable growth threshold for top-m queries

[Multiscale.lean](Multiscale.lean) proves Growth.multiscale. Let L = floor(log₂ n), m ≤ n, a ≥ 2, n < a^l and 2a < k. A valid budget for every hidden order is

    floor((n l + m (2a L + k)) / (k − 2a)).

Growth.sparseRanking gives qk ≤ 4nl if 4a ≤ k and m(2aL+k) ≤ nl. For example, n = 2^1024, k = 256, m = n/1024, a = 64 and l = 171 give a budget of about 2.34n, compared with 4.02n from scaledWidths. This arithmetic example compares upper bounds only.

In a flat round, group queried subtrees by dyadic level. Among items at one level, the first in hidden order whose size grows by less than a factor a covers the remaining suffix at that level. Disjointness bounds this suffix by 2a items. The spread of the levels telescopes until a new position resolves. Each item can grow by a factor a at most l times. Unlike variableBudget, the denominator here does not subtract a multiple of log n.

This is a partial bound with local repository checks and a separate normalized definition import. It does not establish the full conjecture or carry official comparator validation.

## Uniform logarithmic query bound

[UniformLog.lean](UniformLog.lean) proves Growth.uniformLog. For all 2 ≤ k ≤ n and m ≤ n there is a single query budget q valid for every transitive tournament of size n, with qk ≤ n(12L+16), where L = floor(log₂ n).

Growth.scaledWidths gives the more precise budget floor((nL + m(L+k−1))/(k−1)). Within a round with no new resolutions, two queried items at the same level cannot both keep their level. Their disjoint subtrees merge under the better item, promoting it. Consequently the number of unchanged items is at most the difference between the maximum queried level and the previous floor, plus one. The maximum becomes a valid new floor. Summed level gains and floor increases therefore pay k−1 units per round. Combining this estimate with variableBudget for k ≥ 4(L+2) gives the uniform theorem.

The estimate still loses a factor of order log k for full rankings and does not achieve the conjectured top-m dependence in general. Local repository validation and a separate import of normalized portal definitions passed. No official comparator result is claimed.

## A query bound including binary comparisons

[PhaseBudget.lean](PhaseBudget.lean) proves Growth.smallWidths for every k ≥ 2 and m ≤ n. With L = floor(log₂ n), the executable procedure stops within nL + m(L+1) queries. For full rankings this gives 2nL + n, matching the conjectured order for each fixed width. The estimate alone does not provide a uniform improvement as k grows or the sharp dependence on small m.

The potential sums the integer logarithms of inclusive subtree sizes over all vertices. Each newly resolved position also contributes L+1 credits. An auxiliary lower bound d on the levels selected in a flat round can reset at each resolution. In a flat round, either some selected level exceeds d and phaseInterval raises the floor for the next flat round, or two equal-level disjoint subtrees merge and promote at least one vertex. Thus each query costs at least one credit. Before stopping fewer than m positions are resolved and d ≤ L. The local checker and separate normalized import passed. Official comparator validation remains outstanding.

## Ordering across rounds with no new resolutions

[PhaseOrder.lean](PhaseOrder.lean) extends FullRanking.lean. Forest.phaseInterval applies for every query width. Suppose i < j and the number resolved before round i equals the number resolved after round j. Then every item queried at i has pre-query out-reach at most that of every item queried at j, measured before its own query. Equality is allowed.

For the one-step lemma Forest.phaseOrder, a surviving minimum-depth item either was outside the query and obeyed the secondary sort key, or was inside and must now reach every queried item. Otherwise it would have a new strict predecessor in addition to all previously resolved items. Monotonicity of both reach counts extends the comparison across intervening rounds. This permits charging increases in dyadic size classes across a phase. PhaseBudget.lean above uses this comparison to bound the total number of queries. Both local checks passed, without official comparator validation.

## Full rankings at larger query widths

[FullRanking.lean](FullRanking.lean) extends AllWidths. Let L = floor(log₂ n). For 2(L+2) < k ≤ n, Growth.fullRanking proves termination for m=n within floor(n(3L+5)/(k−2(L+2)))+1 queries. For k ≥ 4(L+2) this gives O(n log n / k). The conjectured full-ranking rate still requires saving a factor of order log k in this estimate.

Growth.variableBudget keeps the exact positive denominator k−a(t+1) when rearranging growthBudget. It applies to every m ≤ n with a ≥ 2, n < a^l and n ≤ 2^t. Both results passed the local repository checker and a separate import of notation-normalized portal definitions. This is partial progress without official comparator validation.

## Uniform bounds without restricting k to powers of two

[AllWidths.lean](AllWidths.lean) proves two results for the executable transitive scheduler, from the empty edge list. They hold for all integer widths 2≤k≤n and every hidden total order.

* **Growth.allWidths** gives a budget of floor(49n/k) whenever n≤k² and m²k≤n². For example, when n=k² one may request up to floor(k^(3/2)) items.
* **Growth.powerRegime** gives a constant C for each pair of positive integers c,d. If n≤k^c and m^d k≤n^d, there exists a budget q with qk≤Cn that works simultaneously for every hidden order. The constant depends only on c,d. The proof gives a very large constant for the small-width case.

For the first result, widths below 256 use the visit estimate with m−1≤17(k−1). Otherwise set s=floor(log₂(k)/4) and b=2^s. Then b⁴≤k<(2b)⁴. The growth estimate below applies with a=b, L=12 and T=8(s+1), using mb²≤n and T+1≤7b.

For the general result write w=4d and A=wc. Set s=floor(log₂(k)/w). If s<2A+2 then n is bounded by B=2^(wc(2A+2)), and the finite visit estimate gives a common budget 4B²+1. For larger s, choose b=2^s. Then b^w≤k<(2b)^w, mb⁴≤n, and n<2^(A(s+1))≤b^(2A). Taking a=b, L=2A and T=A(s+1) satisfies both growth inequalities. This yields a budget floor((8A+1)n/k) in the large-width branch.

The file includes the earlier executable derivation. Both new results passed a standalone Lean 4.36.0 check and a second local check importing the normalized catalogue definitions separately. This formally establishes the polynomial regime discussed below. The condition on m excludes full rankings, and the general conjecture remains open here.

## End-to-end bound beyond one query width

[Reach.lean](Reach.lean) proves **Growth.family** for every integer s≥2, b=2^s, k=b⁴, n=b⁸ and m≤b⁶. Starting with no comparisons, the [catalogue scheduler](https://boundlessresearch.github.io/OpenProblems/data/p/CS-E-IR-0037.json) stops within **37k** queries for every hidden total order. Since n=k² and m can reach k^(3/2), this verifies the conjectured order for a family with unbounded m/k.

More generally **Growth.beyondWidth** gives floor(n(4L+1)/k) queries for m≤n, k≤n, integers a≥2, n<a^L, n≤2^T, 2a(T+1)≤k and ma(T+1)≤nL. The family uses a=b, L=9 and T=8s. The unrestricted conjecture is still open here.

This standalone file includes the preceding executable proof and connects the suffix calculation below to actual executions. Equal in-reach gives disjoint descendant sets by the forest property. Ordering selected items by true rank gives inclusion of the old suffix union in the new subtree. Growth.roundSlow bounds the number of slow visits in a round by the resolved-count increase plus one, multiplied by a(T+1). Growth.fastTotal counts multiplicative subtree expansions over each item's history. Growth.growthBudget combines them without assuming external visit records. Thus the scheduler correspondence for this bound no longer requires the paper-only step mentioned in the earlier notes.

Checked locally under Lean 4.36.0 both standalone and with an independent import of the extracted scheduler through stopsWithin, using Nat notation and expanded bijectivity. This remains a local proof of a restricted regime.

## End-to-end bound for m ≤ k

[Budget.lean](Budget.lean) proves **Forest.topAtMostWidth** for the executable transitive scheduler, starting from an empty comparison list. Whenever 2 ≤ k ≤ n and 1 ≤ m ≤ k, the Boolean stopping predicate holds within **floor(7n/k)** queries for every hidden total order. The theorem needs no external forest, trace, accounting or termination assumptions. This proves the requested order of growth in this regime since n/k ≤ (n−1)/(k−1). The unrestricted Conjecture 63 remains open here.

There is also an explicit finite guarantee for every m≤n. **Forest.finiteBound** proves termination within any q such that

    q k(k−1) > 2[n((m−1)+(k−1)) + k(m−1)].

Assume instead that stopping fails through round q. Every one of the q queries then has exactly k participants, since querying all remaining items resolves the entire list. Their local ranks are distinct and below k, hence permute 0 through k−1. The same visits can be listed in time order per item or grouped by round. The transpose lemma proves these lists agree up to permutation. Combining the per-item inequalities and summing the increases in the resolved count gives the reverse weak inequality. For m≤k it implies (q+1)k≤7n, contradicting q=floor(7n/k).

Check the standalone file with Lean 4.36.0. The scheduler definitions through stopsWithin were compared with the [catalogue source](https://boundlessresearch.github.io/OpenProblems/data/p/CS-E-IR-0037.json) with Nat notation and the definition of bijectivity expanded. A second local build imported those extracted definitions separately. These checks concern an executable mirror in its own namespace. No official whole-target comparator verification is claimed.

The sections below describe earlier intermediate files. Budget.lean now closes the visit-list and rank-permutation steps for the finite estimate above. The other asymptotic regimes still rely on the paper arguments indicated there.

## From the executable scheduler to visits

[Advance.lean](Advance.lean) includes the stopping and forest proofs and connects the actual query selection to the per-item hypotheses of the repeated-visit estimate.

**advance** shows that a selected item's old in-reach is at most the number resolved after the query. This step only needs sound comparisons. If some vertex remains unresolved, choose an unresolved vertex of least in-reach. Every strict predecessor is resolved. Choose a vertex of least in-reach among those incomparable with the first. Its strict predecessors are comparable with the first by minimality and must precede it, so they too are resolved. These two witnesses cannot both have been queried. The unselected witness was already unresolved before the round. Its old in-reach was at least that of every selected vertex by the ordering, and all of its old strict predecessors are now resolved. In particular **stopNext** proves termination after this round when a selected item's old in-reach is at least m, for m≤n.

**gain** adds the old resolved count to the selected item's zero-based local outcome rank. These two disjoint sets of predecessors give a lower bound on its new in-reach. Reachability persists, so **revisit** bounds this sum by the resolved count after any later visit. **history** checks the full per-item validity predicate for every increasing list of nonterminal visits. The separate double-counting argument still requires assembling the same visits by query and proving the local ranks form a permutation.

## Stopping and exact output

[Stop.lean](Stop.lean) includes the forest proof below and verifies four additional facts for the catalogue scheduler on transitive inputs. The definitions through step match the catalogue after the same notation expansions. All indices are zero-based.

* **threshold** proves that for m ≤ n the stopping test succeeds exactly when at least m vertices are resolved. If a resolved vertex y comes after x in key order, y cannot strictly precede x in reachability because strict precedence increases in-reach. So x reaches y. The forest property then makes x comparable with every vertex. Hence all resolved items form a prefix.
* **outputCorrect** proves that at every stopping round the element in each position i of the returned prefix has hidden rank i. A resolved item has smaller hidden rank than every item after it. By induction, earlier positions already realize all smaller indices. Bijectivity supplies the item of rank i, which cannot occur later or earlier.
* **persistent** proves that the resolved count never decreases. Every old comparison persists.
* **lastBatch** proves that when at most k items remain unresolved, a single further step suffices for every requested prefix. Every pair either includes an already resolved item or occurs together in that final query.

These are correctness and final-round results. A uniform bound on the number of earlier rounds remains open.

## Forest invariant for the actual selection rule

[Forest.lean](Forest.lean) checks the structural premise used below. Its standalone definitions from TransitiveTournament through step match the [catalogue source](https://boundlessresearch.github.io/OpenProblems/data/p/CS-E-IR-0037.json) after expanding bijectivity and spelling ℕ as Nat. The file uses its own namespace and imports Init. It does not import the curated target or assert the whole conjecture.

For every number of steps from the empty comparison list, **booleanForest** proves that if x and y can both reach z, then x reaches y or y reaches x. This is the ancestor-chain characterization of a forest order. **ancestorResolved** shows that every predecessor of a resolved item is comparable to every item. These claims also hold along any prefix before the stopping test succeeds.

The proof connects the Boolean bounded search to finite paths by increasing hidden rank. Strict ancestors have strictly smaller in-reach. The insertion sort, filter and take therefore put each ancestor of a queried item either in the query or among the resolved items. Every new path using a disclosed edge has a first and last such edge. Its starting vertex is consequently queried or already resolved. For two new paths to the same item, their starts are comparable by the query or by prior resolution. For one old path and one new path, compare the old start to the last disclosed endpoint using the old forest property. This proves the invariant by induction, including mixed queries.

The remaining formal gap is to extract the depth and visit records from these executions and prove the desired uniform query estimate for all parameters. The earlier files below remain standalone.

## Amortizing the root depth across queries

For the same transitive scheduler let q=Q−1 omit the last query. Choose integers a≥2, n<a^L and T=floor(log₂ n). Then

    q k ≤ nL + 2a [q + m(2T+1)].
    If 4a ≤ k, then Q k ≤ n(2L+1) + 4am(2T+1).

The coefficient multiplying q on the right is independent of n. The earlier suffix estimate has a smaller m term in many cases. One can take the minimum of the applicable bounds. This calculation concerns the cost of a sequence of queries, without resolving Conjecture 63 for arbitrary parameters.

Use the residual forest described below. Within a query, separate participants by their old depth and the dyadic interval [b,2b) of their old inclusive subtree size. At equal depth these old subtrees are disjoint. A participant with s members of its group at or after its outcome position gets a subtree of size at least sb. Consequently at most 2a visits in a group fail to multiply their old size by a. All other visits total at most nL by monotonicity along each item's history.

Suppose the resolved prefix advances by h after the query. There are at most h occupied positive depths by the prefix argument, contributing at most h(T+1) groups. At depth zero let u and v be the least and greatest selected dyadic indices. This contributes at most 1+v−u groups. When h=0, the query cannot have included every root, since that would leave a unique root. It therefore combined k smallest root trees. Each untouched tree and the newly joined tree have size at least the largest selected size. Thus the next u is at least the current v. A positive advance allows a reset to zero.

The sum of v−u over a run between resets is at most T, including the query causing the reset. There are at most m runs because total advance before the terminal query is at most m−1. Hence the group count is at most q + mT + (m−1)(T+1). Multiplying by 2a and adding the fast visits proves the first inequality. Absorb 2aq into qk/2 and use k≤n for the last query.

[Phase.lean](Phase.lean) checks the minimum update, the interval sum with resets, disjoint subtree counting, and the combined finite inequalities. The correspondence of its visit lists and phase hypotheses to the catalogue scheduler is a paper argument.

## A depth bound without size buckets

Use the [BlitzRank transitive scheduler](https://arxiv.org/pdf/2602.05448) and let q=Q−1 omit the last query. For integers a≥2, n<a^L and n≤2^T, we obtain

    q k ≤ n L + (m+q) a (T+1).

Together with the size-bucket result below this permits the smaller of a(T+1) and La². When 2a(T+1)≤k and ma(T+1)≤nL, the new estimate gives Qk≤(4L+1)n. For example, n=2^32, k=8192, m=2^23, a=64, T=32 and L=6 give Qk≤25n. Here the depth coefficient is 2112, while the size-bucket coefficient with the same a,L is 24576 and exceeds k. This is a parameter-specific improvement. In particular, this does not settle full rankings uniformly.

### Suffix calculation

At a single old depth in a single query, order participants by the newly revealed preference. Let W be the total size of their disjoint old inclusive subtrees, and S the number whose new subtree size is strictly less than a times the old size. We call such a visit slow. For any suffix the same notation refers just to that suffix. Each participant's new subtree contains the entire old union for the suffix starting there.

For every integer t≥0 we claim

    2^t S ≤ aW + 2^t at.

At t=0, each slow visit contributes at least one unit to aW. For the step to t+1 use a second induction on suffix length. If W≤2^(t+1), double the bound for t and absorb the extra aW into 2^(t+1)a. Otherwise remove the first participant and apply the t+1 inequality for the shorter suffix. If that participant was slow with old size x, then ax exceeds its new subtree size, which is at least W>2^(t+1). Its contribution to aW therefore pays for the additional unit of S scaled by 2^(t+1). A fast participant needs no payment.

Taking t=T gives S≤a(T+1) since W≤n. The sum of counts of occupied depths is at most m+q by the resolved-prefix argument below. Fast visits still contribute at most nL by multiplicative growth. Summing proves the bound.

[Suffix.lean](Suffix.lean) proves the suffix inequality, depth estimate, aggregate bound and absorption step under the stated visit and subtree hypotheses. It is a standalone file. The correspondence from the catalogue execution to those hypotheses remains a paper proof.

## Beyond one query width by counting subtree growth

For the transitive scheduler of [BlitzRank, Conjecture 63](https://arxiv.org/pdf/2602.05448), take integers a ≥ 2 and L with n < a^L. Let Q count all queries and q = Q−1. Then

    q k ≤ n L + (m+q) L a².

In particular if 2 L a² ≤ k and m a² ≤ n then **Qk ≤ (4L+1)n**. For example take t ≥ 5, k=t⁴, n=t⁸ and m≤t⁶. Choosing a=t and L=9 gives Q≤37n/k, even though m/k can reach t².

More generally fix C≥1 and ε>0. For k≤n≤k^C and m≤n/k^ε this gives Q=O(n/k) uniformly in the three sizes. Indeed, set β=min(ε/2,1/4), a=floor(k^β) and choose L>2C/β fixed. For large enough k we have a≥k^(β/2), so n<a^L. Also a²≤k^ε and 2La²≤2L√k≤k. The finitely many smaller sizes can be absorbed into the constant. The restriction on m still excludes general full rankings.

### Proof

Use the residual forest and prefix argument below. Omit the last query. All q counted queries have k items. If a counted query peels h positions before the next one, its selected vertices have old depths at most h. These h values sum to at most m−1.

For a selected vertex, record its inclusive residual subtree size immediately before and immediately after the query, before peeling. Call this visit fast if the latter size is at least a times the former. Descendants persist by transitive closure and cannot be peeled ahead of the vertex itself. Sizes thus compound between visits. Each vertex has at most L fast visits, since sizes begin at least one and never exceed n.

Within a query group selected vertices by old depth and old size interval [b,ab), for b=1,a,...,a^(L−1). There are at most (h+1)L groups. Read each group in the revealed outcome order. Its old subtrees are disjoint because their roots had equal depth. A vertex with s group members in its suffix, including itself, now reaches their entire union, of size at least sb. If s≥a² this is at least a times its own old size. Thus at most a² visits per group can be slow. Summing fast and slow visits proves the bound. Under the two additional inequalities, move qLa²≤qk/2 to the left and restore the terminal query.

[Growth.lean](Growth.lean) checks the disjoint-subtree calculation (fromSubtrees), double counting (budget) and finite corollary (uniform). [Prefix.lean](Prefix.lean) supplies the predecessor argument. Translating the catalogue's graph execution to these hypotheses and the asymptotic specialization are paper deductions. The files are individually checkable with Lean 4.36.0.

## A smaller uniform bound via repeated visits

For the transitive scheduler in [Algorithm 1 and Conjecture 63](https://arxiv.org/pdf/2602.05448), write Q for the total number of queries. For 1 ≤ m ≤ k ≤ n and k ≥ 2 we obtain **Qk ≤ 7n**, improving the earlier 22n bound on Q(k−1) below. More generally, putting q = Q−1,

    q k(k−1) ≤ 2[n(m+k−2) + k(m−1)].

This uses only the primary in-reach ordering. It gives a uniform linear bound on Qk whenever m/k is bounded. It leaves the full conjecture for unrestricted growing m/k open.

### Query progress

Use the forest argument below to peel the unique-root prefix. A query is made only with at least two residual trees, so all residual vertices are unresolved. Omit the terminal query. Every counted query has k participants and a nonempty outside set, since querying all remaining vertices would finish. Let b and a be the peeled prefix lengths before this query and before the next one. Thus b ≤ a ≤ m−1.

For a selected vertex of old residual in-reach p, each outside vertex has residual in-reach at least p by the ordering. Follow outside predecessors backwards until reaching an outside vertex with no outside predecessor. In-reach strictly decreases along this walk. At its end at least p predecessors are selected. Thus p ≤ k. For each i < p at least one selected predecessor has zero-based outcome rank j ≥ i. After the query, participant i therefore precedes this outside vertex and by transitivity the original outside vertex. This holds for every outside vertex, so the first p participants now form a resolved prefix. In particular b+p ≤ a.

### Counting repeated appearances

Each visit at outcome rank r certifies at least b+r permanent predecessors. At this item's next counted visit its total old in-reach is at most that visit's a by the preceding paragraph. Thus b+r ≤ a_next. For an item visited h times, summing these inequalities over the first h−1 visits and allowing k−1 for the last rank gives

    sum of ranks ≤ m−1 + k−1 + sum over visits 2,...,h of (a−b).

The same bound holds for an unvisited item with an empty sum. Summing across n items charges each prefix increase at most k times. The increases telescope to at most m−1. Each counted query contributes ranks 0 through k−1 exactly once, proving the displayed bound. For m ≤ k the right side is at most 6n(k−1). Divide by k−1 and restore the terminal query.

[Prefix.lean](Prefix.lean) checks the predecessor descent and outcome-rank witness (forcedPrefix), the visit and query accounting (budget), and the uniform corollary (small). Its two lists of visits are required to agree up to permutation. The connection to the catalogue scheduler, including the forest representation and construction of these lists, is a paper argument. This file is an auxiliary proof, independent of the older files below.

## Two-item result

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

Pairing.lean defines ordered link trees, free permutations of the forest, links constrained to two smallest trees and unique-root removal. Pairing.queries proves the finite bound for every such trace with fewer than m removals and a nonempty forest. The Lean 4.36.0 repository CLI check passed with propext, Classical.choice and Quot.sound. The mapping from the catalogue's reachability code to forest traces and the asymptotic simplification are paper proofs. This does not settle the uniform conjecture for larger arities.

## Extension to all arities

For every 2≤k≤n, 1≤m≤n, put h=k−1 and L=floor(log₂ n). The same transitive scheduler satisfies

    Q h ≤ n + m(2h + 3L + 1).

In particular this proves the conjectured order for each fixed k, allowing the constant to depend on k. Indeed m log₂ n = m log₂ m + O(n), and log₂ m = (log₂ k) logₖ m. It also matches the uniform order when m(k+log₂ n)≤n. The bound does not settle the conjectured universal constant for growing k.

### Forest closure for mixed queries

Correction to the first note: queries containing non-roots still preserve a forest representation of reachability. The forest represents the transitive reduction, not the raw list of queried arcs. As before, peel each unique root without a query until m vertices have been removed or at least two trees remain. In the latter case every remaining item is unresolved. Its in-reach is the number removed plus its depth. Thus the queried prefix is ancestor-closed. All ancestors of a selected vertex are selected as well.

Detach all old parent edges internal to the selected set and chain the selected vertices in their true order. Retain every other forest edge. Each selected vertex now has at most one parent, and so does every unselected vertex. All edges respect the hidden total order. Every removed edge is implied by the new chain, and every new chain edge was disclosed. Consequently this is a forest with exactly the updated reachability. In particular the reachable subtree of a surviving vertex never shrinks, including when a unique root above it is peeled.

### Counting full root queries

When at least k roots exist, the query consists of k smallest trees. Write their sizes in winner-first order as x₁,…,xₖ, and let M be their maximum. The chain adds h edges. Mark link i fast if xᵢ ≤ 2 Σ_{j>i} xⱼ, slow otherwise. These labels are only assigned on full root queries. A fast link increases its parent's subtree size by a factor of at least 3/2. Hence any vertex creates at most 2L+1 fast links during its lifetime, including links later detached.

If s links are slow, then 2^s xₖ ≤ M. To see this, scan from the last root backwards. The running sum at least doubles at each slow index. At the leftmost slow index the individual size already exceeds twice the suffix sum, proving the bound. For s=0 use xₖ≤M. Every untouched root has size at least M, and the joined tree also has size at least M. Thus a pre-query minimum of at least 2^b becomes at least 2^(b+s). Between removals the accumulated slow count cannot exceed L.

### Accounting for non-root queries

If there are r roots with 2≤r<k, all are selected, together with at most k−r non-roots. At most k−r old parent edges are detached. Every root is on the new chain, leaving a unique root. Group this mixed query with its immediate, free removal. Give no fast marks to edges constructed during a mixed query, even if a detached edge is reinserted.

Let e count live fast marks, d removals, q queries, and b the slow count since the last removal. Initially all are zero. Maintain

    q h ≤ e + d(2h+3L+1) + b.

A full root query increases e by h−s and b by s. A free removal loses at most 2L+1 fast marks and resets b≤L. A mixed query with removal loses at most h additional marks through detachment, and increases qh by h. These changes preserve the inequality. After m removals b=0 and e≤n, proving the bound. The process terminates since each full root query decreases the root count by h and every other step removes a vertex.

### Verification of the extension

[Wide.lean](Wide.lean) checks the suffix estimate, minimum growth, vertex lifetime bound and accounting theorem Wide.budget for the abstract event ledger. The local Lean 4.36.0 repository CLI check passed with propext, Classical.choice and Quot.sound. The forest correspondence and extraction of ledger events from the scheduler are paper proofs. The remaining uniform gap comes from the per-removal mixed-query allowance and the binary logarithm in the bound.

## Uniform result when the requested list fits in one query

For all 1≤m≤k≤n with k≥2, the transitive scheduler satisfies Q(k−1)≤22n. The constant is independent of k. Consequently Q=O(n/k) in this regime, matching the elimination lower bound up to a universal constant. The previous fixed-arity estimate alone does not imply this when k is large relative to √n.

### Initial chain cover

Put W=ceil(n/k). Unless the procedure stops earlier, the first W queries cover all vertices by W chains. Indeed untouched singletons have zero in-reach and zero out-reach. The first floor(n/k) disjoint groups of k therefore precede every previously queried item, since a participant in a k-way query has at least one comparison. While untouched vertices coexist with previously queried components there are no resolved vertices. Any final remainder is included in the next query. Assign each item to the query at which it first appeared. Comparability within each group persists forever. Removing resolved vertices only shortens these chains.

### Depth paid for by resolved positions

After this initial stage omit the last query from the count below. Immediately before each remaining query, conceptually peel the resolved prefix as above and use depth in the remaining forest. There must be more than k remaining vertices, since otherwise this query would be terminal. Write p for the minimum old depth of an unselected vertex. All k selected vertices have depth at most p, and all vertices at depth strictly below p are selected.

Every unselected vertex has its first p ancestors in the query. After the query those ancestors belong to one ordered chain. Its first p members therefore precede the unselected vertex, irrespective of which p ancestors it had. These first p members are comparable with everything and can be peeled before the next query. This argument also allows p=0.

On each original chain the selected depths increase strictly in chain order, since comparable vertices at distinct positions are ancestor and descendant. Thus k≤W(p+1). For q counted queries the disjoint peeled segments have total length at most m−1, whence

    q k ≤ W (m−1+q).

In particular whenever W<k one has Q≤W+1+W(m−1)/(k−W), without assuming m≤k. For 2W≤k and m≤k this gives q≤2W, so Q≤3W+1≤7n/k.

### Complementary regime

If 2W>k then k²≤4n since W≤2n/k. With L=floor(log₂ n), L²≤4·2^L≤4n and kL≤4n. Apply the arbitrary-arity theorem above with m≤k. The bound is at most n+2k²+3kL+k≤22n. This finishes the uniform result.

[Width.lean](Width.lean) checks the chain capacity and summation over abstract depth traces, the small-width bound and the complementary arithmetic implication from the prior event budget. The repository CLI check passed on Lean 4.36.0. The chain cover, the resolved-prefix argument and the trace correspondence are paper proofs. General growing k with m>k outside the regimes above remains open.
