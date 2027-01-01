# Partial pair encoding with greedy prefixes and run matchings

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial work on [CS-H-NLP-0031](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-NLP-0031.json). The baseline and open question are from [Kozma and Voderholzer, Theoretical Analysis of Byte-Pair Encoding](https://arxiv.org/abs/2411.08671). This does not establish a uniform improvement over 1/2.

Call solve(symbols,k) in pairs.py with natural-number symbols. Each returned step gives the left, right, fresh symbol and resulting string. For each prefix of two greedy strategies (raw and nonoverlapping frequencies, ties by first encounter), select the remaining budget's most frequent pair types. Mark their starts. Try both maximum matchings obtained by sweeping each contiguous run from either end and also try the global EvenOdd parity choice. Execute disjoint matches by type, then spend any remaining steps greedily. Keep the best valid plan. At most n-1 productive steps are needed. The candidate search uses a polynomial number of scans and explicitly emits each intermediate string. The exponential optimum routine is for tiny test inputs only.

Each merge type removes original boundaries bearing one fixed adjacent character pair, determined by the rightmost and leftmost original characters of its two operands. Thus the sum of the k highest raw pair frequencies bounds the optimum from above. If a symbol is recycled after disappearing, track its current expansion at each step. Within each marked run of length r, alternating starts yield ceil(r/2) disjoint replacements. The empty-prefix candidate therefore obtains at least half the frequency bound, with an additional half unit per odd run. The odd-run count need not be a fixed fraction of the bound.

Run python3 test_pairs.py. For every binary string of length 0 through 9 and budgets 0 through 3, it checks each expansion identity and compares with exact enumeration of all nonempty disjoint partial replacements. Empty steps can be omitted and fresh names canonically renamed. Of 4092 cases including empty and zero-budget cases, 3992 attain optimum. The worst positive-optimum ratio is 3/4. Twenty improve strictly over the best of both greedy variants and global parity with the stated tie convention. On 00100010 with k=3 the baseline gets 4 and the candidate gets 6, equal to optimum. These are finite correctness checks, not a general approximation proof.

## Exact two-rule window

Call lookahead.two(s) for an exact window or lookahead.encode(s,k) for the best of the original portfolio and successive windows. For each first pair, rename its new symbol F. Every productive second pair is either an original adjacency, an original symbol immediately before or after a first-pair occurrence paired with F, or FF from two consecutive first-pair occurrences. These lists can overgenerate harmless candidates. A recycled name can always be replaced by a globally unused one since the former symbol is absent when recycled.

For fixed rules, expand each final symbol into its original word. The only possible tiles are singletons, the first pair and the fully expanded second pair. Conversely, every tiling with these words yields a valid partial plan by expanding the final tokens in reverse rule order. Unused rules can be dropped. The shortest tiling therefore gives the exact maximum utility. The prefix recurrence tries each of the three tile types ending at the current position, storing the predecessor for reconstruction. There are O(n) first pairs and O(n) second pairs per first pair, so the window takes O(n³) symbol operations with expected constant-time dictionary access, and O(n) auxiliary space. This statement concerns two steps only. The general portfolio retains the earlier half guarantee.

Run python3 test_lookahead.py. All 2116 enumerated two-step cases (binary lengths 0–9 and ternary lengths 0–6, counting common cases twice) match the exponential oracle. On the earlier 4092 binary string/budget cases, repeated windows combined with the old solver recover all 100 missed optima. Extending to 0001100111 with budget 3 gives 5 versus optimum 6. The two-step guarantee does not extend to repeated windows.

## Dictionary search and per-input certificates

Use dictionary.exact(s,k) for small instances or dictionary.certified(s,k,limit=256) for a bounded search. The latter returns a plan, visited state count and an upper bound U. If its gain G equals U it certifies optimality. For U positive the ratio is at least G/U. The search starts with the half-guarantee portfolio, so every cutoff retains that guarantee.

A state is the set of composite words obtained by expanding rules to the original alphabet. A productive word must be a substring. Every new word is a concatenation of two available words, allowing singletons. For a fixed dictionary the shortest prefix tiling gives the minimum final length. Expanding token IDs in reverse rule order reconstructs legal partial steps. Duplicate expansions can be identified with the earlier ID and unused rules deleted. Equal sets have the same future word extensions and tilings regardless of their derivation. Keeping one representative is sufficient.

Three upper bounds apply to every extension of a representative with b remaining rules.

* Original boundaries removed by existing rules have known ordered pair labels. Count all occurrences of those labels and add the b largest counts of unused labels.
* Each rule's occurrences are disjoint in the original string because its expansion cannot contain another occurrence of the same rule in its derivation tree. Sum the disjoint occurrence capacities of existing words and allow the maximum original pair frequency per future rule.
* If the longest current word has length L, final words have length at most L times 2^b. At least ceil(n/(L times 2^b)) tokens survive.

Take the minimum at each node. A bound below the incumbent permits pruning. For cutoff subtrees track the maximum unresolved upper bound. With alphabet size σ, branching is at most (σ+k)^2 and depth at most k. Uncapped search is polynomial for fixed k, with exponential dependence on the budget in the general bound. A fixed state cap gives a polynomial search without establishing a uniform gain over 1/2. The reference implementation uses recursion and targets small budgets.

Run python3 test_dictionary.py. Across 10580 cases with budgets 0 through 4 and the same two alphabet ranges as above, uncapped utility matches exhaustive partial replacements. The previous counterexample 0001100111 compresses to four tokens via 00, 11 and their concatenation. Across 1536 capped runs on length-nine binary strings at k=3 and limits 1, 4 and 16, the exact optimum always lies in [G,U]. Ninety runs certify equality. No claim of prior-art priority or formal verification of this code.

## Fractional charges for unfinished dictionaries

The default search now also calls capacity.ceiling when the cheaper tests cannot prune. For each new rule whose expansion is w, charge each use 1/c(w), where c counts the maximum number of disjoint occurrences of w in the input by earliest finish. Occurrences of a given rule in a derivation forest are disjoint: overlapping nodes must be nested and positive-length binary children make a proper descendant strictly shorter. Thus the total charge of a completion with b new rules is at most b. Existing dictionary words and singletons cost zero. Capacity361.lean proves the forest accounting inequality given the occurrence bounds.

For every substring, compute the least cost of producing one token, minimizing over all binary splits and charging its root unless the token is already available. Then compute the least cost of a prefix tiling for each possible output length. The relaxation may use inconsistent derivations across different occurrences, which can only lower cost. Every actual completion induces a feasible tiling. Therefore the smallest length feasible under the relaxed budget gives an upper bound on utility after subtraction from n. The code scales charges by lcm(1,...,n) and saturates above budget. This requires cubic arithmetic work per bound plus occurrence preprocessing and integer costs. The formal lemma does not certify the parser or implementation.

Run python3 test_capacity.py for a paired check on all 512 length-nine binary strings, budget three. The original 90/1536 certificate count above refers to the previous bound.

| State cap | Old certified | New certified | Old states | New states |
|---|---:|---:|---:|---:|
| 1 | 30 | 468 | 512 | 512 |
| 4 | 30 | 468 | 1958 | 644 |
| 16 | 30 | 496 | 7742 | 1006 |

States count expanded dictionaries, excluding bound computations on the cutoff frontier. Every interval was checked against the independent exhaustive oracle. The three caps reuse the same inputs. This does not establish wall-clock acceleration or a uniform approximation above one half.

## Searching only repeated expansions

Call reuse.core(s,k) for an exact plan and the number of visited dictionaries. Let r be the number of distinct substrings of length at least two with two nonoverlapping occurrences. The state bound is the sum of binomial(r,j) for j from zero through min(r,k), hence at most 2^r times polynomial work overall. In particular this gives a polynomial regime for r logarithmic in input length even with variable k. The reference uses recursion and targets small instances.

To see completeness, consider an optimal chronological derivation forest. Mark every rule occurring at least twice. All composite children of marked rules are marked because every use of the parent contains a separate use of each child. Thus the marked rules alone form a constructible dictionary. Each marked expansion has two disjoint occurrences. Duplicate expansions can be identified by reusing the earlier definition. Remove all unmarked internal nodes above this dictionary. Each such binary node increases the tile count by one and each unmarked rule occurs at most once. Reuse362.lean proves this last forest inequality for any set retaining the multiply used rules.

If the dictionary contains j distinct marked expansions, the shortest tiling has length at most the optimum final length plus k-j. Conversely, any shortest tiling using a constructible j-word dictionary can be realized by reversing its productions. Then spend up to k-j singleton replacements on the first two adjacent tokens each time. This attains final length max(1, tiling length minus remaining budget) for nonempty input. Consequently the search needs no states for words occurring only once. The fractional bound continues to upper-bound all completions. Lean checks the forest inequality only.

Run python3 test_reuse.py. The same 10580 oracle cases passed. On all 512 binary strings of length nine with budget three the search visits 746 dictionaries in total, at most 16 per string, with no cutoff. The preceding capped search certified 496 at that limit. State counts exclude precomputation and bound evaluation. No wall-clock claim or uniform polynomial guarantee for unrestricted r follows.

## Splitting the repeated dictionary

Call components.encode(s,k) for the plan, component sizes and local dictionary count. Each vertex is a bigram with two disjoint occurrences. Connect two such labels if their occurrences start one position apart anywhere in the input. Every disjointly repeated word lies in one component because its adjacent bigrams are themselves disjointly repeated and form a walk. Every composite child belongs to that component as well.

For a fixed dictionary, a tiling maximizes the total savings length minus one over nonoverlapping composite occurrences, filling gaps with singletons. Two overlapping composite occurrences either share a bigram or share one token at adjacent bigram positions. In either case they belong to the same component. Thus optimal savings add across components. Split363.lean proves this packing identity assuming the conflict separation property. It does not formalize the string reduction.

Enumerate each local constructible dictionary in increasing word length, retaining the best tiling savings for each rule count. For a fixed set one available split per word suffices since later choices depend only on expansions. Combine the local tables by maximizing the sum of savings over allocations of the total rule count j. Select the largest savings minus j for j at most k. The previous repeated-rule argument permits k-j singleton replacements, capped at final length one. Reconstruct the chosen productions with globally distinct names.

For component sizes r_i, the local state count is at most the sum over i of 2^r_i. Polynomial work per state and polynomial budget combination give a polynomial regime when the largest component is logarithmic in input length, even if the total count is linear. The general case remains exponential.

Run python3 test_components.py. The 21515 small oracle cases cover binary lengths 0–9 and ternary lengths 0–7 at budgets 0–4, with 72 exercising multiple components. Another 64 oracle comparisons combine independent blocks with varying budgets. For m distinct blocks (a,b,a,b,separator) on disjoint alphabets and k=m, only the m repeated pairs have frequency two. Their independent merges attain the upper bound 2m. For m=128 the algorithm visits 256 local dictionaries in place of the 2^128 possible joint subsets. This counts states, not measured speedup.

## Sweeping by occurrence endpoints

Call sweep.encode(s,k) for a plan, peak live-word count W and maximum single-table entry count. Use test_sweep.py for exact checks. This method uses the repeated-word reduction above but replaces the component enumeration.

For each disjointly repeated composite word consider the closed interval from its first occurrence end to its last occurrence end. Decide whether to buy the word at its first end, processing ties in increasing word length. Every nontrivial child of a possible split has already appeared by then, and has a further occurrence ending strictly later because the parent has a second disjoint copy. Thus all possible children are live and can be checked. After the last end, a word cannot be needed by a future decision or tile. Live364.lean verifies the list occurrence lemma and endpoint and gap arithmetic, not the whole dynamic program.

Store the selected live subset, total spent and length of the unoccupied suffix capped at the longest candidate L. For each such key retain maximum saved length and one reconstruction witness. At each endpoint either extend the free suffix by one or place a bought word fitting the free suffix plus the new position. Every placement resets the suffix to zero, so the longest feasible word dominates the other placements at the same endpoint from the same state. Drop expired choices after placement. Histories agreeing on the key admit the same continuations. Select maximum savings minus spending and realize leftover singleton merges as before.

With W the maximum number of overlapping live intervals, a table has at most 2^W (k+1)(L+1) keys. Each transition and the preprocessing are polynomial in input length. This gives polynomial time for W logarithmic in the input length, even for some single large components. Worst-case W is unrestricted.

The 21515 oracle cases and 64 mixed-budget comparisons passed. For even m, concatenate triples (i,i+1,i+2) followed by distinct private separators, i from 0 through m. Exactly m internal pairs repeat, forming a connected path, but W=1. With k=m, j purchased repeated pairs save at most min(2j,m+1) before leftover merges. Alternating pairs achieve total utility 3m/2. At m=128 the test checked utility 192 and a peak table of 638 keys. This counts states in one table, not bytes, runtime or total transitions.

## A polynomial width cap with instance-specific certificates

Call bounded.certified(s,k) to get a plan of gain G, upper bound U, live width and peak table size. The default width is the bit length of n. Candidates are considered by decreasing disjoint capacity, then increasing length. Retain a word only if adding its closed live interval fits the cap and both length-minus-one substrings are retained (singletons are implicit). This enforces substring closure. Capacities cannot decrease on passing to a substring. As 2^width ≤ 2n for positive n, the capped sweep and the fallback half-approximation portfolio take polynomial time. A user-supplied larger cap changes that complexity.

Canonicalize an optimum by sharing equal expansions and removing dead rules. Retain its j rules in the selected family. All composite children of these rules are retained by substring closure. Cut away the other rules in its derivation forest. Each cut use increases tile count by at most one. A discarded word w has at most c(w) disjoint uses. Singleton-use rules therefore cost just one, and each discarded repeated word can add at most c(w)-1 more. Let E(b) sum the b largest such surpluses among all excluded words, padding with zeros. Let V(j) denote the largest tiling gain in the selected sweep using exactly j purchased rules. The resulting tiling proves

    OPT ≤ max_j [ V(j) + k-j + E(k-j) ].

Cap this at n-1 for nonempty input. The sweep also achieves min(n-1, V(j)+k-j) by spending unused steps on individual replacements. Hence G ≥ OPT - E(k). The fallback ensures at least half of OPT. When U is positive, G/U is an additional per-input guarantee. Bound365.lean imports Reuse362 and verifies the forest implication given capacity, budget, surplus and tiling bounds. It does not verify the program or give a uniform constant above one half.

Run python3 test_bounded.py. For all 512 binary strings of length nine with k=3, the default cap of four found 512 optima by oracle comparison, certified 418 by G=U and had 2G>U on all 512. The maximum table had 39 entries. Caps 0, 1 and 2 certified 80, 92 and 270 respectively. A separate 8020 checks used binary lengths through eight and ternary lengths through six with budgets zero through four. These are deterministic small-instance correctness checks.

## A 7/12 guarantee under bounded disjoint pair multiplicity

Call packing.pack(s,k). Write C for the maximum number of disjoint original occurrences of any one adjacent symbol pair. Overlapping copies of a self-pair are counted by earliest finish. For C at most two, the following polynomial algorithm guarantees at least 7/12 of optimum. No restriction on alphabet size, budget or live width is needed in this regime.

Scan pair starts from left to right, remembering the earliest still-free start per label. When a disjoint second occurrence arrives, reserve both occurrences as one group and block their four token positions. Ignore blocked starts and replace stale remembered starts. Stop after k groups or at end. If the scan finishes early no equal disjoint pair of free edges remains: the earlier of any such pair was either remembered or preceded by a free remembered start. An earlier blocked start cannot have displaced it since blocking is permanent. Merge each group's two occurrences with its own fresh name, then spend residual steps on single replacements. For g groups the gain is min(n-1,k+g) on nonempty inputs.

In any competing plan, original token intervals always partition the input. Each productive replacement removes a distinct original boundary. Within one step all such boundaries bear the same original bigram (last original symbol of the left token and first of the right), and they have disjoint endpoints because the replacement spans are disjoint. Thus OPT ≤ Ck. Mark boundaries incident to reserved positions. Each reserved occurrence touches at most three boundaries, hence at most 6g are marked. When g<k each competing step removes at most one unmarked boundary by maximality, giving OPT ≤ k+6g. These two bounds apply to arbitrary C.

If C≤2 and g=k the plan is optimal. Otherwise, unless length one was already reached, 7 OPT ≤ 5(2k)+2(k+6g) = 12(k+g). Pack366.lean proves the counting implication with explicit marking, maximality, capacity and gain hypotheses. The string-to-boundary argument and algorithm implementation are not formalized. Use packing.portfolio to retain the previous half guarantee outside this regime.

Run python3 test_packing.py. Across 26635 cases (binary lengths 0–10 and ternary lengths 0–7, budgets 0–4, common inputs counted in both ranges), 20015 satisfy C≤2. All expansion, budget and upper-bound checks passed, as did the 7/12 checks in the specified regime. No uniform improvement for arbitrary C is asserted.

## A checkable 7/12 regime with unbounded pair frequencies

Use slot_bound.portfolio(s,k) for a plan, upper bound U and reservation sizes. Cap k at max(0,n−1). For each original pair type let f count all occurrences and c count a maximum disjoint subset by earliest finish. Create slots c and f−c. Since taking alternating starts suffices, c ≥ f−c. A competitor using r steps of this boundary type removes at most min(f,rc) boundaries in total. Charge the first slot if r≥1 and both if r≥2. The largest k slots therefore bound OPT. Equivalently price each step at the kth largest weight t (zero for excess budget), adding the positive excess of every slot over t. For zero budget use the largest weight or zero for empty input.

Reserve a maximum disjoint set of the most abundant free type while its size is at least two and budget remains. For each scanned prefix, T original edges touch blocked positions and a competing step takes at most M unmarked edges, where M is the largest free disjoint count. Minimize U over the slot bound and all T+kM bounds. With g groups of sizes m and b = sum(m−2), the packing gains A = min(max(0,n−1),k+g+b) after singleton completion. The portfolio can only improve this.

If 5U ≤ 10k+6b then 7 OPT ≤ 12A. Indeed, if unsaturated and g<k, maximality gives OPT ≤ k+6g+3b by counting three incident edges per reserved occurrence. Add twice this inequality to 5 OPT ≤ 10k+6b. If g=k, use A=2k+b directly. This covers arbitrarily frequent types, e.g. (01)^m for m≥2 and k=1. Slot367.lean verifies the abstract pricing and ratio inequalities given the counting hypotheses. The algorithm and boundary correspondence remain informal.

Run python3 test_slots.py. All 26,635 small cases above passed against the exact oracle. The test certified eligibility for 25,882 cases, including 4,543 with positive budget and C>2. These are exhaustive small-input checks, not corpus benchmarks. The unrestricted approximation question remains open.

## Short-run coverage with a 5/8 guarantee

Call cover.cover(s,k) for a legal plan of gain A and two input-dependent penalties D,E. Cap k at max(0,n−1). Mark every edge whose bigram has two disjoint occurrences anywhere. In each consecutive run of marked edges discard every third edge (D discards total), leaving blocks of one or two adjacent edges. For each trigram with two disjoint occurrences, add its raw frequency minus one to E. Then

    A ≥ (1−1/euler) (OPT−D−E) ≥ (5/8) (OPT−D−E)

where euler = exp(1) and the second comparison assumes a nonnegative right-hand factor. For negative factors both lower bounds hold trivially. In particular, if marked runs have length at most two and no trigram repeats disjointly, the approximation is at least 5/8 for every budget. For a zero-penalty family use every triple a_i,b,c_j once for i,j in 1..m with a distinct separator per triple and disjoint symbol classes. Both incident pair types repeat m times for m≥2.

Each bigram covers the blocks containing it. Greedily choose the label covering most new blocks and reserve one such occurrence per newly covered block. Different blocks never share endpoints. Emit these groups with fresh symbols, then complete the remaining budget by single replacements until saturated. Keep the best prefix including the empty one. There are O(n) prefixes, each computable in polynomial time.

To see the bound, call steps with two original single-symbol operands basic. In an optimal plan let h count basic steps performing at least two replacements. Their edges form a matching even across steps since an original singleton cannot reappear. All are marked. After discards, B of these replacements survive in distinct blocks covered by at most h labels.

A nonbasic step with multiple replacements has a fixed trigram across its removed boundaries. Use the last two original symbols on the left and first on the right if the left operand is nonsingleton, otherwise use one on the left and two on the right. The step's copies are disjoint. No trigram position can be charged again, since after this replacement all three positions are internal to one token forever. Thus all multi-replacement nonbasic steps together earn at most E beyond one per step. Consequently OPT ≤ B+D+k−h+E.

After i greedy choices covering C_i blocks, at least B−C_i competitor blocks remain uncovered. For h>0 some label gains at least (B−C_i)/h when positive. Pad a finished sequence with zero gains. Iteration gives C_h ≥ (1−exp(−1))B. For h=0, B=0. Unless saturated the corresponding plan gains at least C_h+k−h, proving the claim. Cover368.lean checks the residual recurrence estimate and final 5/8 arithmetic under explicit hypotheses. The combinatorial reduction is a paper proof.

Run python3 test_cover.py. All 26,635 small oracle cases passed expansion, budget, and additive ratio checks, including 13,205 with D=E=0. This does not settle unrestricted OPE. Retain the better of this plan and pairs.solve for the general half guarantee.

## Removing the run penalty by rounding a labelled path matching

For every input there is a deterministic polynomial algorithm with gain at least
(3149/6144)(OPT−E), with E the trigram penalty above. In particular this beats
one half for arbitrary runs when no trigram occurs twice disjointly. This
does not bound E on general inputs. The enumeration exponent below makes
this a theoretical algorithm.

For each h from zero through min(k,number of labels), seek a matching using
at most h distinct bigrams. For h<64 enumerate all h-label subsets and take
earliest finish on the allowed edges. For larger h solve the following rational
LP exactly in polynomial time. Maximize X=sum x_i over edge variables and
label variables in [0,1], with sum y_p ≤ h, x_i ≤ y_label(i), and adjacent
edge sums at most one, strengthened to at most y_p for adjacent equal labels.
Every feasible integral matching gives a feasible LP point.

Initially activate labels independently with probabilities y_p. Given activation,
sample one independent uniform number per label. Select each edge of that
label on an interval of length x_i/y_p, skipping zero probabilities. Alternate
left and right ends along each consecutive same-label run, starting left.
Thus same-label neighbors cannot collide. At any intermediate activation
probabilities z let q_i=z_p x_i/y_p. In the following local score set a,b to
the neighboring q values, using zero for missing or same-as-center neighbors.
An isolated selected edge has probability at least q_i(1−a)(1−b). Indeed
the two different-from-center neighbors are independent if differently
labelled. If they share a label, their runs both start at the neighbor facing
the center or consist of single edges for a non-self bigram. More precisely,
equal flanking bigrams force a four-letter pattern ABAB. If A differs from B
neither flank has an equal adjacent bigram, so both use left intervals and
their events are nested. Otherwise both are the center label.

The maximum matching size on active edges is at least half the selected count
plus half the isolated count by alternating in each selected run. At the
initial probabilities write I=sum x_i(1−a)(1−b). The local inequality

    x/2 + 2x² ≤ 3x(1−a)(1−b) + x(a+b)

follows by using (1−a)(1−b) ≥ x² twice and ≥ 1−a−b once, then
2x(x−1/2)² ≥ 0. Summing and using 2uv ≤ u²+v² on each adjacency gives
I ≥ X/6. Thus the expected matching lower bound is at least 7X/12.

If N labels activate, keep the h largest groups in an active maximum matching.
The fractional loss is at most max(N−h,0)/h. Apply this fraction to the
selected-edge lower bound, itself at most the selected count, so the charge
in expectation is at most the expectation of

    max(N−h,0)/h times sum over active p of (sum of x_i for p)/y_p.

Initially, conditional on p active, d=N−h has variance ≤h and mean ≤1.
If sum y<h, pad with independent dummy activations to reach h for this
upper bound only. Padding can only increase the positive part and puts
the conditional mean in [0,1]. Since 32 max(d,0) ≤ (d+8)², expected
positive part is at most (h+81)/32 ≤ 145h/2048. Hence the total charge
is at most 145X/2048 and the net bound is 3149X/6144.

Derandomize by maximizing the local score sum q_i(1+(1−a)(1−b))/2 minus
the expected charge one probability at a time. The charge is multi-affine
by conditioning and computable by a count distribution tracking first
moments of active mass. Each local term is affine in the center and convex
in every other coordinate (the only square has nonnegative coefficient).
One endpoint always preserves the score. At integral activation use earliest
finish and keep the h largest groups. No interval sampling is needed.

Use the optimal plan's number h of multi-replacement basic steps. Their
matching has size at least OPT−E−(k−h) by the previous trigram argument.
Completing the rounded groups with singleton steps recovers k−h unless
already saturated. Taking the best h proves the claim.

Implementation: rounding.solve_path defaults to direct enumeration through
h=4. For larger h it checks the rounded matching against the exact LP value
and falls back to enumeration below 64 if the ratio test fails. The next
section describes exact certification and its failure mode. Round369.lean
checks the isolation, truncation and ratio arithmetic, not the LP algorithm
or probability argument. Run python3 test_rounding.py with SciPy. Checks
cover 1,270 binary OPE cases with budgets 0–4, separate rounding tests
including 46 fractional label solutions, and a feasible h=64 fractional
fixture. These are correctness checks only.

## Joint budget bound and rational certificates

Call joint.profile(s,k) and take its maximum for an upper bound. The index
h now counts **distinct** basic labels used for multiple replacements,
even if one label was used in several steps. All their positions form one
matching, bounded by floor(L_h), where L_h is the label-budget LP optimum.
There are at most k−h other steps. Duplicate basic steps already accounted
for in the matching do not increase this allowance.

For every trigram with raw count f and maximum disjoint count c≥2, enter
c−1 and max(0,f−c−1) into a common list. Let W(t) sum the largest t
entries. Using the same injection into trigram starts as in the coverage
proof, r multi-replacement nonbasic steps charged to this trigram earn
d≤min(f,rc). Beyond their r baseline units they need no entry if r=0,
the first entry if r=1 and at most both entries otherwise. Thus

    OPT ≤ max_h min(slots(s,k), floor(L_h)+k−h+W(k−h)).

Also the rounded algorithm guarantees at least (3149/6144)(OPT−W(k))
because it can complete any h-label matching with at least k−h singleton
gains unless saturated. W(k) never exceeds the previous E. These estimates
still permit large losses for unrestricted inputs.

For a standalone rational check, use v,d = rounding.certificate(labels,h)
and dual_path.verify(labels,h,v,d). The primal vector lists edges then labels
in first-appearance order. Multipliers alternate activation and preceding
adjacency rows (dummy zero at the first edge), followed by the budget price.
For max c·v subject to Av≤b and 0≤v≤1, any nonnegative d gives the bound

    b·d + sum_j max(0,c_j−(Aᵀd)_j).

The independent checker reconstructs coefficients from the label sequence,
checks feasibility and requires equality with the primal objective. SciPy
proposes both vectors, with rational reconstruction capped at denominator
one million. Failure raises an exception without certifying an optimum.
The theoretical algorithm uses an exact polynomial LP solver. Dual370.lean
verifies weak duality with box corrections and the per-trigram bound.
The Python implementation and the parse-to-trigram injection remain informal.

Run python3 test_joint.py. Across 2,555 binary cases of lengths 0–8 and
budgets 0–4, the joint bound equalled the oracle 2,391 times and improved
the slot bound 514 times. The tests force rounding before fallback for
positive nontrivial budgets, reject four invalid certificates and check a
130-edge h=64 LP. These are small-instance checks, not corpus measurements.

## A repeated-grammar forest relaxation with constructive decoding

Call forest_lp.forest(s,k) for a legal plan and a certified upper bound.
Equality of the two gains proves instance optimality. The method uses
a polynomial-size LP over repeated words and their occurrences. The
current implementation builds dense families of interval constraints,
so it is intended for small strings.

Normalize a parse of an optimal plan by retaining one binary split per
distinct internal expansion. Recursively rebuild each final token with
these splits. Children are shorter and every required nonsingleton word
already occurred in the original grammar. This preserves the final tiling
and the number of internal nodes, with at most k distinct rules. Delete
nodes whose expansion occurs only once, promoting their children to roots.
A repeated parent has repeated children because identical expansions now
use identical splits and equal-length nodes cannot nest. Hence this leaves
a forest closed under descendants. Each deleted node costs one distinct
rule. If N nodes and R rules remain, OPT ≤ k+N−R.

Create an activation for each split of each word with two disjoint copies
and a node variable per split and start, all in [0,1]. Maximize k plus
nodes minus activations. Require at most one split per word and at most k
activations. A split requires both nonsingleton child words to be active.
Its occurrences are bounded by its activation even when summed over
any overlapping clique, and must total at least twice its activation.
Each child occurrence can be consumed at most once. At each position,
total covering root mass (nodes minus uses by parents) is at most one.
The normalized forest provides a feasible integral witness, proving the
upper bound. As in Dual370.lean, use nonnegative rationalized multipliers
and pay the positive residual of every column. No exact LP optimum is
needed for this upper bound. Round down and cap at input length minus one
for nonempty strings.

For a constructive lower bound, repeatedly choose a ready split by total
word activation, then split activation and length. Reparse each dictionary
prefix by shortest tiling, expand backwards to recover the used merge steps,
and fill remaining budget with singleton replacements. Keep the best plan
including the previous solve baseline. The activation order is heuristic.
Forest371.lean checks singleton accounting and the completion inequality
given the counting hypotheses. Normalization, LP construction and decoding
are paper arguments, not fully formalized.

Run python3 test_forest_lp.py. For binary lengths 0–8 and budgets 0–4 all
2,555 returned plans and bounds matched the exhaustive oracle, including
the 164 previous joint-bound gaps. The test separately checks inverse
expansion and budget on this range.
For all 4,608 additional binary cases of lengths 9 and 10 with budgets
2–4, the constructed gain and upper bound also matched the exhaustive
oracle. These finite checks do not establish an unrestricted approximation
guarantee or integrality of the relaxation.

## Branch on words alone

Call forest_lp.forest(s,k,depth=2). At a node choose the unfixed word whose
total activation is closest to one half among fractional totals. Require its
sum of split activations to be zero in one child and one in the other.
Every normalized discrete witness belongs to one child. Take the larger
upper bound and retain the best legal plan globally, even when it violates
a local branch decision. Thus child bounds are conditional, and only the
root bound applies to all plans. A failed child solve keeps the inherited
bound. The branch depth d limits the number of LPs to 2^(d+1)−1.

Why ignore fractional splits and placements? Assume an exact feasible LP
point with all word totals integral. Let R be the number of active words.
Each active word has a positive split with both children available by
closure. Increasing length therefore suffices to build the dictionary in
R steps. Any buildable split giving the same expansion suffices. Unused
rules can be pruned after tiling.

For each word interval I let r_I be node mass minus consumption by parents.
These nonnegative roots have total mass at most one at each position.
Their weighted sum with weights length(I)−1 equals total internal node
mass N. Indeed, subtracting the child weights from a split's weight leaves
one, with singleton children contributing zero. Let D(t) be maximum savings
by tiling prefix [0,t) with active words and singleton letters. Prices
D(t+1)−D(t) are nonnegative and sum over each active interval to at least
its weight by appending that word. Thus N ≤ D(n) by summing prices against
root masses. Tile372.lean checks this last weighted inequality under the
capacity and price hypotheses. The decoder can achieve at least
min(n−1,D(n)+k−R) for nonempty inputs, covering the capped LP objective.
This proves sufficiency of integral word totals for exact LP points. The
floating implementation stops on a checked bound or returns a possible
gap. Numerical integrality alone never certifies the answer.

Run python3 test_branch.py. On 11001010001011 with k=3, the original
plan saved 7 versus optimum 8. On 01100001111010 with k=4 it saved the
optimal 7 but the upper bound was 8. Depth two closed both gaps. Across
129 distinct length-14 input/budget pairs (two regressions plus seeded
sampling after deduplication), unresolved gaps fell from three to zero.
All three were checked against the exhaustive oracle. This is not a
worst-case bound on required branch depth.
