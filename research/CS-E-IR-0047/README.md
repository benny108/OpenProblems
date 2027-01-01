# Planar MaxSim reference implementation

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Companion to Planar.pdf for [CS-E-IR-0047](https://github.com/BoundlessResearch/OpenProblems/pull/1958). This implements the separate two-dimensional interpolation construction. The upstream Lean proof addresses the bounded existence problem and does not certify this Python code.

For a list U of query tokens and positive tolerance eps, precompute document(V, depth(len(U), eps)) or use a larger depth shared across queries. Compute dot(query(U, eps), encoded_document). Each token is a planar vector in the closed Euclidean unit ball. Use fractions for exact rational coordinates. The score overestimates the exact MaxSim sum by at most eps. A zero midpoint residual implies an affine support function over the whole interval by convexity, so the encoder skips all descendants. For m query and n document tokens at depth L, the maps have at most m(2+L) and 8+4(n-1)L entries respectively. Each document support evaluation scans n tokens.

Run python3 test_planar.py for exact comparison with direct scoring on ordered token pairs, including ties, duplicates, negative entries and zeros. Checks cover approximation and both sparsity bounds. They do not measure retrieval quality or wall-clock speed on real corpora.

## Exact multi-document retrieval by block upper bounds

In retrieval.py call Index(corpus, dim, levels=5).topk(query_tokens, k). The result contains (document position, exact score) pairs plus the number of documents rescored. Inputs may have any positive common dimension. Optional orders are permutations of axes. Each permutation splits axes into pairs, padding the last coordinate with zero when needed.

For each query token, the maximum over document tokens of the sum of block dot products is at most the sum of their separate maxima. Convex interpolation bounds each planar maximum from above because each affine candidate lies below the chord joining the two endpoint maxima. Summing across tokens and taking the minimum across partitions therefore gives an upper bound. Different blocks may favor different document tokens, so this bound does not inherit the planar additive error guarantee.

The inverted index accumulates signed postings, retaining untouched documents at zero. Candidates are visited by decreasing upper bound and increasing input position. Once even the next optimistic pair cannot beat the worst retained exact pair, all remaining documents can be skipped. This includes ties. The method retains the original documents, sorts all bounds, and can still rescore the entire corpus. Run python3 test_retrieval.py to compare against exhaustive scores and rankings. These correctness tests provide no timing or real-corpus evidence.

## Best-first search without a full document sort

Use TreeIndex(corpus, dim, levels=5, orders=None).topk(rows, k) from tree.py. The second output counts node bounds, leaf bounds (a subset) and exact evaluations. Leaves contain signed sparse weights. An internal node stores coordinatewise maxima, treating absent entries as zero. A missing child is skipped entirely. Nonnegative query weights preserve each partition's upper bound. Taking the minimum across partitions preserves it too. The earliest input position in a subtree resolves score ties optimistically. Tree356.lean checks this pruning implication given valid per-document bounds and coordinate domination. It does not verify the Python runtime or the entire encoding.

Run python3 test_tree.py to compare against direct scores and the flat index. A deliberately separated 65-document example queries (1,0) against a matching first token followed by 64 copies of (-1,0). The tree visits 15 bounds, including two leaf bounds, and computes one exact score. This is a trace of a favorable case. Loose bounds can require all nodes, and pooling adds memory and construction cost.
