# Planar MaxSim reference implementation

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Companion to Planar.pdf for [CS-E-IR-0047](https://github.com/BoundlessResearch/OpenProblems/pull/1958). This implements the separate two-dimensional interpolation construction. The upstream Lean proof addresses the bounded existence problem and does not certify this Python code.

For a list U of query tokens and positive tolerance eps, precompute document(V, depth(len(U), eps)) or use a larger depth shared across queries. Compute dot(query(U, eps), encoded_document). Each token is a planar vector in the closed Euclidean unit ball. Use fractions for exact rational coordinates. The score overestimates the exact MaxSim sum by at most eps. A zero midpoint residual implies an affine support function over the whole interval by convexity, so the encoder skips all descendants. For m query and n document tokens at depth L, the maps have at most m(2+L) and 8+4(n-1)L entries respectively. Each document support evaluation scans n tokens.

Run python3 test_planar.py for exact comparison with direct scoring on ordered token pairs, including ties, duplicates, negative entries and zeros. Checks cover approximation and both sparsity bounds. They do not measure retrieval quality or wall-clock speed on real corpora.
