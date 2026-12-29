# What do we lose by keeping only block totals?

This continues the [bounded-null analysis](Extensions.md) for [CS-H-CI-0102](Results.md). Each pair yields a random side $X_i$ and a binary response $Y_i$. The sign $Z_i=X_i(2Y_i-1)$ has mean $\theta_i$, the difference of the two response probabilities. Signs are independent across pairs. Centered probabilities $(1\pm\theta_i)/2$ make the assignments independent of the signs, so bounds against all sign rules can also bound every rule using raw observations.

The null allows $|\theta_i|\le\eta_i$. In the aligned alternative a block has an unknown common direction, with $|\theta_i|\ge\delta_i$. The sections on cancellation replace this alternative explicitly. Power means minimum rejection probability over the alternative at a specified maximum null rejection probability.

## What one block can hide

For six pairs, take zero caps and targets $1/10,1/2,1/2,1/2,1/2,1/2$. At level $1/20$, the best power is $5001/25600$ with raw observations and $4201/25600$ with only the absolute sum of signs. The gap is exactly $1/32$. In a split of five signs against one, the identity of the dissenting pair matters. [Identity.lean](Identity.lean) checks both optima over rational randomized rules, allowing competitors on absolute sums to be nonmonotone.

[CountInfo.lean](CountInfo.lean) compares deterministic information quantities for ordered caps and targets. [FoldLR.lean](FoldLR.lean) checks ordered minors in the count transition and mixture arguments. [Calibration.lean](Calibration.lean) treats both tail envelopes for three weighted comparisons. [Geometry.lean](Geometry.lean) checks when centered witnesses satisfy additional distance constraints. [Sharp.lean](Sharp.lean) proves bounds for the sequential randomized level update.

[folded_roc.py](folded_roc.py) computes a test on absolute block sums. Choose the design, order and approximation budget before observing labels. Within each block the sorted targets must dominate the sorted caps. Use exact rationals or decimal strings. The first power bound is achieved by the returned test and the second bounds the optimal power with the same summary.

```python
from folded_roc import FoldedROC

groups = [[(0, "1/2")] * 2, [(0, "1/2")] * 2]
rule = FoldedROC(groups, epsilon="1/10")
print(rule.power_bounds("1/20"))                    # 5/64, 5/64
print(rule.p_interval([2, 2]))                       # 0, 1/4
print(rule.rejection_probability([2, 2], "1/20"))   # 1/5
```

The randomized p-value is uniform on the returned interval. Use one shared draw across levels. [ROC.lean](ROC.lean) and [Width.lean](Width.lean) certify local interpolation and propagation inequalities. The implementation itself is checked by finite cases.

## Why checking two endpoint distributions can be misleading

Consider three pairs with caps $(0,1/2,1/2)$ and common target $1/2$. Add four independent blocks of two pairs each, with zero caps and unit targets. In each endpoint law the means within a block are all the caps or all the targets, with an independent fair block reversal. Use centered baselines.

At level 5%, the two endpoints give optimal power 88%. Enforcing the full composite constraints gives 85%. More precisely, for endpoint size at most 5% and endpoint power $z$ between 0.85 and 0.88, the true maximum null rejection probability $s$ and minimum power $w$ satisfy

$$
s\ge 0.05+(z-0.85)/6,\qquad w\le\min(z,2.6-2z).
$$

To see this, condition on agreement in each of the four added blocks. The event has probability $1/16$ under the null and one under the alternative. Average their directions and the triple's global reversal and last-two swap. On the triple the three cells are unanimity, a split in the last two positions, and the remainder. In units of sixteenths the two endpoint masses are $P=(5,6,5)$ and $Q=(7,6,3)$. Reversing the last null mean gives $R=(3,10,3)$. Taking the first target at $1/2$ and both others at one gives $H=(12,0,4)$.

For the averaged conditional test $f$, $Pf\le0.8$, $Qf=z$, $Rf\le16s$, and $w\le\min(Qf,Hf)$. Against $U=(P+R)/2$, $Qf\le1/4+3Uf/4$. Also $H+2Q-2P$ is a unit mass at unanimity. These facts imply both bounds. For simultaneous equality, reject only on the four agreements. There mix the rule $0.8+0.1 Z_1(Z_2+Z_3)$ with the cell probabilities $(1,1,9/25)$, giving the latter weight $(z-0.85)/0.03$. Under the null the largest size occurs when the last two triple means have opposite signs at their caps. Orient the alternative positively. The first mean minimizes power at $1/2$. The decision probability is separately affine in the other two means with nonpositive product coefficient, so the lesser of the two diagonal corners minimizes power. These corners yield $z$ and $2.6-2z$.

[Endpoint.lean](Endpoint.lean) verifies both optima, the universal 5.5% size floor and 84% power ceiling at the endpoint optimum, and joint attainability there for rational raw-observation rules. The interpolation above is an analytical argument. [check_endpoints.py](check_endpoints.py) also treats four pairs in one block.

## What remains under cancellation?

Write $A_g=|\sum_{i\in g}\theta_i|$, $U_g=\sum_{i\in g}\theta_i^2$ and $K_g=|\sum_{i\in g} Z_i|$ in a block of $m_g$ pairs. The observable $Y'_g=K_g^2/m_g-1$ has mean $(A_g^2-U_g)/m_g$. The subtraction matters even if all block totals are large.

* With only a lower bound on $A_g$, a fair random walk stopped when the required magnitude is hit gives hard mixtures. [Stopped.lean](Stopped.lean) verifies the resulting risk obstruction.
* Fix reference totals $d_g$, put $x_g=d_g^2/m_g$, $w_g=x_g/(1+x_g)$ and sum $w_g(x_g,A_g^2/m_g,U_g/m_g)$ over blocks to obtain $(H,M,V)$. Suppose $0<\kappa\le1/2$, $H>0$ and the aligned caps give $M\le\kappa H/2$. Against $M-V\ge\kappa\max(H,M)$ reject at $\sum_g w_gY'_g\ge 3\kappa H/4$. [Mixed.lean](Mixed.lean) verifies a risk bound of $176/(\kappa^2 H)$ from the raw observation law.
* [Symmetry.lean](Symmetry.lean) verifies posterior moment bounds and a contraction for conditioning hidden fair signs on a reversal-invariant event. This is one part of the comparison with all tests.

## A critical scale for cancellation

Take $G$ blocks of two pairs, zero caps, and let $S=\sum_g Z_{g,1}Z_{g,2}$. Quad rejects in the upper tail of $S$ with randomized ties. Set $b=\mathbb E S$, $B=\sum_g A_g^2/2$ and require $b\ge\max(t\sqrt G,k B/\sqrt G)$ for fixed $k>0$, $0<t\le 2k$. With $c=\Phi^{-1}(1-\alpha)>1$ and $t<c$, the limiting worst-case power of Quad is zero for $k<c$ and $\Phi((t-c)/\sqrt{1-t/k})$ for $k\ge c$.

Indeed the product signs have means $h_g=\theta_{g,1}\theta_{g,2}$. The minimum block contribution to $B$ given $h_g$ is $h_g+|h_g|$, at equal magnitudes. Thus $b=\sum_g h_g\ge t\sqrt G$ and $\sum_g |h_g|\le(\sqrt G/k-1)b$ characterize the alternative on product signs. For $k<c$, take only deterministic product signs with sum within one of $u\sqrt G$ for $\max(k,t)<u<c$. They satisfy the constraints eventually but fall below the cutoff.

For $k\ge c$, take subsequences with $b/\sqrt G\to u$ and $\operatorname{Var}(S)/G\to v$. Diverging $u$ gives power one in the limit. For finite $u$ we have $v\ge1-u/k$. For $v>0$ the normal limit gives power $\Phi((u-c)/\sqrt v)$. Below $c$ its minimum occurs at $u=t$, $v=1-t/k$. To attain this, take $\lfloor tG/k-G^{3/4}\rfloor$ deterministic product signs of total in $[t\sqrt G,t\sqrt G+2)$ and leave the rest fair. The case $v=0$, $u>c$ gives power one.

At $v=0$, $u=c$ we must have $k=c$. Write $D=\operatorname{Var} S$. Then $b\ge c\sqrt G(1-D/G)/(1-c/\sqrt G)$. For diverging $D=o(G)$ this gives limiting lower power at least a half by Berry–Esseen. For bounded $D$, $b\ge c\sqrt G+c^2-o(1)$. Let $l$ be the fair lattice cutoff with tie probability $\gamma$. Stirling's formula summed from the center with midpoint cells gives $l+1-2\gamma=c\sqrt G+o(1)$. Add an independent Bernoulli of mean $\gamma$ to the count $(G+S)/2$ and reject above $(G+l)/2$. The mean exceeds that threshold by at least $(c^2+1)/2-o(1)>1$. The [Hoeffding lower-tail comparison](https://doi.org/10.1214/aoms/1177728178) with a binomial of the same mean gives limiting lower power at least a half.

One remedy adds independent centered Gaussian noise of variance $s^2G$ to $S$ and calibrates at the fair law. For finite $u$ its limiting power is $\Phi((u-c\sqrt{1+s^2})/\sqrt{v+s^2})$. Take $s=\sqrt{c^2/t^2-1}$. The guaranteed asymptotic power is at least $\Phi(-\sqrt{c^2-t^2})$. For $t=k=1$ at 5% this exceeds 9.57%, whereas Quad can have zero power. This is an analytical example.

At the boundary $t=c$, the best attainable limiting power is $1/2$. Sending $s$ to zero after the large-block-count limit in the smoothing bound gives the lower bound. The common product mean $c/\sqrt G$ is feasible for large $G$. Its likelihood ratio is increasing in $S$, so the optimal simple power tends to $1/2$, proving the upper bound.

If $t=c$ and $k<c$, Quad can still lose power. Put $q=(G+l)/2$, force $q-1$ product signs positive and assign the remaining $n=G-q+1$ independent signs positive probability $x/n$, where $x=1+(c\sqrt G-l)/2=3/2-\gamma+o(1)$. This gives $b=c\sqrt G$ and the absolute-mean budget eventually exceeds $G$. Zero extra positives imply a miss, and one extra positive gives a miss with probability $1-\gamma$. The resulting miss probability equals

$$
(1-x/n)^n+(1-\gamma)x(1-x/n)^{n-1}=e^{-x}(1+x^2-x/2)+o(1).
$$

The minimum of the limiting expression on $[1/2,3/2]$ is $3/(2e)$ at one. Thus the worst-case power of Quad has upper limit at most $1-3/(2e)<1/2$. [check_cancellation.py](check_cancellation.py) checks algebraic identities only.

## Optimal power below the critical cutoff

Keep the preceding two-pair assumptions and suppose $k\le t<c$. Write $\bar\Phi=1-\Phi$. For all tests of level $\alpha$ on the full observations, the optimal worst-case power is

$$
\pi_\alpha=\frac{\alpha}{2\bar\Phi(t)}+O(G^{-1/2}).
$$

**A test.** Count the blocks with agreeing signs, $N=(G+S)/2$. Set $j=\lfloor(G+t\sqrt G)/2\rfloor$ and let $f$ have values $0,2/3,1$ below, at and above $j$, respectively. Under the null, $N$ is binomial with parameters $G,1/2$. Reject with probability $q f(N)$ where $q=\min(1,\alpha/\mathbb E_0 f(N))$. The level is at most $\alpha$.

The alternative has $\mathbb E N\ge j$. Independently thin the successes to reduce the mean to $j$. This cannot increase the expected score. For the resulting independent Bernoulli sum, minimize the expected score at fixed mean on the compact cube. Choose a minimizer with the fewest interior probabilities. Holding the sum of two interior probabilities $x,y$ fixed, the score expectation has the form $a+bxy$. Unequal interior probabilities require $b=0$ at a minimum, allowing a move to an endpoint. Thus the minimizing count is a fixed integer plus a binomial $X$ with integer mean $m$. A deterministic count scores $2/3$. Otherwise the [Jogdeo–Samuels bound](https://doi.org/10.1214/aoms/1177698243) gives $\Pr(X<m)+\Pr(X=m)/3\le 1/2$. Hence power is at least $q/2$. Under the null the normal approximation with Berry–Esseen error gives $\mathbb E_0 f(N)=\bar\Phi(t)+O(G^{-1/2})$. This lower guarantee also works when $k>t$.

**An upper bound for any test.** Let $S_i$ be a fair product-sign walk from zero. Stop at the first $i\le G$ such that

$$
S_i\ge t\sqrt G,\qquad S_i\ge (k/\sqrt G)(i+S_i).
$$

Write $E$ for the event of a stop. Conditional on $E$, use the realized product steps before and including the stop as deterministic product means. For each step $x$, choose the two gaps uniformly from the two sign pairs with product $x$. Set later gaps to zero. Use centered probabilities throughout. A deterministic step contributes $x$ to $b$ and $1+x$ to $B$, so every draw is feasible. Given the prefix, the remaining signs are fresh fair signs. The orientations of the sign pairs and the original side assignments have their fair conditional laws. Consequently the mixture on the raw observations equals the centered fair null conditional on $E$. For $\Pr_0(E)>0$ every level-$\alpha$ rule has minimum power at most $\alpha/\Pr_0(E)$.

For large $G$ the event contains a hit by time $G$ of the positive integer $r=\lceil\max(t\sqrt G,G/(\sqrt G/k-1))\rceil$. For $k\le t$ this is $t\sqrt G+O(1)$. Reflection at $r$ gives hitting probability $\Pr_0(S_G\ge r)+\Pr_0(S_G>r)=2\bar\Phi(t)+O(G^{-1/2})$. This proves the matching upper bound.

**Finite example.** For $G=10{,}000$, $t=k=1$ and $\alpha=0.05$, the test weights ties at 5,050. The stopping event is a hit of 100 by step 9,900 or 101 by step 9,999. Reaching 102 on the final step requires a previous hit of 101. The resulting interval is $0.15676<\pi_\alpha<0.15776$, compared with a limiting value of about 0.157574. The stop is a proof device. Data collection uses the whole panel.

[OneSided.lean](OneSided.lean) proves the rational upper bounds. [Threshold.lean](Threshold.lean) proves the level and a constructive heterogeneous reduction for rational inputs, with the homogeneous binomial bound as an explicit hypothesis. [verify_value.py](verify_value.py) checks the numerical bounds using integer and rational arithmetic. The limiting argument is a written proof.

## Reproduction and scope

Run these commands in this directory. Use Lean 4.36.0 and Python 3.9 or later. The last two checks use SymPy 1.14.0.

```sh
sh check.sh
python3 -B -S check_boundary.py
python3 -B -S check_weights.py
python3 -B -S check_geometry.py
python3 -B -S check_roc.py
python3 -B -S verify_value.py
python3 -B check_endpoints.py
python3 -B check_cancellation.py
```

OpenAI Codex assisted with the mathematics, proofs, software and writing. Lean checks the specified rational results. The limiting arguments above are written proofs. These extensions leave the [original proposal](https://github.com/BoundlessResearch/OpenProblems/pull/1436) unchanged.
