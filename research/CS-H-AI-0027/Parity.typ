#set document(title:"Sharp Parity Margins and Head Counts in Single-Layer Attention", author:"Bin Huang")
#set page(paper:"a4", margin:(x:25mm,y:25mm),numbering:"1",header:context if counter(page).get().first()>1 {text(size:9pt,fill:rgb("#244666"))[Bin Huang #h(1fr) Sharp Parity Margins in Single-Layer Attention]})
#set text(font:"Libertinus Serif",size:11pt)
#set par(justify:true,leading:0.65em)
#let blue=rgb("#174c74")
#let teal=rgb("#007467")
#show heading: set text(fill:blue,size:15pt)
#show link: set text(fill:blue)
#let ar= "https://arxiv.org/abs/"
#let repo="https://github.com/benny108/OpenProblems/tree/research-ai-0027-shell/research/CS-H-AI-0027"
#align(center)[
#text(9pt,fill:teal,tracking:1pt)[RESEARCH PREPRINT  /  CS-H-AI-0027]
#v(5pt)
#text(22pt,weight:"bold",fill:blue)[Sharp Parity Margins and Head Counts\ in Single-Layer Attention]
#v(5pt)
*Bin Huang*  #text(10pt)[#link("https://orcid.org/0009-0003-6759-8393")[ORCID 0009-0003-6759-8393] #h(8pt) #link(repo)[Code and Lean proofs]]
]
#v(4pt)
#block(inset:(x:10pt,y:4pt))[
*Abstract.* How much signed margin can a single-layer attention classifier obtain per head on parity? We give a sharp bound for scalar values of magnitude at most one and a fixed ratio between the largest and smallest denominator of each head. A Laplace integral reduces the single-head extremum to equalizing positive increments. For heads reading values from just one position each, we characterize optimality by regular edge covers of the cube. Allowing all values changes the minimum head count from four to three on three bits at contrast five. A construction based on three group parities saves a quarter of the heads for every dimension of at least three at denominator contrast seventeen. This distinguishes optimizing normalized margin from computing the correct signs.
]
= 1. Model and main result
Write $X={0,1}^n$, $n>=2$, and $chi(x)=(-1)^(sum_i x_i)$. In the joint-embedding setting of Rajaraman, Sundaram and Tesfaye [1], a fixed query and a scalar readout give each head the form
$ h(x) = (q v + sum_i p_i(x_i) u_i(x_i)) / D(x), quad D(x) = q + sum_i p_i(x_i). $
Query mass $q$ and token masses $p_i(b)$ are strictly positive. Assume $abs(v), abs(u_i(b))<=1$ and $max_x D(x) / min_x D(x)<=R$ for each head, with $1<R<infinity$. Heads can have different parameters. Define
$ Gamma_k = sup min_(x in X) chi(x)/k sum_(j=1)^k h_j(x), $
where the supremum ranges over all admissible parameters of $k>=1$ heads.
#block(stroke:(left:2pt+teal),inset:(left:10pt))[
*Theorem 1.* Put $m=n-1$ and $a=m/(R-1)$. Then
$ sup_(k>=1) Gamma_k = P(n,R) := m! / (2^m product_(j=1)^m (a+j)). $
No strictly positive parameter choice attains $P$. With only one value-bearing position per head and zero query value, the supremum at fixed $k$ equals $P$ exactly when $k$ is divisible by $2^m$.
]
The head hierarchy in [1] concerns the signs required to compute parity. Hsu [2] also treats parity with post-processing. Here the score is a direct sum with no additional nonlinear readout. The question is how close the minimum signed score per head can get to its ceiling.
#pagebreak()
= 2. A sharp correlation inequality
Fix one head. Flipping bits independently puts the smaller mass at zero in each coordinate. Such flips multiply parity by a constant sign. Scale all masses by the reciprocal minimum denominator. With $b_i>0$ and $w_i>=0$, we now have
$ p_i(0)=b_i, quad p_i(1)=b_i+w_i, quad q+sum_i b_i=1, quad sum_i w_i<=R-1. $
In particular $D(x)=1+sum_i w_i x_i$. For the limiting argument, also allow $q,b_i>=0$ under this normalization. The denominator stays at least one.

*Lemma 2.* The absolute uniform parity correlation of one head is at most $P(n,R)$. In the closed parameter set, equality forces exactly one coordinate to carry all baseline mass.

*Proof.* Use unnormalized sums. Set $F=sum_x chi(x)/D(x)$. Let $A_i$ and $B_i$ be the sums of the reciprocal over slices $x_i=0$ and $x_i=1$, respectively, each signed by parity on the remaining coordinates. Then $F=A_i-B_i$. Integrating $1/D=integral_0^infinity exp(-t D) dif t$ and factoring the finite sums gives
$ A_i=integral_0^infinity e^(-t) product_(j!=i) (1-e^(-t w_j)) dif t. $
The expression for $B_i$ has the extra factor $e^(-t w_i)$, so $0<=B_i<=A_i$. In the sum $sum_x chi(x) h(x)$ the coefficients of $v,u_i(0),u_i(1)$ are $q F,b_i A_i,-(b_i+w_i) B_i$. They sum to zero because setting every value to one makes the head constant. The absolute correlation sum is therefore at most
$ 2(q F + sum_i b_i A_i) <= 2 max_i A_i. $
For $t>0$, the derivative of $log(1-e^(-t w))$ is $t/(e^(t w)-1)$, positive and strictly decreasing on $w>0$. Jensen’s inequality and the increment budget give
$ A_i <= integral_0^infinity e^(-t)(1-e^(-t/a))^m dif t
 = a integral_0^1 u^(a-1)(1-u)^m dif u
 = m! / product_(j=1)^m (a+j). $
The substitution is $u=e^(-t/a)$, followed by repeated integration by parts. A zero increment among the other coordinates gives $A_i=0$. Equality at the positive maximum requires $w_i=0$ and every other increment equal to $1/a$, including when $m=1$.

For that maximizing $i$, all other $A_j$ vanish and $F=0$. Equality in the weighted average forces $b_i=1$, leaving $q=0$ and $b_j=0$ for $j!=i$. The two values at $i$ must have opposite signs and magnitude one. Because $B_j=0$ for $j!=i$, the other values can change pointwise scores without changing parity correlation. This freedom matters in Section 4. Dividing by $2^n$ proves the lemma. Averaging over heads bounds their minimum signed score by $P$.
#pagebreak()
= 3. A construction and a converse for one value position
Split an input into one bit $b$ and a word $z$ of length $m$. Use one head for each center $y in {0,1}^m$. Give the first token mass $1-epsilon$ and value $(-1)^b chi(y)$, with $0<epsilon<1$. Give the query and each other token baseline mass $epsilon/n$ and value zero. Add $1/a$ to each token mass where $z$ differs from $y$. The denominator is $1+d(z,y)/a$ for Hamming distance $d$, with contrast exactly $R$.

Multiplication by parity gives the signed output $(1-epsilon)(-1)^d/(1+d/a)$. Averaging over centers gives $(1-epsilon)P$ at every input by the integral in Section 2. Sending $epsilon$ to zero proves sharpness. Repeating this bank handles every positive multiple of $2^m$.

*Converse.* Restrict each head to nonzero values at at most one position, which may differ across heads, with query value zero. Fix $k$ and take a sequence approaching $P$. After normalization the parameters lie in a compact closure: masses are bounded by $R$, values by one, and denominators stay positive. Pass to a convergent subsequence with fixed bit orientations and value positions. Each limiting head must have correlation $P$, and the mean signed score must be constant, since its minimum and average both equal $P$.

By Lemma 2 each limiting head has one active coordinate $i$. Its signed score is
$ g_e(x)=(-1)^(d(x,e))/(1+d(x,e)/a), $
where $e$ is the cube edge with free coordinate $i$ and fixed remaining bits equal to the center. The distance to this edge ignores the free bit. The sign orientation is forced by positive correlation.

*Lemma 3.* A multiset of these scores has constant sum if and only if its edges give every vertex the same degree, counting multiplicity.

*Proof.* For a subset $S$ of coordinates set $chi_S(x)=(-1)^(sum_(j in S) x_j)$. For an edge with endpoints $u,v$, the sum $sum_x chi_S(x) g_e(x)$ vanishes if the free coordinate is in $S$. Otherwise factor the Laplace integral as in Section 2. For $s=abs(S)<=m$ the result in both cases is
$ (chi_S(u)+chi_S(v)) integral_0^infinity e^(-t) (1+e^(-t/a))^s (1-e^(-t/a))^(m-s) dif t. $
The integral is strictly positive. For the full coordinate set both the transform and the endpoint sum vanish. Thus the nonconstant Walsh coefficients vanish exactly when those of the vertex degree function vanish. The characters form an orthogonal basis by bit cancellation, proving the claim.

Counting endpoints now gives $2 k=2^n D$ for a common integer degree $D$. At $k=2^m$ this forces a perfect matching. Conversely any perfect matching yields an approaching construction by using its edge orientations and the same positive baseline perturbation.
#pagebreak()
= 4. Three unrestricted heads suffice on three bits
At $n=3$ and $R=5$, the ceiling is $P=2/15$. We exhibit three heads approaching it. Each head has a free coordinate $i$ and an edge center $y$ on the other two coordinates, ordered by increasing index. Use the limiting masses of Section 3. For the two remaining coordinates let $s,t$ indicate disagreement with the center. Assign their mismatch values $u,v$ as in Table 1. The limiting output is
$ h(x) = ((-1)^(x_i) chi(y) + 2u s + 2v t)/(1+2s+2t). $
#align(center)[
#table(columns:4,stroke:none,inset:(x:14pt,y:4pt),align:center,
table.hline(), [Free coordinate],[Center],[First value],[Second value],table.hline(stroke:0.45pt),
[1],[00],[−7/10],[7/10],[2],[01],[7/10],[−7/10],[3],[11],[−7/10],[7/10],table.hline())
#text(9.5pt)[Table 1. Parameters in coordinate order $(x_1,x_2,x_3)$.]
]
#let seg(x,y,u,v,c,w)=place(top+left,dx:x*1mm,dy:y*1mm,line(end:((u - x)*1mm,(v - y)*1mm),stroke:w+c))
#let cube(pairs)=block(width:56mm,height:35mm)[
#let pt(i) = (8+25*calc.rem(i,2)+10*calc.floor(i/4),27-17*calc.rem(calc.floor(i/2),2)-7*calc.floor(i/4))
#for i in range(8) {
 for j in (1,2,4) {
 if calc.rem(calc.floor(i/j),2)==0 {
 let (x,y)=pt(i)
 let (u,v)=pt(i+j)
 let hi=pairs.contains((i,i+j))
 seg(x,y,u,v,if hi {teal} else {rgb("#b6c5d1")},if hi {2.5pt} else {0.7pt})
 }}}
#for i in range(8) {
 let (x,y)=pt(i)
 place(top+left,dx:(x - 1.2)*1mm,dy:(y - 1.2)*1mm,circle(radius:1.2mm,fill:blue))
}
]
#align(center)[#grid(columns:2,gutter:7mm,align:center,cube(((0,1),(2,3),(4,5),(6,7))),cube(((0,1),(4,6),(3,7))),text(9pt)[Four parallel edges],text(9pt)[Three edges from Table 1])]
#text(9.5pt)[*Figure 1.* Each bold edge represents a head. On the left every vertex has degree one. On the right two vertices have degree zero. The extra token values compensate for the missing edges.]
#v(5pt)
Substitution gives the same signed sum $2/5$ at all eight vertices. To enter the strictly positive model, give the query and the two nonfree tokens baseline mass $epsilon/3$ each and reduce the free mass to $1-epsilon$. Keep increments two, match values zero and the listed mismatch values. The denominators stay fixed. Continuity gives the claimed supremum as $epsilon$ tends to zero.

Two heads cannot produce strictly positive parity margin. Multiplying the sum by both positive denominators gives a polynomial of degree at most two, whose parity correlation vanishes on three bits [1]. Thus three is minimal, whereas the restricted model needs four.
#pagebreak()
= 5. Extending the separation beyond three bits
The example in Table 1 can be replicated across the remaining bits if the mismatch values are adjusted. Let $n>=3$, $l=n-3$, $delta=1/a$ and define
$ c=1/4 (3a+n-2+(a(a+1))/(a+n-1)). $
*Proposition 4.* Whenever $c<=1$, the full value model has $Gamma_k=P(n,R)$ for $k=3 dot 2^l$. In particular, this uses three quarters of the least count under the one-position restriction. Table 2 gives explicit choices.

#align(center)[
#table(columns:5,align:center,inset:(x:10pt,y:4pt),stroke:none,
table.hline(),[Bits],[Contrast],[Coefficient],[Heads used],[Restricted minimum],table.hline(stroke:0.45pt),
[3],[5],[7/10],[3],[4],
[4],[7],[13/14],[6],[8],
[5],[17],[65/68],[12],[16],table.hline())
#text(9.5pt)[Table 2. Sufficient counts for the full model. Minimality is proved here only for three bits.]
]

*Proof.* For each of the three rows of Table 1 and each center on the last $l$ bits, append that center to the two fixed bits of the row. Use baseline mass one at the free coordinate and zero elsewhere in the closure. Every mismatch adds $delta$ to its mass. Replace $7/10$ by $c$ with the same signs, set the appended values to zero, and multiply all values by the parity of the appended center.

After signing by input parity, summing over appended centers replaces the reciprocal denominator at local distance $j$ by
$ H_j = sum_(t=0)^l binom(l,t) (-1)^t / (1+delta(j+t))
= a integral_0^1 u^(a+j-1) (1-u)^l dif u. $
The integral follows by expanding the last factor. Integration by parts gives $H_0/H_1=(a+n-2)/a$ and $H_2/H_1=(a+1)/(a+n-1)$. On the six local edge endpoints, the three rows together give $H_0-(1+delta c)H_1+H_2$. On the two missed vertices they give $3(delta c - 1) H_1$. Equating these expressions yields the displayed choice of $c$.

The signed sum is therefore constant. Its average per head is $P$ by the correlation calculation in Section 2, since mismatch values have zero correlation coefficient. For positive masses use the perturbation of Section 3 and multiply mismatch values by $(1-epsilon)delta/(delta+epsilon/n)$. Every numerator then scales by $1-epsilon$ while denominators stay fixed. This proves the claim.

For $n>=6$, $c>1$ for every finite contrast. This rules out the displayed replication scheme alone. The exact checks in `lift.py` cover 176 scores. `Lift676.lean` verifies the balancing identity given the ratios, and the six-bit obstruction.
#pagebreak()
= 6. A uniform construction in all dimensions
Instead of appending bits independently as in Section 5, we use their group parities to choose centers. This changes which mismatch values can correct each local score.

*Theorem 5.* For every $n>=3$ and $R>=17$, the unrestricted value positions permit $Gamma_k=P(n,R)$ at $k=3 dot 2^(n-3)$. This is an upper bound on the least sufficient count. The contrast threshold is sufficient as well.

*Construction.* Let $b=floor(n/3)$. Take three disjoint groups of $b$ coordinates each, with one distinguished coordinate in each group. Leave the at most two remaining bits outside the groups. Write $pi(x)$ for the three group parities and $K$ for its kernel. Each coset has $2^(n-3)$ members.
#align(center)[
#grid(columns:3,gutter:7pt,
..(1,2,3).map(i=>block(width:42mm,stroke:0.6pt+blue,inset:7pt,radius:3pt)[
#text(fill:blue,weight:"bold")[Group #i] \
#text(fill:teal)[●] #i #h(4pt) ○ #(i+3) #h(4pt) ○ #(i+6) \
#text(size:9pt)[Parity bit #i]]))
#v(3pt)
#text(9.5pt)[Figure 2. Nine-bit example. Filled positions are the three possible free coordinates. Every position in a group contributes to its parity.]
]
Head family $i$ uses free position $i$ among the three distinguished positions. Select a vector $y_i$ supported on those positions, with the following group parities. The last column gives the mismatch signs in the three groups.
#align(center)[
#table(columns:3,align:center,inset:(x:14pt,y:3pt),stroke:none,
table.hline(),[Family],[Group parities],[Mismatch signs],table.hline(stroke:0.45pt),
[1],[000],[$(0,-1,+1)$],[2],[001],[$(-1,0,+1)$],[3],[110],[$(-1,+1,0)$],table.hline())
#text(9.5pt)[Table 3. Group order is left to right. Ungrouped bits have zero mismatch value.]
]
Use every $z in y_i + K$ as a center, with addition modulo two. Put $u=x+z$, let $f$ be the free coordinate and let $d$ count ones in $u$ outside $f$. In the closure take the output
$ chi(z) ((-1)^(u_f) + delta c sum_(j!=f) s_j u_j)/(1+delta d), $
where $s_j$ is the group sign in Table 3, or zero for an ungrouped bit. Here $delta=1/a$ as before. Use the free mass and mismatch increments of Section 5. The same perturbation scales the numerator by $1-epsilon$ without changing the denominator, provided $0<c<=1$. Each limiting head has correlation $P$ because the correction is independent of the free input bit.
#pagebreak()
= 7. Balancing the group parities
*Proof of Theorem 5.* For a center $z$ the signed output equals the translate by $z$ of the signed output at center zero. Summing over $K$ kills every Walsh character except those indexed by unions of whole groups: a character outside this class changes sign on flipping two bits in one group or a single ungrouped bit. The surviving coefficients acquire a common factor $abs(K)$ and a phase $chi_S(y_i)$ in family $i$.

Let $l=n-2b$ and use the positive measure $dif mu=t^(a-1)(1-t)^(l-1) dif t$ on $(0,1)$. Define
$ B=integral_0^1 (1+t)^(2b) dif mu, quad J=integral_0^1 t(1+t)^(2b-2) dif mu, quad c=(a B)/(4b J). $
Use the unnormalized Walsh sum and $1/(1+delta d)=a integral_0^1 t^(a-1+d) dif t$. When the free bit lies outside $S$, summation over it kills the mismatch correction and doubles the free contribution. When it lies inside, the reverse holds. For one selected group, the two free contributions have opposite phases; the remaining correction cancels between its two opposite-sign groups. For all three groups, every correction cancels by the same symmetry.

For two selected groups, divide out $2a abs(K)$. The family with free bit outside contributes $B$ times its phase. In each other family one signed group lies inside and one outside. A mismatch inserts $t/(1+t)$ on a selected bit and $-t/(1-t)$ on an unselected bit, relative to the product for the nonfree bits. Their signs are opposite, yielding magnitude $2b delta c J$ per family. For pairs 12, 13 and 23 the signs of the free contributions are respectively $+,-,+$, and both corrections have the opposite sign in each case. Thus the residual is, up to sign, $B-4b delta c J=0$. The signed sum is constant.

*Admissibility.* Write $I_j=integral_0^1 t^j dif mu$. Integration by parts gives $(a+j+l) I_(j+1)=(a+j) I_j$. Monotonicity of the moments implies
$ a(I_j+2I_(j+1)+I_(j+2)) <= (4a+l) I_(j+1). $
Multiply by $binom(2b-2,j)$ and sum from zero through $2b-2$. This gives $a B<=(4a+l)J$. Since $16a<=n-1$ and $5n<=24b+1$ for $n>=3$, we obtain $0<c<=1$. The constant signed average equals $P$ in the closure and $(1-epsilon)P$ after perturbation. This proves Theorem 5.

The script `grouped.py` checks group sums for dimensions 3 through 13 at $R=17$, and directly evaluates all heads through dimension 7. `Group677.lean` checks the moment inequality, summation bound, dimension arithmetic and final cancellation identity. The character calculation above is a paper proof.
#pagebreak()
= 8. Exact checks and scope
The three-head construction can be checked without an optimizer. Table 4 gives the signed outputs of the limiting heads in Table 1. In particular, even the two vertices missed by the three edges receive the same total as the six endpoints.
#align(center)[
#table(columns:5,align:center,inset:(x:11pt,y:3pt),stroke:none,
table.hline(),[Input],[Head 1],[Head 2],[Head 3],[Sum],table.hline(stroke:0.45pt),
[000],[1],[−4/5],[1/5],[2/5],
[001],[−4/5],[1],[1/5],[2/5],
[010],[2/15],[2/15],[2/15],[2/5],
[011],[1/5],[1],[−4/5],[2/5],
[100],[1],[1/5],[−4/5],[2/5],
[101],[2/15],[2/15],[2/15],[2/5],
[110],[−4/5],[1/5],[1],[2/5],
[111],[1/5],[−4/5],[1],[2/5],table.hline())
#text(9.5pt)[Table 4. Exact signed contributions in the limit. The leftmost bit is coordinate one.]
]
*Reproduction.* The #link(repo)[public repository] includes five standalone Python scripts using rational arithmetic. Run each with Python 3. The script `three.py` checks the eight sums and ten positive perturbations per input. The script `peak.py` checks 756 inputs across dimensions two through seven and 119 additional mass tables, optimizing over scalar values by coefficient signs. The script `edges.py` checks 2, 9 and 272 perfect matchings in dimensions two, three and four. It also checks every multiset of one through five edges in dimension three.

*Formal verification.* In Lean 4.36, `Peak672.lean` verifies the algebraic envelope, aggregation and orbit identities. `Edge673.lean` verifies regularity given the character identities and nonzero transfer coefficients, and the resulting divisibility. The analytic bound, compactness argument, transfer calculation and attention realizations are mathematical proofs in this paper.

*Limitations.* The objective fixes a value scale and measures margin per head. The unrestricted universal head count in #link("https://github.com/BoundlessResearch/OpenProblems/pull/3357")[CS-H-AI-0027] allows arbitrarily small gaps and arbitrary values. Its general lower bound remains open. The least number of heads approaching the ceiling with all value positions available is also undetermined for general dimensions.

#text(size:10pt)[*Acknowledgments.* Boundless Research (contact email: boundlessresearchteam\@gmail.com) provided the problem platform. OpenAI Codex assisted with derivations, code, Lean verification and writing.]
= References
#text(size:10pt)[
\[1\] Rajmohan Rajaraman, Ravi Sundaram and Amanuel Tesfaye. _The Head Complexity of Boolean Functions in Single-Layer Attention._ #link(ar+"2609.04046")[arXiv:2609.04046], 2026.

\[2\] Daniel Hsu. _Lower Bounds for One-Layer Transformers That Compute Parity._ #link(ar+"2605.12171")[arXiv:2605.12171], 2026.]
