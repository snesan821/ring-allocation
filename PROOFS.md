# The exact ring bound

Sri Nesan · 27 December 2026

The answer to each part of [Obinna Okechukwu’s Problem 9.1, v2, 5 October 2026, p. 26](https://arxiv.org/pdf/2609.38726v2#page=26) is **yes**. The result holds for the second moment as well.

The uniform-rate theorem has two complete proofs. Sections 2–8 of [the paper](paper.pdf) give the hand proof, also available as [TeX](paper.tex). The [Lean proof](lean/Exact.lean) starts from the original process. The argument below follows the formal proof, giving the reductions, the principal inequalities, and links to the proofs of the estimates. Section 10 of the paper describes the differences between the two proofs.

## Match to the printed problem

| Printed convention | Formalization |
|---|---|
| Uniform cycle edge, lighter endpoint, fair tie | [Statement.lean](lean/Statement.lean) has marks `Fin n × Bool`. Each edge has two marks. Both choose the unique lighter endpoint, or one chooses each endpoint on a tie. `P` divides by $2n$. The chosen load increases by one. |
| Fullest load minus emptiest | `gap` takes maximum minus minimum of the integer coordinates. [gap2](lean/SmoothGap.lean) squares the resulting real number. |
| Flat start, all deterministic physical times | [StatementA.lean](lean/StatementA.lean) uses weights $e^{-nt}(nt)^k/k!$ at counts $k\ge0$. For independent unit-rate clocks, superposition gives that count law and the ordered labels are independent uniform edges. This last identification is the usual probability interpretation. Lean starts with the mixture. |
| The supremum on p. 26 is outside the expectation | The same constant works for all $t\ge0$. Each $t$ is fixed in advance. There is no pathwise maximum over time. |
| Every invariant law on normalized loads | Bounded nonnegative tests are invariant under adding a common integer. Subtracting coordinate zero picks a representative. [Clock.lean](lean/Clock.lean) proves equivalence of the discrete and clock definitions. [Equilibrium.lean](lean/Equilibrium.lean) proves existence and uniqueness on representatives. The final bounds allow either kind of invariance even without prescribing representatives. |

In particular, for every $n\ge3$ there are bounds with a **single absolute** $C$,

$$
\mathbb E_0 G(X^{[k]})^2\le Cn,\quad
\mathbb E_0 G(X_t)^2\le Cn,\quad
\mathbb E_\mu G^2\le Cn
$$

for every $k\in\mathbb N$, every real $t\ge0$ and every invariant probability $\mu$. The corresponding first moments are at most $\sqrt{C}\sqrt n$. The infinite-sum conclusions supply `HasSum` witnesses. This prevents a divergent series from being interpreted as zero. See [RootSquare](lean/RootTransfer.lean), [Root](lean/Target.lean) and the theorems `exactSecondMoment`, `problem9_1` and `ringExact` in [Exact.lean](lean/Exact.lean).

## Uniform ring proof, following Lean

Write $g_i=x_i-x_{i+1}$, $S_R=\sum_{i=0}^{R-1}|g_i|$, and $p_R(M)=\Pr_\mu(S_R\ge M)$. Indices are cyclic. Let $E_H$ be the mean of the first $H$ laws from zero, including time zero. For a bounded nonnegative shift-invariant function, $E_H f\to\mu f$ by [empirical_tendsto](lean/EmpiricalBound.lean). This uses subsequential limits and their common value on the support accessible from flat. For nonnegative unbounded functions one may first cap and then test against every finite subset of states. In particular the fourth moment of the gap is at most $10^{10}n^6$, both in equilibrium and for $E_H$ shifted forward by at most $H$ steps. See [PairFourth](lean/PairFourth.lean).

### 1. Local drift and a preliminary tail

The first input is the bound
$$
K\,\mathbb E_\mu\bigl[|g_i|\mathbf1_{\{|g_i|>K\}}\bigr]\le10^{32}(2+2\log K),\qquad K\ge1.
$$
The proof in [EdgeTail](lean/EdgeTail.lean) uses the finite two-copy variance argument in [Close](lean/Close.lean). The estimate in [Waiting](lean/Waiting.lean) sums the trivial bound for the first $n$ counts, starting the harmonic estimate thereafter. At a horizon $\lceil nK^2\rceil$ this puts $\log K$ in the estimate uniformly in $n$. Sections 2–5 give the corresponding probabilistic argument.

For two edges at distance $d$, choose $\epsilon=\pm1$, put $z=\min(\epsilon g_i,-\epsilon g_{i+d})$ and $A=\epsilon\sum_{v=1}^d(x_i-x_{i+v})$. Write $\mathcal L=n(P-I)$. The arrival rate at $i$ is $1+(\operatorname{sgn}g_{i-1}-\operatorname{sgn}g_i)/2$. Telescoping it gives $\mathcal L A\le-1$ when $z>0$. The minimum of the two oriented slopes has a supporting branch with nonpositive drift there. For $K\ge2$, $c\ge0$, $cd\le1$, [ValleyDrift](lean/ValleyDrift.lean) gives
$$
\mathcal L(z+\min(cA,K)-2K)_+^2+cK\mathbf1_{\{z>4K\}}
 \le16\mathbf1_{\{z>K/2\}}+cK\mathbf1_{\{|cA|\ge K\}}.
$$
The equal-branch and clipping cases use the upper tangents in [ValleyTest](lean/ValleyTest.lean). The generator term has nonnegative $E_H$ mean by telescoping from zero. For $d\le t$, $1\le t$, take $c=1/(2t^{19})$ and $K\ge t^{20}$. The last event forces some slope of magnitude $>t^{37}$ since $|A|\le d^2\max|g|$ on the arc. Iterating 72 times at ratio eight, then summing over both orientations and all pairs, gives the following [coherence bound](lean/Coherence.lean). In $r\le t$ consecutive edges the chance of finding both signs with magnitudes exceeding $4\cdot 8^{73}t^{20}$ is at most $2r^2\,64^{72}10^{34}t^{-72}$. The choice $t=M^{0.049}$ gives the exponents of the paper for sufficiently large $M$.

### 2. From a drop to the adjacent block

Here are the actual parameters of the formal proof. Work with $7R<n$, $R\ge1$, $7R\le t$, and $M=10^8Ra$ between $10^{140}t^{21}$ and $10^{140}t^{23}$. These hypotheses imply $a\ge4\cdot8^{73}t^{20}$. Denote the preceding exceptional bound for $r=7R$ by $e_0$. The direction of a large slope determines which sign to use. Reflection exchanges the two signs.

Fit the loads subject to downward differences at most $a$ in a segment. Let $F$ be the squared distance to this set and let $w$ be the nonnegative edge multipliers. The residuals are successive differences of $w$. A strict slack inequality forces $w=0$ at that edge. [Fitted](lean/Fitted.lean), [FitEnergy](lean/FitEnergy.lean) and [FitDrift](lean/FitDrift.lean) construct and verify the certificate. For $B\ge2$ the raw statistic $U_B=(\sqrt F-B)_+^2$ satisfies
$$
\mathcal L U_B + a\frac{(\sqrt F-B)_+}{\sqrt F}
  \sum_{i:w_i>0}(1-\operatorname{sgn}g_i)
 \le 4\,|\text{touched vertices}|\,\mathbf1_{\{\sqrt F\ge B/2\}},
$$
with weight zero at $F=0$. This follows from the one-job increments and the supporting estimate in [FitCut](lean/FitCut.lean). After dropping the nonnegative deficit term, capping $U_B/B^2$ at one preserves the drift upper bound divided by $B^2$.

The geometric fact in [ActiveCuts](lean/ActiveCuts.lean) concerns a segment of $r\le16R$ edges shorter than the cycle. Suppose $g\ge-\delta$ there and the positive slopes in a subinterval with $R$ edges of margin on both sides sum to at least $K$. If $r(a+\delta)\le K/100$, then $\sqrt F\ge\sqrt R K/16$ and every multiplier on the segment is positive. Indeed the residuals can rise by at most $a+\delta$ per step, and the central residual drop forces some prefix sum at least $RK/4$. A vanishing multiplier anywhere would keep all these sums at most $rK/100$.

Use the central five blocks for the capped statistic with $B=10^6\sqrt R Ra$ and all seven for the raw statistic with $B=\sqrt R Ra$. Off the exceptional event a central positive mass of at least $M/2$ forces the first statistic to be one. Positivity of that statistic in turn forces all outer multipliers positive and the outer weight at least one half. See [TwoFits](lean/TwoFits.lean). Applying the localized integer test to the inner statistic and charging deficits to the outer one gives [low_block](lean/LowBlock.lean). Its upper bound on the expected weighted count at slopes $\le ea$ in an interior block is $2000Re$ times the probability of absolute mass at least $Ra/8$ on the seven blocks plus $112Rea$ times the exception probability, for $0<e\le1$, $ea\ge4$.

A deficient next block has at least half its slopes small. Splitting the support into translates, reflecting and taking the limit gives [neighbor](lean/Neighbor.lean), with $S'_R$ the adjacent sum,
$$
\Pr(S_R\ge M,\ S'_R<Rea/2)
 \le56000e\,p_R(Ra/64)+450ea e_0 .
$$
For the central block, [retain](lean/CutPersistence.lean) telescopes the loss of the inner statistic against the initial event. The second lazy copy at a later step has its prescribed marginal conditional on the two starts. This permits the sign test against the first *initial* event. The difference of predictions pays for the remaining probability through [BlockCharge](lean/BlockCharge.lean) and [VarianceScale](lean/VarianceScale.lean). Combining these gives [weak](lean/WeakStationary.lean),
$$
p_R(M)\le 120000e\,p_R(Ra/64)+900ea e_0+
 \frac{10^{29}R(2+2\log(Ra))}{e^2(Ra)^2}.
$$
Put $e=10^{-40}$, $D=2^{36}$ and $P_*(M)=10^{700}(2+2\log M)$. [WeakStep](lean/WeakStep.lean) gives
$M^2p_R(M)\le(M/D)^2p_R(M/D)/4+R P_*(M)$.
If $R\le4^u$ and $10^{140}t^{21}D^u\le M$, iteration yields $M^2p_R(M)\le3R P_*(M)$ by [BlockBound](lean/BlockBound.lean). The terminal estimate before iteration uses the one-edge tail and costs order $R^2$.

### 3. A moment above two

Keep the same scale window. Write $b=10^{-49}$, $H_{K,B}(x)=\min((x-K)_+,B)^2$ and $W(R,K,B)=\mathbb E H_{K,B}(S_R)$. For $x=S_R$, $y=S'_R$ the pointwise inequality is
$$
(1+b)H_{K,B}(x)+H_{K,B}(y)
 \le H_{K/D,2B}(x+y)+b H_{K,B}(x)\mathbf1_{\{y<b\min(x,B)\}}.
$$
For $x\ge K$ the parent square root dominates $\sqrt{H_{K,B}(x)}+\min(y,B)$. Expanding its square pays the gain unless the displayed event occurs. For $x<K$ the first term vanishes. See [Capped](lean/Capped.lean).

Put $B=2^mK$. On the exceptional event with $x>K$, pick $M$ from $K,2K,\ldots,B$ with $M\le x$ and $\min(x,B)\le2M$. The lost square is at most $4M^2$ and $y<2bM<Rea/2$ for $a=M/(10^8 R)$. The neighbour estimate applies. The sum of $M^2$ for all scales satisfying $x\ge M/(64\cdot10^8)$ is at most $2D^2 H_{K/D,2B}(x+y)$ by [CapBudget](lean/CapBudget.lean). Indeed the top such scale is at most $D$ times the parent square root, and the squares form a geometric series. Combining the costs and using equal marginal expectations of the children gives [CapLimit](lean/CapLimit.lean),
$$
(2+b)W(R,K,B)
 \le (1+b/4)W(2R,K/D,2B)+4b(m+1)10^{650}/t^2.
$$
Here $10^{140}t^{21}\le K\le B\le10^{140}t^{23}$.

Take any integer $J\ge0$, $t=7\cdot 2^{100J}$, $K_J=10^{140}t^{22}$. Start at $R=1$, $B=K=K_J$. In $J$ doublings the cap doubles, the lower cutoff is divided by $D$ and $m$ increases by 37 each time. Since $D^{2J}\le t$ and $2^J\le t$, there is room for the whole iteration and another $J$ factors of $D$ below the last cutoff to apply the block bound. At the end, summing the block bound over the $37J+1$ thresholds costs at most $12(37J+1)2^J P_*(10^{140}t^{23})$. Provided $7\cdot2^J<n$, [CapIteration](lean/CapIteration.lean) absorbs the additive errors with contraction factor $\theta=1-b/20$ after division by block size. The slack works because $\theta^J t^2\ge1$ and $P_*\ge10^{700}$.

For $7\cdot2^J\ge n$, apply the fourth-moment estimate at $2K_J$ directly. In the other case $H_{K_J,K_J}(|g_i|)=K_J^2$ above $2K_J$. Thus both cases give [EdgeDecay](lean/EdgeDecay.lean),
$$
 (2K_J)^2\Pr(|g_i|>2K_J)\le10^{712}(J+1)^2\theta^J.
$$
Since $K_{J+1}/K_J=2^{2200}$, continuity gives some $\sigma>0$ with $(2^{2200})^\sigma\theta<1$. Split into the initial interval and successive annuli. The bound on the moment of order $2+\sigma$ is a constant times $1+\sum_J(J+1)^2((2^{2200})^\sigma\theta)^J<\infty$. [SlopeMoment](lean/SlopeMoment.lean) proves the supplied `SlopeGain`, with constants uniform in the ring, edge and invariant law.

### 4. Waiting and projection products

Fix the ring and any finite horizon $M$. For $0<d\le\min(1,\sigma)$ the bound on $\mathbb E|g_i|^{2+d}$ holds with an enlarged absolute constant under sufficiently long $E_H$, even after any shift of at most $M$ jobs. To see this, cap the observable at $L^3$ with $L=10^{10}n^6$. The pointwise remainder is at most $G^4/L$, whose mean is at most one. Use the bounded-test limit at each of the finitely many positions and shifts. This is [UsableSlope](lean/UsableSlope.lean). It avoids a convergence-rate assumption uniform in $n$.

There are $N=2n$ marks. A boundary is hit when the adjacent marks choose the same vertex. The age counts consecutive misses and starts at zero. At length $m_j=16384 n4^j$ let $Q_j$ be the expected number of boundaries missed throughout. For $1<b_0\le\min(3/2,2^d)$, [DyadicWait](lean/DyadicWait.lean) gives $m_j Q_j b_0^j\le Cn^2$. In fact split $4m_j$ into $3m_j$ and $m_j$, and use [split_total](lean/Midpoint.lean) at threshold $2^j$. The first term costs at most $Q_j/8$ and the second is controlled by the moment at the split. After scaling, the coefficient on the previous bound is at most $b_0/2<1$. Monotonicity between these lengths and summation give [WaitSeries](lean/WaitSeries.lean).

For any $h\ge1$ choose the first $j$ with $b_0^j\ge h$, put $T=m_j$ and choose a fixed integer $a$ with $b_0^a\ge4$. Then $T+1\le Cnh^a$. Let $L_T(X)$ count all missed subintervals longer than $T$, summed over boundaries in a list $X$. Reversal preserves this count. It pays for the total pre-job excess age $\sum_{s,i}(a_{si}-T)_+$ in either direction. For a list of length $k$, [WaitControl](lean/WaitControl.lean) gives $h\,\mathbb E L_T\le Ckn^2$. All these assertions are used inside the fixed finite horizon.

Write $F_T(r,X)=|X|r(T+1)+L_T(X)$. For any schedule of weights $0\le z_{si}\le1$ with total at most $r$ per step, any probability row $f$ and $\ell\ge0$, [LocalToll](lean/LocalToll.lean) gives
$$
\ell\sum_{s,i} z_{si}|\nabla_i f_s|
 \le 2\ell^2\operatorname{TV}(f)+129 F_T(r,X).
$$
Here $f_s$ is the row after $s$ cell projections. The estimate holds list by list, so choosing the arc after seeing the path is permitted.

For a list of length $2k$, put $W=10^4 F_0(N,X)/k$. By [WindowFuel](lean/WindowFuel.lean), $k$ times the largest row variation on any piece of length at least $k/3$ in either direction is at most $W$. [WindowMean](lean/WindowMean.lean) gives $\mathbb EW\le Cn^2$ and $W\le Cn^2 h^a+U$ with $U\ge0$, $h\mathbb EU\le Cn^2$. For $rh^{2a+2}\le8n$, taking the threshold for $h^2$ gives $h^2\mathbb E F_T(r,X)/k\le Cn^2$.

For a prefix of length $s$, write $P_s$ for the largest centered column energy. Let $V_s$ be the largest sum over rows of variations along an arc of $r$ boundaries, capped at two. The squared distance of any two such columns is at most
$$
 D_s=\min(4P_s,\ \text{largest row variation at }s\ \cdot V_s).
$$
The first term is the elementary square inequality. For the other, bound each difference by its row variation and its sum in absolute value by both the arc sum and the combined column masses. [ColumnsLocal](lean/ColumnsLocal.lean) proves these comparisons.

For $k\le s<2k$ one has $kP_s\le W$. The following bounds improve it in the ranges where a saving is needed. Put $B=2a+3$.

* **Short times.** If $kh^B\le n^3$, then $h\,\mathbb E\sum_sP_s\le Cn^2$ over this window. Take $r=\lceil n/h^{2a+2}\rceil$ when the argument is at least one. On the second half of the reversed prefix use $\ell=k/h$ and the moving average weights of [Spread](lean/Spread.lean). By [EarlyPeak](lean/EarlyPeak.lean), $hkP_s\le hk/r+4W+258h^2 F_T(r,X)/k$. The expectation bound follows. For $k=1$ or a smaller argument of the ceiling, $P_s\le1$ suffices as shown in [PeakWindow](lean/PeakWindow.lean).
* **Long times.** If $k\ge n^3h^B$, centered matrix multiplication and Cauchy give $k^2P_s\le2nW^2$ by [LatePeak](lean/LatePeak.lean). When $W\le2Cn^2h^a$ this yields $hkP_s\le C'n^2$. Otherwise $kP_s\le W\le2U$. This proves the same expected sum bound, with no independence assumption.
* **Spatial saving.** Put $g=h^{a+1+B}$. If $n^3\le kh^B$ and $rg^{2a+2}\le8n$, apply the localized charge at $\ell=k/g$ to each row, using the same maximizing arc for them all. [ScanWindow](lean/ScanWindow.lean) gives $g\sum_s V_s\le2n(2W+129g^2 F_T(r,X)/k)$. Thus $h^{a+1}\mathbb E\sum_s V_s\le Ck$. Now $k\sum_sD_s\le W\sum_s V_s$ and $\sum_s V_s\le2k$. Splitting $W$ at its cutoff proves $h\,\mathbb E\sum_sD_s\le C'n^2$ by [SpatialWindow](lean/SpatialWindow.lean).

Take $k=2^m$, $q=|m-\lfloor\log_2(n^3)\rfloor|$, $u=\max(j,q)$ and $h=(1+u)^{10}$. Use $j=0$ for $P_s$, and $2^j\le2n$, $r2^j\le8n$, $r\le2n$ for $D_s$. Put $A=(a+1+B)(2a+2)$. When $2^u\ge2h^{B+A}$ and $u=q$, the window is short or long by the definition of $q$. When $u=j>q$, either the window is short or the spatial saving applies since $h^A\le2^j$. In the remaining case $h$ is bounded by an absolute constant because exponentials dominate polynomials. There use $D_s\le4P_s$ and $\mathbb E W\le Cn^2$. This proves [JointDecay](lean/JointDecay.lean).

Since $h\ge(1+j)^8(1+q)^2$, summing costs at most $4/(1+j)^8$ times the common bound. Each distance occurs at most twice and $\sum_{i\ge1}i^{-2}\le2$. For $s=0$ use $P_0\le1$ and $(1+j)^8\le C2^j\le2Cn$. A final partial window can be extended by nonnegativity. [ListWindows](lean/ListWindows.lean) uses the prefix laws of the longer lists. In the actual variance sum for a horizon $m\le M\le H$, the $s$-step list starts after $m-1-s$ extra jobs. Its nonnegative expectation from $E_H$ is at most twice the one from $E_{2H}$ without this shift, by inclusion of summation ranges. Thus the slope bound for $E_{2H}$ up to $2M$ gives [ColumnBudget](lean/ColumnBudget.lean),
$$
\sum_{s<m}\mathbb E P_s\le C n^2,\qquad
(1+j)^8\sum_{s<m}\mathbb E D_s\le C n^2
$$
for precisely these shifted histories.

### 5. Compare the loads

Take $J=\lceil\log_2 n\rceil$. Write the $2^J$ consecutive vertices from zero, wrapping if needed, and repeatedly halve the list. At depth $j<J$ each parent has two children of length $l=2^{J-j-1}$. Use one contrast $w$ per parent, half the difference of the uniform weights on its children. Each child average differs from the parent by this contrast up to sign. Even with repeated visits, the weights sum to zero, have absolute sum at most one, and have total variation at most $2/l$ by telescoping. Starting at the mark just before the parent, $r=\min(2n,6l)$ steps suffice to cover its lifted support, with $r2^j\le8n$. See [SiblingWeight](lean/SiblingWeight.lean) and [SiblingArc](lean/SiblingArc.lean).

Given the starting state $x$, let $y$ be the state after $m$ steps, $z=y-\mathbb E_x y$ and $Y_j$ the largest absolute contrast of $z$ at depth $j$. Reveal the jobs successively. The martingale of each contrast has jumps bounded by one. Two trajectories differing by one job differ by a single extra unit after each further common job. Randomizing the common marks inside each cell of equal choices leaves their law unchanged and evolves the extra unit by the cell averaging matrices of Section 3 of the paper, by [tag_formula](lean/Tag.lean). The sum of the lifted weights can be nonzero. Subtract a common centered column and restore it with coefficient of absolute value bounded by the variation of $w$. By [LiftContrast](lean/LiftContrast.lean) and [SiblingCost](lean/SiblingCost.lean) a common bound for the conditional second moment of a jump with $s$ more jobs is
$$
v_s=\frac1{2n}\mathbb E_{\rm current}\left[128D_s+\frac8{l^2}P_s\right].
$$

For $l\ge(j+1)^4$ the expected sum of these bounds is at most $68Cn/(j+1)^8$. Use $p=j+1$, for which $2^j\le3^p$. Section 8 (with $h$ in place of $p$) proves the smooth maximum inequality by bounding the expected increment of $(\sum_i (z_i^2+4p^2)^p)^{1/p}$ by $54p v_s$. [ContrastMax](lean/ContrastMax.lean) gives $\mathbb E Y_j^2\le12p^2+54p\sum_s\mathbb E v_s$. Since $p^6\le C'2^j\le2C'n$, this is at most $C''n/p^4$.

For $l<p^4$ let $Z(y)$ be the maximum absolute slope of $y$. Put $L=2^{\lfloor J/4\rfloor}$. By splitting at $L$,
$$
 L^d\mathbb E Z^2\le L^{d+2}+\sum_i\mathbb E|g_i|^{2+d}\le(2+C)n .
$$
Here the starting average is $E_H$ with the slope bound valid up to $M$. Since $(1+J)^{12}\le C'L^d$, this gives $(1+J)^{12}\mathbb E Z^2\le C'' n$. Pair corresponding vertices in the children. Each pair is $l$ steps apart, so $Y_j\le l(Z(y)+\mathbb E_x Z)$. Conditional Jensen gives the same $C n/p^4$ bound as above. See [SlopeMaximum](lean/SlopeMaximum.lean), [FineLevels](lean/FineLevels.lean) and [LevelEstimate](lean/LevelEstimate.lean).

Every server occurs at a leaf. In the difference between two leaves the common root average cancels, giving
$$
 G(y)^2\le2\,\operatorname{range}(\mathbb E_x y)^2+8(\sum_{j<J}Y_j)^2.
$$
The expected square in the second term is at most $2\sum_{j<J}(j+1)^2\mathbb E Y_j^2\le4Cn$ by weighted Cauchy. See [DyadicTree](lean/DyadicTree.lean) and [ChainGap](lean/ChainGap.lean).

### 6. Close the stationary estimate and transfer it

For any fixed count $k$ put $M=n^{3100}$ and take $H\ge\max(M,2k)$ large enough for the two finite slope bounds used above. [SquareMemory](lean/SquareMemory.lean) supplies some $m<M$ for which the expected squared range of the conditional means under $E_H$ is at most $10^{130}n$. This finite coupling estimate is part of the earlier proof. Thus the $m$-shift of $E_H$ has second gap moment at most $(2\cdot10^{130}+32C)n$. By [start_square](lean/SquareSandwich.lean), the flat expectation at count $k$ is at most eight times this. Indeed common marks preserve coordinate order and common translations. Sandwich the comparison trajectory between translates of the flat trajectory, square the gap inequality and average both endpoints of the comparison over a window of length $H$.

The bound holds for every $k$ with the same constant. [stationary_bound](lean/Stationary.lean) passes it to the given invariant law by bounded tests and finite subsums. This proves [sharpStationary](lean/SharpStationary.lean). The slope gain used here already held for this law using only the earlier estimates. There is no dependence on the desired sharp bound.

Finally [RootTransfer](lean/RootTransfer.lean) uses the existing normalized equilibrium and the common-mark sandwich to bound **all** flat counts by four times its second moment. The Poisson weights sum to one and preserve a uniform bound. Translation-invariant tests with truncation cover any choice of representative. Cauchy's inequality gives the first moments. [Exact](lean/Exact.lean) combines the conclusions.

## Attempts to break the hand proof

The first eight checks below follow the earlier formal proof record. The tests below describe where an apparently harmless weakening would fail. The second reading concerned the earlier hand proof.

1. **Could the earlier tail argument assume its conclusion?** Section 2 gives integrability for each fixed ring. Thus the supremum used in Section 5 is finite before the inequality $A\le C\sqrt A+A/2$ is used to remove the dependence on the ring.
2. **Could a steep slope have changed sign inside the window?** Start the window in stationarity and proceed forward. From the last nonpositive value a positive slope restarts at one and has nonpositive compensator while positive. A fluctuation of size $M^{0.99}/8$ from the beginning gives at most twice this between two instants. The endpoint tail times the number of tested edges costs $O(M^{-3.6+0.001}\log M)$. The error in integrating second differences is $O(M^{0.002-0.05})$. Both exponents suffice. This argument needs no reversed Markov kernel.
3. **Could the fit be large but miss the test edges?** A single constraint carrying most of the drop makes the location important. In Section 6.1, $U>0$ forces positive mass at least $M/30$ within the inner interval. For each relevant outer cut at least $1/16$ of the crossing pairs span that interval. The mean drop is thus at least $M/480-o(M)$ against a fitted difference at most $16M/10^6$. The prefix residual is strictly positive. The outer test has derivative one even for very large energy. Clipping both tests at one would lose this control.
4. **Could a rare exception overwhelm the small-slope estimate?** Expanding the product generator requires the *updated* cutoff in the term multiplying the increment of the integer test. Replacing it costs the jump envelope times $O(b)$, supported on an event of probability $O(p)$. The deficit error is at most $O(b M^{-7/2})=O(M^{-5/2})$. At zero the two one-sided increments each contribute $1/2$. In the persistence step Cauchy is applied to the martingale on the event of unequal endpoints using its unconditional second moment.
5. **Could the two copies invalidate the lower bound?** Given the starts, either marginal evolves by the lazy transition. Integrating over the independent second start gives its later sign law conditional on the first start. This suffices for the first initial event. Later states can be correlated. The error from losing that initial event is paid separately.
6. **Is the gain uniform as the exponent approaches two?** The lost term is paid at $c_0M$ using the smaller parent cutoff $c_0 K/4$. The geometric sum is uniform for $q\ge3/2$ and the loss coefficient is quadratic in $\epsilon$, versus a linear gain. The terminal integral would diverge at two. Choose $q$ only after fixing the contraction and number of scales. For the last block $R_*\le K^{1/5000}\le K_*^{1/2000}$, as required. For the small-ring alternative the fourth moment costs $O(K^{6/5000+q-4})$. The formal proof avoids this integral with the doubling cap.
7. **Could selecting a worst arc bias the waiting cost?** The pathwise inequality allows any schedule. A single arc works across the rows. The arc maximum is inside the norm estimate. In Section 7 the two window exponents after interpolation are $(1-a)(1-\omega)-\omega>0$ and $(1-p)(1-\omega)+\omega<0$. Each time tail sums. The long-time product bound uses Cauchy on the two marginal $p$-moments.
8. **Could wrapping, lifting or periodicity lose a logarithm?** For $n=3$ with loads $(0,1,0)$ the six marks choose the three servers with counts $(3,0,3)$. The server contrast $(1/2,-1/2,0)$ has lifted sum $3/2$. The boundary correction is essential. In the hand proof the stopped blocks leave exponent $\nu+1/(2+\sigma)<1/2$. In Lean the small blocks are handled one level at a time. Finally the total load modulo $n$ has a deterministic phase. The hand proof only needs decay of conditional centered means, obtained via the variance difference at a fixed reachable state and uniform fourth moments. The formal proof uses the finite horizon from step 6 of the formal argument.

## Unequal rates, by hand

Section 9 proves a quantitative limit for a cut that is close to saturation. Here is the argument with the error terms separated. It is independent of the formal cycle proof. Take a connected graph with $n\ge 2$, positive rates $\lambda_e$ summing to $n$, no removals, and fair greedy allocation. Let $\mathcal L F$ be the sum over edges of rate times expected increment in $F$, averaging the tie bit. For each nonempty proper $S$ write

$$
\delta(S)=|S|-\sum_{e\subseteq S}\lambda_e.
$$

**Stability.** An invariant probability on profiles modulo shifts exists precisely when all these numbers are positive. The qualitative routing criterion in [Menshikov, Sisko and Vachkovskaia, 4 May 2011, Remark 2.1 and Theorems 3.1 and 3.3](https://arxiv.org/pdf/0709.0121#page=10) treats general neighbourhoods. We prove the graph case directly.

Let $Z=x-\bar x\mathbf1$ and $Q=\|Z\|^2$. Poissonization preserves the invariant probabilities in both directions, by averaging over job counts and taking the derivative at zero on bounded tests. If $H_S$ is the instantaneous rate of jobs sent into $S$ on crossing edges, the drift of $\sum_{i\in S}Z_i$ is $H_S-\delta(S)$. Its stationary expectation vanishes by first clipping the sum at $\pm K$. The clipped increments converge to the original increments and are bounded by one. Every normalized state can reach flat in finitely many jobs by raising successive minima, using connectivity and positive rates. An invariant probability has some atom, hence gives flat positive mass. On flat, $H_S>0$ by fair ties. This proves necessity, including the equality case.

Write $S_j=\{i:x_i\ge j\}$ for $\min x<j\le\max x$. A unit job at $i$ changes $Q$ by $2Z_i+1-1/n$. The chosen load on $e$ before the job is $\min_{i\in e}x_i$. Expand it as $\min x+\sum_j\mathbf1_{e\subseteq S_j}$ and expand $\bar x$ using $|S_j|/n$. Subtracting yields

$$
\mathcal L Q=n-1-2\sum_j\delta(S_j).
$$

For $d=\min_S\delta(S)>0$, the right side is at most $n-1-2dG$. For $U=\sqrt{1+Q}$, concavity gives $\mathcal L U\le(n-1-2dG)/(2U)$, bounded above by a strictly negative constant off a finite set since $G\ge\sqrt{Q/n}$. The jumps of $U$ are bounded by one. For sufficiently small $\alpha>0$, Taylor expansion gives $(I+\mathcal L/n)e^{\alpha U}\le(1-b)e^{\alpha U}+B$ for some $0<b<1$ and finite $B$ depending on the system. Iteration from flat makes the Cesàro laws tight and bounds their exponential moments. Each subsequential limit is invariant by telescoping on bounded tests, with the same moment bound by truncation. Uniqueness follows by scaling two invariant measures to agree at flat. The absolute value of their difference is invariant by the triangle inequality and equality of total masses. It vanishes at flat so must be zero by reachability.

**A quantitative comparison.** Fix $A$ with $\delta(A)=\varepsilon$ and all other slacks at least $c$, where $0<2\varepsilon\le c\le1$. For $T$ exponential of rate 2 we prove

$$
\sup_{\operatorname{Lip}(f)\le1}
  |\mathbb E_\pi f(\varepsilon G)-\mathbb E f(T)|
  \le 26n^2\sqrt{\varepsilon}/c .
$$

Put $a=|A|$, $b=n-a$, $\kappa=1/a+1/b$, $D=\bar x_A-\bar x_{A^c}$, $H=H_A$ and $h=\mathbf1_A-(a/n)\mathbf1$. Since $\|h\|^2=1/\kappa$ and $\langle Z,h\rangle=D/\kappa$, the distance from $Z$ to the ray spanned by $h$ is $V=\|Z-D_+h\|$. Let $L=(\min_A x-\max_{A^c} x)_+$ and $R=G-L$. Exactly $L$ of the upper sets equal $A$. Subtracting $L$ on $A$ makes the two ranges touch if $L>0$, and in every case leaves range $R$. Hence $V\le\sqrt n R$.

The jumps $1/a,-1/b$ of $D$ have rates $a+H-\varepsilon,b-H+\varepsilon$. Thus $\mathcal L D=\kappa(H-\varepsilon)$ and $\mathbb E_\pi H=\varepsilon$. By the tangent inequality for $z\mapsto z_+^2$ applied to $V^2=Q-D_+^2/\kappa$,

$$
\mathcal L V^2\le n-1-2\varepsilon L-2cR-2D_+(H-\varepsilon)
 \le n-cV/\sqrt n .
$$

Indeed $D_+-L\le R$. The variable $W=\sqrt{1+V^2}$ changes by at most one since distance to a set is Lipschitz. For a jump $u$ of $W$,
$\Delta(W^3)=3W\Delta(W^2)/2+3Wu^2/2+u^3$.
Consequently $\mathcal L W^3\le4nW-3cWV/(2\sqrt n)$. All these moments are finite for each system by stability. Integrating and using $V\le W\le1+V$ gives
$v^2\le(8n^{3/2}/3c)(1+v)$ for $v=\|V\|_{L^2(\pi)}$. This implies $v\le4n^{3/2}/c$ by substitution in the quadratic. The residual range gives $|G-D_+|\le2V$. If $D<0$ then $|D|\le G\le2V$, so $|G-D|\le4V$ always. If $H>0$ and $D\ge0$, some crossing edge has its $A$ endpoint no higher than its outside endpoint. Thus $D\le2V$ on that event.

For any 1-Lipschitz $f$ on the real line, define $g(x)=\mathbb Ef(T)-\mathbb Ef(x+T)$. Since
$\mathbb Ef(x+T)=2e^{2x}\int_x^\infty e^{-2s}f(s)\,ds$,
$g'/2-g=f-\mathbb Ef(T)$. We have $g(0)=0$, $|g'|\le1$ by the Lipschitz bound on $g$, and $g'$ is 4-Lipschitz by the equation. A primitive $F$ of $g$ grows at most quadratically. Its quadratic Taylor remainder at jump $u$ is bounded by $4|u|^3/6$ by integrating the Lipschitz bound twice.

At $X=\varepsilon D$ use $\mathbb E_\pi\mathcal L F(X)=0$. The rate-weighted sum of squared jumps of $D$ is $\kappa[1+(1/a-1/b)(H-\varepsilon)]$ and has mean $\kappa$. The absolute third jump moment is no larger. Divide the Taylor expansion by $\kappa\varepsilon^2$. The absolute value of the expectation of $(H/\varepsilon-1)g(X)+g'(X)/2$ is bounded by $\mathbb E|H-\varepsilon|/2+2\varepsilon/3\le5\varepsilon/3$. Since $|g(X)|\le\varepsilon|D|$ and $|D|\le2V$ wherever $H>0$, the first error below follows by Cauchy–Schwarz from $0\le H\le n$ and $\mathbb E H=\varepsilon$.

$$
\begin{aligned}
|\mathbb E f(X)-\mathbb E f(T)|&\le2v\sqrt{n\varepsilon}+5\varepsilon/3,\\
|\mathbb E f(\varepsilon G)-\mathbb E f(X)|&\le4\varepsilon v .
\end{aligned}
$$

Substitution of the bound on $v$ proves the claim. Taking $f(x)=x$ gives the mean asymptotic when $n^2\sqrt\varepsilon/c\to0$.

**Counterexample on stable rings.** For even $n=2m\ge4$ put $\varepsilon=n^{-8}$. On $m$ consecutive edges take rate $1+(1-\varepsilon)/m$ and on the others $1-(1-\varepsilon)/m$. They sum to $n$. The $m+1$ vertices of the fast path form $A$ with slack $\varepsilon$. If $S$ is connected and contains $A$ properly it includes a slow edge, while a disconnected $S$ has at least two components. Each proper induced subgraph is a forest. Its slack equals the number of components minus the internal excess over unit rates. Thus the slack is at least $1/m$ for connected $S\ne A$ and at least $1+\varepsilon$ for disconnected $S$. Take $c=1/m$. The error bound is $13/n$, so $\mathbb E_\pi G\sim n^8/2$ although each rate differs from one by less than $2/n$. Any $\varepsilon=o(n^{-6})$ gives $\mathbb E_\pi G\sim1/(2\varepsilon)$, so the power eight is only a choice. A uniform bound at fixed counts from flat would pass to equilibrium by averaging and then truncating the gap. A uniform physical-time bound also passes to equilibrium by averaging the clock laws, using tightness from the exponential bound and Poisson mixing. Thus neither uniform square-root estimate extends to this family.

## Additional attacks in this edition

I tried to make the following steps fail before closing the paper.

* **Does periodicity change the answer?** At $n=3$, after exactly 27 jobs from flat I get $\mathbb E G=636968340634/847288609443$, about 0.752. The profile always has total zero modulo three. The stationary phase is uniform because one step adds one modulo three. Thus numerical results at the cubic horizon cannot be read as draws from equilibrium. The common-mark comparison works at each count, including zero.
* **Can an exponent change break the doubling argument?** Contraction is chosen first, then $\eta$, then $\beta$, and only at the end $q$. Taking $q=2$ at the terminal integral loses integrability. The hand proof uses $q<2$ and the Lean route caps the square. I compared the rendered martingale bound against the original as well. The logarithmic exponent in Lemma 13 is now called $h$, and the waiting exponent in Section 7 is $\tau$.
* **What if the two starts become dependent?** A common mark with a common fair update coin when they agree makes this happen immediately. For a disagreement, one must update only the chosen copy. These two cases give the lazy marginal law after conditioning on both starts. The argument uses an event at the first start against the second trajectory. Using the two current states as independent would invalidate the bound.
* **Can simultaneous bottlenecks defeat the weighted conclusion?** The comparison needs the lower bound on *every other* nonempty proper set. Without it the estimate for the residual drift fails. On the proposed ring a disconnected set can include all fast edges and no slow edge, for example the path and one isolated vertex at $n=8$. The component term in the slack is essential. The paper now treats disconnected sets separately. The program checks this case explicitly.
* **Does a missing sign at the boundary change the leading constant?** $D$ can be negative, and a crossing job can be won on a tie. The distance must be to a ray. Projecting on the whole line would lose the estimate on $|D|$ when $H>0$. I checked both jump rates and the conditional second moment by expanding the transitions over edges including both tie outcomes. As a further check, applying stationarity directly to $D^2$ yields $\varepsilon\mathbb E D=1/2+\mathbb E[DH]$. This recovers the same constant for the mean without the exponential comparison.

The hand proof of the $\sqrt n$ bound was read line by line by Anthropic's Claude Opus 5.6. A later run of the same model read this manuscript, compared the Lean statements with the printed problem, and rechecked Section 9 and the clock derivation by hand and on small cases. It did not review the Lean proofs. There has been no human referee.

## Small cases and reproduction

Run `python3 -B verify.py` and `python3 -B check_sharp.py` from this directory. Both passed on 27 December 2026. The [second program](check_sharp.py) enumerates counts by the incident edges, cross-checks the mark multiplicities at every visited state, and divides by $(2n)^{10}$. A second enumeration branches directly on edges and ties, subtracts the minimum and identifies rotations after each job. The two calculations agree exactly in both moments and the normalized states retain the phase modulo $n$.

| $n$ | $\mathbb E_0 G$ after 10 jobs | $\mathbb E_0 G^2$ after 10 jobs |
|---|---:|---:|
| 3 | 7501/6561 | 3203/2187 |
| 4 | 2781707/2097152 | 4703487/2097152 |
| 5 | 43188827/25000000 | 475549457/125000000 |
| 6 | 280330891/161243136 | 1187749345/322486272 |

The same program checked the generator in both orientations on 117,000 cases, including 4,481 charges away from the clip. It checked 3,730 capped inequalities and their payments with the exact tiny gain, including 562 cases where both children saturate. Of 11,112 contrasts, 8,388 had nonzero lifted sum. It checked 70,800 column comparisons and 540 moving-arc estimates in both reading directions. All these calculations use integers or fractions. The [first program](verify.py) also checks the fit, the integer test, localized charges, row histories and tag identities. The [audit guide](AUDIT.md) gives the counts and replay procedure.

Finite checks cannot resolve the asymptotic improvement. In the hand proof even $R=2$ requires $M\ge2^{1000}$. The proof gives an absolute constant without a practical estimate of its best value.


For Figure 2, [measure.py](measure.py) recomputes the mean at exactly $n^3$ jobs by integer path counts for $n=3,4,5$. Reflections permute edges and reverse the tie bits, so replacing a state by its dihedral representative preserves all transition multiplicities on classes. The program checks total mass at every step. At ten jobs this enumeration also agrees with the uncompressed one. The simulation starts afresh for each run and uses rejection to give an exact multiple of $2n$ possible mark inputs. [measurements.tex](measurements.tex) records the exact fractions and the plotted values. [verify.py](verify.py) recomputes the points and bars from [measurements.csv](measurements.csv). It also checks all 1,352 nontrivial cuts at $n=4,6,8,10$ and 810 profiles on the two smallest unequal-rate rings. It verifies the drift identity, the first two conditional jump moments of the difference of means, the projection inequality and the crossing condition. These are finite checks of the argument.
