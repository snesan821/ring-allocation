# Proof guide and audit

Sri Nesan · 27 December 2026

[The paper](paper.pdf) and [the formal proof](lean/Exact.lean) give the same answer to both questions on [page 26 of Okechukwu v2](https://arxiv.org/pdf/2609.38726v2#page=26). A reader can start by comparing that page to [page 1](paper.pdf#page=1), then checking the short [consumer of Exact](lean/tests/Problem.lean). The proof record in [PROOFS.md](PROOFS.md) includes the formal route, attempted counterexamples and the separate hand derivation for unequal rates.

## Translation into Lean

| Printed model | What to inspect |
|---|---|
| One uniformly sampled edge, one job, fair ties | [Statement](lean/Statement.lean) takes integer loads indexed by `Fin n`. Addition of one on this index wraps. `pick` uses the Boolean bit only on equality. `P` averages over all $2n$ marks, each with weight $1/(2n)$. |
| Flat start and fixed counts | The zero function is flat. Changing the common initial integer commutes with every update. `P^[k]` is the transition on observables iterated exactly $k$ times. The observable is `gap` or its square [`gap2`](lean/SmoothGap.lean). |
| Deterministic time, rate one per edge | [StatementA](lean/StatementA.lean) uses `poisson (n*t) k`. Section 10 derives this mixture from independent clocks by the density of the first ring and the independence of its label. That identification is outside Lean. |
| Every invariant law on normalized profiles | [StatementA](lean/StatementA.lean) tests bounded nonnegative functions unchanged by shifts. Such tests include indicators of individual normalized states. [Clock](lean/Clock.lean) proves `clock_iff`. [Equilibrium](lean/Equilibrium.lean) chooses representatives with coordinate zero equal to zero for the uniqueness assertion. |
| One constant for every size, time and law | Read [RootSquare](lean/RootTransfer.lean) and [Root](lean/Target.lean). The existential constant precedes $n\ge3$ and the three universal quantifiers. The stationary bounds permit arbitrary representatives. Infinite sums come with `HasSum` convergence witnesses. |

The proof uses the [stationary comparison](lean/RootTransfer.lean) at a prescribed count, including count zero. Periodicity of the total modulo $n$ prevents using convergence of successive count laws as a shortcut. There is no assertion about stopping times.

## Statement map

All names below are relative to `RingGap`. Click a name to go to its declaration. The main conclusion and slope moment agree in both proofs. Some intermediate hand lemmas have a different form or a narrower use in Lean. In those rows the link points to the estimate that performs the same job. The table labels the differences.

| Paper | Lean names under `RingGap` | Scope |
|---|---|---|
| [Theorem 1](paper.pdf#page=1) | [`equilibrium`](lean/Equilibrium.lean#L48), [`ringExact`](lean/Exact.lean#L18), [`exactSecondMoment`](lean/Exact.lean#L20), [`problem9_1`](lean/Exact.lean#L23) | Full result. The stationary step is [`sharpStationary`](lean/SharpStationary.lean#L10) and the transfer is [`rootSquare_of_stationary`](lean/RootTransfer.lean#L82). |
| [Lemma 2](paper.pdf#page=4) | [`survive_bound`](lean/Survival.lean#L81), [`split_miss`](lean/Midpoint.lean#L59), [`miss_length`](lean/Misses.lean#L30) | A stopping estimate at one boundary and a recursion summed over boundaries. Finite windows replace the stationary formulation. |
| [Lemma 3](paper.pdf#page=4) | [`runs_rev`](lean/Runs.lean#L45), [`both_cost`](lean/Waiting.lean#L91) | Both time orders. Reversing a list preserves the count of missed subintervals. |
| [Proposition 4](paper.pdf#page=4) | [`forward_decay`](lean/Trace.lean#L44) | The deterministic inequality with the same 32 and 2048. |
| [Lemma 5](paper.pdf#page=5) | [`charge`](lean/Charge.lean#L28), [`product`](lean/Product.lean#L74), [`Arc.product`](lean/LocalProduct.lean#L49) | One step, general cutoffs for row weights, and time-dependent weights at equal cutoffs. These specializations suffice. |
| [Corollary 6](paper.pdf#page=6) | [`block_forward`](lean/Sums.lean#L80) | Trace cost for a finite history given the waiting bound. |
| [Lemma 7](paper.pdf#page=6) | [`variance`](lean/Martingale.lean#L49), [`sum_forward`](lean/Sums.lean#L93), [`slow_from_tails`](lean/SlowVariance.lean#L49) | Finite conditional variances, summed ordinary estimates and the lazy extension. |
| [Proposition 8](paper.pdf#page=7) | [`close`](lean/Close.lean#L41), [`invariant_tail`](lean/EdgeTail.lean#L55) | Explicit bound on the truncated first moment giving the asserted uniform bound for A. |
| [Lemma 9](paper.pdf#page=8) | [`Valley.coherence`](lean/Coherence.lean#L76) | Different proof. For $t=M^{0.049}$ the threshold is $O(M^{0.98})$ and the union bound costs $O(M^{-3.526})$. |
| [Proposition 10](paper.pdf#page=11) | [`Fit.slopeGain`](lean/SlopeMoment.lean#L47) | Same uniform moment. See [`SlopeGain`](lean/SlopeTarget.lean#L7). A capped square replaces the near-quadratic excess. |
| [Lemma 11](paper.pdf#page=13) | [`Sharp.early_window`](lean/PeakWindow.lean#L54), [`Sharp.late_window`](lean/PeakTail.lean#L8) | Bounds sums of peak column energies over short and long windows. The hand proof instead controls an entry maximum in an $L^\tau$ norm. |
| [Proposition 12](paper.pdf#page=13) | [`Sharp.spatial`](lean/SpatialWindow.lean#L29), [`Sharp.gain`](lean/JointDecay.lean#L62), [`Sharp.budget`](lean/ColumnBudget.lean#L27) | A finite, depth-indexed bound with factor $(j+1)^{-8}$ replaces the power of the arc length. |
| [Lemma 13](paper.pdf#page=14) | [`Sharp.increment`](lean/ContrastStep.lean#L48), [`Sharp.maximum`](lean/ContrastMax.lean#L47) | The finite contrast martingales used in the theorem, with the same 12 and 54. The stated general martingale lemma is proved by hand. |

### Numbered displays

The page points to the beginning of each group. The Lean names indicate where the corresponding step occurs. The distinctions above also apply here.

| Paper | Lean names under `RingGap` | Scope |
|---|---|---|
| [1–3](paper.pdf#page=3) | [`drift`](lean/Drift.lean#L71), [`energy_step`](lean/Energy.lean#L47), [`shifted_variation`](lean/Motion.lean#L52), [`square_sandwich`](lean/SquareSandwich.lean#L20) | Quadratic drift, the variation bound used in place of the stationary identities, and comparison with flat. |
| [4–6](paper.pdf#page=4) | [`forward_decay`](lean/Trace.lean#L44), [`drop_total`](lean/Boundary.lean#L68), [`spend`](lean/Credit.lean#L38), [`Arc.product`](lean/LocalProduct.lean#L49) | Projection energy, total variation and waiting cost. |
| [7–9](paper.pdf#page=6) | [`block_forward`](lean/Sums.lean#L80), [`tag_formula`](lean/Tag.lean#L70), [`jump_tag`](lean/Jumps.lean#L25), [`variance`](lean/Martingale.lean#L49) | Projection product, the effect of one extra job and the variance. |
| [10–11](paper.pdf#page=7) | [`slow_variance`](lean/SlowVariance.lean#L21), [`split_drift`](lean/Split.lean#L95), [`drift_cov`](lean/Covariance.lean#L33) | Lazy copies, marginal laws and loss of squared distance. |
| [12–14](paper.pdf#page=8) | [`Valley.coherence`](lean/Coherence.lean#L76), [`Fit.generator`](lean/FitDrift.lean#L59), [`Fit.raw_drift`](lean/FitCut.lean#L45), [`Fit.cut_drift`](lean/FitInner.lean#L57) | Local regime and estimates for the two fits. Constants and interval sizes differ. |
| [15–17](paper.pdf#page=10) | [`Fit.penalty_mean`](lean/FitDeficits.lean#L55), [`retain`](lean/CutPersistence.lean#L34), [`Small.local_bound`](lean/SmallDrift.lean#L77), [`Fit.low_block`](lean/LowBlock.lean#L28) | Sign deficits, persistence against the initial event and small slopes. |
| [18–20](paper.pdf#page=11) | [`Fit.neighbor`](lean/Neighbor.lean#L56), [`Fit.weak`](lean/WeakStationary.lean#L23), [`Fit.block_bound`](lean/BlockBound.lean#L47) | Next block, recursive tail and its iteration. |
| [21](paper.pdf#page=12) | [`Fit.cap_boost`](lean/Capped.lean#L32), [`Fit.contract`](lean/CapLimit.lean#L9), [`Fit.iterate`](lean/CapIteration.lean#L31), [`Fit.edge_decay`](lean/EdgeDecay.lean#L64) | Gain after doubling and the resulting strict improvement. |
| [22](paper.pdf#page=12) | [`Sharp.control`](lean/WaitControl.lean#L25), [`Sharp.local_toll`](lean/LocalToll.lean#L53), [`Sharp.Control.localFee`](lean/WindowMean.lean#L14) | Counts above a threshold in place of an arc maximum in $L^\tau$. |
| [23](paper.pdf#page=15) | [`Lift.jump_bound`](lean/LiftContrast.lean#L89), [`Sharp.Budget.level`](lean/SiblingCost.lean#L43), [`Sharp.all_levels`](lean/LevelEstimate.lean#L41), [`Sharp.chain_gap`](lean/ChainGap.lean#L52) | Lifted contrasts, the length split, and the sum over depths. |
| [24](paper.pdf#page=16) | — | Hand proof only. Section 9 concerns other edge rates. See [proof and counterexample](PROOFS.md#unequal-rates-by-hand) and the [weighted checks](verify.py). |

## Reproduction

Use Linux, Bash, Git, `flock`, `cc`, Python 3.9 or newer and Tectonic. For Lean use the exact [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json). The local compiler was checked against the [Lean 4.34.1 release, 24 September 2026](https://github.com/leanprover/lean4/releases/tag/v4.34.1), commit `5045d0056413266e57c625dcd7c365b10e377c52`. The Mathlib checkout is [d13f23b, 24 September 2026](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

The one-command check uses the existing package directories including Git metadata and precompiled dependencies. It reads `lean/.lake/packages` by default. With a shared package cache set `LEAN_PACKAGES` to its absolute path, the directory containing `mathlib`, `batteries` and the other packages. Set `TECTONIC` to the absolute compiler path if needed. With Elan installed, the pin is selected from inside `lean`. Otherwise put the pinned binaries on `PATH`. Use a populated Tectonic bundle cache to work offline.

For a new machine without the package cache, the standard setup from the repository root is `(cd lean && lake exe cache get)`. This is a separate download step, described in the [pinned cache guide](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Cache/README.md) and the [Lean community note of 9 December 2026](https://leanprover-community.github.io/blog/posts/modernizing-the-mathlib-cache-infrastructure/). The checks here used existing precompiled packages. Fresh downloading was unchecked. Mathlib was neither rebuilt nor updated.

Run from the root of the checkout.

```sh
./rebuild.sh
```

1. [rebuild.sh](rebuild.sh) checks the compiler pin, compiles [simulate.c](simulate.c), runs it and compares the four integer columns against [measurements.csv](measurements.csv). It regenerates [measurements.tex](measurements.tex) using [measure.py](measure.py) and checks it byte for byte. Missing measurement files are created. The two Python suites follow, then `tectonic -X compile paper.tex`.
2. [env.sh](lean/env.sh) checks the nine dependency Git revisions, sets a 7 GiB process address-space limit and configures the module path. The build reads compiled imports. It relies on the integrity of the supplied toolchain and dependency cache. A commit check alone cannot authenticate the local binary files.
3. [build.sh](lean/build.sh) checks that the 180 names in its compile order match the top-level Lean sources. It runs one Lean process at a time, with one thread, niceness increment 15, warnings treated as errors, 6,000 MB Lean allocation setting and a 128 MiB mimalloc arena reservation. It invokes `leanchecker` on each module and requires its replay line. The root script saves the transcript in `.work/lean.log`.
4. A generated `lean/.build/Audit.lean` imports all 180 modules and runs `collectAxioms` on every declaration of each local module. It rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. All 36 printed axiom sets contained exactly those three. [REPLAY.txt](REPLAY.txt) records the module counts and printed sets. The 2,509 declarations include auxiliary definitions. The test [Problem.lean](lean/tests/Problem.lean) then checks the statement through `import Exact` alone and is not part of that count.

The transitive import closure of `Exact` contains 178 project modules including itself. [Amplify](lean/Amplify.lean) and [SmallStationary](lean/SmallStationary.lean) are checked separately. They establish the near-quadratic power estimate and the stationary version of the local test. The earlier bounds with logarithms also remain in the checked development. The final theorem is `ringExact`.

### Measurements of build cost

| Local run on 27 December 2026 | Wall time | Peak resident memory |
|---|---:|---:|
| Proof build, replay and axiom audit, empty project cache | 16 min 58.05 s | 2,611,024 KiB |
| Complete `./rebuild.sh` in a separate Git archive | 23 min 6.98 s | 2,607,244 KiB |
| `python3.9 -B verify.py` | 10.07 s | 92,324 KiB |
| `python3.9 -B check_sharp.py` | 9.70 s | 17,084 KiB |

GNU `time` measured wall time and maximum resident set size. Minimum memory requirements are unchecked. The second build began with a separate empty project cache. Its TeX step preceded the final credit and reference edits. I recompiled the revised TeX in both directories and compared all 18 pages of extracted text. No proof or measurement inputs changed. All modules were rebuilt from source a second time in a separate folder. Both replay logs agreed byte for byte, and a separate check importing only `Exact` resolved all 63 distinct Lean names in the tables above.

## Numerical checks

* [verify.py](verify.py) tested three exact ten-job expectations, 2,560 fits, 120 outer fits, 7,164 localized slope tests, 1,800 charges, 1,056 row histories and tag identities. Of the tag paths, 668 had nonzero mass after lifting the contrast. The checks use exact fractions for fits and tags and a tolerance on long products. The weighted example was checked on 1,352 nontrivial sets and 810 load profiles.
* [check_sharp.py](check_sharp.py) compared two exact enumerations at ten jobs for $n=3,4,5,6$. It tested 117,000 generator inequalities, 3,730 capped inequalities and payments, 11,112 contrasts, 70,800 column comparisons and 540 moving-arc estimates. Both programs require assertions enabled.
* The cubic-horizon experiment counts entire mark sequences exactly at $n=3,4,5$ by dynamic programming, without truncation. The simulator draws from SplitMix64 seeded at 20261227. It rejects a short initial segment of the high 32 bits to obtain an exact multiple of $2n$ equally sized mark classes. One pseudorandom stream supplies disjoint draws for all trials. The experiment consists of 126,944 fresh starts and 4,303,093,760 jobs. At each size let $r,S,Q$ denote runs, sum of gaps and sum of squared gaps. The dot is $S/(r\sqrt n)$ and the half-width is $2\sqrt{(rQ-S^2)/(nr^2(r-1))}$. These bars describe sampling error. They give no control of finite-size or fixed-phase effects. The proofs do not use the measurements.

## Source pages and priority

Every source page relied on below was opened on 27 December 2026.

* [Okechukwu, v2, 5 October 2026, p. 26](https://arxiv.org/pdf/2609.38726v2#page=26) contains both questions and the following caution about transferring a stationary bound. Pages [1](https://arxiv.org/pdf/2609.38726v2#page=1) and [4](https://arxiv.org/pdf/2609.38726v2#page=4) give the greedy rule and clocks. [Page 2](https://arxiv.org/pdf/2609.38726v2#page=2) gives both lower bounds. Pages [6–7](https://arxiv.org/pdf/2609.38726v2#page=6) give the tag and mark representation. [Page 25](https://arxiv.org/pdf/2609.38726v2#page=25) gives Corollary 8.3 for a smoothed rule. Page 4 reports a Lean proof of all numbered results there, including the lower bounds. Page 5 defines invariant laws on integer profiles modulo common shifts.
* [Olesker-Taylor, Sauerwald and Zanetti, AofA 2026, 13 July 2026, pp. 26:5–26:6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol381-aofa2026/LIPIcs.AofA.2026.26/LIPIcs.AofA.2026.26.pdf#page=5) state the equal-removal convention in Definition 1.6 and the earlier equilibrium upper bound in Theorem 1.8 and Corollary 1.9. Pages 26:2 and 26:6 state the conjectured order $\sqrt n$ and the earlier bound $O(n\log n)$ of Peres, Talwar and Wieder. With unit service rates the quantity in their Definition 1.2 is the slack of Section 9 divided by the size of the set.
* [Bansal and Feldheim, v2, 20 November 2021, p. 2](https://arxiv.org/pdf/2106.06051v2#page=3) record the conjectured order $\sqrt n$ for greedy on the cycle, citing Alistarh, Nadiradze and Sabour, with simulations in their Figure 1.
* [Okechukwu, 1 November 2026, p. 7](https://arxiv.org/pdf/2611.01369v1#page=7) proves Theorem 4.1 for a rule using information about loads outside the sampled edge.
* [Menshikov, Sisko and Vachkovskaia, 4 May 2011, pp. 6–8 and 10–11](https://arxiv.org/pdf/0709.0121#page=10) treat positive routings and shape recurrence. Their Remark 2.1 gives strict inequalities for collections of neighbourhoods. For edges these are equivalent to positive set slacks after scaling rates to total $n$. Take the internal edges of a vertex set in one direction and the union of endpoints in the other. We claim no priority for the qualitative stability criterion. The estimate in (24) is proved here without a routing theorem.

An AI assistant searched the public web, arXiv and the 2026 proceedings on 27 December 2026 and found no earlier answer to Problem 9.1. The searches covered the preceding seven days and unrestricted dates. Public queries included the printed problem heading, the published title and identifier, the author, graphical balanced allocation, greedy cycle, two-choice allocation and equilibrium. An extended arXiv full-text search used the same public terms. The proceedings search included the [AofA 2026 volume, 13 July 2026](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-381) and web searches for the topic with STOC, FOCS and SODA 2026. The scope was indexed public material, with no search using private proof text or estimates. No person has confirmed priority.

## Authorship and review

OpenAI's GPT-6.3 Astra found and wrote the proofs. The hand proof of the $\sqrt n$ bound was read line by line by Anthropic’s Claude Opus 5.6. A later run of the same model read this manuscript on 27 December 2026, compared the Lean statements with the printed problem, and rechecked Section 9 and the clock derivation by hand and on small cases. It did not review the Lean proofs. Sri Nesan ran the project and takes responsibility. No mathematician has refereed it.

The first reading predates the complete formalization. Its scope was the original uniform-rate hand argument. The names are as recorded by the project, consistent with [OpenAI, 11 December 2026](https://openai.com/index/introducing-gpt-6-3-astra/) and [Anthropic, 21 December 2026](https://www.anthropic.com/claude-opus-5-6-and-sonnet-5-6). The product pages verify the names only.
