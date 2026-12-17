# Square cut-rank defects

**Chris Heddon** · [Paper (`hexagon:2612.02431`)](https://hexagonmath.org/2612.02431) · [Theorem A (`154` vs `155` crossover)](SquareCutRank/TheoremA.lean#L65-L76) · [Theorem B](SquareCutRank/TheoremB.lean) · [Axiom audit](VerifyAxioms.lean)

OpenAI's November 24 and December 12, 2026 tensor geometry preprints ([`openai/math`](https://github.com/openai/math)) introduce the planar cut-rank integral and note that it fails direct-sum additivity. This Lean 4 library computes **exact closed forms** for that direct-sum defect on the unit square, over every field $K$:

- **Theorem A (max benchmark):** For three summands ($m = 3$), perpendicular full matchings are the worst case through local dimension $d = 154$, and single-side wire tensors become the worst case from $d = 155$ onward (with no further switch at any larger dimension). See [`theoremA_crossover_154_155`](SquareCutRank/TheoremA.lean#L65-L76).
- **Theorem B (spectral benchmark):** For every integer $d \ge 6$, there is an exact least upper bound $F(d)$ over all nonempty finite direct sums of nonzero arrays that no finite sum can attain (via a $\sqrt{2}$ irrationality descent).

## Reproduce the proofs

Install Lean through Elan. From the repository root, run

```sh
lake exe cache get && ./verify.sh
```

| Verification | Result |
| --- | --- |
| Lean toolchain | `4.34.1` (Mathlib pinned at `d13f23b7`) |
| Readable Lean source & audit | `9,189` lines (`11` `SquareCutRank.*` modules + `VerifyAxioms.lean`) |
| Audited declarations | `68` |
| `sorry` / custom axioms | `0` (`propext`, `Classical.choice`, `Quot.sound` only) |
| Heartbeat limit | Default (zero overrides) |

The verification script scans the proof sources, builds `SquareCutRank`, and checks the axiom report for every named declaration. For a build alone, run `lake build`. To inspect the axiom reports after building, run `lake env lean VerifyAxioms.lean`.

## The two prices

Label the sites $A,B,C,D$ in cyclic order. Record the four singleton ranks, then the ranks across $AB\mid CD$ and $BC\mid DA$. A row $x$ consists of the natural logarithms of these six ranks. The square weights are $s=(1-t)/2$ and $t=\sqrt{2}-1$. The price is

$$
p(x)=s(x_0+x_1+x_2+x_3)+t(x_4+x_5).
$$

For $m$ rows $x_j$, let $y_i=\log\sum_j \exp(x_{ji})$. This is the log profile of the block direct sum because its ranks add cut by cut. Each input array is nonzero with at most $d$ indices at each site. The real relaxation bounds each singleton coordinate between $0$ and $\log d$ and imposes the four triangle constraints in `Admissible`.

## Theorem A

For integers $d\ge 2$ and $m\ge 3$, the maximum of $p(y)-\max_j p(x_j)$ is the same for the real relaxation and for actual arrays. Write $k=\lfloor m/2\rfloor$ and

$$
J_m(d,r)=\log\left(1+\frac{r(m-r)}{m^2}\frac{(d-1)^2}{d}\right).
$$

The side value $S$ is $J_m(d,k)$, except when $m\equiv 2\pmod 4$, when it is $sJ_m(d,k-1)+(1-s)J_m(d,k)$. The maximum is

$$
2\log m+\max\{S,\ tJ_m(d^2,k)\}.
$$

A maximizing (worst-case defect) family can consist entirely of single sides or entirely of full matchings. For each fixed $m$ their values cross once for real $d>1$. For $m=3$, full matchings are the worst case through $d=154$ and single sides are the worst case from $d=155$ onward. Single sides are the worst case for every $m\ge3$ once $d\ge256$.

## Theorem B

The spectral defect is $p(y)-2\log\sum_j \exp(p(x_j)/2)$. For $d\ge2$ and $m\ge3$, its supremum on the real relaxation lies between $G-2\log 10$ and $G$, where

$$
G=\log d+2t\min\{\log m,(\log d)/2\}.
$$

For integer $d\ge6$, put $\eta=\sqrt d+1+1/\sqrt d$ and $D=\eta+(d+1/d)/2$. Over all nonempty finite sums of valid arrays the least upper bound is

$$
F(d)=4s\log(2sD/\eta)+2t\log(tD).
$$

Every finite sum has strictly smaller defect. For $m\ge6\sqrt d$, wire arrays come within $36d/m^2$ of this value. The difference between $F(d)-\sqrt 2\log d$ and $4s\log s+2t\log(t/2)$ lies in $[0,6/\sqrt d]$, so it tends to zero.

## Proof map

All names in the tables start in the `SquareCutRank` namespace. [Defs.lean](SquareCutRank/Defs.lean) defines the coordinate order, prices, arrays, wire families, `J_m`, `bestSquareExcess`, and `supremumCeiling`.

| Result | File | Declaration |
| --- | --- | --- |
| A, real maximum and pure witness | [TheoremA](SquareCutRank/TheoremA.lean) | `theoremA_global_square_max` |
| A, ranks, prices and attained array maximum | [TheoremA](SquareCutRank/TheoremA.lean) | `theoremA_array_max` |
| A, unique crossing and integer thresholds | [TheoremA](SquareCutRank/TheoremA.lean) | `theoremA_crossover_154_155` |
| B, joint growth and normalized limit | [TheoremB](SquareCutRank/TheoremB.lean) | `theoremB_joint_spectral_growth` |
| B, strict ceiling, approximation and limit | [TheoremB](SquareCutRank/TheoremB.lean) | `theoremB_unattained_array_supremum` |

| Supporting result | File | Declaration |
| --- | --- | --- |
| Block rank additivity | [RankLemmas](SquareCutRank/RankLemmas.lean) | `Rank.addCuts` |
| Angular integrals, rectangle formulas and two inputs | [CroftonAndDirectSum](SquareCutRank/CroftonAndDirectSum.lean) | `rectangle_weights`, `square_crofton_and_direct_sum` |
| Sharp two-input bounds and stability | [CroftonAndDirectSum](SquareCutRank/CroftonAndDirectSum.lean) | `sharp_square_trace_defect`, `square_logsum_stability` |
| Wires and the mixed triple at $d=4$ | [WireRealization](SquareCutRank/WireRealization.lean) | `wire_realization_and_three_input_separation` |
| Six-cut cone and factor-12 realization | [SixCutCone](SquareCutRank/SixCutCone.lean) | `exact_six_cut_cone` |
| All 22 binary rank tuples | [BinaryCatalogue](SquareCutRank/BinaryCatalogue.lean) | `Binary.binary_four_party_rank_profiles` |
| Finite menu and family comparison | [MaxComparison](SquareCutRank/MaxComparison.lean) | `Comparison.finite_max_principle`, `Comparison.side_wire_phase`, `Comparison.unique_family_transition` |
| Mixed layers | [MaxComparison](SquareCutRank/MaxComparison.lean) | `Comparison.Internal.bound_all_mixed_layers` |
| Support inequality, strictness and two-sided estimate | [SpectralSupport](SquareCutRank/SpectralSupport.lean) | `Support.normalized_rank_support`, `Support.unattained_spectral_supremum` |
| Even optima for $2\le d\le5$ and the transition | [SmallDimensions](SquareCutRank/SmallDimensions.lean) | `Small.small_dimensions_even_optimum`, `Small.even_spectral_transition` |
| Odd binary optimum | [SmallDimensions](SquareCutRank/SmallDimensions.lean) | `Small.Odd.binary_odd_optimum` |
| Finite cases $(3,3),(4,3),(5,3),(6,3),(6,4)$ | [SmallDimensions](SquareCutRank/SmallDimensions.lean) | `Small.Finite.small_spectral_maximum`, `Small.Finite.small_spectral_winners` |

The small-dimension results are stated for rank tuples. [VerifyAxioms.lean](VerifyAxioms.lean) lists the full declaration names, including the intermediate bounds and finite checks.

## Prior work and provenance

We acknowledge OpenAI's tensor geometry preprints of November 24 (*Euclidean geometry in the asymptotic spectrum of tensors*) and December 12, 2026 (*Arithmetic tensor geometry*) in [`github.com/openai/math`](https://github.com/openai/math). The rank inequalities draw on Cadney, Huber, Linden and Winter (2014) and Song, Chen, Sun and Hu (2023). The binary catalogue concerns six planar ranks. Related work on four-qubit SLOCC classification includes Verstraete et al. (2002), Li and Li (2012), and Gharahi, Mancini and Ottaviani (2020).

**Build provenance:** Chris Heddon selected the problem and verification gates. OpenAI `GPT-6.3 Astra Persistent` discovered and formally proved the library in Lean 4 (`14.5` hours), with `GPT-6.3 Astra` (`xhigh`) handling clean-room factoring and PDF refereeing. Anthropic `Claude Opus 5.5` (`max`) served as hostile mathematical referee. Google `Gemini 4 Neon` (`xhigh`) drafted and repaired the 29-page manuscript, and `Gemini 4 Hydrogen` (`xhigh`) ran independent Lean replays, clean rebuilds, and axiom/citation audits. End-to-end wall time was about `25` hours, with all Lean builds and kernel checks running locally on two stock 48 GB Apple Silicon MacBook Pros (M4 Pro and M5 Pro). Research search used Exa, Parallel, and TinyFish. Lean checks every proof term using Mathlib.

## Citation

```bibtex
@misc{heddon2026squarecutrank,
  author       = {Heddon, Chris},
  title        = {Exact Direct-Sum Defects of the Planar Cut-Rank Integral on the Unit Square},
  year         = {2026},
  howpublished = {Hexagon preprint \texttt{hexagon:2612.02431}},
  url          = {https://hexagonmath.org/2612.02431}
}
```

[MIT license](LICENSE). Copyright 2026 Chris Heddon.
