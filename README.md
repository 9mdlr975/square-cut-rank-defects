# Square cut-rank defects

**Preprint:** Chris Heddon, *Exact Direct-Sum Defects of the Planar Cut-Rank Integral on the Unit Square*, [hexagon:2612.02431](https://hexagonmath.org/2612.02431) (2026).

This Lean library proves two results about block direct sums of four-party arrays. It compares the price of the sum with either the largest input price or a logarithmic sum of input prices. The results for coefficient arrays hold over every field.

## Reproduce the proofs

Install Lean through Elan. From the repository root, run

```sh
lake exe cache get && ./verify.sh
```

The toolchain file selects Lean 4.34.1. The Lake manifest pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and fixes its dependencies. The cache command downloads compiled dependencies. The verification script scans the proof sources, builds `SquareCutRank`, and checks the axiom report for every named theorem. It accepts only `propext`, `Classical.choice`, and `Quot.sound`. All proofs use Lean's default heartbeat limit.

For a build alone, run `lake build`. To inspect the reports after building, run `lake env lean VerifyAxioms.lean`.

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

A maximizing family can consist entirely of single sides or entirely of full matchings. For each fixed $m$ their values cross once for real $d>1$. For $m=3$, matchings win through $d=154$ and sides win from $d=155$. Sides win for every $m\ge3$ once $d\ge256$.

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

We acknowledge the OpenAI contributions of November 24 and December 12. The rank inequalities draw on Cadney, Huber, Linden and Winter (2014) and Song, Chen, Sun and Hu (2023). The binary catalogue concerns six planar ranks. Related work on four-qubit SLOCC classification includes Verstraete et al. (2002), Li and Li (2012), and Gharahi, Mancini and Ottaviani (2020).

The project used OpenAI GPT-6.3 Astra, Anthropic Claude Opus 5.5 and Google Gemini 4 Hydrogen for mathematical and formalization assistance, and Exa, Parallel and TinyFish for research. Lean checks the proof terms using Mathlib.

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
