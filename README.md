# A Sharp One-Pass Bound for Packing Modular Flats and Linear Matroid Parity (Lean 4)

Pure-kernel Lean 4 (`v4.35.0`, targeted Mathlib imports) formalization of a sharp one-pass
streaming algorithm for packing modular flats in finite-rank matroids (possibly on infinite
ground sets), resolving Conjecture 23 of Garg, Jordan, and Svensson (`arXiv:2102.04348v1`)
by recovering the saved stack of Algorithm 2 on loop-free direct sums, together with exchange-chain pruning (proving live-record cardinality bounds of at most `r L` live records referenced by the retained tails, `r L + 1` on arrival; the Lean state retains full ghost history for the analysis while a bounded-state implementation stores only the retained tails and live records), an exact three-way local
modularity criterion and grouped-column linear matroid parity reductions for internally
independent column groups over any field `K`.

The submodular bounds assume a normalized nonnegative objective (`f(∅) = 0`), `alpha > 1`,
local modularity along each run and live-stack marginals. The monotone guarantee is
deterministic. The general guarantee holds in expectation on a fixed stream with causal
pre-coin states and independent Bernoulli draws of probability `p = 1 / (1 + alpha k)`.

Companion page: https://mathdiscoveries.org/results/arxiv-2102-04348-semi-streaming-algorithms-for-s-synthesis

## Verification Status

- **Tracked mathematical statements:** 20 of 20 tracked statements (10 core theorems + 10
  supporting propositions, lemmas, and corollaries) declared in [`Challenge.lean`](Challenge.lean),
  proved unconditionally in [`Solution.lean`](Solution.lean) and
  [`ModularFlatPacking/`](ModularFlatPacking/), and listed in [`comparator.json`](comparator.json)
  with roles in [`comparator-roles.json`](comparator-roles.json).
- **Axiom check:** The 239 explicitly listed declarations in
  [`ModularFlatPacking/Verify.lean`](ModularFlatPacking/Verify.lean) (all 20 compared statements
  plus 219 supporting library lemmas) depend only on standard Lean axioms (`propext`, `Quot.sound`,
  `Classical.choice`), with zero `sorry` outside `Challenge.lean` placeholders and zero `native_decide`.
- **Sanity suite:** [`ModularFlatPacking/Sanity.lean`](ModularFlatPacking/Sanity.lean) is built
  separately with affirmative and negative definition tests (including duplicate-vector dependent
  column-group rejection and nontrivial `n = 3` submodular acceptance/rejection/pruning runs) and
  exact kernel-bound hypothesis-satisfiability witnesses for every binder-bearing compared statement.
- **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the
  proof. Independent Palomar Comparator checking runs in the Palomar submission pipeline after
  submission.

## Layout

- `Challenge.lean` — Palomar Comparator specification (pure term-mode definitions + 20 compared
  statements: 10 core theorems + 10 supporting statements).
- `Solution.lean` — Re-exports the complete proof library `ModularFlatPacking`.
- `ModularFlatPacking/Defs.lean` — Finite-rank matroids, closure, flats, independence, bases, rank
  drop, modular flats, packings, fractional benchmark feasibility, and nested basis chains.
- `ModularFlatPacking/StepIntegral.lean` — Finite-level staircase integrals and refinement invariance.
- `ModularFlatPacking/LocalCriterion.lean` — Adapted bases, Equation `(1)`, the exact three-way
  local modularity criterion (`local_modularity_criterion`), and the `U_{3,4}` non-modular boundary
  counterexample.
- `ModularFlatPacking/StreamAndReverse.lean` — Equations `(2)`, `(3)`, and `(4)`, all-or-nothing
  reverse scan on any retained subsequence `R`, unpruned fractional approximation
  (`P <= alpha * k * w(T)`), and modular-flat Conjecture 23 at `alpha = 1`.
- `ModularFlatPacking/Chains.lean` — Unique fundamental circuits, exchange-chain pruning,
  level-closure preservation, pruned fractional approximation (`W_del <= q W`, `<= r L` live
  records, `<= r L + 1` on arrival, `P <= (alpha * k / (1 - q)) * w(T)`), geometric rank-1
  mass-loss sharpness, and the supporting `(k + epsilon)` parameter corollary.
- `ModularFlatPacking/Submodular.lean` — Live-stack persistence, pathwise Equation `(5)`,
  Abel summation on the finite Bernoulli cube with possibly dependent output memberships,
  monotone and randomized bounds for normalized nonnegative submodular objectives and
  exact unpruned optimal `alpha` identities.
- `ModularFlatPacking/ScopeAndSharpness.lean` — Direct sum of local matroids (matchoids /
  `k`-matroid intersection), explicit GJS Algorithm 2 stack equivalence and Conjecture 23
  resolution (`gjsAlg2_stack_equivalence_and_conjecture23`), linear subspace matroid over any
  field `K`, grouped-column linear matroid parity correspondence and streaming guarantees
  (`linearMatroidParity_grouped_columns_streaming`), and sharpness of factor `k` on `k + 1`
  unit-weight `k`-dimensional linear blocks.
- `ModularFlatPacking/Sanity.lean` — Affirmative/negative definition tests and hypothesis-satisfiability witnesses.
- `ModularFlatPacking/Verify.lean` — `#print axioms` checks for the 239 explicitly listed library declarations.
- `ModularFlatPacking/BARRIERS.md` — Hardening and scope boundary notes.

## Prior Work and Antecedents

- Paritosh Garg, Linus Jordan, and Ola Svensson, *Semi-Streaming Algorithms for Submodular Matroid Intersection*, IPCO 2021 (LNCS 12707, pp. 208–222) and *Math. Program.* 197 (2023), 967–990, [doi:10.1007/s10107-022-01858-9](https://doi.org/10.1007/s10107-022-01858-9) ([arXiv:2102.04348v1](https://arxiv.org/abs/2102.04348)) — originating paper introducing Algorithms 2 and 5, Theorem 19 (bounded-memory submodular 2-matroid intersection with an `O(delta)` term), Proposition 21, and Conjecture 23 (p. 18, factor `k`).
- Chien-Chung Huang and François Sellier, *Semi-streaming Algorithms for Submodular Function Maximization Under b-Matching, Matroid, and Matchoid Constraints*, *Algorithmica* 86(11) (2024), 3598–3628, [doi:10.1007/s00453-024-01272-x](https://doi.org/10.1007/s00453-024-01272-x) (`arXiv:2107.13071v3`) — submodular streaming under general `b`-matching (Theorem 2) and `k`-uniform hypergraph `b`-matching with one matroid constraint (Theorems 30, 36, 38, and Remark 31 settle Conjecture 23 in the special case of `k - 1` partition matroids plus one general matroid; noting Theorem 3 prints `k_HS + 1 + 2*sqrt(k_HS + 1)` instead of Theorem 36's `k_HS + 2 + 2*sqrt(k_HS + 1)`).
- Paritosh Garg, *Streaming and Matching Problems with Submodular Functions*, PhD thesis, EPFL (2022), [doi:10.5075/epfl-thesis-9258](https://doi.org/10.5075/epfl-thesis-9258).
- Amit Chakrabarti and Sagar Kale, *Submodular maximization meets streaming: matchings, matroids, and more*, *Math. Program.* 154 (2015), 225–247, [doi:10.1007/s10107-015-0900-7](https://doi.org/10.1007/s10107-015-0900-7) (`arXiv:1309.2038v2`) — Theorem 3 restates, with credit to Ashwinkumar, the linear-weight factor `2(k + sqrt(k(k - 1))) - 1` and adds `4k` for monotone submodular objectives under `k`-matroid intersection.
- Ashwinkumar B. V., *Buyback Problem: Approximate Matroid Intersection with Cancellation Costs*, [arXiv:1009.5037v2](https://arxiv.org/abs/1009.5037) (2010), [doi:10.48550/arXiv.1009.5037](https://doi.org/10.48550/arXiv.1009.5037) — Theorem 1 at cancellation cost `f = 0` gives the one-pass factor `2(k + sqrt(k(k - 1))) - 1` for linear weights on `k` matroids in adversarial order; Section 4 proves a matching lower bound for online deterministic algorithms that maintain only a feasible solution.
- Moran Feldman, Ashkan Norouzi-Fard, Ola Svensson, and Rico Zenklusen, *Submodular Maximization Subject to Matroid Intersection on the Fly*, [arXiv:2204.05154v1](https://arxiv.org/abs/2204.05154) (2022), [doi:10.48550/arXiv.2204.05154](https://doi.org/10.48550/arXiv.2204.05154) — Theorem 1.3: one-pass `2 + O(epsilon)` for submodular objectives under `k` matroids with space `poly(k rho^k, epsilon^(-rho))`, exponential in `k` and a rank parameter `rho` (the common rank when it is known in advance, Section 5 remark); by rescaling its accuracy parameter, this guarantee beats any fixed `k + epsilon` for every `k >= 2` at the cost of rank-exponential space, whereas our pruned algorithm uses `O(r * (k / epsilon) * log(k / epsilon))` live records (linear in rank `r`).
- Niv Buchbinder, Moran Feldman, Siyue Liu, and Sherry Sarkar, *Semi-Streaming Algorithms for Submodular Maximization under Random Arrival Order*, [arXiv:2605.14296v1](https://arxiv.org/abs/2605.14296) (2026), [doi:10.48550/arXiv.2605.14296](https://doi.org/10.48550/arXiv.2605.14296) — random arrival order: Proposition 1.3 and Corollary 1.4 give `p + epsilon` for linear weights on matroid `p`-parity when an exact offline step (exhaustive search in FPT time) follows the pass (not directly comparable with adversarial-order factors).
- Vaneet Aggarwal, *Leading Constants for Random-Order Submodular Maximization over p-Systems*, [arXiv:2612.12415v1](https://arxiv.org/abs/2612.12415) (2026), [doi:10.48550/arXiv.2612.12415](https://doi.org/10.48550/arXiv.2612.12415) — random arrival order: Theorem 2 and Proposition 18 give `p/(1 - e^(-p)) + epsilon` for nonnegative linear objectives in `O(r(1 + 1/epsilon))` words on bounded-exchange families, including matroid `p`-parity and intersections of `p` matroids, in time polynomial for fixed `p` with an exponent depending on `p` (not directly comparable with adversarial-order factors).
- Ami Paz and Gregory Schwartzman, *A (2+epsilon)-approximation for maximum weight matching in the semi-streaming model*, SODA 2017, pp. 2153–2161, [doi:10.1137/1.9781611974782.140](https://doi.org/10.1137/1.9781611974782.140) (`arXiv:1702.04536v2`).
- Roie Levin and David Wajc, *Streaming Submodular Matching Meets the Primal-Dual Method*, [arXiv:2008.10062v2](https://arxiv.org/abs/2008.10062) (2021) — monotone `b`-matching (Theorem 4.5: `3 + 2*sqrt(2)`) and ordinary matching (Theorems 1.2 and 5.2: `3 + 2*sqrt(2)` monotone, `4 + 2*sqrt(3)` non-monotone with `b_v = 1`; Lemma 2.2 recalls Buchbinder et al. Lemma 2.2).
- Niv Buchbinder, Moran Feldman, Joseph Naor, and Roy Schwartz, *Submodular Maximization with Cardinality Constraints*, SODA 2014, pp. 1433–1452, [doi:10.1137/1.9781611973402.106](https://doi.org/10.1137/1.9781611973402.106) — Lemma 2.2 (`E[h(B)] >= (1 - p) h(empty)` for nonnegative submodular `h` and marginal probability `<= p`, reproduced as Garg–Jordan–Svensson Lemma 13 and Levin–Wajc Lemma 2.2). Here `submodular_expect_union_ge` proves the specialization for `H` generated from `n` independent Bernoulli(`p`) bits, with `h(B) = f(B ∪ O)` for fixed `O` and normalized `f`.
- Henrik Reinstädtler, S M Ferdous, Alex Pothen, Bora Uçar, and Christian Schulz, *Semi-Streaming Algorithms for Hypergraph Matching*, ESA 2025, LIPIcs vol. 351, pp. 79:1–79:19, [doi:10.4230/LIPIcs.ESA.2025.79](https://doi.org/10.4230/LIPIcs.ESA.2025.79) (`arXiv:2502.13636v2`).
- C.-C. Huang, N. Kakimura, Y. Kobayashi, and T. Terao, *Polynomial Kernels with Reachability for Weighted d-Matroid Intersection*, [arXiv:2603.17345v1](https://arxiv.org/abs/2603.17345) (2026), [doi:10.48550/arXiv.2603.17345](https://doi.org/10.48550/arXiv.2603.17345).
- Hiroshi Hirai, *Horospherically Convex Optimization for Fractional Subspace Packing and Its Applications*, [arXiv:2608.13972v1](https://arxiv.org/abs/2608.13972) (2026) — Equation (1.1) unweighted fractional subspace packing relaxation whose feasible region coincides identically with our weighted flat benchmark for subspace blocks.
- Dion Gijswijt and Gyula Pap, *An Algorithm for Weighted Fractional Matroid Matching*, *J. Combin. Theory Ser. B* 103(4) (2013), 509–520, [doi:10.1016/j.jctb.2013.05.004](https://doi.org/10.1016/j.jctb.2013.05.004) (`arXiv:0806.1818v2`).
- Taihei Oki and Tasuku Soma, *Algebraic Algorithms for Fractional Linear Matroid Parity via Non-Commutative Rank*, [arXiv:2207.07946v2](https://arxiv.org/abs/2207.07946) (2024).
- John H. Vande Vate, *Fractional Matroid Matchings*, *J. Combin. Theory Ser. B* 55 (1992), 133–145, [doi:10.1016/0095-8956(92)90037-x](https://doi.org/10.1016/0095-8956(92)90037-x).
- Jon Lee, Maxim Sviridenko, and Jan Vondrák, *Matroid Matching: The Power of Local Search*, *SIAM J. Comput.* 42(1) (2013), 357–379, [doi:10.1137/11083232x](https://doi.org/10.1137/11083232x).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
