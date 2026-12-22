# Barriers & Hardening Notes (`ModularFlatPacking`)

## Status

All **20 of 20 tracked mathematical statements** (10 core theorems + 10 supporting propositions,
lemmas, and corollaries) covering the reverse-scan potential, unpruned fractional approximation,
modular-flat Conjecture 23, explicit Garg–Jordan–Svensson Algorithm 2 stack equivalence and
Conjecture 23 resolution, sharpness of factor `k` and uniform mass-loss coefficient `q = alpha^(-L)`,
bounded-memory exchange-chain pruning and `(k + epsilon)` parameters, the exact three-way local
modularity criterion with `U_{3,4}` boundary example, monotone and randomized bounds for
normalized nonnegative submodular objectives (`f(∅) = 0`, `alpha > 1`, local modularity
and live-stack marginals), and direct-sum (`k`-matroid intersection / matchoids) plus
grouped-column linear matroid parity reductions are proved unconditionally in pure-kernel Lean 4
(`v4.35.0`, zero `sorry` outside `Challenge.lean` stubs, zero `native_decide`, zero external
hypothesis structures, standard axioms `propext`, `Quot.sound`, `Classical.choice` only).

## Primary Antecedents and Attribution

The standalone Lean 4 proofs in `ModularFlatPacking` carry zero external mathematical hypotheses, while the problem statements and streaming architecture build directly on the following published antecedents:

- **Inherited local-ratio stack recurrence and Conjecture 23:** Paz and Schwartzman (SODA 2017, `arXiv:1702.04536v2`, `doi:10.1137/1.9781611974782.140`) introduced the one-pass local-ratio stack method for matching. Garg, Jordan, and Svensson (IPCO 2021 / *Math. Program.* 197 (2023), 967–990; `arXiv:2102.04348v1`, `doi:10.1007/s10107-022-01858-9`) adapted the stack to weighted and submodular matroid intersection (Algorithms 2, 3, and 5; Theorem 19 with `O(delta)` term), exhibited the naive-unwinding and 3-matroid-kernel obstructions (Lemma 1 and Proposition 21), formulated Conjecture 23 (Section 6, p. 18), and noted that factor-`k` tight examples exist. Our label-guarded reverse scan, exact Algorithm 2 stack-equivalence proof, all-fields coordinate sharpness witness, and exchange-chain pruning replace matroid kernels and remove the `log r` pruning dependence.
- **Previously resolved special case, queue-based extraction, and submodular sampling:** Ashwinkumar (`arXiv:1009.5037v2`, `doi:10.48550/arXiv.1009.5037`, Theorem 1 at cancellation cost `f = 0`) established the one-pass linear-weight bound `2(k + sqrt(k(k - 1))) - 1`, with a matching lower bound for deterministic algorithms that keep only a feasible solution (Section 4). Chakrabarti and Kale (*Math. Program.* 154 (2015), 225–247; `arXiv:1309.2038v2`, `doi:10.1007/s10107-015-0900-7`) restated that linear bound with credit (Theorem 3) and established the `4k` monotone submodular bound. Levin and Wajc (`arXiv:2008.10062v2`) introduced the primal-dual marginal-weight and random-sampling framework for monotone `b`-matching (Theorem 4.5) and ordinary matching (Theorems 1.2 and 5.2, setting `b_v = 1` for the non-monotone analysis). Huang and Sellier (*Algorithmica* 86(11) (2024), 3598–3628; `arXiv:2107.13071v3`, `doi:10.1007/s00453-024-01272-x`) extended both constants to general `b`-matching (Theorem 2), introduced per-vertex/matroid queues for `k`-uniform hypergraph `b`-matching with one additional matroid (Theorems 36 and 38), and explicitly proved Conjecture 23 in the special case of `k - 1` partition matroids plus one general matroid (Theorem 30 and Remark 31). The non-monotone expectation step (`E[f(H cup O)] >= (1 - p) f(O)` without independence across `H`) originates in Buchbinder, Feldman, Naor, and Schwartz (SODA 2014, Lemma 2.2, `doi:10.1137/1.9781611973402.106`; reproduced as Garg–Jordan–Svensson Lemma 13 and Levin–Wajc Lemma 2.2). The Lean proof uses Abel summation for the finite coin-cube case. The set `H` is a function of `n` independent Bernoulli(`p`) draws and its membership events may be dependent.
- **Inherited fractional flat-rank and subspace-packing benchmark:** The flat-rank fractional relaxation originates with Vande Vate (*J. Combin. Theory Ser. B* 55 (1992), 133–145, `doi:10.1016/0095-8956(92)90037-x`) for matroid matching and was studied offline by Gijswijt and Pap (*JCTB* 2013, `arXiv:0806.1818v2`), Lee, Sviridenko, and Vondrak (*SIAM J. Comput.* 2013, `doi:10.1137/11083232x`), Oki and Soma (`arXiv:2207.07946v2`), and Hirai (`arXiv:2608.13972v1`, Equation (1.1), p. 2, whose unweighted fractional subspace packing LP shares the exact feasible region of our weighted relaxation on linear subspaces). Reinstadtler et al. (ESA 2025, `arXiv:2502.13636v2`) and Huang et al. (`arXiv:2603.17345v1`) provide related hypergraph-matching and parameterized-kernel context.

## Scope Boundaries (Non-Blocking)

- **Conventional grouped-column linear matroid parity preprocessing:** In
  `linearMatroidParity_grouped_columns_streaming`, internally dependent input column groups must be
  discarded prior to mapping each retained group `P_i` (`1 <= |P_i| <= k`) to `groupSpan (P_i)`;
  internally, adapted bases may change basis inside each retained subspace, and storing an explicit
  vector in `K^r` can require `r` field entries per point.
- **Asymptotic RAM scratch-space remarks:** The exact discrete storage bounds (`<= r * L` whole
  live records after updates and `<= r * L + 1` including the arriving record) are proved
  unconditionally in `ModularFlatPacking/Chains.lean` (`liveRecordIds_card_le`,
  `liveRecordIds_insert_card_le`, bundled in `pruned_fractional_approximation` and
  `linearMatroidParity_grouped_columns_streaming`). Informal big-O RAM scratch-space notes (`O(rL)`
  pointer slots and `O(krL + k)` temporary scratch space under abstract rank/intersection-basis
  oracles) are implementation notes outside the mathematical theorem set.
- **No irreducible mathematical barriers remain.**
