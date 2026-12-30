# `ModularFlatPacking` Library Overview

This directory contains the self-contained Lean 4 (`v4.35.0`) proof library for
*A sharp streaming bound for packing vector blocks*.

- `Defs.lean` — `FiniteRankMatroid`, closure, flats, bases, `rankDrop`, `IsModularFlat`,
  `IsPacking`, `IsFractionalPacking`, packing-indicator feasibility (`A1`), and nested basis chains.
- `StepIntegral.lean` — Exact finite-level staircase integral `stepIntegral` with linearity,
  monotonicity, indicator evaluation, and refinement invariance (`stepIntegral_eq_of_subset`).
- `LocalCriterion.lean` — Level flats, `flatPrice`, `ptHeight`, adapted-basis existence (`A2`),
  Equation `(1)` (`adapted_basis_span_iff`), the exact three-way local modularity criterion
  (`local_modularity_criterion`, `C8`), and the `U_{3,4}` non-modular boundary example (`A5`).
- `StreamAndReverse.lean` — Stream records, Equation `(2)` (`rank_integral_eq_totalRankGain`),
  Equation `(3)` (`finalCharge_ge_price_add_rank_gain`), all-or-nothing reverse scan (`C1`) and
  Equation `(4)` (`potentialJ_take_sub_eq_sum_labels`), unpruned fractional approximation (`C2`),
  and modular-flat Conjecture 23 at `alpha = 1` (`C3`).
- `Chains.lean` — Fundamental circuits (`fundamentalCircuit`), exchange-chain tip replacement with
  level-closure preservation, storage bounds (`<= r L` live records, `<= r L + 1` on arrival),
  pruned-run existence (`A3`), pruned fractional approximation (`C6`), geometric mass-loss
  sharpness (`C7`), and the supporting `(k + epsilon)` parameter corollary (`A4`).
- `Submodular.lean` — Live-stack persistence, conditional expectation and Abel summation
  on the finite Bernoulli cube, the telescoping bounds on `f(H)` and `f(T)` in (5),
  and the pathwise bound on `f(H ∪ O)` in (6). `C9` and `C10` assume normalized
  nonnegative submodular objectives (`f(∅) = 0`), `alpha > 1`, local modularity on
  admitted blocks and live-stack marginals. `C9` assumes monotonicity as well. The
  randomized bound uses independent draws on a fixed stream with causal pre-coin states.
  For integers `k ≥ 1`, `A6` and `A7` minimize the corresponding unpruned scalar
  expressions over `alpha > 1`.
- `ScopeAndSharpness.lean` — Direct sum of local matroids (`kMatroidIntersection_conjecture23`, `A8`),
  stack equivalence with the `k`-component generalization `gjsAlg2Prefix` of GJS Algorithm 2
  and loop-free Conjecture 23 guarantee
  (`gjsAlg2_stack_equivalence_and_conjecture23`, `C4`), linear subspace matroid over any field `K`
  (`linearSubspaceMatroid_submodule_isModularFlat`, `A9`), grouped-column linear matroid parity
  correspondence and unpruned/pruned streaming guarantees
  (`linearMatroidParity_grouped_columns_streaming`, `A10`), and sharpness of factor `k` on `k + 1`
  unit-weight linear blocks (`factor_k_sharp_linear_blocks`, `C5`).
- `Sanity.lean` — Affirmative and negative definition tests and exact hypothesis-satisfiability witnesses.
- `Verify.lean` — `#print axioms` checks for the 239 explicitly listed declarations in this library.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
