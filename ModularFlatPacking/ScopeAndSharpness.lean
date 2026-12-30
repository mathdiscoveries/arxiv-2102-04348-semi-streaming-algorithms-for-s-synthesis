/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import ModularFlatPacking.Defs
public import ModularFlatPacking.StepIntegral
public import ModularFlatPacking.LocalCriterion
public import ModularFlatPacking.StreamAndReverse
public import ModularFlatPacking.Chains

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Scope Reductions (Matchoids / `k`-Matroid Intersection & Linear Matroid Parity) and Sharpness

Formalizes Section 5 of the proof:
- **Direct sum of local matroids (`directSumMatroid`)**:
  - Rank-`≤ 1` flats are modular in any finite-rank matroid (`isModularFlat_of_rank_le_one`).
  - Matchoid / `k`-matroid intersection item flats `matchoidItemFlat`, when each arrival is a
    non-loop in every incident matroid (`∀ j ∈ comps e, e ∉ (M j).cl ∅`), are modular flats of
    rank `|comps e|` and packings coincide with simultaneous local independence
    (`matchoid_isPacking_iff`). The fractional equivalence with local rank inequalities is proved
    for loop-free `k`-matroid intersection, where every incidence set is `Finset.univ`
    (`kMatroidIntersection_isFractionalPacking_iff`).
  - Specializes Conjecture 23 to weighted loop-free `k`-matroid intersection
    (`kMatroidIntersection_conjecture23`).
- **Linear subspace matroid (`linearSubspaceMatroid K r`)** over any field `K` and ambient
  dimension `r`:
  - Every `Submodule K (Fin r → K)` is a modular flat (`linearSubspaceMatroid_submodule_isModularFlat`),
    realizing `k`-block linear matroid parity over any field `K`.
- **Compared Core Theorem (`factor_k_sharp_linear_blocks`)**:
  For every `k ≥ 1`, any field `K`, and every `α ≥ 1`, constructs `k + 1` unit-weight `k`-dimensional
  linear subspaces in `Fin (k * k) → K` such that:
  1. Every block is a modular flat of rank exactly `k`,
  2. There is an integral packing `O` of weight `k`,
  3. In EVERY valid unpruned run, ONLY the first block is saved, so EVERY packing contained in the
     saved stack has weight at most `1`.
-/

@[expose] public section

namespace ModularFlatPacking

open Finset

/-! ### Direct Sum of Local Matroids (Matchoids & `k`-Matroid Intersection) -/

/-- Slice of a subset `X : Set (J × E)` at component `j : J`. -/
def compSlice {J E : Type*} (X : Set (J × E)) (j : J) : Set E :=
  {x : E | (j, x) ∈ X}

lemma directSumMatroid_rank_empty {J E : Type*} [Fintype J]
    (M : J → FiniteRankMatroid E) :
    ∑ j : J, (M j).rank (compSlice (∅ : Set (J × E)) j) = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h : compSlice (∅ : Set (J × E)) j = ∅ := by ext x; simp [compSlice]
  rw [h, (M j).rank_empty]

lemma directSumMatroid_rank_mono {J E : Type*} [Fintype J]
    (M : J → FiniteRankMatroid E) :
    ∀ ⦃X Y : Set (J × E)⦄, X ⊆ Y →
      ∑ j : J, (M j).rank (compSlice X j) ≤ ∑ j : J, (M j).rank (compSlice Y j) := by
  intro X Y hXY
  refine Finset.sum_le_sum (fun j _ => (M j).rank_mono (fun x hx => hXY hx))

lemma directSumMatroid_rank_submod {J E : Type*} [Fintype J]
    (M : J → FiniteRankMatroid E) :
    ∀ X Y : Set (J × E),
      ∑ j : J, (M j).rank (compSlice (X ∪ Y) j) + ∑ j : J, (M j).rank (compSlice (X ∩ Y) j) ≤
      ∑ j : J, (M j).rank (compSlice X j) + ∑ j : J, (M j).rank (compSlice Y j) := by
  intro X Y
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hu : compSlice (X ∪ Y) j = compSlice X j ∪ compSlice Y j := by ext x; simp [compSlice]
  have hi : compSlice (X ∩ Y) j = compSlice X j ∩ compSlice Y j := by ext x; simp [compSlice]
  rw [hu, hi]
  exact (M j).rank_submod _ _

lemma directSumMatroid_rank_card_le {J E : Type*} [Fintype J]
    (M : J → FiniteRankMatroid E) :
    ∀ s : Finset (J × E),
      ∑ j : J, (M j).rank (compSlice (s : Set (J × E)) j) ≤ s.card := by
  intro s; classical
  have hle : ∀ j : J, (M j).rank (compSlice (s : Set (J × E)) j) ≤ (s.filter (fun p => p.1 = j)).card := by
    intro j; let sj : Finset E := (s.filter (fun p => p.1 = j)).image Prod.snd
    have hEq : compSlice (s : Set (J × E)) j = (sj : Set E) := by
      apply Set.ext; intro x; change (j, x) ∈ s ↔ x ∈ sj; rw [Finset.mem_image]
      exact ⟨fun hx => ⟨(j, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩,
        fun h => by rcases h with ⟨p, hp, hpx⟩; have hp' := Finset.mem_filter.mp hp; exact ((Prod.ext hp'.2 hpx : p = (j, x))) ▸ hp'.1⟩
    rw [hEq]; exact le_trans ((M j).rank_card_le sj) Finset.card_image_le
  calc ∑ j : J, (M j).rank (compSlice (s : Set (J × E)) j)
      ≤ ∑ j : J, (s.filter (fun p => p.1 = j)).card := Finset.sum_le_sum (fun j _ => hle j)
    _ = s.card := by
        rw [← Finset.card_biUnion]
        · congr 1; apply Finset.ext; intro p; rw [Finset.mem_biUnion]
          exact ⟨fun h => by rcases h with ⟨j, _, hj⟩; exact (Finset.mem_filter.mp hj).1,
            fun hp => ⟨p.1, Finset.mem_univ p.1, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩⟩
        · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro p hp1 hp2; exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)

lemma directSumMatroid_rank_finite_witness {J E : Type*} [Fintype J]
    (M : J → FiniteRankMatroid E) :
    ∀ X : Set (J × E), ∃ s : Finset (J × E), (s : Set (J × E)) ⊆ X ∧
      ∑ j : J, (M j).rank (compSlice (s : Set (J × E)) j) = ∑ j : J, (M j).rank (compSlice X j) := by
  intro X; classical
  choose s hs_sub hs_rk using fun j => (M j).rank_finite_witness (compSlice X j)
  let W : Finset (J × E) := Finset.univ.biUnion (fun j => (s j).image (fun x => (j, x)))
  refine ⟨W, fun p hp => ?_, Finset.sum_congr rfl (fun j _ => ?_)⟩
  · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hp) with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨x, hx, hpx⟩; exact hpx ▸ hs_sub j (Finset.mem_coe.mpr hx)
  · have hslice : compSlice (W : Set (J × E)) j = (s j : Set E) := by
      apply Set.ext; intro x; change (j, x) ∈ W ↔ x ∈ s j; rw [Finset.mem_biUnion]
      exact ⟨fun h => by rcases h with ⟨j', _, hj'⟩; rcases Finset.mem_image.mp hj' with ⟨x', hx', hpair⟩; have hj_eq : j' = j := congrArg Prod.fst hpair; have hx_eq : x' = x := congrArg Prod.snd hpair; subst hj_eq; subst hx_eq; exact hx',
        fun hx => ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩⟩
    rw [hslice, hs_rk j]

/-- Direct sum of a finite family of finite-rank matroids `M : J → FiniteRankMatroid E` on
    disjoint copies `J × E`, with additive rank `∑ j, (M j).rank (compSlice X j)`. -/
def directSumMatroid {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E) :
    FiniteRankMatroid (J × E) :=
  ⟨fun X => ∑ j : J, (M j).rank (compSlice X j),
   directSumMatroid_rank_empty M, directSumMatroid_rank_mono M, directSumMatroid_rank_submod M,
   directSumMatroid_rank_card_le M, directSumMatroid_rank_finite_witness M⟩

/-- Item flat in the direct sum of local matroids `M : J → FiniteRankMatroid E`:
    closure of `{(j, e) | j ∈ C}`. -/
def matchoidItemFlat {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E)
    (C : Finset J) (e : E) : Set (J × E) :=
  (directSumMatroid M).cl {p : J × E | p.1 ∈ C ∧ p.2 = e}

section DirectSumLemmas

/-- Every flat of rank at most `1` in ANY finite-rank matroid is modular. -/
theorem isModularFlat_of_rank_le_one {E : Type*} (M : FiniteRankMatroid E) {B : Set E}
    (hflat : M.IsFlat B) (hrk : M.rank B ≤ 1) : M.IsModularFlat B := by
  refine ⟨hflat, fun F hF => ?_⟩
  rcases Nat.eq_zero_or_pos (M.rank B) with h0 | hpos
  · have h1 := M.rankDrop_le_left B F
    have h2 := M.rank_inter_le_rankDrop B F
    omega
  · have hB1 : M.rank B = 1 := by omega
    by_cases hBF : B ⊆ F
    · have hu : B ∪ F = F := Set.union_eq_right.mpr hBF
      have hi : B ∩ F = B := Set.inter_eq_left.mpr hBF
      unfold FiniteRankMatroid.rankDrop
      rw [hu, hi]
      omega
    · rw [Set.not_subset] at hBF
      obtain ⟨x, hxB, hxF⟩ := hBF
      have hx_not_cl : x ∉ M.cl F := by rwa [hF]
      have hsucc : M.rank (insert x F) = M.rank F + 1 := by
        rcases M.rank_insert_eq_or_succ x F with heq | hs
        · exact (hx_not_cl heq).elim
        · exact hs
      have hle_u : M.rank (insert x F) ≤ M.rank (B ∪ F) :=
        M.rank_mono (Set.insert_subset (Or.inl hxB) Set.subset_union_right)
      have hdrop := M.rankDrop_add_rank_union B F
      have hle_i := M.rank_inter_le_rankDrop B F
      omega

lemma directSum_cl_iff {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E)
    (X : Set (J × E)) (j : J) (x : E) :
    (j, x) ∈ (directSumMatroid M).cl X ↔ x ∈ (M j).cl (compSlice X j) := by
  classical
  have hslice_eq : ∀ j' : J,
      compSlice (insert (j, x) X) j' =
        if j' = j then insert x (compSlice X j) else compSlice X j' := by
    intro j'
    ext y
    by_cases hjj : j' = j
    · subst hjj; simp [compSlice]
    · simp [compSlice, hjj]
  have hsum_ins : (directSumMatroid M).rank (insert (j, x) X) =
      (M j).rank (insert x (compSlice X j)) +
        ∑ j' ∈ Finset.univ.erase j, (M j').rank (compSlice X j') := by
    change ∑ j' : J, (M j').rank (compSlice (insert (j, x) X) j') = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp only [hslice_eq j, ↓reduceIte]
    · refine Finset.sum_congr rfl (fun j' hj' => ?_)
      have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
      simp only [hslice_eq j', hne, ↓reduceIte]
  have hsum_X : (directSumMatroid M).rank X =
      (M j).rank (compSlice X j) +
        ∑ j' ∈ Finset.univ.erase j, (M j').rank (compSlice X j') := by
    change ∑ j' : J, (M j').rank (compSlice X j') = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  show (directSumMatroid M).rank (insert (j, x) X) = (directSumMatroid M).rank X ↔
    (M j).rank (insert x (compSlice X j)) = (M j).rank (compSlice X j)
  rw [hsum_ins, hsum_X]
  omega

lemma directSum_isFlat_iff {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E)
    (F : Set (J × E)) :
    (directSumMatroid M).IsFlat F ↔ ∀ j : J, (M j).IsFlat (compSlice F j) := by
  constructor
  · intro hF j
    apply Set.Subset.antisymm _ ((M j).subset_cl _)
    intro x hx
    have hmem : (j, x) ∈ (directSumMatroid M).cl F := (directSum_cl_iff M F j x).mpr hx
    rwa [hF] at hmem
  · intro hAll
    apply Set.Subset.antisymm _ ((directSumMatroid M).subset_cl _)
    rintro ⟨j, x⟩ hx
    have hmem := (directSum_cl_iff M F j x).mp hx
    rwa [hAll j] at hmem

lemma directSum_rankDrop_eq_sum {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E)
    (B F : Set (J × E)) :
    (directSumMatroid M).rankDrop B F = ∑ j : J, (M j).rankDrop (compSlice B j) (compSlice F j) := by
  have h1 := (directSumMatroid M).rankDrop_add_rank_union B F
  have hsum : ∑ j : J, (M j).rankDrop (compSlice B j) (compSlice F j) +
      (directSumMatroid M).rank (B ∪ F) =
      (directSumMatroid M).rank B + (directSumMatroid M).rank F := by
    change ∑ j : J, (M j).rankDrop (compSlice B j) (compSlice F j) +
      ∑ j : J, (M j).rank (compSlice (B ∪ F) j) =
      ∑ j : J, (M j).rank (compSlice B j) + ∑ j : J, (M j).rank (compSlice F j)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hu : compSlice (B ∪ F) j = compSlice B j ∪ compSlice F j := by ext x; simp [compSlice]
    rw [hu]
    exact (M j).rankDrop_add_rank_union _ _
  omega

/-- Every matchoid item flat `matchoidItemFlat M C e` (for non-loop `e` in each `j ∈ C`) is a
    modular flat of `directSumMatroid M` of rank `C.card`. -/
theorem matchoidItemFlat_isModularFlat {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E)
    (C : Finset J) (e : E) (hnl : ∀ j ∈ C, e ∉ (M j).cl ∅) :
    (directSumMatroid M).IsModularFlat (matchoidItemFlat M C e) ∧
    (directSumMatroid M).rank (matchoidItemFlat M C e) = C.card := by
  classical
  have hslice : ∀ j : J, compSlice (matchoidItemFlat M C e) j =
      if j ∈ C then (M j).cl {e} else (M j).cl ∅ := by
    intro j
    ext x
    simp only [compSlice, Set.mem_ofPred_eq, matchoidItemFlat, directSum_cl_iff]
    by_cases hj : j ∈ C
    · simp only [hj, ↓reduceIte, true_and]
      have hs : {x : E | x = e} = {e} := rfl
      rw [hs]
    · simp only [hj, ↓reduceIte, false_and]
      have hs : {x : E | False} = ∅ := rfl
      rw [hs]
  have hslice_mod : ∀ j : J, (M j).IsModularFlat (compSlice (matchoidItemFlat M C e) j) := by
    intro j
    rw [hslice j]
    by_cases hj : j ∈ C
    · simp only [hj, ↓reduceIte]
      refine isModularFlat_of_rank_le_one (M j) ((M j).isFlat_cl _) ?_
      rw [(M j).rank_cl]
      exact (M j).rank_singleton_le_one e
    · simp only [hj, ↓reduceIte]
      refine isModularFlat_of_rank_le_one (M j) ((M j).isFlat_cl _) ?_
      rw [(M j).rank_cl, (M j).rank_empty]
      exact Nat.zero_le 1
  constructor
  · refine ⟨(directSumMatroid M).isFlat_cl _, fun F hF => ?_⟩
    rw [directSum_rankDrop_eq_sum]
    have hFj := (directSum_isFlat_iff M F).mp hF
    change _ = ∑ j : J, (M j).rank (compSlice (matchoidItemFlat M C e ∩ F) j)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hi : compSlice (matchoidItemFlat M C e ∩ F) j =
        compSlice (matchoidItemFlat M C e) j ∩ compSlice F j := by ext x; simp [compSlice]
    rw [hi]
    exact (hslice_mod j).2 (compSlice F j) (hFj j)
  · classical
    change ∑ j : J, (M j).rank (compSlice (matchoidItemFlat M C e) j) = C.card
    have hterm : ∀ j : J, (M j).rank (compSlice (matchoidItemFlat M C e) j) =
        if j ∈ C then 1 else 0 := by
      intro j
      rw [hslice j]
      by_cases hj : j ∈ C
      · simp only [hj, ↓reduceIte, (M j).rank_cl]
        have h1 : insert e (∅ : Set E) = {e} := by ext z; simp
        have hnlj := hnl j hj
        rcases (M j).rank_insert_eq_or_succ e ∅ with heq | hsucc
        · exact (hnlj heq).elim
        · rw [h1, (M j).rank_empty] at hsucc; exact hsucc
      · simp only [hj, ↓reduceIte, (M j).rank_cl, (M j).rank_empty]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hfilt : Finset.univ.filter (fun j : J => j ∈ C) = C := by ext j; simp
    rw [hfilt, Nat.cast_id]

/-- **Matchoid / `k`-Matroid Intersection Packing Equivalence:**
    A subset `I` of non-loop items (the map `elem` need not be injective) is a packing of their
    `matchoidItemFlat`s in `directSumMatroid M` iff for every local matroid `j : J`,
    `{elem i | i ∈ I, j ∈ comps i}` has rank equal to `|{i ∈ I | j ∈ comps i}|`
    (simultaneous local independence). -/
theorem matchoid_isPacking_iff {J E ι : Type*} [Fintype J] [DecidableEq J] [DecidableEq E]
    (M : J → FiniteRankMatroid E) (comps : ι → Finset J) (elem : ι → E)
    (hnl : ∀ i : ι, ∀ j ∈ comps i, elem i ∉ (M j).cl ∅) (I : Finset ι) :
    IsPacking (directSumMatroid M) (fun i => matchoidItemFlat M (comps i) (elem i)) I ↔
    ∀ j : J,
      (M j).rank (⋃ i ∈ I.filter (fun i => j ∈ comps i), {elem i}) =
        (I.filter (fun i => j ∈ comps i)).card := by
  classical
  have hrk_i : ∀ i : ι, (directSumMatroid M).rank (matchoidItemFlat M (comps i) (elem i)) =
      (comps i).card := fun i => (matchoidItemFlat_isModularFlat M (comps i) (elem i) (hnl i)).2
  have hsum_eq : ∑ i ∈ I, (directSumMatroid M).rank (matchoidItemFlat M (comps i) (elem i)) =
      ∑ j : J, (I.filter (fun i => j ∈ comps i)).card := by
    simp_rw [hrk_i]
    have h1 : ∀ i : ι, (comps i).card = ∑ j : J, if j ∈ comps i then 1 else 0 := by
      intro i
      rw [Finset.sum_boole]
      have hf : Finset.univ.filter (fun j : J => j ∈ comps i) = comps i := by ext j; simp
      rw [hf, Nat.cast_id]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
  have hslice_U : ∀ j : J,
      (M j).rank (compSlice (⋃ i ∈ I, matchoidItemFlat M (comps i) (elem i)) j) =
      (M j).rank (⋃ i ∈ I.filter (fun i => j ∈ comps i), {elem i}) := by
    intro j
    -- Closure of (⋃ i ∈ I, compSlice (itemFlat i) j) = closure of (⋃ i ∈ I.filter (j ∈ comps i), {elem i})!
    have hsub1 : (⋃ i ∈ I.filter (fun i => j ∈ comps i), ({elem i} : Set E)) ⊆
        compSlice (⋃ i ∈ I, matchoidItemFlat M (comps i) (elem i)) j := by
      intro x hx
      simp only [Set.mem_iUnion, Finset.mem_filter, Set.mem_singleton_iff] at hx
      obtain ⟨i, ⟨hiI, hjc⟩, rfl⟩ := hx
      simp only [compSlice, Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨i, hiI, ?_⟩
      apply (directSumMatroid M).subset_cl
      exact ⟨hjc, rfl⟩
    have hsub2 : compSlice (⋃ i ∈ I, matchoidItemFlat M (comps i) (elem i)) j ⊆
        (M j).cl (⋃ i ∈ I.filter (fun i => j ∈ comps i), ({elem i} : Set E)) := by
      intro x hx
      simp only [compSlice, Set.mem_ofPred_eq, Set.mem_iUnion, matchoidItemFlat,
        directSum_cl_iff] at hx
      obtain ⟨i, hiI, hcl_i⟩ := hx
      by_cases hjc : j ∈ comps i
      · have hs : {x : E | j ∈ comps i ∧ x = elem i} = {elem i} := by
          ext y; simp [hjc]
        rw [hs] at hcl_i
        refine (M j).cl_mono (fun y hy => ?_) hcl_i
        simp only [Set.mem_iUnion, Finset.mem_filter]
        exact ⟨i, ⟨hiI, hjc⟩, hy⟩
      · have hs : {x : E | j ∈ comps i ∧ x = elem i} = ∅ := by
          ext y; simp [hjc]
        rw [hs] at hcl_i
        exact (M j).cl_mono (Set.empty_subset _) hcl_i
    have hle1 := (M j).rank_mono hsub1
    have hle2 := (M j).rank_mono hsub2
    rw [(M j).rank_cl] at hle2
    omega
  have hle_j : ∀ j : J,
      (M j).rank (⋃ i ∈ I.filter (fun i => j ∈ comps i), ({elem i} : Set E)) ≤
        (I.filter (fun i => j ∈ comps i)).card := by
    intro j
    let s : Finset E := (I.filter (fun i => j ∈ comps i)).image elem
    have hU : (⋃ i ∈ I.filter (fun i => j ∈ comps i), ({elem i} : Set E)) = (s : Set E) := by
      ext x; simp [s, eq_comm]
    rw [hU]
    exact le_trans ((M j).rank_card_le s) Finset.card_image_le
  unfold IsPacking
  rw [hsum_eq]
  change (∑ j : J, (M j).rank (compSlice (⋃ i ∈ I, matchoidItemFlat M (comps i) (elem i)) j)) = _ ↔ _
  simp_rw [hslice_U]
  constructor
  · intro hEq j
    by_contra hne
    have hlt : (M j).rank (⋃ i ∈ I.filter (fun i => j ∈ comps i), ({elem i} : Set E)) <
        (I.filter (fun i => j ∈ comps i)).card := lt_of_le_of_ne (hle_j j) hne
    have hsum_lt : ∑ j' : J, (M j').rank (⋃ i ∈ I.filter (fun i => j' ∈ comps i), ({elem i} : Set E)) <
        ∑ j' : J, (I.filter (fun i => j' ∈ comps i)).card :=
      Finset.sum_lt_sum (fun j' _ => hle_j j') ⟨j, Finset.mem_univ j, hlt⟩
    omega
  · intro hAll
    exact Finset.sum_congr rfl (fun j _ => hAll j)

/-- **Weighted `k`-Matroid Intersection Corollary of Conjecture 23:**
    For any `k` finite-rank matroids `M : Fin k → FiniteRankMatroid E` (`k ≥ 1`) and any stream of
    non-loop items `elem : Fin n → E` with weights `w : Fin n → ℝ`, there exists an unpruned run
    at `α = 1` in `directSumMatroid M` whose reverse-scan output `Tids` is simultaneously
    independent in all `k` matroids and achieves a `k`-approximation against every fractional
    assignment `x` satisfying the local matroid rank constraints. -/
theorem kMatroidIntersection_conjecture23 {E : Type*} {n k : ℕ} (hk : 1 ≤ k)
    (M : Fin k → FiniteRankMatroid E) (elem : Fin n → E) (w : Fin n → ℝ)
    (hnl : ∀ (i : Fin n) (j : Fin k), elem i ∉ (M j).cl ∅) :
    let B : Fin n → Set (Fin k × E) := fun i => matchoidItemFlat M Finset.univ (elem i)
    ∃ hist : Fin (n + 1) → List (SavedRecord (Fin k × E) (Fin n)),
      IsUnprunedRun (directSumMatroid M) B w 1 hist ∧
      let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n))
        ((reverseScan (directSumMatroid M) (hist (Fin.last n))).map SavedRecord.id)
      (∀ j : Fin k, (M j).rank (⋃ i ∈ Tids, {elem i}) = Tids.card) ∧
      ∀ x : Fin n → ℝ, IsFractionalPacking (directSumMatroid M) B x →
        ∑ e : Fin n, w e * x e ≤ (k : ℝ) * ∑ e ∈ Tids, w e := by
  classical
  dsimp only
  set B : Fin n → Set (Fin k × E) := fun i => matchoidItemFlat M Finset.univ (elem i)
  have hmod : ∀ i : Fin n, (directSumMatroid M).IsModularFlat (B i) := fun i =>
    (matchoidItemFlat_isModularFlat M Finset.univ (elem i) (fun j _ => hnl i j)).1
  have hrk : ∀ i : Fin n, 1 ≤ (directSumMatroid M).rank (B i) ∧
      (directSumMatroid M).rank (B i) ≤ k := by
    intro i
    have heq : (directSumMatroid M).rank (B i) = k := by
      have h1 := (matchoidItemFlat_isModularFlat M Finset.univ (elem i) (fun j _ => hnl i j)).2
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    omega
  obtain ⟨hist, hrun, hpack, hbound⟩ :=
    conjecture23_fractional_bound (directSumMatroid M) B w hmod hrk
  refine ⟨hist, hrun, ?_, hbound⟩
  have hiff := (matchoid_isPacking_iff M (fun _ => Finset.univ) elem
    (fun i j _ => hnl i j) _).mp hpack
  intro j
  simpa using hiff j

/-- Component-`j` labeled points extracted from the generalized Garg–Jordan–Svensson Algorithm 2
    stack `S : List (Fin n × (Fin k → ℝ))`. -/
def gjsCompPts {E : Type*} {n k : ℕ} (elem : Fin n → E)
    (S : List (Fin n × (Fin k → ℝ))) (j : Fin k) : List (E × ℝ) :=
  S.map (fun r => (elem r.1, r.2 j))

/-- Generalization of the Garg–Jordan–Svensson Algorithm 2 stack update
    (`arXiv:2102.04348v1`, Section 3 & Conjecture 23) to `k` components and threshold `α`.
    For loop-free arrivals, `k = 2` and `α = 1` give the printed update. Compute componentwise
    heights `a j = ptHeight (M j) (gjsCompPts elem S j) (elem i)`, total price `c = ∑ j, a j`,
    and push `(i, fun j => a j + (w i - c))` iff `w i > α * c`. -/
noncomputable def gjsAlg2Step {E : Type*} {n k : ℕ}
    (M : Fin k → FiniteRankMatroid E) (elem : Fin n → E) (w : Fin n → ℝ) (α : ℝ)
    (S : List (Fin n × (Fin k → ℝ))) (i : Fin n) : List (Fin n × (Fin k → ℝ)) :=
  let a : Fin k → ℝ := fun j => ptHeight (M j) (gjsCompPts elem S j) (elem i)
  let c : ℝ := ∑ j : Fin k, a j
  @ite (List (Fin n × (Fin k → ℝ))) (w i > α * c) (Classical.propDecidable _)
    (S ++ [(i, fun j => a j + (w i - c))]) S

/-- Generalized Algorithm 2 stack after the first `m ≤ n` stream items. -/
noncomputable def gjsAlg2Prefix {E : Type*} {n k : ℕ}
    (M : Fin k → FiniteRankMatroid E) (elem : Fin n → E) (w : Fin n → ℝ) (α : ℝ) :
    (m : ℕ) → m ≤ n → List (Fin n × (Fin k → ℝ))
  | 0, _ => []
  | m + 1, hm =>
    gjsAlg2Step M elem w α (gjsAlg2Prefix M elem w α m (Nat.le_of_succ_le hm))
      ⟨m, Nat.lt_of_succ_le hm⟩

lemma compSlice_matchoidItemFlat_univ {J E : Type*} [Fintype J]
    (M : J → FiniteRankMatroid E) (e : E) (j : J) :
    compSlice (matchoidItemFlat M Finset.univ e) j = (M j).cl {e} := by
  ext x
  simp only [compSlice, Set.mem_ofPred_eq, matchoidItemFlat, directSum_cl_iff, Finset.mem_univ,
    true_and]
  have hs : {z : E | z = e} = {e} := rfl
  rw [hs]

lemma rank_singleton_eq_one_of_not_mem_cl_empty {E : Type*} (M : FiniteRankMatroid E)
    {x : E} (hx : x ∉ M.cl ∅) : M.rank {x} = 1 := by
  have h1 : insert x (∅ : Set E) = {x} := by ext z; simp
  rcases M.rank_insert_eq_or_succ x ∅ with heq | hsucc
  · exact (hx heq).elim
  · rw [h1, M.rank_empty] at hsucc; exact hsucc

lemma cl_singleton_eq_of_mem_cl_singleton {E : Type*} (M : FiniteRankMatroid E)
    {e x : E} (he : e ∉ M.cl ∅) (hx : x ∉ M.cl ∅) (hmem : x ∈ M.cl {e}) :
    M.cl {x} = M.cl {e} := by
  have hsub : ({x} : Set E) ⊆ M.cl {e} := Set.singleton_subset_iff.mpr hmem
  have hrk : M.rank {x} = M.rank (M.cl {e}) := by
    rw [M.rank_cl, rank_singleton_eq_one_of_not_mem_cl_empty M hx,
        rank_singleton_eq_one_of_not_mem_cl_empty M he]
  rw [M.cl_eq_of_subset_of_rank_eq hsub hrk, M.cl_idem]

lemma mem_flat_iff_of_mem_cl_singleton {E : Type*} (M : FiniteRankMatroid E)
    {e x : E} (he : e ∉ M.cl ∅) (hx : x ∉ M.cl ∅) (hmem : x ∈ M.cl {e})
    {F : Set E} (hF : M.IsFlat F) :
    x ∈ F ↔ e ∈ F := by
  have hcl := cl_singleton_eq_of_mem_cl_singleton M he hx hmem
  constructor
  · intro hxF
    have hsub : ({x} : Set E) ⊆ F := Set.singleton_subset_iff.mpr hxF
    have hecl : e ∈ M.cl F := by
      have : e ∈ M.cl {x} := hcl.symm ▸ M.subset_cl {e} (Set.mem_singleton e)
      exact M.cl_mono hsub this
    rwa [hF] at hecl
  · intro heF
    have hsub : ({e} : Set E) ⊆ F := Set.singleton_subset_iff.mpr heF
    have hxcl : x ∈ M.cl F := M.cl_mono hsub hmem
    rwa [hF] at hxcl

lemma rankDrop_cl_singleton_flat {E : Type*} (M : FiniteRankMatroid E)
    {e : E} (he : e ∉ M.cl ∅) {F : Set E} (hF : M.IsFlat F) :
    M.rankDrop (M.cl {e}) F = @ite ℕ (e ∈ F) (Classical.propDecidable _) 1 0 := by
  have hmod : M.IsModularFlat (M.cl {e}) := by
    refine isModularFlat_of_rank_le_one M (M.isFlat_cl _) ?_
    rw [M.rank_cl]; exact M.rank_singleton_le_one e
  rw [hmod.2 F hF]
  by_cases heF : e ∈ F
  · simp only [heF, ↓reduceIte]
    have hsub : M.cl {e} ⊆ F := by
      rw [← hF]; exact M.cl_mono (Set.singleton_subset_iff.mpr heF)
    rw [Set.inter_eq_left.mpr hsub, M.rank_cl, rank_singleton_eq_one_of_not_mem_cl_empty M he]
  · simp only [heF, ↓reduceIte]
    have hsub : M.cl {e} ∩ F ⊆ M.cl ∅ := by
      rintro x ⟨hxcl, hxF⟩
      by_contra hnl
      exact heF ((mem_flat_iff_of_mem_cl_singleton M he hnl hxcl hF).mp hxF)
    have hle := M.rank_mono hsub
    rw [M.rank_cl, M.rank_empty] at hle
    omega

lemma eq_of_nonneg_of_le_iff_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ τ : ℝ, 0 < τ → (τ ≤ u ↔ τ ≤ v)) : u = v := by
  apply le_antisymm
  · by_cases hu0 : u = 0
    · rw [hu0]; exact hv
    · exact (h u (lt_of_le_of_ne hu (Ne.symm hu0))).mp (le_refl u)
  · by_cases hv0 : v = 0
    · rw [hv0]; exact hu
    · exact (h v (lt_of_le_of_ne hv (Ne.symm hv0))).mpr (le_refl v)

lemma kMatroidIntersection_isFractionalPacking_iff {E : Type*} {n k : ℕ}
    (M : Fin k → FiniteRankMatroid E) (elem : Fin n → E)
    (hnl : ∀ (i : Fin n) (j : Fin k), elem i ∉ (M j).cl ∅) (x : Fin n → ℝ) :
    IsFractionalPacking (directSumMatroid M)
      (fun i => matchoidItemFlat M Finset.univ (elem i)) x ↔
    (∀ i : Fin n, 0 ≤ x i) ∧
    ∀ (j : Fin k) (F : Set E), (M j).IsFlat F →
      ∑ i : Fin n, (@ite ℝ (elem i ∈ F) (Classical.propDecidable _) 1 0) * x i ≤
        ((M j).rank F : ℝ) := by
  classical
  constructor
  · rintro ⟨hx0, hflat⟩
    refine ⟨hx0, fun j F hF => ?_⟩
    let G : Set (Fin k × E) := {p | if p.1 = j then p.2 ∈ F else p.2 ∈ (M p.1).cl ∅}
    have hsliceG : ∀ j' : Fin k, compSlice G j' = if j' = j then F else (M j').cl ∅ := by
      intro j'; ext z; by_cases hjj : j' = j <;> simp [compSlice, G, hjj]
    have hGflat : (directSumMatroid M).IsFlat G := by
      rw [directSum_isFlat_iff]
      intro j'
      rw [hsliceG j']
      by_cases hjj : j' = j
      · subst hjj; simp [hF]
      · simp [hjj, (M j').isFlat_cl _]
    have hGrank : (directSumMatroid M).rank G = (M j).rank F := by
      change ∑ j' : Fin k, (M j').rank (compSlice G j') = (M j).rank F
      rw [Finset.sum_eq_single j]
      · simp [hsliceG]
      · intro j' _ hne
        simp [hsliceG j', hne, (M j').rank_cl, (M j').rank_empty]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hGdrop : ∀ i : Fin n,
        ((directSumMatroid M).rankDrop (matchoidItemFlat M Finset.univ (elem i)) G : ℝ) =
          @ite ℝ (elem i ∈ F) (Classical.propDecidable _) 1 0 := by
      intro i
      rw [directSum_rankDrop_eq_sum]
      have hterm : ∀ j' : Fin k,
          (M j').rankDrop (compSlice (matchoidItemFlat M Finset.univ (elem i)) j')
            (compSlice G j') =
            if j' = j then @ite ℕ (elem i ∈ F) (Classical.propDecidable _) 1 0 else 0 := by
        intro j'
        rw [compSlice_matchoidItemFlat_univ, hsliceG j']
        by_cases hjj : j' = j
        · subst hjj
          simp only [↓reduceIte]
          exact rankDrop_cl_singleton_flat (M j') (hnl i j') hF
        · simp only [hjj, ↓reduceIte, (M j').rankDrop_cl_right, (M j').rankDrop_empty_right]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte]
      by_cases hmem : elem i ∈ F <;> simp [hmem]
    have hGineq := hflat G hGflat
    rw [hGrank] at hGineq
    simpa [hGdrop] using hGineq
  · rintro ⟨hx0, hloc⟩
    refine ⟨hx0, fun G hG => ?_⟩
    have hGj := (directSum_isFlat_iff M G).mp hG
    have hdrop : ∀ i : Fin n,
        ((directSumMatroid M).rankDrop (matchoidItemFlat M Finset.univ (elem i)) G : ℝ) =
          ∑ j : Fin k, @ite ℝ (elem i ∈ compSlice G j) (Classical.propDecidable _) 1 0 := by
      intro i
      rw [directSum_rankDrop_eq_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [compSlice_matchoidItemFlat_univ, rankDrop_cl_singleton_flat (M j) (hnl i j) (hGj j)]
      by_cases hmem : elem i ∈ compSlice G j <;> simp [hmem]
    calc ∑ i : Fin n,
            ((directSumMatroid M).rankDrop (matchoidItemFlat M Finset.univ (elem i)) G : ℝ) * x i
        = ∑ i : Fin n, ∑ j : Fin k,
            (@ite ℝ (elem i ∈ compSlice G j) (Classical.propDecidable _) 1 0) * x i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hdrop i, Finset.sum_mul]
      _ = ∑ j : Fin k, ∑ i : Fin n,
            (@ite ℝ (elem i ∈ compSlice G j) (Classical.propDecidable _) 1 0) * x i :=
          Finset.sum_comm
      _ ≤ ∑ j : Fin k, ((M j).rank (compSlice G j) : ℝ) :=
          Finset.sum_le_sum (fun j _ => hloc j (compSlice G j) (hGj j))
      _ = ((directSumMatroid M).rank G : ℝ) := by
          change ∑ j : Fin k, ((M j).rank (compSlice G j) : ℝ) =
            ((∑ j : Fin k, (M j).rank (compSlice G j) : ℕ) : ℝ)
          rw [Nat.cast_sum]

/-- **Stack Equivalence with the Generalized Algorithm 2 Recurrence and Loop-Free Conjecture 23 Guarantee:**
    For any `k ≥ 1` finite-rank matroids `M : Fin k → FiniteRankMatroid E` and any stream of
    non-loop items `elem : Fin n → E` with weights `w : Fin n → ℝ`:
    1. For EVERY threshold `α : ℝ` and EVERY valid direct-sum unpruned run `hist` on the item flats
       `B i = matchoidItemFlat M Finset.univ (elem i)` (regardless of which adapted-basis parallel
       representatives are chosen at each admission), the saved IDs at every prefix `t` equal the
       generalized Algorithm 2 stack IDs `(gjsAlg2Prefix M elem w α t _).map Prod.fst`,
       and the positive-level flat slices (`τ > 0`) equal the component level flats of that stack.
       At arrival `i`, let `F_τ` be the level flat of the direct-sum stack `hist i.castSucc` just
       before that arrival and `a_{ij}` the height of `elem i` in component `j` of the generalized
       Algorithm 2 stack at that prefix. For `τ > 0` the direct-sum rank drop is
       `D(B i, F_τ) = ∑ j, 1_{τ ≤ a_{ij}}` and the price is `flatPrice = ∑ j, a_{ij}`.
    2. At `α = 1`, there exists a valid direct-sum run `hist` whose final stack IDs coincide with
       `S_final = gjsAlg2Prefix M elem w 1 n (le_refl n)` and whose reverse-scan output `Tids` is
       a subset of the generalized Algorithm 2 stack IDs, is simultaneously independent in all `k` matroids, and
       satisfies `∑ e, w e * x e ≤ k * ∑ e ∈ Tids, w e` for every fractional `k`-matroid intersection
       vector `x` (and in particular every simultaneously independent set `O`). -/
theorem gjsAlg2_stack_equivalence_and_conjecture23 {E : Type*} {n k : ℕ} (hk : 1 ≤ k)
    (M : Fin k → FiniteRankMatroid E) (elem : Fin n → E) (w : Fin n → ℝ)
    (hnl : ∀ (i : Fin n) (j : Fin k), elem i ∉ (M j).cl ∅) :
    let B : Fin n → Set (Fin k × E) := fun i => matchoidItemFlat M Finset.univ (elem i)
    (∀ (α : ℝ) (hist : Fin (n + 1) → List (SavedRecord (Fin k × E) (Fin n))),
      IsUnprunedRun (directSumMatroid M) B w α hist →
      (∀ t : Fin (n + 1),
        let S := gjsAlg2Prefix M elem w α t.val (Nat.le_of_lt_succ t.isLt)
        (hist t).map SavedRecord.id = S.map Prod.fst ∧
        ∀ (j : Fin k) (τ : ℝ), 0 < τ →
          compSlice (levelFlat (directSumMatroid M) (stackPts (hist t)) τ) j =
            levelFlat (M j) (gjsCompPts elem S j) τ) ∧
      (∀ i : Fin n,
        let S := gjsAlg2Prefix M elem w α i.val (Nat.le_of_lt i.isLt)
        (∀ τ : ℝ, 0 < τ →
          ((directSumMatroid M).rankDrop (B i)
            (levelFlat (directSumMatroid M) (stackPts (hist i.castSucc)) τ) : ℝ) =
            ∑ j : Fin k,
              @ite ℝ (τ ≤ ptHeight (M j) (gjsCompPts elem S j) (elem i))
                (Classical.propDecidable _) 1 0) ∧
        flatPrice (directSumMatroid M) (stackPts (hist i.castSucc)) (B i) =
          ∑ j : Fin k, ptHeight (M j) (gjsCompPts elem S j) (elem i))) ∧
    (let S_final := gjsAlg2Prefix M elem w 1 n (le_refl n)
     ∃ hist : Fin (n + 1) → List (SavedRecord (Fin k × E) (Fin n)),
      IsUnprunedRun (directSumMatroid M) B w 1 hist ∧
      (hist (Fin.last n)).map SavedRecord.id = S_final.map Prod.fst ∧
      let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n))
        ((reverseScan (directSumMatroid M) (hist (Fin.last n))).map SavedRecord.id)
      Tids ⊆ @List.toFinset (Fin n) (Classical.decEq (Fin n)) (S_final.map Prod.fst) ∧
      (∀ j : Fin k, (M j).rank (⋃ i ∈ Tids, {elem i}) = Tids.card) ∧
      ∀ x : Fin n → ℝ,
        (∀ i : Fin n, 0 ≤ x i) →
        (∀ (j : Fin k) (F : Set E), (M j).IsFlat F →
          ∑ i : Fin n, (@ite ℝ (elem i ∈ F) (Classical.propDecidable _) 1 0) * x i ≤
            ((M j).rank F : ℝ)) →
        ∑ e : Fin n, w e * x e ≤ (k : ℝ) * ∑ e ∈ Tids, w e) := by
  classical
  dsimp only
  set B : Fin n → Set (Fin k × E) := fun i => matchoidItemFlat M Finset.univ (elem i)
  -- Helper deriving rankDrop and flatPrice equality at a step where level-flat slices agree.
  have hstep_price :
      ∀ (P : List ((Fin k × E) × ℝ)) (S : List (Fin n × (Fin k → ℝ))) (i : Fin n),
        (∀ (j : Fin k) (τ : ℝ), 0 < τ →
          compSlice (levelFlat (directSumMatroid M) P τ) j =
            levelFlat (M j) (gjsCompPts elem S j) τ) →
        (∀ τ : ℝ, 0 < τ →
          ((directSumMatroid M).rankDrop (B i) (levelFlat (directSumMatroid M) P τ) : ℝ) =
            ∑ j : Fin k,
              @ite ℝ (τ ≤ ptHeight (M j) (gjsCompPts elem S j) (elem i))
                (Classical.propDecidable _) 1 0) ∧
        flatPrice (directSumMatroid M) P (B i) =
          ∑ j : Fin k, ptHeight (M j) (gjsCompPts elem S j) (elem i) := by
    intro P S i hslice
    have hdrop : ∀ τ : ℝ, 0 < τ →
        ((directSumMatroid M).rankDrop (B i) (levelFlat (directSumMatroid M) P τ) : ℝ) =
          ∑ j : Fin k,
            @ite ℝ (τ ≤ ptHeight (M j) (gjsCompPts elem S j) (elem i))
              (Classical.propDecidable _) 1 0 := by
      intro τ hτ
      rw [directSum_rankDrop_eq_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hfl : (M j).IsFlat (levelFlat (M j) (gjsCompPts elem S j) τ) := (M j).isFlat_cl _
      rw [compSlice_matchoidItemFlat_univ, hslice j τ hτ,
          rankDrop_cl_singleton_flat (M j) (hnl i j) hfl]
      have hiff := (M j).mem_levelFlat_iff_le_ptHeight (gjsCompPts elem S j) (hnl i j) hτ
      by_cases h1 : elem i ∈ levelFlat (M j) (gjsCompPts elem S j) τ
      · have h2 := hiff.mp h1; simp [h1, h2]
      · have h2 : ¬ τ ≤ ptHeight (M j) (gjsCompPts elem S j) (elem i) := fun h => h1 (hiff.mpr h)
        simp [h1, h2]
    refine ⟨hdrop, ?_⟩
    let a : Fin k → ℝ := fun j => ptHeight (M j) (gjsCompPts elem S j) (elem i)
    let L : Finset ℝ := ptLabels P ∪ Finset.univ.image a
    rw [← (directSumMatroid M).flatPrice_eq_stepIntegral_superset P (B i) Finset.subset_union_left]
    rw [stepIntegral_congr L (fun τ _ hτ => hdrop τ hτ), stepIntegral_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact stepIntegral_indicator_le L ((M j).ptHeight_nonneg _ _)
      (Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ j))))
  -- Part 1: Universal stack equivalence for all α and all valid direct-sum runs.
  have hpart1 :
      ∀ (α : ℝ) (hist : Fin (n + 1) → List (SavedRecord (Fin k × E) (Fin n))),
        IsUnprunedRun (directSumMatroid M) B w α hist →
        (∀ t : Fin (n + 1),
          let S := gjsAlg2Prefix M elem w α t.val (Nat.le_of_lt_succ t.isLt)
          (hist t).map SavedRecord.id = S.map Prod.fst ∧
          ∀ (j : Fin k) (τ : ℝ), 0 < τ →
            compSlice (levelFlat (directSumMatroid M) (stackPts (hist t)) τ) j =
              levelFlat (M j) (gjsCompPts elem S j) τ) ∧
        (∀ i : Fin n,
          let S := gjsAlg2Prefix M elem w α i.val (Nat.le_of_lt i.isLt)
          (∀ τ : ℝ, 0 < τ →
            ((directSumMatroid M).rankDrop (B i)
              (levelFlat (directSumMatroid M) (stackPts (hist i.castSucc)) τ) : ℝ) =
              ∑ j : Fin k,
                @ite ℝ (τ ≤ ptHeight (M j) (gjsCompPts elem S j) (elem i))
                  (Classical.propDecidable _) 1 0) ∧
          flatPrice (directSumMatroid M) (stackPts (hist i.castSucc)) (B i) =
            ∑ j : Fin k, ptHeight (M j) (gjsCompPts elem S j) (elem i)) := by
    intro α hist hrun
    have hprefix : ∀ t : Fin (n + 1),
        let S := gjsAlg2Prefix M elem w α t.val (Nat.le_of_lt_succ t.isLt)
        (hist t).map SavedRecord.id = S.map Prod.fst ∧
        ∀ (j : Fin k) (τ : ℝ), 0 < τ →
          compSlice (levelFlat (directSumMatroid M) (stackPts (hist t)) τ) j =
            levelFlat (M j) (gjsCompPts elem S j) τ := by
      intro t
      induction t using Fin.induction with
      | zero =>
        refine ⟨by simp [hrun.1, gjsAlg2Prefix], fun j τ _ => ?_⟩
        rw [hrun.1]
        have he1 : levelPts (stackPts ([] : List (SavedRecord (Fin k × E) (Fin n)))) τ = ∅ := by
          ext p; simp [levelPts, stackPts]
        have he2 : levelPts (gjsCompPts elem (gjsAlg2Prefix M elem w α (0 : Fin (n + 1)).val
            (Nat.le_of_lt_succ (0 : Fin (n + 1)).isLt)) j) τ = ∅ := by
          ext x; simp [levelPts, gjsCompPts, gjsAlg2Prefix]
        ext x
        rw [compSlice, Set.mem_ofPred_eq, levelFlat, levelFlat, he1, he2, directSum_cl_iff]
        have hc0 : compSlice (∅ : Set (Fin k × E)) j = ∅ := by ext z; simp [compSlice]
        rw [hc0]
      | succ i ih =>
        dsimp only at ih ⊢
        set H := hist i.castSucc
        set S := gjsAlg2Prefix M elem w α i.val (Nat.le_of_lt i.isLt)
        have hih1 : H.map SavedRecord.id = S.map Prod.fst := ih.1
        have hih2 : ∀ (j : Fin k) (τ : ℝ), 0 < τ →
            compSlice (levelFlat (directSumMatroid M) (stackPts H) τ) j =
              levelFlat (M j) (gjsCompPts elem S j) τ := ih.2
        set a : Fin k → ℝ := fun j => ptHeight (M j) (gjsCompPts elem S j) (elem i)
        set c : ℝ := ∑ j : Fin k, a j
        have hS_succ : gjsAlg2Prefix M elem w α i.succ.val (Nat.le_of_lt_succ i.succ.isLt) =
            gjsAlg2Step M elem w α S i := rfl
        have hprice_eq : flatPrice (directSumMatroid M) (stackPts H) (B i) = c :=
          (hstep_price (stackPts H) S i hih2).2
        by_cases hpass : w i > α * c
        · have hpass' : w i > α * flatPrice (directSumMatroid M) (stackPts H) (B i) := by
            rwa [hprice_eq]
          obtain ⟨r, hhist_succ, hr_id, hr_blk, hr_wt, hr_step⟩ := (hrun.2 i).1 hpass'
          have hS'_eq : gjsAlg2Step M elem w α S i = S ++ [(i, fun j => a j + (w i - c))] := by
            change @ite _ (w i > α * c) (Classical.propDecidable _)
              (S ++ [(i, fun j => a j + (w i - c))]) S = _
            split_ifs; rfl
          rw [hS_succ, hS'_eq, hhist_succ]
          refine ⟨?_, ?_⟩
          · simp only [List.map_append, List.map_cons, List.map_nil, hr_id]
            exact congrArg (· ++ [i]) hih1
          · -- Analyze r.basis: exact bijection onto Fin k with parallel representatives in each component!
            have hr_price : r.price = c := by rw [hr_step.1, hr_blk, hprice_eq]
            have hr_gain : r.gain = w i - c := by rw [hr_step.2.1, hr_wt, hr_price]
            have hbas := hr_step.2.2.2.2.1.2.1
            have hnodup := hr_step.2.2.2.2.1.1
            have hlen_l := record_labels_length (directSumMatroid M) hr_step
            let basSet : Finset (Fin k × E) := @List.toFinset _ (Classical.decEq _) r.basis
            have hbas_mem_B : ∀ p ∈ basSet, p.2 ∈ (M p.1).cl {elem i} ∧ p.2 ∉ (M p.1).cl ∅ := by
              intro p hp
              have hpB : p ∈ B i := hr_blk ▸ hbas.1 hp
              have hcl : p.2 ∈ (M p.1).cl {elem i} := by
                have := compSlice_matchoidItemFlat_univ M (elem i) p.1
                change p.2 ∈ compSlice (B i) p.1 at hpB
                rwa [this] at hpB
              have hnl_p : p ∉ (directSumMatroid M).cl ∅ :=
                (directSumMatroid M).not_mem_cl_empty_of_isIndep hbas.2.1 hp
              have hnl_2 : p.2 ∉ (M p.1).cl ∅ := by
                intro hloop
                apply hnl_p
                rw [directSum_cl_iff]
                have hc0 : compSlice (∅ : Set (Fin k × E)) p.1 = ∅ := by ext z; simp [compSlice]
                rwa [hc0]
              exact ⟨hcl, hnl_2⟩
            have hfst_inj : Set.InjOn Prod.fst (basSet : Set (Fin k × E)) := by
              intro p₁ hp₁ p₂ hp₂ hfst
              by_contra hne
              let pairFin : Finset (Fin k × E) := {p₁, p₂}
              let pairSet : Set (Fin k × E) := (pairFin : Set (Fin k × E))
              have hpair_sub : pairFin ⊆ basSet := by
                intro z hz
                simp only [pairFin, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hp₁
                · exact hp₂
              have hpair_ind := (directSumMatroid M).isIndep_subset hpair_sub hbas.2.1
              have hcard2 : pairFin.card = 2 := Finset.card_pair hne
              have hrk_le1 : (directSumMatroid M).rank pairSet ≤ 1 := by
                change ∑ j : Fin k, (M j).rank (compSlice pairSet j) ≤ 1
                rw [Finset.sum_eq_single p₁.1]
                · have hsub1 : compSlice pairSet p₁.1 ⊆ (M p₁.1).cl {elem i} := by
                    intro z hz
                    simp only [compSlice, Set.mem_ofPred_eq, pairSet, pairFin, Finset.mem_coe,
                      Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with h1 | h2
                    · have hz1 : z = p₁.2 := congrArg Prod.snd h1
                      rw [hz1]; exact (hbas_mem_B p₁ hp₁).1
                    · have hz2 : z = p₂.2 := congrArg Prod.snd h2
                      rw [hz2, hfst]; exact (hbas_mem_B p₂ hp₂).1
                  calc (M p₁.1).rank (compSlice pairSet p₁.1)
                      ≤ (M p₁.1).rank ((M p₁.1).cl {elem i}) := (M p₁.1).rank_mono hsub1
                    _ = (M p₁.1).rank {elem i} := (M p₁.1).rank_cl _
                    _ ≤ 1 := (M p₁.1).rank_singleton_le_one _
                · intro j' _ hjne
                  have hemp : compSlice pairSet j' = ∅ := by
                    ext z
                    simp only [compSlice, Set.mem_ofPred_eq, pairSet, pairFin, Finset.mem_coe,
                      Finset.mem_insert, Finset.mem_singleton, Set.mem_empty_iff_false, iff_false]
                    rintro (h1 | h2)
                    · exact hjne (congrArg Prod.fst h1)
                    · exact hjne ((congrArg Prod.fst h2).trans hfst.symm)
                  rw [hemp, (M j').rank_empty]
                · intro h; exact (h (Finset.mem_univ _)).elim
              have hrk2 : (directSumMatroid M).rank pairSet = 2 :=
                hpair_ind.trans hcard2
              omega
            have hbas_card : basSet.card = k := by
              have hrkB : (directSumMatroid M).rank (B i) = k := by
                have h1 := (matchoidItemFlat_isModularFlat M Finset.univ (elem i)
                  (fun j _ => hnl i j)).2
                rw [Finset.card_univ, Fintype.card_fin] at h1
                exact h1
              rw [← hbas.2.1, hbas.2.2, hr_blk, hrkB]
            have hfst_surj : ∀ j : Fin k, ∃ x : E, (j, x) ∈ r.basis := by
              have himg_card : (basSet.image Prod.fst).card = k := by
                rw [Finset.card_image_of_injOn hfst_inj, hbas_card]
              have himg_univ : basSet.image Prod.fst = Finset.univ :=
                Finset.eq_univ_of_card _ (by rw [himg_card, Fintype.card_fin])
              intro j
              have hjmem : j ∈ basSet.image Prod.fst := himg_univ ▸ Finset.mem_univ j
              obtain ⟨⟨j', x⟩, hp, rfl⟩ := Finset.mem_image.mp hjmem
              exact ⟨x, (@List.mem_toFinset _ (Classical.decEq _) r.basis (j', x)).mp hp⟩
            have hpt_ht : ∀ p ∈ basSet,
                ptHeight (directSumMatroid M) (stackPts H) p = a p.1 := by
              intro p hp
              have ⟨hp_cl, hp_nl⟩ := hbas_mem_B p hp
              have hp_ds_nl : p ∉ (directSumMatroid M).cl ∅ :=
                (directSumMatroid M).not_mem_cl_empty_of_isIndep hbas.2.1 hp
              refine eq_of_nonneg_of_le_iff_pos ((directSumMatroid M).ptHeight_nonneg _ _)
                ((M p.1).ptHeight_nonneg _ _) (fun τ hτ => ?_)
              rw [← (directSumMatroid M).mem_levelFlat_iff_le_ptHeight (stackPts H) hp_ds_nl hτ,
                  ← (M p.1).mem_levelFlat_iff_le_ptHeight (gjsCompPts elem S p.1) (hnl i p.1) hτ]
              change p.2 ∈ compSlice (levelFlat (directSumMatroid M) (stackPts H) τ) p.1 ↔ _
              rw [ih.2 p.1 τ hτ]
              exact mem_flat_iff_of_mem_cl_singleton (M p.1) (hnl i p.1) hp_nl hp_cl
                ((M p.1).isFlat_cl _)
            -- Now prove componentwise levelFlat equality at i.succ!
            intro j τ hτ
            have hr_pts_char : ∀ (q : (Fin k × E) × ℝ), q ∈ recordPts r →
                q.1.2 ∈ (M q.1.1).cl {elem i} ∧ q.1.2 ∉ (M q.1.1).cl ∅ ∧
                q.2 = a q.1.1 + (w i - c) := by
              intro q hq
              obtain ⟨idx, hidx, rfl⟩ := (mem_recordPts_iff hlen_l q).mp hq
              have hmem_bas : r.basis[idx] ∈ basSet :=
                (@List.mem_toFinset _ (Classical.decEq _) r.basis _).mpr (List.getElem_mem hidx)
              have ⟨hcl, hnl2⟩ := hbas_mem_B _ hmem_bas
              refine ⟨hcl, hnl2, ?_⟩
              rw [record_labels_getD_eq (directSumMatroid M) hr_step hidx,
                  hpt_ht _ hmem_bas, hr_gain]
            have hr_slice_cl :
                (M j).cl (compSlice (levelPts (recordPts r) τ) j) =
                (M j).cl (levelPts [(elem i, a j + (w i - c))] τ) := by
              by_cases hle : τ ≤ a j + (w i - c)
              · have hrhs : levelPts [(elem i, a j + (w i - c))] τ = {elem i} := by
                  ext z; simp [levelPts, hle, eq_comm]
                rw [hrhs]
                obtain ⟨x₀, hx₀_mem⟩ := hfst_surj j
                obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hx₀_mem
                have hq_mem : (r.basis[idx], r.labels.getD idx 0) ∈ recordPts r :=
                  (mem_recordPts_iff hlen_l _).mpr ⟨idx, hidx, rfl⟩
                have ⟨hcl0, hnl0, hlbl0⟩ := hr_pts_char _ hq_mem
                rw [hget] at hcl0 hnl0 hlbl0
                have hx₀_in : x₀ ∈ compSlice (levelPts (recordPts r) τ) j := by
                  refine ⟨(r.basis[idx], r.labels.getD idx 0), hq_mem, ?_, hget⟩
                  dsimp only at hlbl0 ⊢; linarith
                have hsub1 : ({x₀} : Set E) ⊆ compSlice (levelPts (recordPts r) τ) j :=
                  Set.singleton_subset_iff.mpr hx₀_in
                have hsub2 : compSlice (levelPts (recordPts r) τ) j ⊆ (M j).cl {elem i} := by
                  rintro z ⟨q, hq, _, hq1⟩
                  have hqchar := hr_pts_char q hq
                  have h1 : q.1.1 = j := congrArg Prod.fst hq1
                  have h2 : q.1.2 = z := congrArg Prod.snd hq1
                  rw [← h2, ← h1]; exact hqchar.1
                apply Set.Subset.antisymm
                · calc (M j).cl (compSlice (levelPts (recordPts r) τ) j)
                      ⊆ (M j).cl ((M j).cl {elem i}) := (M j).cl_mono hsub2
                    _ = (M j).cl {elem i} := (M j).cl_idem _
                · rw [← cl_singleton_eq_of_mem_cl_singleton (M j) (hnl i j) hnl0 hcl0]
                  exact (M j).cl_mono hsub1
              · have hlhs : compSlice (levelPts (recordPts r) τ) j = ∅ := by
                  ext z
                  simp only [compSlice, Set.mem_ofPred_eq, levelPts, Set.mem_empty_iff_false,
                    iff_false]
                  rintro ⟨q, hq, hτq, hq1⟩
                  have hqchar := hr_pts_char q hq
                  have h1 : q.1.1 = j := congrArg Prod.fst hq1
                  rw [h1] at hqchar
                  linarith [hqchar.2.2]
                have hrhs : levelPts [(elem i, a j + (w i - c))] τ = ∅ := by
                  ext z; simp [levelPts, hle]
                rw [hlhs, hrhs]
            have hpts_app : levelPts (stackPts (H ++ [r])) τ =
                levelPts (stackPts H) τ ∪ levelPts (recordPts r) τ := by
              rw [stackPts_append, stackPts_singleton, levelPts_append]
            have hpts_S' : levelPts (gjsCompPts elem (S ++ [(i, fun j' => a j' + (w i - c))]) j) τ =
                levelPts (gjsCompPts elem S j) τ ∪ levelPts [(elem i, a j + (w i - c))] τ := by
              unfold gjsCompPts
              rw [List.map_append, List.map_cons, List.map_nil, levelPts_append]
            change compSlice (levelFlat (directSumMatroid M) (stackPts (H ++ [r])) τ) j =
              levelFlat (M j) (gjsCompPts elem (S ++ [(i, fun j' => a j' + (w i - c))]) j) τ
            ext z
            rw [compSlice, Set.mem_ofPred_eq, levelFlat, levelFlat, hpts_app, hpts_S', directSum_cl_iff]
            have hu_slice : compSlice (levelPts (stackPts H) τ ∪ levelPts (recordPts r) τ) j =
                compSlice (levelPts (stackPts H) τ) j ∪ compSlice (levelPts (recordPts r) τ) j := by
              ext y; simp [compSlice]
            rw [hu_slice, ← (M j).cl_union_cl_left, ← (M j).cl_union_cl_right]
            have hleft : (M j).cl (compSlice (levelPts (stackPts H) τ) j) =
                (M j).cl (levelPts (gjsCompPts elem S j) τ) := by
              have hcl_slice : compSlice (levelFlat (directSumMatroid M) (stackPts H) τ) j =
                  (M j).cl (compSlice (levelPts (stackPts H) τ) j) := by
                ext y; simp [compSlice, levelFlat, directSum_cl_iff]
              rw [← hcl_slice, ih.2 j τ hτ]; rfl
            rw [hleft, hr_slice_cl, (M j).cl_union_cl_left, (M j).cl_union_cl_right]
        · have hpass' : ¬ (w i > α * flatPrice (directSumMatroid M) (stackPts H) (B i)) := by
            rwa [hprice_eq]
          have hS'_eq : gjsAlg2Step M elem w α S i = S := by
            change @ite _ (w i > α * c) (Classical.propDecidable _)
              (S ++ [(i, fun j => a j + (w i - c))]) S = S
            split_ifs; rfl
          rw [hS_succ, hS'_eq, (hrun.2 i).2 hpass']
          exact ih
    refine ⟨hprefix, fun i => hstep_price (stackPts (hist i.castSucc)) _ i (hprefix i.castSucc).2⟩
  refine ⟨hpart1, ?_⟩
  -- Part 2: Conjecture 23 bound directly on the generalized GJS Algorithm 2 stack at α = 1!
  obtain ⟨hist, hrun, hind, hbound⟩ := kMatroidIntersection_conjecture23 hk M elem w hnl
  have hids_last : (hist (Fin.last n)).map SavedRecord.id =
      (gjsAlg2Prefix M elem w 1 n (le_refl n)).map Prod.fst :=
    ((hpart1 1 hist hrun).1 (Fin.last n)).1
  have hH := isValidHistory_of_unprunedRun (directSumMatroid M) hrun (Fin.last n)
  have hTsub := (reverseScan_guarantees (directSumMatroid M) hH (List.Sublist.refl _)).1
  refine ⟨hist, hrun, hids_last, ?_, hind, fun x hx0 hloc => ?_⟩
  · intro i hi
    rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _] at hi ⊢
    rw [← hids_last]
    exact (hTsub.map SavedRecord.id).subset hi
  · exact hbound x ((kMatroidIntersection_isFractionalPacking_iff M elem hnl x).mpr ⟨hx0, hloc⟩)

end DirectSumLemmas

/-! ### Linear Subspace Matroid over Any Field `K` -/

lemma linearSubspaceMatroid_rank_empty (K : Type*) [Field K] (r : ℕ) :
    Module.finrank K (Submodule.span K (∅ : Set (Fin r → K))) = 0 := by
  rw [Submodule.span_empty, finrank_bot]

lemma linearSubspaceMatroid_rank_mono (K : Type*) [Field K] (r : ℕ) :
    ∀ ⦃X Y : Set (Fin r → K)⦄, X ⊆ Y →
      Module.finrank K (Submodule.span K X) ≤ Module.finrank K (Submodule.span K Y) :=
  fun _ _ hXY => Submodule.finrank_mono (Submodule.span_mono hXY)

lemma linearSubspaceMatroid_rank_submod (K : Type*) [Field K] (r : ℕ) :
    ∀ X Y : Set (Fin r → K),
      Module.finrank K (Submodule.span K (X ∪ Y)) + Module.finrank K (Submodule.span K (X ∩ Y)) ≤
      Module.finrank K (Submodule.span K X) + Module.finrank K (Submodule.span K Y) := by
  intro X Y; rw [Submodule.span_union]
  exact Nat.le_trans (Nat.add_le_add_left (Submodule.finrank_mono
    (le_inf (Submodule.span_mono Set.inter_subset_left) (Submodule.span_mono Set.inter_subset_right))) _)
    (Submodule.finrank_sup_add_finrank_inf_eq _ _).le

lemma linearSubspaceMatroid_rank_card_le (K : Type*) [Field K] (r : ℕ) :
    ∀ s : Finset (Fin r → K), Module.finrank K (Submodule.span K (s : Set (Fin r → K))) ≤ s.card := by
  intro s; have h := finrank_span_le_card (R := K) (s : Set (Fin r → K))
  have hs : (s : Set (Fin r → K)).toFinset = s := Finset.ext (fun _ => Set.mem_toFinset)
  rw [hs] at h; exact h

lemma linearSubspaceMatroid_rank_finite_witness (K : Type*) [Field K] (r : ℕ) :
    ∀ X : Set (Fin r → K), ∃ t : Finset (Fin r → K), (t : Set (Fin r → K)) ⊆ X ∧
      Module.finrank K (Submodule.span K (t : Set (Fin r → K))) =
        Module.finrank K (Submodule.span K X) := by
  intro X; classical
  suffices ∀ (d : ℕ) (s : Finset (Fin r → K)), (s : Set (Fin r → K)) ⊆ X →
      Module.finrank K (Submodule.span K X) - Module.finrank K (Submodule.span K (s : Set (Fin r → K))) = d →
      ∃ t : Finset (Fin r → K), (t : Set (Fin r → K)) ⊆ X ∧
        Module.finrank K (Submodule.span K (t : Set (Fin r → K))) = Module.finrank K (Submodule.span K X) by
    refine this (Module.finrank K (Submodule.span K X)) ∅ (by rw [Finset.coe_empty]; exact Set.empty_subset X) ?_
    rw [Finset.coe_empty, Submodule.span_empty, finrank_bot K (Fin r → K), Nat.sub_zero]
  intro d; induction d with
  | zero => intro s hs hd; exact ⟨s, hs, Nat.le_antisymm (Submodule.finrank_mono (R := K) (Submodule.span_mono (R := K) hs)) (Nat.sub_eq_zero_iff_le.mp hd)⟩
  | succ d ih =>
    intro s hs hd
    have hlt : Module.finrank K (Submodule.span K (s : Set (Fin r → K))) < Module.finrank K (Submodule.span K X) :=
      Nat.lt_of_le_of_ne (Submodule.finrank_mono (R := K) (Submodule.span_mono (R := K) hs)) (fun heq => Nat.succ_ne_zero d (hd.symm.trans (heq ▸ Nat.sub_self _)))
    have hex : ∃ v ∈ X, v ∉ Submodule.span K (s : Set (Fin r → K)) := by
      apply Classical.byContradiction; intro hno
      exact Nat.not_lt_of_ge (Submodule.finrank_mono (R := K) (Submodule.span_le.mpr (fun v hvX => Classical.byContradiction (fun hvn => hno ⟨v, hvX, hvn⟩)))) hlt
    rcases hex with ⟨v, hvX, hvn⟩
    have hsub' : ((insert v s : Finset (Fin r → K)) : Set (Fin r → K)) ⊆ X := by rw [Finset.coe_insert]; exact Set.insert_subset hvX hs
    have hstrict : Submodule.span K (s : Set (Fin r → K)) < Submodule.span K ((insert v s : Finset (Fin r → K)) : Set (Fin r → K)) :=
      lt_of_le_of_ne (Submodule.span_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _))
        (fun heq => hvn (heq ▸ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self v s))))
    have hle_succ : Module.finrank K (Submodule.span K ((insert v s : Finset (Fin r → K)) : Set (Fin r → K))) ≤
        Module.finrank K (Submodule.span K (s : Set (Fin r → K))) + 1 := by
      rw [Finset.coe_insert, Set.insert_eq, Submodule.span_union]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K ({v} : Set (Fin r → K))) (Submodule.span K (s : Set (Fin r → K)))
      have hv1 : Module.finrank K (Submodule.span K ({v} : Set (Fin r → K))) ≤ 1 := by
        have h := finrank_span_le_card (R := K) ({v} : Set (Fin r → K)); rw [Set.toFinset_singleton, Finset.card_singleton] at h; exact h
      exact Nat.le_trans (Nat.le_add_right _ _) ((hsup.le.trans (Nat.add_le_add_right hv1 _)).trans (Nat.add_comm 1 _).le)
    have heq_rk : Module.finrank K (Submodule.span K ((insert v s : Finset (Fin r → K)) : Set (Fin r → K))) =
        Module.finrank K (Submodule.span K (s : Set (Fin r → K))) + 1 :=
      Nat.le_antisymm hle_succ (Submodule.finrank_lt_finrank_of_lt hstrict)
    exact ih (insert v s) hsub' (by rw [heq_rk, ← Nat.sub_sub, hd, Nat.succ_sub_one])

/-- Linear matroid on all vectors of `Fin r → K` over any field `K`, with rank equal to
    the vector-space dimension `Module.finrank K (Submodule.span K X)`. -/
noncomputable def linearSubspaceMatroid (K : Type*) [Field K] (r : ℕ) :
    FiniteRankMatroid (Fin r → K) :=
  ⟨fun X => Module.finrank K (Submodule.span K X),
   linearSubspaceMatroid_rank_empty K r, linearSubspaceMatroid_rank_mono K r,
   linearSubspaceMatroid_rank_submod K r, linearSubspaceMatroid_rank_card_le K r,
   linearSubspaceMatroid_rank_finite_witness K r⟩

section LinearMatroidLemmas

lemma linearSubspaceMatroid_cl_eq_span (K : Type*) [Field K] (r : ℕ) (X : Set (Fin r → K)) :
    (linearSubspaceMatroid K r).cl X = (Submodule.span K X : Set (Fin r → K)) := by
  ext v
  show Module.finrank K (Submodule.span K (insert v X)) = Module.finrank K (Submodule.span K X) ↔
    v ∈ Submodule.span K X
  constructor
  · intro hEq
    by_contra hnot
    have hlt : Submodule.span K X < Submodule.span K (insert v X) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert v X)) ?_
      intro heq
      apply hnot
      rw [heq]
      exact Submodule.subset_span (Set.mem_insert v X)
    have hfl := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  · intro hv
    have heq : Submodule.span K (insert v X) = Submodule.span K X :=
      Submodule.span_insert_eq_span hv
    rw [heq]

/-- Every linear subspace `W : Submodule K (Fin r → K)` is a modular flat of
    `linearSubspaceMatroid K r`. -/
theorem linearSubspaceMatroid_submodule_isModularFlat (K : Type*) [Field K] (r : ℕ)
    (W : Submodule K (Fin r → K)) :
    (linearSubspaceMatroid K r).IsModularFlat (W : Set (Fin r → K)) := by
  have hflat : (linearSubspaceMatroid K r).IsFlat (W : Set (Fin r → K)) := by
    unfold FiniteRankMatroid.IsFlat
    rw [linearSubspaceMatroid_cl_eq_span, Submodule.span_eq]
  refine ⟨hflat, fun F hF => ?_⟩
  have hF_span : (Submodule.span K F : Set (Fin r → K)) = F := by
    rw [← linearSubspaceMatroid_cl_eq_span, hF]
  have hW_span : Submodule.span K (W : Set (Fin r → K)) = W := Submodule.span_eq W
  have hU_span : Submodule.span K ((W : Set (Fin r → K)) ∪ F) = W ⊔ Submodule.span K F := by
    rw [Submodule.span_union, hW_span]
  have hI_span : Submodule.span K ((W : Set (Fin r → K)) ∩ F) = W ⊓ Submodule.span K F := by
    have hset : (W : Set (Fin r → K)) ∩ F = ((W ⊓ Submodule.span K F : Submodule K (Fin r → K)) : Set (Fin r → K)) := by
      ext v
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_inf]
      constructor
      · rintro ⟨hvW, hvF⟩
        exact ⟨hvW, by rw [← hF_span] at hvF; exact hvF⟩
      · rintro ⟨hvW, hvF⟩
        exact ⟨hvW, by rw [← hF_span]; exact hvF⟩
    rw [hset, Submodule.span_eq]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K F)
  unfold FiniteRankMatroid.rankDrop
  change Module.finrank K (Submodule.span K (W : Set (Fin r → K))) +
    Module.finrank K (Submodule.span K F) -
    Module.finrank K (Submodule.span K ((W : Set (Fin r → K)) ∪ F)) =
    Module.finrank K (Submodule.span K ((W : Set (Fin r → K)) ∩ F))
  rw [hW_span, hU_span, hI_span]
  omega

/-- Coordinate subspace `coordSubspace K r S := span {e_i | i ∈ S}`. -/
noncomputable def coordSubspace (K : Type*) [Field K] (r : ℕ) (S : Finset (Fin r)) :
    Submodule K (Fin r → K) :=
  let _ := Classical.decEq (Fin r → K)
  Submodule.span K ((S.image (fun idx => Pi.single idx (1 : K)) : Finset (Fin r → K)) : Set (Fin r → K))

/-- Coordinate subspace `coordSubspace K r S` has rank equal to `S.card`. -/
lemma linearSubspaceMatroid_rank_coordSet (K : Type*) [Field K] (r : ℕ) (S : Finset (Fin r)) :
    (linearSubspaceMatroid K r).rank (coordSubspace K r S : Set (Fin r → K)) = S.card := by
  let _ := Classical.decEq (Fin r → K)
  let e : Fin r → (Fin r → K) := fun idx => Pi.single idx (1 : K)
  have hli : LinearIndependent K (fun i : S => e i.1) := by
    have hstd := (Pi.basisFun K (Fin r)).linearIndependent
    have heq : (fun i : S => e i.1) = (fun idx : Fin r => Pi.basisFun K (Fin r) idx) ∘ Subtype.val := by
      funext i; simp [e, Pi.basisFun_apply]
    rw [heq]
    exact hstd.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun i : S => e i.1) = ((S.image e : Finset (Fin r → K)) : Set (Fin r → K)) := by
    ext v
    simp only [Set.mem_range, Subtype.exists, Finset.mem_coe, Finset.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  change Module.finrank K (Submodule.span K (coordSubspace K r S : Set (Fin r → K))) = S.card
  rw [Submodule.span_eq]
  unfold coordSubspace
  change Module.finrank K (Submodule.span K ((S.image e : Finset (Fin r → K)) : Set (Fin r → K))) = S.card
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- Membership characterization in the coordinate subspace `coordSubspace K r S`:
    a vector `v : Fin r → K` lies in `coordSubspace K r S` iff `∀ idx ∉ S, v idx = 0`. -/
lemma mem_span_coordSet_iff (K : Type*) [Field K] (r : ℕ) (S : Finset (Fin r)) (v : Fin r → K) :
    v ∈ coordSubspace K r S ↔ ∀ idx : Fin r, idx ∉ S → v idx = 0 := by
  let _ := Classical.decEq (Fin r → K)
  let e : Fin r → (Fin r → K) := fun idx => Pi.single idx (1 : K)
  unfold coordSubspace
  change v ∈ Submodule.span K ((S.image e : Finset (Fin r → K)) : Set (Fin r → K)) ↔ _
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro u hu idx hidx
      rw [Finset.mem_coe, Finset.mem_image] at hu
      obtain ⟨j, hjS, rfl⟩ := hu
      have hne : idx ≠ j := fun h => hidx (h ▸ hjS)
      simp [e, Pi.single_eq_of_ne hne]
    · intro idx _; rfl
    · intro x y _ _ hx hy idx hidx
      simp [hx idx hidx, hy idx hidx]
    · intro c x _ hx idx hidx
      simp [hx idx hidx]
  · intro hzero
    have hv_sum : v = ∑ idx ∈ S, v idx • e idx := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j (fun b _ hne => by simp [Pi.single_eq_of_ne (Ne.symm hne)])
          (fun h => (h hj).elim)]
        simp
      · rw [hzero j hj]
        symm
        refine Finset.sum_eq_zero (fun b hb => ?_)
        have hne : j ≠ b := fun h => hj (h ▸ hb)
        simp [Pi.single_eq_of_ne hne]
    rw [hv_sum]
    refine Submodule.sum_mem _ (fun idx hidx => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hidx)))

lemma coordSubspace_inter (K : Type*) [Field K] (r : ℕ) (S₁ S₂ : Finset (Fin r)) :
    ((coordSubspace K r S₁ : Set (Fin r → K)) ∩ (coordSubspace K r S₂ : Set (Fin r → K))) =
    (coordSubspace K r (S₁ ∩ S₂) : Set (Fin r → K)) := by
  ext v
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_span_coordSet_iff, Finset.mem_inter]
  constructor
  · rintro ⟨h1, h2⟩ idx hnot
    by_cases h1m : idx ∈ S₁
    · exact h2 idx (fun h2m => hnot ⟨h1m, h2m⟩)
    · exact h1 idx h1m
  · intro hall
    exact ⟨fun idx h => hall idx (fun hm => h hm.1), fun idx h => hall idx (fun hm => h hm.2)⟩

lemma coordSubspace_rank (K : Type*) [Field K] (r : ℕ) (S : Finset (Fin r)) :
    (linearSubspaceMatroid K r).rank (coordSubspace K r S : Set (Fin r → K)) = S.card :=
  linearSubspaceMatroid_rank_coordSet K r S

/-- Linear subspace spanned by a finite list of column vectors in `Fin r → K`. -/
def groupSpan {K : Type*} [Field K] {r : ℕ} (P : List (Fin r → K)) : Set (Fin r → K) :=
  (Submodule.span K {v : Fin r → K | v ∈ P} : Set (Fin r → K))

/-- Conventional grouped-column linear independence for a subset `I` of groups `P`:
    the indexed family of all original column vectors across groups `i ∈ I` (preserving
    within-group and cross-group multiplicity) is linearly independent over `K`. -/
def AreGroupedColsIndep {K : Type*} [Field K] {r n : ℕ}
    (P : Fin n → List (Fin r → K)) (I : Finset (Fin n)) : Prop :=
  LinearIndependent K (fun p : (Σ i : I, Fin (P i.1).length) => (P p.1.1).get p.2)

lemma linearIndependent_of_finrank_span_eq_card {K : Type*} [Field K] {r : ℕ}
    {ι : Type*} [Fintype ι] (f : ι → (Fin r → K))
    (hcard : Module.finrank K (Submodule.span K (Set.range f)) = Fintype.card ι) :
    LinearIndependent K f := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i₀ hi₀
  by_contra hg0
  have hfi0_mem : f i₀ ∈ Submodule.span K
      (((Finset.univ.erase i₀).image f : Finset (Fin r → K)) : Set (Fin r → K)) := by
    have hsplit : g i₀ • f i₀ + ∑ i ∈ s.erase i₀, g i • f i = 0 := by
      rw [Finset.add_sum_erase s (fun i => g i • f i) hi₀]; exact hsum
    have hfi0_eq : f i₀ = ∑ i ∈ s.erase i₀, (-(g i₀)⁻¹ * g i) • f i := by
      have h1 : g i₀ • f i₀ = -(∑ i ∈ s.erase i₀, g i • f i) := eq_neg_of_add_eq_zero_left hsplit
      have h2 : f i₀ = (g i₀)⁻¹ • (-(∑ i ∈ s.erase i₀, g i • f i)) := by
        rw [← h1, inv_smul_smul₀ hg0]
      rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul, neg_mul, neg_smul]
    rw [hfi0_eq]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩))))
  have hspan_le : Submodule.span K (Set.range f) ≤
      Submodule.span K (((Finset.univ.erase i₀).image f : Finset (Fin r → K)) : Set (Fin r → K)) := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨i, rfl⟩
    by_cases hii : i = i₀
    · subst hii; exact hfi0_mem
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hii, Finset.mem_univ i⟩)))
  have hle1 : Module.finrank K (Submodule.span K (Set.range f)) ≤
      ((Finset.univ.erase i₀).image f).card := by
    calc Module.finrank K (Submodule.span K (Set.range f))
        ≤ Module.finrank K (Submodule.span K
            (((Finset.univ.erase i₀).image f : Finset (Fin r → K)) : Set (Fin r → K))) :=
          Submodule.finrank_mono hspan_le
      _ ≤ ((Finset.univ.erase i₀).image f).card :=
          linearSubspaceMatroid_rank_card_le K r ((Finset.univ.erase i₀).image f)
  have hle2 : ((Finset.univ.erase i₀).image f).card ≤ (Finset.univ.erase i₀).card :=
    Finset.card_image_le
  have hcard_er : (Finset.univ.erase i₀).card + 1 = Fintype.card ι := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    omega
  omega

/-- **Linear Matroid Parity Grouped-Column Correspondence & Streaming Guarantees:**
    Over any field `K` and ambient dimension `r`, for any stream of internally independent nonempty
    column groups `P : Fin n → List (Fin r → K)` of size `1 ≤ (P i).length ≤ k` with weights
    `w : Fin n → ℝ`:
    1. For EVERY subset `I : Finset (Fin n)`, packing the spanned subspaces `groupSpan (P i)` in
       `linearSubspaceMatroid K r`, satisfying `finrank (span (⋃ i ∈ I, P i)) = ∑ i ∈ I, |P i|`,
       and conventional grouped-column linear independence `AreGroupedColsIndep P I` are pairwise
       equivalent.
    2. Unpruned at `α = 1`, there exists a valid run whose reverse-scan output `Tids` is
       grouped-column independent and within factor `k` of every fractional flat packing `x` and
       every grouped-column independent set `O`.
    3. For every `ε > 0`, with `α = 1 + ε / (2k)` and `L ≥ log(2(k + ε)/ε) / log α` (`1 ≤ L`),
       there exists a pruned run storing at most `r * L` live records (`≤ r * L + 1` on arrival)
       whose reverse-scan output `Tids` is grouped-column independent and within factor `k + ε` of
       every fractional flat packing `x` and every grouped-column independent set `O`. -/
theorem linearMatroidParity_grouped_columns_streaming (K : Type*) [Field K] {r n k : ℕ}
    (hk : 1 ≤ k) (P : Fin n → List (Fin r → K)) (w : Fin n → ℝ)
    (hgi : ∀ i : Fin n, LinearIndependent K (fun j : Fin (P i).length => (P i).get j))
    (hlen : ∀ i : Fin n, 1 ≤ (P i).length ∧ (P i).length ≤ k) :
    let M := linearSubspaceMatroid K r
    let B : Fin n → Set (Fin r → K) := fun i => groupSpan (P i)
    (∀ I : Finset (Fin n),
      (IsPacking M B I ↔
        Module.finrank K (Submodule.span K (⋃ i ∈ I, {v : Fin r → K | v ∈ P i})) =
          ∑ i ∈ I, (P i).length) ∧
      (Module.finrank K (Submodule.span K (⋃ i ∈ I, {v : Fin r → K | v ∈ P i})) =
          ∑ i ∈ I, (P i).length ↔
        AreGroupedColsIndep P I)) ∧
    (∃ hist : Fin (n + 1) → List (SavedRecord (Fin r → K) (Fin n)),
      IsUnprunedRun M B w 1 hist ∧
      let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n))
        ((reverseScan M (hist (Fin.last n))).map SavedRecord.id)
      AreGroupedColsIndep P Tids ∧
      (∀ x : Fin n → ℝ, IsFractionalPacking M B x →
        ∑ i : Fin n, w i * x i ≤ (k : ℝ) * ∑ i ∈ Tids, w i) ∧
      (∀ O : Finset (Fin n), AreGroupedColsIndep P O →
        ∑ i ∈ O, w i ≤ (k : ℝ) * ∑ i ∈ Tids, w i)) ∧
    (∀ ε : ℝ, 0 < ε →
      let α : ℝ := 1 + ε / (2 * (k : ℝ))
      ∀ L : ℕ, 1 ≤ L →
        Real.log (2 * ((k : ℝ) + ε) / ε) / Real.log α ≤ (L : ℝ) →
        ∃ (hist : Fin (n + 1) → List (SavedRecord (Fin r → K) (Fin n)))
          (chains : Fin (n + 1) → List (Chain (Fin r → K) (Fin n))),
          IsPrunedRun M B w α L hist chains ∧
          (∀ t : Fin (n + 1),
            (liveRecordIds L (chains t)).card ≤ r * L ∧
            ∀ incoming : Fin n, (insert incoming (liveRecordIds L (chains t))).card ≤ r * L + 1) ∧
          let R := liveRecords L (chains (Fin.last n)) (hist (Fin.last n))
          let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n))
            ((reverseScan M R).map SavedRecord.id)
          AreGroupedColsIndep P Tids ∧
          (∀ x : Fin n → ℝ, IsFractionalPacking M B x →
            ∑ i : Fin n, w i * x i ≤ ((k : ℝ) + ε) * ∑ i ∈ Tids, w i) ∧
          (∀ O : Finset (Fin n), AreGroupedColsIndep P O →
            ∑ i ∈ O, w i ≤ ((k : ℝ) + ε) * ∑ i ∈ Tids, w i)) := by
  classical
  dsimp only
  have hMrank_eq : ∀ X : Set (Fin r → K),
      (linearSubspaceMatroid K r).rank X = Module.finrank K (Submodule.span K X) := fun _ => rfl
  set M := linearSubspaceMatroid K r
  set B : Fin n → Set (Fin r → K) := fun i => groupSpan (P i)
  have hmod : ∀ i : Fin n, M.IsModularFlat (B i) := fun i =>
    linearSubspaceMatroid_submodule_isModularFlat K r (Submodule.span K {v : Fin r → K | v ∈ P i})
  have hrk_eq : ∀ i : Fin n, M.rank (B i) = (P i).length := by
    intro i
    have hspan : Submodule.span K (B i) = Submodule.span K {v : Fin r → K | v ∈ P i} :=
      Submodule.span_eq (Submodule.span K {v : Fin r → K | v ∈ P i})
    rw [hMrank_eq, hspan]
    have hrange : Set.range (fun j : Fin (P i).length => (P i).get j) = {v : Fin r → K | v ∈ P i} := by
      ext v
      simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_get]
    rw [← hrange, finrank_span_eq_card (hgi i), Fintype.card_fin]
  have hrk_bounds : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k := fun i => by
    rw [hrk_eq i]; exact hlen i
  -- Part 1: Three-way equivalence for every subset I!
  have hequiv : ∀ I : Finset (Fin n),
      (IsPacking M B I ↔
        Module.finrank K (Submodule.span K (⋃ i ∈ I, {v : Fin r → K | v ∈ P i})) =
          ∑ i ∈ I, (P i).length) ∧
      (Module.finrank K (Submodule.span K (⋃ i ∈ I, {v : Fin r → K | v ∈ P i})) =
          ∑ i ∈ I, (P i).length ↔
        AreGroupedColsIndep P I) := by
    intro I
    have hspan_eq : Submodule.span K (⋃ i ∈ I, B i) =
        Submodule.span K (⋃ i ∈ I, {v : Fin r → K | v ∈ P i}) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro v hv
        simp only [Set.mem_iUnion] at hv
        obtain ⟨i, hiI, hvBi⟩ := hv
        refine Submodule.span_mono (fun u hu => ?_) hvBi
        simp only [Set.mem_iUnion]
        exact ⟨i, hiI, hu⟩
      · refine Submodule.span_mono ?_
        rintro v hv
        simp only [Set.mem_iUnion] at hv ⊢
        obtain ⟨i, hiI, hvP⟩ := hv
        exact ⟨i, hiI, Submodule.subset_span hvP⟩
    have hsum_eq : ∑ i ∈ I, M.rank (B i) = ∑ i ∈ I, (P i).length :=
      Finset.sum_congr rfl (fun i _ => hrk_eq i)
    let f : (Σ i : I, Fin (P i.1).length) → (Fin r → K) := fun p => (P p.1.1).get p.2
    have hrange_f : Set.range f = ⋃ i ∈ I, {v : Fin r → K | v ∈ P i} := by
      ext v
      simp only [f, Set.mem_range, Set.mem_iUnion, Set.mem_ofPred_eq, List.mem_iff_get,
        Sigma.exists, Subtype.exists]
    have hcard_f : Fintype.card (Σ i : I, Fin (P i.1).length) = ∑ i ∈ I, (P i).length := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact Finset.sum_attach I (fun i => (P i).length)
    constructor
    · unfold IsPacking
      rw [hMrank_eq, hspan_eq, hsum_eq]
    · constructor
      · intro hfin
        rw [← hrange_f, ← hcard_f] at hfin
        exact linearIndependent_of_finrank_span_eq_card f hfin
      · intro hli
        rw [← hrange_f, ← hcard_f]
        exact finrank_span_eq_card hli
  -- Helper: converting fractional bound to integral bound over AreGroupedColsIndep sets O.
  have hfrac_to_indep : ∀ (c : ℝ) (Tids : Finset (Fin n)),
      (∀ x : Fin n → ℝ, IsFractionalPacking M B x →
        ∑ i : Fin n, w i * x i ≤ c * ∑ i ∈ Tids, w i) →
      ∀ O : Finset (Fin n), AreGroupedColsIndep P O →
        ∑ i ∈ O, w i ≤ c * ∑ i ∈ Tids, w i := by
    intro c Tids hfrac O hO
    have hpackO : IsPacking M B O := (hequiv O).1.mpr ((hequiv O).2.mpr hO)
    have hfp := M.packing_indicator_isFractionalPacking B hpackO
    have h1 := hfrac _ hfp
    have hsumO : (∑ i : Fin n, w i * (if i ∈ O then (1 : ℝ) else 0)) = ∑ i ∈ O, w i := by
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun i : Fin n => i ∈ O) = O := by ext i; simp
      rw [hf]
    rwa [hsumO] at h1
  -- Part 2: Unpruned α = 1 streaming guarantee.
  have hunpruned :
      ∃ hist : Fin (n + 1) → List (SavedRecord (Fin r → K) (Fin n)),
        IsUnprunedRun M B w 1 hist ∧
        let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n))
          ((reverseScan M (hist (Fin.last n))).map SavedRecord.id)
        AreGroupedColsIndep P Tids ∧
        (∀ x : Fin n → ℝ, IsFractionalPacking M B x →
          ∑ i : Fin n, w i * x i ≤ (k : ℝ) * ∑ i ∈ Tids, w i) ∧
        (∀ O : Finset (Fin n), AreGroupedColsIndep P O →
          ∑ i ∈ O, w i ≤ (k : ℝ) * ∑ i ∈ Tids, w i) := by
    obtain ⟨hist, hrun, hpack, hbound⟩ := conjecture23_fractional_bound M B w hmod hrk_bounds
    exact ⟨hist, hrun, (hequiv _).2.mp ((hequiv _).1.mp hpack), hbound,
      hfrac_to_indep (k : ℝ) _ hbound⟩
  -- Part 3: Bounded-memory pruned (k + ε) streaming guarantee.
  have hpruned :
      ∀ ε : ℝ, 0 < ε →
        let α : ℝ := 1 + ε / (2 * (k : ℝ))
        ∀ L : ℕ, 1 ≤ L →
          Real.log (2 * ((k : ℝ) + ε) / ε) / Real.log α ≤ (L : ℝ) →
          ∃ (hist : Fin (n + 1) → List (SavedRecord (Fin r → K) (Fin n)))
            (chains : Fin (n + 1) → List (Chain (Fin r → K) (Fin n))),
            IsPrunedRun M B w α L hist chains ∧
            (∀ t : Fin (n + 1),
              (liveRecordIds L (chains t)).card ≤ r * L ∧
              ∀ incoming : Fin n, (insert incoming (liveRecordIds L (chains t))).card ≤ r * L + 1) ∧
            let R := liveRecords L (chains (Fin.last n)) (hist (Fin.last n))
            let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n))
              ((reverseScan M R).map SavedRecord.id)
            AreGroupedColsIndep P Tids ∧
            (∀ x : Fin n → ℝ, IsFractionalPacking M B x →
              ∑ i : Fin n, w i * x i ≤ ((k : ℝ) + ε) * ∑ i ∈ Tids, w i) ∧
            (∀ O : Finset (Fin n), AreGroupedColsIndep P O →
              ∑ i ∈ O, w i ≤ ((k : ℝ) + ε) * ∑ i ∈ Tids, w i) := by
    intro ε hε
    dsimp only
    set α : ℝ := 1 + ε / (2 * (k : ℝ))
    intro L hL hLlog
    obtain ⟨hα_gt1, hparam⟩ := epsilon_approximation_parameters k hk ε hε
    have hfactor_le : α * (k : ℝ) / (1 - (α ^ L)⁻¹) ≤ (k : ℝ) + ε := hparam L hL hLlog
    obtain ⟨hist, chains, hrun⟩ := exists_prunedRun M B w α hα_gt1 L hL hmod
    obtain ⟨hstore, hpack, _, hbound⟩ :=
      pruned_fractional_approximation M hL α hα_gt1 B w hrk_bounds hist chains hrun
    have hMrank : M.rank Set.univ = r := by
      rw [hMrank_eq, Submodule.span_univ, finrank_top K (Fin r → K), Module.finrank_pi_fintype]
      simp
    have hstore' : ∀ t : Fin (n + 1),
        (liveRecordIds L (chains t)).card ≤ r * L ∧
        ∀ incoming : Fin n, (insert incoming (liveRecordIds L (chains t))).card ≤ r * L + 1 := by
      intro t
      have ht := hstore t
      rw [hMrank] at ht
      exact ⟨ht.2.1, ht.2.2⟩
    set R := liveRecords L (chains (Fin.last n)) (hist (Fin.last n))
    set Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n))
      ((reverseScan M R).map SavedRecord.id)
    have h0_fp : IsFractionalPacking M B (fun _ => 0) :=
      ⟨fun _ => le_refl 0, fun F _ => by simp⟩
    have h0_bound := (hbound (fun _ => 0) h0_fp).2
    have hdenom_pos : 0 < 1 - (α ^ L)⁻¹ := by
      have h1 : (1 : ℝ) < α ^ L := one_lt_pow₀ hα_gt1 (by omega)
      have h2 : (α ^ L)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    have hfac_pos : 0 < α * (k : ℝ) / (1 - (α ^ L)⁻¹) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      exact div_pos (mul_pos (by linarith) hk_pos) hdenom_pos
    have hsum_nonneg : 0 ≤ ∑ i ∈ Tids, w i := by
      simp only [mul_zero, Finset.sum_const_zero] at h0_bound
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg hfac_pos hneg
      linarith
    have hbound_eps : ∀ x : Fin n → ℝ, IsFractionalPacking M B x →
        ∑ i : Fin n, w i * x i ≤ ((k : ℝ) + ε) * ∑ i ∈ Tids, w i := fun x hx =>
      le_trans (hbound x hx).2 (mul_le_mul_of_nonneg_right hfactor_le hsum_nonneg)
    exact ⟨hist, chains, hrun, hstore', (hequiv Tids).2.mp ((hequiv Tids).1.mp hpack),
      hbound_eps, hfrac_to_indep ((k : ℝ) + ε) Tids hbound_eps⟩
  exact ⟨hequiv, hunpruned, hpruned⟩

end LinearMatroidLemmas

/-! ### Sharpness of Factor `k` on `k + 1` Unit-Weight Linear Blocks -/

lemma sharpLinearBlock_idx0_lt {k : ℕ} (a : Fin k) : a.val * k < k * k := by
  have ha : a.val + 1 ≤ k := a.isLt
  calc a.val * k < (a.val + 1) * k := by nlinarith
    _ ≤ k * k := Nat.mul_le_mul_right k ha

lemma sharpLinearBlock_idxRow_lt {k j : ℕ} (i : Fin (k + 1)) (hi : i.val = j + 1) (b : Fin k) :
    j * k + b.val < k * k := by
  have hj' : j + 1 ≤ k := Nat.le_of_lt_succ (hi ▸ i.isLt)
  have h1 : j * k + b.val < (j + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left b.isLt (j * k)
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k hj')

/-- The `k + 1` unit-weight `k`-dimensional linear blocks in `Fin (k * k) → K`:
    - Block `0` spans the `k` coordinates `{(a, 0) | a < k}`,
    - Block `j + 1` (`j < k`) spans the `k` coordinates `{(j, b) | b < k}` (sharing `(j, 0)` with Block `0`
      and having `k - 1` private coordinates `(j, 1), ..., (j, k - 1)`). -/
noncomputable def sharpLinearBlock (K : Type*) [Field K] (k : ℕ) (i : Fin (k + 1)) :
    Set (Fin (k * k) → K) :=
  match hi : i.val with
  | 0 =>
    (coordSubspace K (k * k)
      ((Finset.univ : Finset (Fin k)).image (fun a => ⟨a.val * k, sharpLinearBlock_idx0_lt a⟩)) :
      Set (Fin (k * k) → K))
  | j + 1 =>
    (coordSubspace K (k * k)
      ((Finset.univ : Finset (Fin k)).image
        (fun b => ⟨j * k + b.val, sharpLinearBlock_idxRow_lt i hi b⟩)) :
      Set (Fin (k * k) → K))

/-- **Compared Core Theorem (Sharpness of Factor `k` on Linear Blocks):**
    For every `k ≥ 1`, any field `K`, and every `α ≥ 1`, the `k + 1` unit-weight linear blocks
    `B = sharpLinearBlock K k` in `M = linearSubspaceMatroid K (k * k)` satisfy:
    1. Every `B i` is a modular flat of rank exactly `k`,
    2. Some packing has weight `k` and every packing has weight at most `k`. The proof uses
       `O = Finset.univ.erase 0` as the existence witness.
    3. For EVERY valid unpruned run `hist` (`IsUnprunedRun M B (fun _ => 1) α hist`), ONLY block `0`
       is saved (`recordIdSet (hist (Fin.last (k + 1))) = {0}`), hence EVERY packing `I` contained
       in the saved stack satisfies `∑ i ∈ I, (1 : ℝ) ≤ 1` (exact gap `k` vs `1`). -/
theorem factor_k_sharp_linear_blocks (K : Type*) [Field K] (k : ℕ) (hk : 1 ≤ k)
    (α : ℝ) (hα : 1 ≤ α) :
    let M := linearSubspaceMatroid K (k * k)
    let B := sharpLinearBlock K k
    let w : Fin (k + 1) → ℝ := fun _ => 1
    (∀ i : Fin (k + 1), M.IsModularFlat (B i) ∧ M.rank (B i) = k) ∧
    (∃ O : Finset (Fin (k + 1)), IsPacking M B O ∧ ∑ _ ∈ O, (1 : ℝ) = (k : ℝ)) ∧
    (∀ I : Finset (Fin (k + 1)), IsPacking M B I → ∑ _ ∈ I, (1 : ℝ) ≤ (k : ℝ)) ∧
    (∀ hist : Fin (k + 2) → List (SavedRecord (Fin (k * k) → K) (Fin (k + 1))),
      IsUnprunedRun M B w α hist →
      let H := hist (Fin.last (k + 1))
      (@List.toFinset (Fin (k + 1)) (Classical.decEq (Fin (k + 1))) (H.map SavedRecord.id) = {0}) ∧
      ∀ I : Finset (Fin (k + 1)),
        I ⊆ @List.toFinset (Fin (k + 1)) (Classical.decEq (Fin (k + 1))) (H.map SavedRecord.id) →
        IsPacking M B I → ∑ _ ∈ I, (1 : ℝ) ≤ 1) := by
  classical
  dsimp only
  set M := linearSubspaceMatroid K (k * k)
  set B := sharpLinearBlock K k
  set w : Fin (k + 1) → ℝ := fun _ => 1
  have hk_pos : 0 < k := by omega
  -- Helper coordinate sets S_0 and S_{j+1}
  let idx0 : Fin k → Fin (k * k) := fun a => ⟨a.val * k, by
    have ha : a.val + 1 ≤ k := a.isLt
    calc a.val * k < (a.val + 1) * k := by nlinarith
      _ ≤ k * k := Nat.mul_le_mul_right k ha⟩
  let idxRow : (j : Fin k) → Fin k → Fin (k * k) := fun j b => ⟨j.val * k + b.val, by
    have hj : j.val + 1 ≤ k := j.isLt
    have hb : b.val < k := b.isLt
    have h1 : j.val * k + b.val < (j.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k hj)⟩
  let S0 : Finset (Fin (k * k)) := Finset.univ.image idx0
  let Srow : Fin k → Finset (Fin (k * k)) := fun j => Finset.univ.image (idxRow j)
  have hB0 : B 0 = (coordSubspace K (k * k) S0 : Set (Fin (k * k) → K)) := by
    simp [B, sharpLinearBlock, S0, idx0]
  have hBj : ∀ j : Fin k, B j.succ = (coordSubspace K (k * k) (Srow j) : Set (Fin (k * k) → K)) := by
    intro j
    simp [B, sharpLinearBlock, Srow, idxRow]
  have hS0_card : S0.card = k := by
    have hinj : Function.Injective idx0 := by
      intro a₁ a₂ heq
      have hv : a₁.val * k = a₂.val * k := congrArg Fin.val heq
      have := Nat.eq_of_mul_eq_mul_right hk_pos hv
      exact Fin.ext this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hSrow_card : ∀ j : Fin k, (Srow j).card = k := by
    intro j
    have hinj : Function.Injective (idxRow j) := by
      intro b₁ b₂ heq
      have hv : j.val * k + b₁.val = j.val * k + b₂.val := congrArg Fin.val heq
      exact Fin.ext (by omega)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  -- 1. Every block B i is a modular flat of rank k!
  have hmod_rk : ∀ i : Fin (k + 1), M.IsModularFlat (B i) ∧ M.rank (B i) = k := by
    intro i
    refine Fin.cases ?_ ?_ i
    · rw [hB0]
      exact ⟨linearSubspaceMatroid_submodule_isModularFlat K (k * k) _,
        by rw [coordSubspace_rank, hS0_card]⟩
    · intro j
      rw [hBj j]
      exact ⟨linearSubspaceMatroid_submodule_isModularFlat K (k * k) _,
        by rw [coordSubspace_rank, hSrow_card j]⟩
  -- 2. O = Finset.univ.erase 0 is a packing of weight k!
  have hO_ex : ∃ O : Finset (Fin (k + 1)), IsPacking M B O ∧ ∑ _ ∈ O, (1 : ℝ) = (k : ℝ) := by
    refine ⟨Finset.univ.erase 0, ?_, ?_⟩
    · -- Show ⋃ i ∈ univ.erase 0, B i spans ALL of Fin (k * k) → K, so rank = k * k = ∑ i ∈ O, k!
      have hsum_rk : ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), M.rank (B i) = k * k := by
        have hcongr : ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), M.rank (B i) =
            ∑ _ ∈ Finset.univ.erase (0 : Fin (k + 1)), k :=
          Finset.sum_congr rfl (fun i _ => (hmod_rk i).2)
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul]
      have hall_std : ∀ m : Fin (k * k),
          Pi.single m (1 : K) ∈ ⋃ i ∈ Finset.univ.erase (0 : Fin (k + 1)), B i := by
        intro m
        let j : Fin k := ⟨m.val / k, Nat.div_lt_of_lt_mul m.isLt⟩
        let b : Fin k := ⟨m.val % k, Nat.mod_lt m.val hk_pos⟩
        have hm_eq : idxRow j b = m := by
          ext; dsimp only [idxRow, j, b]
          rw [mul_comm, Nat.div_add_mod]
        simp only [Set.mem_iUnion]
        refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩, ?_⟩
        rw [hBj j]
        change Pi.single m (1 : K) ∈ coordSubspace K (k * k) (Srow j)
        rw [mem_span_coordSet_iff]
        intro idx hidx
        have hne : idx ≠ m := fun h => hidx (h ▸ hm_eq ▸ Finset.mem_image_of_mem (idxRow j) (Finset.mem_univ b))
        simp [Pi.single_eq_of_ne hne]
      have hspan_top : Submodule.span K (⋃ i ∈ Finset.univ.erase (0 : Fin (k + 1)), B i) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have hv_univ : v ∈ coordSubspace K (k * k) Finset.univ := by
          rw [mem_span_coordSet_iff]; intro idx h; exact (h (Finset.mem_univ idx)).elim
        unfold coordSubspace at hv_univ
        refine Submodule.span_le.mpr ?_ hv_univ
        intro u hu
        rw [Finset.mem_coe, @Finset.mem_image _ _ (Classical.decEq _)] at hu
        obtain ⟨m, _, rfl⟩ := hu
        exact Submodule.subset_span (hall_std m)
      unfold IsPacking
      rw [hsum_rk]
      change Module.finrank K (Submodule.span K (⋃ i ∈ Finset.univ.erase (0 : Fin (k + 1)), B i)) = k * k
      rw [hspan_top, finrank_top K (Fin (k * k) → K), Module.finrank_pi_fintype]
      simp
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  -- 3. In EVERY valid unpruned run, hist k' = [r_0] for all k' ≥ 1!
  have hS0_inter_Srow : ∀ j : Fin k,
      S0 ∩ Srow j = {idx0 j} := by
    intro j
    ext m
    simp only [Finset.mem_inter, S0, Srow, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hval : a.val * k = j.val * k + b.val := by
        have h1 : (idx0 a).val = m.val := congrArg Fin.val ha
        have h2 : (idxRow j b).val = m.val := congrArg Fin.val hb
        dsimp only [idx0, idxRow] at h1 h2
        omega
      have hb0 : b.val = 0 := by
        have hmod : (j.val * k + b.val) % k = 0 := by
          rw [← hval, Nat.mul_mod_left]
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt b.isLt] at hmod
        exact hmod
      have haj : a.val = j.val := by
        rw [hb0, add_zero] at hval
        exact Nat.eq_of_mul_eq_mul_right hk_pos hval
      rw [← ha]; ext; dsimp only [idx0]; rw [haj]
    · rintro rfl
      refine ⟨⟨j, rfl⟩, ⟨⟨0, hk_pos⟩, ?_⟩⟩
      ext; simp [idx0, idxRow]
  have hrun_only0 : ∀ hist : Fin (k + 2) → List (SavedRecord (Fin (k * k) → K) (Fin (k + 1))),
      IsUnprunedRun M B w α hist →
      let H := hist (Fin.last (k + 1))
      (@List.toFinset (Fin (k + 1)) (Classical.decEq (Fin (k + 1))) (H.map SavedRecord.id) = {0}) ∧
      ∀ I : Finset (Fin (k + 1)),
        I ⊆ @List.toFinset (Fin (k + 1)) (Classical.decEq (Fin (k + 1))) (H.map SavedRecord.id) →
        IsPacking M B I → ∑ _ ∈ I, (1 : ℝ) ≤ 1 := by
    intro hist hrun
    -- Step 0: hist 0 = [], so c_0 = 0, w 0 = 1 > α * 0 = 0, hence hist 1 = [r_0] with labels all 1!
    have hc0 : flatPrice M (stackPts (hist 0)) (B 0) = 0 := by
      rw [hrun.1]
      simp [flatPrice, stackPts, ptLabels, stepIntegral, posLevels_empty, staircaseSum]
    have hpass0 : w 0 > α * flatPrice M (stackPts (hist (0 : Fin (k + 1)).castSucc)) (B 0) := by
      change (1 : ℝ) > α * flatPrice M (stackPts (hist 0)) (B 0)
      rw [hc0]; norm_num
    obtain ⟨r0, h1_eq, hr0_id, hr0_blk, hr0_wt, hr0_step⟩ := (hrun.2 0).1 hpass0
    have h1_eq' : hist (0 : Fin (k + 1)).succ = hist 0 ++ [r0] := h1_eq
    rw [hrun.1, List.nil_append] at h1_eq'
    have h1_eq : hist (0 : Fin (k + 1)).succ = [r0] := h1_eq'
    -- All labels of r0 are 1, and levelFlat M (stackPts [r0]) t = B 0 for 0 < t ≤ 1!
    have hr0_lbl1 : ∀ u ∈ r0.labels, u = 1 := by
      intro u hu
      rw [hr0_step.2.2.2.2.2.2, List.mem_map] at hu
      obtain ⟨x, _, rfl⟩ := hu
      have hht0 : ptHeight M (stackPts (hist (0 : Fin (k + 1)).castSucc)) x = 0 := by
        change ptHeight M (stackPts (hist 0)) x = 0
        rw [hrun.1]; simp [ptHeight, stackPts]
      have hg1 : r0.gain = 1 := by
        rw [hr0_step.2.1, hr0_wt, hr0_step.1, hr0_blk]
        change (1 : ℝ) - flatPrice M (stackPts (hist 0)) (B 0) = 1
        rw [hc0]; ring
      rw [hht0, hg1]; ring
    have hr0_pts_lbls : ptLabels (stackPts [r0]) = {1} := by
      have hlen_l := record_labels_length M hr0_step
      have hlen_b := record_basis_length M hr0_step
      have hpos_b : 0 < r0.basis.length := by rw [hlen_b, hr0_blk, (hmod_rk 0).2]; omega
      ext t
      rw [mem_ptLabels_iff]
      simp only [stackPts_singleton, Finset.mem_singleton]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨j, hj, rfl⟩ := (mem_recordPts_iff hlen_l p).mp hp
        have hj_l : j < r0.labels.length := by omega
        rw [list_getD_eq_getElem _ _ hj_l]
        exact hr0_lbl1 _ (List.getElem_mem hj_l)
      · rintro rfl
        have hp_mem : (r0.basis[0], r0.labels.getD 0 0) ∈ recordPts r0 :=
          (mem_recordPts_iff hlen_l _).mpr ⟨0, hpos_b, rfl⟩
        have hl0 : r0.labels.getD 0 0 = 1 := by
          rw [list_getD_eq_getElem _ _ (by omega)]
          exact hr0_lbl1 _ (List.getElem_mem (by omega))
        exact ⟨_, hp_mem, hl0⟩
    have hr0_flat1 : levelFlat M (stackPts [r0]) 1 = B 0 := by
      have hlen_l := record_labels_length M hr0_step
      have hpts1 : levelPts (stackPts [r0]) 1 = ((@List.toFinset _ (Classical.decEq _) r0.basis : Finset _) : Set _) := by
        ext x
        simp only [levelPts, Set.mem_ofPred_eq, stackPts_singleton, Finset.mem_coe,
          @List.mem_toFinset _ (Classical.decEq _) r0.basis x]
        constructor
        · rintro ⟨p, hp, _, rfl⟩
          obtain ⟨j, hj, rfl⟩ := (mem_recordPts_iff hlen_l p).mp hp
          exact List.getElem_mem hj
        · intro hx
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
          have hl : r0.labels.getD j 0 = 1 := by
            rw [list_getD_eq_getElem _ _ (by omega)]
            exact hr0_lbl1 _ (List.getElem_mem (by omega))
          exact ⟨(r0.basis[j], r0.labels.getD j 0),
            (mem_recordPts_iff hlen_l _).mpr ⟨j, hj, rfl⟩, by rw [hl], hget⟩
      unfold levelFlat
      rw [hpts1, M.isBasis_cl_eq hr0_step.2.2.2.2.1.2.1, hr0_blk, (hmod_rk 0).1.1]
    -- Compute price of every block j.succ against [r0]: equals 1!
    have hprice_j : ∀ j : Fin k, flatPrice M (stackPts [r0]) (B j.succ) = 1 := by
      intro j
      unfold flatPrice stepIntegral
      rw [hr0_pts_lbls, posLevels_singleton_pos (by norm_num : (0 : ℝ) < 1)]
      simp only [staircaseSum, sub_zero, one_mul, add_zero, hr0_flat1]
      have hdrop1 : M.rankDrop (B j.succ) (B 0) = 1 := by
        rw [(hmod_rk j.succ).1.2 (B 0) (hmod_rk 0).1.1, hBj j, hB0, Set.inter_comm,
            coordSubspace_inter, hS0_inter_Srow j, coordSubspace_rank]
        simp
      rw [hdrop1]; norm_num
    -- By induction, hist t = [r0] for every t : Fin (k + 2) with 1 ≤ t.val!
    have hhist_eq : ∀ t : Fin (k + 2), 1 ≤ t.val → hist t = [r0] := by
      intro t
      induction t using Fin.induction with
      | zero => intro h; simp at h
      | succ i ih =>
        intro _
        cases hi : i.val with
        | zero =>
          have hi0 : i = 0 := Fin.ext hi
          subst hi0
          exact h1_eq
        | succ j =>
          have hj_lt : j < k := by omega
          let jf : Fin k := ⟨j, hj_lt⟩
          have hi_eq : i = jf.succ := by ext; exact hi
          have hprev : hist i.castSucc = [r0] := ih (by change 1 ≤ i.val; omega)
          have hfail : ¬ (w i > α * flatPrice M (stackPts (hist i.castSucc)) (B i)) := by
            rw [hprev, hi_eq, hprice_j jf]
            dsimp only [w]
            linarith
          rw [(hrun.2 i).2 hfail, hprev]
    have hH_eq : hist (Fin.last (k + 1)) = [r0] := hhist_eq (Fin.last (k + 1)) (by simp)
    have hids : @List.toFinset (Fin (k + 1)) (Classical.decEq (Fin (k + 1)))
        ((hist (Fin.last (k + 1))).map SavedRecord.id) = {0} := by
      rw [hH_eq, List.map_cons, List.map_nil, hr0_id]
      ext x; simp
    refine ⟨hids, fun I hI _ => ?_⟩
    rw [hids] at hI
    have hcard : I.card ≤ 1 := by
      calc I.card ≤ ({0} : Finset (Fin (k + 1))).card := Finset.card_le_card hI
        _ = 1 := Finset.card_singleton 0
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  have hopt_ub : ∀ I : Finset (Fin (k + 1)), IsPacking M B I → ∑ _ ∈ I, (1 : ℝ) ≤ (k : ℝ) := by
    intro I hI
    have hsum_rk : ∑ i ∈ I, M.rank (B i) = I.card * k := by
      calc ∑ i ∈ I, M.rank (B i) = ∑ _ ∈ I, k := Finset.sum_congr rfl (fun i _ => (hmod_rk i).2)
        _ = I.card * k := by simp
    have hrk_le : M.rank (⋃ i ∈ I, B i) ≤ k * k := by
      change Module.finrank K (Submodule.span K (⋃ i ∈ I, B i)) ≤ k * k
      calc Module.finrank K (Submodule.span K (⋃ i ∈ I, B i))
          ≤ Module.finrank K (Fin (k * k) → K) := Submodule.finrank_le _
        _ = k * k := by simp
    have hcard_le : I.card ≤ k := by
      have hmul : I.card * k ≤ k * k := by rw [← hsum_rk, ← hI]; exact hrk_le
      exact Nat.le_of_mul_le_mul_right hmul hk_pos
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard_le
  exact ⟨hmod_rk, hO_ex, hopt_ub, hrun_only0⟩

end ModularFlatPacking
