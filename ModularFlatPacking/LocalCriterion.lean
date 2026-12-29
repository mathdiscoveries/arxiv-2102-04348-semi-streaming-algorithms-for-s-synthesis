/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ModularFlatPacking.Defs
public import ModularFlatPacking.StepIntegral

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Adapted Bases, Sequential Insertion, and Exact Local Modularity Criterion (Theorem 8)

Given a finite-rank matroid `M` and a finite positively-labeled prefix `P : List (α × ℝ)`:
- Defines `ptLabels P`, `levelPts P t`, `levelFlat M P t`, `flatPrice M P B`, individual
  point height `ptHeight M P x`, and sequential insertion `seqInsertAux` / `seqHeights` / `seqLabels`.
- Proves adapted-basis existence and Equation `(1)` (`adapted_basis_span_iff`): for an adapted
  basis `b` of `B` under local modularity (`∀ t > 0, M.rankDrop B (levelFlat M P t) = M.rank (B ∩ levelFlat M P t)`),
  at every valid index `j < b.length` and positive threshold `t > 0`,
  `b[j] ∈ M.cl (levelFlat M P t ∪ {b[i] | i < j}) ↔ t ≤ ptHeight M P b[j]`.
- Proves **Theorem 8 (`local_modularity_criterion`)** by establishing equivalence of the following conditions.
  1. `∀ t > 0, M.rankDrop B (levelFlat M P t) = M.rank (B ∩ levelFlat M P t)`,
  2. existence of a nonincreasing-height basis of `B` whose height sum equals `flatPrice M P B`,
  3. existence of an ordered basis of `B` whose sequential insertion for every `g > 0` yields
     nonincreasing labels and total recomputed height equal to `flatPrice M P B`.
- Proves the `U_{3, 4}` non-modular boundary counterexample (`uniform_3_4_nonmodular_boundary`).
-/

@[expose] public section

namespace ModularFlatPacking

open Finset

/-- Distinct real labels appearing in a finite list of labeled point occurrences. -/
noncomputable def ptLabels {α : Type*} (P : List (α × ℝ)) : Finset ℝ :=
  @List.toFinset ℝ (Classical.decEq ℝ) (P.map Prod.snd)

/-- Points occurring in `P` with label at least `t`. -/
def levelPts {α : Type*} (P : List (α × ℝ)) (t : ℝ) : Set α :=
  {x : α | ∃ p ∈ P, t ≤ p.2 ∧ p.1 = x}

/-- Level closure `F_t = cl {p.1 | p ∈ P, p.2 ≥ t}`. -/
def levelFlat {α : Type*} (M : FiniteRankMatroid α) (P : List (α × ℝ)) (t : ℝ) : Set α :=
  M.cl (levelPts P t)

/-- Block price `c(B) = ∫_0^∞ D(B, F_t) dt` against a finite labeled prefix `P`. -/
noncomputable def flatPrice {α : Type*} (M : FiniteRankMatroid α) (P : List (α × ℝ))
    (B : Set α) : ℝ :=
  stepIntegral (ptLabels P) (fun t => (M.rankDrop B (levelFlat M P t) : ℝ))

/-- Individual point height `a(x) = max ({0} ∪ {t ∈ ptLabels P | 0 < t ∧ x ∈ F_t})`.
    Only for nonloops can the maximum also range over all positive real levels. -/
noncomputable def ptHeight {α : Type*} (M : FiniteRankMatroid α) (P : List (α × ℝ)) (x : α) : ℝ :=
  P.foldr
    (fun p acc =>
      @ite ℝ (x ∈ levelFlat M P p.2) (Classical.propDecidable _) (max p.2 acc) acc)
    0

/-- Sequential insertion of an ordered list `b` of points into prefix `P` with gain `g`,
    returning `(finalPrefix, recomputedHeights, assignedLabels)`. -/
noncomputable def seqInsertAux {α : Type*} (M : FiniteRankMatroid α) (P : List (α × ℝ))
    (g : ℝ) : List α → List (α × ℝ) × List ℝ × List ℝ
  | [] => (P, [], [])
  | x :: xs =>
    let h := ptHeight M P x
    let u := h + g
    let res := seqInsertAux M ((x, u) :: P) g xs
    (res.1, h :: res.2.1, u :: res.2.2)

/-- Recomputed heights produced by sequential insertion of `b` into `P` with gain `g`. -/
noncomputable def seqHeights {α : Type*} (M : FiniteRankMatroid α) (P : List (α × ℝ))
    (g : ℝ) (b : List α) : List ℝ :=
  (seqInsertAux M P g b).2.1

/-- Assigned labels produced by sequential insertion of `b` into `P` with gain `g`. -/
noncomputable def seqLabels {α : Type*} (M : FiniteRankMatroid α) (P : List (α × ℝ))
    (g : ℝ) (b : List α) : List ℝ :=
  (seqInsertAux M P g b).2.2

/-- An adapted ordered basis of `B` relative to prefix `P`: a duplicate-free list `b` whose
    elements form a basis of `B`, ordered by nonincreasing `ptHeight M P`, such that at every
    level `t > 0` the points of `b` lying in `levelFlat M P t` form a basis of `B ∩ levelFlat M P t`. -/
def IsAdaptedBasis {α : Type*} (M : FiniteRankMatroid α) (P : List (α × ℝ))
    (B : Set α) (b : List α) : Prop :=
  b.Nodup ∧
  M.IsBasis B (@List.toFinset α (Classical.decEq α) b) ∧
  b.Pairwise (fun x y => ptHeight M P y ≤ ptHeight M P x) ∧
  ∀ t : ℝ, 0 < t →
    M.IsBasis (B ∩ levelFlat M P t)
      (@Finset.filter α (fun x => x ∈ levelFlat M P t) (fun _ => Classical.propDecidable _)
        (@List.toFinset α (Classical.decEq α) b))

section LevelPtsLemmas

variable {α : Type*}

lemma mem_ptLabels_iff (P : List (α × ℝ)) (t : ℝ) :
    t ∈ ptLabels P ↔ ∃ p ∈ P, p.2 = t := by
  unfold ptLabels
  rw [@List.mem_toFinset ℝ (Classical.decEq ℝ) (P.map Prod.snd) t, List.mem_map]

lemma levelPts_anti (P : List (α × ℝ)) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    levelPts P t₂ ⊆ levelPts P t₁ := by
  rintro x ⟨p, hpP, ht2, rfl⟩
  exact ⟨p, hpP, le_trans h ht2, rfl⟩

lemma levelPts_mono_prefix {P₁ P₂ : List (α × ℝ)} (h : ∀ p ∈ P₁, p ∈ P₂) (t : ℝ) :
    levelPts P₁ t ⊆ levelPts P₂ t := by
  rintro x ⟨p, hp, ht, rfl⟩
  exact ⟨p, h p hp, ht, rfl⟩

lemma levelPts_const_between (P : List (α × ℝ)) {x y : ℝ} (hxy : x ≤ y)
    (hno : ∀ s ∈ ptLabels P, x ≤ s → y ≤ s) :
    levelPts P x = levelPts P y := by
  apply Set.Subset.antisymm
  · rintro z ⟨p, hpP, hxp, rfl⟩
    have hsp : p.2 ∈ ptLabels P := (mem_ptLabels_iff P p.2).mpr ⟨p, hpP, rfl⟩
    exact ⟨p, hpP, hno p.2 hsp hxp, rfl⟩
  · exact levelPts_anti P hxy

lemma levelPts_eq_empty_above (P : List (α × ℝ)) {x : ℝ}
    (hall : ∀ s ∈ ptLabels P, s < x) : levelPts P x = ∅ := by
  ext z
  simp only [levelPts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨p, hpP, hxp, _⟩
  have hlt := hall p.2 ((mem_ptLabels_iff P p.2).mpr ⟨p, hpP, rfl⟩)
  linarith

end LevelPtsLemmas

namespace FiniteRankMatroid

section LevelAndHeight

variable {α : Type*} (M : FiniteRankMatroid α)

lemma levelFlat_anti (P : List (α × ℝ)) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    levelFlat M P t₂ ⊆ levelFlat M P t₁ :=
  M.cl_mono (levelPts_anti P h)

lemma levelFlat_mono_prefix {P₁ P₂ : List (α × ℝ)} (h : ∀ p ∈ P₁, p ∈ P₂) (t : ℝ) :
    levelFlat M P₁ t ⊆ levelFlat M P₂ t :=
  M.cl_mono (levelPts_mono_prefix h t)

lemma levelFlat_const_between (P : List (α × ℝ)) {x y : ℝ} (hxy : x ≤ y)
    (hno : ∀ s ∈ ptLabels P, x ≤ s → y ≤ s) :
    levelFlat M P x = levelFlat M P y := by
  unfold levelFlat
  rw [levelPts_const_between P hxy hno]

lemma levelFlat_eq_cl_empty_above (P : List (α × ℝ)) {x : ℝ}
    (hall : ∀ s ∈ ptLabels P, s < x) : levelFlat M P x = M.cl ∅ := by
  unfold levelFlat
  rw [levelPts_eq_empty_above P hall]

lemma rankDrop_levelFlat_zero_above (P : List (α × ℝ)) (B : Set α) {x : ℝ}
    (hall : ∀ s ∈ ptLabels P, s < x) : M.rankDrop B (levelFlat M P x) = 0 := by
  rw [M.levelFlat_eq_cl_empty_above P hall, M.rankDrop_cl_right, M.rankDrop_empty_right]

lemma flatPrice_eq_stepIntegral_superset (P : List (α × ℝ)) (B : Set α) {L : Finset ℝ}
    (hsub : ptLabels P ⊆ L) :
    stepIntegral L (fun t => (M.rankDrop B (levelFlat M P t) : ℝ)) = flatPrice M P B := by
  unfold flatPrice
  exact stepIntegral_eq_of_subset hsub _
    (fun x y _ hxy hno => by rw [M.levelFlat_const_between P hxy hno])
    (fun x _ hall => by rw [M.rankDrop_levelFlat_zero_above P B hall]; simp)

lemma ptHeight_nonneg (P : List (α × ℝ)) (x : α) : 0 ≤ ptHeight M P x := by
  suffices ∀ Q : List (α × ℝ),
      0 ≤ Q.foldr (fun p acc =>
        @ite ℝ (x ∈ levelFlat M P p.2) (Classical.propDecidable _) (max p.2 acc) acc) 0 from
    this P
  intro Q
  induction Q with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons]
    split_ifs
    · exact le_trans ih (le_max_right _ _)
    · exact ih

lemma ptHeight_zero_or_mem_ptLabels (P : List (α × ℝ)) (x : α) :
    ptHeight M P x = 0 ∨ ptHeight M P x ∈ ptLabels P := by
  suffices ∀ Q : List (α × ℝ), (∀ q ∈ Q, q ∈ P) →
      let val := Q.foldr (fun p acc =>
        @ite ℝ (x ∈ levelFlat M P p.2) (Classical.propDecidable _) (max p.2 acc) acc) 0
      val = 0 ∨ val ∈ ptLabels P from
    this P (fun _ h => h)
  intro Q
  induction Q with
  | nil => intro _; left; rfl
  | cons q qs ih =>
    intro hsub
    simp only [List.foldr_cons]
    have hrest := ih (fun r hr => hsub r (List.mem_cons_of_mem q hr))
    split_ifs
    · rcases le_total q.2 (qs.foldr _ 0) with hle | hle
      · rw [max_eq_right hle]; exact hrest
      · rw [max_eq_left hle]
        right
        exact (mem_ptLabels_iff P q.2).mpr ⟨q, hsub q List.mem_cons_self, rfl⟩
    · exact hrest

lemma le_ptHeight_of_mem (P : List (α × ℝ)) {x : α} {p : α × ℝ} (hp : p ∈ P)
    (hx : x ∈ levelFlat M P p.2) : p.2 ≤ ptHeight M P x := by
  suffices ∀ Q : List (α × ℝ), p ∈ Q →
      p.2 ≤ Q.foldr (fun q acc =>
        @ite ℝ (x ∈ levelFlat M P q.2) (Classical.propDecidable _) (max q.2 acc) acc) 0 from
    this P hp
  intro Q
  induction Q with
  | nil => intro h; simp at h
  | cons q qs ih =>
    intro hmem
    simp only [List.foldr_cons]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hqs
    · simp only [hx, ↓reduceIte]
      exact le_max_left _ _
    · have hih := ih hqs
      split_ifs
      · exact le_trans hih (le_max_right _ _)
      · exact hih

lemma mem_levelFlat_ptHeight_of_pos (P : List (α × ℝ)) {x : α}
    (hpos : 0 < ptHeight M P x) : x ∈ levelFlat M P (ptHeight M P x) := by
  suffices ∀ Q : List (α × ℝ),
      0 < Q.foldr (fun q acc =>
        @ite ℝ (x ∈ levelFlat M P q.2) (Classical.propDecidable _) (max q.2 acc) acc) 0 →
      x ∈ levelFlat M P (Q.foldr (fun q acc =>
        @ite ℝ (x ∈ levelFlat M P q.2) (Classical.propDecidable _) (max q.2 acc) acc) 0) from
    this P hpos
  intro Q
  induction Q with
  | nil => intro h; exact (lt_irrefl (0 : ℝ) h).elim
  | cons q qs ih =>
    simp only [List.foldr_cons]
    intro hval
    by_cases hq : x ∈ levelFlat M P q.2
    · simp only [hq, ↓reduceIte] at hval ⊢
      rcases le_total q.2 (qs.foldr _ 0) with hle | hle
      · rw [max_eq_right hle] at hval ⊢
        exact ih hval
      · rw [max_eq_left hle]
        exact hq
    · simp only [hq, ↓reduceIte] at hval ⊢
      exact ih hval

/-- For any non-loop `x` (`x ∉ M.cl ∅`) and any `t > 0`, `x ∈ levelFlat M P t ↔ t ≤ ptHeight M P x`. -/
lemma mem_levelFlat_iff_le_ptHeight (P : List (α × ℝ)) {x : α} (hx_nonloop : x ∉ M.cl ∅)
    {t : ℝ} (ht : 0 < t) :
    x ∈ levelFlat M P t ↔ t ≤ ptHeight M P x := by
  constructor
  · intro hxt
    -- levelPts P t must be nonempty (otherwise levelFlat M P t = M.cl ∅)
    have hne : ∃ p ∈ P, t ≤ p.2 := by
      by_contra hno
      push Not at hno
      have hemp : levelPts P t = ∅ := by
        ext z; simp only [levelPts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨p, hp, htp, _⟩
        exact not_lt_of_ge htp (hno p hp)
      unfold levelFlat at hxt
      rw [hemp] at hxt
      exact hx_nonloop hxt
    classical
    let S : Finset ℝ := (ptLabels P).filter (fun s => t ≤ s)
    have hSne : S.Nonempty := by
      obtain ⟨p, hpP, htp⟩ := hne
      exact ⟨p.2, Finset.mem_filter.mpr ⟨(mem_ptLabels_iff P p.2).mpr ⟨p, hpP, rfl⟩, htp⟩⟩
    let t' : ℝ := S.min' hSne
    have ht'_mem : t' ∈ S := Finset.min'_mem S hSne
    have ht'_lbl : t' ∈ ptLabels P := (Finset.mem_filter.mp ht'_mem).1
    have ht_le_t' : t ≤ t' := (Finset.mem_filter.mp ht'_mem).2
    have hconst : levelFlat M P t = levelFlat M P t' :=
      M.levelFlat_const_between P ht_le_t' (fun s hs hts =>
        Finset.min'_le S s (Finset.mem_filter.mpr ⟨hs, hts⟩))
    obtain ⟨p, hpP, hpt'⟩ := (mem_ptLabels_iff P t').mp ht'_lbl
    rw [hconst, ← hpt'] at hxt
    exact le_trans ht_le_t' (hpt' ▸ M.le_ptHeight_of_mem P hpP hxt)
  · intro hle
    have hpos : 0 < ptHeight M P x := lt_of_lt_of_le ht hle
    exact M.levelFlat_anti P hle (M.mem_levelFlat_ptHeight_of_pos P hpos)

lemma not_mem_cl_empty_of_isIndep {s : Finset α} (hs : M.IsIndep s) {x : α} (hx : x ∈ s) :
    x ∉ M.cl ∅ := by
  intro hloop
  have hs1 : M.IsIndep ({x} : Finset α) := M.isIndep_subset (Finset.singleton_subset_iff.mpr hx) hs
  unfold FiniteRankMatroid.IsIndep at hs1
  have h0 : M.rank ({x} : Set α) = 0 := by
    have : insert x (∅ : Set α) = {x} := by ext z; simp
    rw [← this]
    exact hloop.trans M.rank_empty
  simp only [Finset.coe_singleton, Finset.card_singleton] at hs1
  omega

lemma ptHeight_mono_prefix {P₁ P₂ : List (α × ℝ)} (h : ∀ p ∈ P₁, p ∈ P₂)
    {x : α} (hx_nonloop : x ∉ M.cl ∅) :
    ptHeight M P₁ x ≤ ptHeight M P₂ x := by
  by_cases hpos : 0 < ptHeight M P₁ x
  · have hmem1 : x ∈ levelFlat M P₁ (ptHeight M P₁ x) := M.mem_levelFlat_ptHeight_of_pos P₁ hpos
    have hmem2 : x ∈ levelFlat M P₂ (ptHeight M P₁ x) := M.levelFlat_mono_prefix h _ hmem1
    exact (M.mem_levelFlat_iff_le_ptHeight P₂ hx_nonloop hpos).mp hmem2
  · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg P₂ x)

/-- For any basis `S` of `B`, the sum of individual heights `∑_{x ∈ S} ptHeight M P x` equals
    the staircase integral of `|{x ∈ S | x ∈ F_t}|` and is at most `flatPrice M P B`. -/
lemma sum_ptHeight_eq_integral_count (P : List (α × ℝ)) {B : Set α} {S : Finset α}
    (hS : M.IsBasis B S) :
    ∑ x ∈ S, ptHeight M P x =
      stepIntegral (ptLabels P)
        (fun t => ((@Finset.filter α (fun x => x ∈ levelFlat M P t)
          (fun _ => Classical.propDecidable _) S).card : ℝ)) := by
  classical
  have hsum_ind : ∀ t ∈ ptLabels P, 0 < t →
      ((@Finset.filter α (fun x => x ∈ levelFlat M P t)
        (fun _ => Classical.propDecidable _) S).card : ℝ) =
      ∑ x ∈ S, @ite ℝ (t ≤ ptHeight M P x) (Classical.propDecidable _) 1 0 := by
    intro t _ htpos
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun x hxS => ?_)
    have hnonloop : x ∉ M.cl ∅ := M.not_mem_cl_empty_of_isIndep hS.2.1 hxS
    have hiff := M.mem_levelFlat_iff_le_ptHeight P hnonloop htpos
    by_cases h1 : x ∈ levelFlat M P t
    · have h2 : t ≤ ptHeight M P x := hiff.mp h1
      simp [h1, h2]
    · have h2 : ¬ t ≤ ptHeight M P x := fun h => h1 (hiff.mpr h)
      simp [h1, h2]
  rw [stepIntegral_congr (ptLabels P) hsum_ind, stepIntegral_sum]
  refine (Finset.sum_congr rfl (fun x _ =>
    stepIntegral_indicator_le (ptLabels P) (M.ptHeight_nonneg P x)
      (M.ptHeight_zero_or_mem_ptLabels P x))).symm

lemma card_filter_le_rank_inter (P : List (α × ℝ)) {B : Set α} {S : Finset α}
    (hS : M.IsBasis B S) (t : ℝ) :
    (@Finset.filter α (fun x => x ∈ levelFlat M P t) (fun _ => Classical.propDecidable _) S).card ≤
      M.rank (B ∩ levelFlat M P t) := by
  classical
  let St := @Finset.filter α (fun x => x ∈ levelFlat M P t) (fun _ => Classical.propDecidable _) S
  have hsubS : St ⊆ S := Finset.filter_subset _ S
  have hind : M.IsIndep St := M.isIndep_subset hsubS hS.2.1
  have hsubBF : (St : Set α) ⊆ B ∩ levelFlat M P t := by
    intro x hx
    have hmem := (@Finset.mem_filter α (fun y => y ∈ levelFlat M P t)
      (fun _ => Classical.propDecidable _) S x).mp (Finset.mem_coe.mp hx)
    exact ⟨hS.1 hmem.1, hmem.2⟩
  rw [← hind]
  exact M.rank_mono hsubBF

lemma sum_ptHeight_le_flatPrice (P : List (α × ℝ)) {B : Set α} {S : Finset α}
    (hS : M.IsBasis B S) :
    ∑ x ∈ S, ptHeight M P x ≤ flatPrice M P B := by
  rw [M.sum_ptHeight_eq_integral_count P hS]
  unfold flatPrice
  refine stepIntegral_mono (ptLabels P) (fun t _ _ => ?_)
  exact_mod_cast le_trans (M.card_filter_le_rank_inter P hS t)
    (M.rank_inter_le_rankDrop B (levelFlat M P t))

/-- **Existence of an adapted basis** (valid for ANY flat `B` and finite prefix `P`, with no
    modularity assumption!): there exists an `IsAdaptedBasis M P B b`. -/
theorem exists_adapted_basis (P : List (α × ℝ)) (B : Set α) :
    ∃ b : List α, IsAdaptedBasis M P B b := by
  classical
  -- Order positive levels of P in decreasing order t_1 > t_2 > ... > t_m so that
  -- B ∩ F_{t_1} ⊆ B ∩ F_{t_2} ⊆ ... ⊆ B ∩ F_{t_m} ⊆ B is an increasing chain!
  let revLevels : List ℝ := (posLevels (ptLabels P)).reverse
  let chain : List (Set α) := revLevels.map (fun t => B ∩ levelFlat M P t)
  have hchain_sub : ∀ X ∈ chain, X ⊆ B := by
    intro X hX
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hX
    exact Set.inter_subset_left
  have hchain_pair : chain.Pairwise (fun X Y => X ⊆ Y) := by
    have hrev_gt : revLevels.Pairwise (fun t₁ t₂ => t₂ < t₁) := by
      rw [List.pairwise_reverse]
      exact posLevels_sorted (ptLabels P)
    rw [List.pairwise_map]
    exact hrev_gt.imp (fun hlt => Set.inter_subset_inter_right B (M.levelFlat_anti P (le_of_lt hlt)))
  obtain ⟨S, hS_basis, hS_chain⟩ := M.exists_nested_basis_chain B chain hchain_sub hchain_pair
  -- Sort S by nonincreasing ptHeight M P
  let b : List α := S.toList.mergeSort
    (fun x y => decide (ptHeight M P y ≤ ptHeight M P x))
  have hperm : b.Perm S.toList := List.mergeSort_perm _ _
  have hnodup : b.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList S)
  have htoFinset : @List.toFinset α (Classical.decEq α) b = S := by
    ext x
    rw [@List.mem_toFinset α (Classical.decEq α) b x, hperm.mem_iff, Finset.mem_toList]
  have hpair_b : b.Pairwise (fun x y => ptHeight M P y ≤ ptHeight M P x) := by
    have hs := List.pairwise_mergeSort (l := S.toList)
      (le := fun x y => decide (ptHeight M P y ≤ ptHeight M P x))
      (by intro x y z h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h2 h1)
      (by intro x y; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    exact hs.imp (fun h => by simpa using h)
  refine ⟨b, hnodup, htoFinset.symm ▸ hS_basis, hpair_b, ?_⟩
  intro t htpos
  rw [htoFinset]
  -- Reduce levelFlat M P t to either cl ∅ (above all labels) or a level t' ∈ posLevels (ptLabels P)
  by_cases habove : ∀ s ∈ ptLabels P, s < t
  · have hFt : levelFlat M P t = M.cl ∅ := M.levelFlat_eq_cl_empty_above P habove
    rw [hFt]
    have hfilt_empty : @Finset.filter α (fun x => x ∈ M.cl ∅)
        (fun _ => Classical.propDecidable _) S = ∅ := by
      ext x
      rw [@Finset.mem_filter α (fun y => y ∈ M.cl ∅) (fun _ => Classical.propDecidable _) S x]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hxS, hx0⟩
      exact M.not_mem_cl_empty_of_isIndep hS_basis.2.1 hxS hx0
    rw [hfilt_empty]
    refine ⟨by simp, M.isIndep_empty, ?_⟩
    have hle : M.rank (B ∩ M.cl ∅) ≤ M.rank (M.cl ∅) := M.rank_mono Set.inter_subset_right
    rw [M.rank_cl, M.rank_empty] at hle
    simp only [Finset.coe_empty, M.rank_empty]
    omega
  · push Not at habove
    let Tset : Finset ℝ := (ptLabels P).filter (fun s => t ≤ s)
    have hTne : Tset.Nonempty := by
      obtain ⟨s, hs, hts⟩ := habove
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hts⟩⟩
    let t' : ℝ := Tset.min' hTne
    have ht'_mem := Finset.min'_mem Tset hTne
    have ht'_lbl : t' ∈ ptLabels P := (Finset.mem_filter.mp ht'_mem).1
    have ht_le_t' : t ≤ t' := (Finset.mem_filter.mp ht'_mem).2
    have hFt_eq : levelFlat M P t = levelFlat M P t' :=
      M.levelFlat_const_between P ht_le_t' (fun s hs hts =>
        Finset.min'_le Tset s (Finset.mem_filter.mpr ⟨hs, hts⟩))
    rw [hFt_eq]
    have ht'_pos : 0 < t' := lt_of_lt_of_le htpos ht_le_t'
    have ht'_rev : t' ∈ revLevels :=
      List.mem_reverse.mpr ((mem_posLevels_iff (ptLabels P) t').mpr ⟨ht'_lbl, ht'_pos⟩)
    have hX_chain : B ∩ levelFlat M P t' ∈ chain := List.mem_map.mpr ⟨t', ht'_rev, rfl⟩
    have hbas := hS_chain (B ∩ levelFlat M P t') hX_chain
    have hfilt_eq :
        @Finset.filter α (fun x => x ∈ levelFlat M P t') (fun _ => Classical.propDecidable _) S =
        @Finset.filter α (fun x => x ∈ B ∩ levelFlat M P t') (fun _ => Classical.propDecidable _) S := by
      ext x
      rw [@Finset.mem_filter α (fun y => y ∈ levelFlat M P t') (fun _ => Classical.propDecidable _) S x,
          @Finset.mem_filter α (fun y => y ∈ B ∩ levelFlat M P t') (fun _ => Classical.propDecidable _) S x]
      constructor
      · rintro ⟨hxS, hxF⟩; exact ⟨hxS, hS_basis.1 hxS, hxF⟩
      · rintro ⟨hxS, _, hxF⟩; exact ⟨hxS, hxF⟩
    rw [hfilt_eq]
    exact hbas

/-- **Equation `(1)` of the proof:** For an adapted basis `b` of `B` under local modularity
    `∀ t > 0, D(B, F_t) = ρ(B ∩ F_t)`, for every index `j < b.length` and every `t > 0`:
    `b[j] ∈ M.cl (levelFlat M P t ∪ {b[i] | i < j}) ↔ t ≤ ptHeight M P b[j]`. -/
theorem adapted_basis_span_iff (P : List (α × ℝ)) {B : Set α} {b : List α}
    (hb : IsAdaptedBasis M P B b)
    (hloc : ∀ t : ℝ, 0 < t → M.rankDrop B (levelFlat M P t) = M.rank (B ∩ levelFlat M P t))
    {j : ℕ} (hj : j < b.length) {t : ℝ} (ht : 0 < t) :
    b[j] ∈ M.cl (levelFlat M P t ∪ {x : α | x ∈ b.take j}) ↔ t ≤ ptHeight M P b[j] := by
  classical
  have hbj_mem : b[j] ∈ @List.toFinset α (Classical.decEq α) b :=
    (@List.mem_toFinset α (Classical.decEq α) b b[j]).mpr (List.getElem_mem hj)
  have hbj_nonloop : b[j] ∉ M.cl ∅ := M.not_mem_cl_empty_of_isIndep hb.2.1.2.1 hbj_mem
  constructor
  · intro hspan
    by_contra hlt_not
    have hgt : ptHeight M P b[j] < t := lt_of_not_ge hlt_not
    -- Partition b.toFinset into St = {x ∈ b | x ∈ F_t} and Rt = b \ St
    let S : Finset α := @List.toFinset α (Classical.decEq α) b
    let St : Finset α := @Finset.filter α (fun x => x ∈ levelFlat M P t)
      (fun _ => Classical.propDecidable _) S
    let Rt : Finset α := S \ St
    have hSt_basis : M.IsBasis (B ∩ levelFlat M P t) St := hb.2.2.2 t ht
    have hSt_card : St.card = M.rankDrop B (levelFlat M P t) := by
      rw [← hSt_basis.2.1, hSt_basis.2.2, hloc t ht]
    have hS_card : S.card = M.rank B := by
      rw [← hb.2.1.2.1, hb.2.1.2.2]
    have hRt_card : Rt.card = M.rank (B ∪ levelFlat M P t) - M.rank (levelFlat M P t) := by
      have hsplit : Rt.card + St.card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
      have hdrop := M.rankDrop_add_rank_union B (levelFlat M P t)
      omega
    -- Every element of Rt must raise rank by 1 over F_t ∪ (earlier elements of b)!
    -- In particular, deleting b[j] ∈ Rt from S leaves rank of F_t ∪ (S \ {b[j]}) equal to
    -- rank(F_t ∪ S) (since b[j] ∈ cl(F_t ∪ take j) ⊆ cl(F_t ∪ (S \ {b[j]})))!
    have hbj_not_St : b[j] ∉ St := by
      intro hmem
      have hF := (@Finset.mem_filter α (fun x => x ∈ levelFlat M P t)
        (fun _ => Classical.propDecidable _) S b[j]).mp hmem
      have := (M.mem_levelFlat_iff_le_ptHeight P hbj_nonloop ht).mp hF.2
      linarith
    have hbj_Rt : b[j] ∈ Rt := Finset.mem_sdiff.mpr ⟨hbj_mem, hbj_not_St⟩
    -- Take j ⊆ S \ {b[j]} because b is Nodup!
    have htake_sub : {x : α | x ∈ b.take j} ⊆ ((S.erase b[j] : Finset α) : Set α) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_erase]
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hx
      rw [List.length_take] at hi_lt
      have hi_j : i < j := lt_of_lt_of_le hi_lt (Nat.min_le_left _ _)
      have hi_b : i < b.length := lt_trans hi_j hj
      have hget : b[i] = x := by rwa [List.getElem_take] at hi_eq
      refine ⟨?_, (@List.mem_toFinset α (Classical.decEq α) b x).mpr (hget ▸ List.getElem_mem hi_b)⟩
      intro heq
      have := (List.Nodup.getElem_inj_iff hb.1).mp (hget.trans heq)
      omega
    have hbj_cl_erase : b[j] ∈ M.cl (levelFlat M P t ∪ ((S.erase b[j] : Finset α) : Set α)) :=
      M.cl_mono (Set.union_subset_union_right _ htake_sub) hspan
    -- So rank(F_t ∪ S) = rank(F_t ∪ (S \ {b[j]})) = rank(F_t ∪ (Rt \ {b[j]})) ≤ rank(F_t) + |Rt| - 1!
    have hS_eq_ins : levelFlat M P t ∪ (S : Set α) =
        insert b[j] (levelFlat M P t ∪ ((S.erase b[j] : Finset α) : Set α)) := by
      ext z
      simp only [Set.mem_union, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase]
      by_cases hzb : z = b[j]
      · subst hzb; exact iff_of_true (Or.inr hbj_mem) (Or.inl rfl)
      · simp [hzb]
    have hrank_eq : M.rank (levelFlat M P t ∪ (S : Set α)) =
        M.rank (levelFlat M P t ∪ ((S.erase b[j] : Finset α) : Set α)) := by
      rw [hS_eq_ins]; exact hbj_cl_erase
    -- Moreover S.erase b[j] ⊆ St ∪ (Rt.erase b[j]) and St ⊆ F_t!
    have hsub_Rt : levelFlat M P t ∪ ((S.erase b[j] : Finset α) : Set α) ⊆
        levelFlat M P t ∪ ((Rt.erase b[j] : Finset α) : Set α) := by
      rintro z (hzF | hzSe)
      · exact Or.inl hzF
      · rw [Finset.mem_coe, Finset.mem_erase] at hzSe
        by_cases hzSt : z ∈ St
        · exact Or.inl ((@Finset.mem_filter α (fun y => y ∈ levelFlat M P t)
            (fun _ => Classical.propDecidable _) S z).mp hzSt).2
        · exact Or.inr (Finset.mem_coe.mpr
            (Finset.mem_erase.mpr ⟨hzSe.1, Finset.mem_sdiff.mpr ⟨hzSe.2, hzSt⟩⟩))
    have hle1 : M.rank (levelFlat M P t ∪ (S : Set α)) ≤
        M.rank (levelFlat M P t) + (Rt.erase b[j]).card := by
      calc M.rank (levelFlat M P t ∪ (S : Set α))
          = M.rank (levelFlat M P t ∪ ((S.erase b[j] : Finset α) : Set α)) := hrank_eq
        _ ≤ M.rank (levelFlat M P t ∪ ((Rt.erase b[j] : Finset α) : Set α)) := M.rank_mono hsub_Rt
        _ ≤ M.rank (levelFlat M P t) + M.rank ((Rt.erase b[j] : Finset α) : Set α) :=
            M.rank_union_le_add _ _
        _ ≤ M.rank (levelFlat M P t) + (Rt.erase b[j]).card :=
            Nat.add_le_add_left (M.rank_card_le _) _
    have hrank_SB : M.rank (levelFlat M P t ∪ (S : Set α)) = M.rank (B ∪ levelFlat M P t) := by
      rw [Set.union_comm, M.rank_union_basis_eq hb.2.1]
    have hRt_pos : 1 ≤ Rt.card := Finset.one_le_card.mpr ⟨b[j], hbj_Rt⟩
    rw [hrank_SB, Finset.card_erase_of_mem hbj_Rt] at hle1
    have hmono_BF := M.rank_mono (Set.subset_union_right (s := B) (t := levelFlat M P t))
    omega
  · intro hle
    have hF : b[j] ∈ levelFlat M P t := (M.mem_levelFlat_iff_le_ptHeight P hbj_nonloop ht).mpr hle
    exact M.subset_cl _ (Or.inl hF)

/-- Sequential insertion of an adapted basis under local modularity yields exactly the original
    individual heights `ptHeight M P b[j]` and labels `ptHeight M P b[j] + g` for every `g > 0`. -/
lemma seqInsert_of_adapted_basis (P : List (α × ℝ)) {B : Set α} {b : List α}
    (hb : IsAdaptedBasis M P B b)
    (hloc : ∀ t : ℝ, 0 < t → M.rankDrop B (levelFlat M P t) = M.rank (B ∩ levelFlat M P t))
    {g : ℝ} (_hg : 0 < g) :
    seqHeights M P g b = b.map (ptHeight M P) ∧
    seqLabels M P g b = b.map (fun x => ptHeight M P x + g) := by
  -- Prove generalized statement for any suffix b.drop k with prefix P_k having points of b.take k
  -- at finite labels!
  suffices ∀ (k : ℕ) (Pk : List (α × ℝ)),
      (∀ p ∈ P, p ∈ Pk) →
      (∀ p ∈ Pk, p ∈ P ∨ p.1 ∈ b.take k) →
      (seqInsertAux M Pk g (b.drop k)).2.1 = (b.drop k).map (ptHeight M P) ∧
      (seqInsertAux M Pk g (b.drop k)).2.2 = (b.drop k).map (fun x => ptHeight M P x + g) by
    simpa [seqHeights, seqLabels] using this 0 P (fun _ h => h) (fun _ h => Or.inl h)
  intro k
  -- Strong backward induction on b.length - k
  suffices ∀ (n : ℕ) (k : ℕ), b.length - k = n →
      ∀ (Pk : List (α × ℝ)),
        (∀ p ∈ P, p ∈ Pk) →
        (∀ p ∈ Pk, p ∈ P ∨ p.1 ∈ b.take k) →
        (seqInsertAux M Pk g (b.drop k)).2.1 = (b.drop k).map (ptHeight M P) ∧
        (seqInsertAux M Pk g (b.drop k)).2.2 = (b.drop k).map (fun x => ptHeight M P x + g) from
    fun Pk h1 h2 => this (b.length - k) k rfl Pk h1 h2
  intro n
  induction n with
  | zero =>
    intro k hlen Pk _ _
    have hdrop : b.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdrop]; simp [seqInsertAux]
  | succ n ih =>
    intro k hlen Pk hP_sub hPk_only
    have hk_lt : k < b.length := by omega
    have hdrop_eq : b.drop k = b[k] :: b.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    rw [hdrop_eq]
    simp only [seqInsertAux, List.map_cons]
    -- Show ptHeight M Pk b[k] = ptHeight M P b[k]!
    have hbk_mem : b[k] ∈ @List.toFinset α (Classical.decEq α) b :=
      (@List.mem_toFinset α (Classical.decEq α) b b[k]).mpr (List.getElem_mem hk_lt)
    have hbk_nonloop : b[k] ∉ M.cl ∅ := M.not_mem_cl_empty_of_isIndep hb.2.1.2.1 hbk_mem
    have hge : ptHeight M P b[k] ≤ ptHeight M Pk b[k] := M.ptHeight_mono_prefix hP_sub hbk_nonloop
    have hle : ptHeight M Pk b[k] ≤ ptHeight M P b[k] := by
      by_cases hpos : 0 < ptHeight M Pk b[k]
      · have hmem : b[k] ∈ levelFlat M Pk (ptHeight M Pk b[k]) :=
          M.mem_levelFlat_ptHeight_of_pos Pk hpos
        have hsub_cl : levelPts Pk (ptHeight M Pk b[k]) ⊆
            levelFlat M P (ptHeight M Pk b[k]) ∪ {x : α | x ∈ b.take k} := by
          rintro z ⟨p, hpPk, htp, rfl⟩
          rcases hPk_only p hpPk with hpP | hptake
          · exact Or.inl (M.subset_cl _ ⟨p, hpP, htp, rfl⟩)
          · exact Or.inr hptake
        have hmem2 : b[k] ∈ M.cl (levelFlat M P (ptHeight M Pk b[k]) ∪ {x : α | x ∈ b.take k}) :=
          M.cl_mono hsub_cl hmem
        exact (M.adapted_basis_span_iff P hb hloc hk_lt hpos).mp hmem2
      · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg P b[k])
    have hht_eq : ptHeight M Pk b[k] = ptHeight M P b[k] := le_antisymm hle hge
    have hrec := ih (k + 1) (by omega) ((b[k], ptHeight M Pk b[k] + g) :: Pk)
      (fun p hp => List.mem_cons_of_mem _ (hP_sub p hp))
      (fun p hp => by
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hpPk
        · right
          have htake_k1 : b.take (k + 1) = b.take k ++ [b[k]] := List.take_succ_eq_append_getElem hk_lt
          change b[k] ∈ b.take (k + 1)
          rw [htake_k1]
          exact List.mem_append_right _ List.mem_cons_self
        · rcases hPk_only p hpPk with hpP | hptake
          · exact Or.inl hpP
          · right
            have htake_k1 : b.take (k + 1) = b.take k ++ [b[k]] := List.take_succ_eq_append_getElem hk_lt
            rw [htake_k1]; exact List.mem_append_left _ hptake)
    rw [hht_eq] at hrec ⊢
    exact ⟨congrArg (ptHeight M P b[k] :: ·) hrec.1,
           congrArg ((ptHeight M P b[k] + g) :: ·) hrec.2⟩

/-- Helper for `(3) → (2)`: if a single positive gain `g > 0` makes `seqLabels M P g b`
    nonincreasing, then `seqHeights M P g b = b.map (ptHeight M P)`. -/
lemma seqHeights_eq_ptHeights_of_nonincreasing (P : List (α × ℝ)) {b : List α}
    (hnonloop : ∀ x ∈ b, x ∉ M.cl ∅) {g : ℝ}
    (hpair : (seqLabels M P g b).Pairwise (fun u v => v ≤ u)) :
    seqHeights M P g b = b.map (ptHeight M P) := by
  -- Extract prefix evolution: at step j, prefix P_j adds (b[i], h_i + g) for i < j!
  -- Prove by strong induction on j that h_j = ptHeight M P b[j] (and h_j is nonincreasing)!
  have hlen_h : ∀ (Q : List (α × ℝ)) (l : List α), (seqInsertAux M Q g l).2.1.length = l.length := by
    intro Q l; induction l generalizing Q with
    | nil => rfl
    | cons _ _ ih => simp [seqInsertAux, ih]
  have hlen_u : ∀ (Q : List (α × ℝ)) (l : List α), (seqInsertAux M Q g l).2.2.length = l.length := by
    intro Q l; induction l generalizing Q with
    | nil => rfl
    | cons _ _ ih => simp [seqInsertAux, ih]
  have hlabels_eq : ∀ (Q : List (α × ℝ)) (l : List α),
      (seqInsertAux M Q g l).2.2 = (seqInsertAux M Q g l).2.1.map (· + g) := by
    intro Q l; induction l generalizing Q with
    | nil => rfl
    | cons _ _ ih => simp [seqInsertAux, ih]
  -- Track the prefix P_k after k steps of seqInsertAux
  let prefStep : ℕ → List (α × ℝ) := fun k => (seqInsertAux M P g (b.take k)).1
  have hstep_split : ∀ (Q : List (α × ℝ)) (l₁ l₂ : List α),
      seqInsertAux M Q g (l₁ ++ l₂) =
        let r₁ := seqInsertAux M Q g l₁
        let r₂ := seqInsertAux M r₁.1 g l₂
        (r₂.1, r₁.2.1 ++ r₂.2.1, r₁.2.2 ++ r₂.2.2) := by
    intro Q l₁ l₂
    induction l₁ generalizing Q with
    | nil => simp [seqInsertAux]
    | cons x xs ih =>
      simp only [List.cons_append, seqInsertAux, ih]
  have hP_sub_pref : ∀ k : ℕ, ∀ p ∈ P, p ∈ prefStep k := by
    intro k
    suffices ∀ (Q : List (α × ℝ)) (l : List α), ∀ p ∈ Q, p ∈ (seqInsertAux M Q g l).1 from
      this P (b.take k)
    intro Q l
    induction l generalizing Q with
    | nil => intro p hp; exact hp
    | cons x xs ih =>
      intro p hp
      exact ih ((x, ptHeight M Q x + g) :: Q) p (List.mem_cons_of_mem _ hp)
  have hpref_mem : ∀ (k : ℕ) (p : α × ℝ), p ∈ prefStep k →
      p ∈ P ∨ ∃ i < k, ∃ hi : i < b.length, p = (b[i], (seqHeights M P g b)[i]'(by
        unfold seqHeights; rw [hlen_h]; exact hi) + g) := by
    intro k
    induction k with
    | zero => intro p hp; left; simpa [prefStep, seqInsertAux] using hp
    | succ k ih =>
      intro p hp
      by_cases hk : k < b.length
      · have htk : b.take (k + 1) = b.take k ++ [b[k]] := List.take_succ_eq_append_getElem hk
        have hpk_eq : prefStep (k + 1) =
            (b[k], ptHeight M (prefStep k) b[k] + g) :: prefStep k := by
          dsimp only [prefStep]
          rw [htk, hstep_split]
          simp [seqInsertAux]
        have hh_k : (seqHeights M P g b)[k]'(by unfold seqHeights; rw [hlen_h]; exact hk) =
            ptHeight M (prefStep k) b[k] := by
          have hb_split : b = b.take k ++ (b[k] :: b.drop (k + 1)) := by
            rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
          unfold seqHeights
          have h1 := hstep_split P (b.take k) (b[k] :: b.drop (k + 1))
          rw [← hb_split] at h1
          have h2 : (seqInsertAux M P g b).2.1 =
              (seqInsertAux M P g (b.take k)).2.1 ++
                (ptHeight M (prefStep k) b[k] ::
                  (seqInsertAux M ((b[k], ptHeight M (prefStep k) b[k] + g) :: prefStep k) g
                    (b.drop (k + 1))).2.1) := by
            rw [h1]; simp [seqInsertAux, prefStep]
          have hlen_tk : (seqInsertAux M P g (b.take k)).2.1.length = k := by
            rw [hlen_h, List.length_take]; omega
          simp_rw [h2]
          rw [List.getElem_append_right (by omega)]
          simp [hlen_tk]
        rw [hpk_eq, List.mem_cons] at hp
        rcases hp with rfl | hpk
        · right; exact ⟨k, Nat.lt_succ_self k, hk, by rw [hh_k]⟩
        · rcases ih p hpk with hP | ⟨i, hik, hib, heq⟩
          · exact Or.inl hP
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hik, hib, heq⟩
      · have htk : b.take (k + 1) = b.take k := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        dsimp only [prefStep] at hp
        rw [htk] at hp
        rcases ih p hp with hP | ⟨i, hik, hib, heq⟩
        · exact Or.inl hP
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hik, hib, heq⟩
  have hh_at : ∀ (k : ℕ) (hk : k < b.length),
      (seqHeights M P g b)[k]'(by unfold seqHeights; rw [hlen_h]; exact hk) =
        ptHeight M (prefStep k) b[k] := by
    intro k hk
    have hb_split : b = b.take k ++ (b[k] :: b.drop (k + 1)) := by
      rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
    unfold seqHeights
    have h1 := hstep_split P (b.take k) (b[k] :: b.drop (k + 1))
    rw [← hb_split] at h1
    have h2 : (seqInsertAux M P g b).2.1 =
        (seqInsertAux M P g (b.take k)).2.1 ++
          (ptHeight M (prefStep k) b[k] ::
            (seqInsertAux M ((b[k], ptHeight M (prefStep k) b[k] + g) :: prefStep k) g
              (b.drop (k + 1))).2.1) := by
      rw [h1]; simp [seqInsertAux, prefStep]
    have hlen_tk : (seqInsertAux M P g (b.take k)).2.1.length = k := by
      rw [hlen_h, List.length_take]; omega
    simp_rw [h2]
    rw [List.getElem_append_right (by omega)]
    simp [hlen_tk]
  have hh_pair : (seqHeights M P g b).Pairwise (fun x y => y ≤ x) := by
    unfold seqLabels at hpair
    rw [hlabels_eq] at hpair
    rw [List.pairwise_map] at hpair
    exact hpair.imp (fun h => by linarith)
  -- Strong induction on k: (seqHeights M P g b)[k] = ptHeight M P b[k]!
  have hh_eq_pt : ∀ (k : ℕ) (hk : k < b.length),
      (seqHeights M P g b)[k]'(by unfold seqHeights; rw [hlen_h]; exact hk) = ptHeight M P b[k] := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rw [hh_at k hk]
      have hnl : b[k] ∉ M.cl ∅ := hnonloop b[k] (List.getElem_mem hk)
      apply le_antisymm _ (M.ptHeight_mono_prefix (hP_sub_pref k) hnl)
      by_cases hpos : 0 < ptHeight M (prefStep k) b[k]
      · set t := ptHeight M (prefStep k) b[k]
        have hmem : b[k] ∈ levelFlat M (prefStep k) t := M.mem_levelFlat_ptHeight_of_pos _ hpos
        -- Every point in levelPts (prefStep k) t lies in levelFlat M P t!
        have hsub : levelPts (prefStep k) t ⊆ levelFlat M P t := by
          rintro z ⟨p, hpPref, htp, rfl⟩
          rcases hpref_mem k p hpPref with hpP | ⟨i, hik, hib, rfl⟩
          · exact M.subset_cl _ ⟨p, hpP, htp, rfl⟩
          · -- i < k, so h_i ≥ h_k = t, and by IH h_i = ptHeight M P b[i], so b[i] ∈ levelFlat M P t!
            have hge_hi : (seqHeights M P g b)[k]'(by unfold seqHeights; rw [hlen_h]; exact hk) ≤
                (seqHeights M P g b)[i]'(by unfold seqHeights; rw [hlen_h]; exact hib) :=
              (List.pairwise_iff_getElem.mp hh_pair) i k
                (by unfold seqHeights; rw [hlen_h]; exact hib)
                (by unfold seqHeights; rw [hlen_h]; exact hk) hik
            rw [hh_at k hk, ih i hik hib] at hge_hi
            have hnl_i : b[i] ∉ M.cl ∅ := hnonloop b[i] (List.getElem_mem hib)
            exact (M.mem_levelFlat_iff_le_ptHeight P hnl_i hpos).mpr hge_hi
        have hmemP : b[k] ∈ levelFlat M P t := by
          have := M.cl_mono hsub hmem
          rwa [show M.cl (levelFlat M P t) = levelFlat M P t from M.cl_idem _] at this
        exact (M.mem_levelFlat_iff_le_ptHeight P hnl hpos).mp hmemP
      · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg P b[k])
  apply List.ext_getElem
  · unfold seqHeights; rw [hlen_h, List.length_map]
  · intro i h1 h2
    rw [List.getElem_map]
    exact hh_eq_pt i (by rwa [List.length_map] at h2)

end LevelAndHeight

end FiniteRankMatroid

/-- **Compared Theorem 8 (Exact Local Modularity Criterion)**
    Fix any finite-rank matroid `M`, finite positively-labeled prefix `P`, and flat `B`
    (not assumed globally modular). The following three conditions are equivalent:
    1. `∀ t > 0, D(B, F_t) = ρ(B ∩ F_t)` (local modularity at every positive level);
    2. There exists a duplicate-free basis `b` of `B` with nonincreasing individual heights
       `ptHeight M P` whose sum equals `flatPrice M P B`;
    3. There exists a duplicate-free basis `b` of `B` such that for every `g > 0`, sequential
       insertion gives nonincreasing labels `seqLabels M P g b` and recomputed height sum
       `(seqHeights M P g b).sum = flatPrice M P B`. -/
theorem local_modularity_criterion
    {α : Type*} (M : FiniteRankMatroid α) (P : List (α × ℝ)) (B : Set α) :
    ((∀ t : ℝ, 0 < t → M.rankDrop B (levelFlat M P t) = M.rank (B ∩ levelFlat M P t)) ↔
     (∃ b : List α, b.Nodup ∧ M.IsBasis B (@List.toFinset α (Classical.decEq α) b) ∧
       b.Pairwise (fun x y => ptHeight M P y ≤ ptHeight M P x) ∧
       (b.map (ptHeight M P)).sum = flatPrice M P B)) ∧
    ((∀ t : ℝ, 0 < t → M.rankDrop B (levelFlat M P t) = M.rank (B ∩ levelFlat M P t)) ↔
     (∃ b : List α, b.Nodup ∧ M.IsBasis B (@List.toFinset α (Classical.decEq α) b) ∧
       ∀ g : ℝ, 0 < g →
         (seqLabels M P g b).Pairwise (fun u v => v ≤ u) ∧
         (seqHeights M P g b).sum = flatPrice M P B)) := by
  classical
  have h12 : (∀ t : ℝ, 0 < t → M.rankDrop B (levelFlat M P t) = M.rank (B ∩ levelFlat M P t)) ↔
      (∃ b : List α, b.Nodup ∧ M.IsBasis B (@List.toFinset α (Classical.decEq α) b) ∧
        b.Pairwise (fun x y => ptHeight M P y ≤ ptHeight M P x) ∧
        (b.map (ptHeight M P)).sum = flatPrice M P B) := by
    constructor
    · intro hloc
      obtain ⟨b, hb⟩ := M.exists_adapted_basis P B
      refine ⟨b, hb.1, hb.2.1, hb.2.2.1, ?_⟩
      have hsum_eq : (b.map (ptHeight M P)).sum =
          ∑ x ∈ @List.toFinset α (Classical.decEq α) b, ptHeight M P x := by
        rw [← List.sum_toFinset _ hb.1]
      rw [hsum_eq, M.sum_ptHeight_eq_integral_count P hb.2.1]
      unfold flatPrice
      refine stepIntegral_congr (ptLabels P) (fun t _ htpos => ?_)
      have hbas := hb.2.2.2 t htpos
      rw [← hbas.2.1, hbas.2.2, hloc t htpos]
    · rintro ⟨b, hnodup, hbas, _, hsum⟩
      have hsum_fin : ∑ x ∈ @List.toFinset α (Classical.decEq α) b, ptHeight M P x =
          flatPrice M P B := by
        rw [List.sum_toFinset _ hnodup]
        exact hsum
      rw [M.sum_ptHeight_eq_integral_count P hbas] at hsum_fin
      unfold flatPrice at hsum_fin
      -- For every t ∈ ptLabels P with t > 0, count(t) ≤ rank(B ∩ F_t) ≤ rankDrop(B, F_t);
      -- since the staircase integral of the nonnegative difference is 0, equality holds at every t ∈ ptLabels P!
      have heq_lbl : ∀ t ∈ ptLabels P, 0 < t →
          M.rankDrop B (levelFlat M P t) = M.rank (B ∩ levelFlat M P t) := by
        intro t htL htpos
        have hle1 := M.card_filter_le_rank_inter P hbas t
        have hle2 := M.rank_inter_le_rankDrop B (levelFlat M P t)
        by_contra hne
        have hlt : ((@Finset.filter α (fun x => x ∈ levelFlat M P t)
            (fun _ => Classical.propDecidable _)
            (@List.toFinset α (Classical.decEq α) b)).card : ℝ) <
            (M.rankDrop B (levelFlat M P t) : ℝ) := by
          exact_mod_cast (show _ < _ by omega)
        have hdiff_pos : 0 < stepIntegral (ptLabels P) (fun s =>
            (M.rankDrop B (levelFlat M P s) : ℝ) -
              ((@Finset.filter α (fun x => x ∈ levelFlat M P s)
                (fun _ => Classical.propDecidable _)
                (@List.toFinset α (Classical.decEq α) b)).card : ℝ)) :=
          stepIntegral_pos_of_mem (ptLabels P) _
            (fun s _ _ => by
              have h1 := M.card_filter_le_rank_inter P hbas s
              have h2 := M.rank_inter_le_rankDrop B (levelFlat M P s)
              have h3 : ((@Finset.filter α (fun x => x ∈ levelFlat M P s)
                  (fun _ => Classical.propDecidable _)
                  (@List.toFinset α (Classical.decEq α) b)).card : ℝ) ≤
                  (M.rankDrop B (levelFlat M P s) : ℝ) := by exact_mod_cast le_trans h1 h2
              linarith)
            htL htpos (by linarith)
        rw [stepIntegral_sub] at hdiff_pos
        linarith
      -- Extend from t ∈ ptLabels P to arbitrary t > 0 via constancy of levelFlat between breakpoints!
      intro t htpos
      by_cases habove : ∀ s ∈ ptLabels P, s < t
      · rw [M.levelFlat_eq_cl_empty_above P habove, M.rankDrop_cl_right, M.rankDrop_empty_right]
        have hle : M.rank (B ∩ M.cl ∅) ≤ M.rank (M.cl ∅) := M.rank_mono Set.inter_subset_right
        rw [M.rank_cl, M.rank_empty] at hle
        omega
      · push Not at habove
        classical
        let Tset : Finset ℝ := (ptLabels P).filter (fun s => t ≤ s)
        have hTne : Tset.Nonempty := by
          obtain ⟨s, hs, hts⟩ := habove
          exact ⟨s, Finset.mem_filter.mpr ⟨hs, hts⟩⟩
        let t' : ℝ := Tset.min' hTne
        have ht'_mem := Finset.min'_mem Tset hTne
        have ht'_lbl : t' ∈ ptLabels P := (Finset.mem_filter.mp ht'_mem).1
        have ht_le_t' : t ≤ t' := (Finset.mem_filter.mp ht'_mem).2
        have hFt_eq : levelFlat M P t = levelFlat M P t' :=
          M.levelFlat_const_between P ht_le_t' (fun s hs hts =>
            Finset.min'_le Tset s (Finset.mem_filter.mpr ⟨hs, hts⟩))
        rw [hFt_eq]
        exact heq_lbl t' ht'_lbl (lt_of_lt_of_le htpos ht_le_t')
  refine ⟨h12, ?_⟩
  constructor
  · intro hloc
    obtain ⟨b, hb⟩ := M.exists_adapted_basis P B
    have hsum_eq : (b.map (ptHeight M P)).sum = flatPrice M P B := by
      rw [← List.sum_toFinset _ hb.1, M.sum_ptHeight_eq_integral_count P hb.2.1]
      unfold flatPrice
      refine stepIntegral_congr (ptLabels P) (fun t _ htpos => ?_)
      have hbas := hb.2.2.2 t htpos
      rw [← hbas.2.1, hbas.2.2, hloc t htpos]
    refine ⟨b, hb.1, hb.2.1, fun g hg => ?_⟩
    obtain ⟨hh, hu⟩ := M.seqInsert_of_adapted_basis P hb hloc hg
    refine ⟨?_, by rw [hh, hsum_eq]⟩
    rw [hu, List.pairwise_map]
    exact hb.2.2.1.imp (fun h => by linarith)
  · rintro ⟨b, hnodup, hbas, hseq⟩
    obtain ⟨hpair1, hsum1⟩ := hseq 1 (by norm_num)
    have hnl : ∀ x ∈ b, x ∉ M.cl ∅ := fun x hx =>
      M.not_mem_cl_empty_of_isIndep hbas.2.1 ((@List.mem_toFinset α (Classical.decEq α) b x).mpr hx)
    have hh_eq := M.seqHeights_eq_ptHeights_of_nonincreasing P hnl hpair1
    have hpair_h : b.Pairwise (fun x y => ptHeight M P y ≤ ptHeight M P x) := by
      have hlabels_eq : ∀ (Q : List (α × ℝ)) (l : List α),
          (seqInsertAux M Q 1 l).2.2 = (seqInsertAux M Q 1 l).2.1.map (· + 1) := by
        intro Q l; induction l generalizing Q with
        | nil => rfl
        | cons _ _ ih => simp [seqInsertAux, ih]
      unfold seqLabels at hpair1
      rw [hlabels_eq] at hpair1
      change (seqHeights M P 1 b |>.map (· + 1)).Pairwise _ at hpair1
      rw [hh_eq, List.map_map, List.pairwise_map] at hpair1
      exact hpair1.imp (fun h => by dsimp only [Function.comp_apply] at h; linarith)
    rw [hh_eq] at hsum1
    exact h12.mpr ⟨b, hnodup, hbas, hpair_h, hsum1⟩

lemma uniform34_rank_empty :
    min 3 (@Finset.filter (Fin 4) (fun z => z ∈ (∅ : Set (Fin 4))) (fun _ => Classical.propDecidable _) Finset.univ).card = 0 := by
  have h : @Finset.filter (Fin 4) (fun z => z ∈ (∅ : Set (Fin 4))) (fun _ => Classical.propDecidable _) Finset.univ = ∅ :=
    @Finset.filter_false_of_mem _ _ (fun _ => Classical.propDecidable _) Finset.univ (fun _ _ => Set.notMem_empty _)
  rw [h, Finset.card_empty, Nat.min_zero]

lemma uniform34_rank_mono :
    ∀ ⦃X Y : Set (Fin 4)⦄, X ⊆ Y →
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ X) (fun _ => Classical.propDecidable _) Finset.univ).card ≤
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ Y) (fun _ => Classical.propDecidable _) Finset.univ).card :=
  fun _ _ hXY => min_le_min_left 3 (Finset.card_le_card (fun z hz =>
    (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)).mpr
      ⟨Finset.mem_univ z, hXY ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)).mp hz).2⟩))

lemma uniform34_rank_submod :
    ∀ X Y : Set (Fin 4),
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ X ∪ Y) (fun _ => Classical.propDecidable _) Finset.univ).card +
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ X ∩ Y) (fun _ => Classical.propDecidable _) Finset.univ).card ≤
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ X) (fun _ => Classical.propDecidable _) Finset.univ).card +
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ Y) (fun _ => Classical.propDecidable _) Finset.univ).card := by
  intro X Y
  let sX := @Finset.filter (Fin 4) (fun z => z ∈ X) (fun _ => Classical.propDecidable _) Finset.univ
  let sY := @Finset.filter (Fin 4) (fun z => z ∈ Y) (fun _ => Classical.propDecidable _) Finset.univ
  have hu : @Finset.filter (Fin 4) (fun z => z ∈ X ∪ Y) (fun _ => Classical.propDecidable _) Finset.univ = sX ∪ sY := by
    apply Finset.ext; intro z
    rw [Finset.mem_union, @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
    exact ⟨fun h => h.2.elim (fun hx => Or.inl ⟨h.1, hx⟩) (fun hy => Or.inr ⟨h.1, hy⟩), fun h => h.elim (fun hx => ⟨hx.1, Or.inl hx.2⟩) (fun hy => ⟨hy.1, Or.inr hy.2⟩)⟩
  have hi : @Finset.filter (Fin 4) (fun z => z ∈ X ∩ Y) (fun _ => Classical.propDecidable _) Finset.univ = sX ∩ sY := by
    apply Finset.ext; intro z
    rw [Finset.mem_inter, @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩, fun h => ⟨h.1.1, ⟨h.1.2, h.2.2⟩⟩⟩
  change min 3 (@Finset.filter (Fin 4) (fun z => z ∈ X ∪ Y) (fun _ => Classical.propDecidable _) Finset.univ).card +
    min 3 (@Finset.filter (Fin 4) (fun z => z ∈ X ∩ Y) (fun _ => Classical.propDecidable _) Finset.univ).card ≤ min 3 sX.card + min 3 sY.card
  rw [hu, hi]; have hcard := Finset.card_union_add_card_inter sX sY
  have h1 : (sX ∩ sY).card ≤ sX.card := Finset.card_le_card Finset.inter_subset_left
  have h2 : (sX ∩ sY).card ≤ sY.card := Finset.card_le_card Finset.inter_subset_right
  rcases Nat.le_total 3 sX.card with ha | ha <;> rcases Nat.le_total 3 sY.card with hb | hb
  · rw [Nat.min_eq_left ha, Nat.min_eq_left hb]; exact Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  · rw [Nat.min_eq_left ha, Nat.min_eq_right hb]; exact Nat.add_le_add (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _) h2)
  · rw [Nat.min_eq_right ha, Nat.min_eq_left hb, Nat.add_comm sX.card 3]; exact Nat.add_le_add (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _) h1)
  · rw [Nat.min_eq_right ha, Nat.min_eq_right hb, ← hcard]; exact Nat.add_le_add (Nat.min_le_right _ _) (Nat.min_le_right _ _)

lemma uniform34_rank_card_le :
    ∀ s : Finset (Fin 4),
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ (s : Set (Fin 4))) (fun _ => Classical.propDecidable _) Finset.univ).card ≤ s.card := by
  intro s
  have h : @Finset.filter (Fin 4) (fun z => z ∈ (s : Set (Fin 4))) (fun _ => Classical.propDecidable _) Finset.univ = s := by
    ext z; simp
  rw [h]
  exact Nat.min_le_right 3 s.card

lemma uniform34_rank_finite_witness :
    ∀ X : Set (Fin 4), ∃ s : Finset (Fin 4), (s : Set (Fin 4)) ⊆ X ∧
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ (s : Set (Fin 4))) (fun _ => Classical.propDecidable _) Finset.univ).card =
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ X) (fun _ => Classical.propDecidable _) Finset.univ).card := by
  intro X
  let sX := @Finset.filter (Fin 4) (fun z => z ∈ X) (fun _ => Classical.propDecidable _) Finset.univ
  refine ⟨sX, fun z hz => by simpa [sX] using hz, ?_⟩
  have h : @Finset.filter (Fin 4) (fun z => z ∈ (sX : Set (Fin 4))) (fun _ => Classical.propDecidable _) Finset.univ = sX := by
    ext z; simp [sX]
  rw [h]

/-- Uniform rank-3 matroid `U_{3, 4}` on `Fin 4`: `rank X = min 3 |X|`. -/
noncomputable def uniform34 : FiniteRankMatroid (Fin 4) :=
  ⟨fun X => min 3 (@Finset.filter (Fin 4) (fun z => z ∈ X) (fun _ => Classical.propDecidable _) Finset.univ).card,
   uniform34_rank_empty, uniform34_rank_mono, uniform34_rank_submod,
   uniform34_rank_card_le, uniform34_rank_finite_witness⟩

/-- Non-modular boundary example in `U_{3, 4}`: flat `B = {0, 1}` against `P = [(2, 1), (3, 1)]`
    has `flatPrice = 1` while both points of `B` have height `0`, violating local modularity. -/
theorem uniform_3_4_nonmodular_boundary :
    let B : Set (Fin 4) := {0, 1}
    let P : List (Fin 4 × ℝ) := [(2, 1), (3, 1)]
    uniform34.IsFlat B ∧
    flatPrice uniform34 P B = 1 ∧
    ptHeight uniform34 P 0 = 0 ∧
    ptHeight uniform34 P 1 = 0 ∧
    ¬ (∀ t : ℝ, 0 < t → uniform34.rankDrop B (levelFlat uniform34 P t) =
        uniform34.rank (B ∩ levelFlat uniform34 P t)) := by
  classical
  dsimp only
  have hcard_pair : ∀ (a b : Fin 4), a ≠ b → uniform34.rank ({a, b} : Set (Fin 4)) = 2 := by
    intro a b hab
    have h : @Finset.filter (Fin 4) (fun z => z ∈ ({a, b} : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ = {a, b} := by
      ext z; simp
    change min 3 (@Finset.filter (Fin 4) (fun z => z ∈ ({a, b} : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ).card = 2
    rw [h, Finset.card_pair hab]; rfl
  have hB_rank : uniform34.rank ({0, 1} : Set (Fin 4)) = 2 := hcard_pair 0 1 (by decide)
  have hB_flat : uniform34.IsFlat ({0, 1} : Set (Fin 4)) := by
    apply Set.Subset.antisymm _ (uniform34.subset_cl _)
    intro x hx
    show x ∈ ({0, 1} : Set (Fin 4))
    by_contra hnot
    have hx0 : x ≠ 0 := fun h => hnot (by simp [h])
    have hx1 : x ≠ 1 := fun h => hnot (by simp [h])
    have h3 : uniform34.rank (insert x ({0, 1} : Set (Fin 4))) = 3 := by
      have h : @Finset.filter (Fin 4) (fun z => z ∈ insert x ({0, 1} : Set (Fin 4)))
          (fun _ => Classical.propDecidable _) Finset.univ = {x, 0, 1} := by ext z; simp
      have hc : ({x, 0, 1} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx0, hx1]), Finset.card_pair (by decide)]
      change min 3 (@Finset.filter (Fin 4) (fun z => z ∈ insert x ({0, 1} : Set (Fin 4)))
          (fun _ => Classical.propDecidable _) Finset.univ).card = 3
      rw [h, hc]; rfl
    have hx' : uniform34.rank (insert x ({0, 1} : Set (Fin 4))) = uniform34.rank ({0, 1} : Set (Fin 4)) := hx
    omega
  have hP_pts1 : levelPts ([(2, (1 : ℝ)), (3, 1)] : List (Fin 4 × ℝ)) 1 = ({2, 3} : Set (Fin 4)) := by
    ext z; simp only [levelPts, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl | rfl, _, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨(2, 1), Or.inl rfl, le_refl 1, rfl⟩
      · exact ⟨(3, 1), Or.inr rfl, le_refl 1, rfl⟩
  have h23_flat : uniform34.IsFlat ({2, 3} : Set (Fin 4)) := by
    apply Set.Subset.antisymm _ (uniform34.subset_cl _)
    intro x hx
    show x ∈ ({2, 3} : Set (Fin 4))
    by_contra hnot
    have hx2 : x ≠ 2 := fun h => hnot (by simp [h])
    have hx3 : x ≠ 3 := fun h => hnot (by simp [h])
    have h3 : uniform34.rank (insert x ({2, 3} : Set (Fin 4))) = 3 := by
      have h : @Finset.filter (Fin 4) (fun z => z ∈ insert x ({2, 3} : Set (Fin 4)))
          (fun _ => Classical.propDecidable _) Finset.univ = {x, 2, 3} := by ext z; simp
      have hc : ({x, 2, 3} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx2, hx3]), Finset.card_pair (by decide)]
      change min 3 (@Finset.filter (Fin 4) (fun z => z ∈ insert x ({2, 3} : Set (Fin 4)))
          (fun _ => Classical.propDecidable _) Finset.univ).card = 3
      rw [h, hc]; rfl
    have hx' : uniform34.rank (insert x ({2, 3} : Set (Fin 4))) = uniform34.rank ({2, 3} : Set (Fin 4)) := hx
    have hr23 := hcard_pair 2 3 (by decide)
    omega
  have hF1 : levelFlat uniform34 ([(2, (1 : ℝ)), (3, 1)] : List (Fin 4 × ℝ)) 1 = ({2, 3} : Set (Fin 4)) := by
    unfold levelFlat; rw [hP_pts1, h23_flat]
  have hU_rank : uniform34.rank (({0, 1} : Set (Fin 4)) ∪ ({2, 3} : Set (Fin 4))) = 3 := by
    have h : @Finset.filter (Fin 4) (fun z => z ∈ ({0, 1} : Set (Fin 4)) ∪ ({2, 3} : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ = Finset.univ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases z <;> simp
    change min 3 (@Finset.filter (Fin 4) (fun z => z ∈ ({0, 1} : Set (Fin 4)) ∪ ({2, 3} : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ).card = 3
    rw [h]; simp
  have hdrop1 : uniform34.rankDrop ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) = 1 := by
    unfold FiniteRankMatroid.rankDrop
    rw [hB_rank, hcard_pair 2 3 (by decide), hU_rank]
  have hlbls : ptLabels ([(2, (1 : ℝ)), (3, 1)] : List (Fin 4 × ℝ)) = {1} := by
    ext t; rw [mem_ptLabels_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl | rfl, rfl⟩ <;> rfl
    · rintro rfl; exact ⟨(2, 1), Or.inl rfl, rfl⟩
  have hprice : flatPrice uniform34 ([(2, (1 : ℝ)), (3, 1)] : List (Fin 4 × ℝ)) ({0, 1} : Set (Fin 4)) = 1 := by
    unfold flatPrice stepIntegral
    rw [hlbls, posLevels_singleton_pos (by norm_num : (0 : ℝ) < 1)]
    simp [staircaseSum, hF1, hdrop1]
  have h0_not : (0 : Fin 4) ∉ ({2, 3} : Set (Fin 4)) := by simp
  have h1_not : (1 : Fin 4) ∉ ({2, 3} : Set (Fin 4)) := by simp
  have hht0 : ptHeight uniform34 ([(2, (1 : ℝ)), (3, 1)] : List (Fin 4 × ℝ)) 0 = 0 := by
    simp [ptHeight, hF1, h0_not]
  have hht1 : ptHeight uniform34 ([(2, (1 : ℝ)), (3, 1)] : List (Fin 4 × ℝ)) 1 = 0 := by
    simp [ptHeight, hF1, h1_not]
  have hnot_loc : ¬ (∀ t : ℝ, 0 < t → uniform34.rankDrop ({0, 1} : Set (Fin 4))
      (levelFlat uniform34 ([(2, (1 : ℝ)), (3, 1)] : List (Fin 4 × ℝ)) t) =
      uniform34.rank (({0, 1} : Set (Fin 4)) ∩
        levelFlat uniform34 ([(2, (1 : ℝ)), (3, 1)] : List (Fin 4 × ℝ)) t)) := by
    intro h
    have h1 := h 1 (by norm_num)
    rw [hF1, hdrop1] at h1
    have hemp : ({0, 1} : Set (Fin 4)) ∩ ({2, 3} : Set (Fin 4)) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, h23⟩ <;> simp at h23
    rw [hemp, uniform34.rank_empty] at h1
    omega
  exact ⟨hB_flat, hprice, hht0, hht1, hnot_loc⟩

end ModularFlatPacking
