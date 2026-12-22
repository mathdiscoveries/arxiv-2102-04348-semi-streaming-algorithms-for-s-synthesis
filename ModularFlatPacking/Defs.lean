/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Finite-Rank Matroids, Modular Flats, Packings, and Fractional Benchmarks

Core definitions and elementary theory of finite-rank matroids on arbitrary (possibly infinite)
ground sets, specified by a normalized, monotone, submodular, cardinal-bounded rank function
attained on finite subsets:
- closure `cl`, flats `IsFlat`, independence `IsIndep`, bases `IsBasis`,
- rank drop `rankDrop B F = ρ(B) + ρ(F) - ρ(B ∪ F)`, modular flats `IsModularFlat`,
- block packings `IsPacking` and fractional benchmark constraints `IsFractionalPacking`,
- basis extension, nested bases for chains, and fractional feasibility of every packing indicator.
-/

@[expose] public section

namespace ModularFlatPacking

open Finset

/-- A finite-rank matroid on an arbitrary (possibly infinite) ground set `α`, specified by its
    rank function `rank : Set α → ℕ` (normalized, monotone, submodular, bounded by cardinality
    on finite sets, and attained on finite subsets). -/
structure FiniteRankMatroid (α : Type*) where
  rank : Set α → ℕ
  rank_empty : rank ∅ = 0
  rank_mono : ∀ ⦃X Y : Set α⦄, X ⊆ Y → rank X ≤ rank Y
  rank_submod : ∀ X Y : Set α, rank (X ∪ Y) + rank (X ∩ Y) ≤ rank X + rank Y
  rank_card_le : ∀ s : Finset α, rank (s : Set α) ≤ s.card
  rank_finite_witness : ∀ X : Set α, ∃ s : Finset α, (s : Set α) ⊆ X ∧ rank (s : Set α) = rank X

/-- Closure of `X` in `M`: all points of zero rank increment over `X`. -/
def FiniteRankMatroid.cl {α : Type*} (M : FiniteRankMatroid α) (X : Set α) : Set α :=
  {x : α | M.rank (insert x X) = M.rank X}

/-- A subset `F` is a flat of `M` when it equals its closure. -/
def FiniteRankMatroid.IsFlat {α : Type*} (M : FiniteRankMatroid α) (F : Set α) : Prop :=
  M.cl F = F

/-- A finite subset `s` is independent when its rank equals its cardinality. -/
def FiniteRankMatroid.IsIndep {α : Type*} (M : FiniteRankMatroid α) (s : Finset α) : Prop :=
  M.rank (s : Set α) = s.card

/-- A finite subset `s` is a basis of `B` when `s ⊆ B`, `s` is independent, and `ρ(s) = ρ(B)`. -/
def FiniteRankMatroid.IsBasis {α : Type*} (M : FiniteRankMatroid α) (B : Set α)
    (s : Finset α) : Prop :=
  (s : Set α) ⊆ B ∧ M.IsIndep s ∧ M.rank (s : Set α) = M.rank B

/-- Rank drop `D(B, F) = ρ(B) + ρ(F) - ρ(B ∪ F)` between two sets `B` and `F`. -/
def FiniteRankMatroid.rankDrop {α : Type*} (M : FiniteRankMatroid α) (B F : Set α) : ℕ :=
  M.rank B + M.rank F - M.rank (B ∪ F)

/-- A flat `B` is modular when `D(B, F) = ρ(B ∩ F)` for every flat `F`. -/
def FiniteRankMatroid.IsModularFlat {α : Type*} (M : FiniteRankMatroid α) (B : Set α) : Prop :=
  M.IsFlat B ∧ ∀ F : Set α, M.IsFlat F → M.rankDrop B F = M.rank (B ∩ F)

/-- A subset `I` of block indices is a packing when the rank of the union of its blocks equals
    the sum of their individual ranks. -/
def IsPacking {α ι : Type*} (M : FiniteRankMatroid α) (B : ι → Set α) (I : Finset ι) : Prop :=
  M.rank (⋃ e ∈ I, B e) = ∑ e ∈ I, M.rank (B e)

/-- A nonnegative fractional assignment `x : ι → ℝ` is feasible for the flat benchmark when
    `∑ e, D(B_e, F) * x_e ≤ ρ(F)` for every flat `F` of `M`. -/
def IsFractionalPacking {α ι : Type*} [Fintype ι] (M : FiniteRankMatroid α)
    (B : ι → Set α) (x : ι → ℝ) : Prop :=
  (∀ e : ι, 0 ≤ x e) ∧
  ∀ F : Set α, M.IsFlat F → ∑ e : ι, (M.rankDrop (B e) F : ℝ) * x e ≤ (M.rank F : ℝ)

namespace FiniteRankMatroid

section BasicMatroid

variable {α : Type*} (M : FiniteRankMatroid α)

lemma rank_singleton_le_one (x : α) : M.rank {x} ≤ 1 := by
  have h := M.rank_card_le ({x} : Finset α)
  simpa using h

lemma rank_union_le_add (X Y : Set α) : M.rank (X ∪ Y) ≤ M.rank X + M.rank Y := by
  have h := M.rank_submod X Y
  omega

lemma rankDrop_add_rank_union (B F : Set α) :
    M.rankDrop B F + M.rank (B ∪ F) = M.rank B + M.rank F := by
  have h := M.rank_union_le_add B F
  unfold FiniteRankMatroid.rankDrop
  omega

lemma rank_inter_le_rankDrop (B F : Set α) : M.rank (B ∩ F) ≤ M.rankDrop B F := by
  have h := M.rank_submod B F
  unfold FiniteRankMatroid.rankDrop
  omega

lemma rankDrop_le_left (B F : Set α) : M.rankDrop B F ≤ M.rank B := by
  have h := M.rank_mono (Set.subset_union_right (s := B) (t := F))
  unfold FiniteRankMatroid.rankDrop
  omega

lemma rankDrop_le_right (B F : Set α) : M.rankDrop B F ≤ M.rank F := by
  have h := M.rank_mono (Set.subset_union_left (s := B) (t := F))
  unfold FiniteRankMatroid.rankDrop
  omega

lemma rankDrop_empty_right (B : Set α) : M.rankDrop B ∅ = 0 := by
  simp [FiniteRankMatroid.rankDrop, M.rank_empty]

lemma rankDrop_self (B : Set α) : M.rankDrop B B = M.rank B := by
  unfold FiniteRankMatroid.rankDrop
  rw [Set.union_self]
  omega

lemma rankDrop_mono_right (B : Set α) {F₁ F₂ : Set α} (hF : F₁ ⊆ F₂) :
    M.rankDrop B F₁ ≤ M.rankDrop B F₂ := by
  have hsub := M.rank_submod (B ∪ F₁) F₂
  have hunion : (B ∪ F₁) ∪ F₂ = B ∪ F₂ := by
    ext x; simp only [Set.mem_union]; constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (hF h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  have hinter : F₁ ⊆ (B ∪ F₁) ∩ F₂ := fun x hx => ⟨Or.inr hx, hF hx⟩
  have hmono := M.rank_mono hinter
  rw [hunion] at hsub
  have h1 := M.rank_union_le_add B F₁
  have h2 := M.rank_union_le_add B F₂
  unfold FiniteRankMatroid.rankDrop
  omega

lemma rank_insert_le (x : α) (X : Set α) : M.rank (insert x X) ≤ M.rank X + 1 := by
  have h1 : insert x X = {x} ∪ X := Set.insert_eq x X
  rw [h1]
  have h2 := M.rank_union_le_add {x} X
  have h3 := M.rank_singleton_le_one x
  omega

lemma rank_insert_eq_or_succ (x : α) (X : Set α) :
    M.rank (insert x X) = M.rank X ∨ M.rank (insert x X) = M.rank X + 1 := by
  have h1 := M.rank_mono (Set.subset_insert x X)
  have h2 := M.rank_insert_le x X
  omega

lemma rank_insert_diminishing {X Y : Set α} (hXY : X ⊆ Y) (x : α) :
    M.rank (insert x Y) - M.rank Y ≤ M.rank (insert x X) - M.rank X := by
  have hsub := M.rank_submod (insert x X) Y
  have hunion : insert x X ∪ Y = insert x Y := by
    ext z; simp only [Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (hXY h)
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr h
  have hinter : X ⊆ insert x X ∩ Y := fun z hz => ⟨Or.inr hz, hXY hz⟩
  have hmono := M.rank_mono hinter
  rw [hunion] at hsub
  have hleX := M.rank_mono (Set.subset_insert x X)
  have hleY := M.rank_mono (Set.subset_insert x Y)
  omega

lemma rank_insert_eq_of_subset {X Y : Set α} (hXY : X ⊆ Y) {x : α}
    (hx : M.rank (insert x X) = M.rank X) : M.rank (insert x Y) = M.rank Y := by
  have hd := M.rank_insert_diminishing hXY x
  have hle := M.rank_mono (Set.subset_insert x Y)
  omega

lemma subset_cl (X : Set α) : X ⊆ M.cl X := by
  intro x hx
  show M.rank (insert x X) = M.rank X
  rw [Set.insert_eq_of_mem hx]

lemma cl_mono {X Y : Set α} (hXY : X ⊆ Y) : M.cl X ⊆ M.cl Y := by
  intro x hx
  exact M.rank_insert_eq_of_subset hXY hx

lemma rank_union_finset_subset_cl (X Y : Set α) (s : Finset α)
    (hs : (s : Set α) ⊆ M.cl X) : M.rank ((s : Set α) ∪ X ∪ Y) = M.rank (X ∪ Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have ha : a ∈ M.cl X := hs (by simp)
    have hs' : (s : Set α) ⊆ M.cl X := fun z hz => hs (by simp [hz])
    have heq : (↑(insert a s) : Set α) ∪ X ∪ Y = insert a ((s : Set α) ∪ X ∪ Y) := by
      ext z; simp [or_assoc]
    rw [heq]
    have hsub : X ⊆ (s : Set α) ∪ X ∪ Y := fun z hz => Or.inl (Or.inr hz)
    rw [M.rank_insert_eq_of_subset hsub ha, ih hs']

lemma rank_cl_union (X Y : Set α) : M.rank (M.cl X ∪ Y) = M.rank (X ∪ Y) := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs_sub, hs_rank⟩ := M.rank_finite_witness (M.cl X ∪ Y)
    let s₁ : Finset α := s.filter (fun x => x ∈ M.cl X)
    have hs₁_sub : (s₁ : Set α) ⊆ M.cl X := by
      intro z hz
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
    have hs_in : (s : Set α) ⊆ (s₁ : Set α) ∪ X ∪ Y := by
      intro z hz
      have hmem := hs_sub hz
      rcases hmem with hcl | hY
      · exact Or.inl (Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hz, hcl⟩)))
      · exact Or.inr hY
    calc M.rank (M.cl X ∪ Y) = M.rank (s : Set α) := hs_rank.symm
      _ ≤ M.rank ((s₁ : Set α) ∪ X ∪ Y) := M.rank_mono hs_in
      _ = M.rank (X ∪ Y) := M.rank_union_finset_subset_cl X Y s₁ hs₁_sub
  · exact M.rank_mono (Set.union_subset_union_left Y (M.subset_cl X))

lemma rank_cl (X : Set α) : M.rank (M.cl X) = M.rank X := by
  have h := M.rank_cl_union X ∅
  simpa using h

lemma rank_union_cl_right (X Y : Set α) : M.rank (X ∪ M.cl Y) = M.rank (X ∪ Y) := by
  rw [Set.union_comm, M.rank_cl_union, Set.union_comm]

lemma cl_idem (X : Set α) : M.cl (M.cl X) = M.cl X := by
  apply Set.Subset.antisymm
  · intro x hx
    show M.rank (insert x X) = M.rank X
    have h1 : insert x (M.cl X) = M.cl X ∪ {x} := by rw [Set.union_comm, Set.insert_eq]
    have h2 : insert x X = X ∪ {x} := by rw [Set.union_comm, Set.insert_eq]
    rw [h2, ← M.rank_cl_union X {x}, ← h1, hx, M.rank_cl]
  · exact M.subset_cl (M.cl X)

lemma isFlat_cl (X : Set α) : M.IsFlat (M.cl X) := M.cl_idem X

lemma cl_union_cl_left (X Y : Set α) : M.cl (M.cl X ∪ Y) = M.cl (X ∪ Y) := by
  apply Set.Subset.antisymm
  · intro x hx
    show M.rank (insert x (X ∪ Y)) = M.rank (X ∪ Y)
    have h1 : insert x (M.cl X ∪ Y) = M.cl X ∪ insert x Y := by
      ext z; simp
    have h2 : insert x (X ∪ Y) = X ∪ insert x Y := by
      ext z; simp
    rw [h2, ← M.rank_cl_union X (insert x Y), ← h1, hx, M.rank_cl_union]
  · exact M.cl_mono (Set.union_subset_union_left Y (M.subset_cl X))

lemma cl_union_cl_right (X Y : Set α) : M.cl (X ∪ M.cl Y) = M.cl (X ∪ Y) := by
  rw [Set.union_comm, M.cl_union_cl_left, Set.union_comm]

lemma cl_eq_of_subset_of_rank_eq {X Y : Set α} (hXY : X ⊆ Y) (hr : M.rank X = M.rank Y) :
    M.cl X = M.cl Y := by
  have hY : Y ⊆ M.cl X := by
    intro y hy
    show M.rank (insert y X) = M.rank X
    have h1 := M.rank_mono (Set.subset_insert y X)
    have h2 := M.rank_mono (Set.insert_subset hy hXY)
    omega
  apply Set.Subset.antisymm (M.cl_mono hXY)
  calc M.cl Y ⊆ M.cl (M.cl X) := M.cl_mono hY
    _ = M.cl X := M.cl_idem X

lemma isFlat_inter {F₁ F₂ : Set α} (h1 : M.IsFlat F₁) (h2 : M.IsFlat F₂) :
    M.IsFlat (F₁ ∩ F₂) := by
  apply Set.Subset.antisymm _ (M.subset_cl _)
  intro x hx
  exact ⟨h1 ▸ M.cl_mono Set.inter_subset_left hx, h2 ▸ M.cl_mono Set.inter_subset_right hx⟩

lemma rankDrop_cl_right (B F : Set α) : M.rankDrop B (M.cl F) = M.rankDrop B F := by
  unfold FiniteRankMatroid.rankDrop
  rw [M.rank_cl, M.rank_union_cl_right]

lemma rankDrop_cl_left (B F : Set α) : M.rankDrop (M.cl B) F = M.rankDrop B F := by
  unfold FiniteRankMatroid.rankDrop
  rw [M.rank_cl, M.rank_cl_union]

lemma isIndep_empty : M.IsIndep ∅ := by
  simp [FiniteRankMatroid.IsIndep, M.rank_empty]

lemma isIndep_subset {s t : Finset α} (hst : s ⊆ t) (ht : M.IsIndep t) : M.IsIndep s := by
  classical
  have h1 := M.rank_card_le s
  have h2 := M.rank_card_le (t \ s)
  have hu : (t : Set α) = (s : Set α) ∪ ((t \ s : Finset α) : Set α) := by
    ext x; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_sdiff]
    constructor
    · intro hx; by_cases hxs : x ∈ s <;> simp [hx, hxs]
    · rintro (hxs | ⟨hxt, _⟩)
      · exact hst hxs
      · exact hxt
  have hle := M.rank_union_le_add (s : Set α) ((t \ s : Finset α) : Set α)
  rw [← hu, ht] at hle
  have hcard : s.card + (t \ s).card = t.card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hst]
  unfold FiniteRankMatroid.IsIndep
  omega

lemma isIndep_insert_iff [DecidableEq α] {s : Finset α} (hs : M.IsIndep s) {x : α} (hx : x ∉ s) :
    M.IsIndep (insert x s) ↔ x ∉ M.cl (s : Set α) := by
  unfold FiniteRankMatroid.IsIndep at hs ⊢
  unfold FiniteRankMatroid.cl
  rw [Finset.coe_insert, Finset.card_insert_of_notMem hx]
  simp only [Set.mem_ofPred_eq]
  rcases M.rank_insert_eq_or_succ x (s : Set α) with h | h <;> omega

lemma exists_basis_extending (B : Set α) (I : Finset α) (hIB : (I : Set α) ⊆ B)
    (hI : M.IsIndep I) : ∃ S : Finset α, M.IsBasis B S ∧ I ⊆ S := by
  classical
  have hle : M.rank (I : Set α) ≤ M.rank B := M.rank_mono hIB
  suffices ∀ d : ℕ, ∀ J : Finset α, (J : Set α) ⊆ B → M.IsIndep J →
      M.rank B - M.rank (J : Set α) = d → ∃ S : Finset α, M.IsBasis B S ∧ J ⊆ S from
    this (M.rank B - M.rank (I : Set α)) I hIB hI rfl
  intro d
  induction d with
  | zero =>
    intro J hJB hJ hd
    have hleJ := M.rank_mono hJB
    exact ⟨J, ⟨hJB, hJ, by omega⟩, Finset.Subset.refl J⟩
  | succ d ih =>
    intro J hJB hJ hd
    have hlt : M.rank (J : Set α) < M.rank B := by
      have hleJ := M.rank_mono hJB; omega
    -- There exists x ∈ B \ M.cl J (otherwise B ⊆ M.cl J so rank B ≤ rank J)
    have hex : ∃ x ∈ B, x ∉ M.cl (J : Set α) := by
      by_contra hno
      push Not at hno
      have hB_cl : B ⊆ M.cl (J : Set α) := hno
      have hle' := M.rank_mono hB_cl
      rw [M.rank_cl] at hle'
      omega
    obtain ⟨x, hxB, hxcl⟩ := hex
    have hxJ : x ∉ J := fun h => hxcl (M.subset_cl (J : Set α) h)
    have hJ' : M.IsIndep (insert x J) := (M.isIndep_insert_iff hJ hxJ).mpr hxcl
    have hJB' : ((insert x J : Finset α) : Set α) ⊆ B := by
      rw [Finset.coe_insert]; exact Set.insert_subset hxB hJB
    have hrank' : M.rank ((insert x J : Finset α) : Set α) = M.rank (J : Set α) + 1 := by
      rw [hJ', Finset.card_insert_of_notMem hxJ, hJ]
    obtain ⟨S, hS, hsub⟩ := ih (insert x J) hJB' hJ' (by omega)
    exact ⟨S, hS, Finset.Subset.trans (Finset.subset_insert x J) hsub⟩

lemma exists_basis (B : Set α) : ∃ S : Finset α, M.IsBasis B S := by
  obtain ⟨S, hS, _⟩ := M.exists_basis_extending B ∅ (by simp) M.isIndep_empty
  exact ⟨S, hS⟩

lemma isBasis_cl_eq {B : Set α} {S : Finset α} (hS : M.IsBasis B S) :
    M.cl (S : Set α) = M.cl B :=
  M.cl_eq_of_subset_of_rank_eq hS.1 hS.2.2

lemma rank_union_basis_eq {B : Set α} {S : Finset α} (hS : M.IsBasis B S) (Y : Set α) :
    M.rank ((S : Set α) ∪ Y) = M.rank (B ∪ Y) := by
  rw [← M.rank_cl_union (S : Set α) Y, M.isBasis_cl_eq hS, M.rank_cl_union]

lemma rank_biUnion_le_sum {ι : Type*} (B : ι → Set α) (I : Finset ι) :
    M.rank (⋃ e ∈ I, B e) ≤ ∑ e ∈ I, M.rank (B e) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h : (⋃ e ∈ (∅ : Finset ι), B e) = ∅ := by simp
    rw [h, M.rank_empty]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hu : (⋃ e ∈ insert a s, B e) = B a ∪ (⋃ e ∈ s, B e) := by
      ext x; simp
    rw [hu]
    exact le_trans (M.rank_union_le_add _ _) (Nat.add_le_add_left ih _)

/-- Adding a family of blocks to a set `F` increases rank by at most the sum of their individual
    rank increments over `F`. -/
lemma rank_union_biUnion_sub_le {ι : Type*} (B : ι → Set α) (I : Finset ι) (F : Set α) :
    M.rank (F ∪ ⋃ e ∈ I, B e) - M.rank F ≤ ∑ e ∈ I, (M.rank (F ∪ B e) - M.rank F) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h : (⋃ e ∈ (∅ : Finset ι), B e) = ∅ := by simp
    rw [h, Set.union_empty]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hu : F ∪ (⋃ e ∈ insert a s, B e) = (F ∪ ⋃ e ∈ s, B e) ∪ (F ∪ B a) := by
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert]
      constructor
      · rintro (hF | ⟨e, rfl | hes, hx⟩)
        · exact Or.inl (Or.inl hF)
        · exact Or.inr (Or.inr hx)
        · exact Or.inl (Or.inr ⟨e, hes, hx⟩)
      · rintro ((hF | ⟨e, hes, hx⟩) | (hF | hBa))
        · exact Or.inl hF
        · exact Or.inr ⟨e, Or.inr hes, hx⟩
        · exact Or.inl hF
        · exact Or.inr ⟨a, Or.inl rfl, hBa⟩
    have hinter : F ⊆ (F ∪ ⋃ e ∈ s, B e) ∩ (F ∪ B a) := fun x hx => ⟨Or.inl hx, Or.inl hx⟩
    have hsub := M.rank_submod (F ∪ ⋃ e ∈ s, B e) (F ∪ B a)
    have hmono := M.rank_mono hinter
    have hle1 := M.rank_mono (Set.subset_union_left (s := F) (t := ⋃ e ∈ s, B e))
    have hle2 := M.rank_mono (Set.subset_union_left (s := F) (t := B a))
    rw [hu]
    omega

/-- **Fractional Benchmark Feasibility:** Every valid packing `I` (even without assuming the
    blocks `B_e` are modular!) satisfies `∑_{e ∈ I} D(B_e, F) ≤ ρ(F)` for every set `F`, hence
    its indicator vector is a feasible `IsFractionalPacking`. -/
lemma sum_rankDrop_le_of_isPacking {ι : Type*} (B : ι → Set α) {I : Finset ι}
    (hI : IsPacking M B I) (F : Set α) :
    ∑ e ∈ I, M.rankDrop (B e) F ≤ M.rank F := by
  have h1 := M.rank_union_biUnion_sub_le B I F
  have hsum_id : ∑ e ∈ I, M.rankDrop (B e) F + ∑ e ∈ I, (M.rank (F ∪ B e) - M.rank F) =
      ∑ e ∈ I, M.rank (B e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    have hle := M.rank_mono (Set.subset_union_left (s := F) (t := B e))
    have hdrop := M.rankDrop_add_rank_union (B e) F
    rw [Set.union_comm F (B e)] at hle ⊢
    omega
  have hleF := M.rank_mono (Set.subset_union_left (s := F) (t := ⋃ e ∈ I, B e))
  have hleU := M.rank_mono (Set.subset_union_right (s := F) (t := ⋃ e ∈ I, B e))
  rw [hI] at hleU
  omega

/-- Every packing indicator `1_I` is feasible for `IsFractionalPacking`. -/
theorem packing_indicator_isFractionalPacking {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Set α) {I : Finset ι} (hI : IsPacking M B I) :
    IsFractionalPacking M B (fun e => if e ∈ I then (1 : ℝ) else 0) := by
  constructor
  · intro e; dsimp only; split_ifs <;> linarith
  · intro F _
    have hsum : (∑ e : ι, (M.rankDrop (B e) F : ℝ) * (if e ∈ I then (1 : ℝ) else 0)) =
        ((∑ e ∈ I, M.rankDrop (B e) F : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun e => e ∈ I) = I := by ext e; simp
      rw [hfilt]
    rw [hsum]
    exact_mod_cast M.sum_rankDrop_le_of_isPacking B hI F

/-- Every fractional packing satisfies `x e ≤ 1` for every nonempty-rank flat `B e`. -/
lemma fractionalPacking_le_one {ι : Type*} [Fintype ι] {B : ι → Set α} {x : ι → ℝ}
    (hx : IsFractionalPacking M B x) {e : ι} (hflat : M.IsFlat (B e)) (hpos : 1 ≤ M.rank (B e)) :
    x e ≤ 1 := by
  have hF := hx.2 (B e) hflat
  have hterm : (M.rankDrop (B e) (B e) : ℝ) * x e ≤
      ∑ e' : ι, (M.rankDrop (B e') (B e) : ℝ) * x e' :=
    Finset.single_le_sum (f := fun e' => (M.rankDrop (B e') (B e) : ℝ) * x e')
      (fun e' _ => mul_nonneg (Nat.cast_nonneg _) (hx.1 e')) (Finset.mem_univ e)
  rw [M.rankDrop_self] at hterm
  have hpos_r : (0 : ℝ) < (M.rank (B e) : ℝ) := by exact_mod_cast hpos
  nlinarith

/-- Nested basis extension along a finite increasing chain of subsets `C_0 ⊆ C_1 ⊆ ... ⊆ B`:
    there exists a finite basis `S` of `B` such that for every `X ∈ C`, `S ∩ X` is a basis of `X`. -/
lemma exists_nested_basis_chain (B : Set α) :
    ∀ (C : List (Set α)), (∀ X ∈ C, X ⊆ B) → C.Pairwise (fun X Y => X ⊆ Y) →
      ∃ S : Finset α, M.IsBasis B S ∧
        ∀ X ∈ C, M.IsBasis X (@Finset.filter α (fun x => x ∈ X) (fun _ => Classical.propDecidable _) S) := by
  classical
  intro C
  induction C using List.reverseRecOn generalizing B with
  | nil =>
    intro _ _
    obtain ⟨S, hS⟩ := M.exists_basis B
    exact ⟨S, hS, fun _ h => (List.not_mem_nil h).elim⟩
  | append_singleton Cs X ih =>
    intro hsub hpair
    have hX_B : X ⊆ B := hsub X (by simp)
    have hCs_X : ∀ Y ∈ Cs, Y ⊆ X := by
      intro Y hY
      have hp := List.pairwise_append.mp hpair
      exact hp.2.2 Y hY X (by simp)
    have hCs_pair : Cs.Pairwise (fun Y Z => Y ⊆ Z) := (List.pairwise_append.mp hpair).1
    obtain ⟨SX, hSX_basis, hSX_chain⟩ := ih X hCs_X hCs_pair
    have hSX_B : (SX : Set α) ⊆ B := Set.Subset.trans hSX_basis.1 hX_B
    obtain ⟨SB, hSB_basis, hSX_le_SB⟩ := M.exists_basis_extending B SX hSX_B hSX_basis.2.1
    -- Any element of SB \ SX cannot lie in X (since X ⊆ M.cl SX and SB is independent!)
    have hno_extra : ∀ z ∈ SB, z ∈ X → z ∈ SX := by
      intro z hzSB hzX
      by_contra hzSX
      have hz_cl : z ∈ M.cl (SX : Set α) := by
        rw [M.isBasis_cl_eq hSX_basis]
        exact M.subset_cl X hzX
      have hsub_ins : insert z SX ⊆ SB := Finset.insert_subset_iff.mpr ⟨hzSB, hSX_le_SB⟩
      have hind_ins : M.IsIndep (insert z SX) := M.isIndep_subset hsub_ins hSB_basis.2.1
      exact ((M.isIndep_insert_iff hSX_basis.2.1 hzSX).mp hind_ins) hz_cl
    refine ⟨SB, hSB_basis, ?_⟩
    intro Y hY
    simp only [List.mem_append, List.mem_singleton] at hY
    rcases hY with hYCs | rfl
    · have hfilt_eq :
          @Finset.filter α (fun x => x ∈ Y) (fun _ => Classical.propDecidable _) SB =
          @Finset.filter α (fun x => x ∈ Y) (fun _ => Classical.propDecidable _) SX := by
        ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hzSB, hzY⟩
          exact ⟨hno_extra z hzSB (hCs_X Y hYCs hzY), hzY⟩
        · rintro ⟨hzSX, hzY⟩
          exact ⟨hSX_le_SB hzSX, hzY⟩
      rw [hfilt_eq]
      exact hSX_chain Y hYCs
    · have hfilt_eq :
          @Finset.filter α (fun x => x ∈ Y) (fun _ => Classical.propDecidable _) SB = SX := by
        ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hzSB, hzY⟩; exact hno_extra z hzSB hzY
        · intro hzSX; exact ⟨hSX_le_SB hzSX, hSX_basis.1 hzSX⟩
      rw [hfilt_eq]
      exact hSX_basis

end BasicMatroid

end FiniteRankMatroid

end ModularFlatPacking
