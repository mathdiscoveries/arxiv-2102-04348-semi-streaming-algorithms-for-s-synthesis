/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Challenge Specification (`ModularFlatPacking`)

Palomar Comparator specification for *A sharp one-pass bound for packing modular flats and linear
matroid parity* (establishing the loop-free stack guarantee for Conjecture 23 of Garg, Jordan & Svensson, `arXiv:2102.04348v1`, via `gjsAlg2_stack_equivalence_and_conjecture23`).
Contains the definitions needed by the 20 compared statements and their signatures. The
proofs of these statements (10 core and 10 auxiliary) appear in `Solution.lean` and the
`ModularFlatPacking` library. Only the theorem proofs have `sorry` placeholders here.
-/

@[expose] public section

namespace ModularFlatPacking

open Finset

/-! ### Core Matroid, Modular Flat, and Packing Definitions -/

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

def FiniteRankMatroid.cl {α : Type*} (M : FiniteRankMatroid α) (X : Set α) : Set α :=
  {x : α | M.rank (insert x X) = M.rank X}
def FiniteRankMatroid.IsFlat {α : Type*} (M : FiniteRankMatroid α) (F : Set α) : Prop :=
  M.cl F = F
def FiniteRankMatroid.IsIndep {α : Type*} (M : FiniteRankMatroid α) (s : Finset α) : Prop :=
  M.rank (s : Set α) = s.card
def FiniteRankMatroid.IsBasis {α : Type*} (M : FiniteRankMatroid α) (B : Set α)
    (s : Finset α) : Prop :=
  (s : Set α) ⊆ B ∧ M.IsIndep s ∧ M.rank (s : Set α) = M.rank B
def FiniteRankMatroid.rankDrop {α : Type*} (M : FiniteRankMatroid α) (B F : Set α) : ℕ :=
  M.rank B + M.rank F - M.rank (B ∪ F)
def FiniteRankMatroid.IsModularFlat {α : Type*} (M : FiniteRankMatroid α) (B : Set α) : Prop :=
  M.IsFlat B ∧ ∀ F : Set α, M.IsFlat F → M.rankDrop B F = M.rank (B ∩ F)
def IsPacking {α ι : Type*} (M : FiniteRankMatroid α) (B : ι → Set α) (I : Finset ι) : Prop :=
  M.rank (⋃ e ∈ I, B e) = ∑ e ∈ I, M.rank (B e)
def IsFractionalPacking {α ι : Type*} [Fintype ι] (M : FiniteRankMatroid α)
    (B : ι → Set α) (x : ι → ℝ) : Prop :=
  (∀ e : ι, 0 ≤ x e) ∧
  ∀ F : Set α, M.IsFlat F → ∑ e : ι, (M.rankDrop (B e) F : ℝ) * x e ≤ (M.rank F : ℝ)

/-! ### Finite-Level Staircase Integrals -/

/-- Weighted staircase sum `∑ (t_i - t_{i-1}) * f(t_i)` along a list of thresholds starting
    from `prev`. -/
def staircaseSum (prev : ℝ) : List ℝ → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | t :: ts, f => (t - prev) * f t + staircaseSum t ts f

/-- Sorted list of strictly positive real thresholds in `L`. -/
noncomputable def posLevels (L : Finset ℝ) : List ℝ :=
  let _ : DecidableRel (· ≤ · : ℝ → ℝ → Prop) := Classical.decRel _
  (@Finset.filter ℝ (fun t : ℝ => 0 < t) (fun _ => Classical.propDecidable _) L).sort (· ≤ ·)

/-- Exact finite-level integral `∫_0^∞ f(t) dt` over the positive thresholds of `L`. -/
noncomputable def stepIntegral (L : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  staircaseSum 0 (posLevels L) f

/-! ### Level Flats, Prices, Heights, Adapted Bases, and Sequential Insertion -/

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

/-- An adapted ordered basis of `B` relative to prefix `P`. -/
def IsAdaptedBasis {α : Type*} (M : FiniteRankMatroid α) (P : List (α × ℝ))
    (B : Set α) (b : List α) : Prop :=
  b.Nodup ∧
  M.IsBasis B (@List.toFinset α (Classical.decEq α) b) ∧
  b.Pairwise (fun x y => ptHeight M P y ≤ ptHeight M P x) ∧
  ∀ t : ℝ, 0 < t →
    M.IsBasis (B ∩ levelFlat M P t)
      (@Finset.filter α (fun x => x ∈ levelFlat M P t) (fun _ => Classical.propDecidable _)
        (@List.toFinset α (Classical.decEq α) b))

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
  have h : @Finset.filter (Fin 4) (fun z => z ∈ (s : Set (Fin 4))) (fun _ => Classical.propDecidable _) Finset.univ = s := by ext z; simp
  rw [h]; exact Nat.min_le_right 3 s.card
lemma uniform34_rank_finite_witness :
    ∀ X : Set (Fin 4), ∃ s : Finset (Fin 4), (s : Set (Fin 4)) ⊆ X ∧
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ (s : Set (Fin 4))) (fun _ => Classical.propDecidable _) Finset.univ).card =
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ X) (fun _ => Classical.propDecidable _) Finset.univ).card := by
  intro X
  let sX := @Finset.filter (Fin 4) (fun z => z ∈ X) (fun _ => Classical.propDecidable _) Finset.univ
  refine ⟨sX, fun z hz => by simpa [sX] using hz, ?_⟩
  have h : @Finset.filter (Fin 4) (fun z => z ∈ (sX : Set (Fin 4))) (fun _ => Classical.propDecidable _) Finset.univ = sX := by ext z; simp [sX]
  rw [h]

/-- Uniform rank-3 matroid `U_{3, 4}` on `Fin 4`: `rank X = min 3 |X|`. -/
noncomputable def uniform34 : FiniteRankMatroid (Fin 4) :=
  ⟨fun X => min 3 (@Finset.filter (Fin 4) (fun z => z ∈ X) (fun _ => Classical.propDecidable _) Finset.univ).card,
   uniform34_rank_empty, uniform34_rank_mono, uniform34_rank_submod,
   uniform34_rank_card_le, uniform34_rank_finite_witness⟩

/-! ### Saved Records, Admission Runs, and Reverse Scan -/

/-- A saved block record produced upon admitting an item from the stream. -/
structure SavedRecord (E ι : Type*) where
  id : ι
  block : Set E
  weight : ℝ
  price : ℝ
  gain : ℝ
  basis : List E
  heights : List ℝ
  labels : List ℝ

def recordPts {E ι : Type*} (r : SavedRecord E ι) : List (E × ℝ) :=
  r.basis.zip r.labels
def stackPts {E ι : Type*} (H : List (SavedRecord E ι)) : List (E × ℝ) :=
  H.flatMap recordPts
def totalRankGain {E ι : Type*} (M : FiniteRankMatroid E) (H : List (SavedRecord E ι)) : ℝ :=
  (H.map (fun r => (M.rank r.block : ℝ) * r.gain)).sum
def recordWeightSum {E ι : Type*} (T : List (SavedRecord E ι)) : ℝ :=
  (T.map SavedRecord.weight).sum
def recordGainSum {E ι : Type*} (R : List (SavedRecord E ι)) : ℝ :=
  (R.map SavedRecord.gain).sum

/-- One valid admission step appending record `r` to a chronological prefix history `H`,
    requiring only the local modularity condition `∀ t > 0, D(B, F_t) = ρ(B ∩ F_t)` on `r.block`. -/
def IsValidAdmissionStep {E ι : Type*} (M : FiniteRankMatroid E)
    (H : List (SavedRecord E ι)) (r : SavedRecord E ι) : Prop :=
  let P := stackPts H
  r.price = flatPrice M P r.block ∧
  r.gain = r.weight - r.price ∧
  0 < r.gain ∧
  (∀ t : ℝ, 0 < t → M.rankDrop r.block (levelFlat M P t) = M.rank (r.block ∩ levelFlat M P t)) ∧
  IsAdaptedBasis M P r.block r.basis ∧
  r.heights = r.basis.map (ptHeight M P) ∧
  r.labels = r.basis.map (fun x => ptHeight M P x + r.gain)

/-- A chronological history `H` is valid when every record is appended via a valid admission step
    relative to the preceding prefix. -/
inductive IsValidHistory {E ι : Type*} (M : FiniteRankMatroid E) :
    List (SavedRecord E ι) → Prop
  | nil : IsValidHistory M []
  | snoc (H : List (SavedRecord E ι)) (r : SavedRecord E ι) :
      IsValidHistory M H → IsValidAdmissionStep M H r → IsValidHistory M (H ++ [r])

/-- A deterministic unpruned run on a finite stream `(B, w)` of length `n` with threshold `α`. -/
def IsUnprunedRun {E : Type*} (M : FiniteRankMatroid E) {n : ℕ}
    (B : Fin n → Set E) (w : Fin n → ℝ) (α : ℝ)
    (hist : Fin (n + 1) → List (SavedRecord E (Fin n))) : Prop :=
  hist (@OfNat.ofNat (Fin (n + 1)) 0 (@Fin.instOfNat (n + 1) (@Nat.instNeZeroSucc n) 0)) = [] ∧
  ∀ i : Fin n,
    let H := hist i.castSucc
    let c := flatPrice M (stackPts H) (B i)
    (w i > α * c →
      ∃ r : SavedRecord E (Fin n),
        hist i.succ = H ++ [r] ∧
        r.id = i ∧ r.block = B i ∧ r.weight = w i ∧
        IsValidAdmissionStep M H r) ∧
    (¬ (w i > α * c) → hist i.succ = H)

/-- Reverse-scan acceptance predicate for record `r` given strictly earlier retained records `U`
    and union `A` of already-chosen basis points. -/
def reverseScanAccepts {E ι : Type*} (M : FiniteRankMatroid E)
    (U : List (SavedRecord E ι)) (A : Set E) (r : SavedRecord E ι) : Prop :=
  ∀ (j : ℕ) (_hj : j < r.basis.length),
    r.basis[j] ∉ M.cl (A ∪ levelPts (stackPts U) (r.labels.getD j 0) ∪
      {x : E | x ∈ r.basis.take j})

/-- Structural reverse scan taking unprocessed records in reverse stream order (`revV`). -/
noncomputable def reverseScanRev {E ι : Type*} (M : FiniteRankMatroid E) :
    List (SavedRecord E ι) → List (SavedRecord E ι) → Set E → List (SavedRecord E ι)
  | [], T, _ => T
  | r :: revU, T, A =>
    let U := revU.reverse
    @ite (List (SavedRecord E ι)) (reverseScanAccepts M U A r) (Classical.propDecidable _)
      (reverseScanRev M revU (r :: T) (A ∪ {x : E | x ∈ r.basis}))
      (reverseScanRev M revU T A)

/-- Reverse-scan output `T` for any chronologically ordered retained subsequence `R`. -/
noncomputable def reverseScan {E ι : Type*} (M : FiniteRankMatroid E)
    (R : List (SavedRecord E ι)) : List (SavedRecord E ι) :=
  reverseScanRev M R.reverse [] ∅

/-! ### Exchange-Chain Pruning Definitions -/

/-- Unique minimal subset of an independent set `I` spanning `b`. -/
noncomputable def FiniteRankMatroid.fundamentalCircuit {E : Type*} (M : FiniteRankMatroid E)
    (I : Finset E) (b : E) : Finset E :=
  @Finset.filter E
    (fun y => b ∉ M.cl ((@Finset.erase E (Classical.decEq E) I y : Finset E) : Set E))
    (fun _ => Classical.propDecidable _) I

/-- One point occurrence stored inside an exchange chain. -/
structure ChainEntry (E ι : Type*) where
  pt : E
  label : ℝ
  gain : ℝ
  recId : ι

/-- An exchange chain of point occurrences, stored newest-first with active `tip` and `older` entries. -/
structure Chain (E ι : Type*) where
  tip : ChainEntry E ι
  older : List (ChainEntry E ι)

def Chain.entries {E ι : Type*} (c : Chain E ι) : List (ChainEntry E ι) := c.tip :: c.older
def Chain.tail {E ι : Type*} (L : ℕ) (c : Chain E ι) : List (ChainEntry E ι) := c.entries.take L
noncomputable def chainTipSet {E ι : Type*} (chains : List (Chain E ι)) : Finset E :=
  @List.toFinset E (Classical.decEq E) (chains.map (fun c => c.tip.pt))
noncomputable def liveRecordIds {E ι : Type*} (L : ℕ) (chains : List (Chain E ι)) : Finset ι :=
  @List.toFinset ι (Classical.decEq ι)
    (chains.flatMap (fun c => (c.tail L).map ChainEntry.recId))
noncomputable def liveRecords {E ι : Type*} (L : ℕ) (chains : List (Chain E ι))
    (H : List (SavedRecord E ι)) : List (SavedRecord E ι) :=
  H.filter (fun r => @decide (r.id ∈ liveRecordIds L chains) (Classical.propDecidable _))
noncomputable def droppedRecords {E ι : Type*} (L : ℕ) (chains : List (Chain E ι))
    (H : List (SavedRecord E ι)) : List (SavedRecord E ι) :=
  H.filter (fun r => !(@decide (r.id ∈ liveRecordIds L chains) (Classical.propDecidable _)))

/-- One point-occurrence insertion into `chains`. -/
def IsChainPointStep {E ι : Type*} (M : FiniteRankMatroid E)
    (chains chains' : List (Chain E ι)) (e : ChainEntry E ι) : Prop :=
  let tips := chainTipSet chains
  (e.pt ∉ M.cl (tips : Set E) ∧ chains' = { tip := e, older := [] } :: chains) ∨
  (e.pt ∈ M.cl (tips : Set E) ∧
    ∃ (pref suff : List (Chain E ι)) (c : Chain E ι),
      chains = pref ++ c :: suff ∧
      c.tip.pt ∈ M.fundamentalCircuit tips e.pt ∧
      (∀ c' ∈ chains, c'.tip.pt ∈ M.fundamentalCircuit tips e.pt → c.tip.label ≤ c'.tip.label) ∧
      chains' = pref ++ { tip := e, older := c.tip :: c.older } :: suff)

/-- Processing a list of point entries sequentially through `IsChainPointStep`. -/
inductive IsChainBatchStep {E ι : Type*} (M : FiniteRankMatroid E) :
    List (Chain E ι) → List (ChainEntry E ι) → List (Chain E ι) → Prop
  | nil (chains : List (Chain E ι)) : IsChainBatchStep M chains [] chains
  | cons (chains chains₁ chains₂ : List (Chain E ι)) (e : ChainEntry E ι)
      (es : List (ChainEntry E ι)) :
      IsChainPointStep M chains chains₁ e →
      IsChainBatchStep M chains₁ es chains₂ →
      IsChainBatchStep M chains (e :: es) chains₂

/-- Point occurrences extracted from a saved record `r` in its basis order. -/
def recordChainEntries {E ι : Type*} (r : SavedRecord E ι) : List (ChainEntry E ι) :=
  (r.basis.zip r.labels).map (fun p => { pt := p.1, label := p.2, gain := r.gain, recId := r.id })

/-- A valid pruned run with `α > 1` and tail length `L ≥ 1` on stream `(B, w)`. -/
def IsPrunedRun {E : Type*} (M : FiniteRankMatroid E) {n : ℕ}
    (B : Fin n → Set E) (w : Fin n → ℝ) (α : ℝ) (L : ℕ)
    (hist : Fin (n + 1) → List (SavedRecord E (Fin n)))
    (chains : Fin (n + 1) → List (Chain E (Fin n))) : Prop :=
  hist (@OfNat.ofNat (Fin (n + 1)) 0 (@Fin.instOfNat (n + 1) (@Nat.instNeZeroSucc n) 0)) = [] ∧
  chains (@OfNat.ofNat (Fin (n + 1)) 0 (@Fin.instOfNat (n + 1) (@Nat.instNeZeroSucc n) 0)) = [] ∧
  ∀ i : Fin n,
    let H := hist i.castSucc
    let Ch := chains i.castSucc
    let live := liveRecords L Ch H
    let c := flatPrice M (stackPts live) (B i)
    (w i > α * c →
      ∃ r : SavedRecord E (Fin n),
        hist i.succ = H ++ [r] ∧
        r.id = i ∧ r.block = B i ∧ r.weight = w i ∧
        IsValidAdmissionStep M live r ∧
        IsChainBatchStep M Ch (recordChainEntries r) (chains i.succ)) ∧
    (¬ (w i > α * c) → hist i.succ = H ∧ chains i.succ = Ch)

lemma rankOneMatroid_rank_empty :
    @ite ℕ (∅ : Set Unit).Nonempty (Classical.propDecidable _) 1 0 = 0 := by simp
lemma rankOneMatroid_rank_mono :
    ∀ ⦃X Y : Set Unit⦄, X ⊆ Y →
      @ite ℕ X.Nonempty (Classical.propDecidable _) 1 0 ≤
      @ite ℕ Y.Nonempty (Classical.propDecidable _) 1 0 := by
  intro X Y hXY; split_ifs with hX hY
  · exact le_refl 1
  · exact (hY (hX.mono hXY)).elim
  · exact Nat.zero_le 1
  · exact le_refl 0
lemma rankOneMatroid_rank_submod :
    ∀ X Y : Set Unit,
      @ite ℕ (X ∪ Y).Nonempty (Classical.propDecidable _) 1 0 +
      @ite ℕ (X ∩ Y).Nonempty (Classical.propDecidable _) 1 0 ≤
      @ite ℕ X.Nonempty (Classical.propDecidable _) 1 0 +
      @ite ℕ Y.Nonempty (Classical.propDecidable _) 1 0 := by
  intro X Y
  by_cases hX : X.Nonempty <;> by_cases hY : Y.Nonempty
  · rw [if_pos hX, if_pos hY, if_pos (hX.mono Set.subset_union_left)]
    by_cases hI : (X ∩ Y).Nonempty
    · rw [if_pos hI]
    · rw [if_neg hI]; exact Nat.le_succ 1
  · rw [if_pos hX, if_neg hY, if_pos (hX.mono Set.subset_union_left), if_neg (fun h => hY (h.mono Set.inter_subset_right))]
  · rw [if_neg hX, if_pos hY, if_pos (hY.mono Set.subset_union_right), if_neg (fun h => hX (h.mono Set.inter_subset_left))]
  · rw [if_neg hX, if_neg hY, if_neg (fun h => h.elim fun x hx => hx.elim (fun h1 => hX ⟨x, h1⟩) (fun h2 => hY ⟨x, h2⟩)), if_neg (fun h => hX (h.mono Set.inter_subset_left))]
lemma rankOneMatroid_rank_card_le :
    ∀ s : Finset Unit,
      @ite ℕ (s : Set Unit).Nonempty (Classical.propDecidable _) 1 0 ≤ s.card := by
  intro s; split_ifs with hs
  · exact Finset.one_le_card.mpr (Finset.coe_nonempty.mp hs)
  · exact Nat.zero_le _
lemma rankOneMatroid_rank_finite_witness :
    ∀ X : Set Unit, ∃ s : Finset Unit, (s : Set Unit) ⊆ X ∧
      @ite ℕ (s : Set Unit).Nonempty (Classical.propDecidable _) 1 0 =
      @ite ℕ X.Nonempty (Classical.propDecidable _) 1 0 := by
  intro X; by_cases hX : X.Nonempty
  · obtain ⟨x, hx⟩ := hX; exact ⟨{x}, by simpa using hx, by simp [Set.Nonempty, hx]⟩
  · exact ⟨∅, by simp, by simp [hX]⟩

/-- Rank-1 matroid on `Unit`: `rank X = 1` if `X.Nonempty`, else `0`. -/
noncomputable def rankOneMatroid : FiniteRankMatroid Unit :=
  ⟨fun X => @ite ℕ X.Nonempty (Classical.propDecidable _) 1 0,
   rankOneMatroid_rank_empty, rankOneMatroid_rank_mono, rankOneMatroid_rank_submod,
   rankOneMatroid_rank_card_le, rankOneMatroid_rank_finite_witness⟩

/-! ### Submodular Objective Definitions -/

/-- A nonnegative normalized submodular set function on `Fin n` defined by diminishing returns. -/
def IsNonnegSubmodular {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  f ∅ = 0 ∧
  (∀ S : Finset (Fin n), 0 ≤ f S) ∧
  (∀ A B : Finset (Fin n), ∀ e : Fin n, A ⊆ B → e ∉ B →
    f (insert e B) - f B ≤ f (insert e A) - f A)

/-- Monotonicity of a set function `f : Finset (Fin n) → ℝ`. -/
def IsMonotoneSetFn {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B

/-- Finite set of item IDs appearing in a list of saved records. -/
noncomputable def recordIdSet {E : Type*} {n : ℕ}
    (S : List (SavedRecord E (Fin n))) : Finset (Fin n) :=
  @List.toFinset (Fin n) (Classical.decEq (Fin n)) (S.map SavedRecord.id)

/-- Live records under optional tail pruning. -/
noncomputable def optLiveRecords {E : Type*} {n : ℕ} (tailLen : Option ℕ)
    (Ch : List (Chain E (Fin n))) (H : List (SavedRecord E (Fin n))) :
    List (SavedRecord E (Fin n)) :=
  match tailLen with
  | none => H
  | some L => liveRecords L Ch H

/-- Uniform mass loss coefficient `q`. -/
noncomputable def optLossCoeff (α : ℝ) (tailLen : Option ℕ) : ℝ :=
  match tailLen with
  | none => 0
  | some L => (α ^ L)⁻¹

/-- Pruning amplification factor `C = 1 + k * q / (1 - q)`. -/
noncomputable def optGainFactor (k : ℕ) (α : ℝ) (tailLen : Option ℕ) : ℝ :=
  let q := optLossCoeff α tailLen
  1 + (k : ℝ) * q / (1 - q)

/-- Exact Bernoulli product probability on the finite coin cube `Fin n → Bool`. -/
noncomputable def coinProb {n : ℕ} (p : ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if ω i then p else 1 - p

/-- Exact finite expectation over the coin cube `Fin n → Bool`. -/
noncomputable def coinExpect {n : ℕ} (p : ℝ) (X : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ ω : Fin n → Bool, coinProb p ω * X ω

/-- Single-path submodular streaming execution parameterized by a coin vector `ω : Fin n → Bool`. -/
def IsSubmodularPathRun {E : Type*} (M : FiniteRankMatroid E) {n : ℕ}
    (B : Fin n → Set E) (f : Finset (Fin n) → ℝ) (α : ℝ) (tailLen : Option ℕ)
    (ω : Fin n → Bool)
    (hist : Fin (n + 1) → List (SavedRecord E (Fin n)))
    (chains : Fin (n + 1) → List (Chain E (Fin n))) : Prop :=
  hist (@OfNat.ofNat (Fin (n + 1)) 0 (@Fin.instOfNat (n + 1) (@Nat.instNeZeroSucc n) 0)) = [] ∧
  chains (@OfNat.ofNat (Fin (n + 1)) 0 (@Fin.instOfNat (n + 1) (@Nat.instNeZeroSucc n) 0)) = [] ∧
  ∀ i : Fin n,
    let H := hist i.castSucc
    let Ch := chains i.castSucc
    let live := optLiveRecords tailLen Ch H
    let S := recordIdSet live
    let wi := f (insert i S) - f S
    let ci := flatPrice M (stackPts live) (B i)
    (wi > α * ci ∧ ω i = true →
      ∃ r : SavedRecord E (Fin n),
        hist i.succ = H ++ [r] ∧
        r.id = i ∧ r.block = B i ∧ r.weight = wi ∧
        IsValidAdmissionStep M live r ∧
        (match tailLen with
         | none => chains i.succ = Ch
         | some _ => IsChainBatchStep M Ch (recordChainEntries r) (chains i.succ))) ∧
    (¬ (wi > α * ci ∧ ω i = true) → hist i.succ = H ∧ chains i.succ = Ch)

/-- A causal randomized submodular streaming ensemble over `ω : Fin n → Bool`. -/
def IsRandomizedSubmodularRun {E : Type*} (M : FiniteRankMatroid E) {n : ℕ}
    (B : Fin n → Set E) (f : Finset (Fin n) → ℝ) (α : ℝ) (tailLen : Option ℕ)
    (hist : (Fin n → Bool) → Fin (n + 1) → List (SavedRecord E (Fin n)))
    (chains : (Fin n → Bool) → Fin (n + 1) → List (Chain E (Fin n))) : Prop :=
  (∀ ω : Fin n → Bool, IsSubmodularPathRun M B f α tailLen ω (hist ω) (chains ω)) ∧
  (∀ (i : Fin n) (ω₁ ω₂ : Fin n → Bool),
    (∀ j : Fin n, j.val < i.val → ω₁ j = ω₂ j) →
    hist ω₁ i.castSucc = hist ω₂ i.castSucc ∧ chains ω₁ i.castSucc = chains ω₂ i.castSucc)

/-! ### Scope Reduction Definitions (Direct Sum & Linear Subspace Matroids) -/

/-- Slice of a subset `X : Set (J × E)` at component `j : J`. -/
def compSlice {J E : Type*} (X : Set (J × E)) (j : J) : Set E :=
  {x : E | (j, x) ∈ X}

lemma directSumMatroid_rank_empty {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E) :
    ∑ j : J, (M j).rank (compSlice (∅ : Set (J × E)) j) = 0 :=
  Finset.sum_eq_zero (fun j _ => by
    have h : compSlice (∅ : Set (J × E)) j = ∅ := by ext x; simp [compSlice]
    rw [h, (M j).rank_empty])
lemma directSumMatroid_rank_mono {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E) :
    ∀ ⦃X Y : Set (J × E)⦄, X ⊆ Y →
      ∑ j : J, (M j).rank (compSlice X j) ≤ ∑ j : J, (M j).rank (compSlice Y j) :=
  fun _ _ hXY => Finset.sum_le_sum (fun j _ => (M j).rank_mono (fun _ hx => hXY hx))
lemma directSumMatroid_rank_submod {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E) :
    ∀ X Y : Set (J × E),
      ∑ j : J, (M j).rank (compSlice (X ∪ Y) j) + ∑ j : J, (M j).rank (compSlice (X ∩ Y) j) ≤
      ∑ j : J, (M j).rank (compSlice X j) + ∑ j : J, (M j).rank (compSlice Y j) := by
  intro X Y; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hu : compSlice (X ∪ Y) j = compSlice X j ∪ compSlice Y j := by ext x; simp [compSlice]
  have hi : compSlice (X ∩ Y) j = compSlice X j ∩ compSlice Y j := by ext x; simp [compSlice]
  rw [hu, hi]; exact (M j).rank_submod _ _
lemma directSumMatroid_rank_card_le {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E) :
    ∀ s : Finset (J × E), ∑ j : J, (M j).rank (compSlice (s : Set (J × E)) j) ≤ s.card := by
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
lemma directSumMatroid_rank_finite_witness {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E) :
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

/-- Direct sum of a finite family of finite-rank matroids `M : J → FiniteRankMatroid E`. -/
def directSumMatroid {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E) :
    FiniteRankMatroid (J × E) :=
  ⟨fun X => ∑ j : J, (M j).rank (compSlice X j),
   directSumMatroid_rank_empty M, directSumMatroid_rank_mono M, directSumMatroid_rank_submod M,
   directSumMatroid_rank_card_le M, directSumMatroid_rank_finite_witness M⟩

/-- Item flat in the direct sum of local matroids. -/
def matchoidItemFlat {J E : Type*} [Fintype J] (M : J → FiniteRankMatroid E)
    (C : Finset J) (e : E) : Set (J × E) :=
  (directSumMatroid M).cl {p : J × E | p.1 ∈ C ∧ p.2 = e}

/-- Component-`j` labeled points extracted from the generalized GJS Algorithm 2 stack `S`. -/
def gjsCompPts {E : Type*} {n k : ℕ} (elem : Fin n → E)
    (S : List (Fin n × (Fin k → ℝ))) (j : Fin k) : List (E × ℝ) :=
  S.map (fun r => (elem r.1, r.2 j))

/-- Generalization of the Garg–Jordan–Svensson Algorithm 2 stack update to `k` components
    and threshold `α`. For loop-free arrivals, `k = 2` and `α = 1` give the printed update. -/
noncomputable def gjsAlg2Step {E : Type*} {n k : ℕ}
    (M : Fin k → FiniteRankMatroid E) (elem : Fin n → E) (w : Fin n → ℝ) (α : ℝ)
    (S : List (Fin n × (Fin k → ℝ))) (i : Fin n) : List (Fin n × (Fin k → ℝ)) :=
  let a : Fin k → ℝ := fun j => ptHeight (M j) (gjsCompPts elem S j) (elem i)
  let c : ℝ := ∑ j : Fin k, a j
  @ite (List (Fin n × (Fin k → ℝ))) (w i > α * c) (Classical.propDecidable _)
    (S ++ [(i, fun j => a j + (w i - c))]) S

/-- Generalized Algorithm 2 stack after the first `m ≤ n` items. -/
noncomputable def gjsAlg2Prefix {E : Type*} {n k : ℕ}
    (M : Fin k → FiniteRankMatroid E) (elem : Fin n → E) (w : Fin n → ℝ) (α : ℝ) :
    (m : ℕ) → m ≤ n → List (Fin n × (Fin k → ℝ))
  | 0, _ => []
  | m + 1, hm =>
    gjsAlg2Step M elem w α (gjsAlg2Prefix M elem w α m (Nat.le_of_succ_le hm))
      ⟨m, Nat.lt_of_succ_le hm⟩

lemma linearSubspaceMatroid_rank_empty (K : Type*) [Field K] (r : ℕ) :
    Module.finrank K (Submodule.span K (∅ : Set (Fin r → K))) = 0 := by rw [Submodule.span_empty, finrank_bot]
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

/-- Linear matroid on all vectors of `Fin r → K` over any field `K`. -/
noncomputable def linearSubspaceMatroid (K : Type*) [Field K] (r : ℕ) :
    FiniteRankMatroid (Fin r → K) :=
  ⟨fun X => Module.finrank K (Submodule.span K X),
   linearSubspaceMatroid_rank_empty K r, linearSubspaceMatroid_rank_mono K r,
   linearSubspaceMatroid_rank_submod K r, linearSubspaceMatroid_rank_card_le K r,
   linearSubspaceMatroid_rank_finite_witness K r⟩

/-- Coordinate subspace `coordSubspace K r S := span {e_i | i ∈ S}`. -/
noncomputable def coordSubspace (K : Type*) [Field K] (r : ℕ) (S : Finset (Fin r)) :
    Submodule K (Fin r → K) :=
  let _ := Classical.decEq (Fin r → K)
  Submodule.span K ((S.image (fun idx => Pi.single idx (1 : K)) : Finset (Fin r → K)) : Set (Fin r → K))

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

/-- The `k + 1` unit-weight `k`-dimensional linear blocks in `Fin (k * k) → K`. -/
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

/-- Linear subspace spanned by a finite list of column vectors in `Fin r → K`. -/
def groupSpan {K : Type*} [Field K] {r : ℕ} (P : List (Fin r → K)) : Set (Fin r → K) :=
  (Submodule.span K {v : Fin r → K | v ∈ P} : Set (Fin r → K))

/-- Conventional grouped-column linear independence for a subset `I` of groups `P`. -/
def AreGroupedColsIndep {K : Type*} [Field K] {r n : ℕ}
    (P : Fin n → List (Fin r → K)) (I : Finset (Fin n)) : Prop :=
  LinearIndependent K (fun p : (Σ i : I, Fin (P i.1).length) => (P p.1.1).get p.2)

/-! ### Compared Theorem Statements (20 total: 10 core + 10 auxiliary) -/

theorem FiniteRankMatroid.packing_indicator_isFractionalPacking
    {α : Type*} (M : FiniteRankMatroid α) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Set α) {I : Finset ι} (hI : IsPacking M B I) :
    IsFractionalPacking M B (fun e => if e ∈ I then (1 : ℝ) else 0) := by sorry

theorem FiniteRankMatroid.exists_adapted_basis
    {α : Type*} (M : FiniteRankMatroid α) (P : List (α × ℝ)) (B : Set α) :
    ∃ b : List α, IsAdaptedBasis M P B b := by sorry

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
         (seqHeights M P g b).sum = flatPrice M P B)) := by sorry

theorem uniform_3_4_nonmodular_boundary :
    let B : Set (Fin 4) := {0, 1}
    let P : List (Fin 4 × ℝ) := [(2, 1), (3, 1)]
    uniform34.IsFlat B ∧
    flatPrice uniform34 P B = 1 ∧
    ptHeight uniform34 P 0 = 0 ∧
    ptHeight uniform34 P 1 = 0 ∧
    ¬ (∀ t : ℝ, 0 < t → uniform34.rankDrop B (levelFlat uniform34 P t) =
        uniform34.rank (B ∩ levelFlat uniform34 P t)) := by sorry

theorem reverseScan_guarantees {E ι : Type*} (M : FiniteRankMatroid E)
    {H R : List (SavedRecord E ι)}
    (hH : IsValidHistory M H) (hsub : R.Sublist H) :
    let T := reverseScan M R
    T.Sublist R ∧
    M.rank (⋃ r ∈ T, r.block) = (T.map (fun r => M.rank r.block)).sum ∧
    recordGainSum R ≤ recordWeightSum T := by sorry

theorem unpruned_fractional_approximation
    {E : Type*} (M : FiniteRankMatroid E) {n k : ℕ} (α : ℝ) (hα : 1 ≤ α)
    (B : Fin n → Set E) (w : Fin n → ℝ)
    (hrank : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k)
    (hist : Fin (n + 1) → List (SavedRecord E (Fin n)))
    (hrun : IsUnprunedRun M B w α hist) :
    let H := hist (Fin.last n)
    let T := reverseScan M H
    let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n)) (T.map SavedRecord.id)
    IsPacking M B Tids ∧
    recordWeightSum T = ∑ e ∈ Tids, w e ∧
    (∀ x : Fin n → ℝ, IsFractionalPacking M B x →
      ∑ e : Fin n, w e * x e ≤ α * totalRankGain M H ∧
      ∑ e : Fin n, w e * x e ≤ α * (k : ℝ) * ∑ e ∈ Tids, w e) := by sorry

theorem conjecture23_fractional_bound
    {E : Type*} (M : FiniteRankMatroid E) {n k : ℕ}
    (B : Fin n → Set E) (w : Fin n → ℝ)
    (hmod : ∀ i : Fin n, M.IsModularFlat (B i))
    (hrank : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k) :
    ∃ hist : Fin (n + 1) → List (SavedRecord E (Fin n)),
      IsUnprunedRun M B w 1 hist ∧
      let T := reverseScan M (hist (Fin.last n))
      let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n)) (T.map SavedRecord.id)
      IsPacking M B Tids ∧
      ∀ x : Fin n → ℝ, IsFractionalPacking M B x →
        ∑ e : Fin n, w e * x e ≤ (k : ℝ) * ∑ e ∈ Tids, w e := by sorry

theorem exists_prunedRun {E : Type*} (M : FiniteRankMatroid E)
    {n : ℕ} (B : Fin n → Set E) (w : Fin n → ℝ)
    (α : ℝ) (hα : 1 < α) (L : ℕ) (hL : 1 ≤ L)
    (hmod : ∀ i : Fin n, M.IsModularFlat (B i)) :
    ∃ (hist : Fin (n + 1) → List (SavedRecord E (Fin n)))
      (chains : Fin (n + 1) → List (Chain E (Fin n))),
      IsPrunedRun M B w α L hist chains := by sorry

theorem pruned_fractional_approximation
    {E : Type*} (M : FiniteRankMatroid E) {n k L : ℕ} (hL : 1 ≤ L) (α : ℝ) (hα : 1 < α)
    (B : Fin n → Set E) (w : Fin n → ℝ)
    (hrank : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k)
    (hist : Fin (n + 1) → List (SavedRecord E (Fin n)))
    (chains : Fin (n + 1) → List (Chain E (Fin n)))
    (hrun : IsPrunedRun M B w α L hist chains) :
    let H := hist (Fin.last n)
    let R := liveRecords L (chains (Fin.last n)) H
    let T := reverseScan M R
    let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n)) (T.map SavedRecord.id)
    (∀ t : Fin (n + 1),
      totalRankGain M (droppedRecords L (chains t) (hist t)) ≤
        (α ^ L)⁻¹ * totalRankGain M (hist t) ∧
      (liveRecordIds L (chains t)).card ≤ M.rank Set.univ * L ∧
      (∀ incoming : Fin n,
        (insert incoming (liveRecordIds L (chains t))).card ≤ M.rank Set.univ * L + 1)) ∧
    IsPacking M B Tids ∧
    recordWeightSum T = ∑ e ∈ Tids, w e ∧
    (∀ x : Fin n → ℝ, IsFractionalPacking M B x →
      ∑ e : Fin n, w e * x e ≤ α * totalRankGain M H ∧
      ∑ e : Fin n, w e * x e ≤
        (α * (k : ℝ) / (1 - (α ^ L)⁻¹)) * ∑ e ∈ Tids, w e) := by sorry

theorem epsilon_approximation_parameters (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    let α : ℝ := 1 + ε / (2 * (k : ℝ))
    1 < α ∧
    ∀ L : ℕ, 1 ≤ L →
      Real.log (2 * ((k : ℝ) + ε) / ε) / Real.log α ≤ (L : ℝ) →
      α * (k : ℝ) / (1 - (α ^ L)⁻¹) ≤ (k : ℝ) + ε := by sorry

theorem pruning_mass_loss_sharp (α : ℝ) (hα : 1 < α) (L : ℕ) (hL : 1 ≤ L)
    (β : ℝ) (hβ : α < β) :
    let B : Fin (L + 1) → Set Unit := fun _ => {()}
    let w : Fin (L + 1) → ℝ := fun i => β ^ i.val
    (∃ (hist : Fin (L + 2) → List (SavedRecord Unit (Fin (L + 1))))
      (chains : Fin (L + 2) → List (Chain Unit (Fin (L + 1)))),
      IsPrunedRun rankOneMatroid B w α L hist chains ∧
      totalRankGain rankOneMatroid (hist (Fin.last (L + 1))) = β ^ L ∧
      totalRankGain rankOneMatroid
        (droppedRecords L (chains (Fin.last (L + 1))) (hist (Fin.last (L + 1)))) = 1) ∧
    (∀ c : ℝ, c < (α ^ L)⁻¹ →
      ∃ (β' : ℝ)
        (hist : Fin (L + 2) → List (SavedRecord Unit (Fin (L + 1))))
        (chains : Fin (L + 2) → List (Chain Unit (Fin (L + 1)))),
        α < β' ∧
        IsPrunedRun rankOneMatroid B (fun i => β' ^ i.val) α L hist chains ∧
        c * totalRankGain rankOneMatroid (hist (Fin.last (L + 1))) <
          totalRankGain rankOneMatroid
            (droppedRecords L (chains (Fin.last (L + 1))) (hist (Fin.last (L + 1))))) := by sorry

theorem submodular_monotone_approximation
    {E : Type*} (M : FiniteRankMatroid E) {n k : ℕ} (hk : 1 ≤ k) (α : ℝ) (hα : 1 < α)
    (tailLen : Option ℕ) (htail : ∀ L, tailLen = some L → 1 ≤ L)
    (B : Fin n → Set E) (f : Finset (Fin n) → ℝ)
    (hf : IsNonnegSubmodular f) (hmono : IsMonotoneSetFn f)
    (hrank : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k)
    (hist : Fin (n + 1) → List (SavedRecord E (Fin n)))
    (chains : Fin (n + 1) → List (Chain E (Fin n)))
    (hrun : IsSubmodularPathRun M B f α tailLen (fun _ => true) hist chains) :
    let R := optLiveRecords tailLen (chains (Fin.last n)) (hist (Fin.last n))
    let Tids := recordIdSet (reverseScan M R)
    let C := optGainFactor k α tailLen
    IsPacking M B Tids ∧
    ∀ O : Finset (Fin n), IsPacking M B O →
      f O ≤ C * (α * (k : ℝ) + α / (α - 1)) * f Tids := by sorry

theorem monotone_submodular_optimal_alpha (k : ℕ) (hk : 1 ≤ k) :
    let α : ℝ := 1 + 1 / Real.sqrt (k : ℝ)
    1 < α ∧
    α * (k : ℝ) + α / (α - 1) = (k : ℝ) + 1 + 2 * Real.sqrt (k : ℝ) ∧
    ∀ α' : ℝ, 1 < α' →
      (k : ℝ) + 1 + 2 * Real.sqrt (k : ℝ) ≤ α' * (k : ℝ) + α' / (α' - 1) := by sorry

theorem submodular_general_approximation
    {E : Type*} (M : FiniteRankMatroid E) {n k : ℕ} (hk : 1 ≤ k) (α : ℝ) (hα : 1 < α)
    (tailLen : Option ℕ) (htail : ∀ L, tailLen = some L → 1 ≤ L)
    (B : Fin n → Set E) (f : Finset (Fin n) → ℝ)
    (hf : IsNonnegSubmodular f)
    (hrank : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k)
    (hist : (Fin n → Bool) → Fin (n + 1) → List (SavedRecord E (Fin n)))
    (chains : (Fin n → Bool) → Fin (n + 1) → List (Chain E (Fin n)))
    (hrun : IsRandomizedSubmodularRun M B f α tailLen hist chains) :
    let p : ℝ := 1 / (1 + α * (k : ℝ))
    let C : ℝ := optGainFactor k α tailLen
    let Tids : (Fin n → Bool) → Finset (Fin n) := fun ω =>
      recordIdSet (reverseScan M (optLiveRecords tailLen (chains ω (Fin.last n)) (hist ω (Fin.last n))))
    (∀ ω : Fin n → Bool, IsPacking M B (Tids ω)) ∧
    ∀ O : Finset (Fin n), IsPacking M B O →
      f O ≤ (C / (1 - p)) * (α * (k : ℝ) + α / (α - 1)) * coinExpect p (fun ω => f (Tids ω)) := by sorry

theorem general_submodular_optimal_alpha (k : ℕ) (hk : 1 ≤ k) :
    let α : ℝ := 1 + Real.sqrt ((k : ℝ) + 1) / (k : ℝ)
    let p : ℝ := 1 / (1 + α * (k : ℝ))
    1 < α ∧
    (1 / (1 - p)) * (α * (k : ℝ) + α / (α - 1)) = (k : ℝ) + 2 + 2 * Real.sqrt ((k : ℝ) + 1) ∧
    ∀ α' : ℝ, 1 < α' →
      let p' : ℝ := 1 / (1 + α' * (k : ℝ))
      (k : ℝ) + 2 + 2 * Real.sqrt ((k : ℝ) + 1) ≤
        (1 / (1 - p')) * (α' * (k : ℝ) + α' / (α' - 1)) := by sorry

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
        ∑ e : Fin n, w e * x e ≤ (k : ℝ) * ∑ e ∈ Tids, w e := by sorry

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
            ∑ j : Fin k, @ite ℝ (τ ≤ ptHeight (M j) (gjsCompPts elem S j) (elem i))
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
      ∀ x : Fin n → ℝ, (∀ i : Fin n, 0 ≤ x i) →
        (∀ (j : Fin k) (F : Set E), (M j).IsFlat F →
          ∑ i : Fin n, (@ite ℝ (elem i ∈ F) (Classical.propDecidable _) 1 0) * x i ≤
            ((M j).rank F : ℝ)) →
        ∑ e : Fin n, w e * x e ≤ (k : ℝ) * ∑ e ∈ Tids, w e) := by sorry

theorem linearSubspaceMatroid_submodule_isModularFlat (K : Type*) [Field K] (r : ℕ)
    (W : Submodule K (Fin r → K)) :
    (linearSubspaceMatroid K r).IsModularFlat (W : Set (Fin r → K)) := by sorry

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
          ∑ i ∈ I, (P i).length ↔ AreGroupedColsIndep P I)) ∧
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
          (∀ t : Fin (n + 1), (liveRecordIds L (chains t)).card ≤ r * L ∧
            ∀ incoming : Fin n, (insert incoming (liveRecordIds L (chains t))).card ≤ r * L + 1) ∧
          let R := liveRecords L (chains (Fin.last n)) (hist (Fin.last n))
          let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n))
            ((reverseScan M R).map SavedRecord.id)
          AreGroupedColsIndep P Tids ∧
          (∀ x : Fin n → ℝ, IsFractionalPacking M B x →
            ∑ i : Fin n, w i * x i ≤ ((k : ℝ) + ε) * ∑ i ∈ Tids, w i) ∧
          (∀ O : Finset (Fin n), AreGroupedColsIndep P O →
            ∑ i ∈ O, w i ≤ ((k : ℝ) + ε) * ∑ i ∈ Tids, w i)) := by sorry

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
        IsPacking M B I → ∑ _ ∈ I, (1 : ℝ) ≤ 1) := by sorry

end ModularFlatPacking
