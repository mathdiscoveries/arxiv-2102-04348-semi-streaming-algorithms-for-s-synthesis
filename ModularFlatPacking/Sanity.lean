/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Rat.Defs
public import ModularFlatPacking

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sanity Tests & Hypothesis-Satisfiability Witnesses (`ModularFlatPacking`)

Provides:
1. Affirmative and negative behavioral tests exercising every public definition and structure in
   `Challenge.lean` (explicitly naming each specification identifier, without dot-notation hiding).
2. Exact kernel-bound hypothesis-satisfiability witnesses for every binder-bearing compared theorem
   in `comparator.json` (plus nontrivial `n ≥ 1` affirmative witnesses showing concrete admissions).
-/

@[expose] public section

namespace ModularFlatPacking.Sanity

open Finset ModularFlatPacking

/-! ### Part 1: Affirmative and Negative Definition Tests -/

theorem sanity_rankOne_pos :
    FiniteRankMatroid.IsFlat rankOneMatroid ({()} : Set Unit) ∧
    FiniteRankMatroid.IsIndep rankOneMatroid ({()} : Finset Unit) ∧
    FiniteRankMatroid.IsBasis rankOneMatroid ({()} : Set Unit) ({()} : Finset Unit) ∧
    FiniteRankMatroid.rankDrop rankOneMatroid ({()} : Set Unit) ({()} : Set Unit) = 1 ∧
    FiniteRankMatroid.IsModularFlat rankOneMatroid ({()} : Set Unit) := by
  have hrk1 : rankOneMatroid.rank ({()} : Set Unit) = 1 := by simp [rankOneMatroid]
  have hflat : FiniteRankMatroid.IsFlat rankOneMatroid ({()} : Set Unit) := by
    apply Set.Subset.antisymm _ (rankOneMatroid.subset_cl _)
    intro x _; cases x; rfl
  have hind : FiniteRankMatroid.IsIndep rankOneMatroid ({()} : Finset Unit) := by
    simp [FiniteRankMatroid.IsIndep, hrk1]
  have hbas : FiniteRankMatroid.IsBasis rankOneMatroid ({()} : Set Unit) ({()} : Finset Unit) :=
    ⟨by simp, hind, by simp [hrk1]⟩
  have hdrop : FiniteRankMatroid.rankDrop rankOneMatroid ({()} : Set Unit) ({()} : Set Unit) = 1 := by
    simp [FiniteRankMatroid.rankDrop, hrk1]
  have hmod : FiniteRankMatroid.IsModularFlat rankOneMatroid ({()} : Set Unit) :=
    isModularFlat_of_rank_le_one rankOneMatroid hflat (by omega)
  exact ⟨hflat, hind, hbas, hdrop, hmod⟩

theorem sanity_uniform34_neg :
    ¬ FiniteRankMatroid.IsModularFlat uniform34 ({0, 1} : Set (Fin 4)) ∧
    ¬ FiniteRankMatroid.IsIndep uniform34 (Finset.univ : Finset (Fin 4)) ∧
    ¬ FiniteRankMatroid.IsFlat uniform34 ({0, 1, 2} : Set (Fin 4)) ∧
    ¬ FiniteRankMatroid.IsBasis uniform34 (Set.univ : Set (Fin 4)) ({0, 1} : Finset (Fin 4)) := by
  classical
  have hcl3 : (3 : Fin 4) ∈ FiniteRankMatroid.cl uniform34 ({0, 1, 2} : Set (Fin 4)) := by
    show uniform34.rank (insert (3 : Fin 4) ({0, 1, 2} : Set (Fin 4))) =
      uniform34.rank ({0, 1, 2} : Set (Fin 4))
    have h1 : @Finset.filter (Fin 4) (fun z => z ∈ insert (3 : Fin 4) ({0, 1, 2} : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ = Finset.univ := by
      ext z; fin_cases z <;> simp
    have h2 : @Finset.filter (Fin 4) (fun z => z ∈ ({0, 1, 2} : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ = {0, 1, 2} := by
      ext z; simp
    change min 3 (@Finset.filter (Fin 4) (fun z => z ∈ insert (3 : Fin 4) ({0, 1, 2} : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ).card =
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ ({0, 1, 2} : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ).card
    rw [h1, h2]
    decide
  have hnotflat3 : ¬ FiniteRankMatroid.IsFlat uniform34 ({0, 1, 2} : Set (Fin 4)) := by
    intro hf
    have h3 : (3 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)) := hf ▸ hcl3
    simp at h3
  have hnotind : ¬ FiniteRankMatroid.IsIndep uniform34 (Finset.univ : Finset (Fin 4)) := by
    unfold FiniteRankMatroid.IsIndep
    have h : @Finset.filter (Fin 4) (fun z => z ∈ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ = Finset.univ := by ext z; simp
    change min 3 (@Finset.filter (Fin 4) (fun z => z ∈ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ).card ≠ (Finset.univ : Finset (Fin 4)).card
    rw [h]
    decide
  have hnotmod : ¬ FiniteRankMatroid.IsModularFlat uniform34 ({0, 1} : Set (Fin 4)) := by
    intro hmod
    have hbd := uniform_3_4_nonmodular_boundary
    exact hbd.2.2.2.2 (fun t _ => hmod.2 _ (uniform34.isFlat_cl _))
  have hnotbas : ¬ FiniteRankMatroid.IsBasis uniform34 (Set.univ : Set (Fin 4)) ({0, 1} : Finset (Fin 4)) := by
    rintro ⟨_, _, hrk⟩
    have h1 : @Finset.filter (Fin 4) (fun z => z ∈ (({0, 1} : Finset (Fin 4)) : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ = {0, 1} := by ext z; simp
    have h2 : @Finset.filter (Fin 4) (fun z => z ∈ (Set.univ : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ = Finset.univ := by ext z; simp
    change min 3 (@Finset.filter (Fin 4) (fun z => z ∈ (({0, 1} : Finset (Fin 4)) : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ).card =
      min 3 (@Finset.filter (Fin 4) (fun z => z ∈ (Set.univ : Set (Fin 4)))
        (fun _ => Classical.propDecidable _) Finset.univ).card at hrk
    rw [h1, h2] at hrk
    revert hrk; decide
  exact ⟨hnotmod, hnotind, hnotflat3, hnotbas⟩

theorem sanity_packing_and_fractional_pos_neg :
    IsPacking rankOneMatroid (fun _ : Fin 2 => ({()} : Set Unit)) ({0} : Finset (Fin 2)) ∧
    ¬ IsPacking rankOneMatroid (fun _ : Fin 2 => ({()} : Set Unit)) (Finset.univ : Finset (Fin 2)) ∧
    IsFractionalPacking rankOneMatroid (fun _ : Fin 2 => ({()} : Set Unit)) (fun _ => (1 / 2 : ℝ)) ∧
    ¬ IsFractionalPacking rankOneMatroid (fun _ : Fin 2 => ({()} : Set Unit)) (fun _ => (1 : ℝ)) := by
  have hrk1 : rankOneMatroid.rank ({()} : Set Unit) = 1 := by simp [rankOneMatroid]
  have hp1 : IsPacking rankOneMatroid (fun _ : Fin 2 => ({()} : Set Unit)) ({0} : Finset (Fin 2)) := by
    unfold IsPacking
    have hu : (⋃ e ∈ ({0} : Finset (Fin 2)), ({()} : Set Unit)) = {()} := by ext x; simp
    rw [hu, Finset.sum_singleton]
  have hnp2 : ¬ IsPacking rankOneMatroid (fun _ : Fin 2 => ({()} : Set Unit)) (Finset.univ : Finset (Fin 2)) := by
    unfold IsPacking
    have hu : (⋃ e ∈ (Finset.univ : Finset (Fin 2)), ({()} : Set Unit)) = {()} := by
      ext x; cases x; simp
    rw [hu, hrk1]
    simp [hrk1]
  have hfp : IsFractionalPacking rankOneMatroid (fun _ : Fin 2 => ({()} : Set Unit)) (fun _ => (1 / 2 : ℝ)) := by
    refine ⟨fun _ => by norm_num, fun F _ => ?_⟩
    by_cases hF : F.Nonempty
    · have hFr : rankOneMatroid.rank F = 1 := by simp [rankOneMatroid, hF]
      have hUr : rankOneMatroid.rank (({()} : Set Unit) ∪ F) = 1 := by simp [rankOneMatroid]
      have hd : rankOneMatroid.rankDrop {()} F = 1 := by
        unfold FiniteRankMatroid.rankDrop; rw [hrk1, hFr, hUr]
      simp [hd, hFr]
    · have hF0 : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
      subst hF0
      simp [FiniteRankMatroid.rankDrop, rankOneMatroid.rank_empty]
  have hnfp : ¬ IsFractionalPacking rankOneMatroid (fun _ : Fin 2 => ({()} : Set Unit)) (fun _ => (1 : ℝ)) := by
    intro h
    have hF := h.2 ({()} : Set Unit) sanity_rankOne_pos.1
    have hd : rankOneMatroid.rankDrop ({()} : Set Unit) ({()} : Set Unit) = 1 := sanity_rankOne_pos.2.2.2.1
    simp [hd, hrk1] at hF
  exact ⟨hp1, hnp2, hfp, hnfp⟩

theorem sanity_stepIntegral_and_levels_pos_neg :
    staircaseSum 0 [2] (fun _ => 3) = 6 ∧
    posLevels ({2} : Finset ℝ) = [2] ∧
    stepIntegral ({2} : Finset ℝ) (fun _ => 3) = 6 ∧
    ptLabels [((), (2 : ℝ))] = {2} ∧
    levelPts [((), (2 : ℝ))] 1 = {()} ∧
    levelFlat rankOneMatroid [((), (2 : ℝ))] 1 = {()} ∧
    flatPrice rankOneMatroid [((), (2 : ℝ))] {()} = 2 ∧
    ptHeight rankOneMatroid [((), (2 : ℝ))] () = 2 ∧
    seqHeights rankOneMatroid [((), (2 : ℝ))] 1 [()] = [2] ∧
    seqLabels rankOneMatroid [((), (2 : ℝ))] 1 [()] = [3] ∧
    (seqInsertAux rankOneMatroid [((), (2 : ℝ))] 1 [()]).2.2 = [3] ∧
    ¬ (levelPts [((), (2 : ℝ))] 3 = {()}) := by
  have hpos2 : posLevels ({2} : Finset ℝ) = [2] := posLevels_singleton_pos (by norm_num)
  have hst : staircaseSum 0 [2] (fun _ => 3) = 6 := by simp [staircaseSum]; norm_num
  have hsi : stepIntegral ({2} : Finset ℝ) (fun _ => 3) = 6 := by
    unfold stepIntegral; rw [hpos2]; exact hst
  have hlbl : ptLabels [((), (2 : ℝ))] = {2} := by
    ext t; rw [mem_ptLabels_iff]; simp [eq_comm]
  have hpts1 : levelPts [((), (2 : ℝ))] 1 = {()} := by
    ext x; cases x; simp [levelPts]
  have hpts2 : levelPts [((), (2 : ℝ))] 2 = {()} := by
    ext x; cases x; simp [levelPts]
  have hfl1 : levelFlat rankOneMatroid [((), (2 : ℝ))] 1 = {()} := by
    unfold levelFlat; rw [hpts1, sanity_rankOne_pos.1]
  have hfl2 : levelFlat rankOneMatroid [((), (2 : ℝ))] 2 = {()} := by
    unfold levelFlat; rw [hpts2, sanity_rankOne_pos.1]
  have hpr : flatPrice rankOneMatroid [((), (2 : ℝ))] {()} = 2 := by
    unfold flatPrice stepIntegral
    rw [hlbl, hpos2]
    simp [staircaseSum, hfl2, sanity_rankOne_pos.2.2.2.1]
  have hht : ptHeight rankOneMatroid [((), (2 : ℝ))] () = 2 := by
    simp [ptHeight, hfl2]
  have hsh : seqHeights rankOneMatroid [((), (2 : ℝ))] 1 [()] = [2] := by
    simp [seqHeights, seqInsertAux, hht]
  have hsl : seqLabels rankOneMatroid [((), (2 : ℝ))] 1 [()] = [3] := by
    simp [seqLabels, seqInsertAux, hht]; norm_num
  have hnot3 : ¬ (levelPts [((), (2 : ℝ))] 3 = {()}) := by
    intro h
    have hmem : () ∈ levelPts [((), (2 : ℝ))] 3 := by rw [h]; rfl
    simp [levelPts] at hmem
    norm_num at hmem
  exact ⟨hst, hpos2, hsi, hlbl, hpts1, hfl1, hpr, hht, hsh, hsl, hsl, hnot3⟩

theorem sanity_adapted_and_records_pos_neg :
    IsAdaptedBasis rankOneMatroid [] {()} [()] ∧
    ¬ IsAdaptedBasis rankOneMatroid [] {()} [] ∧
    (let r : SavedRecord Unit (Fin 1) :=
       { id := 0, block := {()}, weight := 2, price := 0, gain := 2,
         basis := [()], heights := [0], labels := [2] }
     recordPts r = [((), 2)] ∧
     stackPts [r] = [((), 2)] ∧
     totalRankGain rankOneMatroid [r] = 2 ∧
     recordWeightSum [r] = 2 ∧
     recordGainSum [r] = 2 ∧
     IsValidAdmissionStep rankOneMatroid [] r ∧
     IsValidHistory rankOneMatroid [r] ∧
     reverseScanAccepts rankOneMatroid [] ∅ r ∧
     reverseScanRev rankOneMatroid [r] [] ∅ = [r] ∧
     reverseScan rankOneMatroid [r] = [r] ∧
     ¬ reverseScanAccepts rankOneMatroid [] {()} r) := by
  have hbas_ad : IsAdaptedBasis rankOneMatroid [] {()} [()] := by
    refine ⟨List.nodup_singleton (), ?_, List.pairwise_singleton _ _, fun t _ => ?_⟩
    · simpa using sanity_rankOne_pos.2.2.1
    · have hemp : levelFlat rankOneMatroid [] t = ∅ := by
        unfold levelFlat
        have hpts0 : levelPts ([] : List (Unit × ℝ)) t = ∅ := by ext x; simp [levelPts]
        rw [hpts0]
        apply Set.Subset.antisymm _ (rankOneMatroid.subset_cl _)
        intro z hz
        have h1 : rankOneMatroid.rank (insert z (∅ : Set Unit)) = 1 := by
          simp [rankOneMatroid, Set.Nonempty]
        have h0 : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
        have hz' : rankOneMatroid.rank (insert z (∅ : Set Unit)) = rankOneMatroid.rank ∅ := hz
        omega
      rw [hemp, Set.inter_empty]
      convert (show rankOneMatroid.IsBasis (∅ : Set Unit) ∅ from
        ⟨by simp, rankOneMatroid.isIndep_empty, by simp [rankOneMatroid.rank_empty]⟩)
      ext z; simp
  have hnot_ad : ¬ IsAdaptedBasis rankOneMatroid [] {()} [] := by
    intro h
    have hrk := h.2.1.2.2
    simp [rankOneMatroid] at hrk
  let r : SavedRecord Unit (Fin 1) :=
    { id := 0, block := {()}, weight := 2, price := 0, gain := 2,
      basis := [()], heights := [0], labels := [2] }
  have hrk1 : rankOneMatroid.rank ({()} : Set Unit) = 1 := by simp [rankOneMatroid]
  have hstep : IsValidAdmissionStep rankOneMatroid [] r := by
    refine ⟨by simp [r, flatPrice, stackPts, ptLabels, stepIntegral, posLevels_empty, staircaseSum],
      by simp [r], by norm_num [r],
      fun t _ => sanity_rankOne_pos.2.2.2.2.2 _ (rankOneMatroid.isFlat_cl _),
      hbas_ad, by simp [r, ptHeight, stackPts], by simp [r, ptHeight, stackPts]⟩
  have hhist : IsValidHistory rankOneMatroid [r] :=
    IsValidHistory.snoc [] r IsValidHistory.nil hstep
  have hacc : reverseScanAccepts rankOneMatroid [] ∅ r := by
    intro j hj
    have hj0 : j = 0 := by simp [r] at hj; omega
    subst hj0
    intro hcl
    have hemp : (∅ : Set Unit) ∪ levelPts (stackPts ([] : List (SavedRecord Unit (Fin 1))))
        (r.labels.getD 0 0) ∪ {x : Unit | x ∈ r.basis.take 0} = ∅ := by
      ext x; simp [levelPts, stackPts]
    rw [hemp] at hcl
    have h1 : rankOneMatroid.rank (insert r.basis[0] (∅ : Set Unit)) = 1 := by
      simp [rankOneMatroid, Set.Nonempty]
    have h0 : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
    have h' : rankOneMatroid.rank (insert r.basis[0] (∅ : Set Unit)) = rankOneMatroid.rank ∅ := hcl
    omega
  have hnacc : ¬ reverseScanAccepts rankOneMatroid [] {()} r := by
    intro h
    have h0 := h 0 (by simp [r])
    apply h0
    apply rankOneMatroid.subset_cl
    left; left; rfl
  have hrev_eq : reverseScanRev rankOneMatroid [r] [] ∅ = [r] := by
    simp only [reverseScanRev]
    split_ifs with h
    · rfl
    · exact (h hacc).elim
  refine ⟨hbas_ad, hnot_ad, rfl, by simp [stackPts, recordPts], by simp [totalRankGain, hrk1],
    by simp [recordWeightSum], by simp [recordGainSum], hstep, hhist, hacc,
    hrev_eq, by simpa only [reverseScan, List.reverse_cons, List.reverse_nil, List.nil_append] using hrev_eq,
    hnacc⟩

theorem sanity_chains_pos_neg :
    FiniteRankMatroid.fundamentalCircuit rankOneMatroid ({()} : Finset Unit) () = {()} ∧
    (let e0 : ChainEntry Unit (Fin 1) := { pt := (), label := 1, gain := 1, recId := 0 }
     let e1 : ChainEntry Unit (Fin 1) := { pt := (), label := 3, gain := 2, recId := 0 }
     let ch : Chain Unit (Fin 1) := { tip := e1, older := [e0] }
     Chain.entries ch = [e1, e0] ∧
     Chain.tail 1 ch = [e1] ∧
     Chain.dropped 1 ch = [e0] ∧
     chainTipSet [ch] = {()} ∧
     liveRecordIds 1 [ch] = {0} ∧
     liveRecords 1 [ch] [] = [] ∧
     droppedRecords 1 [ch] [] = [] ∧
     IsChainPointStep rankOneMatroid [] [{ tip := e0, older := [] }] e0 ∧
     IsChainBatchStep rankOneMatroid [] [e0] [{ tip := e0, older := [] }] ∧
     ¬ IsChainPointStep rankOneMatroid [{ tip := e0, older := [] }]
         [{ tip := e1, older := [] }, { tip := e0, older := [] }] e1) := by
  have hfc : FiniteRankMatroid.fundamentalCircuit rankOneMatroid ({()} : Finset Unit) () = {()} := by
    ext x; cases x
    unfold FiniteRankMatroid.fundamentalCircuit
    rw [@Finset.mem_filter Unit _ (fun _ => Classical.propDecidable _) _ ()]
    simp only [Finset.mem_singleton, true_and, iff_true]
    have her : @Finset.erase Unit (Classical.decEq Unit) ({()} : Finset Unit) () = ∅ := by simp
    rw [her, Finset.coe_empty]
    intro hcl
    have h1 : rankOneMatroid.rank (insert () (∅ : Set Unit)) = 1 := by
      simp [rankOneMatroid, Set.Nonempty]
    have h0 : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
    have h' : rankOneMatroid.rank (insert () (∅ : Set Unit)) = rankOneMatroid.rank ∅ := hcl
    omega
  let e0 : ChainEntry Unit (Fin 1) := { pt := (), label := 1, gain := 1, recId := 0 }
  let e1 : ChainEntry Unit (Fin 1) := { pt := (), label := 3, gain := 2, recId := 0 }
  let ch : Chain Unit (Fin 1) := { tip := e1, older := [e0] }
  have hpt_step : IsChainPointStep rankOneMatroid [] [{ tip := e0, older := [] }] e0 := by
    left
    refine ⟨?_, rfl⟩
    have hemp : chainTipSet ([] : List (Chain Unit (Fin 1))) = ∅ := by simp [chainTipSet]
    rw [hemp, Finset.coe_empty]
    intro hcl
    have h1 : rankOneMatroid.rank (insert e0.pt (∅ : Set Unit)) = 1 := by
      simp [rankOneMatroid, Set.Nonempty]
    have h0 : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
    have h' : rankOneMatroid.rank (insert e0.pt (∅ : Set Unit)) = rankOneMatroid.rank ∅ := hcl
    omega
  have hnot_step : ¬ IsChainPointStep rankOneMatroid [{ tip := e0, older := [] }]
      [{ tip := e1, older := [] }, { tip := e0, older := [] }] e1 := by
    rintro (⟨hnc, _⟩ | ⟨_, pref, suff, c, hEq, _, _, hEq'⟩)
    · apply hnc
      apply rankOneMatroid.subset_cl
      have ht : chainTipSet [{ tip := e0, older := [] }] = {()} := by
        ext z; cases z; simp [chainTipSet, e0]
      rw [ht]; simp [e1]
    · have hl1 := congrArg List.length hEq
      have hl2 := congrArg List.length hEq'
      simp at hl1 hl2
      omega
  refine ⟨hfc, rfl, rfl, rfl,
    by ext z; cases z; simp [chainTipSet],
    by ext z; fin_cases z; simp [liveRecordIds, Chain.tail, Chain.entries],
    rfl, rfl, hpt_step, IsChainBatchStep.cons _ _ _ _ _ hpt_step (IsChainBatchStep.nil _),
    hnot_step⟩

theorem sanity_submodular_and_scope_pos_neg :
    IsNonnegSubmodular (fun s : Finset (Fin 1) => (s.card : ℝ)) ∧
    IsMonotoneSetFn (fun s : Finset (Fin 1) => (s.card : ℝ)) ∧
    ¬ IsMonotoneSetFn (fun s : Finset (Fin 1) => if s = ∅ then (1 : ℝ) else 0) ∧
    ¬ IsNonnegSubmodular (fun s : Finset (Fin 1) => -(s.card : ℝ)) ∧
    recordIdSet ([] : List (SavedRecord Unit (Fin 1))) = ∅ ∧
    optLiveRecords (E := Unit) (n := 1) none [] [] = [] ∧
    optLossCoeff 2 none = 0 ∧
    optGainFactor 1 2 none = 1 ∧
    coinProb (n := 1) (1 / 2) (fun _ => true) = 1 / 2 ∧
    coinExpect (n := 1) (1 / 2) (fun _ => (3 : ℝ)) = 3 ∧
    compSlice ({((0 : Fin 1), ())} : Set (Fin 1 × Unit)) 0 = {()} ∧
    (directSumMatroid (fun _ : Fin 1 => rankOneMatroid)).rank
      (matchoidItemFlat (fun _ : Fin 1 => rankOneMatroid) Finset.univ ()) = 1 ∧
    (linearSubspaceMatroid ℚ 1).rank (coordSubspace ℚ 1 Finset.univ : Set (Fin 1 → ℚ)) = 1 ∧
    (linearSubspaceMatroid ℚ 1).rank (sharpLinearBlock ℚ 1 0) = 1 := by
  have hsub : IsNonnegSubmodular (fun s : Finset (Fin 1) => (s.card : ℝ)) := by
    refine ⟨by simp, fun _ => Nat.cast_nonneg _, fun A B e hAB heB => ?_⟩
    dsimp only
    have heA : e ∉ A := fun h => heB (hAB h)
    rw [Finset.card_insert_of_notMem heB, Finset.card_insert_of_notMem heA]
    simp
  have hmono : IsMonotoneSetFn (fun s : Finset (Fin 1) => (s.card : ℝ)) := fun A B hAB => by
    dsimp only
    exact_mod_cast Finset.card_le_card hAB
  have hnotmono : ¬ IsMonotoneSetFn (fun s : Finset (Fin 1) => if s = ∅ then (1 : ℝ) else 0) := by
    intro hm
    have h := hm ∅ ({0} : Finset (Fin 1)) (Finset.empty_subset _)
    simp at h
    norm_num at h
  have hnotsub : ¬ IsNonnegSubmodular (fun s : Finset (Fin 1) => -(s.card : ℝ)) := by
    intro hs
    have h := hs.2.1 ({0} : Finset (Fin 1))
    simp at h
    norm_num at h
  have hds : (directSumMatroid (fun _ : Fin 1 => rankOneMatroid)).rank
      (matchoidItemFlat (fun _ : Fin 1 => rankOneMatroid) Finset.univ ()) = 1 := by
    have h := (matchoidItemFlat_isModularFlat (fun _ : Fin 1 => rankOneMatroid) Finset.univ ()
      (fun _ _ hcl => by
        have h1 : rankOneMatroid.rank (insert () (∅ : Set Unit)) = 1 := by
          simp [rankOneMatroid, Set.Nonempty]
        have h0 : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
        have h' : rankOneMatroid.rank (insert () (∅ : Set Unit)) = rankOneMatroid.rank ∅ := hcl
        omega)).2
    simpa using h
  have hlin : (linearSubspaceMatroid ℚ 1).rank (coordSubspace ℚ 1 Finset.univ : Set (Fin 1 → ℚ)) = 1 := by
    rw [linearSubspaceMatroid_rank_coordSet]; simp
  have hsh : (linearSubspaceMatroid ℚ 1).rank (sharpLinearBlock ℚ 1 0) = 1 := by
    have h := (factor_k_sharp_linear_blocks ℚ 1 (le_refl 1) 1 (le_refl 1)).1 0
    simpa using h.2
  refine ⟨hsub, hmono, hnotmono, hnotsub,
    by simp [recordIdSet], rfl, rfl, by simp [optGainFactor, optLossCoeff],
    by simp [coinProb], by rw [coinExpect_const],
    by ext x; cases x; simp [compSlice], hds, hlin, hsh⟩

theorem sanity_recordChainEntries_and_runs_pos :
    let r : SavedRecord Unit (Fin 1) :=
      { id := 0, block := {()}, weight := 2, price := 0, gain := 2,
        basis := [()], heights := [0], labels := [2] }
    (recordChainEntries r).length = 1 ∧
    IsUnprunedRun rankOneMatroid (n := 0) Fin.elim0 Fin.elim0 1 (fun _ => []) ∧
    IsPrunedRun rankOneMatroid (n := 0) Fin.elim0 Fin.elim0 2 1 (fun _ => []) (fun _ => []) ∧
    IsSubmodularPathRun rankOneMatroid (n := 0) Fin.elim0 (fun _ => 0) 2 none (fun _ => true)
      (fun _ => []) (fun _ => []) ∧
    IsRandomizedSubmodularRun rankOneMatroid (n := 0) Fin.elim0 (fun _ => 0) 2 none
      (fun _ _ => []) (fun _ _ => []) := by
  exact ⟨rfl, ⟨rfl, fun i => Fin.elim0 i⟩, ⟨rfl, rfl, fun i => Fin.elim0 i⟩,
    ⟨rfl, rfl, fun i => Fin.elim0 i⟩, ⟨fun _ => ⟨rfl, rfl, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩⟩

/-! ### Part 2: Exact Kernel-Bound Hypothesis-Satisfiability Witnesses (19 Binder-Bearing Compared Theorems; 16 with Prop Hypotheses) -/

theorem witness_packing_indicator_isFractionalPacking :
    ∃ (α : Type) (M : FiniteRankMatroid α) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (B : ι → Set α) (I : Finset ι) (_ : IsPacking M B I), True :=
  ⟨Unit, rankOneMatroid, Fin 1, inferInstance, inferInstance, fun _ => {()}, {0},
   by unfold IsPacking; simp [rankOneMatroid], trivial⟩

theorem witness_exists_adapted_basis :
    ∃ (α : Type) (_M : FiniteRankMatroid α) (_P : List (α × ℝ)) (_B : Set α), True :=
  ⟨Unit, rankOneMatroid, [], {()}, trivial⟩

theorem witness_local_modularity_criterion :
    ∃ (α : Type) (_M : FiniteRankMatroid α) (_P : List (α × ℝ)) (_B : Set α), True :=
  ⟨Unit, rankOneMatroid, [], {()}, trivial⟩

theorem witness_reverseScan_guarantees :
    ∃ (E ι : Type) (M : FiniteRankMatroid E) (H R : List (SavedRecord E ι))
      (_ : IsValidHistory M H) (_ : R.Sublist H), True :=
  ⟨Unit, Unit, rankOneMatroid, [], [], IsValidHistory.nil, List.Sublist.refl [], trivial⟩

theorem witness_unpruned_fractional_approximation :
    ∃ (E : Type) (M : FiniteRankMatroid E) (n k : ℕ) (α : ℝ) (_ : 1 ≤ α)
      (B : Fin n → Set E) (w : Fin n → ℝ)
      (_ : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k)
      (hist : Fin (n + 1) → List (SavedRecord E (Fin n)))
      (_ : IsUnprunedRun M B w α hist), True :=
  ⟨Unit, rankOneMatroid, 0, 1, 1, le_refl 1, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
   fun _ => [], ⟨rfl, fun i => Fin.elim0 i⟩, trivial⟩

theorem witness_conjecture23_fractional_bound :
    ∃ (E : Type) (M : FiniteRankMatroid E) (n k : ℕ)
      (B : Fin n → Set E) (_w : Fin n → ℝ)
      (_ : ∀ i : Fin n, M.IsModularFlat (B i))
      (_ : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k), True :=
  ⟨Unit, rankOneMatroid, 1, 1, fun _ => {()}, fun _ => 1,
   fun _ => sanity_rankOne_pos.2.2.2.2, fun _ => by simp [rankOneMatroid], trivial⟩

theorem witness_exists_prunedRun :
    ∃ (E : Type) (M : FiniteRankMatroid E) (n : ℕ)
      (B : Fin n → Set E) (_w : Fin n → ℝ)
      (α : ℝ) (_ : 1 < α) (L : ℕ) (_ : 1 ≤ L)
      (_ : ∀ i : Fin n, M.IsModularFlat (B i)), True :=
  ⟨Unit, rankOneMatroid, 1, fun _ => {()}, fun _ => 1, 2, by norm_num, 1, le_refl 1,
   fun _ => sanity_rankOne_pos.2.2.2.2, trivial⟩

theorem witness_pruned_fractional_approximation :
    ∃ (E : Type) (M : FiniteRankMatroid E) (n k L : ℕ) (_ : 1 ≤ L) (α : ℝ) (_ : 1 < α)
      (B : Fin n → Set E) (w : Fin n → ℝ)
      (_ : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k)
      (hist : Fin (n + 1) → List (SavedRecord E (Fin n)))
      (chains : Fin (n + 1) → List (Chain E (Fin n)))
      (_ : IsPrunedRun M B w α L hist chains), True := by
  obtain ⟨hist, chains, hrun, _, _⟩ := (pruning_mass_loss_sharp 2 (by norm_num) 1 (le_refl 1) 3 (by norm_num)).1
  exact ⟨Unit, rankOneMatroid, 2, 1, 1, le_refl 1, 2, by norm_num, fun _ => {()},
    fun i => (3 : ℝ) ^ i.val, fun _ => by simp [rankOneMatroid], hist, chains, hrun, trivial⟩

theorem witness_epsilon_approximation_parameters :
    ∃ (k : ℕ) (_ : 1 ≤ k) (ε : ℝ) (_ : 0 < ε), True :=
  ⟨1, le_refl 1, 1, by norm_num, trivial⟩

theorem witness_pruning_mass_loss_sharp :
    ∃ (α : ℝ) (_ : 1 < α) (L : ℕ) (_ : 1 ≤ L) (β : ℝ) (_ : α < β), True :=
  ⟨2, by norm_num, 1, le_refl 1, 3, by norm_num, trivial⟩

private lemma sanity_submod_n3_ensemble :
    ∃ (f : Finset (Fin 3) → ℝ)
      (hist : (Fin 3 → Bool) → Fin 4 → List (SavedRecord Unit (Fin 3)))
      (chains : (Fin 3 → Bool) → Fin 4 → List (Chain Unit (Fin 3))),
      IsNonnegSubmodular f ∧
      IsMonotoneSetFn f ∧
      IsRandomizedSubmodularRun rankOneMatroid (fun _ : Fin 3 => ({()} : Set Unit))
        f 2 (some 1) hist chains ∧
      recordIdSet (hist (fun _ => true) (Fin.last 3)) = {0, 2} ∧
      liveRecordIds 1 (chains (fun _ => true) (Fin.last 3)) = {2} ∧
      hist (fun _ => false) (Fin.last 3) = [] := by
  let wt : Fin 3 → ℝ := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 5
  let f : Finset (Fin 3) → ℝ := fun S => ∑ i ∈ S, wt i
  have hwt_pos : ∀ i : Fin 3, 0 ≤ wt i := fun i => by fin_cases i <;> norm_num [wt]
  have hf_sub : IsNonnegSubmodular f := by
    refine ⟨by simp [f], fun S => Finset.sum_nonneg (fun i _ => hwt_pos i), fun A B e hAB heB => ?_⟩
    have heA : e ∉ A := fun h => heB (hAB h)
    simp only [f, Finset.sum_insert heB, Finset.sum_insert heA, add_sub_cancel_right, le_refl]
  have hf_mono : IsMonotoneSetFn f := fun A B hAB =>
    Finset.sum_le_sum_of_subset_of_nonneg hAB (fun i _ _ => hwt_pos i)
  have hflat1 : rankOneMatroid.IsFlat ({()} : Set Unit) := sanity_rankOne_pos.1
  have hmod1 : rankOneMatroid.IsModularFlat ({()} : Set Unit) := sanity_rankOne_pos.2.2.2.2
  have hbas1 : rankOneMatroid.IsBasis ({()} : Set Unit) ({()} : Finset Unit) := sanity_rankOne_pos.2.2.1
  have hadapt : ∀ P : List (Unit × ℝ), IsAdaptedBasis rankOneMatroid P {()} [()] := by
    intro P
    refine ⟨List.nodup_singleton (), by simpa using hbas1, List.pairwise_singleton _ _, fun t _ => ?_⟩
    by_cases hmem : () ∈ levelFlat rankOneMatroid P t
    · have hinter : ({()} : Set Unit) ∩ levelFlat rankOneMatroid P t = {()} := by
        ext x; cases x; simp [hmem]
      have hfilt : @Finset.filter Unit (fun x => x ∈ levelFlat rankOneMatroid P t)
          (fun _ => Classical.propDecidable _) (@List.toFinset Unit (Classical.decEq Unit) [()]) = {()} := by
        ext x; cases x; simp [hmem]
      rw [hinter, hfilt]; exact hbas1
    · have hinter : ({()} : Set Unit) ∩ levelFlat rankOneMatroid P t = ∅ := by
        ext x; cases x; simp [hmem]
      have hfilt : @Finset.filter Unit (fun x => x ∈ levelFlat rankOneMatroid P t)
          (fun _ => Classical.propDecidable _) (@List.toFinset Unit (Classical.decEq Unit) [()]) = ∅ := by
        ext x; cases x; simp [hmem]
      rw [hinter, hfilt]
      exact ⟨by simp, rankOneMatroid.isIndep_empty, by simp [rankOneMatroid.rank_empty]⟩
  have hprice_nil : flatPrice rankOneMatroid (stackPts ([] : List (SavedRecord Unit (Fin 3)))) {()} = 0 := by
    simp [flatPrice, stackPts, ptLabels, stepIntegral, posLevels_empty, staircaseSum]
  have hht_nil : ptHeight rankOneMatroid (stackPts ([] : List (SavedRecord Unit (Fin 3)))) () = 0 := by
    simp [ptHeight, stackPts]
  have hprice_one : ∀ (r : SavedRecord Unit (Fin 3)) (u : ℝ),
      0 < u → r.basis = [()] → r.labels = [u] →
      flatPrice rankOneMatroid (stackPts [r]) {()} = u ∧
      ptHeight rankOneMatroid (stackPts [r]) () = u := by
    intro r u hu hrb hrl
    have hpts : stackPts [r] = [((), u)] := by simp [stackPts, recordPts, hrb, hrl]
    have hlbl : ptLabels [((), u)] = {u} := by
      ext t; rw [mem_ptLabels_iff]; simp [eq_comm]
    have hfl : levelFlat rankOneMatroid [((), u)] u = {()} := by
      unfold levelFlat
      have hp : levelPts [((), u)] u = {()} := by ext x; cases x; simp [levelPts]
      rw [hp, hflat1]
    rw [hpts]
    refine ⟨?_, ?_⟩
    · unfold flatPrice stepIntegral
      rw [hlbl, posLevels_singleton_pos hu]
      simp [staircaseSum, hfl, sanity_rankOne_pos.2.2.2.1]
    · simp [ptHeight, hfl, le_of_lt hu]
  have hstep_empty : ∀ (e : ChainEntry Unit (Fin 3)),
      e.pt = () → IsChainBatchStep rankOneMatroid [] [e] [{ tip := e, older := [] }] := by
    intro e he
    refine IsChainBatchStep.cons _ _ _ _ _ ?_ (IsChainBatchStep.nil _)
    left
    refine ⟨?_, rfl⟩
    have hemp : chainTipSet ([] : List (Chain Unit (Fin 3))) = ∅ := by simp [chainTipSet]
    rw [hemp, Finset.coe_empty, he]
    intro hcl
    have ha : rankOneMatroid.rank (insert () (∅ : Set Unit)) = 1 := by
      simp [rankOneMatroid, Set.Nonempty]
    have hb : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
    have hc : rankOneMatroid.rank (insert () (∅ : Set Unit)) = rankOneMatroid.rank ∅ := hcl
    omega
  have hstep_rep : ∀ (eOld eNew : ChainEntry Unit (Fin 3)),
      eOld.pt = () → eNew.pt = () →
      IsChainBatchStep rankOneMatroid [{ tip := eOld, older := [] }] [eNew]
        [{ tip := eNew, older := [eOld] }] := by
    intro eOld eNew hOld hNew
    refine IsChainBatchStep.cons _ _ _ _ _ ?_ (IsChainBatchStep.nil _)
    right
    have htip : chainTipSet [{ tip := eOld, older := [] }] = {()} := by
      ext z; cases z; simp [chainTipSet, hOld]
    refine ⟨by rw [htip, hNew]; exact rankOneMatroid.subset_cl _ (by simp), [], [],
      { tip := eOld, older := [] }, rfl, by rw [htip, hNew, sanity_chains_pos_neg.1]; simp,
      fun c' hc' _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl; exact le_refl _, rfl⟩
  let r0 : SavedRecord Unit (Fin 3) :=
    { id := 0, block := {()}, weight := 1, price := 0, gain := 1,
      basis := [()], heights := [0], labels := [1] }
  let e0 : ChainEntry Unit (Fin 3) := { pt := (), label := 1, gain := 1, recId := 0 }
  let r1 : SavedRecord Unit (Fin 3) :=
    { id := 1, block := {()}, weight := 2, price := 0, gain := 2,
      basis := [()], heights := [0], labels := [2] }
  let e1 : ChainEntry Unit (Fin 3) := { pt := (), label := 2, gain := 2, recId := 1 }
  let r2a : SavedRecord Unit (Fin 3) :=
    { id := 2, block := {()}, weight := 5, price := 1, gain := 4,
      basis := [()], heights := [1], labels := [5] }
  let e2a : ChainEntry Unit (Fin 3) := { pt := (), label := 5, gain := 4, recId := 2 }
  let r2b : SavedRecord Unit (Fin 3) :=
    { id := 2, block := {()}, weight := 5, price := 2, gain := 3,
      basis := [()], heights := [2], labels := [5] }
  let e2b : ChainEntry Unit (Fin 3) := { pt := (), label := 5, gain := 3, recId := 2 }
  let r2c : SavedRecord Unit (Fin 3) :=
    { id := 2, block := {()}, weight := 5, price := 0, gain := 5,
      basis := [()], heights := [0], labels := [5] }
  let e2c : ChainEntry Unit (Fin 3) := { pt := (), label := 5, gain := 5, recId := 2 }
  have hrc0 : recordChainEntries r0 = [e0] := rfl
  have hrc1 : recordChainEntries r1 = [e1] := rfl
  have hrc2a : recordChainEntries r2a = [e2a] := rfl
  have hrc2b : recordChainEntries r2b = [e2b] := rfl
  have hrc2c : recordChainEntries r2c = [e2c] := rfl
  let hist : (Fin 3 → Bool) → Fin 4 → List (SavedRecord Unit (Fin 3)) := fun ω t =>
    match t.val with
    | 0 => []
    | 1 => if ω 0 then [r0] else []
    | 2 => if ω 0 then [r0] else if ω 1 then [r1] else []
    | _ =>
      if ω 0 then (if ω 2 then [r0, r2a] else [r0])
      else if ω 1 then (if ω 2 then [r1, r2b] else [r1])
      else (if ω 2 then [r2c] else [])
  let chains : (Fin 3 → Bool) → Fin 4 → List (Chain Unit (Fin 3)) := fun ω t =>
    match t.val with
    | 0 => []
    | 1 => if ω 0 then [{ tip := e0, older := [] }] else []
    | 2 =>
      if ω 0 then [{ tip := e0, older := [] }]
      else if ω 1 then [{ tip := e1, older := [] }]
      else []
    | _ =>
      if ω 0 then
        (if ω 2 then [{ tip := e2a, older := [e0] }] else [{ tip := e0, older := [] }])
      else if ω 1 then
        (if ω 2 then [{ tip := e2b, older := [e1] }] else [{ tip := e1, older := [] }])
      else
        (if ω 2 then [{ tip := e2c, older := [] }] else [])
  have hH0 : ∀ ω, hist ω (0 : Fin 3).castSucc = [] := fun _ => rfl
  have hH1 : ∀ ω, hist ω (1 : Fin 3).castSucc = (if ω 0 then [r0] else []) := fun _ => rfl
  have hH2 : ∀ ω, hist ω (2 : Fin 3).castSucc =
      (if ω 0 then [r0] else if ω 1 then [r1] else []) := fun _ => rfl
  have hH0s : ∀ ω, hist ω (0 : Fin 3).succ = (if ω 0 then [r0] else []) := fun _ => rfl
  have hH1s : ∀ ω, hist ω (1 : Fin 3).succ =
      (if ω 0 then [r0] else if ω 1 then [r1] else []) := fun _ => rfl
  have hH2s : ∀ ω, hist ω (2 : Fin 3).succ =
      (if ω 0 then (if ω 2 then [r0, r2a] else [r0])
       else if ω 1 then (if ω 2 then [r1, r2b] else [r1])
       else (if ω 2 then [r2c] else [])) := fun _ => rfl
  have hC0 : ∀ ω, chains ω (0 : Fin 3).castSucc = [] := fun _ => rfl
  have hC1 : ∀ ω, chains ω (1 : Fin 3).castSucc =
      (if ω 0 then [{ tip := e0, older := [] }] else []) := fun _ => rfl
  have hC2 : ∀ ω, chains ω (2 : Fin 3).castSucc =
      (if ω 0 then [{ tip := e0, older := [] }]
       else if ω 1 then [{ tip := e1, older := [] }]
       else []) := fun _ => rfl
  have hC0s : ∀ ω, chains ω (0 : Fin 3).succ =
      (if ω 0 then [{ tip := e0, older := [] }] else []) := fun _ => rfl
  have hC1s : ∀ ω, chains ω (1 : Fin 3).succ =
      (if ω 0 then [{ tip := e0, older := [] }]
       else if ω 1 then [{ tip := e1, older := [] }]
       else []) := fun _ => rfl
  have hC2s : ∀ ω, chains ω (2 : Fin 3).succ =
      (if ω 0 then
        (if ω 2 then [{ tip := e2a, older := [e0] }] else [{ tip := e0, older := [] }])
       else if ω 1 then
        (if ω 2 then [{ tip := e2b, older := [e1] }] else [{ tip := e1, older := [] }])
       else
        (if ω 2 then [{ tip := e2c, older := [] }] else [])) := fun _ => rfl
  have hlive0 : liveRecords 1 [{ tip := e0, older := [] }] [r0] = [r0] := by
    have hids : liveRecordIds 1 [{ tip := e0, older := [] }] = {0} := by
      ext x; fin_cases x <;> simp [liveRecordIds, Chain.tail, Chain.entries, e0]
    simp [liveRecords, hids, r0]
  have hlive1 : liveRecords 1 [{ tip := e1, older := [] }] [r1] = [r1] := by
    have hids : liveRecordIds 1 [{ tip := e1, older := [] }] = {1} := by
      ext x; fin_cases x <;> simp [liveRecordIds, Chain.tail, Chain.entries, e1]
    simp [liveRecords, hids, r1]
  have hS0 : recordIdSet [r0] = {0} := by ext x; fin_cases x <;> simp [recordIdSet, r0]
  have hS1 : recordIdSet [r1] = {1} := by ext x; fin_cases x <;> simp [recordIdSet, r1]
  have hrand : IsRandomizedSubmodularRun rankOneMatroid (fun _ : Fin 3 => ({()} : Set Unit))
      f 2 (some 1) hist chains := by
    constructor
    · intro ω
      refine ⟨rfl, rfl, fun i => ?_⟩
      fin_cases i
      · change let H := hist ω (0 : Fin 3).castSucc
               let Ch := chains ω (0 : Fin 3).castSucc
               let live := optLiveRecords (some 1) Ch H
               let S := recordIdSet live
               let wi := f (insert (0 : Fin 3) S) - f S
               let ci := flatPrice rankOneMatroid (stackPts live) {()}
               (wi > 2 * ci ∧ ω 0 = true →
                 ∃ r, hist ω (0 : Fin 3).succ = H ++ [r] ∧ r.id = 0 ∧ r.block = {()} ∧ r.weight = wi ∧
                   IsValidAdmissionStep rankOneMatroid live r ∧
                   IsChainBatchStep rankOneMatroid Ch (recordChainEntries r) (chains ω (0 : Fin 3).succ)) ∧
               (¬ (wi > 2 * ci ∧ ω 0 = true) →
                 hist ω (0 : Fin 3).succ = H ∧ chains ω (0 : Fin 3).succ = Ch)
        dsimp only
        rw [hH0, hC0, hH0s, hC0s]
        have hlv : optLiveRecords (some 1) ([] : List (Chain Unit (Fin 3))) [] = [] := rfl
        rw [hlv, hprice_nil]
        have hS : recordIdSet ([] : List (SavedRecord Unit (Fin 3))) = ∅ := by simp [recordIdSet]
        have hm : f (insert (0 : Fin 3) ∅) - f ∅ = 1 := by simp [f, wt]
        rw [hS, hm]
        cases h0 : ω 0
        · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
        · refine ⟨fun _ => ⟨r0, rfl, rfl, rfl, rfl,
            ⟨hprice_nil.symm, by norm_num [r0], by norm_num [r0],
             fun t _ => hmod1.2 _ (rankOneMatroid.isFlat_cl _),
             hadapt _, by simp [r0, hht_nil], by simp [r0, hht_nil]⟩,
            by rw [hrc0]; exact hstep_empty e0 rfl⟩,
            fun h => (h ⟨by norm_num, rfl⟩).elim⟩
      · change let H := hist ω (1 : Fin 3).castSucc
               let Ch := chains ω (1 : Fin 3).castSucc
               let live := optLiveRecords (some 1) Ch H
               let S := recordIdSet live
               let wi := f (insert (1 : Fin 3) S) - f S
               let ci := flatPrice rankOneMatroid (stackPts live) {()}
               (wi > 2 * ci ∧ ω 1 = true →
                 ∃ r, hist ω (1 : Fin 3).succ = H ++ [r] ∧ r.id = 1 ∧ r.block = {()} ∧ r.weight = wi ∧
                   IsValidAdmissionStep rankOneMatroid live r ∧
                   IsChainBatchStep rankOneMatroid Ch (recordChainEntries r) (chains ω (1 : Fin 3).succ)) ∧
               (¬ (wi > 2 * ci ∧ ω 1 = true) →
                 hist ω (1 : Fin 3).succ = H ∧ chains ω (1 : Fin 3).succ = Ch)
        dsimp only
        rw [hH1, hC1, hH1s, hC1s]
        cases h0 : ω 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hlv : optLiveRecords (some 1) ([] : List (Chain Unit (Fin 3))) [] = [] := rfl
          rw [hlv, hprice_nil]
          have hS : recordIdSet ([] : List (SavedRecord Unit (Fin 3))) = ∅ := by simp [recordIdSet]
          have hm : f (insert (1 : Fin 3) ∅) - f ∅ = 2 := by simp [f, wt]
          rw [hS, hm]
          cases h1 : ω 1
          · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
          · refine ⟨fun _ => ⟨r1, rfl, rfl, rfl, rfl,
              ⟨hprice_nil.symm, by norm_num [r1], by norm_num [r1],
               fun t _ => hmod1.2 _ (rankOneMatroid.isFlat_cl _),
               hadapt _, by simp [r1, hht_nil], by simp [r1, hht_nil]⟩,
              by rw [hrc1]; exact hstep_empty e1 rfl⟩,
              fun h => (h ⟨by norm_num, rfl⟩).elim⟩
        · simp only [↓reduceIte]
          have hp1 := (hprice_one r0 1 (by norm_num) rfl rfl).1
          have hlv : optLiveRecords (some 1) [{ tip := e0, older := [] }] [r0] = [r0] := hlive0
          have hm : f (insert (1 : Fin 3) {0}) - f {0} = 2 := by simp [f, wt]
          rw [hlv, hS0, hm, hp1]
          exact ⟨fun h => by linarith [h.1], fun _ => by simp⟩
      · change let H := hist ω (2 : Fin 3).castSucc
               let Ch := chains ω (2 : Fin 3).castSucc
               let live := optLiveRecords (some 1) Ch H
               let S := recordIdSet live
               let wi := f (insert (2 : Fin 3) S) - f S
               let ci := flatPrice rankOneMatroid (stackPts live) {()}
               (wi > 2 * ci ∧ ω 2 = true →
                 ∃ r, hist ω (2 : Fin 3).succ = H ++ [r] ∧ r.id = 2 ∧ r.block = {()} ∧ r.weight = wi ∧
                   IsValidAdmissionStep rankOneMatroid live r ∧
                   IsChainBatchStep rankOneMatroid Ch (recordChainEntries r) (chains ω (2 : Fin 3).succ)) ∧
               (¬ (wi > 2 * ci ∧ ω 2 = true) →
                 hist ω (2 : Fin 3).succ = H ∧ chains ω (2 : Fin 3).succ = Ch)
        dsimp only
        rw [hH2, hC2, hH2s, hC2s]
        cases h0 : ω 0
        · cases h1 : ω 1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hlv : optLiveRecords (some 1) ([] : List (Chain Unit (Fin 3))) [] = [] := rfl
            rw [hlv, hprice_nil]
            have hS : recordIdSet ([] : List (SavedRecord Unit (Fin 3))) = ∅ := by simp [recordIdSet]
            have hm : f (insert (2 : Fin 3) ∅) - f ∅ = 5 := by simp [f, wt]
            rw [hS, hm]
            cases h2 : ω 2
            · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
            · refine ⟨fun _ => ⟨r2c, rfl, rfl, rfl, rfl,
                ⟨hprice_nil.symm, by norm_num [r2c], by norm_num [r2c],
                 fun t _ => hmod1.2 _ (rankOneMatroid.isFlat_cl _),
                 hadapt _, by simp [r2c, hht_nil], by simp [r2c, hht_nil]⟩,
                by rw [hrc2c]; exact hstep_empty e2c rfl⟩,
                fun h => (h ⟨by norm_num, rfl⟩).elim⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hp2 := hprice_one r1 2 (by norm_num) rfl rfl
            have hlv : optLiveRecords (some 1) [{ tip := e1, older := [] }] [r1] = [r1] := hlive1
            have hm : f (insert (2 : Fin 3) {1}) - f {1} = 5 := by simp [f, wt]
            rw [hlv, hS1, hm, hp2.1]
            cases h2 : ω 2
            · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
            · refine ⟨fun _ => ⟨r2b, rfl, rfl, rfl, rfl,
                ⟨hp2.1.symm, by norm_num [r2b], by norm_num [r2b],
                 fun t _ => hmod1.2 _ (rankOneMatroid.isFlat_cl _),
                 hadapt _, by simp [r2b, hp2.2], by simp [r2b, hp2.2]; norm_num⟩,
                by rw [hrc2b]; exact hstep_rep e1 e2b rfl rfl⟩,
                fun h => (h ⟨by norm_num, rfl⟩).elim⟩
        · simp only [↓reduceIte]
          have hp1 := hprice_one r0 1 (by norm_num) rfl rfl
          have hlv : optLiveRecords (some 1) [{ tip := e0, older := [] }] [r0] = [r0] := hlive0
          have hm : f (insert (2 : Fin 3) {0}) - f {0} = 5 := by simp [f, wt]
          rw [hlv, hS0, hm, hp1.1]
          cases h2 : ω 2
          · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
          · refine ⟨fun _ => ⟨r2a, rfl, rfl, rfl, rfl,
              ⟨hp1.1.symm, by norm_num [r2a], by norm_num [r2a],
               fun t _ => hmod1.2 _ (rankOneMatroid.isFlat_cl _),
               hadapt _, by simp [r2a, hp1.2], by simp [r2a, hp1.2]; norm_num⟩,
              by rw [hrc2a]; exact hstep_rep e0 e2a rfl rfl⟩,
              fun h => (h ⟨by norm_num, rfl⟩).elim⟩
    · intro i ω₁ ω₂ hagree
      fin_cases i
      · exact ⟨rfl, rfl⟩
      · have h0 : ω₁ 0 = ω₂ 0 := hagree 0 (by decide)
        exact ⟨by simp [hist, h0], by simp [chains, h0]⟩
      · have h0 : ω₁ 0 = ω₂ 0 := hagree 0 (by decide)
        have h1 : ω₁ 1 = ω₂ 1 := hagree 1 (by decide)
        exact ⟨by simp [hist, h0, h1], by simp [chains, h0, h1]⟩
  have hids_true : recordIdSet (hist (fun _ => true) (Fin.last 3)) = {0, 2} := by
    change recordIdSet [r0, r2a] = {0, 2}
    ext x; fin_cases x <;> simp [recordIdSet, r0, r2a]
  have hlive_true : liveRecordIds 1 (chains (fun _ => true) (Fin.last 3)) = {2} := by
    change liveRecordIds 1 [{ tip := e2a, older := [e0] }] = {2}
    ext x; fin_cases x <;> simp [liveRecordIds, Chain.tail, Chain.entries, e2a]
  exact ⟨f, hist, chains, hf_sub, hf_mono, hrand, hids_true, hlive_true, rfl⟩

theorem witness_submodular_monotone_approximation :
    ∃ (E : Type) (M : FiniteRankMatroid E) (n k : ℕ) (_ : 1 ≤ k) (α : ℝ) (_ : 1 < α)
      (tailLen : Option ℕ) (_ : ∀ L, tailLen = some L → 1 ≤ L)
      (B : Fin n → Set E) (f : Finset (Fin n) → ℝ)
      (_ : IsNonnegSubmodular f) (_ : IsMonotoneSetFn f)
      (_ : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k)
      (hist : Fin (n + 1) → List (SavedRecord E (Fin n)))
      (chains : Fin (n + 1) → List (Chain E (Fin n)))
      (_ : IsSubmodularPathRun M B f α tailLen (fun _ => true) hist chains), True := by
  obtain ⟨f, hist, chains, hf_sub, hf_mono, hrand, _, _, _⟩ := sanity_submod_n3_ensemble
  have hrk1 : rankOneMatroid.rank ({()} : Set Unit) = 1 := by simp [rankOneMatroid]
  exact ⟨Unit, rankOneMatroid, 3, 1, le_refl 1, 2, by norm_num, some 1,
    fun _ h => by cases h; exact le_refl 1, fun _ => {()}, f, hf_sub, hf_mono,
    fun _ => ⟨by simp [hrk1], by simp [hrk1]⟩,
    hist (fun _ => true), chains (fun _ => true), hrand.1 (fun _ => true), trivial⟩

theorem witness_monotone_submodular_optimal_alpha :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_refl 1, trivial⟩

theorem witness_submodular_general_approximation :
    ∃ (E : Type) (M : FiniteRankMatroid E) (n k : ℕ) (_ : 1 ≤ k) (α : ℝ) (_ : 1 < α)
      (tailLen : Option ℕ) (_ : ∀ L, tailLen = some L → 1 ≤ L)
      (B : Fin n → Set E) (f : Finset (Fin n) → ℝ)
      (_ : IsNonnegSubmodular f)
      (_ : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k)
      (hist : (Fin n → Bool) → Fin (n + 1) → List (SavedRecord E (Fin n)))
      (chains : (Fin n → Bool) → Fin (n + 1) → List (Chain E (Fin n)))
      (_ : IsRandomizedSubmodularRun M B f α tailLen hist chains), True := by
  obtain ⟨f, hist, chains, hf_sub, _, hrand, _, _, _⟩ := sanity_submod_n3_ensemble
  have hrk1 : rankOneMatroid.rank ({()} : Set Unit) = 1 := by simp [rankOneMatroid]
  exact ⟨Unit, rankOneMatroid, 3, 1, le_refl 1, 2, by norm_num, some 1,
    fun _ h => by cases h; exact le_refl 1, fun _ => {()}, f, hf_sub,
    fun _ => ⟨by simp [hrk1], by simp [hrk1]⟩, hist, chains, hrand, trivial⟩

theorem sanity_submodular_nontrivial_semantics :
    ∃ (f : Finset (Fin 3) → ℝ)
      (hist : (Fin 3 → Bool) → Fin 4 → List (SavedRecord Unit (Fin 3)))
      (chains : (Fin 3 → Bool) → Fin 4 → List (Chain Unit (Fin 3))),
      IsNonnegSubmodular f ∧ IsMonotoneSetFn f ∧
      IsRandomizedSubmodularRun rankOneMatroid (fun _ : Fin 3 => ({()} : Set Unit))
        f 2 (some 1) hist chains ∧
      recordIdSet (hist (fun _ => true) (Fin.last 3)) = {0, 2} ∧
      liveRecordIds 1 (chains (fun _ => true) (Fin.last 3)) = {2} ∧
      hist (fun _ => false) (Fin.last 3) = [] :=
  sanity_submod_n3_ensemble

theorem witness_general_submodular_optimal_alpha :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_refl 1, trivial⟩

theorem witness_kMatroidIntersection_conjecture23 :
    ∃ (E : Type) (n k : ℕ) (_ : 1 ≤ k)
      (M : Fin k → FiniteRankMatroid E) (elem : Fin n → E) (_w : Fin n → ℝ)
      (_ : ∀ (i : Fin n) (j : Fin k), elem i ∉ (M j).cl ∅), True :=
  ⟨Unit, 1, 1, le_refl 1, fun _ => rankOneMatroid, fun _ => (), fun _ => 1,
   fun _ _ hcl => by
     have h1 : rankOneMatroid.rank (insert () (∅ : Set Unit)) = 1 := by
       simp [rankOneMatroid, Set.Nonempty]
     have h0 : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
     have h' : rankOneMatroid.rank (insert () (∅ : Set Unit)) = rankOneMatroid.rank ∅ := hcl
     omega,
   trivial⟩

theorem witness_gjsAlg2_stack_equivalence_and_conjecture23 :
    ∃ (E : Type) (n k : ℕ) (_ : 1 ≤ k)
      (M : Fin k → FiniteRankMatroid E) (elem : Fin n → E) (_w : Fin n → ℝ)
      (_ : ∀ (i : Fin n) (j : Fin k), elem i ∉ (M j).cl ∅), True :=
  witness_kMatroidIntersection_conjecture23

theorem witness_linearSubspaceMatroid_submodule_isModularFlat :
    ∃ (K : Type) (_ : Field K) (r : ℕ) (_W : Submodule K (Fin r → K)), True :=
  ⟨ℚ, inferInstance, 1, ⊥, trivial⟩

theorem witness_linearMatroidParity_grouped_columns_streaming :
    ∃ (K : Type) (_ : Field K) (r n k : ℕ) (_ : 1 ≤ k)
      (P : Fin n → List (Fin r → K)) (_w : Fin n → ℝ)
      (_ : ∀ i : Fin n, LinearIndependent K (fun j : Fin (P i).length => (P i)[j]))
      (_ : ∀ i : Fin n, 1 ≤ (P i).length ∧ (P i).length ≤ k), True := by
  refine ⟨ℚ, inferInstance, 1, 1, 1, le_refl 1,
    fun _ => [Pi.single 0 (1 : ℚ)], fun _ => 1, ?_, fun _ => ⟨le_refl 1, le_refl 1⟩, trivial⟩
  intro _
  have hstd := (Pi.basisFun ℚ (Fin 1)).linearIndependent
  have heq : (fun j : Fin ([Pi.single (0 : Fin 1) (1 : ℚ)]).length =>
      ([Pi.single (0 : Fin 1) (1 : ℚ)])[j]) = (fun j : Fin 1 => Pi.basisFun ℚ (Fin 1) j) := by
    funext j; fin_cases j; simp [Pi.basisFun_apply]
  rw [heq]; exact hstd

theorem witness_factor_k_sharp_linear_blocks :
    ∃ (K : Type) (_ : Field K) (k : ℕ) (_ : 1 ≤ k) (α : ℝ) (_ : 1 ≤ α), True :=
  ⟨ℚ, inferInstance, 1, le_refl 1, 1, le_refl 1, trivial⟩

/-! ### Part 3: Standalone Affirmative `cl` Test, Top-Level Negative Definition Tests, and Helper Witnesses -/

theorem sanity_cl_pos :
    () ∈ FiniteRankMatroid.cl rankOneMatroid ({()} : Set Unit) :=
  rankOneMatroid.subset_cl ({()} : Set Unit) rfl

theorem sanity_neg_matroid_and_packing :
    ¬ (FiniteRankMatroid.rank rankOneMatroid ({()} : Set Unit) = 0 ∨
       () ∈ FiniteRankMatroid.cl rankOneMatroid (∅ : Set Unit) ∨
       FiniteRankMatroid.IsFlat uniform34 ({0, 1, 2} : Set (Fin 4)) ∨
       FiniteRankMatroid.IsIndep uniform34 (Finset.univ : Finset (Fin 4)) ∨
       FiniteRankMatroid.IsBasis uniform34 (Set.univ : Set (Fin 4)) ({0, 1} : Finset (Fin 4)) ∨
       FiniteRankMatroid.rankDrop rankOneMatroid ({()} : Set Unit) ({()} : Set Unit) = 0 ∨
       FiniteRankMatroid.IsModularFlat uniform34 ({0, 1} : Set (Fin 4)) ∨
       IsPacking rankOneMatroid (fun _ : Fin 2 => ({()} : Set Unit)) (Finset.univ : Finset (Fin 2)) ∨
       IsFractionalPacking rankOneMatroid (fun _ : Fin 2 => ({()} : Set Unit)) (fun _ => (1 : ℝ))) := by
  rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9)
  · simp [rankOneMatroid] at h1
  · have ha : rankOneMatroid.rank (insert () (∅ : Set Unit)) = 1 := by simp [rankOneMatroid, Set.Nonempty]
    have hb : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
    have hc : rankOneMatroid.rank (insert () (∅ : Set Unit)) = rankOneMatroid.rank ∅ := h2
    omega
  · exact sanity_uniform34_neg.2.2.1 h3
  · exact sanity_uniform34_neg.2.1 h4
  · exact sanity_uniform34_neg.2.2.2 h5
  · have h := sanity_rankOne_pos.2.2.2.1; omega
  · exact sanity_uniform34_neg.1 h7
  · exact sanity_packing_and_fractional_pos_neg.2.1 h8
  · exact sanity_packing_and_fractional_pos_neg.2.2.2 h9

theorem sanity_neg_levels_and_integral :
    ¬ (staircaseSum 0 [2] (fun _ => 3) = 0 ∨
       posLevels ({2} : Finset ℝ) = [] ∨
       stepIntegral ({2} : Finset ℝ) (fun _ => 3) = 0 ∨
       ptLabels [((), (2 : ℝ))] = ∅ ∨
       levelPts [((), (2 : ℝ))] 3 = {()} ∨
       levelFlat rankOneMatroid [((), (2 : ℝ))] 1 = ∅ ∨
       flatPrice rankOneMatroid [((), (2 : ℝ))] {()} = 0 ∨
       ptHeight rankOneMatroid [((), (2 : ℝ))] () = 0 ∨
       seqHeights rankOneMatroid [((), (2 : ℝ))] 1 [()] = [] ∨
       seqLabels rankOneMatroid [((), (2 : ℝ))] 1 [()] = [] ∨
       (seqInsertAux rankOneMatroid [((), (2 : ℝ))] 1 [()]).2.2 = [] ∨
       IsAdaptedBasis rankOneMatroid [] {()} []) := by
  have h := sanity_stepIntegral_and_levels_pos_neg
  rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12)
  · linarith [h.1]
  · rw [h.2.1] at h2; cases h2
  · linarith [h.2.2.1]
  · rw [h.2.2.2.1] at h4; exact Finset.singleton_ne_empty (2 : ℝ) h4
  · exact h.2.2.2.2.2.2.2.2.2.2.2 h5
  · rw [h.2.2.2.2.2.1] at h6; exact Set.singleton_ne_empty () h6
  · linarith [h.2.2.2.2.2.2.1]
  · linarith [h.2.2.2.2.2.2.2.1]
  · rw [h.2.2.2.2.2.2.2.2.1] at h9; cases h9
  · rw [h.2.2.2.2.2.2.2.2.2.1] at h10; cases h10
  · rw [h.2.2.2.2.2.2.2.2.2.2.1] at h11; cases h11
  · exact sanity_adapted_and_records_pos_neg.2.1 h12

theorem sanity_neg_records_and_reverseScan :
    ¬ (recordPts (SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]) = [] ∨
       stackPts [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]] = [] ∨
       totalRankGain rankOneMatroid [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]] = 0 ∨
       recordWeightSum [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]] = 0 ∨
       recordGainSum [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]] = 0 ∨
       IsValidAdmissionStep rankOneMatroid [] (SavedRecord.mk (0 : Fin 1) {()} 0 0 0 [()] [0] [0]) ∨
       IsValidHistory rankOneMatroid [SavedRecord.mk (0 : Fin 1) {()} 0 0 0 [()] [0] [0]] ∨
       IsUnprunedRun rankOneMatroid (n := 1) (fun _ => {()}) (fun _ => 1) 1
          (fun _ => [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]]) ∨
       reverseScanAccepts rankOneMatroid [] {()} (SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]) ∨
       reverseScanRev rankOneMatroid [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]] [] ∅ = [] ∨
       reverseScan rankOneMatroid [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]] = []) := by
  have h := sanity_adapted_and_records_pos_neg.2.2
  rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11)
  · rw [h.1] at h1; cases h1
  · rw [h.2.1] at h2; cases h2
  · linarith [h.2.2.1]
  · linarith [h.2.2.2.1]
  · linarith [h.2.2.2.2.1]
  · linarith [h6.2.2.1]
  · generalize hEq : [SavedRecord.mk (0 : Fin 1) {()} 0 0 0 [()] [0] [0]] = L at h7
    cases h7 with
    | nil => cases hEq
    | snoc H' r' _ hst =>
      have hr' : r' = SavedRecord.mk (0 : Fin 1) {()} 0 0 0 [()] [0] [0] := by
        cases H' with
        | nil => simp_all
        | cons a as =>
          have hlen := congrArg List.length hEq
          simp at hlen
      rw [hr'] at hst
      linarith [hst.2.2.1]
  · exact List.cons_ne_nil _ _ h8.1
  · exact h.2.2.2.2.2.2.2.2.2.2 h9
  · rw [h.2.2.2.2.2.2.2.2.1] at h10; cases h10
  · rw [h.2.2.2.2.2.2.2.2.2.1] at h11; cases h11

theorem sanity_neg_chains_and_pruning :
    ¬ (FiniteRankMatroid.fundamentalCircuit rankOneMatroid ({()} : Finset Unit) () = ∅ ∨
       Chain.entries (Chain.mk (ChainEntry.mk () 3 2 (0 : Fin 1)) [ChainEntry.mk () 1 1 0]) = [] ∨
       Chain.tail 1 (Chain.mk (ChainEntry.mk () 3 2 (0 : Fin 1)) [ChainEntry.mk () 1 1 0]) = [] ∨
       chainTipSet [Chain.mk (ChainEntry.mk () 3 2 (0 : Fin 1)) [ChainEntry.mk () 1 1 0]] = ∅ ∨
       liveRecordIds 1 [Chain.mk (ChainEntry.mk () 3 2 (0 : Fin 1)) [ChainEntry.mk () 1 1 0]] = ∅ ∨
       liveRecords 1 [Chain.mk (ChainEntry.mk () 3 2 (0 : Fin 1)) [ChainEntry.mk () 1 1 0]]
          [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]] = [] ∨
       droppedRecords 1 ([] : List (Chain Unit (Fin 1)))
          [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]] = [] ∨
       IsChainPointStep rankOneMatroid
          [Chain.mk (ChainEntry.mk () 1 1 (0 : Fin 1)) []]
          [Chain.mk (ChainEntry.mk () 3 2 0) [], Chain.mk (ChainEntry.mk () 1 1 0) []]
          (ChainEntry.mk () 3 2 0) ∨
       IsChainBatchStep rankOneMatroid ([] : List (Chain Unit (Fin 1))) []
          [Chain.mk (ChainEntry.mk () 3 2 (0 : Fin 1)) []] ∨
       recordChainEntries (SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]) = [] ∨
       IsPrunedRun rankOneMatroid (n := 1) (fun _ => {()}) (fun _ => 1) 2 1
          (fun _ => [SavedRecord.mk (0 : Fin 1) {()} 1 0 1 [()] [0] [1]]) (fun _ => [])) := by
  have h := sanity_chains_pos_neg
  rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11)
  · rw [h.1] at h1; exact Finset.singleton_ne_empty () h1
  · rw [h.2.1] at h2; cases h2
  · rw [h.2.2.1] at h3; cases h3
  · rw [h.2.2.2.2.1] at h4; exact Finset.singleton_ne_empty () h4
  · rw [h.2.2.2.2.2.1] at h5; exact Finset.singleton_ne_empty (0 : Fin 1) h5
  · unfold liveRecords at h6
    rw [h.2.2.2.2.2.1] at h6
    simp at h6
  · unfold droppedRecords liveRecordIds at h7
    simp at h7
  · exact h.2.2.2.2.2.2.2.2.2.2 h8
  · cases h9
  · simp [recordChainEntries] at h10
  · exact List.cons_ne_nil _ _ h11.1

theorem sanity_neg_submodular_and_scope :
    ¬ (IsNonnegSubmodular (fun s : Finset (Fin 1) => -(s.card : ℝ)) ∨
       IsMonotoneSetFn (fun s : Finset (Fin 1) => if s = ∅ then (1 : ℝ) else 0) ∨
       recordIdSet [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]] = ∅ ∨
       optLiveRecords (E := Unit) (n := 1) none []
          [SavedRecord.mk (0 : Fin 1) {()} 2 0 2 [()] [0] [2]] = [] ∨
       optLossCoeff 2 none = 1 ∨
       optGainFactor 1 2 none = 0 ∨
       coinProb (n := 1) (1 / 2) (fun _ => true) = 0 ∨
       coinExpect (n := 1) (1 / 2) (fun _ => (3 : ℝ)) = 0 ∨
       IsSubmodularPathRun rankOneMatroid (n := 1) (fun _ => {()}) (fun _ => 0) 2 none (fun _ => true)
          (fun _ => [SavedRecord.mk (0 : Fin 1) {()} 1 0 1 [()] [0] [1]]) (fun _ => []) ∨
       IsRandomizedSubmodularRun rankOneMatroid (n := 1) (fun _ => {()}) (fun _ => 0) 2 none
          (fun _ _ => [SavedRecord.mk (0 : Fin 1) {()} 1 0 1 [()] [0] [1]]) (fun _ _ => []) ∨
       compSlice ({((0 : Fin 1), ())} : Set (Fin 1 × Unit)) 0 = ∅ ∨
       (directSumMatroid (fun _ : Fin 1 => rankOneMatroid)).rank
          (matchoidItemFlat (fun _ : Fin 1 => rankOneMatroid) Finset.univ ()) = 0 ∨
       (linearSubspaceMatroid ℚ 1).rank (coordSubspace ℚ 1 Finset.univ : Set (Fin 1 → ℚ)) = 0 ∨
       (linearSubspaceMatroid ℚ 1).rank (sharpLinearBlock ℚ 1 0) = 0) := by
  have h := sanity_submodular_and_scope_pos_neg
  rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14)
  · exact h.2.2.2.1 h1
  · exact h.2.2.1 h2
  · simp [recordIdSet] at h3
  · simp [optLiveRecords] at h4
  · linarith [h.2.2.2.2.2.2.1]
  · linarith [h.2.2.2.2.2.2.2.1]
  · linarith [h.2.2.2.2.2.2.2.2.1]
  · linarith [h.2.2.2.2.2.2.2.2.2.1]
  · exact List.cons_ne_nil _ _ h9.1
  · exact List.cons_ne_nil _ _ (h10.1 (fun _ => true)).1
  · rw [h.2.2.2.2.2.2.2.2.2.2.1] at h11; exact Set.singleton_ne_empty () h11
  · have hm := h.2.2.2.2.2.2.2.2.2.2.2.1; omega
  · have hm := h.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  · have hm := h.2.2.2.2.2.2.2.2.2.2.2.2.2; omega

theorem directSumMatroid_rank_card_le_nonvacuous :
    ∃ (J : Type) (E : Type) (_ : Fintype J) (_M : J → FiniteRankMatroid E) (_s : Finset (J × E)), True :=
  ⟨Fin 1, Unit, inferInstance, fun _ => rankOneMatroid, ∅, trivial⟩

theorem directSumMatroid_rank_empty_nonvacuous :
    ∃ (J : Type) (E : Type) (_ : Fintype J) (_M : J → FiniteRankMatroid E), True :=
  ⟨Fin 1, Unit, inferInstance, fun _ => rankOneMatroid, trivial⟩

theorem directSumMatroid_rank_finite_witness_nonvacuous :
    ∃ (J : Type) (E : Type) (_ : Fintype J) (_M : J → FiniteRankMatroid E) (_X : Set (J × E)), True :=
  ⟨Fin 1, Unit, inferInstance, fun _ => rankOneMatroid, ∅, trivial⟩

theorem directSumMatroid_rank_mono_nonvacuous :
    ∃ (J : Type) (E : Type) (_ : Fintype J) (_M : J → FiniteRankMatroid E)
      (X : Set (J × E)) (Y : Set (J × E)) (_ : X ⊆ Y), True :=
  ⟨Fin 1, Unit, inferInstance, fun _ => rankOneMatroid, ∅, ∅, Set.Subset.refl _, trivial⟩

theorem directSumMatroid_rank_submod_nonvacuous :
    ∃ (J : Type) (E : Type) (_ : Fintype J) (_M : J → FiniteRankMatroid E)
      (_X : Set (J × E)) (_Y : Set (J × E)), True :=
  ⟨Fin 1, Unit, inferInstance, fun _ => rankOneMatroid, ∅, ∅, trivial⟩

theorem linearSubspaceMatroid_rank_card_le_nonvacuous :
    ∃ (K : Type) (_ : Field K) (r : ℕ) (_s : Finset (Fin r → K)), True :=
  ⟨ℚ, inferInstance, 1, ∅, trivial⟩

theorem linearSubspaceMatroid_rank_empty_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_r : ℕ), True :=
  ⟨ℚ, inferInstance, 1, trivial⟩

theorem linearSubspaceMatroid_rank_finite_witness_nonvacuous :
    ∃ (K : Type) (_ : Field K) (r : ℕ) (_X : Set (Fin r → K)), True :=
  ⟨ℚ, inferInstance, 1, ∅, trivial⟩

theorem linearSubspaceMatroid_rank_mono_nonvacuous :
    ∃ (K : Type) (_ : Field K) (r : ℕ) (X : Set (Fin r → K)) (Y : Set (Fin r → K)) (_ : X ⊆ Y), True :=
  ⟨ℚ, inferInstance, 1, ∅, ∅, Set.Subset.refl _, trivial⟩

theorem linearSubspaceMatroid_rank_submod_nonvacuous :
    ∃ (K : Type) (_ : Field K) (r : ℕ) (_X : Set (Fin r → K)) (_Y : Set (Fin r → K)), True :=
  ⟨ℚ, inferInstance, 1, ∅, ∅, trivial⟩

theorem rankOneMatroid_rank_mono_nonvacuous :
    ∃ (X : Set Unit) (Y : Set Unit) (_ : X ⊆ Y), True :=
  ⟨∅, ∅, Set.Subset.refl _, trivial⟩

theorem sharpLinearBlock_idx0_lt_nonvacuous :
    ∃ (k : ℕ) (_a : Fin k), True :=
  ⟨1, 0, trivial⟩

theorem sharpLinearBlock_idxRow_lt_nonvacuous :
    ∃ (k : ℕ) (j : ℕ) (i : Fin (k + 1)) (_ : i.val = j + 1) (_b : Fin k), True :=
  ⟨1, 0, 1, rfl, 0, trivial⟩

theorem uniform34_rank_mono_nonvacuous :
    ∃ (X : Set (Fin 4)) (Y : Set (Fin 4)) (_ : X ⊆ Y), True :=
  ⟨∅, ∅, Set.Subset.refl _, trivial⟩

theorem sanity_gjs_and_grouped_cols_pos :
    gjsCompPts (fun _ : Fin 1 => ()) [(0, fun _ : Fin 1 => (2 : ℝ))] 0 = [((), 2)] ∧
    (gjsAlg2Step (fun _ : Fin 1 => rankOneMatroid) (fun _ : Fin 1 => ()) (fun _ => 2) 1 [] 0).map Prod.fst = [0] ∧
    (gjsAlg2Prefix (fun _ : Fin 1 => rankOneMatroid) (fun _ : Fin 1 => ()) (fun _ => 2) 1 1 (le_refl 1)).map Prod.fst = [0] ∧
    (Pi.single (0 : Fin 1) (1 : ℚ) : Fin 1 → ℚ) ∈ groupSpan [(Pi.single (0 : Fin 1) (1 : ℚ) : Fin 1 → ℚ)] ∧
    AreGroupedColsIndep (fun _ : Fin 1 => [(Pi.single (0 : Fin 1) (1 : ℚ) : Fin 1 → ℚ)]) ({0} : Finset (Fin 1)) := by
  let v0 : Fin 1 → ℚ := Pi.single (0 : Fin 1) (1 : ℚ)
  have hstep : (gjsAlg2Step (fun _ : Fin 1 => rankOneMatroid) (fun _ : Fin 1 => ()) (fun _ => 2) 1 [] 0).map Prod.fst = [0] := by
    have hgt : (2 : ℝ) > 1 * ∑ x : Fin 1,
        ptHeight rankOneMatroid (gjsCompPts (fun _ : Fin 1 => ()) ([] : List (Fin 1 × (Fin 1 → ℝ))) x) () := by
      simp [gjsCompPts, ptHeight]
    unfold gjsAlg2Step
    simp only [hgt, ↓reduceIte, List.nil_append, List.map_cons, List.map_nil]
  have hpref : (gjsAlg2Prefix (fun _ : Fin 1 => rankOneMatroid) (fun _ : Fin 1 => ()) (fun _ => 2) 1 1 (le_refl 1)).map Prod.fst = [0] :=
    hstep
  have hgspan : v0 ∈ groupSpan [v0] :=
    Submodule.subset_span (by simp)
  have hpos_ind : AreGroupedColsIndep (fun _ : Fin 1 => [v0]) ({0} : Finset (Fin 1)) := by
    unfold AreGroupedColsIndep
    rw [linearIndependent_iff']
    intro s g hsum p hp
    have heq : ∑ q ∈ s, g q • ([v0]).get q.2 = g p • v0 := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        exfalso; apply hqp
        cases q with | mk q1 q2 =>
        cases p with | mk p1 p2 =>
        have h1 : q1 = p1 := Subtype.ext (by
          have hq := Finset.mem_singleton.mp q1.2
          have hp' := Finset.mem_singleton.mp p1.2
          rw [hq, hp'])
        have h2 : q2.val = p2.val := by
          have := q2.isLt; have := p2.isLt; simp at *
        subst h1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
      · intro h; exact (h hp).elim
    rw [heq] at hsum
    have h0 := congrFun hsum 0
    simpa [v0] using h0
  exact ⟨rfl, hstep, hpref, hgspan, hpos_ind⟩

theorem sanity_neg_gjs_and_grouped_cols :
    ¬ (gjsCompPts (fun _ : Fin 1 => ()) [(0, fun _ : Fin 1 => (2 : ℝ))] 0 = [] ∨
       (gjsAlg2Step (fun _ : Fin 1 => rankOneMatroid) (fun _ : Fin 1 => ()) (fun _ => 2) 1 [] 0).map Prod.fst = [] ∨
       (gjsAlg2Prefix (fun _ : Fin 1 => rankOneMatroid) (fun _ : Fin 1 => ()) (fun _ => 2) 1 1 (le_refl 1)).map Prod.fst = [] ∨
       (Pi.single (0 : Fin 1) (1 : ℚ) : Fin 1 → ℚ) ∈ groupSpan ([] : List (Fin 1 → ℚ)) ∨
       AreGroupedColsIndep (fun _ : Fin 1 => [(Pi.single (0 : Fin 1) (1 : ℚ) : Fin 1 → ℚ), (Pi.single (0 : Fin 1) (1 : ℚ) : Fin 1 → ℚ)]) ({0} : Finset (Fin 1))) := by
  let v0 : Fin 1 → ℚ := Pi.single (0 : Fin 1) (1 : ℚ)
  have hpos := sanity_gjs_and_grouped_cols_pos
  rintro (h1 | h2 | h3 | h4 | h5)
  · simp [gjsCompPts] at h1
  · rw [hpos.2.1] at h2; cases h2
  · rw [hpos.2.2.1] at h3; cases h3
  · have hemp : groupSpan ([] : List (Fin 1 → ℚ)) = ({0} : Set (Fin 1 → ℚ)) := by
      ext v; simp [groupSpan]
    rw [hemp] at h4
    have h0 := congrFun h4 0
    simp at h0
  · have hinj := h5.injective
    let p0 : Σ _i : ({0} : Finset (Fin 1)), Fin ([v0, v0]).length :=
      ⟨⟨0, Finset.mem_singleton_self 0⟩, ⟨0, by decide⟩⟩
    let p1 : Σ _i : ({0} : Finset (Fin 1)), Fin ([v0, v0]).length :=
      ⟨⟨0, Finset.mem_singleton_self 0⟩, ⟨1, by decide⟩⟩
    have heq := hinj (show ([v0, v0]).get p0.2 = ([v0, v0]).get p1.2 by rfl)
    have hne : p0 ≠ p1 := by
      intro h
      have hv : p0.2.val = p1.2.val := congrArg (fun q => q.2.val) h
      simp [p0, p1] at hv
    exact hne heq

end ModularFlatPacking.Sanity
