/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Real.Sqrt
public import ModularFlatPacking.Defs
public import ModularFlatPacking.StepIntegral
public import ModularFlatPacking.LocalCriterion
public import ModularFlatPacking.StreamAndReverse
public import ModularFlatPacking.Chains

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Submodular Objective Extensions (Monotone and General Nonnegative Randomized)

Formalizes Section 6 of the proof:
- Normalized (`f ∅ = 0`) nonnegative submodular functions (`IsNonnegSubmodular`) and monotone functions
  (`IsMonotoneSetFn`).
- Live-stack persistence under exchange-chain pruning. In a valid run, `liveRecordIds_mono_batchStep`
  traces an earlier live ID back across one batch. The proof of `submodularPathRun_invariants`
  uses this to show that each record in the final live set `R` was live just before each arrival
  following its admission.
- **Unified unpruned (`tailLen = none`, `q = 0`, `C = 1`) and pruned (`tailLen = some L`,
  `q = α^(-L)`, `C = 1 + k q / (1 - q)`)** submodular streaming analysis. Throughout, `k ≥ 1`, `α > 1`,
  `L ≥ 1` when pruning, `1 ≤ ρ(B_i) ≤ k` for every arrival, `f` is normalized nonnegative
  submodular, the run is valid and `O` is any packing:
  - Equation `(5)` gives the telescoping bounds `f H ≤ w(H) ≤ (α / (α - 1)) * G` and
    `f T ≥ w(T) ≥ ∑_{r ∈ R} g_r`. Together with the discarded mass bound these give `G ≤ C * f T`.
  - **Pathwise Equation `(6)`**
    `f (H ∪ O) ≤ f H + α W - α ∑_{e ∈ O ∩ H} d_e g_e + ∑_{e ∈ O ∩ N} (w_e - α c_e)`.
  - **Compared Core Theorem (`submodular_monotone_approximation`):**
    for monotone `f` and a deterministic run that admits every passing item,
    `f O ≤ C * (α * k + α / (α - 1)) * f T`, specializing at `α = 1 + 1 / √k` to
    `C * (k + 1 + 2 * √k)`.
  - **Compared Core Theorem (`submodular_general_approximation`):**
    for a causal randomized run on a fixed stream,
    exact finite expectation over the coin cube `Fin n → Bool` with `p = 1 / (1 + α * k)`,
    conditional expectation on `O ∩ N`, non-independent Abel-summation lower bound
    `𝔼[f(H ∪ O)] ≥ (1 - p) * f O`, yielding
    `f O ≤ (C / (1 - p)) * (α * k + α / (α - 1)) * 𝔼[f T]`, specializing at
    `α = 1 + √(k + 1) / k` to `C * (k + 2 + 2 * √(k + 1))`.
-/

@[expose] public section

namespace ModularFlatPacking

open Finset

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

/-- Live records under optional tail pruning: `none` keeps all of `H`, `some L` keeps `liveRecords L Ch H`. -/
noncomputable def optLiveRecords {E : Type*} {n : ℕ} (tailLen : Option ℕ)
    (Ch : List (Chain E (Fin n))) (H : List (SavedRecord E (Fin n))) :
    List (SavedRecord E (Fin n)) :=
  match tailLen with
  | none => H
  | some L => liveRecords L Ch H

/-- Uniform mass loss coefficient `q`: `0` without pruning (`none`), `(α ^ L)⁻¹` with pruning (`some L`). -/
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

/-- Single-path submodular streaming execution parameterized by a coin vector `ω : Fin n → Bool`
    (for the deterministic monotone case, take `ω = fun _ => true`).
    When `tailLen = some L`, maintains exchange chains of tail length `L` and prices against the
    live stack; when `tailLen = none`, keeps every admitted record. -/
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

/-- A causal (non-anticipative) randomized submodular streaming ensemble over `ω : Fin n → Bool`:
    each path `ω` satisfies `IsSubmodularPathRun`, and the state before step `i` depends only
    on coins strictly before `i`. -/
def IsRandomizedSubmodularRun {E : Type*} (M : FiniteRankMatroid E) {n : ℕ}
    (B : Fin n → Set E) (f : Finset (Fin n) → ℝ) (α : ℝ) (tailLen : Option ℕ)
    (hist : (Fin n → Bool) → Fin (n + 1) → List (SavedRecord E (Fin n)))
    (chains : (Fin n → Bool) → Fin (n + 1) → List (Chain E (Fin n))) : Prop :=
  (∀ ω : Fin n → Bool, IsSubmodularPathRun M B f α tailLen ω (hist ω) (chains ω)) ∧
  (∀ (i : Fin n) (ω₁ ω₂ : Fin n → Bool),
    (∀ j : Fin n, j.val < i.val → ω₁ j = ω₂ j) →
    hist ω₁ i.castSucc = hist ω₂ i.castSucc ∧ chains ω₁ i.castSucc = chains ω₂ i.castSucc)

section CoinCubeLemmas

/-- Setting coordinate `i` of a coin vector `ω` to the supplied Boolean `b`. -/
def flipCoin {n : ℕ} (ω : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => if j = i then b else ω j

lemma coinProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : Fin n → Bool) :
    0 ≤ coinProb p ω := by
  unfold coinProb
  refine Finset.prod_nonneg (fun i _ => ?_)
  split_ifs <;> linarith

lemma coinProb_sum_one {n : ℕ} (p : ℝ) :
    ∑ ω : Fin n → Bool, coinProb p ω = 1 := by
  unfold coinProb
  have h := Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h
  have h1 : (∏ _ : Fin n, (p + (1 - p))) = 1 := by
    simp [add_sub_cancel]
  linarith

lemma coinExpect_add {n : ℕ} (p : ℝ) (X Y : (Fin n → Bool) → ℝ) :
    coinExpect p (fun ω => X ω + Y ω) = coinExpect p X + coinExpect p Y := by
  unfold coinExpect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

lemma coinExpect_sub {n : ℕ} (p : ℝ) (X Y : (Fin n → Bool) → ℝ) :
    coinExpect p (fun ω => X ω - Y ω) = coinExpect p X - coinExpect p Y := by
  unfold coinExpect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

lemma coinExpect_mul_left {n : ℕ} (p : ℝ) (c : ℝ) (X : (Fin n → Bool) → ℝ) :
    coinExpect p (fun ω => c * X ω) = c * coinExpect p X := by
  unfold coinExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

lemma coinExpect_const {n : ℕ} (p : ℝ) (c : ℝ) :
    coinExpect p (fun _ : Fin n → Bool => c) = c := by
  unfold coinExpect
  rw [← Finset.sum_mul, coinProb_sum_one, one_mul]

lemma coinExpect_sum {n : ℕ} {ι : Type*} (p : ℝ) (s : Finset ι)
    (X : ι → (Fin n → Bool) → ℝ) :
    coinExpect p (fun ω => ∑ a ∈ s, X a ω) = ∑ a ∈ s, coinExpect p (X a) := by
  unfold coinExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma coinExpect_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X Y : (Fin n → Bool) → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    coinExpect p X ≤ coinExpect p Y := by
  unfold coinExpect
  exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (coinProb_nonneg hp0 hp1 ω))

/-- Factoring `coinProb p ω` at coordinate `i`: `coinProb p ω = (if ω i then p else 1 - p) * rest`. -/
lemma coinProb_split {n : ℕ} (p : ℝ) (i : Fin n) (ω : Fin n → Bool) :
    coinProb p ω =
      (if ω i then p else 1 - p) * ∏ j ∈ Finset.univ.erase i, (if ω j then p else 1 - p) := by
  unfold coinProb
  exact (Finset.mul_prod_erase Finset.univ (fun j => if ω j then p else 1 - p) (Finset.mem_univ i)).symm

/-- For any function `g` independent of coordinate `i` (`g (flipCoin ω i false) = g (flipCoin ω i true)`),
    `𝔼[1_{ω i = false} * g ω] * p = 𝔼[1_{ω i = true} * g ω] * (1 - p)`. -/
lemma coinExpect_coord_ratio {n : ℕ} (p : ℝ) (i : Fin n) (g : (Fin n → Bool) → ℝ)
    (hindep : ∀ ω : Fin n → Bool, g (flipCoin ω i false) = g (flipCoin ω i true)) :
    p * coinExpect p (fun ω => if ω i = false then g ω else 0) =
      (1 - p) * coinExpect p (fun ω => if ω i = true then g ω else 0) := by
  -- Biject {ω | ω i = false} with {ω | ω i = true} via flipCoin · i true!
  let Sfalse : Finset (Fin n → Bool) := Finset.univ.filter (fun ω => ω i = false)
  let Strue : Finset (Fin n → Bool) := Finset.univ.filter (fun ω => ω i = true)
  have hL : coinExpect p (fun ω => if ω i = false then g ω else 0) =
      ∑ ω ∈ Sfalse, coinProb p ω * g ω := by
    unfold coinExpect Sfalse
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  have hR : coinExpect p (fun ω => if ω i = true then g ω else 0) =
      ∑ ω ∈ Strue, coinProb p ω * g ω := by
    unfold coinExpect Strue
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  rw [hL, hR, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun ω _ => flipCoin ω i true) ?_ ?_ ?_ ?_
  · intro ω _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flipCoin]⟩
  · intro ω₁ hω₁ ω₂ hω₂ heq
    have hf1 : ω₁ i = false := (Finset.mem_filter.mp hω₁).2
    have hf2 : ω₂ i = false := (Finset.mem_filter.mp hω₂).2
    funext j
    by_cases hji : j = i
    · subst hji; rw [hf1, hf2]
    · have h := congrFun heq j
      simpa [flipCoin, hji] using h
  · intro ω hω
    have ht : ω i = true := (Finset.mem_filter.mp hω).2
    refine ⟨flipCoin ω i false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flipCoin]⟩, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji; simp [flipCoin, ht]
    · simp [flipCoin, hji]
  · intro ω hω
    have hf : ω i = false := (Finset.mem_filter.mp hω).2
    have hω_eq : flipCoin ω i false = ω := by
      funext j; by_cases hji : j = i
      · subst hji; simp [flipCoin, hf]
      · simp [flipCoin, hji]
    have hg_eq : g ω = g (flipCoin ω i true) :=
      (congrArg g hω_eq.symm).trans (hindep ω)
    rw [coinProb_split p i ω, coinProb_split p i (flipCoin ω i true)]
    have hprod_eq :
        ∏ j ∈ Finset.univ.erase i, (if ω j then p else 1 - p) =
        ∏ j ∈ Finset.univ.erase i, (if flipCoin ω i true j then p else 1 - p) := by
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flipCoin, hne]
    rw [hprod_eq, hg_eq]
    simp only [hf, flipCoin, ↓reduceIte, Bool.false_eq_true]
    ring

/-- Marginal probability of a single coin `ω i = true` equals `p`. -/
lemma coinExpect_coord_true {n : ℕ} (p : ℝ) (i : Fin n) :
    coinExpect p (fun ω => if ω i = true then (1 : ℝ) else 0) = p := by
  have hsum : coinExpect p (fun ω => if ω i = true then (1 : ℝ) else 0) +
      coinExpect p (fun ω => if ω i = false then (1 : ℝ) else 0) = 1 := by
    rw [← coinExpect_add]
    have h1 : (fun ω : Fin n → Bool =>
        (if ω i = true then (1 : ℝ) else 0) + (if ω i = false then (1 : ℝ) else 0)) =
        fun _ => 1 := by
      funext ω; cases ω i <;> simp
    rw [h1, coinExpect_const]
  have hrat := coinExpect_coord_ratio p i (fun _ => 1) (fun _ => rfl)
  have hmul : p * (coinExpect p (fun ω => if ω i = true then (1 : ℝ) else 0) +
      coinExpect p (fun ω => if ω i = false then (1 : ℝ) else 0)) = p := by
    rw [hsum, mul_one]
  linarith

end CoinCubeLemmas

section SubmodularAlgebra

/-- Diminishing returns telescoping: for `A ⊆ B` and any `S`,
    `f (B ∪ S) - f B ≤ ∑ e ∈ S \ B, (f (insert e A) - f A)`. -/
lemma submodular_union_sub_le {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsNonnegSubmodular f)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (S : Finset (Fin n)) :
    f (B ∪ S) - f B ≤ ∑ e ∈ S \ B, (f (insert e A) - f A) := by
  have hdecomp : B ∪ S = B ∪ (S \ B) := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [hdecomp]
  have hdisj : Disjoint B (S \ B) := Finset.disjoint_sdiff
  generalize (S \ B) = D at hdisj ⊢
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D he ih =>
    have hdisjD : Disjoint B D := Disjoint.mono_right (Finset.subset_insert e D) hdisj
    have heB : e ∉ B := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self e D)
    have heBD : e ∉ B ∪ D := by simp [heB, he]
    have hsub : A ⊆ B ∪ D := Finset.Subset.trans hAB Finset.subset_union_left
    have hdim := hf.2.2 A (B ∪ D) e hsub heBD
    have hu : B ∪ insert e D = insert e (B ∪ D) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [hu, Finset.sum_insert he]
    linarith [ih hdisjD]

/-- **Bernoulli-cube form of the submodular expectation bound.**
    Let `f` be normalized (`f ∅ = 0`), nonnegative and submodular, and fix `O`. The subset `H`
    is a function of `n` independent Bernoulli(`p`) bits (`0 ≤ p ≤ 1`). Its membership events
    can be dependent. If `Pr[e ∈ H] ≤ p` for every `e ∉ O`, then `𝔼[f (H ∪ O)] ≥ (1 - p) * f O`. -/
theorem submodular_expect_union_ge {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsNonnegSubmodular f)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (O : Finset (Fin n))
    (H : (Fin n → Bool) → Finset (Fin n))
    (hprob : ∀ e : Fin n, e ∉ O → coinExpect p (fun ω => if e ∈ H ω then (1 : ℝ) else 0) ≤ p) :
    (1 - p) * f O ≤ coinExpect p (fun ω => f (H ω ∪ O)) := by
  classical
  -- Sort elements of Finset.univ \ O in nonincreasing order of marginal probability q(e) = 𝔼[1_{e ∈ H}]!
  let q : Fin n → ℝ := fun e => coinExpect p (fun ω => if e ∈ H ω then (1 : ℝ) else 0)
  let out : Finset (Fin n) := Finset.univ \ O
  let ord : List (Fin n) := out.toList.mergeSort (fun a b => decide (q b ≤ q a))
  have hperm : ord.Perm out.toList := List.mergeSort_perm _ _
  have hnodup : ord.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList out)
  have hmem_ord : ∀ e : Fin n, e ∈ ord ↔ e ∉ O := by
    intro e
    rw [hperm.mem_iff, Finset.mem_toList, Finset.mem_sdiff]
    simp
  have hpair_q : ord.Pairwise (fun a b => q b ≤ q a) := by
    have hs := List.pairwise_mergeSort (l := out.toList)
      (le := fun a b => decide (q b ≤ q a))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h2 h1)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    exact hs.imp (fun h => by simpa using h)
  -- Prefix sets P_j = O ∪ (ord.take j).toFinset and values h_j = f (P_j)
  let P : ℕ → Finset (Fin n) := fun j => O ∪ (ord.take j).toFinset
  have hP0 : P 0 = O := by simp [P]
  have hP_succ : ∀ (j : ℕ) (hj : j < ord.length), P (j + 1) = insert ord[j] (P j) := by
    intro j hj
    dsimp only [P]
    rw [List.take_succ_eq_append_getElem hj]
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton,
      Finset.mem_insert]
    tauto
  have hnot_mem_P : ∀ (j : ℕ) (hj : j < ord.length), ord[j] ∉ P j := by
    intro j hj hm
    simp only [P, Finset.mem_union, List.mem_toFinset] at hm
    rcases hm with hO | htk
    · exact (hmem_ord ord[j]).mp (List.getElem_mem hj) hO
    · obtain ⟨i, hi_tk, hget⟩ := List.getElem_of_mem htk
      rw [List.length_take] at hi_tk
      have hij : i < j := lt_of_lt_of_le hi_tk (Nat.min_le_left _ _)
      have hi_len : i < ord.length := lt_trans hij hj
      rw [List.getElem_take] at hget
      have := (List.Nodup.getElem_inj_iff hnodup).mp hget
      omega
  -- Pathwise diminishing-returns telescoping for each ω!
  have hpath : ∀ ω : Fin n → Bool,
      f O + ∑ j ∈ Finset.range ord.length,
        (if hj : j < ord.length then
          (if ord[j] ∈ H ω then (1 : ℝ) else 0) * (f (P (j + 1)) - f (P j))
        else 0) ≤ f (H ω ∪ O) := by
    intro ω
    let Hsub : ℕ → Finset (Fin n) := fun j => O ∪ ((ord.take j).toFinset ∩ H ω)
    have hH0 : Hsub 0 = O := by simp [Hsub]
    have hH_end : Hsub ord.length = H ω ∪ O := by
      dsimp only [Hsub]
      rw [List.take_length]
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, hmem_ord]
      by_cases hxO : x ∈ O <;> simp [hxO]
    have hstep : ∀ k : ℕ, k ≤ ord.length →
        f O + ∑ j ∈ Finset.range k,
          (if hj : j < ord.length then
            (if ord[j] ∈ H ω then (1 : ℝ) else 0) * (f (P (j + 1)) - f (P j))
          else 0) ≤ f (Hsub k) := by
      intro k
      induction k with
      | zero => intro _; simp [hH0]
      | succ k ih =>
        intro hk
        have hk_lt : k < ord.length := Nat.lt_of_succ_le hk
        rw [Finset.sum_range_succ]
        simp only [hk_lt, ↓reduceDIte]
        have hih := ih (Nat.le_of_lt hk_lt)
        by_cases hmem : ord[k] ∈ H ω
        · simp only [hmem, ↓reduceIte, one_mul]
          have hHsucc : Hsub (k + 1) = insert ord[k] (Hsub k) := by
            dsimp only [Hsub]
            rw [List.take_succ_eq_append_getElem hk_lt]
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, List.mem_append,
              List.mem_singleton, Finset.mem_insert]
            constructor
            · rintro (hO | ⟨(htk | rfl), hxH⟩)
              · exact Or.inr (Or.inl hO)
              · exact Or.inr (Or.inr ⟨htk, hxH⟩)
              · exact Or.inl rfl
            · rintro (rfl | (hO | ⟨htk, hxH⟩))
              · exact Or.inr ⟨Or.inr rfl, hmem⟩
              · exact Or.inl hO
              · exact Or.inr ⟨Or.inl htk, hxH⟩
          have hsub_P : Hsub k ⊆ P k :=
            Finset.union_subset_union_right Finset.inter_subset_left
          have hdim := hf.2.2 (Hsub k) (P k) ord[k] hsub_P (hnot_mem_P k hk_lt)
          rw [hHsucc, hP_succ k hk_lt]
          linarith
        · simp only [hmem, ↓reduceIte, zero_mul, add_zero]
          have hHsame : Hsub (k + 1) = Hsub k := by
            dsimp only [Hsub]
            rw [List.take_succ_eq_append_getElem hk_lt]
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, List.mem_append,
              List.mem_singleton]
            constructor
            · rintro (hO | ⟨(htk | rfl), hxH⟩)
              · exact Or.inl hO
              · exact Or.inr ⟨htk, hxH⟩
              · exact (hmem hxH).elim
            · rintro (hO | ⟨htk, hxH⟩)
              · exact Or.inl hO
              · exact Or.inr ⟨Or.inl htk, hxH⟩
          rw [hHsame]
          exact hih
    simpa only [hH_end] using hstep ord.length (le_refl _)
  -- Take expectation of hpath!
  have hexp := coinExpect_mono hp0 hp1 hpath
  rw [coinExpect_add, coinExpect_const, coinExpect_sum] at hexp
  -- Evaluate each summand in terms of q(ord[j])!
  let pseq : ℕ → ℝ := fun j => if hj : j < ord.length then q ord[j] else 0
  have hsum_eval :
      (∑ j ∈ Finset.range ord.length,
        coinExpect p (fun ω =>
          if hj : j < ord.length then
            (if ord[j] ∈ H ω then (1 : ℝ) else 0) * (f (P (j + 1)) - f (P j))
          else 0)) =
      ∑ j ∈ Finset.range ord.length, pseq j * (f (P (j + 1)) - f (P j)) := by
    refine Finset.sum_congr rfl (fun j hj_mem => ?_)
    have hj : j < ord.length := Finset.mem_range.mp hj_mem
    simp only [hj, ↓reduceDIte, pseq]
    have hcomm : (fun ω => (if ord[j] ∈ H ω then (1 : ℝ) else 0) * (f (P (j + 1)) - f (P j))) =
        (fun ω => (f (P (j + 1)) - f (P j)) * (if ord[j] ∈ H ω then (1 : ℝ) else 0)) := by
      funext ω; ring
    rw [hcomm, coinExpect_mul_left]
    ring
  rw [hsum_eval] at hexp
  -- Abel summation by parts!
  have habel : ∀ m : ℕ,
      f (P 0) + ∑ j ∈ Finset.range m, pseq j * (f (P (j + 1)) - f (P j)) =
      (1 - pseq 0) * f (P 0) +
        (∑ j ∈ Finset.range m, (pseq j - pseq (j + 1)) * f (P (j + 1))) +
        pseq m * f (P m) := by
    intro m
    induction m with
    | zero => simp; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have hab := habel ord.length
  have hp_end : pseq ord.length = 0 := by simp [pseq]
  rw [hP0, hp_end, zero_mul, add_zero] at hab
  have hp0_le : pseq 0 ≤ p := by
    dsimp only [pseq]
    split_ifs with h0
    · exact hprob ord[0] ((hmem_ord ord[0]).mp (List.getElem_mem h0))
    · exact hp0
  have hdiff_nn : ∀ j ∈ Finset.range ord.length, 0 ≤ (pseq j - pseq (j + 1)) * f (P (j + 1)) := by
    intro j hj_mem
    have hj : j < ord.length := Finset.mem_range.mp hj_mem
    refine mul_nonneg ?_ (hf.2.1 _)
    dsimp only [pseq]
    simp only [hj, ↓reduceDIte]
    split_ifs with hj1
    · have hle := (List.pairwise_iff_getElem.mp hpair_q) j (j + 1) hj hj1 (Nat.lt_succ_self j)
      linarith
    · have hq_nn : 0 ≤ q ord[j] := by
        dsimp only [q]
        have h0 := coinExpect_mono hp0 hp1 (X := fun _ => (0 : ℝ))
          (Y := fun ω => if ord[j] ∈ H ω then 1 else 0) (fun ω => by split_ifs <;> linarith)
        rw [coinExpect_const] at h0
        exact h0
      linarith
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range ord.length, (pseq j - pseq (j + 1)) * f (P (j + 1)) :=
    Finset.sum_nonneg hdiff_nn
  have hfirst_ge : (1 - p) * f O ≤ (1 - pseq 0) * f O :=
    mul_le_mul_of_nonneg_right (by linarith) (hf.2.1 O)
  linarith

/-! ### Live-Stack Persistence and Pathwise Submodular Bounds -/

/-- One chain point insertion never resurrects any older record ID `id ≠ e.recId` into `liveRecordIds`. -/
lemma liveRecordIds_mono_pointStep {E ι : Type*} (M : FiniteRankMatroid E) (L : ℕ)
    {chains chains' : List (Chain E ι)} {e : ChainEntry E ι}
    (hstep : IsChainPointStep M chains chains' e)
    {id : ι} (hne : id ≠ e.recId) (hmem : id ∈ liveRecordIds L chains') :
    id ∈ liveRecordIds L chains := by
  unfold liveRecordIds at hmem ⊢
  rw [@List.mem_toFinset ι (Classical.decEq ι) _ _, List.mem_flatMap] at hmem ⊢
  obtain ⟨ch', hch', hmem_id⟩ := hmem
  rw [List.mem_map] at hmem_id
  obtain ⟨ent, hent_tail, hrec_eq⟩ := hmem_id
  rcases hstep with ⟨_, rfl⟩ | ⟨_, pref, suff, c, rfl, _, _, rfl⟩
  · simp only [List.mem_cons] at hch'
    rcases hch' with rfl | hch_old
    · have hent_mem : ent ∈ ({ tip := e, older := ([] : List (ChainEntry E ι)) } : Chain E ι).entries :=
        List.mem_of_mem_take hent_tail
      simp only [Chain.entries, List.mem_singleton] at hent_mem
      subst hent_mem
      exact (hne hrec_eq.symm).elim
    · exact ⟨ch', hch_old, List.mem_map.mpr ⟨ent, hent_tail, hrec_eq⟩⟩
  · simp only [List.mem_append, List.mem_cons] at hch'
    rcases hch' with hp | rfl | hs
    · exact ⟨ch', by simp [hp], List.mem_map.mpr ⟨ent, hent_tail, hrec_eq⟩⟩
    · -- ch' = { tip := e, older := c.entries }, so ch'.tail L = (e :: c.entries).take L!
      cases L with
      | zero => simp [Chain.tail] at hent_tail
      | succ L' =>
        simp only [Chain.tail, Chain.entries, List.take_succ_cons, List.mem_cons] at hent_tail
        rcases hent_tail with rfl | hent_take
        · exact (hne hrec_eq.symm).elim
        · have hent_tail_c : ent ∈ c.tail (L' + 1) := by
            unfold Chain.tail Chain.entries
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hent_take
            rw [List.length_take] at hidx
            have hidx2 : idx < ((c.tip :: c.older).take (L' + 1)).length := by
              rw [List.length_take]; omega
            have hm := List.getElem_mem hidx2
            rw [List.getElem_take] at hget hm
            rwa [hget] at hm
          exact ⟨c, by simp, List.mem_map.mpr ⟨ent, hent_tail_c, hrec_eq⟩⟩
    · exact ⟨ch', by simp [hs], List.mem_map.mpr ⟨ent, hent_tail, hrec_eq⟩⟩

lemma liveRecordIds_mono_batchStep {E ι : Type*} (M : FiniteRankMatroid E) (L : ℕ)
    {chains chains' : List (Chain E ι)} {es : List (ChainEntry E ι)}
    (hbatch : IsChainBatchStep M chains es chains')
    {id : ι} (hne : ∀ e ∈ es, id ≠ e.recId) (hmem : id ∈ liveRecordIds L chains') :
    id ∈ liveRecordIds L chains := by
  induction hbatch with
  | nil _ => exact hmem
  | cons c₀ c₁ c₂ e es h1 _ ih =>
    have h1_mem := ih (fun e' he' => hne e' (List.mem_cons_of_mem e he')) hmem
    exact liveRecordIds_mono_pointStep M L h1 (hne e List.mem_cons_self) h1_mem

/-- Carries the history, persistence and discarded-mass invariants of Sections 2 to 4 over to
    submodular path runs, for use in `submodular_pathwise_core` and both compared approximation
    theorems. The proof views the path as an unpruned or pruned run for the marginal weights
    `f(insert i S_i) - f(S_i)`, replaced by `0` when `ω i` is false. -/
lemma submodularPathRun_invariants {E : Type*} (M : FiniteRankMatroid E) {n : ℕ}
    {B : Fin n → Set E} {f : Finset (Fin n) → ℝ} {α : ℝ} (hα : 1 < α)
    {tailLen : Option ℕ} (htail : ∀ L, tailLen = some L → 1 ≤ L)
    {ω : Fin n → Bool}
    {hist : Fin (n + 1) → List (SavedRecord E (Fin n))}
    {chains : Fin (n + 1) → List (Chain E (Fin n))}
    (hrun : IsSubmodularPathRun M B f α tailLen ω hist chains) :
    let H := hist (Fin.last n)
    let R := optLiveRecords tailLen (chains (Fin.last n)) H
    let q := optLossCoeff α tailLen
    IsValidHistory M H ∧
    R.Sublist H ∧
    ((H.map SavedRecord.id).Nodup ∧
      ∀ r ∈ H, r.block = B r.id ∧
        r.weight = f (insert r.id (recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc)))) -
          f (recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc))) ∧
        r.weight > α * flatPrice M (stackPts (hist r.id.castSucc)) (B r.id)) ∧
    (∀ (i : Fin n),
      let live_i := optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)
      flatPrice M (stackPts live_i) (B i) = flatPrice M (stackPts (hist i.castSucc)) (B i) ∧
      (hist i.castSucc).Sublist H ∧
      (∀ r ∈ R, r.id.val < i.val → r ∈ live_i)) ∧
    totalRankGain M (H.filter (fun r => !(@decide (r ∈ R) (Classical.propDecidable _)))) ≤
      q * totalRankGain M H := by
  classical
  -- Use effective weights w_eff i = if ω i then f(insert i S_i) - f(S_i) else 0!
  -- Wait: if w_eff i = 0 when ω i = false, then w_eff i ≤ 0 ≤ α * c_i so item i NEVER passes when ω i = false!
  -- And when ω i = true, w_eff i = f(insert i S_i) - f(S_i), so passing w_eff i > α * c_i ↔ wi > α * c_i ∧ ω i = true!
  let w_eff : Fin n → ℝ := fun i =>
    let live := optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)
    let S := recordIdSet live
    if ω i = true then f (insert i S) - f S else 0
  have hprice_nn : ∀ i : Fin n, 0 ≤ flatPrice M (stackPts (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc))) (B i) :=
    fun i => stepIntegral_nonneg _ _ (fun _ _ _ => Nat.cast_nonneg _)
  have hpass_iff : ∀ i : Fin n,
      (w_eff i > α * flatPrice M (stackPts (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc))) (B i)) ↔
      (f (insert i (recordIdSet (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)))) -
        f (recordIdSet (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc))) >
        α * flatPrice M (stackPts (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc))) (B i) ∧
        ω i = true) := by
    intro i
    dsimp only [w_eff]
    cases hω : ω i
    · simp only [Bool.false_eq_true, ↓reduceIte, and_false, iff_false]
      have hc := hprice_nn i
      nlinarith
    · simp
  cases htl : tailLen with
  | none =>
    -- Unpruned case: live = hist, q = 0, dropped = []!
    have hunp : IsUnprunedRun M B w_eff α hist := by
      refine ⟨hrun.1, fun i => ?_⟩
      have hstep := hrun.2.2 i
      simp only [htl, optLiveRecords] at hstep hpass_iff ⊢
      constructor
      · intro hpass
        have hpass' := (hpass_iff i).mp hpass
        obtain ⟨r, hsucc, hid, hblk, hwt, hval, _⟩ := hstep.1 hpass'
        refine ⟨r, hsucc, hid, hblk, ?_, hval⟩
        dsimp only [w_eff]; simp only [htl, optLiveRecords, hpass'.2, ↓reduceIte]; exact hwt
      · intro hfail
        have hfail' : ¬ _ := fun h => hfail ((hpass_iff i).mpr h)
        exact (hstep.2 hfail').1
    have hH := isValidHistory_of_unprunedRun M hunp (Fin.last n)
    obtain ⟨hnodup, hinfo⟩ := unprunedRun_ids_lt M hunp (Fin.last n)
    dsimp only [optLiveRecords, optLossCoeff]
    refine ⟨hH, List.Sublist.refl _, ⟨hnodup, fun r hr => ?_⟩, fun i => ?_, ?_⟩
    · -- Reconstruct the admission step of r at step r.id!
      have hr_sub : (hist r.id.castSucc).Sublist (hist (Fin.last n)) :=
        sublist_of_unprunedRun M hunp r.id.castSucc (Fin.last n) (Fin.le_last _)
      have hnot_before : r ∉ hist r.id.castSucc := by
        intro hm
        have hlt := ((unprunedRun_ids_lt M hunp r.id.castSucc).2 r hm).1
        simp only [Fin.val_castSucc] at hlt
        omega
      have hpass_r : w_eff r.id > α * flatPrice M (stackPts (hist r.id.castSucc)) (B r.id) := by
        by_contra hfail
        have heq_s := (hunp.2 r.id).2 hfail
        -- Show r ∉ hist k for all k ≥ r.id.succ by induction!
        have hnot_after : ∀ k : Fin (n + 1), r ∉ hist k := by
          intro k
          induction k using Fin.induction with
          | zero => rw [hunp.1]; simp
          | succ j ih =>
            by_cases hji : j = r.id
            · subst hji; rwa [heq_s]
            · by_cases hpj : w_eff j > α * flatPrice M (stackPts (hist j.castSucc)) (B j)
              · obtain ⟨r', hsucc', hid', _⟩ := (hunp.2 j).1 hpj
                rw [hsucc', List.mem_append, List.mem_singleton]
                rintro (hprev | rfl)
                · exact ih hprev
                · exact hji hid'.symm
              · rw [(hunp.2 j).2 hpj]; exact ih
        exact hnot_after (Fin.last n) hr
      have hpass' := (hpass_iff r.id).mp (by simpa only [htl, optLiveRecords] using hpass_r)
      simp only [htl, optLiveRecords] at hpass'
      obtain ⟨hblk, hwt⟩ := (hinfo r hr).2
      have hw_eq : w_eff r.id = f (insert r.id (recordIdSet (hist r.id.castSucc))) -
          f (recordIdSet (hist r.id.castSucc)) := by
        dsimp only [w_eff]; simp only [htl, optLiveRecords, hpass'.2, ↓reduceIte]
      exact ⟨hblk, by rw [hwt, hw_eq], by rw [hwt, hw_eq]; exact hpass'.1⟩
    · refine ⟨rfl, sublist_of_unprunedRun M hunp i.castSucc (Fin.last n) (Fin.le_last _), fun r hr hlt => ?_⟩
      -- If r ∈ hist (Fin.last n) and r.id.val < i.val, then r ∈ hist i.castSucc!
      have hrec : ∀ (k : Fin (n + 1)), i.castSucc ≤ k → r ∈ hist k → r ∈ hist i.castSucc := by
        intro k
        induction k using Fin.induction with
        | zero =>
          intro hle hm
          have : i.castSucc = 0 := Fin.le_zero_iff.mp hle
          rwa [this]
        | succ j ih =>
          intro hle hm
          rcases eq_or_lt_of_le hle with heq | hlt_k
          · rw [heq]; exact hm
          · have hle' : i.castSucc ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt_k
            have hij : i.val ≤ j.val := hle'
            by_cases hpj : w_eff j > α * flatPrice M (stackPts (hist j.castSucc)) (B j)
            · obtain ⟨r', hsucc', hid', _⟩ := (hunp.2 j).1 hpj
              rw [hsucc', List.mem_append, List.mem_singleton] at hm
              rcases hm with hprev | rfl
              · exact ih hle' hprev
              · exfalso; have : r.id.val = j.val := congrArg Fin.val hid'; omega
            · rw [(hunp.2 j).2 hpj] at hm; exact ih hle' hm
      exact hrec (Fin.last n) (Fin.le_last _) hr
    · have hemp : (hist (Fin.last n)).filter
          (fun r => !(@decide (r ∈ hist (Fin.last n)) (Classical.propDecidable _))) = [] :=
        List.filter_eq_nil_iff.mpr (fun r hr => by simp [hr])
      rw [hemp]; simp [totalRankGain]
  | some L =>
    have hL : 1 ≤ L := htail L htl
    have hpr : IsPrunedRun M B w_eff α L hist chains := by
      refine ⟨hrun.1, hrun.2.1, fun i => ?_⟩
      have hstep := hrun.2.2 i
      simp only [htl, optLiveRecords] at hstep hpass_iff ⊢
      constructor
      · intro hpass
        have hpass' := (hpass_iff i).mp hpass
        obtain ⟨r, hsucc, hid, hblk, hwt, hval, hbat⟩ := hstep.1 hpass'
        refine ⟨r, hsucc, hid, hblk, ?_, hval, hbat⟩
        dsimp only [w_eff]; simp only [htl, optLiveRecords, hpass'.2, ↓reduceIte]; exact hwt
      · intro hfail
        have hfail' : ¬ _ := fun h => hfail ((hpass_iff i).mpr h)
        exact hstep.2 hfail'
    obtain ⟨hinv, hunp⟩ := prunedRun_invariants M hα hL hpr
    have hH := isValidHistory_of_unprunedRun M hunp (Fin.last n)
    obtain ⟨hnodup, hinfo⟩ := unprunedRun_ids_lt M hunp (Fin.last n)
    have hdrop := pruned_discarded_mass_le M hα hL hpr (Fin.last n)
    dsimp only [optLiveRecords, optLossCoeff]
    refine ⟨hH, List.filter_sublist, ⟨hnodup, fun r hr => ?_⟩, fun i => ?_, ?_⟩
    · have hpass_r : w_eff r.id > α * flatPrice M (stackPts (hist r.id.castSucc)) (B r.id) := by
        by_contra hfail
        have heq_s := (hunp.2 r.id).2 hfail
        have hnot_after : ∀ k : Fin (n + 1), r ∉ hist k := by
          intro k
          induction k using Fin.induction with
          | zero => rw [hunp.1]; simp
          | succ j ih =>
            by_cases hji : j = r.id
            · subst hji; rwa [heq_s]
            · by_cases hpj : w_eff j > α * flatPrice M (stackPts (hist j.castSucc)) (B j)
              · obtain ⟨r', hsucc', hid', _⟩ := (hunp.2 j).1 hpj
                rw [hsucc', List.mem_append, List.mem_singleton]
                rintro (hprev | rfl)
                · exact ih hprev
                · exact hji hid'.symm
              · rw [(hunp.2 j).2 hpj]; exact ih
        exact hnot_after (Fin.last n) hr
      have hlive_price :
          flatPrice M (stackPts (liveRecords L (chains r.id.castSucc) (hist r.id.castSucc))) (B r.id) =
          flatPrice M (stackPts (hist r.id.castSucc)) (B r.id) := by
        obtain ⟨_, _, _, hfl, hperm⟩ := hinv r.id.castSucc
        have htip_in_H : ∀ c ∈ chains r.id.castSucc,
            ∃ r' ∈ hist r.id.castSucc, r'.id = c.tip.recId ∧ (c.tip.pt, c.tip.label) ∈ recordPts r' := by
          intro c hc
          have hmem_H := hperm.subset (List.mem_flatMap.mpr ⟨c, hc, show c.tip ∈ c.entries by simp [Chain.entries]⟩)
          rw [List.mem_flatMap] at hmem_H
          obtain ⟨r', hr'H, hmem_r'⟩ := hmem_H
          unfold recordChainEntries at hmem_r'
          rw [List.mem_map] at hmem_r'
          obtain ⟨p, hp_zip, hp_eq⟩ := hmem_r'
          exact ⟨r', hr'H, by rw [← hp_eq], by
            have hp_pt : p = (c.tip.pt, c.tip.label) := by rw [← hp_eq]
            rwa [← hp_pt]⟩
        have hfl_l := levelFlat_liveRecords_eq_history M hL hfl htip_in_H
        have hsub : ptLabels (stackPts (liveRecords L (chains r.id.castSucc) (hist r.id.castSucc))) ⊆
            ptLabels (stackPts (hist r.id.castSucc)) :=
          ptLabels_subset_of_pts_subset (stackPts_sublist_subset List.filter_sublist)
        rw [← M.flatPrice_eq_stepIntegral_superset _ (B r.id) hsub]
        unfold flatPrice
        exact stepIntegral_congr _ (fun t _ ht => by rw [hfl_l t ht])
      have hpass_live : w_eff r.id > α * flatPrice M (stackPts (liveRecords L (chains r.id.castSucc) (hist r.id.castSucc))) (B r.id) := by
        rwa [hlive_price]
      have hpass' := (hpass_iff r.id).mp (by simpa only [htl, optLiveRecords] using hpass_live)
      simp only [htl, optLiveRecords] at hpass'
      obtain ⟨hblk, hwt⟩ := (hinfo r hr).2
      have hw_eq : w_eff r.id = f (insert r.id (recordIdSet (liveRecords L (chains r.id.castSucc) (hist r.id.castSucc)))) -
          f (recordIdSet (liveRecords L (chains r.id.castSucc) (hist r.id.castSucc))) := by
        dsimp only [w_eff]; simp only [htl, optLiveRecords, hpass'.2, ↓reduceIte]
      exact ⟨hblk, by rw [hwt, hw_eq], by rw [hwt, hw_eq, ← hlive_price]; exact hpass'.1⟩
    · obtain ⟨_, _, _, hfl, hperm⟩ := hinv i.castSucc
      have htip_in_H : ∀ c ∈ chains i.castSucc,
          ∃ r' ∈ hist i.castSucc, r'.id = c.tip.recId ∧ (c.tip.pt, c.tip.label) ∈ recordPts r' := by
        intro c hc
        have hmem_H := hperm.subset (List.mem_flatMap.mpr ⟨c, hc, show c.tip ∈ c.entries by simp [Chain.entries]⟩)
        rw [List.mem_flatMap] at hmem_H
        obtain ⟨r', hr'H, hmem_r'⟩ := hmem_H
        unfold recordChainEntries at hmem_r'
        rw [List.mem_map] at hmem_r'
        obtain ⟨p, hp_zip, hp_eq⟩ := hmem_r'
        exact ⟨r', hr'H, by rw [← hp_eq], by
          have hp_pt : p = (c.tip.pt, c.tip.label) := by rw [← hp_eq]
          rwa [← hp_pt]⟩
      have hfl_l := levelFlat_liveRecords_eq_history M hL hfl htip_in_H
      have hlive_price :
          flatPrice M (stackPts (liveRecords L (chains i.castSucc) (hist i.castSucc))) (B i) =
          flatPrice M (stackPts (hist i.castSucc)) (B i) := by
        have hsub : ptLabels (stackPts (liveRecords L (chains i.castSucc) (hist i.castSucc))) ⊆
            ptLabels (stackPts (hist i.castSucc)) :=
          ptLabels_subset_of_pts_subset (stackPts_sublist_subset List.filter_sublist)
        rw [← M.flatPrice_eq_stepIntegral_superset _ (B i) hsub]
        unfold flatPrice
        exact stepIntegral_congr _ (fun t _ ht => by rw [hfl_l t ht])
      refine ⟨hlive_price, sublist_of_unprunedRun M hunp i.castSucc (Fin.last n) (Fin.le_last _),
        fun r hr hlt => ?_⟩
      -- Persistence: r ∈ liveRecords L (chains (Fin.last n)) (hist (Fin.last n)) and r.id.val < i.val
      -- implies r ∈ hist i.castSucc AND r.id ∈ liveRecordIds L (chains i.castSucc)!
      unfold liveRecords at hr ⊢
      rw [List.mem_filter] at hr ⊢
      have hr_id_last : r.id ∈ liveRecordIds L (chains (Fin.last n)) := by simpa using hr.2
      have hr_in_Hi : r ∈ hist i.castSucc := by
        have hrec : ∀ (k : Fin (n + 1)), i.castSucc ≤ k → r ∈ hist k → r ∈ hist i.castSucc := by
          intro k
          induction k using Fin.induction with
          | zero => intro hle hm; have : i.castSucc = 0 := Fin.le_zero_iff.mp hle; rwa [this]
          | succ j ih =>
            intro hle hm
            rcases eq_or_lt_of_le hle with heq | hlt_k
            · rw [heq]; exact hm
            · have hle' : i.castSucc ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt_k
              have hij : i.val ≤ j.val := hle'
              by_cases hpj : w_eff j > α * flatPrice M (stackPts (hist j.castSucc)) (B j)
              · obtain ⟨r', hsucc', hid', _⟩ := (hunp.2 j).1 hpj
                rw [hsucc', List.mem_append, List.mem_singleton] at hm
                rcases hm with hprev | rfl
                · exact ih hle' hprev
                · exfalso; have : r.id.val = j.val := congrArg Fin.val hid'; omega
              · rw [(hunp.2 j).2 hpj] at hm; exact ih hle' hm
        exact hrec (Fin.last n) (Fin.le_last _) hr.1
      have hr_live_i : r.id ∈ liveRecordIds L (chains i.castSucc) := by
        have hrec : ∀ (k : Fin (n + 1)), i.castSucc ≤ k →
            r.id ∈ liveRecordIds L (chains k) → r.id ∈ liveRecordIds L (chains i.castSucc) := by
          intro k
          induction k using Fin.induction with
          | zero => intro hle hm; have : i.castSucc = 0 := Fin.le_zero_iff.mp hle; rwa [this]
          | succ j ih =>
            intro hle hm
            rcases eq_or_lt_of_le hle with heq | hlt_k
            · rw [heq]; exact hm
            · have hle' : i.castSucc ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt_k
              have hij : i.val ≤ j.val := hle'
              by_cases hpj : w_eff j > α * flatPrice M (stackPts (liveRecords L (chains j.castSucc) (hist j.castSucc))) (B j)
              · obtain ⟨r', _, hid', _, _, _, hbat⟩ := (hpr.2.2 j).1 hpj
                have hne_ent : ∀ e ∈ recordChainEntries r', r.id ≠ e.recId := by
                  intro e he
                  unfold recordChainEntries at he
                  rw [List.mem_map] at he
                  obtain ⟨p, _, rfl⟩ := he
                  intro heq
                  have : r.id.val = j.val := by rw [heq, hid']
                  omega
                exact ih hle' (liveRecordIds_mono_batchStep M L hbat hne_ent hm)
              · rw [((hpr.2.2 j).2 hpj).2] at hm
                exact ih hle' hm
        exact hrec (Fin.last n) (Fin.le_last _) hr_id_last
      exact ⟨hr_in_Hi, by simp [hr_live_i]⟩
    · -- Show filter (fun r => !(r ∈ liveRecords L Ch H)) H = droppedRecords L Ch H!
      have hfilt_eq : (hist (Fin.last n)).filter
          (fun r => !(@decide (r ∈ liveRecords L (chains (Fin.last n)) (hist (Fin.last n)))
            (Classical.propDecidable _))) =
          droppedRecords L (chains (Fin.last n)) (hist (Fin.last n)) := by
        unfold droppedRecords
        refine List.filter_congr (fun r hr => ?_)
        unfold liveRecords
        by_cases hmem : r.id ∈ liveRecordIds L (chains (Fin.last n))
        · have hm : r ∈ (hist (Fin.last n)).filter (fun r' => @decide (r'.id ∈ liveRecordIds L (chains (Fin.last n))) (Classical.propDecidable _)) :=
            List.mem_filter.mpr ⟨hr, by simp [hmem]⟩
          simp [hmem, hm]
        · have hm : r ∉ (hist (Fin.last n)).filter (fun r' => @decide (r'.id ∈ liveRecordIds L (chains (Fin.last n))) (Classical.propDecidable _)) := by
            intro h; have := (List.mem_filter.mp h).2; simp [hmem] at this
          simp [hmem, hm]
      rw [hfilt_eq]
      exact hdrop

/-- **Pathwise Submodular Core Lemma (Telescoping in `(5)` and the competitor bound in `(6)`)**
    For normalized nonnegative submodular `f`, `α > 1`, `L ≥ 1` when pruning and `1 ≤ ρ(B_i) ≤ k`
    for every arrival, along any single valid `IsSubmodularPathRun`, letting `H_ids = recordIdSet H`,
    `T = reverseScan M R`, `T_ids = recordIdSet T`, `G = recordGainSum H`, `W = totalRankGain M H`,
    `C = optGainFactor k α tailLen`:
    1. `IsPacking M B T_ids`,
    2. `f H_ids ≤ (α / (α - 1)) * G`,
    3. `G ≤ C * f T_ids`,
    4. For any packing `O : Finset (Fin n)`:
       `f (H_ids ∪ O) ≤ f H_ids + α * W - α * ∑_{r ∈ H, r.id ∈ O} ρ(B_r) * g_r + ∑_{i ∈ O \ H_ids, pass_i} (w_i - α * c_i)`. -/
lemma submodular_pathwise_core {E : Type*} (M : FiniteRankMatroid E) {n k : ℕ}
    {B : Fin n → Set E} {f : Finset (Fin n) → ℝ} (hf : IsNonnegSubmodular f)
    {α : ℝ} (hα : 1 < α) {tailLen : Option ℕ} (htail : ∀ L, tailLen = some L → 1 ≤ L)
    (hrank : ∀ i : Fin n, 1 ≤ M.rank (B i) ∧ M.rank (B i) ≤ k)
    {ω : Fin n → Bool}
    {hist : Fin (n + 1) → List (SavedRecord E (Fin n))}
    {chains : Fin (n + 1) → List (Chain E (Fin n))}
    (hrun : IsSubmodularPathRun M B f α tailLen ω hist chains)
    {O : Finset (Fin n)} (hO : IsPacking M B O) :
    let H := hist (Fin.last n)
    let R := optLiveRecords tailLen (chains (Fin.last n)) H
    let T := reverseScan M R
    let Hids := recordIdSet H
    let Tids := recordIdSet T
    let C := optGainFactor k α tailLen
    IsPacking M B Tids ∧
    f Hids ≤ (α / (α - 1)) * recordGainSum H ∧
    recordGainSum H ≤ C * f Tids ∧
    f (Hids ∪ O) ≤ f Hids + α * totalRankGain M H -
      α * ((H.filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _))).map
            (fun r => (M.rank r.block : ℝ) * r.gain)).sum +
      ∑ i ∈ O \ Hids,
        let live_i := optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)
        let S_i := recordIdSet live_i
        let wi := f (insert i S_i) - f S_i
        let ci := flatPrice M (stackPts live_i) (B i)
        if wi > α * ci then wi - α * ci else 0 := by
  classical
  dsimp only
  set H := hist (Fin.last n)
  set Ch := chains (Fin.last n)
  set R := optLiveRecords tailLen Ch H
  set T := reverseScan M R
  set Hids := recordIdSet H
  set Tids := recordIdSet T
  set q := optLossCoeff α tailLen
  set C := optGainFactor k α tailLen
  obtain ⟨hH, hR_sub, ⟨hH_nodup, hH_info⟩, hstep_info, hdrop_le⟩ :=
    submodularPathRun_invariants M hα htail hrun
  obtain ⟨hT_sub, hT_pack, hT_gain⟩ := reverseScan_guarantees M hH hR_sub
  have hT_sub_H : T.Sublist H := hT_sub.trans hR_sub
  have hT_nodup : (T.map SavedRecord.id).Nodup := (hT_sub_H.map SavedRecord.id).nodup hH_nodup
  -- 1. Packing feasibility of Tids!
  have hpack_T : IsPacking M B Tids := by
    have hu : (⋃ e ∈ Tids, B e) = (⋃ r ∈ T, r.block) := by
      ext x
      simp only [Set.mem_iUnion, Tids, recordIdSet,
        @List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_map]
      constructor
      · rintro ⟨e, ⟨r, hr, rfl⟩, hx⟩
        exact ⟨r, hr, (hH_info r (hT_sub_H.subset hr)).1.symm ▸ hx⟩
      · rintro ⟨r, hr, hx⟩
        exact ⟨r.id, ⟨r, hr, rfl⟩, (hH_info r (hT_sub_H.subset hr)).1 ▸ hx⟩
    have hsum_rk : (∑ e ∈ Tids, M.rank (B e)) = (T.map (fun r => M.rank r.block)).sum := by
      unfold Tids recordIdSet
      have hdec : @List.toFinset (Fin n) (Classical.decEq (Fin n)) (T.map SavedRecord.id) =
          @List.toFinset (Fin n) (instDecidableEqFin n) (T.map SavedRecord.id) := by
        ext x; simp
      rw [hdec, List.sum_toFinset (fun e => M.rank (B e)) hT_nodup, List.map_map]
      congr 1
      refine List.map_congr_left (fun r hr => by
        simp only [Function.comp_apply, (hH_info r (hT_sub_H.subset hr)).1])
    unfold IsPacking; rw [hu, hsum_rk, hT_pack]
  -- Helper: order monotonicity of IDs in H!
  have hH_sorted : (H.map SavedRecord.id).Pairwise (fun a b => a.val < b.val) := by
    -- Prove for all k : Fin (n + 1) by induction!
    have haux : ∀ k : Fin (n + 1),
        ((hist k).map SavedRecord.id).Pairwise (fun a b => a.val < b.val) ∧
        ∀ r ∈ hist k, r.id.val < k.val := by
      intro k
      induction k using Fin.induction with
      | zero => rw [hrun.1]; simp
      | succ i ih =>
        set live := optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)
        set S := recordIdSet live
        set wi := f (insert i S) - f S
        set ci := flatPrice M (stackPts live) (B i)
        by_cases hcond : wi > α * ci ∧ ω i = true
        · obtain ⟨r, hsucc, hid, _⟩ := (hrun.2.2 i).1 hcond
          rw [hsucc]
          refine ⟨?_, fun r' hr' => ?_⟩
          · rw [List.map_append, List.map_cons, List.map_nil, List.pairwise_append]
            refine ⟨ih.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb; subst hb
            rw [List.mem_map] at ha; obtain ⟨r', hr', rfl⟩ := ha
            rw [hid]; exact ih.2 r' hr'
          · simp only [List.mem_append, List.mem_singleton] at hr'
            rcases hr' with hprev | rfl
            · exact Nat.lt_succ_of_lt (ih.2 r' hprev)
            · rw [hid]; exact Nat.lt_succ_self _
        · rw [((hrun.2.2 i).2 hcond).1]
          exact ⟨ih.1, fun r' hr' => Nat.lt_succ_of_lt (ih.2 r' hr')⟩
    exact (haux (Fin.last n)).1
  -- 2. Telescoping f Hids ≤ recordWeightSum H ≤ (α / (α - 1)) * recordGainSum H!
  have hfH_le_w : f Hids ≤ recordWeightSum H := by
    -- Induct on prefixes H' of H using List.reverseRecOn!
    have hpref : ∀ (H' : List (SavedRecord E (Fin n))),
        H'.Sublist H →
        (∀ r ∈ H', recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc)) ⊆
          recordIdSet (H'.filter (fun r' => decide (r'.id.val < r.id.val)))) →
        f (recordIdSet H') ≤ recordWeightSum H' := by
      intro H'
      induction H' using List.reverseRecOn with
      | nil => intro _ _; simp [recordIdSet, recordWeightSum, hf.1]
      | append_singleton U r ih =>
        intro hsub hlive_sub
        have hU_sub : U.Sublist H := (List.sublist_append_left U [r]).trans hsub
        have hr_mem : r ∈ H := hsub.subset (by simp)
        have hU_ids_lt : ∀ r' ∈ U, r'.id.val < r.id.val := by
          have hpair_sub : ((U ++ [r]).map SavedRecord.id).Pairwise (fun a b => a.val < b.val) :=
            hH_sorted.sublist (hsub.map SavedRecord.id)
          rw [List.map_append, List.map_cons, List.map_nil, List.pairwise_append] at hpair_sub
          intro r' hr'
          exact hpair_sub.2.2 r'.id (List.mem_map.mpr ⟨r', hr', rfl⟩) r.id List.mem_cons_self
        have hfilt_r : (U ++ [r]).filter (fun r' => decide (r'.id.val < r.id.val)) = U := by
          rw [List.filter_append, List.filter_cons, List.filter_nil]
          have hr_not : ¬ r.id.val < r.id.val := Nat.lt_irrefl _
          simp only [hr_not, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          exact List.filter_eq_self.mpr (fun r' hr' => by simp [hU_ids_lt r' hr'])
        have hS_sub_U : recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc)) ⊆
            recordIdSet U := by
          have h1 := hlive_sub r (by simp)
          rwa [hfilt_r] at h1
        have hr_not_U : r.id ∉ recordIdSet U := by
          unfold recordIdSet
          rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_map]
          rintro ⟨r', hr', heq⟩
          have hlt := hU_ids_lt r' hr'
          have : r'.id.val = r.id.val := congrArg Fin.val heq
          omega
        have hdim := hf.2.2 _ (recordIdSet U) r.id hS_sub_U hr_not_U
        have hset_eq : recordIdSet (U ++ [r]) = insert r.id (recordIdSet U) := by
          ext x; unfold recordIdSet
          rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, Finset.mem_insert,
              @List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _]
          simp [or_comm]
        have hwt_r : r.weight =
            f (insert r.id (recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc)))) -
            f (recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc))) :=
          (hH_info r hr_mem).2.1
        have hlive_U : ∀ r' ∈ U,
            recordIdSet (optLiveRecords tailLen (chains r'.id.castSucc) (hist r'.id.castSucc)) ⊆
              recordIdSet (U.filter (fun r'' => decide (r''.id.val < r'.id.val))) := by
          intro r' hr'
          have h1 := hlive_sub r' (List.mem_append_left _ hr')
          have hf_eq : (U ++ [r]).filter (fun r'' => decide (r''.id.val < r'.id.val)) =
              U.filter (fun r'' => decide (r''.id.val < r'.id.val)) := by
            rw [List.filter_append, List.filter_cons, List.filter_nil]
            have hnot : ¬ r.id.val < r'.id.val := by have := hU_ids_lt r' hr'; omega
            simp [hnot]
          rwa [hf_eq] at h1
        have hih := ih hU_sub hlive_U
        rw [hset_eq]
        simp only [recordWeightSum, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, add_zero] at hih ⊢
        linarith
    refine hpref H (List.Sublist.refl H) (fun r hr x hx => ?_)
    -- Show x ∈ recordIdSet (live at r.id) → x ∈ recordIdSet (H.filter (< r.id))!
    unfold recordIdSet at hx ⊢
    rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_map] at hx ⊢
    obtain ⟨r', hr'_live, rfl⟩ := hx
    have hlive_sub_hist : (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc)).Sublist
        (hist r.id.castSucc) := by
      cases tailLen with
      | none => exact List.Sublist.refl _
      | some L => exact List.filter_sublist
    have hr'_hist : r' ∈ hist r.id.castSucc := hlive_sub_hist.subset hr'_live
    have hr'_H : r' ∈ H := (hstep_info r.id).2.1.subset hr'_hist
    -- Also r'.id.val < r.id.val because r' ∈ hist r.id.castSucc!
    have hr'_lt : r'.id.val < r.id.val := by
      have haux : ∀ (k : Fin (n + 1)), ∀ r'' ∈ hist k, r''.id.val < k.val := by
        intro k
        induction k using Fin.induction with
        | zero => rw [hrun.1]; simp
        | succ j ih =>
          intro r'' hr''
          by_cases hcond : f (insert j (recordIdSet (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc)))) -
              f (recordIdSet (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc))) >
              α * flatPrice M (stackPts (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc))) (B j) ∧
              ω j = true
          · obtain ⟨r0, hsucc, hid, _⟩ := (hrun.2.2 j).1 hcond
            rw [hsucc, List.mem_append, List.mem_singleton] at hr''
            rcases hr'' with hp | rfl
            · exact Nat.lt_succ_of_lt (ih r'' hp)
            · rw [hid]; exact Nat.lt_succ_self _
          · rw [((hrun.2.2 j).2 hcond).1] at hr''
            exact Nat.lt_succ_of_lt (ih r'' hr'')
      exact haux r.id.castSucc r' hr'_hist
    exact ⟨r', List.mem_filter.mpr ⟨hr'_H, by simp [hr'_lt]⟩, rfl⟩
  have hwH_le_G : recordWeightSum H ≤ (α / (α - 1)) * recordGainSum H := by
    have hpt : ∀ r ∈ H, r.weight ≤ (α / (α - 1)) * r.gain := by
      intro r hr
      obtain ⟨U, V, hsp⟩ := List.append_of_mem hr
      obtain ⟨H₀, hstep, _⟩ := isRetainedFromValid_of_sublist M hH (List.Sublist.refl H) U r V hsp
      have hgt := (hH_info r hr).2.2
      -- H₀ witnesses step validity. Recover the actual admission using the path at r.id
      -- and uniqueness of that ID, then prove r.weight > α * r.price.
      have hpass_r : r.weight > α * r.price := by
        -- Show r is the unique record admitted at step r.id!
        have hstep_id := hrun.2.2 r.id
        by_cases hcond :
            f (insert r.id (recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc)))) -
              f (recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc))) >
            α * flatPrice M (stackPts (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc))) (B r.id) ∧
            ω r.id = true
        · obtain ⟨r0, hsucc, hid0, hblk0, hwt0, hval0, _⟩ := hstep_id.1 hcond
          have hr0_H : r0 ∈ H := by
            -- r0 ∈ hist r.id.succ ⊆ H
            have hsub_s : (hist r.id.succ).Sublist H := by
              have hrec : ∀ (k : Fin (n + 1)), r.id.succ ≤ k → (hist r.id.succ).Sublist (hist k) := by
                intro k
                induction k using Fin.induction with
                | zero => intro hle; exfalso; exact Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos _) hle)
                | succ j ih =>
                  intro hle
                  rcases eq_or_lt_of_le hle with heq | hlt
                  · rw [heq]
                  · have h1 := ih (Fin.le_castSucc_iff.mpr hlt)
                    rcases Classical.em (f (insert j (recordIdSet (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc)))) -
                        f (recordIdSet (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc))) >
                      α * flatPrice M (stackPts (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc))) (B j) ∧
                      ω j = true) with hc | hc
                    · obtain ⟨r', hs', _⟩ := (hrun.2.2 j).1 hc
                      rw [hs']; exact h1.trans (List.sublist_append_left _ _)
                    · rw [((hrun.2.2 j).2 hc).1]; exact h1
              exact hrec (Fin.last n) (Fin.le_last _)
            exact hsub_s.subset (by rw [hsucc]; simp)
          -- Since H.map id is Nodup and r0.id = r.id, r0 = r!
          have hr_eq : r = r0 := by
            obtain ⟨i1, hi1, hget1⟩ := List.getElem_of_mem hr
            obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem hr0_H
            have hmap_eq : (H.map SavedRecord.id)[i1]'(by rw [List.length_map]; exact hi1) =
                (H.map SavedRecord.id)[i2]'(by rw [List.length_map]; exact hi2) := by
              simp only [List.getElem_map, hget1, hget2, hid0]
            have hi_eq := (List.Nodup.getElem_inj_iff hH_nodup).mp hmap_eq
            rw [← hget1, ← hget2]; congr
          rw [hr_eq, hwt0, hval0.1, hblk0]
          exact hcond.1
        · exfalso
          -- If ¬ hcond, r.id was never added to hist, contradicting hr ∈ H!
          have hno : ∀ k : Fin (n + 1), ∀ r' ∈ hist k, r'.id ≠ r.id := by
            intro k
            induction k using Fin.induction with
            | zero => rw [hrun.1]; simp
            | succ j ih =>
              intro r' hr'
              by_cases hj : j = r.id
              · subst hj
                rw [((hrun.2.2 r.id).2 hcond).1] at hr'
                exact ih r' hr'
              · rcases Classical.em (f (insert j (recordIdSet (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc)))) -
                    f (recordIdSet (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc))) >
                  α * flatPrice M (stackPts (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc))) (B j) ∧
                  ω j = true) with hc | hc
                · obtain ⟨r0, hs, hid0, _⟩ := (hrun.2.2 j).1 hc
                  rw [hs, List.mem_append, List.mem_singleton] at hr'
                  rcases hr' with hp | rfl
                  · exact ih r' hp
                  · rw [hid0]; exact hj
                · rw [((hrun.2.2 j).2 hc).1] at hr'
                  exact ih r' hr'
          exact hno (Fin.last n) r hr rfl
      have hg_eq : r.gain = r.weight - r.price := hstep.2.1
      have hα1 : 0 < α - 1 := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hα1]
      nlinarith
    have hsum_aux : ∀ (S : List (SavedRecord E (Fin n))),
        (∀ r ∈ S, r.weight ≤ (α / (α - 1)) * r.gain) →
        recordWeightSum S ≤ (α / (α - 1)) * recordGainSum S := by
      intro S
      induction S with
      | nil => intro _; simp [recordWeightSum, recordGainSum]
      | cons r rs ih =>
        intro hS
        have h1 := hS r List.mem_cons_self
        have h2 := ih (fun r' hr' => hS r' (List.mem_cons_of_mem r hr'))
        simp only [recordWeightSum, recordGainSum, List.map_cons, List.sum_cons] at h2 ⊢
        linarith
    exact hsum_aux H hpt
  have hfH_bound : f Hids ≤ (α / (α - 1)) * recordGainSum H := le_trans hfH_le_w hwH_le_G
  -- 3. Telescoping f Tids ≥ recordWeightSum T ≥ recordGainSum R, and G ≤ C * f Tids!
  have hfT_ge_w : recordWeightSum T ≤ f Tids := by
    have hT_sorted : (T.map SavedRecord.id).Pairwise (fun a b => a.val < b.val) :=
      hH_sorted.sublist (hT_sub_H.map SavedRecord.id)
    have hpref : ∀ (T' : List (SavedRecord E (Fin n))),
        T'.Sublist T → recordWeightSum T' ≤ f (recordIdSet T') := by
      intro T'
      induction T' using List.reverseRecOn with
      | nil => intro _; simp [recordWeightSum, recordIdSet, hf.1]
      | append_singleton U r ih =>
        intro hsub
        have hU_sub : U.Sublist T := (List.sublist_append_left U [r]).trans hsub
        have hr_T : r ∈ T := hsub.subset (by simp)
        have hr_H : r ∈ H := hT_sub_H.subset hr_T
        have hU_lt : ∀ r' ∈ U, r'.id.val < r.id.val := by
          have hp := hT_sorted.sublist (hsub.map SavedRecord.id)
          rw [List.map_append, List.map_cons, List.map_nil, List.pairwise_append] at hp
          intro r' hr'
          exact hp.2.2 r'.id (List.mem_map.mpr ⟨r', hr', rfl⟩) r.id List.mem_cons_self
        -- Every r' ∈ U lies in R with r'.id.val < r.id.val, hence lies in live_r by persistence!
        have hU_sub_S : recordIdSet U ⊆
            recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc)) := by
          intro x hx
          unfold recordIdSet at hx ⊢
          rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_map] at hx ⊢
          obtain ⟨r', hr'U, rfl⟩ := hx
          have hr'R : r' ∈ R := hT_sub.subset (hU_sub.subset hr'U)
          exact ⟨r', (hstep_info r.id).2.2 r' hr'R (hU_lt r' hr'U), rfl⟩
        have hr_not_S : r.id ∉
            recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc)) := by
          unfold recordIdSet
          rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_map]
          rintro ⟨r', hr'_live, heq⟩
          have hlive_sub : (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc)).Sublist
              (hist r.id.castSucc) := by
            cases tailLen with | none => exact List.Sublist.refl _ | some _ => exact List.filter_sublist
          have hr'_hist := hlive_sub.subset hr'_live
          have hr'_lt : r'.id.val < r.id.val := by
            have haux : ∀ (k : Fin (n + 1)), ∀ r'' ∈ hist k, r''.id.val < k.val := by
              intro k; induction k using Fin.induction with
              | zero => rw [hrun.1]; simp
              | succ j ih =>
                intro r'' hr''
                rcases Classical.em (f (insert j (recordIdSet (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc)))) -
                    f (recordIdSet (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc))) >
                  α * flatPrice M (stackPts (optLiveRecords tailLen (chains j.castSucc) (hist j.castSucc))) (B j) ∧
                  ω j = true) with hc | hc
                · obtain ⟨r0, hs, hid0, _⟩ := (hrun.2.2 j).1 hc
                  rw [hs, List.mem_append, List.mem_singleton] at hr''
                  rcases hr'' with hp | rfl
                  · exact Nat.lt_succ_of_lt (ih r'' hp)
                  · rw [hid0]; exact Nat.lt_succ_self _
                · rw [((hrun.2.2 j).2 hc).1] at hr''; exact Nat.lt_succ_of_lt (ih r'' hr'')
            exact haux r.id.castSucc r' hr'_hist
          have : r'.id.val = r.id.val := congrArg Fin.val heq
          omega
        have hdim := hf.2.2 (recordIdSet U)
          (recordIdSet (optLiveRecords tailLen (chains r.id.castSucc) (hist r.id.castSucc)))
          r.id hU_sub_S hr_not_S
        have hset_eq : recordIdSet (U ++ [r]) = insert r.id (recordIdSet U) := by
          ext x; unfold recordIdSet
          rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, Finset.mem_insert,
              @List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _]
          simp [or_comm]
        have hwt_r := (hH_info r hr_H).2.1
        have hih := ih hU_sub
        rw [hset_eq]
        simp only [recordWeightSum, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, add_zero] at hih ⊢
        linarith
    exact hpref T (List.Sublist.refl T)
  -- Derive G ≤ C * f Tids from G - G_R ≤ W_del ≤ (q/(1-q)) * W_R ≤ (kq/(1-q)) * G_R!
  have hG_le_CfT : recordGainSum H ≤ C * f Tids := by
    let D := H.filter (fun r => !(@decide (r ∈ R) (Classical.propDecidable _)))
    have hsplit_G : recordGainSum R + recordGainSum D = recordGainSum H := by
      -- Since R is a filter of H (or R = H), partition H by r ∈ R!
      have hR_eq_filt : R = H.filter (fun r => @decide (r ∈ R) (Classical.propDecidable _)) := by
        cases htl : tailLen with
        | none =>
          simp only [R, htl, optLiveRecords]
          exact (List.filter_eq_self.mpr (fun r hr => by simp [hr])).symm
        | some L =>
          simp only [R, htl, optLiveRecords]
          unfold liveRecords
          refine List.filter_congr (fun r hr => ?_)
          by_cases hmem : r.id ∈ liveRecordIds L Ch
          · have hm : r ∈ H.filter (fun r' => @decide (r'.id ∈ liveRecordIds L Ch) (Classical.propDecidable _)) :=
              List.mem_filter.mpr ⟨hr, by simp [hmem]⟩
            simp [hmem, hm]
          · have hm : r ∉ H.filter (fun r' => @decide (r'.id ∈ liveRecordIds L Ch) (Classical.propDecidable _)) := by
              intro h; have := (List.mem_filter.mp h).2; simp [hmem] at this
            simp [hmem, hm]
      rw [hR_eq_filt]
      dsimp only [D]
      clear hR_eq_filt
      generalize H = S
      induction S with
      | nil => simp [recordGainSum]
      | cons r rs ih =>
        simp only [List.filter_cons, recordGainSum, List.map_cons, List.sum_cons] at ih ⊢
        by_cases hmem : r ∈ R
        · simp only [hmem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons] at ih ⊢; linarith
        · simp only [hmem, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons] at ih ⊢; linarith
    have hsplit_W : totalRankGain M R + totalRankGain M D = totalRankGain M H := by
      have hR_eq_filt : R = H.filter (fun r => @decide (r ∈ R) (Classical.propDecidable _)) := by
        cases htl : tailLen with
        | none =>
          simp only [R, htl, optLiveRecords]
          exact (List.filter_eq_self.mpr (fun r hr => by simp [hr])).symm
        | some L =>
          simp only [R, htl, optLiveRecords]
          unfold liveRecords
          refine List.filter_congr (fun r hr => ?_)
          by_cases hmem : r.id ∈ liveRecordIds L Ch
          · have hm : r ∈ H.filter (fun r' => @decide (r'.id ∈ liveRecordIds L Ch) (Classical.propDecidable _)) :=
              List.mem_filter.mpr ⟨hr, by simp [hmem]⟩
            simp [hmem, hm]
          · have hm : r ∉ H.filter (fun r' => @decide (r'.id ∈ liveRecordIds L Ch) (Classical.propDecidable _)) := by
              intro h; have := (List.mem_filter.mp h).2; simp [hmem] at this
            simp [hmem, hm]
      rw [hR_eq_filt]
      dsimp only [D]
      clear hR_eq_filt
      generalize H = S
      induction S with
      | nil => simp [totalRankGain]
      | cons r rs ih =>
        simp only [List.filter_cons, totalRankGain, List.map_cons, List.sum_cons] at ih ⊢
        by_cases hmem : r ∈ R
        · simp only [hmem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons] at ih ⊢; linarith
        · simp only [hmem, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons] at ih ⊢; linarith
    have hGD_le_WD : recordGainSum D ≤ totalRankGain M D := by
      have haux : ∀ S : List (SavedRecord E (Fin n)),
          (∀ r ∈ S, 1 ≤ M.rank r.block ∧ 0 < r.gain) →
          recordGainSum S ≤ totalRankGain M S := by
        intro S
        induction S with
        | nil => intro _; simp [recordGainSum, totalRankGain]
        | cons r rs ih =>
          intro hS
          have hr1 := hS r List.mem_cons_self
          have hrk : (1 : ℝ) ≤ (M.rank r.block : ℝ) := by exact_mod_cast hr1.1
          have hih := ih (fun r' hr' => hS r' (List.mem_cons_of_mem r hr'))
          simp only [recordGainSum, totalRankGain, List.map_cons, List.sum_cons] at hih ⊢
          nlinarith [hr1.2]
      refine haux D (fun r hr => ?_)
      have hrH : r ∈ H := (List.mem_filter.mp hr).1
      obtain ⟨U, V, hsp⟩ := List.append_of_mem hrH
      obtain ⟨H₀, hstep, _⟩ := isRetainedFromValid_of_sublist M hH (List.Sublist.refl H) U r V hsp
      exact ⟨by rw [(hH_info r hrH).1]; exact (hrank r.id).1, hstep.2.2.1⟩
    have hWR_le_kGR : totalRankGain M R ≤ (k : ℝ) * recordGainSum R := by
      have haux : ∀ S : List (SavedRecord E (Fin n)),
          (∀ r ∈ S, M.rank r.block ≤ k ∧ 0 < r.gain) →
          totalRankGain M S ≤ (k : ℝ) * recordGainSum S := by
        intro S
        induction S with
        | nil => intro _; simp [recordGainSum, totalRankGain]
        | cons r rs ih =>
          intro hS
          have hr1 := hS r List.mem_cons_self
          have hrk : (M.rank r.block : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr1.1
          have hih := ih (fun r' hr' => hS r' (List.mem_cons_of_mem r hr'))
          simp only [recordGainSum, totalRankGain, List.map_cons, List.sum_cons] at hih ⊢
          nlinarith [hr1.2]
      refine haux R (fun r hr => ?_)
      have hrH : r ∈ H := hR_sub.subset hr
      obtain ⟨U, V, hsp⟩ := List.append_of_mem hrH
      obtain ⟨H₀, hstep, _⟩ := isRetainedFromValid_of_sublist M hH (List.Sublist.refl H) U r V hsp
      exact ⟨by rw [(hH_info r hrH).1]; exact (hrank r.id).2, hstep.2.2.1⟩
    have hq_bounds : 0 ≤ q ∧ q < 1 := by
      cases htl : tailLen with
      | none => simp [q, optLossCoeff, htl]
      | some L =>
        have hL := htail L htl
        have hpow_gt : 1 < α ^ L := one_lt_pow₀ hα (by omega)
        simp only [q, optLossCoeff, htl]
        exact ⟨inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one hpow_gt)), inv_lt_one_of_one_lt₀ hpow_gt⟩
    have hden_pos : 0 < 1 - q := by linarith
    have hWD_le_WR : totalRankGain M D ≤ (q / (1 - q)) * totalRankGain M R := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      nlinarith
    have hG_le_CGR : recordGainSum H ≤ C * recordGainSum R := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hq_frac_nn : 0 ≤ q / (1 - q) := div_nonneg hq_bounds.1 (le_of_lt hden_pos)
      have h1 : recordGainSum D ≤ ((k : ℝ) * q / (1 - q)) * recordGainSum R := by
        calc recordGainSum D ≤ totalRankGain M D := hGD_le_WD
          _ ≤ (q / (1 - q)) * totalRankGain M R := hWD_le_WR
          _ ≤ (q / (1 - q)) * ((k : ℝ) * recordGainSum R) :=
              mul_le_mul_of_nonneg_left hWR_le_kGR hq_frac_nn
          _ = ((k : ℝ) * q / (1 - q)) * recordGainSum R := by ring
      dsimp only [C, optGainFactor]
      linarith
    have hC_nn : 0 ≤ C := by
      dsimp only [C, optGainFactor]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : 0 ≤ (k : ℝ) * q / (1 - q) := div_nonneg (mul_nonneg hk_nn hq_bounds.1) (le_of_lt hden_pos)
      linarith
    calc recordGainSum H ≤ C * recordGainSum R := hG_le_CGR
      _ ≤ C * recordWeightSum T := mul_le_mul_of_nonneg_left hT_gain hC_nn
      _ ≤ C * f Tids := mul_le_mul_of_nonneg_left hfT_ge_w hC_nn
  -- 4. Prove the pathwise competitor bound (6).
  have heq5 : f (Hids ∪ O) ≤ f Hids + α * totalRankGain M H -
      α * ((H.filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _))).map
            (fun r => (M.rank r.block : ℝ) * r.gain)).sum +
      ∑ i ∈ O \ Hids,
        let live_i := optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)
        let S_i := recordIdSet live_i
        let wi := f (insert i S_i) - f S_i
        let ci := flatPrice M (stackPts live_i) (B i)
        if wi > α * ci then wi - α * ci else 0 := by
    -- First bound f(Hids ∪ O) - f Hids ≤ ∑ i ∈ O \ Hids, w_i by diminishing returns!
    have hdim_sum : f (Hids ∪ O) - f Hids ≤
        ∑ i ∈ O \ Hids,
          (f (insert i (recordIdSet (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)))) -
           f (recordIdSet (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)))) := by
      -- Induct on D = O \ Hids!
      have hdecomp : Hids ∪ O = Hids ∪ (O \ Hids) := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hdecomp]
      have hsub_disj : ∀ D : Finset (Fin n), Disjoint Hids D →
          f (Hids ∪ D) - f Hids ≤
            ∑ i ∈ D,
              (f (insert i (recordIdSet (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)))) -
               f (recordIdSet (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)))) := by
        intro D
        induction D using Finset.induction_on with
        | empty => intro _; simp
        | insert i D hi ih =>
          intro hdisj
          have hdisjD := Disjoint.mono_right (Finset.subset_insert i D) hdisj
          have hiH : i ∉ Hids := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self i D)
          have hiHD : i ∉ Hids ∪ D := by simp [hiH, hi]
          have hS_sub_H : recordIdSet (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)) ⊆ Hids := by
            intro x hx
            dsimp only [Hids]
            unfold recordIdSet at hx ⊢
            rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_map] at hx ⊢
            obtain ⟨r', hr', rfl⟩ := hx
            have hls : (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)).Sublist (hist i.castSucc) := by
              cases tailLen with | none => exact List.Sublist.refl _ | some _ => exact List.filter_sublist
            exact ⟨r', (hstep_info i).2.1.subset (hls.subset hr'), rfl⟩
          have hdim := hf.2.2 _ (Hids ∪ D) i
            (Finset.Subset.trans hS_sub_H Finset.subset_union_left) hiHD
          rw [Finset.union_insert, Finset.sum_insert hi]
          linarith [ih hdisjD]
      exact hsub_disj (O \ Hids) Finset.disjoint_sdiff
    -- Bound each i ∈ O \ Hids by α * finalCharge M H (B i) + excess!
    have hnot_H_le : ∀ i ∈ O \ Hids,
        (f (insert i (recordIdSet (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)))) -
         f (recordIdSet (optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)))) ≤
        α * finalCharge M H (B i) +
          (let live_i := optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)
           let S_i := recordIdSet live_i
           let wi := f (insert i S_i) - f S_i
           let ci := flatPrice M (stackPts live_i) (B i)
           if wi > α * ci then wi - α * ci else 0) := by
      intro i _
      dsimp only
      have hc_eq := (hstep_info i).1
      have hc_le_z : flatPrice M (stackPts (hist i.castSucc)) (B i) ≤ finalCharge M H (B i) :=
        flatPrice_le_finalCharge_of_sublist M (hstep_info i).2.1 (B i)
      split_ifs with hpass
      · nlinarith
      · nlinarith
    -- For each i ∈ O ∩ Hids, by Equation (3), (M.rank (B i) : ℝ) * g_i ≤ finalCharge M H (B i)!
    have hin_H_le :
        ((H.filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _))).map
          (fun r => (M.rank r.block : ℝ) * r.gain)).sum ≤
        ∑ i ∈ O ∩ Hids, finalCharge M H (B i) := by
      have hnodup_f : ((H.filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _))).map
          SavedRecord.id).Nodup := (List.filter_sublist.map SavedRecord.id).nodup hH_nodup
      have hset_f : @List.toFinset (Fin n) (instDecidableEqFin n)
          ((H.filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _))).map SavedRecord.id) =
          O ∩ Hids := by
        ext x
        rw [@List.mem_toFinset (Fin n) (instDecidableEqFin n) _ _, Finset.mem_inter,
            List.mem_map]
        unfold Hids recordIdSet
        rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_map]
        constructor
        · rintro ⟨r, hr, rfl⟩
          rw [List.mem_filter] at hr
          exact ⟨by simpa using hr.2, ⟨r, hr.1, rfl⟩⟩
        · rintro ⟨hxO, ⟨r, hrH, rfl⟩⟩
          exact ⟨r, List.mem_filter.mpr ⟨hrH, by simp [hxO]⟩, rfl⟩
      rw [← hset_f, List.sum_toFinset (fun i => finalCharge M H (B i)) hnodup_f, List.map_map]
      -- Compare term by term along H.filter (·.id ∈ O)!
      have hlist_le : ∀ (S : List (SavedRecord E (Fin n))),
          (∀ r ∈ S, r ∈ H) →
          (S.map (fun r => (M.rank r.block : ℝ) * r.gain)).sum ≤
          (S.map (fun r => finalCharge M H (B r.id))).sum := by
        intro S
        induction S with
        | nil => intro _; simp
        | cons r rs ih =>
          intro hS
          have hrH := hS r List.mem_cons_self
          obtain ⟨U, V, hsp⟩ := List.append_of_mem hrH
          obtain ⟨H₀, hstep, _⟩ := isRetainedFromValid_of_sublist M hH (List.Sublist.refl H) U r V hsp
          have h3 := finalCharge_ge_price_add_rank_gain M hstep hrH
          have hpr_nn : 0 ≤ r.price := by
            rw [hstep.1]; exact stepIntegral_nonneg _ _ (fun _ _ _ => Nat.cast_nonneg _)
          have hblk := (hH_info r hrH).1
          rw [hblk] at h3
          simp only [List.map_cons, List.sum_cons]
          have hih := ih (fun r' hr' => hS r' (List.mem_cons_of_mem r hr'))
          rw [hblk]; linarith
      exact hlist_le _ (fun r hr => (List.mem_filter.mp hr).1)
    -- Total charge over packing O is ≤ W!
    have hO_charge_le : ∑ i ∈ O, finalCharge M H (B i) ≤ totalRankGain M H := by
      have hfrac := fractional_charge_le_totalRankGain M
        (M.packing_indicator_isFractionalPacking B hO) hH
      have hsum_ind : ∑ e : Fin n, (if e ∈ O then (1 : ℝ) else 0) * finalCharge M H (B e) =
          ∑ i ∈ O, finalCharge M H (B i) := by
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun e => e ∈ O) = O := by ext e; simp
        rw [hfilt]
      linarith
    have hsplit_O : ∑ i ∈ O \ Hids, finalCharge M H (B i) + ∑ i ∈ O ∩ Hids, finalCharge M H (B i) =
        ∑ i ∈ O, finalCharge M H (B i) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2)), Finset.sdiff_union_inter]
    have hsum1 := Finset.sum_le_sum hnot_H_le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    nlinarith
  exact ⟨hpack_T, hfH_bound, hG_le_CfT, heq5⟩

end SubmodularAlgebra

/-- **Compared Core Theorem (Monotone Submodular Approximation):**
    For any finite-rank matroid `M`, `k ≥ 1`, `α > 1`, optional pruning `tailLen` (`none` for
    unpruned with `q = 0`, `C = 1`; `some L` with `L ≥ 1` for exchange-chain pruning with
    `q = α^(-L)`, `C = 1 + k q / (1 - q)`), normalized (`f ∅ = 0`) monotone nonnegative submodular `f`, stream `B`
    with `1 ≤ ρ(B_i) ≤ k`, and any valid deterministic run `(hist, chains)` (`ω = fun _ => true`),
    the reverse-scan output `T` gives a packing `Tids` satisfying:
    `f O ≤ C * (α * k + α / (α - 1)) * f Tids` for every packing `O`.
    At `α = 1 + 1 / √k`, the factor equals `C * (k + 1 + 2 * √k)`. -/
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
      f O ≤ C * (α * (k : ℝ) + α / (α - 1)) * f Tids := by
  classical
  dsimp only
  set H := hist (Fin.last n)
  set R := optLiveRecords tailLen (chains (Fin.last n)) H
  set Tids := recordIdSet (reverseScan M R)
  set C := optGainFactor k α tailLen
  obtain ⟨hH, _, ⟨_, hH_info⟩, _, _⟩ := submodularPathRun_invariants M hα htail hrun
  -- When ω = fun _ => true, every passing item is admitted, so the excess sum over O \ Hids is 0!
  have hpack_T : IsPacking M B Tids :=
    (submodular_pathwise_core M hf hα htail hrank hrun (O := ∅) (by simp [IsPacking, M.rank_empty])).1
  refine ⟨hpack_T, fun O hO => ?_⟩
  obtain ⟨_, hfH_le, hG_le, heq5⟩ := submodular_pathwise_core M hf hα htail hrank hrun hO
  have hmono_O : f O ≤ f (recordIdSet H ∪ O) := hmono O (recordIdSet H ∪ O) Finset.subset_union_right
  have hexcess_zero : ∑ i ∈ O \ recordIdSet H,
      (let live_i := optLiveRecords tailLen (chains i.castSucc) (hist i.castSucc)
       let S_i := recordIdSet live_i
       let wi := f (insert i S_i) - f S_i
       let ci := flatPrice M (stackPts live_i) (B i)
       if wi > α * ci then wi - α * ci else 0) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hi_not_H : i ∉ recordIdSet H := (Finset.mem_sdiff.mp hi).2
    dsimp only
    split_ifs with hpass
    · exfalso
      obtain ⟨r, hsucc, hid, _⟩ := (hrun.2.2 i).1 ⟨hpass, rfl⟩
      have hr_H : r ∈ H := by
        have hrec : ∀ (j : Fin (n + 1)), i.succ ≤ j → (hist i.succ).Sublist (hist j) := by
          intro j
          induction j using Fin.induction with
          | zero => intro hle; exfalso; exact Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos _) hle)
          | succ m ihm =>
            intro hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · rw [heq]
            · have h1 := ihm (Fin.le_castSucc_iff.mpr hlt)
              rcases Classical.em (f (insert m (recordIdSet (optLiveRecords tailLen (chains m.castSucc) (hist m.castSucc)))) -
                  f (recordIdSet (optLiveRecords tailLen (chains m.castSucc) (hist m.castSucc))) >
                α * flatPrice M (stackPts (optLiveRecords tailLen (chains m.castSucc) (hist m.castSucc))) (B m) ∧
                true = true) with hc | hc
              · obtain ⟨r', hs', _⟩ := (hrun.2.2 m).1 hc
                rw [hs']; exact h1.trans (List.sublist_append_left _ _)
              · rw [((hrun.2.2 m).2 hc).1]; exact h1
        exact (hrec (Fin.last n) (Fin.le_last _)).subset (by rw [hsucc]; simp)
      apply hi_not_H
      unfold recordIdSet
      rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_map]
      exact ⟨r, hr_H, hid⟩
    · rfl
  have hsub_nn : 0 ≤ ((H.filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _))).map
      (fun r => (M.rank r.block : ℝ) * r.gain)).sum := by
    have haux : ∀ S : List (SavedRecord E (Fin n)),
        (∀ r ∈ S, 0 ≤ (M.rank r.block : ℝ) * r.gain) →
        0 ≤ (S.map (fun r => (M.rank r.block : ℝ) * r.gain)).sum := by
      intro S; induction S with
      | nil => intro _; simp
      | cons r rs ih =>
        intro hS; simp only [List.map_cons, List.sum_cons]
        linarith [hS r List.mem_cons_self, ih (fun r' hr' => hS r' (List.mem_cons_of_mem r hr'))]
    refine haux _ (fun r hr => ?_)
    have hrH := (List.mem_filter.mp hr).1
    obtain ⟨U, V, hsp⟩ := List.append_of_mem hrH
    obtain ⟨H₀, hstep, _⟩ := isRetainedFromValid_of_sublist M hH (List.Sublist.refl H) U r V hsp
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hstep.2.2.1)
  have hW_le : totalRankGain M H ≤ (k : ℝ) * recordGainSum H :=
    totalRankGain_le_mul_recordGainSum M hH (fun r hr => by rw [(hH_info r hr).1]; exact (hrank r.id).2)
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcoeff_nn : 0 ≤ α * (k : ℝ) + α / (α - 1) := by positivity
  rw [hexcess_zero, add_zero] at heq5
  have hfO_le_G : f O ≤ (α * (k : ℝ) + α / (α - 1)) * recordGainSum H := by nlinarith
  calc f O ≤ (α * (k : ℝ) + α / (α - 1)) * recordGainSum H := hfO_le_G
    _ ≤ (α * (k : ℝ) + α / (α - 1)) * (C * f Tids) := mul_le_mul_of_nonneg_left hG_le hcoeff_nn
    _ = C * (α * (k : ℝ) + α / (α - 1)) * f Tids := by ring

/-- Exact optimal monotone submodular factor at `α = 1 + 1 / √k`:
    `α * k + α / (α - 1) = k + 1 + 2 * √k`. -/
theorem monotone_submodular_optimal_alpha (k : ℕ) (hk : 1 ≤ k) :
    let α : ℝ := 1 + 1 / Real.sqrt (k : ℝ)
    1 < α ∧
    α * (k : ℝ) + α / (α - 1) = (k : ℝ) + 1 + 2 * Real.sqrt (k : ℝ) ∧
    ∀ α' : ℝ, 1 < α' →
      (k : ℝ) + 1 + 2 * Real.sqrt (k : ℝ) ≤ α' * (k : ℝ) + α' / (α' - 1) := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsq_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hk_pos)
  have hsq_p : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
  have hα_gt : 1 < 1 + 1 / Real.sqrt (k : ℝ) := by
    have : 0 < 1 / Real.sqrt (k : ℝ) := by positivity
    linarith
  refine ⟨hα_gt, ?_, ?_⟩
  · have hα1 : (1 + 1 / Real.sqrt (k : ℝ)) - 1 = 1 / Real.sqrt (k : ℝ) := by ring
    rw [hα1]
    have hne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsq_pos
    field_simp [hne]
    nlinarith [hsq_sq]
  · intro α' hα'
    have hs_pos : 0 < α' - 1 := by linarith
    have hsq_nn : 0 ≤ (Real.sqrt (k : ℝ) * (α' - 1) - 1) ^ 2 := sq_nonneg _
    have hdiff : (α' * (k : ℝ) + α' / (α' - 1)) - ((k : ℝ) + 1 + 2 * Real.sqrt (k : ℝ)) =
        (Real.sqrt (k : ℝ) * (α' - 1) - 1) ^ 2 / (α' - 1) := by
      have hne_s : α' - 1 ≠ 0 := ne_of_gt hs_pos
      field_simp [hne_s]
      ring_nf
      rw [hsq_p]
      ring
    have hquot_nn : 0 ≤ (Real.sqrt (k : ℝ) * (α' - 1) - 1) ^ 2 / (α' - 1) :=
      div_nonneg hsq_nn (le_of_lt hs_pos)
    linarith

/-- **Compared Core Theorem (General Nonnegative Submodular Randomized Approximation):**
    For any finite-rank matroid `M`, `k ≥ 1`, `α > 1`, `p = 1 / (1 + α * k)`, optional pruning
    `tailLen` (`none`, or `some L` with `L ≥ 1`), normalized (`f ∅ = 0`) nonnegative submodular `f`, fixed stream `B` with
    `1 ≤ ρ(B_i) ≤ k`, and any causal randomized run `(hist, chains)`:
    1. Every realization produces a valid packing `Tids ω`,
    2. For every packing `O : Finset (Fin n)`:
       `f O ≤ (C / (1 - p)) * (α * k + α / (α - 1)) * 𝔼[f (Tids ω)]`.
    At `α = 1 + √(k + 1) / k`, the factor equals `C * (k + 2 + 2 * √(k + 1))`. -/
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
      f O ≤ (C / (1 - p)) * (α * (k : ℝ) + α / (α - 1)) * coinExpect p (fun ω => f (Tids ω)) := by
  classical
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  set p : ℝ := 1 / (1 + α * (k : ℝ))
  set C : ℝ := optGainFactor k α tailLen
  set Hids : (Fin n → Bool) → Finset (Fin n) := fun ω => recordIdSet (hist ω (Fin.last n))
  set Tids : (Fin n → Bool) → Finset (Fin n) := fun ω =>
    recordIdSet (reverseScan M (optLiveRecords tailLen (chains ω (Fin.last n)) (hist ω (Fin.last n))))
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_lt1 : p < 1 := by
    dsimp only [p]; rw [div_lt_one (by positivity)]; nlinarith
  have hp0 : 0 ≤ p := le_of_lt hp_pos
  have hp1 : p ≤ 1 := le_of_lt hp_lt1
  have h1mp_pos : 0 < 1 - p := by linarith
  have hpack_all : ∀ ω, IsPacking M B (Tids ω) := fun ω =>
    (submodular_pathwise_core M hf hα htail hrank (hrun.1 ω) (O := ∅)
      (by simp [IsPacking, M.rank_empty])).1
  refine ⟨hpack_all, fun O hO => ?_⟩
  -- Helper: i ∈ Hids ω implies ω i = true (for EVERY ω and i)!
  have hmem_H_imp_coin : ∀ (ω : Fin n → Bool) (i : Fin n), i ∈ Hids ω → ω i = true := by
    intro ω i hi
    unfold Hids recordIdSet at hi
    rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_map] at hi
    obtain ⟨r, hrH, hrid⟩ := hi
    -- Show by induction on k that if r' ∈ hist ω k and r'.id = i, then ω i = true!
    have haux : ∀ (m : Fin (n + 1)), ∀ r' ∈ hist ω m, r'.id = i → ω i = true := by
      intro m
      induction m using Fin.induction with
      | zero => rw [(hrun.1 ω).1]; simp
      | succ j ih =>
        intro r' hr' hEq
        by_cases hcond :
            f (insert j (recordIdSet (optLiveRecords tailLen (chains ω j.castSucc) (hist ω j.castSucc)))) -
              f (recordIdSet (optLiveRecords tailLen (chains ω j.castSucc) (hist ω j.castSucc))) >
            α * flatPrice M (stackPts (optLiveRecords tailLen (chains ω j.castSucc) (hist ω j.castSucc))) (B j) ∧
            ω j = true
        · obtain ⟨r0, hsucc, hid0, _⟩ := ((hrun.1 ω).2.2 j).1 hcond
          rw [hsucc, List.mem_append, List.mem_singleton] at hr'
          rcases hr' with hprev | rfl
          · exact ih r' hprev hEq
          · rw [← hEq, hid0]; exact hcond.2
        · rw [(((hrun.1 ω).2.2 j).2 hcond).1] at hr'
          exact ih r' hr' hEq
    exact haux (Fin.last n) r hrH hrid
  -- Step 1: Non-independent lower bound (1 - p) * f O ≤ 𝔼[f (Hids ω ∪ O)]!
  have hlower : (1 - p) * f O ≤ coinExpect p (fun ω => f (Hids ω ∪ O)) := by
    refine submodular_expect_union_ge hf hp0 hp1 O Hids (fun i _ => ?_)
    have hle : coinExpect p (fun ω => if i ∈ Hids ω then (1 : ℝ) else 0) ≤
        coinExpect p (fun ω => if ω i = true then (1 : ℝ) else 0) :=
      coinExpect_mono hp0 hp1 (fun ω => by
        by_cases h1 : i ∈ Hids ω
        · simp [h1, hmem_H_imp_coin ω i h1]
        · split_ifs <;> linarith)
    rwa [coinExpect_coord_true p i] at hle
  -- Step 2: Upper bound 𝔼[f (Hids ω ∪ O)] ≤ (α * k + α / (α - 1)) * 𝔼[G ω]!
  -- Express per-item prospective excess and admitted gain at step i!
  let pass_i : Fin n → (Fin n → Bool) → Prop := fun i ω =>
    let live := optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc)
    let S := recordIdSet live
    f (insert i S) - f S > α * flatPrice M (stackPts live) (B i)
  let excess_i : Fin n → (Fin n → Bool) → ℝ := fun i ω =>
    let live := optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc)
    let S := recordIdSet live
    let wi := f (insert i S) - f S
    let ci := flatPrice M (stackPts live) (B i)
    if wi > α * ci then wi - α * ci else 0
  let prospGain_i : Fin n → (Fin n → Bool) → ℝ := fun i ω =>
    let live := optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc)
    let S := recordIdSet live
    let wi := f (insert i S) - f S
    let ci := flatPrice M (stackPts live) (B i)
    if wi > α * ci then wi - ci else 0
  -- Because the run is causal, prospGain_i i is independent of coordinate i!
  have hprosp_indep : ∀ (i : Fin n) (ω : Fin n → Bool),
      prospGain_i i (flipCoin ω i false) = prospGain_i i (flipCoin ω i true) := by
    intro i ω
    have hagree : ∀ j : Fin n, j.val < i.val → flipCoin ω i false j = flipCoin ω i true j := by
      intro j hj
      have hne : j ≠ i := fun h => by subst h; omega
      simp [flipCoin, hne]
    obtain ⟨hH_eq, hCh_eq⟩ := hrun.2 i (flipCoin ω i false) (flipCoin ω i true) hagree
    dsimp only [prospGain_i]
    rw [hH_eq, hCh_eq]
  -- Conditional expectation bound on excess term for each i ∈ O!
  have hexcess_exp_le : ∀ i : Fin n,
      coinExpect p (fun ω => if i ∈ O \ Hids ω then excess_i i ω else 0) ≤
      (α * (k : ℝ)) * coinExpect p (fun ω => if ω i = true then prospGain_i i ω else 0) := by
    intro i
    -- Pointwise: (if i ∈ O \ Hids ω then excess_i i ω else 0) ≤ (if ω i = false then prospGain_i i ω else 0)!
    have hpt : ∀ ω : Fin n → Bool,
        (if i ∈ O \ Hids ω then excess_i i ω else 0) ≤
        (if ω i = false then prospGain_i i ω else 0) := by
      intro ω
      by_cases hi : i ∈ O \ Hids ω
      · simp only [hi, ↓reduceIte]
        have hi_not_H : i ∉ Hids ω := (Finset.mem_sdiff.mp hi).2
        by_cases hpass : pass_i i ω
        · -- If pass_i i ω holds and i ∉ Hids ω, then ω i MUST be false!
          have hfalse : ω i = false := by
            cases hω : ω i with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨r, hsucc, hid, _⟩ := ((hrun.1 ω).2.2 i).1 ⟨hpass, hω⟩
              have hr_H : r ∈ hist ω (Fin.last n) := by
                have hrec : ∀ (j : Fin (n + 1)), i.succ ≤ j → (hist ω i.succ).Sublist (hist ω j) := by
                  intro j; induction j using Fin.induction with
                  | zero => intro hle; exfalso; exact Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos _) hle)
                  | succ m ihm =>
                    intro hle
                    rcases eq_or_lt_of_le hle with heq | hlt
                    · rw [heq]
                    · have h1 := ihm (Fin.le_castSucc_iff.mpr hlt)
                      rcases Classical.em (pass_i m ω ∧ ω m = true) with hc | hc
                      · obtain ⟨r', hs', _⟩ := ((hrun.1 ω).2.2 m).1 hc
                        rw [hs']; exact h1.trans (List.sublist_append_left _ _)
                      · rw [(((hrun.1 ω).2.2 m).2 hc).1]; exact h1
                exact (hrec (Fin.last n) (Fin.le_last _)).subset (by rw [hsucc]; simp)
              apply hi_not_H
              unfold Hids recordIdSet
              rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_map]
              exact ⟨r, hr_H, hid⟩
          simp only [hfalse, ↓reduceIte, excess_i, prospGain_i]
          have hpass' : f (insert i (recordIdSet (optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc)))) -
              f (recordIdSet (optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc))) >
              α * flatPrice M (stackPts (optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc))) (B i) := hpass
          simp only [hpass', ↓reduceIte]
          have hc_nn : 0 ≤ flatPrice M (stackPts (optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc))) (B i) :=
            stepIntegral_nonneg _ _ (fun _ _ _ => Nat.cast_nonneg _)
          nlinarith
        · -- If ¬ pass_i i ω, excess_i i ω = 0 ≤ right-hand side (which is ≥ 0)!
          have hex0 : excess_i i ω = 0 := by
            dsimp only [excess_i, pass_i] at hpass ⊢; simp [hpass]
          rw [hex0]
          split_ifs
          · dsimp only [prospGain_i]; split_ifs with hp
            · have hc_nn : 0 ≤ flatPrice M (stackPts (optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc))) (B i) :=
                stepIntegral_nonneg _ _ (fun _ _ _ => Nat.cast_nonneg _)
              nlinarith
            · exact le_refl 0
          · exact le_refl 0
      · simp only [hi, ↓reduceIte]
        split_ifs
        · dsimp only [prospGain_i]; split_ifs with hp
          · have hc_nn : 0 ≤ flatPrice M (stackPts (optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc))) (B i) :=
              stepIntegral_nonneg _ _ (fun _ _ _ => Nat.cast_nonneg _)
            nlinarith
          · exact le_refl 0
        · exact le_refl 0
    have h1 := coinExpect_mono hp0 hp1 hpt
    have hrat := coinExpect_coord_ratio p i (prospGain_i i) (hprosp_indep i)
    -- Note (1 - p) / p = α * k!
    have hratio_eq : 1 - p = p * (α * (k : ℝ)) := by
      dsimp only [p]; field_simp; ring
    rw [hratio_eq] at hrat
    have h2 : coinExpect p (fun ω => if ω i = false then prospGain_i i ω else 0) =
        α * (k : ℝ) * coinExpect p (fun ω => if ω i = true then prospGain_i i ω else 0) := by
      nlinarith
    linarith
  -- Relate (if ω i = true then prospGain_i i ω else 0) to the admitted gain of i in hist ω!
  have hgain_in_O : ∀ (ω : Fin n → Bool),
      totalRankGain M (hist ω (Fin.last n)) -
        ((hist ω (Fin.last n)).filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _)) |>.map
          (fun r => (M.rank r.block : ℝ) * r.gain)).sum +
        (k : ℝ) * ∑ i ∈ O, (if ω i = true then prospGain_i i ω else 0) ≤
      (k : ℝ) * recordGainSum (hist ω (Fin.last n)) := by
    intro ω
    set H := hist ω (Fin.last n)
    obtain ⟨hH, _, ⟨hH_nodup, hH_info⟩, _, _⟩ := submodularPathRun_invariants M hα htail (hrun.1 ω)
    -- First show ∑ i ∈ O, (if ω i = true then prospGain_i i ω else 0) = ((H.filter (·.id ∈ O)).map gain).sum!
    have hsum_O_eq :
        ∑ i ∈ O, (if ω i = true then prospGain_i i ω else 0) =
        ((H.filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _))).map SavedRecord.gain).sum := by
      -- For every i ∈ O, (if ω i = true then prospGain_i i ω else 0) equals r.gain if ∃ r ∈ H, r.id = i, else 0!
      have hterm_eq : ∀ i : Fin n,
          (if ω i = true then prospGain_i i ω else 0) =
          ((H.filter (fun r => decide (r.id = i))).map SavedRecord.gain).sum := by
        intro i
        by_cases hcond : pass_i i ω ∧ ω i = true
        · obtain ⟨r, hsucc, hid, hblk, hwt, hval, _⟩ := ((hrun.1 ω).2.2 i).1 hcond
          have hr_H : r ∈ H := by
            have hrec : ∀ (j : Fin (n + 1)), i.succ ≤ j → (hist ω i.succ).Sublist (hist ω j) := by
              intro j; induction j using Fin.induction with
              | zero => intro hle; exfalso; exact Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos _) hle)
              | succ m ihm =>
                intro hle
                rcases eq_or_lt_of_le hle with heq | hlt
                · rw [heq]
                · have h1 := ihm (Fin.le_castSucc_iff.mpr hlt)
                  rcases Classical.em (pass_i m ω ∧ ω m = true) with hc | hc
                  · obtain ⟨r', hs', _⟩ := ((hrun.1 ω).2.2 m).1 hc
                    rw [hs']; exact h1.trans (List.sublist_append_left _ _)
                  · rw [(((hrun.1 ω).2.2 m).2 hc).1]; exact h1
            exact (hrec (Fin.last n) (Fin.le_last _)).subset (by rw [hsucc]; simp)
          have hfilt_eq : H.filter (fun r' => decide (r'.id = i)) = [r] := by
            have hsub : (H.filter (fun r' => decide (r'.id = i))).Sublist H := List.filter_sublist
            have hnodup_f : ((H.filter (fun r' => decide (r'.id = i))).map SavedRecord.id).Nodup :=
              (hsub.map SavedRecord.id).nodup hH_nodup
            have hr_in : r ∈ H.filter (fun r' => decide (r'.id = i)) :=
              List.mem_filter.mpr ⟨hr_H, by simp [hid]⟩
            cases hf_l : H.filter (fun r' => decide (r'.id = i)) with
            | nil => rw [hf_l] at hr_in; simp at hr_in
            | cons a as =>
              rw [hf_l] at hr_in hnodup_f
              have ha_id : a.id = i := by
                have hm : a ∈ H.filter (fun r' => decide (r'.id = i)) := by rw [hf_l]; simp
                simpa using (List.mem_filter.mp hm).2
              have has_nil : as = [] := by
                cases as with
                | nil => rfl
                | cons b bs =>
                  exfalso
                  have hb_id : b.id = i := by
                    have hm : b ∈ H.filter (fun r' => decide (r'.id = i)) := by rw [hf_l]; simp
                    simpa using (List.mem_filter.mp hm).2
                  rw [List.map_cons, List.map_cons, List.nodup_cons] at hnodup_f
                  exact hnodup_f.1 (by simp [ha_id, hb_id])
              subst has_nil
              simp only [List.mem_singleton] at hr_in
              rw [hr_in]
          rw [hfilt_eq]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hcond.2, ↓reduceIte, prospGain_i]
          have hp' : f (insert i (recordIdSet (optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc)))) -
              f (recordIdSet (optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc))) >
              α * flatPrice M (stackPts (optLiveRecords tailLen (chains ω i.castSucc) (hist ω i.castSucc))) (B i) := hcond.1
          simp only [hp', ↓reduceIte]
          rw [hval.2.1, hwt, hval.1, hblk]
        · have hfilt_nil : H.filter (fun r' => decide (r'.id = i)) = [] := by
            refine List.filter_eq_nil_iff.mpr (fun r' hr' => ?_)
            simp only [decide_eq_true_eq]
            have hno : ∀ (m : Fin (n + 1)), ∀ r'' ∈ hist ω m, r''.id ≠ i := by
              intro m; induction m using Fin.induction with
              | zero => rw [(hrun.1 ω).1]; simp
              | succ j ih =>
                intro r'' hr''
                by_cases hji : j = i
                · rw [← hji] at hcond
                  rw [(((hrun.1 ω).2.2 j).2 hcond).1] at hr''
                  exact ih r'' hr''
                · rcases Classical.em (pass_i j ω ∧ ω j = true) with hc | hc
                  · obtain ⟨r0, hs, hid0, _⟩ := ((hrun.1 ω).2.2 j).1 hc
                    rw [hs, List.mem_append, List.mem_singleton] at hr''
                    rcases hr'' with hp | rfl
                    · exact ih r'' hp
                    · rw [hid0]; exact hji
                  · rw [(((hrun.1 ω).2.2 j).2 hc).1] at hr''; exact ih r'' hr''
            exact hno (Fin.last n) r' hr'
          rw [hfilt_nil]
          simp only [List.map_nil, List.sum_nil]
          by_cases hω : ω i = true
          · have hnot_p : ¬ pass_i i ω := fun hp => hcond ⟨hp, hω⟩
            simp only [hω, ↓reduceIte, prospGain_i]
            dsimp only [pass_i] at hnot_p
            simp [hnot_p]
          · simp [hω]
      simp_rw [hterm_eq]
      -- Swap sum over i ∈ O with list H!
      have hswap : ∀ (S : List (SavedRecord E (Fin n))),
          ∑ i ∈ O, ((S.filter (fun r => decide (r.id = i))).map SavedRecord.gain).sum =
          ((S.filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _))).map SavedRecord.gain).sum := by
        intro S
        induction S with
        | nil => simp
        | cons r rs ih =>
          simp only [List.filter_cons]
          have h1 : ∑ i ∈ O, (((if decide (r.id = i) then r :: rs.filter (fun r' => decide (r'.id = i))
              else rs.filter (fun r' => decide (r'.id = i))).map SavedRecord.gain).sum) =
              (if r.id ∈ O then r.gain else 0) +
              ∑ i ∈ O, ((rs.filter (fun r' => decide (r'.id = i))).map SavedRecord.gain).sum := by
            have hpt_s : ∀ i ∈ O,
                ((if decide (r.id = i) then r :: rs.filter (fun r' => decide (r'.id = i))
                  else rs.filter (fun r' => decide (r'.id = i))).map SavedRecord.gain).sum =
                (if r.id = i then r.gain else 0) +
                ((rs.filter (fun r' => decide (r'.id = i))).map SavedRecord.gain).sum := by
              intro i _
              by_cases heq : r.id = i <;> simp [heq]
            rw [Finset.sum_congr rfl hpt_s, Finset.sum_add_distrib]
            congr 1
            by_cases hrO : r.id ∈ O
            · simp only [hrO, ↓reduceIte]
              rw [Finset.sum_eq_single r.id (fun b _ hne => by simp [hne.symm]) (fun h => (h hrO).elim)]
              simp
            · simp only [hrO, ↓reduceIte]
              refine Finset.sum_eq_zero (fun b hb => ?_)
              have hne : r.id ≠ b := fun h => hrO (h ▸ hb)
              simp [hne]
          rw [h1, ih]
          by_cases hrO : r.id ∈ O <;> simp [hrO]
      exact hswap H
    rw [hsum_O_eq]
    -- Now compare record-by-record along H:
    -- For r ∈ H with r.id ∈ O: rank * g - rank * g + k * g = k * g!
    -- For r ∈ H with r.id ∉ O: rank * g ≤ k * g (since rank ≤ k and g > 0)!
    have hrec_le : ∀ (S : List (SavedRecord E (Fin n))),
        (∀ r ∈ S, M.rank r.block ≤ k ∧ 0 < r.gain) →
        totalRankGain M S -
          ((S.filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _))).map
            (fun r => (M.rank r.block : ℝ) * r.gain)).sum +
          (k : ℝ) * ((S.filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _))).map
            SavedRecord.gain).sum ≤
        (k : ℝ) * recordGainSum S := by
      intro S
      induction S with
      | nil => intro _; simp [totalRankGain, recordGainSum]
      | cons r rs ih =>
        intro hS
        have hr1 := hS r List.mem_cons_self
        have hrk : (M.rank r.block : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr1.1
        have hih := ih (fun r' hr' => hS r' (List.mem_cons_of_mem r hr'))
        simp only [totalRankGain, recordGainSum, List.filter_cons, List.map_cons, List.sum_cons] at hih ⊢
        by_cases hrO : r.id ∈ O
        · simp only [hrO, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
          linarith
        · simp only [hrO, decide_false, Bool.false_eq_true, ↓reduceIte]
          nlinarith [hr1.2]
    refine hrec_le H (fun r hr => ?_)
    obtain ⟨U, V, hsp⟩ := List.append_of_mem hr
    obtain ⟨H₀, hstep, _⟩ := isRetainedFromValid_of_sublist M hH (List.Sublist.refl H) U r V hsp
    exact ⟨by rw [(hH_info r hr).1]; exact (hrank r.id).2, hstep.2.2.1⟩
  -- Take expectations in the pathwise competitor bound (6).
  have hpath5 : ∀ ω : Fin n → Bool,
      f (Hids ω ∪ O) ≤
      (α / (α - 1)) * recordGainSum (hist ω (Fin.last n)) +
      α * (totalRankGain M (hist ω (Fin.last n)) -
        ((hist ω (Fin.last n)).filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _)) |>.map
          (fun r => (M.rank r.block : ℝ) * r.gain)).sum) +
      ∑ i ∈ O, (if i ∈ O \ Hids ω then excess_i i ω else 0) := by
    intro ω
    obtain ⟨_, hfH_le, _, heq5⟩ := submodular_pathwise_core M hf hα htail hrank (hrun.1 ω) hO
    have hsum_O : ∑ i ∈ O, (if i ∈ O \ Hids ω then excess_i i ω else 0) =
        ∑ i ∈ O \ Hids ω, excess_i i ω := by
      rw [← Finset.sum_filter]
      have hfilt : O.filter (fun i => i ∈ O \ Hids ω) = O \ Hids ω := by
        ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hfilt]
    rw [hsum_O]
    dsimp only [excess_i]
    linarith
  have hexp5 := coinExpect_mono hp0 hp1 hpath5
  rw [coinExpect_add, coinExpect_add, coinExpect_mul_left, coinExpect_mul_left, coinExpect_sum] at hexp5
  have hexcess_sum_le :
      ∑ i ∈ O, coinExpect p (fun ω => if i ∈ O \ Hids ω then excess_i i ω else 0) ≤
      α * (k : ℝ) * coinExpect p (fun ω => ∑ i ∈ O, (if ω i = true then prospGain_i i ω else 0)) := by
    calc ∑ i ∈ O, coinExpect p (fun ω => if i ∈ O \ Hids ω then excess_i i ω else 0)
        ≤ ∑ i ∈ O, (α * (k : ℝ)) * coinExpect p (fun ω => if ω i = true then prospGain_i i ω else 0) :=
          Finset.sum_le_sum (fun i _ => hexcess_exp_le i)
      _ = α * (k : ℝ) * ∑ i ∈ O, coinExpect p (fun ω => if ω i = true then prospGain_i i ω else 0) := by
          rw [Finset.mul_sum]
      _ = α * (k : ℝ) * coinExpect p (fun ω => ∑ i ∈ O, (if ω i = true then prospGain_i i ω else 0)) := by
          rw [coinExpect_sum]
  have hgain_exp := coinExpect_mono hp0 hp1 hgain_in_O
  rw [coinExpect_add, coinExpect_mul_left, coinExpect_mul_left] at hgain_exp
  have hEG_le : coinExpect p (fun ω => recordGainSum (hist ω (Fin.last n))) ≤
      C * coinExpect p (fun ω => f (Tids ω)) := by
    rw [← coinExpect_mul_left]
    exact coinExpect_mono hp0 hp1 (fun ω =>
      (submodular_pathwise_core M hf hα htail hrank (hrun.1 ω) hO).2.2.1)
  have hcoeff_nn : 0 ≤ α * (k : ℝ) + α / (α - 1) := by positivity
  have hcombined : (1 - p) * f O ≤ (α * (k : ℝ) + α / (α - 1)) * (C * coinExpect p (fun ω => f (Tids ω))) := by
    have hstep1 : coinExpect p (fun ω => f (Hids ω ∪ O)) ≤
        (α * (k : ℝ) + α / (α - 1)) * coinExpect p (fun ω => recordGainSum (hist ω (Fin.last n))) := by
      have hα_times : α * (coinExpect p (fun ω => totalRankGain M (hist ω (Fin.last n)) -
          ((hist ω (Fin.last n)).filter (fun r => @decide (r.id ∈ O) (Classical.propDecidable _)) |>.map
            (fun r => (M.rank r.block : ℝ) * r.gain)).sum) +
          (k : ℝ) * coinExpect p (fun ω => ∑ i ∈ O, (if ω i = true then prospGain_i i ω else 0))) ≤
          α * ((k : ℝ) * coinExpect p (fun ω => recordGainSum (hist ω (Fin.last n)))) :=
        mul_le_mul_of_nonneg_left hgain_exp (le_of_lt hα_pos)
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hEG_le hcoeff_nn
    linarith
  have hdiv := (le_div_iff₀ h1mp_pos).mpr (by linarith : f O * (1 - p) ≤
    C * (α * (k : ℝ) + α / (α - 1)) * coinExpect p (fun ω => f (Tids ω)))
  have hrew : C * (α * (k : ℝ) + α / (α - 1)) * coinExpect p (fun ω => f (Tids ω)) / (1 - p) =
      C / (1 - p) * (α * (k : ℝ) + α / (α - 1)) * coinExpect p (fun ω => f (Tids ω)) := by ring
  linarith

/-- Exact optimal general submodular factor at `α = 1 + √(k + 1) / k` and `p = 1 / (1 + α * k)`:
    `(1 / (1 - p)) * (α * k + α / (α - 1)) = k + 2 + 2 * √(k + 1)`. -/
theorem general_submodular_optimal_alpha (k : ℕ) (hk : 1 ≤ k) :
    let α : ℝ := 1 + Real.sqrt ((k : ℝ) + 1) / (k : ℝ)
    let p : ℝ := 1 / (1 + α * (k : ℝ))
    1 < α ∧
    (1 / (1 - p)) * (α * (k : ℝ) + α / (α - 1)) = (k : ℝ) + 2 + 2 * Real.sqrt ((k : ℝ) + 1) ∧
    ∀ α' : ℝ, 1 < α' →
      let p' : ℝ := 1 / (1 + α' * (k : ℝ))
      (k : ℝ) + 2 + 2 * Real.sqrt ((k : ℝ) + 1) ≤
        (1 / (1 - p')) * (α' * (k : ℝ) + α' / (α' - 1)) := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsq_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
  have hsq_sq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
    Real.mul_self_sqrt (le_of_lt hk1_pos)
  set α : ℝ := 1 + Real.sqrt ((k : ℝ) + 1) / (k : ℝ)
  have hα : 1 < α := by
    dsimp only [α]
    have : 0 < Real.sqrt ((k : ℝ) + 1) / (k : ℝ) := by positivity
    linarith
  have hne_k : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  refine ⟨hα, ?_, ?_⟩
  · have hα_pos : 0 < α := by linarith
    have hα1 : α - 1 = Real.sqrt ((k : ℝ) + 1) / (k : ℝ) := by dsimp only [α]; ring
    have hαk : α * (k : ℝ) = (k : ℝ) + Real.sqrt ((k : ℝ) + 1) := by
      dsimp only [α]; field_simp [hne_k]
    have h1p : 1 - 1 / (1 + α * (k : ℝ)) = (α * (k : ℝ)) / (1 + α * (k : ℝ)) := by
      have hne : 1 + α * (k : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [h1p, hα1]
    have hne_sq : Real.sqrt ((k : ℝ) + 1) ≠ 0 := ne_of_gt hsq_pos
    have hne_αk : α * (k : ℝ) ≠ 0 := by positivity
    have hne_1αk : 1 + α * (k : ℝ) ≠ 0 := by positivity
    field_simp [hne_k, hne_sq, hne_αk, hne_1αk]
    nlinarith [hsq_sq, hαk]
  · intro α' hα'
    have hs_pos : 0 < α' - 1 := by linarith
    have hα'_pos : 0 < α' := by linarith
    have h1p' : 1 - 1 / (1 + α' * (k : ℝ)) = (α' * (k : ℝ)) / (1 + α' * (k : ℝ)) := by
      have hne : 1 + α' * (k : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [h1p']
    have hsq_nn : 0 ≤ ((k : ℝ) * (α' - 1) - Real.sqrt ((k : ℝ) + 1)) ^ 2 := sq_nonneg _
    have hks_pos : 0 < (k : ℝ) * (α' - 1) := mul_pos hk_pos hs_pos
    have hdiff : (1 / (α' * (k : ℝ) / (1 + α' * (k : ℝ)))) * (α' * (k : ℝ) + α' / (α' - 1)) -
        ((k : ℝ) + 2 + 2 * Real.sqrt ((k : ℝ) + 1)) =
        ((k : ℝ) * (α' - 1) - Real.sqrt ((k : ℝ) + 1)) ^ 2 / ((k : ℝ) * (α' - 1)) := by
      have hne_s : α' - 1 ≠ 0 := ne_of_gt hs_pos
      have hne_α' : α' ≠ 0 := ne_of_gt hα'_pos
      have hne_1α'k : 1 + α' * (k : ℝ) ≠ 0 := by positivity
      field_simp [hne_k, hne_s, hne_α', hne_1α'k]
      ring_nf
      rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + (k : ℝ))]
      ring
    have hquot_nn : 0 ≤ ((k : ℝ) * (α' - 1) - Real.sqrt ((k : ℝ) + 1)) ^ 2 / ((k : ℝ) * (α' - 1)) :=
      div_nonneg hsq_nn (le_of_lt hks_pos)
    linarith

end ModularFlatPacking
