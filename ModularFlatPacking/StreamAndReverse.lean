/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ModularFlatPacking.Defs
public import ModularFlatPacking.StepIntegral
public import ModularFlatPacking.LocalCriterion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Rank Carried by the Stream and All-or-Nothing Reverse Scan (Theorem 2 & Conjecture 23)

Formalizes Sections 2 and 3 of the proof:
- Saved block records `SavedRecord`, valid admission steps `IsValidAdmissionStep` (requiring only
  local modularity on admitted blocks), and valid histories `IsValidHistory`.
- **Equation `(2)` (`rank_integral_eq_totalRankGain`):**
  `∫_0^∞ ρ(K_t) dt = ∑_{e ∈ H} d_e g_e = W`.
- **Equation `(3)` (`finalCharge_ge_price_add_rank_gain`):**
  `z_e ≥ c_e` for every arrival and `z_e ≥ c_e + d_e g_e` for every admission.
- **Fractional upper bounds** for a fractional packing `x`:
  `∑_e x_e z_e ≤ W` for every valid history (`fractional_charge_le_totalRankGain`), and
  `∑_e w_e x_e ≤ α W` for `α ≥ 1`, `1 ≤ ρ(B_i)` for every arrival and every valid unpruned run
  (`fractional_sum_le_alpha_totalRankGain`).
- **All-or-nothing reverse scan (`reverseScan`)**. For any subsequence `R` of a valid history `H`,
  Theorem 1 (`reverseScan_guarantees`) gives a packing `T` drawn from `R` with
  `w(T) ≥ ∑_{r ∈ R} r.gain`. The proof uses Equation `(4)` (`potentialJ_take_sub_eq_sum_labels`).
- **Existence of valid runs (`exists_unprunedRun`):**
  constructs a deterministic valid unpruned run for `α ≥ 1` when every arriving flat is globally modular.
- **Compared Theorem 2 (`unpruned_fractional_approximation`)**
  For `α ≥ 1` and `1 ≤ ρ(B_i) ≤ k`, every valid unpruned run gives `P ≤ α k w(T)`.
  At `α = 1`, combining this with `exists_unprunedRun` for globally modular flats gives
  the factor-`k` fractional bound (`conjecture23_fractional_bound`). The identification
  with the `k`-component generalization of the Garg, Jordan & Svensson Algorithm 2 stack
  on loop-free `k`-matroid intersection streams is established in `ScopeAndSharpness.lean` by
  `gjsAlg2_stack_equivalence_and_conjecture23`.
-/

@[expose] public section

namespace ModularFlatPacking

open Finset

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

/-- Labeled point occurrences stored in a single saved record. -/
def recordPts {E ι : Type*} (r : SavedRecord E ι) : List (E × ℝ) :=
  r.basis.zip r.labels

/-- Concatenated labeled point occurrences of a list of saved records. -/
def stackPts {E ι : Type*} (H : List (SavedRecord E ι)) : List (E × ℝ) :=
  H.flatMap recordPts

/-- Total rank-weighted gain `W = ∑_{r ∈ H} ρ(B_r) * g_r` carried by a history `H`. -/
def totalRankGain {E ι : Type*} (M : FiniteRankMatroid E) (H : List (SavedRecord E ι)) : ℝ :=
  (H.map (fun r => (M.rank r.block : ℝ) * r.gain)).sum

/-- Total sum of weights `w(T)` of a list of saved records. -/
def recordWeightSum {E ι : Type*} (T : List (SavedRecord E ι)) : ℝ :=
  (T.map SavedRecord.weight).sum

/-- Total sum of gains `∑_{r ∈ R} g_r` of a list of saved records. -/
def recordGainSum {E ι : Type*} (R : List (SavedRecord E ι)) : ℝ :=
  (R.map SavedRecord.gain).sum

/-- Final integrated charge `z_e = ∫_0^∞ D(B, K_t) dt` against the full admission history `H`. -/
noncomputable def finalCharge {E ι : Type*} (M : FiniteRankMatroid E)
    (H : List (SavedRecord E ι)) (B : Set E) : ℝ :=
  flatPrice M (stackPts H) B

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

/-- A deterministic unpruned run on a finite stream `(B, w)` of length `n` with threshold `α`:
    `hist i` is the history after the first `i` items, saving item `i` iff `w i > α * c_i`. -/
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

/-- Structural reverse scan taking the unprocessed records in reverse stream order (`revV`),
    already-chosen records `T`, and union `A` of their basis points. -/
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

/-- Potential integral `J(U, A) = ∫_0^∞ [ρ(U_t ∪ A) - ρ(A)] dt` evaluated on breakpoint set `L`. -/
noncomputable def potentialJ {E ι : Type*} (M : FiniteRankMatroid E)
    (L : Finset ℝ) (U : List (SavedRecord E ι)) (A : Set E) : ℝ :=
  stepIntegral L (fun t => (M.rank (levelPts (stackPts U) t ∪ A) : ℝ) - (M.rank A : ℝ))

/-- Marginal potential `m_r(A) = J(U ++ [r], A) - J(U, A)`. -/
noncomputable def marginalJ {E ι : Type*} (M : FiniteRankMatroid E)
    (L : Finset ℝ) (U : List (SavedRecord E ι)) (r : SavedRecord E ι) (A : Set E) : ℝ :=
  potentialJ M L (U ++ [r]) A - potentialJ M L U A

/-- All labels and heights occurring in a list of saved records (a finite breakpoint superset
    containing every `u_j` and every `a_j` of every record in `R`). -/
noncomputable def recordBreakpoints {E ι : Type*} (R : List (SavedRecord E ι)) : Finset ℝ :=
  ptLabels (stackPts R) ∪ @List.toFinset ℝ (Classical.decEq ℝ) (R.flatMap SavedRecord.heights)

section StreamAndReverseLemmas

variable {E ι : Type*} (M : FiniteRankMatroid E)

lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {j : ℕ} (hj : j < l.length) :
    l.getD j d = l[j] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

lemma list_sum_eq_sum_range (l : List ℝ) :
    l.sum = ∑ j ∈ Finset.range l.length, l.getD j 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma stackPts_append (H₁ H₂ : List (SavedRecord E ι)) :
    stackPts (H₁ ++ H₂) = stackPts H₁ ++ stackPts H₂ := by
  simp [stackPts, List.flatMap_append]

lemma stackPts_singleton (r : SavedRecord E ι) :
    stackPts [r] = recordPts r := by
  simp [stackPts]

lemma stackPts_sublist_subset {R H : List (SavedRecord E ι)} (hsub : R.Sublist H) :
    ∀ p ∈ stackPts R, p ∈ stackPts H := by
  intro p hp
  simp only [stackPts, List.mem_flatMap] at hp ⊢
  obtain ⟨r, hrR, hpr⟩ := hp
  exact ⟨r, hsub.subset hrR, hpr⟩

lemma ptLabels_subset_of_pts_subset {P₁ P₂ : List (E × ℝ)} (h : ∀ p ∈ P₁, p ∈ P₂) :
    ptLabels P₁ ⊆ ptLabels P₂ := by
  intro t ht
  obtain ⟨p, hp1, rfl⟩ := (mem_ptLabels_iff P₁ t).mp ht
  exact (mem_ptLabels_iff P₂ p.2).mpr ⟨p, h p hp1, rfl⟩

lemma record_basis_length {H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H r) :
    r.basis.length = M.rank r.block := by
  classical
  have hnodup := hstep.2.2.2.2.1.1
  have hbas := hstep.2.2.2.2.1.2.1
  have hcard : (@List.toFinset E (Classical.decEq E) r.basis).card = r.basis.length :=
    List.toFinset_card_of_nodup hnodup
  rw [← hcard, ← hbas.2.1, hbas.2.2]

lemma record_heights_sum {H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H r) :
    r.heights.sum = r.price := by
  classical
  rcases hstep with ⟨hprice, _, _, hloc, hb, hhts, _⟩
  rw [hhts, hprice, ← List.sum_toFinset _ hb.1, M.sum_ptHeight_eq_integral_count (stackPts H) hb.2.1]
  unfold flatPrice
  refine stepIntegral_congr (ptLabels (stackPts H)) (fun t _ htpos => ?_)
  have hbas := hb.2.2.2 t htpos
  rw [← hbas.2.1, hbas.2.2, hloc t htpos]

lemma record_labels_sum {H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H r) :
    r.labels.sum = r.price + (M.rank r.block : ℝ) * r.gain := by
  have hhts_sum := record_heights_sum M hstep
  have hlen := record_basis_length M hstep
  have hhts := hstep.2.2.2.2.2.1
  have hlbls := hstep.2.2.2.2.2.2
  have hmap_add : ∀ (l : List E) (f : E → ℝ) (g : ℝ),
      (l.map (fun x => f x + g)).sum = (l.map f).sum + (l.length : ℝ) * g := by
    intro l f g
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring
  rw [hlbls, hmap_add, ← hhts, hhts_sum, hlen]

lemma record_labels_pairwise {H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H r) :
    r.labels.Pairwise (fun u v => v ≤ u) := by
  rw [hstep.2.2.2.2.2.2, List.pairwise_map]
  exact hstep.2.2.2.2.1.2.2.1.imp (fun h => by linarith)

lemma record_labels_length {H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H r) :
    r.labels.length = r.basis.length := by
  rw [hstep.2.2.2.2.2.2, List.length_map]

lemma record_heights_length {H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H r) :
    r.heights.length = r.basis.length := by
  rw [hstep.2.2.2.2.2.1, List.length_map]

lemma record_heights_nonneg {H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H r) {a : ℝ} (ha : a ∈ r.heights) : 0 ≤ a := by
  rw [hstep.2.2.2.2.2.1, List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact M.ptHeight_nonneg (stackPts H) x

lemma record_labels_pos {H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H r) {u : ℝ} (hu : u ∈ r.labels) : 0 < u := by
  rw [hstep.2.2.2.2.2.2, List.mem_map] at hu
  obtain ⟨x, _, rfl⟩ := hu
  have hnn := M.ptHeight_nonneg (stackPts H) x
  have hpos := hstep.2.2.1
  linarith

lemma record_labels_getD_eq {H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H r) {j : ℕ} (hj : j < r.basis.length) :
    r.labels.getD j 0 = ptHeight M (stackPts H) r.basis[j] + r.gain := by
  have hlen : j < r.labels.length := by rw [record_labels_length M hstep]; exact hj
  rw [list_getD_eq_getElem _ _ hlen]
  simp only [hstep.2.2.2.2.2.2, List.getElem_map]

lemma mem_recordPts_iff {r : SavedRecord E ι} (hlen : r.labels.length = r.basis.length)
    (p : E × ℝ) :
    p ∈ recordPts r ↔ ∃ (j : ℕ) (hj : j < r.basis.length),
      p = (r.basis[j], r.labels.getD j 0) := by
  unfold recordPts
  constructor
  · intro hp
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hp
    rw [List.length_zip, hlen, Nat.min_self] at hj
    rw [List.getElem_zip] at hget
    refine ⟨j, hj, ?_⟩
    rw [← hget, list_getD_eq_getElem _ _ (by omega)]
  · rintro ⟨j, hj, rfl⟩
    have hjz : j < (r.basis.zip r.labels).length := by
      rw [List.length_zip, hlen, Nat.min_self]; exact hj
    have hmem := List.getElem_mem hjz
    rw [List.getElem_zip, ← list_getD_eq_getElem r.labels 0 (by omega)] at hmem
    exact hmem

/-- Telescoping rank of `X ∪ {b[0], ..., b[m-1]}` into individual single-point increments. -/
lemma rank_union_take_sub (X : Set E) (b : List E) :
    ∀ m : ℕ, m ≤ b.length →
      (M.rank (X ∪ {x : E | x ∈ b.take m}) : ℝ) - (M.rank X : ℝ) =
        ∑ j ∈ Finset.range m,
          if hj : j < b.length then
            (M.rank (insert b[j] (X ∪ {x : E | x ∈ b.take j})) : ℝ) -
              (M.rank (X ∪ {x : E | x ∈ b.take j}) : ℝ)
          else 0 := by
  intro m
  induction m with
  | zero =>
    intro _
    have hemp : {x : E | x ∈ b.take 0} = ∅ := by ext x; simp
    rw [hemp, Set.union_empty]
    simp
  | succ m ih =>
    intro hm
    have hmlt : m < b.length := Nat.lt_of_succ_le hm
    rw [Finset.sum_range_succ, ← ih (Nat.le_of_lt hmlt)]
    simp only [hmlt, ↓reduceDIte]
    have htake : X ∪ {x : E | x ∈ b.take (m + 1)} =
        insert b[m] (X ∪ {x : E | x ∈ b.take m}) := by
      rw [List.take_succ_eq_append_getElem hmlt]
      ext z
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
        Set.mem_insert_iff]
      constructor
      · rintro (hX | (ht | rfl))
        · exact Or.inr (Or.inl hX)
        · exact Or.inr (Or.inr ht)
        · exact Or.inl rfl
      · rintro (rfl | (hX | ht))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl hX
        · exact Or.inr (Or.inl ht)
    rw [htake]
    ring

/-- For a record `r` with nonincreasing labels and `r.labels.length = r.basis.length`, the points
    of `recordPts r` with label `≥ t` form the prefix `{x | x ∈ r.basis.take h}` where `h` is the
    count of indices with `t ≤ r.labels[j]`. -/
lemma levelPts_recordPts_eq_take {r : SavedRecord E ι}
    (hlen : r.labels.length = r.basis.length)
    (hpair : r.labels.Pairwise (fun u v => v ≤ u)) (t : ℝ) :
    ∃ h : ℕ, h ≤ r.basis.length ∧
      (∀ (j : ℕ), j < r.basis.length → (j < h ↔ t ≤ r.labels.getD j 0)) ∧
      levelPts (recordPts r) t = {x : E | x ∈ r.basis.take h} := by
  classical
  let s : Finset ℕ := (Finset.range r.basis.length).filter (fun j => t ≤ r.labels.getD j 0)
  have hdown : ∀ (i j : ℕ), i < j → j < r.basis.length →
      t ≤ r.labels.getD j 0 → t ≤ r.labels.getD i 0 := by
    intro i j hij hj htj
    have hi : i < r.basis.length := lt_trans hij hj
    rw [list_getD_eq_getElem _ _ (by omega)] at htj ⊢
    have hle := (List.pairwise_iff_getElem.mp hpair) i j (by omega) (by omega) hij
    linarith
  -- Show s = Finset.range s.card!
  have hs_eq_range : s = Finset.range s.card := by
    -- Every element outside s is greater than every element inside s, so s is a downward-closed subset of range d
    have hmem_le : ∀ j ∈ s, ∀ i < j, i ∈ s := by
      intro j hj i hij
      have hjm := Finset.mem_filter.mp hj
      have hjlt := Finset.mem_range.mp hjm.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hij hjlt),
        hdown i j hij hjlt hjm.2⟩
    by_cases hne : s.Nonempty
    · let m := s.max' hne
      have hm_mem : m ∈ s := Finset.max'_mem s hne
      have hs_eq : s = Finset.range (m + 1) := by
        ext i
        simp only [Finset.mem_range]
        constructor
        · intro hi
          have := Finset.le_max' s i hi
          omega
        · intro hi
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
          · exact hmem_le m hm_mem i hlt
          · exact hm_mem
      have hcard : s.card = m + 1 := by rw [hs_eq, Finset.card_range]
      rw [hcard, hs_eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  refine ⟨s.card, ?_, ?_, ?_⟩
  · calc s.card ≤ (Finset.range r.basis.length).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = r.basis.length := Finset.card_range _
  · intro j hj
    rw [← Finset.mem_range, ← hs_eq_range, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  · ext x
    simp only [levelPts, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, htp, rfl⟩
      obtain ⟨j, hj, rfl⟩ := (mem_recordPts_iff hlen p).mp hp
      have hjh : j < s.card := by
        rw [← Finset.mem_range, ← hs_eq_range, Finset.mem_filter, Finset.mem_range]
        exact ⟨hj, htp⟩
      have htake_len : j < (r.basis.take s.card).length := by
        rw [List.length_take]; omega
      have hmem := List.getElem_mem htake_len
      rwa [List.getElem_take] at hmem
    · intro hx
      obtain ⟨j, hj_take, hget⟩ := List.getElem_of_mem hx
      rw [List.length_take] at hj_take
      have hjh : j < s.card := lt_of_lt_of_le hj_take (Nat.min_le_left _ _)
      have hjb : j < r.basis.length := lt_of_lt_of_le hj_take (Nat.min_le_right _ _)
      rw [List.getElem_take] at hget
      have htj : t ≤ r.labels.getD j 0 := by
        have hm : j ∈ s := by rw [hs_eq_range]; exact Finset.mem_range.mpr hjh
        exact (Finset.mem_filter.mp hm).2
      exact ⟨(r.basis[j], r.labels.getD j 0),
        (mem_recordPts_iff hlen _).mpr ⟨j, hjb, rfl⟩, htj, hget⟩

lemma levelPts_append (P₁ P₂ : List (E × ℝ)) (t : ℝ) :
    levelPts (P₁ ++ P₂) t = levelPts P₁ t ∪ levelPts P₂ t := by
  ext x
  simp only [levelPts, Set.mem_ofPred_eq, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨p, h1 | h2, ht, rfl⟩
    · exact Or.inl ⟨p, h1, ht, rfl⟩
    · exact Or.inr ⟨p, h2, ht, rfl⟩
  · rintro (⟨p, h1, ht, rfl⟩ | ⟨p, h2, ht, rfl⟩)
    · exact ⟨p, Or.inl h1, ht, rfl⟩
    · exact ⟨p, Or.inr h2, ht, rfl⟩

/-- Pointwise rank increment of one valid admission step at level `t > 0`: equals the number of
    basis points `j` satisfying `a_j < t ≤ u_j`. -/
lemma rank_levelFlat_snoc_sub {H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H r) {t : ℝ} (ht : 0 < t) :
    (M.rank (levelFlat M (stackPts (H ++ [r])) t) : ℝ) -
      (M.rank (levelFlat M (stackPts H) t) : ℝ) =
      ∑ j ∈ Finset.range r.basis.length,
        if hj : j < r.basis.length then
          @ite ℝ (ptHeight M (stackPts H) r.basis[j] < t ∧
            t ≤ ptHeight M (stackPts H) r.basis[j] + r.gain) (Classical.propDecidable _) 1 0
        else 0 := by
  have hlen := record_labels_length M hstep
  have hpair := record_labels_pairwise M hstep
  obtain ⟨h, hle, hiff, hpts_r⟩ := levelPts_recordPts_eq_take hlen hpair t
  have hflat_eq : M.rank (levelFlat M (stackPts (H ++ [r])) t) =
      M.rank (levelFlat M (stackPts H) t ∪ {x : E | x ∈ r.basis.take h}) := by
    unfold levelFlat
    rw [M.rank_cl, stackPts_append, stackPts_singleton, levelPts_append, hpts_r,
      ← M.rank_cl_union (levelPts (stackPts H) t)]
  rw [hflat_eq, rank_union_take_sub M (levelFlat M (stackPts H) t) r.basis h hle]
  -- Split the full sum over range r.basis.length into j < h and h ≤ j < r.basis.length!
  have hsplit : ∀ (d : ℕ) (f : ℕ → ℝ), h ≤ d →
      ∑ j ∈ Finset.range d, (if j < h then f j else 0) = ∑ j ∈ Finset.range h, f j := by
    intro d f hd
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range d).filter (fun j => j < h) = Finset.range h := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [← hsplit r.basis.length _ hle]
  refine Finset.sum_congr rfl (fun j hj_mem => ?_)
  have hj : j < r.basis.length := Finset.mem_range.mp hj_mem
  have hlbl_j := record_labels_getD_eq M hstep hj
  have hj_iff : j < h ↔ t ≤ ptHeight M (stackPts H) r.basis[j] + r.gain := by
    rw [hiff j hj, hlbl_j]
  have hspan_iff := M.adapted_basis_span_iff (stackPts H) hstep.2.2.2.2.1 hstep.2.2.2.1 hj ht
  simp only [hj, ↓reduceDIte]
  by_cases hjh : j < h
  · have htu : t ≤ ptHeight M (stackPts H) r.basis[j] + r.gain := hj_iff.mp hjh
    simp only [hjh, ↓reduceIte]
    by_cases hta : t ≤ ptHeight M (stackPts H) r.basis[j]
    · have hmem_cl : r.basis[j] ∈ M.cl (levelFlat M (stackPts H) t ∪ {x : E | x ∈ r.basis.take j}) :=
        hspan_iff.mpr hta
      have hnot_lt : ¬ (ptHeight M (stackPts H) r.basis[j] < t ∧
          t ≤ ptHeight M (stackPts H) r.basis[j] + r.gain) := fun hc => not_lt_of_ge hta hc.1
      have hrank_same : M.rank (insert r.basis[j] (levelFlat M (stackPts H) t ∪ {x : E | x ∈ r.basis.take j})) =
          M.rank (levelFlat M (stackPts H) t ∪ {x : E | x ∈ r.basis.take j}) := hmem_cl
      rw [hrank_same]
      simp [hnot_lt]
    · have hlt : ptHeight M (stackPts H) r.basis[j] < t := lt_of_not_ge hta
      have hnot_cl : r.basis[j] ∉ M.cl (levelFlat M (stackPts H) t ∪ {x : E | x ∈ r.basis.take j}) :=
        fun hm => hta (hspan_iff.mp hm)
      rcases M.rank_insert_eq_or_succ r.basis[j]
          (levelFlat M (stackPts H) t ∪ {x : E | x ∈ r.basis.take j}) with heq | hsucc
      · exact (hnot_cl heq).elim
      · rw [hsucc, Nat.cast_add, Nat.cast_one]
        simp [hlt, htu]
  · have hnot_tu : ¬ t ≤ ptHeight M (stackPts H) r.basis[j] + r.gain := fun htu => hjh (hj_iff.mpr htu)
    simp [hjh, hnot_tu]

/-- **Equation `(2)` (Rank Carried by the Stream):**
    For any valid admission history `H`, `∫_0^∞ ρ(K_t) dt = ∑_{e ∈ H} d_e g_e = W`. -/
theorem rank_integral_eq_totalRankGain {H : List (SavedRecord E ι)} (hH : IsValidHistory M H) :
    stepIntegral (ptLabels (stackPts H)) (fun t => (M.rank (levelFlat M (stackPts H) t) : ℝ)) =
      totalRankGain M H := by
  induction hH with
  | nil =>
    simp [stackPts, ptLabels, stepIntegral, posLevels_empty, staircaseSum, totalRankGain]
  | snoc H r hH hstep ih =>
    have hpts_sub : ∀ p ∈ stackPts H, p ∈ stackPts (H ++ [r]) := by
      intro p hp; rw [stackPts_append]; exact List.mem_append_left _ hp
    have hlbl_sub : ptLabels (stackPts H) ⊆ ptLabels (stackPts (H ++ [r])) :=
      ptLabels_subset_of_pts_subset hpts_sub
    have hprev_eq :
        stepIntegral (ptLabels (stackPts (H ++ [r])))
          (fun t => (M.rank (levelFlat M (stackPts H) t) : ℝ)) =
        stepIntegral (ptLabels (stackPts H))
          (fun t => (M.rank (levelFlat M (stackPts H) t) : ℝ)) :=
      stepIntegral_eq_of_subset hlbl_sub _
        (fun x y _ hxy hno => by rw [M.levelFlat_const_between (stackPts H) hxy hno])
        (fun x _ hall => by
          rw [M.levelFlat_eq_cl_empty_above (stackPts H) hall, M.rank_cl, M.rank_empty]; simp)
    have hdiff :
        stepIntegral (ptLabels (stackPts (H ++ [r])))
          (fun t => (M.rank (levelFlat M (stackPts (H ++ [r])) t) : ℝ)) -
        stepIntegral (ptLabels (stackPts (H ++ [r])))
          (fun t => (M.rank (levelFlat M (stackPts H) t) : ℝ)) =
        (M.rank r.block : ℝ) * r.gain := by
      rw [← stepIntegral_sub]
      rw [stepIntegral_congr _ (fun t _ ht => rank_levelFlat_snoc_sub M hstep ht)]
      rw [stepIntegral_sum]
      have hterm : ∀ j ∈ Finset.range r.basis.length,
          stepIntegral (ptLabels (stackPts (H ++ [r])))
            (fun t => if hj : j < r.basis.length then
              @ite ℝ (ptHeight M (stackPts H) r.basis[j] < t ∧
                t ≤ ptHeight M (stackPts H) r.basis[j] + r.gain) (Classical.propDecidable _) 1 0
            else 0) = r.gain := by
        intro j hj_mem
        have hj : j < r.basis.length := Finset.mem_range.mp hj_mem
        simp only [hj, ↓reduceDIte]
        have ha_nn := M.ptHeight_nonneg (stackPts H) r.basis[j]
        have ha_mem : ptHeight M (stackPts H) r.basis[j] = 0 ∨
            ptHeight M (stackPts H) r.basis[j] ∈ ptLabels (stackPts (H ++ [r])) := by
          rcases M.ptHeight_zero_or_mem_ptLabels (stackPts H) r.basis[j] with h0 | hm
          · exact Or.inl h0
          · exact Or.inr (hlbl_sub hm)
        have hu_mem : ptHeight M (stackPts H) r.basis[j] + r.gain ∈ ptLabels (stackPts (H ++ [r])) := by
          have hlen := record_labels_length M hstep
          have hlbl_j := record_labels_getD_eq M hstep hj
          have hp_r : (r.basis[j], r.labels.getD j 0) ∈ recordPts r :=
            (mem_recordPts_iff hlen _).mpr ⟨j, hj, rfl⟩
          have hp_hr : (r.basis[j], r.labels.getD j 0) ∈ stackPts (H ++ [r]) := by
            rw [stackPts_append, stackPts_singleton]; exact List.mem_append_right _ hp_r
          exact (mem_ptLabels_iff _ _).mpr ⟨_, hp_hr, hlbl_j⟩
        have hI := stepIntegral_indicator_Ioc (ptLabels (stackPts (H ++ [r])))
          ha_nn (by linarith [hstep.2.2.1]) ha_mem (Or.inr hu_mem)
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        record_basis_length M hstep]
    rw [hprev_eq, ih] at hdiff
    simp only [totalRankGain, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero] at hdiff ⊢
    linarith

/-- Prefix monotonicity of price: `flatPrice M (stackPts H₀) B ≤ finalCharge M H B` whenever
    `H₀` is a prefix (or any sublist) of `H`. -/
lemma flatPrice_le_finalCharge_of_sublist {H₀ H : List (SavedRecord E ι)} (hsub : H₀.Sublist H)
    (B : Set E) :
    flatPrice M (stackPts H₀) B ≤ finalCharge M H B := by
  have hpts := stackPts_sublist_subset hsub
  have hlbl := ptLabels_subset_of_pts_subset hpts
  unfold finalCharge
  rw [← M.flatPrice_eq_stepIntegral_superset (stackPts H₀) B hlbl]
  unfold flatPrice
  refine stepIntegral_mono (ptLabels (stackPts H)) (fun t _ _ => ?_)
  exact_mod_cast M.rankDrop_mono_right B (M.levelFlat_mono_prefix hpts t)

/-- **Equation `(3)`:** For any valid record `r` belonging to a valid history `H` (or any history
    containing `r` whose step was valid), `r.price + d_r * r.gain ≤ finalCharge M H r.block`. -/
lemma finalCharge_ge_price_add_rank_gain {H₀ H : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H₀ r) (hmem : r ∈ H) :
    r.price + (M.rank r.block : ℝ) * r.gain ≤ finalCharge M H r.block := by
  rw [← record_labels_sum M hstep]
  have hlen := record_labels_length M hstep
  have hnodup := hstep.2.2.2.2.1.1
  have hbas := hstep.2.2.2.2.1.2.1
  -- Rewrite r.labels.sum as ∑ j < d, u_j = ∑ j < d, stepIntegral (ptLabels (stackPts H)) 1_{t ≤ u_j}
  have hsum_eq : r.labels.sum =
      ∑ j ∈ Finset.range r.basis.length, r.labels.getD j 0 := by
    rw [list_sum_eq_sum_range, hlen]
  have hu_mem : ∀ j ∈ Finset.range r.basis.length,
      r.labels.getD j 0 ∈ ptLabels (stackPts H) := by
    intro j hj_mem
    have hj : j < r.basis.length := Finset.mem_range.mp hj_mem
    have hp_r : (r.basis[j], r.labels.getD j 0) ∈ recordPts r :=
      (mem_recordPts_iff hlen _).mpr ⟨j, hj, rfl⟩
    have hp_H : (r.basis[j], r.labels.getD j 0) ∈ stackPts H := by
      simp only [stackPts, List.mem_flatMap]; exact ⟨r, hmem, hp_r⟩
    exact (mem_ptLabels_iff _ _).mpr ⟨_, hp_H, rfl⟩
  have hsum_int : r.labels.sum =
      stepIntegral (ptLabels (stackPts H))
        (fun t => ∑ j ∈ Finset.range r.basis.length,
          @ite ℝ (t ≤ r.labels.getD j 0) (Classical.propDecidable _) 1 0) := by
    rw [hsum_eq, stepIntegral_sum]
    refine Finset.sum_congr rfl (fun j hj_mem => ?_)
    have hj : j < r.basis.length := Finset.mem_range.mp hj_mem
    have hpos : 0 ≤ r.labels.getD j 0 := by
      rw [record_labels_getD_eq M hstep hj]
      linarith [M.ptHeight_nonneg (stackPts H₀) r.basis[j], hstep.2.2.1]
    exact (stepIntegral_indicator_le (ptLabels (stackPts H)) hpos (Or.inr (hu_mem j hj_mem))).symm
  rw [hsum_int]
  unfold finalCharge flatPrice
  refine stepIntegral_mono (ptLabels (stackPts H)) (fun t _ _ => ?_)
  -- At level t, {r.basis[j] | j < d, t ≤ u_j} is an independent subset of r.block ∩ levelFlat M (stackPts H) t
  classical
  let Jt : Finset ℕ := (Finset.range r.basis.length).filter (fun j => t ≤ r.labels.getD j 0)
  have hcount : (∑ j ∈ Finset.range r.basis.length,
      @ite ℝ (t ≤ r.labels.getD j 0) (Classical.propDecidable _) 1 0) = (Jt.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
  rw [hcount]
  -- Image of Jt under j ↦ r.basis[j] has same card (since r.basis.Nodup), is independent, and lies in B ∩ F_t!
  let St : Finset E := Jt.attach.image (fun j =>
    r.basis[j.1]'(Finset.mem_range.mp (Finset.mem_filter.mp j.2).1))
  have hinj : Set.InjOn (fun j : {x // x ∈ Jt} =>
      r.basis[j.1]'(Finset.mem_range.mp (Finset.mem_filter.mp j.2).1)) (Jt.attach : Set _) := by
    intro a _ b _ hab
    have := (List.Nodup.getElem_inj_iff hnodup).mp hab
    exact Subtype.ext this
  have hcard_eq : St.card = Jt.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
  have hSt_sub_basis : St ⊆ @List.toFinset E (Classical.decEq E) r.basis := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (@List.mem_toFinset E (Classical.decEq E) r.basis _).mpr (List.getElem_mem _)
  have hSt_indep : M.IsIndep St := M.isIndep_subset hSt_sub_basis hbas.2.1
  have hSt_sub_BF : (St : Set E) ⊆ r.block ∩ levelFlat M (stackPts H) t := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hjm := Finset.mem_filter.mp j.2
    have hj_lt : j.1 < r.basis.length := Finset.mem_range.mp hjm.1
    refine ⟨hbas.1 ((@List.mem_toFinset E (Classical.decEq E) r.basis _).mpr (List.getElem_mem hj_lt)), ?_⟩
    apply M.subset_cl
    have hp_r : (r.basis[j.1], r.labels.getD j.1 0) ∈ recordPts r :=
      (mem_recordPts_iff hlen _).mpr ⟨j.1, hj_lt, rfl⟩
    have hp_H : (r.basis[j.1], r.labels.getD j.1 0) ∈ stackPts H := by
      simp only [stackPts, List.mem_flatMap]; exact ⟨r, hmem, hp_r⟩
    exact ⟨_, hp_H, hjm.2, rfl⟩
  have hle_nat : Jt.card ≤ M.rankDrop r.block (levelFlat M (stackPts H) t) := by
    calc Jt.card = St.card := hcard_eq.symm
      _ = M.rank (St : Set E) := hSt_indep.symm
      _ ≤ M.rank (r.block ∩ levelFlat M (stackPts H) t) := M.rank_mono hSt_sub_BF
      _ ≤ M.rankDrop r.block (levelFlat M (stackPts H) t) := M.rank_inter_le_rankDrop _ _
  exact_mod_cast hle_nat

/-- **Integrated Fractional Dual Bound:** For any valid history `H` and any fractional packing `x`,
    `∑_e x_e * z_e ≤ W`. -/
theorem fractional_charge_le_totalRankGain {n : ℕ} {B : Fin n → Set E} {x : Fin n → ℝ}
    (hx : IsFractionalPacking M B x) {H : List (SavedRecord E (Fin n))} (hH : IsValidHistory M H) :
    ∑ e : Fin n, x e * finalCharge M H (B e) ≤ totalRankGain M H := by
  rw [← rank_integral_eq_totalRankGain M hH]
  have hsum_eq : ∑ e : Fin n, x e * finalCharge M H (B e) =
      stepIntegral (ptLabels (stackPts H))
        (fun t => ∑ e : Fin n, (M.rankDrop (B e) (levelFlat M (stackPts H) t) : ℝ) * x e) := by
    rw [stepIntegral_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold finalCharge flatPrice
    have hcomm : (fun t => (M.rankDrop (B e) (levelFlat M (stackPts H) t) : ℝ) * x e) =
        (fun t => x e * (M.rankDrop (B e) (levelFlat M (stackPts H) t) : ℝ)) := by
      funext t; ring
    rw [hcomm, stepIntegral_mul_left]
  rw [hsum_eq]
  refine stepIntegral_mono (ptLabels (stackPts H)) (fun t _ _ => ?_)
  exact hx.2 (levelFlat M (stackPts H) t) (M.isFlat_cl _)

lemma isValidHistory_of_unprunedRun {n : ℕ} {B : Fin n → Set E} {w : Fin n → ℝ} {α : ℝ}
    {hist : Fin (n + 1) → List (SavedRecord E (Fin n))} (hrun : IsUnprunedRun M B w α hist) :
    ∀ k : Fin (n + 1), IsValidHistory M (hist k) := by
  intro k
  induction k using Fin.induction with
  | zero => rw [hrun.1]; exact IsValidHistory.nil
  | succ i ih =>
    by_cases hpass : w i > α * flatPrice M (stackPts (hist i.castSucc)) (B i)
    · obtain ⟨r, hsucc, _, _, _, hstep⟩ := (hrun.2 i).1 hpass
      rw [hsucc]
      exact IsValidHistory.snoc _ _ ih hstep
    · rw [(hrun.2 i).2 hpass]
      exact ih

lemma sublist_of_unprunedRun {n : ℕ} {B : Fin n → Set E} {w : Fin n → ℝ} {α : ℝ}
    {hist : Fin (n + 1) → List (SavedRecord E (Fin n))} (hrun : IsUnprunedRun M B w α hist) :
    ∀ (i j : Fin (n + 1)), i ≤ j → (hist i).Sublist (hist j) := by
  intro i j hij
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := Fin.le_zero_iff.mp hij
    subst this; exact List.Sublist.refl _
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact List.Sublist.refl _
    · have hle : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
      have h1 := ih hle
      by_cases hpass : w k > α * flatPrice M (stackPts (hist k.castSucc)) (B k)
      · obtain ⟨r, hsucc, _⟩ := (hrun.2 k).1 hpass
        rw [hsucc]
        exact h1.trans (List.sublist_append_left _ _)
      · rw [(hrun.2 k).2 hpass]
        exact h1

lemma unprunedRun_ids_lt {n : ℕ} {B : Fin n → Set E} {w : Fin n → ℝ} {α : ℝ}
    {hist : Fin (n + 1) → List (SavedRecord E (Fin n))} (hrun : IsUnprunedRun M B w α hist) :
    ∀ (k : Fin (n + 1)),
      ((hist k).map SavedRecord.id).Nodup ∧
      ∀ r ∈ hist k, r.id.val < k.val ∧ r.block = B r.id ∧ r.weight = w r.id := by
  intro k
  induction k using Fin.induction with
  | zero =>
    rw [hrun.1]; simp
  | succ i ih =>
    by_cases hpass : w i > α * flatPrice M (stackPts (hist i.castSucc)) (B i)
    · obtain ⟨r, hsucc, hid, hblk, hwt, _⟩ := (hrun.2 i).1 hpass
      rw [hsucc]
      constructor
      · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
        refine ⟨ih.1, List.nodup_singleton _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        rw [List.mem_map] at ha
        obtain ⟨r', hr', rfl⟩ := ha
        have hlt := (ih.2 r' hr').1
        have hcs : i.castSucc.val = i.val := rfl
        intro heq
        rw [hid] at heq
        have : r'.id.val = i.val := congrArg Fin.val heq
        omega
      · intro r' hr'
        simp only [List.mem_append, List.mem_singleton] at hr'
        rcases hr' with hprev | rfl
        · obtain ⟨hlt, hb, hw⟩ := ih.2 r' hprev
          exact ⟨Nat.lt_succ_of_lt hlt, hb, hw⟩
        · exact ⟨by rw [hid]; exact Nat.lt_succ_self _, hid ▸ hblk, hid ▸ hwt⟩
    · rw [(hrun.2 i).2 hpass]
      refine ⟨ih.1, fun r' hr' => ?_⟩
      obtain ⟨hlt, hb, hw⟩ := ih.2 r' hr'
      exact ⟨Nat.lt_succ_of_lt hlt, hb, hw⟩

/-- **Fractional Upper Bound (`P ≤ α W`):** For any valid deterministic unpruned run with `α ≥ 1`,
    every item having `1 ≤ ρ(B_i)`, and every fractional packing `x`,
    `∑_e w_e * x_e ≤ α * W`. -/
theorem fractional_sum_le_alpha_totalRankGain {n : ℕ} {B : Fin n → Set E} {w : Fin n → ℝ} {α : ℝ}
    (hα : 1 ≤ α) (hpos : ∀ i : Fin n, 1 ≤ M.rank (B i))
    {hist : Fin (n + 1) → List (SavedRecord E (Fin n))} (hrun : IsUnprunedRun M B w α hist)
    {x : Fin n → ℝ} (hx : IsFractionalPacking M B x) :
    ∑ e : Fin n, w e * x e ≤ α * totalRankGain M (hist (Fin.last n)) := by
  let H := hist (Fin.last n)
  have hH : IsValidHistory M H := isValidHistory_of_unprunedRun M hrun (Fin.last n)
  have hpt : ∀ e : Fin n, w e ≤ α * finalCharge M H (B e) := by
    intro e
    have hsub_e : (hist e.castSucc).Sublist H :=
      sublist_of_unprunedRun M hrun e.castSucc (Fin.last n) (Fin.le_last _)
    by_cases hpass : w e > α * flatPrice M (stackPts (hist e.castSucc)) (B e)
    · obtain ⟨r, hsucc, _, hblk, hwt, hstep⟩ := (hrun.2 e).1 hpass
      have hr_mem : r ∈ H := by
        have hsub_s : (hist e.succ).Sublist H :=
          sublist_of_unprunedRun M hrun e.succ (Fin.last n) (Fin.le_last _)
        exact hsub_s.subset (by rw [hsucc]; simp)
      have h3 := finalCharge_ge_price_add_rank_gain M hstep hr_mem
      rw [hblk] at h3
      have hr_rk : (1 : ℝ) ≤ (M.rank (B e) : ℝ) := by exact_mod_cast hpos e
      have hgain_pos : 0 < r.gain := hstep.2.2.1
      have hw_eq : w e = r.price + r.gain := by linarith [hstep.2.1, hwt]
      have hz_nn : 0 ≤ finalCharge M H (B e) := by
        unfold finalCharge flatPrice
        exact stepIntegral_nonneg _ _ (fun _ _ _ => Nat.cast_nonneg _)
      have hw_le_z : w e ≤ finalCharge M H (B e) := by nlinarith
      nlinarith
    · have hle_c : w e ≤ α * flatPrice M (stackPts (hist e.castSucc)) (B e) := le_of_not_gt hpass
      have hc_le_z := flatPrice_le_finalCharge_of_sublist M hsub_e (B e)
      nlinarith
  calc ∑ e : Fin n, w e * x e
      ≤ ∑ e : Fin n, (α * finalCharge M H (B e)) * x e :=
        Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (hpt e) (hx.1 e))
    _ = α * ∑ e : Fin n, x e * finalCharge M H (B e) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => by ring)
    _ ≤ α * totalRankGain M H :=
        mul_le_mul_of_nonneg_left (fractional_charge_le_totalRankGain M hx hH) (by linarith)

/-- Step function for constructing a deterministic unpruned run. -/
private noncomputable def unprunedStepFn {n : ℕ} (B : Fin n → Set E) (w : Fin n → ℝ) (α : ℝ)
    (i : Fin n) (H : List (SavedRecord E (Fin n))) : List (SavedRecord E (Fin n)) :=
  let P := stackPts H
  let c := flatPrice M P (B i)
  @ite (List (SavedRecord E (Fin n))) (w i > α * c) (Classical.propDecidable _)
    (let b := Classical.choose (M.exists_adapted_basis P (B i))
     let g := w i - c
     H ++ [{
       id := i
       block := B i
       weight := w i
       price := c
       gain := g
       basis := b
       heights := b.map (ptHeight M P)
       labels := b.map (fun x => ptHeight M P x + g)
     }])
    H

/-- Recursive history builder for `exists_unprunedRun`. -/
private noncomputable def buildUnprunedHist {n : ℕ} (B : Fin n → Set E) (w : Fin n → ℝ) (α : ℝ) :
    (k : ℕ) → k ≤ n → List (SavedRecord E (Fin n))
  | 0, _ => []
  | k + 1, hk =>
      unprunedStepFn M B w α ⟨k, Nat.lt_of_succ_le hk⟩ (buildUnprunedHist B w α k (Nat.le_of_lt hk))

/-- For `α ≥ 1`, a deterministic unpruned run exists whenever every arriving flat is globally modular. -/
theorem exists_unprunedRun {n : ℕ} (B : Fin n → Set E) (w : Fin n → ℝ) (α : ℝ) (hα : 1 ≤ α)
    (hmod : ∀ i : Fin n, M.IsModularFlat (B i)) :
    ∃ hist : Fin (n + 1) → List (SavedRecord E (Fin n)), IsUnprunedRun M B w α hist := by
  refine ⟨fun k => buildUnprunedHist M B w α k.val (Nat.le_of_lt_succ k.isLt), rfl, fun i => ?_⟩
  dsimp only
  have hsucc_eq : buildUnprunedHist M B w α i.succ.val (Nat.le_of_lt_succ i.succ.isLt) =
      unprunedStepFn M B w α i
        (buildUnprunedHist M B w α i.castSucc.val (Nat.le_of_lt_succ i.castSucc.isLt)) := rfl
  rw [hsucc_eq]
  dsimp only [unprunedStepFn]
  set H := buildUnprunedHist M B w α i.castSucc.val (Nat.le_of_lt_succ i.castSucc.isLt)
  set P := stackPts H
  set c := flatPrice M P (B i)
  constructor
  · intro hpass
    have hcond : w i > α * c := hpass
    simp only [hcond, ↓reduceIte]
    have hc_nn : 0 ≤ c := stepIntegral_nonneg _ _ (fun _ _ _ => Nat.cast_nonneg _)
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, by nlinarith,
      fun t _ => (hmod i).2 (levelFlat M P t) (M.isFlat_cl _),
      Classical.choose_spec (M.exists_adapted_basis P (B i)), rfl, rfl⟩
  · intro hfail
    have hcond : ¬ (w i > α * c) := hfail
    simp only [hcond, ↓reduceIte]

/-! ### Section 3: Reverse Scan Potential and Feasibility on Any Retained Subsequence `R` -/

/-- Exact validity predicate for a retained subsequence `R` of a valid admission history `H`:
    bundles all per-record properties + the span-exclusion property from Equation `(1)`. -/
def IsRetainedFromValid {E ι : Type*} (M : FiniteRankMatroid E)
    (R : List (SavedRecord E ι)) : Prop :=
  ∀ (U : List (SavedRecord E ι)) (r : SavedRecord E ι) (V : List (SavedRecord E ι)),
    R = U ++ r :: V →
    ∃ H₀ : List (SavedRecord E ι),
      IsValidAdmissionStep M H₀ r ∧
      (∀ p ∈ stackPts U, p ∈ stackPts H₀)

lemma isRetainedFromValid_prefix {U : List (SavedRecord E ι)} {r : SavedRecord E ι}
    {H : List (SavedRecord E ι)} (hH : IsValidHistory M H) (hsub : (U ++ [r]).Sublist H) :
    ∃ H₀ : List (SavedRecord E ι),
      IsValidAdmissionStep M H₀ r ∧ (∀ p ∈ stackPts U, p ∈ stackPts H₀) := by
  induction hH with
  | nil =>
    have hlen := hsub.length_le
    simp at hlen
  | snoc H₀ r₀ hH₀ hstep ih =>
    have hrev := hsub.reverse
    have h1 : (U ++ [r]).reverse = r :: U.reverse := by simp
    have h2 : (H₀ ++ [r₀]).reverse = r₀ :: H₀.reverse := by simp
    rw [h1, h2] at hrev
    cases hrev with
    | cons _ hsub' =>
      have hsub_H0 : (U ++ [r]).Sublist H₀ := by
        have := hsub'.reverse
        simpa using this
      exact ih hsub_H0
    | cons_cons _ hsub' =>
      have hU_sub : U.Sublist H₀ := by
        have := hsub'.reverse
        simpa using this
      exact ⟨H₀, hstep, stackPts_sublist_subset hU_sub⟩

lemma isRetainedFromValid_of_sublist {R H : List (SavedRecord E ι)}
    (hH : IsValidHistory M H) (hsub : R.Sublist H) :
    IsRetainedFromValid M R := by
  intro U r V hR
  have hpref : (U ++ [r]).Sublist R := by
    rw [hR]
    have h1 : [r].Sublist (r :: V) := List.Sublist.cons_cons r (List.nil_sublist V)
    exact List.Sublist.append (List.Sublist.refl U) h1
  exact isRetainedFromValid_prefix M hH (hpref.trans hsub)

lemma isRetainedFromValid_prefix_drop_last {U : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (h : IsRetainedFromValid M (U ++ [r])) : IsRetainedFromValid M U := by
  intro U' r' V' hU
  have hEq : U ++ [r] = U' ++ r' :: (V' ++ [r]) := by
    rw [hU]; simp [List.append_assoc]
  exact h U' r' (V' ++ [r]) hEq

lemma mem_recordBreakpoints_of_height {R : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hr : r ∈ R) {a : ℝ} (ha : a ∈ r.heights) : a ∈ recordBreakpoints R := by
  unfold recordBreakpoints
  apply Finset.mem_union_right
  rw [@List.mem_toFinset ℝ (Classical.decEq ℝ) _ a, List.mem_flatMap]
  exact ⟨r, hr, ha⟩

lemma mem_recordBreakpoints_of_label {R : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hr : r ∈ R) (hlen : r.labels.length = r.basis.length) {j : ℕ} (hj : j < r.basis.length) :
    r.labels.getD j 0 ∈ recordBreakpoints R := by
  unfold recordBreakpoints
  apply Finset.mem_union_left
  have hp_r : (r.basis[j], r.labels.getD j 0) ∈ recordPts r :=
    (mem_recordPts_iff hlen _).mpr ⟨j, hj, rfl⟩
  have hp_R : (r.basis[j], r.labels.getD j 0) ∈ stackPts R := by
    simp only [stackPts, List.mem_flatMap]; exact ⟨r, hr, hp_r⟩
  exact (mem_ptLabels_iff _ _).mpr ⟨_, hp_R, rfl⟩

/-- Single-point rank increment of `r.basis[j]` at level `t` over `U_t ∪ A ∪ take j` when
    `t ≤ r.labels[j]` (zero otherwise). -/
noncomputable def pointDelta (U : List (SavedRecord E ι)) (r : SavedRecord E ι)
    (A : Set E) (j : ℕ) (t : ℝ) : ℝ :=
  if hj : j < r.basis.length then
    @ite ℝ (t ≤ r.labels.getD j 0) (Classical.propDecidable _)
      ((M.rank (insert r.basis[j]
          (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j})) : ℝ) -
       (M.rank (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j}) : ℝ))
      0
  else 0

lemma pointDelta_nonneg (U : List (SavedRecord E ι)) (r : SavedRecord E ι)
    (A : Set E) (j : ℕ) (t : ℝ) : 0 ≤ pointDelta M U r A j t := by
  unfold pointDelta
  split_ifs with hj _
  · have hmono : M.rank (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j}) ≤
        M.rank (insert r.basis[j] (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j})) :=
      M.rank_mono (Set.subset_insert _ _)
    have hcast : (M.rank (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j}) : ℝ) ≤
        (M.rank (insert r.basis[j] (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j})) : ℝ) := by
      exact_mod_cast hmono
    linarith
  · exact le_refl 0
  · exact le_refl 0

lemma pointDelta_diminishing (U : List (SavedRecord E ι)) (r : SavedRecord E ι)
    (A : Set E) (j : ℕ) (t : ℝ) :
    pointDelta M U r A j t ≤ pointDelta M U r ∅ j t := by
  unfold pointDelta
  split_ifs with hj _
  · have hsub : levelPts (stackPts U) t ∪ ∅ ∪ {x : E | x ∈ r.basis.take j} ⊆
        levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j} := by
      intro x hx
      simp only [Set.union_empty, Set.mem_union] at hx ⊢
      rcases hx with hU | htake
      · exact Or.inl (Or.inl hU)
      · exact Or.inr htake
    have hdim := M.rank_insert_diminishing hsub r.basis[j]
    have hle1 := M.rank_mono (Set.subset_insert r.basis[j]
      (levelPts (stackPts U) t ∪ ∅ ∪ {x : E | x ∈ r.basis.take j}))
    have hle2 := M.rank_mono (Set.subset_insert r.basis[j]
      (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j}))
    have h1 : (M.rank (insert r.basis[j] (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j})) : ℝ) -
        (M.rank (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j}) : ℝ) =
        ((M.rank (insert r.basis[j] (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j})) -
          M.rank (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j}) : ℕ) : ℝ) :=
      (Nat.cast_sub hle2).symm
    have h2 : (M.rank (insert r.basis[j] (levelPts (stackPts U) t ∪ ∅ ∪ {x : E | x ∈ r.basis.take j})) : ℝ) -
        (M.rank (levelPts (stackPts U) t ∪ ∅ ∪ {x : E | x ∈ r.basis.take j}) : ℝ) =
        ((M.rank (insert r.basis[j] (levelPts (stackPts U) t ∪ ∅ ∪ {x : E | x ∈ r.basis.take j})) -
          M.rank (levelPts (stackPts U) t ∪ ∅ ∪ {x : E | x ∈ r.basis.take j}) : ℕ) : ℝ) :=
      (Nat.cast_sub hle1).symm
    rw [h1, h2]
    exact_mod_cast hdim
  · exact le_refl 0
  · exact le_refl 0

lemma marginalJ_eq_stepIntegral_sum_pointDelta (L : Finset ℝ)
    (U : List (SavedRecord E ι)) {r : SavedRecord E ι}
    (hlen : r.labels.length = r.basis.length)
    (hpair : r.labels.Pairwise (fun u v => v ≤ u)) (A : Set E) :
    marginalJ M L U r A =
      stepIntegral L (fun t => ∑ j ∈ Finset.range r.basis.length, pointDelta M U r A j t) := by
  unfold marginalJ potentialJ
  rw [← stepIntegral_sub]
  refine stepIntegral_congr L (fun t _ _ => ?_)
  have hcancel :
      ((M.rank (levelPts (stackPts (U ++ [r])) t ∪ A) : ℝ) - (M.rank A : ℝ)) -
      ((M.rank (levelPts (stackPts U) t ∪ A) : ℝ) - (M.rank A : ℝ)) =
      (M.rank (levelPts (stackPts (U ++ [r])) t ∪ A) : ℝ) -
        (M.rank (levelPts (stackPts U) t ∪ A) : ℝ) := by ring
  rw [hcancel]
  obtain ⟨h, hle, hiff, hpts_r⟩ := levelPts_recordPts_eq_take hlen hpair t
  have hu_eq : levelPts (stackPts (U ++ [r])) t ∪ A =
      (levelPts (stackPts U) t ∪ A) ∪ {x : E | x ∈ r.basis.take h} := by
    rw [stackPts_append, stackPts_singleton, levelPts_append, hpts_r]
    ext z; simp only [Set.mem_union]; tauto
  rw [hu_eq, rank_union_take_sub M (levelPts (stackPts U) t ∪ A) r.basis h hle]
  have hsplit : ∀ (d : ℕ) (f : ℕ → ℝ), h ≤ d →
      ∑ j ∈ Finset.range d, (if j < h then f j else 0) = ∑ j ∈ Finset.range h, f j := by
    intro d f hd
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range d).filter (fun j => j < h) = Finset.range h := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [← hsplit r.basis.length _ hle]
  refine Finset.sum_congr rfl (fun j hj_mem => ?_)
  have hj : j < r.basis.length := Finset.mem_range.mp hj_mem
  unfold pointDelta
  simp only [hj, ↓reduceDIte]
  by_cases hjh : j < h
  · have htu : t ≤ r.labels.getD j 0 := (hiff j hj).mp hjh
    simp only [hjh, htu, ↓reduceIte]
  · have hnot : ¬ t ≤ r.labels.getD j 0 := fun htu => hjh ((hiff j hj).mpr htu)
    simp only [hjh, hnot, ↓reduceIte]

lemma pointDelta_empty_eq_one_on_gain {H₀ : List (SavedRecord E ι)}
    {U : List (SavedRecord E ι)} {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H₀ r)
    (hUsub : ∀ p ∈ stackPts U, p ∈ stackPts H₀)
    {j : ℕ} (hj : j < r.basis.length) {t : ℝ} (ht : 0 < t)
    (hlt : ptHeight M (stackPts H₀) r.basis[j] < t)
    (hle : t ≤ r.labels.getD j 0) :
    pointDelta M U r ∅ j t = 1 := by
  unfold pointDelta
  simp only [hj, ↓reduceDIte, hle, ↓reduceIte]
  have hspan_iff := M.adapted_basis_span_iff (stackPts H₀) hstep.2.2.2.2.1 hstep.2.2.2.1 hj ht
  have hnot_cl_H0 : r.basis[j] ∉ M.cl (levelFlat M (stackPts H₀) t ∪ {x : E | x ∈ r.basis.take j}) :=
    fun hm => not_lt_of_ge (hspan_iff.mp hm) hlt
  have hsub : levelPts (stackPts U) t ∪ ∅ ∪ {x : E | x ∈ r.basis.take j} ⊆
      levelFlat M (stackPts H₀) t ∪ {x : E | x ∈ r.basis.take j} := by
    intro x hx
    simp only [Set.union_empty, Set.mem_union] at hx ⊢
    rcases hx with hU | htake
    · exact Or.inl (M.subset_cl _ (levelPts_mono_prefix hUsub t hU))
    · exact Or.inr htake
  have hnot_cl : r.basis[j] ∉ M.cl (levelPts (stackPts U) t ∪ ∅ ∪ {x : E | x ∈ r.basis.take j}) :=
    fun hm => hnot_cl_H0 (M.cl_mono hsub hm)
  rcases M.rank_insert_eq_or_succ r.basis[j]
      (levelPts (stackPts U) t ∪ ∅ ∪ {x : E | x ∈ r.basis.take j}) with heq | hsucc
  · exact (hnot_cl heq).elim
  · rw [hsucc, Nat.cast_add, Nat.cast_one]; ring

lemma marginalJ_empty_ge_rank_gain {L : Finset ℝ} {H₀ U : List (SavedRecord E ι)}
    {r : SavedRecord E ι}
    (hstep : IsValidAdmissionStep M H₀ r)
    (hUsub : ∀ p ∈ stackPts U, p ∈ stackPts H₀)
    (hL_ht : ∀ a ∈ r.heights, a ∈ L)
    (hL_lbl : ∀ (j : ℕ), j < r.basis.length → r.labels.getD j 0 ∈ L) :
    (M.rank r.block : ℝ) * r.gain ≤ marginalJ M L U r ∅ := by
  have hlen := record_labels_length M hstep
  have hpair := record_labels_pairwise M hstep
  rw [marginalJ_eq_stepIntegral_sum_pointDelta M L U hlen hpair ∅]
  have hpt : ∀ t ∈ L, 0 < t →
      (∑ j ∈ Finset.range r.basis.length,
        if hj : j < r.basis.length then
          @ite ℝ (ptHeight M (stackPts H₀) r.basis[j] < t ∧ t ≤ r.labels.getD j 0)
            (Classical.propDecidable _) 1 0
        else 0) ≤
      ∑ j ∈ Finset.range r.basis.length, pointDelta M U r ∅ j t := by
    intro t _ ht
    refine Finset.sum_le_sum (fun j hj_mem => ?_)
    have hj : j < r.basis.length := Finset.mem_range.mp hj_mem
    simp only [hj, ↓reduceDIte]
    by_cases hcond : ptHeight M (stackPts H₀) r.basis[j] < t ∧ t ≤ r.labels.getD j 0
    · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      rw [pointDelta_empty_eq_one_on_gain M hstep hUsub hj ht hcond.1 hcond.2]
    · simp only [hcond, ↓reduceIte]
      exact pointDelta_nonneg M U r ∅ j t
  have hle := stepIntegral_mono L hpt
  rw [stepIntegral_sum] at hle
  have heval : ∑ j ∈ Finset.range r.basis.length,
      stepIntegral L (fun t =>
        if hj : j < r.basis.length then
          @ite ℝ (ptHeight M (stackPts H₀) r.basis[j] < t ∧ t ≤ r.labels.getD j 0)
            (Classical.propDecidable _) 1 0
        else 0) = (M.rank r.block : ℝ) * r.gain := by
    have hterm : ∀ j ∈ Finset.range r.basis.length,
        stepIntegral L (fun t =>
          if hj : j < r.basis.length then
            @ite ℝ (ptHeight M (stackPts H₀) r.basis[j] < t ∧ t ≤ r.labels.getD j 0)
              (Classical.propDecidable _) 1 0
          else 0) = r.gain := by
      intro j hj_mem
      have hj : j < r.basis.length := Finset.mem_range.mp hj_mem
      simp only [hj, ↓reduceDIte]
      have ha_mem : ptHeight M (stackPts H₀) r.basis[j] ∈ L := by
        apply hL_ht
        rw [hstep.2.2.2.2.2.1, List.mem_map]
        exact ⟨r.basis[j], List.getElem_mem hj, rfl⟩
      have hu_eq := record_labels_getD_eq M hstep hj
      have hI := stepIntegral_indicator_Ioc L (M.ptHeight_nonneg (stackPts H₀) r.basis[j])
        (by rw [hu_eq]; linarith [hstep.2.2.1]) (Or.inr ha_mem) (Or.inr (hL_lbl j hj))
      rw [hI, hu_eq]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      record_basis_length M hstep]
  linarith

lemma marginalJ_skip_gap {L : Finset ℝ} {H₀ U : List (SavedRecord E ι)}
    {r : SavedRecord E ι} (A : Set E)
    (hstep : IsValidAdmissionStep M H₀ r)
    (hUsub : ∀ p ∈ stackPts U, p ∈ stackPts H₀)
    (hL_ht : ∀ a ∈ r.heights, a ∈ L)
    (hL_lbl : ∀ (j : ℕ), j < r.basis.length → r.labels.getD j 0 ∈ L)
    (hskip : ¬ reverseScanAccepts M U A r) :
    r.gain ≤ marginalJ M L U r ∅ - marginalJ M L U r A := by
  have hlen := record_labels_length M hstep
  have hpair := record_labels_pairwise M hstep
  unfold reverseScanAccepts at hskip
  push Not at hskip
  obtain ⟨j₀, hj₀, hspanned⟩ := hskip
  rw [marginalJ_eq_stepIntegral_sum_pointDelta M L U hlen hpair ∅,
      marginalJ_eq_stepIntegral_sum_pointDelta M L U hlen hpair A,
      ← stepIntegral_sub]
  have hpt : ∀ t ∈ L, 0 < t →
      @ite ℝ (ptHeight M (stackPts H₀) r.basis[j₀] < t ∧ t ≤ r.labels.getD j₀ 0)
        (Classical.propDecidable _) 1 0 ≤
      (∑ j ∈ Finset.range r.basis.length, pointDelta M U r ∅ j t) -
      (∑ j ∈ Finset.range r.basis.length, pointDelta M U r A j t) := by
    intro t _ ht
    rw [← Finset.sum_sub_distrib]
    have hnonneg : ∀ j ∈ Finset.range r.basis.length,
        0 ≤ pointDelta M U r ∅ j t - pointDelta M U r A j t := fun j _ =>
      sub_nonneg.mpr (pointDelta_diminishing M U r A j t)
    have hsingle : pointDelta M U r ∅ j₀ t - pointDelta M U r A j₀ t ≤
        ∑ j ∈ Finset.range r.basis.length, (pointDelta M U r ∅ j t - pointDelta M U r A j t) :=
      Finset.single_le_sum (f := fun j => pointDelta M U r ∅ j t - pointDelta M U r A j t)
        hnonneg (Finset.mem_range.mpr hj₀)
    by_cases hcond : ptHeight M (stackPts H₀) r.basis[j₀] < t ∧ t ≤ r.labels.getD j₀ 0
    · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      have h1 := pointDelta_empty_eq_one_on_gain M hstep hUsub hj₀ ht hcond.1 hcond.2
      have h0 : pointDelta M U r A j₀ t = 0 := by
        unfold pointDelta
        simp only [hj₀, ↓reduceDIte, hcond.2, ↓reduceIte]
        have hsub : A ∪ levelPts (stackPts U) (r.labels.getD j₀ 0) ∪ {x : E | x ∈ r.basis.take j₀} ⊆
            levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j₀} := by
          intro x hx
          simp only [Set.mem_union] at hx ⊢
          rcases hx with (hA | hU) | htake
          · exact Or.inl (Or.inr hA)
          · exact Or.inl (Or.inl (levelPts_anti (stackPts U) hcond.2 hU))
          · exact Or.inr htake
        have hmem_cl : r.basis[j₀] ∈ M.cl (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j₀}) :=
          M.cl_mono hsub hspanned
        have hreq : M.rank (insert r.basis[j₀] (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j₀})) =
            M.rank (levelPts (stackPts U) t ∪ A ∪ {x : E | x ∈ r.basis.take j₀}) := hmem_cl
        rw [hreq]; ring
      linarith
    · simp only [hcond, ↓reduceIte]
      exact Finset.sum_nonneg hnonneg
  have hle := stepIntegral_mono L hpt
  have ha_mem : ptHeight M (stackPts H₀) r.basis[j₀] ∈ L := by
    apply hL_ht
    rw [hstep.2.2.2.2.2.1, List.mem_map]
    exact ⟨r.basis[j₀], List.getElem_mem hj₀, rfl⟩
  have hu_eq := record_labels_getD_eq M hstep hj₀
  have hI := stepIntegral_indicator_Ioc L (M.ptHeight_nonneg (stackPts H₀) r.basis[j₀])
    (by rw [hu_eq]; linarith [hstep.2.2.1]) (Or.inr ha_mem) (Or.inr (hL_lbl j₀ hj₀))
  linarith

/-- Passing `reverseScanAccepts M U A r` implies that adjoining the listed basis points
    raises rank by `r.basis.length`. For a valid record this equals the block rank and
    adjoining the block gives the same increase. -/
lemma rank_union_basis_of_accepts (U : List (SavedRecord E ι)) (A : Set E)
    {r : SavedRecord E ι} (hacc : reverseScanAccepts M U A r) :
    M.rank (A ∪ {x : E | x ∈ r.basis}) = M.rank A + r.basis.length := by
  have htele := rank_union_take_sub M A r.basis r.basis.length le_rfl
  rw [List.take_length] at htele
  have hsum : ∑ j ∈ Finset.range r.basis.length,
      (if hj : j < r.basis.length then
        (M.rank (insert r.basis[j] (A ∪ {x : E | x ∈ r.basis.take j})) : ℝ) -
          (M.rank (A ∪ {x : E | x ∈ r.basis.take j}) : ℝ)
      else 0) = (r.basis.length : ℝ) := by
    have hterm : ∀ j ∈ Finset.range r.basis.length,
        (if hj : j < r.basis.length then
          (M.rank (insert r.basis[j] (A ∪ {x : E | x ∈ r.basis.take j})) : ℝ) -
            (M.rank (A ∪ {x : E | x ∈ r.basis.take j}) : ℝ)
        else 0) = 1 := by
      intro j hj_mem
      have hj : j < r.basis.length := Finset.mem_range.mp hj_mem
      simp only [hj, ↓reduceDIte]
      have hsub : A ∪ {x : E | x ∈ r.basis.take j} ⊆
          A ∪ levelPts (stackPts U) (r.labels.getD j 0) ∪ {x : E | x ∈ r.basis.take j} := by
        intro x hx; simp only [Set.mem_union] at hx ⊢
        rcases hx with hA | ht
        · exact Or.inl (Or.inl hA)
        · exact Or.inr ht
      have hnot : r.basis[j] ∉ M.cl (A ∪ {x : E | x ∈ r.basis.take j}) :=
        fun hm => hacc j hj (M.cl_mono hsub hm)
      rcases M.rank_insert_eq_or_succ r.basis[j] (A ∪ {x : E | x ∈ r.basis.take j}) with heq | hsucc
      · exact (hnot heq).elim
      · rw [hsucc, Nat.cast_add, Nat.cast_one]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum] at htele
  have hreal : (M.rank (A ∪ {x : E | x ∈ r.basis}) : ℝ) = ((M.rank A + r.basis.length : ℕ) : ℝ) := by
    rw [Nat.cast_add]; linarith
  exact_mod_cast hreal

/-- For a valid admission step with all assigned labels in `L`, passing the guard gives
    Equation `(4)` with `A' = A ∪ {x | x ∈ r.basis}`. -/
theorem potentialJ_take_sub_eq_sum_labels {L : Finset ℝ} {H₀ U : List (SavedRecord E ι)}
    {r : SavedRecord E ι} (A : Set E)
    (hstep : IsValidAdmissionStep M H₀ r)
    (hL_lbl : ∀ (j : ℕ), j < r.basis.length → r.labels.getD j 0 ∈ L)
    (hacc : reverseScanAccepts M U A r) :
    potentialJ M L (U ++ [r]) A - potentialJ M L U (A ∪ {x : E | x ∈ r.basis}) = r.labels.sum := by
  have hlen := record_labels_length M hstep
  have hpair := record_labels_pairwise M hstep
  have hrankA' := rank_union_basis_of_accepts M U A hacc
  unfold potentialJ
  rw [← stepIntegral_sub]
  have hpt : ∀ t ∈ L, 0 < t →
      ((M.rank (levelPts (stackPts (U ++ [r])) t ∪ A) : ℝ) - (M.rank A : ℝ)) -
      ((M.rank (levelPts (stackPts U) t ∪ (A ∪ {x : E | x ∈ r.basis})) : ℝ) -
        (M.rank (A ∪ {x : E | x ∈ r.basis}) : ℝ)) =
      ∑ j ∈ Finset.range r.basis.length,
        @ite ℝ (t ≤ r.labels.getD j 0) (Classical.propDecidable _) 1 0 := by
    intro t _ _
    obtain ⟨h, hle, hiff, hpts_r⟩ := levelPts_recordPts_eq_take hlen hpair t
    set X := levelPts (stackPts U) t ∪ A
    have h1 : levelPts (stackPts (U ++ [r])) t ∪ A = X ∪ {x : E | x ∈ r.basis.take h} := by
      rw [stackPts_append, stackPts_singleton, levelPts_append, hpts_r]
      ext z; simp only [X, Set.mem_union]; tauto
    have h2 : levelPts (stackPts U) t ∪ (A ∪ {x : E | x ∈ r.basis}) =
        X ∪ {x : E | x ∈ r.basis.take r.basis.length} := by
      rw [List.take_length]; ext z; simp only [X, Set.mem_union]; tauto
    have ht1 := rank_union_take_sub M X r.basis h hle
    have ht2 := rank_union_take_sub M X r.basis r.basis.length le_rfl
    -- Difference of sums over range d and range h equals sum over j ∈ [h, d), where every term is 1!
    have hdiff_sum :
        (M.rank (X ∪ {x : E | x ∈ r.basis.take r.basis.length}) : ℝ) -
        (M.rank (X ∪ {x : E | x ∈ r.basis.take h}) : ℝ) =
        ((r.basis.length : ℝ) - (h : ℝ)) := by
      have hsub_eq :
          (M.rank (X ∪ {x : E | x ∈ r.basis.take r.basis.length}) : ℝ) -
          (M.rank (X ∪ {x : E | x ∈ r.basis.take h}) : ℝ) =
          (∑ j ∈ Finset.range r.basis.length,
            if hj : j < r.basis.length then
              (M.rank (insert r.basis[j] (X ∪ {x : E | x ∈ r.basis.take j})) : ℝ) -
                (M.rank (X ∪ {x : E | x ∈ r.basis.take j}) : ℝ)
            else 0) -
          (∑ j ∈ Finset.range h,
            if hj : j < r.basis.length then
              (M.rank (insert r.basis[j] (X ∪ {x : E | x ∈ r.basis.take j})) : ℝ) -
                (M.rank (X ∪ {x : E | x ∈ r.basis.take j}) : ℝ)
            else 0) := by linarith
      rw [hsub_eq]
      let f : ℕ → ℝ := fun j =>
        if hj : j < r.basis.length then
          (M.rank (insert r.basis[j] (X ∪ {x : E | x ∈ r.basis.take j})) : ℝ) -
            (M.rank (X ∪ {x : E | x ∈ r.basis.take j}) : ℝ)
        else 0
      change (∑ j ∈ Finset.range r.basis.length, f j) - (∑ j ∈ Finset.range h, f j) = _
      have hrange_sub : Finset.range h ⊆ Finset.range r.basis.length := Finset.range_mono hle
      rw [← Finset.sum_sdiff hrange_sub, add_sub_cancel_right]
      have hall1 : ∀ j ∈ Finset.range r.basis.length \ Finset.range h, f j = 1 := by
        intro j hj_mem
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj_mem
        have hj : j < r.basis.length := hj_mem.1
        have hnot_jh : ¬ j < h := hj_mem.2
        have hlt_t : r.labels.getD j 0 < t := lt_of_not_ge (fun hle' => hnot_jh ((hiff j hj).mpr hle'))
        have hsub_cl : X ∪ {x : E | x ∈ r.basis.take j} ⊆
            A ∪ levelPts (stackPts U) (r.labels.getD j 0) ∪ {x : E | x ∈ r.basis.take j} := by
          intro x hx
          simp only [X, Set.mem_union] at hx ⊢
          rcases hx with (hU | hA) | htake
          · exact Or.inl (Or.inr (levelPts_anti (stackPts U) (le_of_lt hlt_t) hU))
          · exact Or.inl (Or.inl hA)
          · exact Or.inr htake
        have hnot_cl : r.basis[j] ∉ M.cl (X ∪ {x : E | x ∈ r.basis.take j}) :=
          fun hm => hacc j hj (M.cl_mono hsub_cl hm)
        dsimp only [f]
        simp only [hj, ↓reduceDIte]
        rcases M.rank_insert_eq_or_succ r.basis[j] (X ∪ {x : E | x ∈ r.basis.take j}) with heq | hsucc
        · exact (hnot_cl heq).elim
        · rw [hsucc, Nat.cast_add, Nat.cast_one]; ring
      rw [Finset.sum_congr rfl hall1, Finset.sum_const, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hrange_sub,
        Finset.card_range, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_sub hle]
    have hcount_h : (∑ j ∈ Finset.range r.basis.length,
        @ite ℝ (t ≤ r.labels.getD j 0) (Classical.propDecidable _) 1 0) = (h : ℝ) := by
      have hcongr : ∀ j ∈ Finset.range r.basis.length,
          @ite ℝ (t ≤ r.labels.getD j 0) (Classical.propDecidable _) 1 0 =
          if j < h then (1 : ℝ) else 0 := by
        intro j hj_mem
        have hj : j < r.basis.length := Finset.mem_range.mp hj_mem
        by_cases hjh : j < h
        · have htu : t ≤ r.labels.getD j 0 := (hiff j hj).mp hjh
          simp only [hjh, htu, ↓reduceIte]
        · have hnot : ¬ t ≤ r.labels.getD j 0 := fun htu => hjh ((hiff j hj).mpr htu)
          simp only [hjh, hnot, ↓reduceIte]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_boole]
      have hfilt : (Finset.range r.basis.length).filter (fun j => j < h) = Finset.range h := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.card_range]
    rw [h1, h2, hrankA', Nat.cast_add, hcount_h]
    linarith
  rw [stepIntegral_congr L hpt, stepIntegral_sum]
  have hsum_eq : r.labels.sum = ∑ j ∈ Finset.range r.basis.length, r.labels.getD j 0 := by
    rw [list_sum_eq_sum_range, hlen]
  rw [hsum_eq]
  refine Finset.sum_congr rfl (fun j hj_mem => ?_)
  have hj : j < r.basis.length := Finset.mem_range.mp hj_mem
  have hu_nn : 0 ≤ r.labels.getD j 0 := by
    rw [record_labels_getD_eq M hstep hj]
    linarith [M.ptHeight_nonneg (stackPts H₀) r.basis[j], hstep.2.2.1]
  exact stepIntegral_indicator_le L hu_nn (Or.inr (hL_lbl j hj))

/-- Structural cumulative `∑ (s_e - g_e)` over a reversed unprocessed list `revV`. -/
noncomputable def sumMarginalGapRev (L : Finset ℝ) : List (SavedRecord E ι) → ℝ
  | [] => 0
  | r :: revU => sumMarginalGapRev L revU + (marginalJ M L revU.reverse r ∅ - r.gain)

/-- Cumulative `∑ (s_e - g_e)` over an unprocessed chronological list `V`. -/
noncomputable def sumMarginalGap (L : Finset ℝ) (V : List (SavedRecord E ι)) : ℝ :=
  sumMarginalGapRev M L V.reverse

lemma sumMarginalGap_nil (L : Finset ℝ) : sumMarginalGap M L ([] : List (SavedRecord E ι)) = 0 := rfl

lemma sumMarginalGap_snoc (L : Finset ℝ) (U : List (SavedRecord E ι)) (r : SavedRecord E ι) :
    sumMarginalGap M L (U ++ [r]) = sumMarginalGap M L U + (marginalJ M L U r ∅ - r.gain) := by
  simp [sumMarginalGap, sumMarginalGapRev]

lemma potentialJ_nil (L : Finset ℝ) (A : Set E) :
    potentialJ M L ([] : List (SavedRecord E ι)) A = 0 := by
  unfold potentialJ
  have h0 : ∀ t ∈ L, 0 < t →
      (M.rank (levelPts (stackPts ([] : List (SavedRecord E ι))) t ∪ A) : ℝ) - (M.rank A : ℝ) = 0 := by
    intro t _ _
    have hemp : levelPts (stackPts ([] : List (SavedRecord E ι))) t = ∅ := by
      ext x; simp [levelPts, stackPts]
    rw [hemp, Set.empty_union, sub_self]
  rw [stepIntegral_congr L h0]
  have hzero : ∀ (prev : ℝ) (ts : List ℝ), staircaseSum prev ts (fun _ => (0 : ℝ)) = 0 := by
    intro prev ts; induction ts generalizing prev with
    | nil => rfl
    | cons t rest ih => simp [staircaseSum, ih t]
  exact hzero 0 (posLevels L)

lemma potentialJ_empty_sub_sumMarginalGap (L : Finset ℝ) (R : List (SavedRecord E ι)) :
    potentialJ M L R ∅ - sumMarginalGap M L R = recordGainSum R := by
  induction R using List.reverseRecOn with
  | nil =>
    rw [potentialJ_nil, sumMarginalGap_nil]
    simp [recordGainSum]
  | append_singleton U r ih =>
    rw [sumMarginalGap_snoc]
    have hrec : recordGainSum (U ++ [r]) = recordGainSum U + r.gain := by
      simp [recordGainSum]
    rw [hrec]
    unfold marginalJ
    linarith

/-- Joint invariant maintained by `reverseScanRev`:
    1. Output `T_out` is a sublist of `revV.reverse ++ T`,
    2. `A` tracks `⋃ r ∈ T, {x | x ∈ r.basis}` and `M.rank (⋃ r ∈ T_out, r.block) = ∑ r ∈ T_out, M.rank r.block`,
    3. Potential `Φ = recordWeightSum T + potentialJ M L revV.reverse A - sumMarginalGap M L revV.reverse`
       never decreases (`Φ ≤ recordWeightSum T_out`). -/
lemma reverseScanRev_invariant (L : Finset ℝ) :
    ∀ (revV T : List (SavedRecord E ι)) (A : Set E),
      IsRetainedFromValid M revV.reverse →
      recordBreakpoints revV.reverse ⊆ L →
      A = (⋃ r ∈ T, {x : E | x ∈ r.basis}) →
      M.rank A = (T.map (fun r => M.rank r.block)).sum →
      (∀ r ∈ T, M.IsBasis r.block (@List.toFinset E (Classical.decEq E) r.basis)) →
      let Tout := reverseScanRev M revV T A
      Tout.Sublist (revV.reverse ++ T) ∧
      M.rank (⋃ r ∈ Tout, r.block) = (Tout.map (fun r => M.rank r.block)).sum ∧
      recordWeightSum T + potentialJ M L revV.reverse A - sumMarginalGap M L revV.reverse ≤
        recordWeightSum Tout := by
  intro revV
  induction revV with
  | nil =>
    intro T A _ _ hA hrankA hTbas
    simp only [reverseScanRev, List.reverse_nil, List.nil_append]
    refine ⟨List.Sublist.refl T, ?_, ?_⟩
    · -- Show M.rank (⋃ r ∈ T, r.block) = M.rank (⋃ r ∈ T, {x | x ∈ r.basis}) = M.rank A!
      have hcl_eq : ∀ (S : List (SavedRecord E ι)),
          (∀ r ∈ S, M.IsBasis r.block (@List.toFinset E (Classical.decEq E) r.basis)) →
          M.rank (⋃ r ∈ S, r.block) = M.rank (⋃ r ∈ S, {x : E | x ∈ r.basis}) := by
        intro S
        induction S with
        | nil => intro _; simp
        | cons s ss ihs =>
          intro hSbas
          have hs_bas := hSbas s List.mem_cons_self
          have hss_bas : ∀ r ∈ ss, M.IsBasis r.block (@List.toFinset E (Classical.decEq E) r.basis) :=
            fun r hr => hSbas r (List.mem_cons_of_mem s hr)
          have hu1 : (⋃ r ∈ s :: ss, r.block) = s.block ∪ (⋃ r ∈ ss, r.block) := by
            ext x; simp
          have hu2 : (⋃ r ∈ s :: ss, {x : E | x ∈ r.basis}) =
              ((@List.toFinset E (Classical.decEq E) s.basis : Finset E) : Set E) ∪
                (⋃ r ∈ ss, {x : E | x ∈ r.basis}) := by
            ext x
            simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union, Finset.mem_coe,
              @List.mem_toFinset E (Classical.decEq E) s.basis x, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨r, rfl | hr, hx⟩
              · exact Or.inl hx
              · exact Or.inr ⟨r, hr, hx⟩
            · rintro (hx | ⟨r, hr, hx⟩)
              · exact ⟨s, Or.inl rfl, hx⟩
              · exact ⟨r, Or.inr hr, hx⟩
          rw [hu1, hu2, ← M.rank_union_basis_eq hs_bas]
          rw [Set.union_comm, ← M.rank_cl_union (⋃ r ∈ ss, r.block),
              Set.union_comm ((@List.toFinset E (Classical.decEq E) s.basis : Finset E) : Set E),
              ← M.rank_cl_union (⋃ r ∈ ss, {x : E | x ∈ r.basis})]
          -- Wait: cl(⋃ r ∈ ss, r.block) = cl(⋃ r ∈ ss, {x | x ∈ r.basis})!
          have hsub_ss : (⋃ r ∈ ss, {x : E | x ∈ r.basis}) ⊆ (⋃ r ∈ ss, r.block) := by
            intro x hx
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
            obtain ⟨r, hr, hxb⟩ := hx
            exact ⟨r, hr, (hss_bas r hr).1 ((@List.mem_toFinset E (Classical.decEq E) r.basis x).mpr hxb)⟩
          have hcl_ss := M.cl_eq_of_subset_of_rank_eq hsub_ss (ihs hss_bas).symm
          rw [hcl_ss]
      rw [hcl_eq T hTbas, ← hA, hrankA]
    · rw [potentialJ_nil, sumMarginalGap_nil]; linarith
  | cons r revU ih =>
    intro T A hret hL hA hrankA hTbas
    set U := revU.reverse
    have hV_eq : (r :: revU).reverse = U ++ [r] := by simp [U]
    have hret_U : IsRetainedFromValid M U :=
      isRetainedFromValid_prefix_drop_last M (hV_eq ▸ hret)
    obtain ⟨H₀, hstep, hUsub⟩ := hret U r [] (by simp [hV_eq])
    have hL_U : recordBreakpoints U ⊆ L := by
      intro t ht
      apply hL
      rw [hV_eq]
      unfold recordBreakpoints at ht ⊢
      rcases Finset.mem_union.mp ht with hlbl | hht
      · exact Finset.mem_union_left _ (ptLabels_subset_of_pts_subset
          (stackPts_sublist_subset (List.sublist_append_left U [r])) hlbl)
      · apply Finset.mem_union_right
        rw [@List.mem_toFinset ℝ (Classical.decEq ℝ) _ t, List.mem_flatMap] at hht ⊢
        obtain ⟨r', hr', ha⟩ := hht
        exact ⟨r', List.mem_append_left [r] hr', ha⟩
    have hL_r_ht : ∀ a ∈ r.heights, a ∈ L := fun a ha =>
      hL (mem_recordBreakpoints_of_height (by rw [hV_eq]; exact List.mem_append_right _ List.mem_cons_self) ha)
    have hL_r_lbl : ∀ (j : ℕ), j < r.basis.length → r.labels.getD j 0 ∈ L := fun j hj =>
      hL (mem_recordBreakpoints_of_label
        (by rw [hV_eq]; exact List.mem_append_right _ List.mem_cons_self)
        (record_labels_length M hstep) hj)
    simp only [reverseScanRev, hV_eq]
    rw [sumMarginalGap_snoc]
    by_cases hacc : reverseScanAccepts M U A r
    · have hacc' : reverseScanAccepts M revU.reverse A r := hacc
      simp only [hacc', ↓reduceIte]
      set A' := A ∪ {x : E | x ∈ r.basis}
      have hA' : A' = (⋃ r' ∈ r :: T, {x : E | x ∈ r'.basis}) := by
        dsimp only [A']; rw [hA]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨r', hr', hx⟩ | hx)
          · exact ⟨r', Or.inr hr', hx⟩
          · exact ⟨r, Or.inl rfl, hx⟩
        · rintro ⟨r', rfl | hr', hx⟩
          · exact Or.inr hx
          · exact Or.inl ⟨r', hr', hx⟩
      have hrankA' : M.rank A' = ((r :: T).map (fun r' => M.rank r'.block)).sum := by
        rw [rank_union_basis_of_accepts M U A hacc, hrankA, record_basis_length M hstep]
        simp only [List.map_cons, List.sum_cons]
        omega
      have hTbas' : ∀ r' ∈ r :: T, M.IsBasis r'.block (@List.toFinset E (Classical.decEq E) r'.basis) := by
        intro r' hr'
        simp only [List.mem_cons] at hr'
        rcases hr' with rfl | hT'
        · exact hstep.2.2.2.2.1.2.1
        · exact hTbas r' hT'
      obtain ⟨hsub_out, hpack_out, hphi_out⟩ := ih (r :: T) A' hret_U hL_U hA' hrankA' hTbas'
      have hwt_cons : recordWeightSum (r :: T) = r.weight + recordWeightSum T := by
        simp [recordWeightSum]
      have hEq4 := potentialJ_take_sub_eq_sum_labels M A hstep hL_r_lbl hacc
      have hlbl_sum := record_labels_sum M hstep
      have hse_ge := marginalJ_empty_ge_rank_gain M hstep hUsub hL_r_ht hL_r_lbl
      have hgain_eq : r.weight = r.price + r.gain := by linarith [hstep.2.1]
      refine ⟨by simpa [U, List.append_assoc] using hsub_out, hpack_out, ?_⟩
      linarith
    · have hacc' : ¬ reverseScanAccepts M revU.reverse A r := hacc
      simp only [hacc', ↓reduceIte]
      obtain ⟨hsub_out, hpack_out, hphi_out⟩ := ih T A hret_U hL_U hA hrankA hTbas
      have hsub_full : (reverseScanRev M revU T A).Sublist (U ++ [r] ++ T) := by
        refine hsub_out.trans ?_
        rw [List.append_assoc]
        exact List.Sublist.append (List.Sublist.refl U) (List.Sublist.cons r (List.Sublist.refl T))
      have hgap := marginalJ_skip_gap M A hstep hUsub hL_r_ht hL_r_lbl hacc
      have hmargA : marginalJ M L U r A = potentialJ M L (U ++ [r]) A - potentialJ M L U A := rfl
      refine ⟨hsub_full, hpack_out, ?_⟩
      linarith

/-- **Reverse-Scan Guarantee for Any Retained Subsequence `R`:**
    For any valid admission history `H` and ANY subsequence `R` of `H`, the reverse-scan output
    `T = reverseScan M R` is a sublist of `R`, forms a valid packing (`ρ(⋃_{r ∈ T} B_r) = ∑ ρ(B_r)`),
    and satisfies `w(T) ≥ ∑_{r ∈ R} g_r`. -/
theorem reverseScan_guarantees {H R : List (SavedRecord E ι)}
    (hH : IsValidHistory M H) (hsub : R.Sublist H) :
    let T := reverseScan M R
    T.Sublist R ∧
    M.rank (⋃ r ∈ T, r.block) = (T.map (fun r => M.rank r.block)).sum ∧
    recordGainSum R ≤ recordWeightSum T := by
  have hret := isRetainedFromValid_of_sublist M hH hsub
  have hinv := reverseScanRev_invariant M (recordBreakpoints R) R.reverse [] ∅
    (by simpa using hret) (by simp)
    (by simp) (by simp [M.rank_empty]) (fun _ h => (List.not_mem_nil h).elim)
  simp only [List.reverse_reverse, List.append_nil, recordWeightSum, List.map_nil, List.sum_nil,
    zero_add] at hinv
  rw [potentialJ_empty_sub_sumMarginalGap M (recordBreakpoints R) R] at hinv
  exact hinv

/-- Helper translating a packing of a list of records with distinct IDs in `Fin n` into
    `IsPacking M B Tids` and `recordWeightSum T = ∑ e ∈ Tids, w e`. -/
lemma list_packing_to_finset {n : ℕ} {B : Fin n → Set E} {w : Fin n → ℝ}
    {T : List (SavedRecord E (Fin n))}
    (hnodup : (T.map SavedRecord.id).Nodup)
    (hinfo : ∀ r ∈ T, r.block = B r.id ∧ r.weight = w r.id)
    (hpack : M.rank (⋃ r ∈ T, r.block) = (T.map (fun r => M.rank r.block)).sum) :
    let Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n)) (T.map SavedRecord.id)
    IsPacking M B Tids ∧ recordWeightSum T = ∑ e ∈ Tids, w e := by
  classical
  dsimp only
  set Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n)) (T.map SavedRecord.id)
  have hu : (⋃ e ∈ Tids, B e) = (⋃ r ∈ T, r.block) := by
    ext x
    simp only [Set.mem_iUnion, Tids, @List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _,
      List.mem_map]
    constructor
    · rintro ⟨e, ⟨r, hr, rfl⟩, hx⟩
      exact ⟨r, hr, (hinfo r hr).1.symm ▸ hx⟩
    · rintro ⟨r, hr, hx⟩
      exact ⟨r.id, ⟨r, hr, rfl⟩, (hinfo r hr).1 ▸ hx⟩
  have hTids_eq : Tids = (T.map SavedRecord.id).toFinset := by
    ext x
    unfold Tids
    rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_toFinset]
  have hsum_rk : (∑ e ∈ Tids, M.rank (B e)) = (T.map (fun r => M.rank r.block)).sum := by
    rw [hTids_eq, List.sum_toFinset _ hnodup, List.map_map]
    congr 1
    refine List.map_congr_left (fun r hr => ?_)
    simp only [Function.comp_apply, (hinfo r hr).1]
  have hsum_w : (∑ e ∈ Tids, w e) = recordWeightSum T := by
    rw [hTids_eq, List.sum_toFinset _ hnodup, List.map_map]
    unfold recordWeightSum
    congr 1
    refine List.map_congr_left (fun r hr => ?_)
    simp only [Function.comp_apply, (hinfo r hr).2]
  exact ⟨by unfold IsPacking; rw [hu, hsum_rk, hpack], hsum_w.symm⟩

lemma totalRankGain_le_mul_recordGainSum {H : List (SavedRecord E ι)} (hH : IsValidHistory M H)
    {k : ℕ} (hk : ∀ r ∈ H, M.rank r.block ≤ k) :
    totalRankGain M H ≤ (k : ℝ) * recordGainSum H := by
  induction hH with
  | nil => simp [totalRankGain, recordGainSum]
  | snoc H₀ r hH₀ hstep ih =>
    have hk₀ : ∀ r' ∈ H₀, M.rank r'.block ≤ k := fun r' hr' => hk r' (List.mem_append_left _ hr')
    have hih := ih hk₀
    have hkr : M.rank r.block ≤ k := hk r (by simp)
    have hkr_r : (M.rank r.block : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkr
    have hgain_pos : 0 < r.gain := hstep.2.2.1
    simp only [totalRankGain, recordGainSum, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero] at hih ⊢
    nlinarith

end StreamAndReverseLemmas

/-- **Compared Theorem 2 (Unpruned Fractional Bound)**
    For any finite-rank matroid `M`, any `k ≥ 1`, any `α ≥ 1`, any finite stream of blocks
    `B : Fin n → Set E` with `1 ≤ ρ(B_i) ≤ k`, any weights `w : Fin n → ℝ`, and ANY valid
    deterministic unpruned run `hist` (whichever adapted basis is chosen at each admission; such
    a run exists whenever every `B_i` is modular, and the bound holds even under only local
    modularity on admitted blocks):
    the reverse-scan output `T = reverseScan M (hist (Fin.last n))` gives a valid packing `Tids`
    satisfying `∑ e, w e * x e ≤ α * k * ∑ e ∈ Tids, w e` for EVERY feasible fractional packing `x`. -/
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
      ∑ e : Fin n, w e * x e ≤ α * (k : ℝ) * ∑ e ∈ Tids, w e) := by
  dsimp only
  set H := hist (Fin.last n)
  set T := reverseScan M H
  set Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n)) (T.map SavedRecord.id)
  have hH : IsValidHistory M H := isValidHistory_of_unprunedRun M hrun (Fin.last n)
  obtain ⟨hT_sub, hT_pack, hT_gain⟩ := reverseScan_guarantees M hH (List.Sublist.refl H)
  obtain ⟨hH_nodup, hH_info⟩ := unprunedRun_ids_lt M hrun (Fin.last n)
  have hT_nodup : (T.map SavedRecord.id).Nodup := (hT_sub.map SavedRecord.id).nodup hH_nodup
  have hT_info : ∀ r ∈ T, r.block = B r.id ∧ r.weight = w r.id := fun r hr =>
    ⟨(hH_info r (hT_sub.subset hr)).2.1, (hH_info r (hT_sub.subset hr)).2.2⟩
  obtain ⟨hpack_fin, hwt_fin⟩ := list_packing_to_finset M hT_nodup hT_info hT_pack
  refine ⟨hpack_fin, hwt_fin, fun x hx => ?_⟩
  have hfrac : ∑ e : Fin n, w e * x e ≤ α * totalRankGain M H :=
    fractional_sum_le_alpha_totalRankGain M hα (fun i => (hrank i).1) hrun hx
  refine ⟨hfrac, ?_⟩
  have hW_le : totalRankGain M H ≤ (k : ℝ) * recordGainSum H :=
    totalRankGain_le_mul_recordGainSum M hH (fun r hr => by
      rw [(hH_info r hr).2.1]; exact (hrank r.id).2)
  have hgain_le_T : recordGainSum H ≤ recordWeightSum T := hT_gain
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [← hwt_fin]
  calc ∑ e : Fin n, w e * x e
      ≤ α * totalRankGain M H := hfrac
    _ ≤ α * ((k : ℝ) * recordGainSum H) := mul_le_mul_of_nonneg_left hW_le (by linarith)
    _ ≤ α * ((k : ℝ) * recordWeightSum T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgain_le_T hk_nn) (by linarith)
    _ = α * (k : ℝ) * recordWeightSum T := by ring

/-- **Modular-flat factor-`k` fractional bound at `α = 1` (paired with `gjsAlg2_stack_equivalence_and_conjecture23` in `ScopeAndSharpness.lean` for the loop-free `k`-component Algorithm 2 stack of Conjecture 23, `arXiv:2102.04348v1`):**
    At `α = 1`, for every finite stream of modular flats `B : Fin n → Set E` of rank
    `1 ≤ ρ(B_i) ≤ k`, a valid unpruned run exists and its reverse-scan output yields a packing
    `Tids` within factor `k` of EVERY feasible fractional packing `x`. -/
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
        ∑ e : Fin n, w e * x e ≤ (k : ℝ) * ∑ e ∈ Tids, w e := by
  obtain ⟨hist, hrun⟩ := exists_unprunedRun M B w 1 (le_refl 1) hmod
  obtain ⟨hpack, _, hbound⟩ := unpruned_fractional_approximation M 1 (le_refl 1) B w hrank hist hrun
  refine ⟨hist, hrun, hpack, fun x hx => ?_⟩
  have h := (hbound x hx).2
  linarith

end ModularFlatPacking
