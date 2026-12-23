/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import ModularFlatPacking.Defs
public import ModularFlatPacking.StepIntegral
public import ModularFlatPacking.LocalCriterion
public import ModularFlatPacking.StreamAndReverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Bounded-Memory Exchange-Chain Pruning (Theorem 2)

Formalizes Section 4 of the proof:
- **Unique fundamental circuit (`fundamentalCircuit`)** for any point `b ∈ M.cl I` over an
  independent set `I`, with exact characterization `b ∈ M.cl S ↔ fundamentalCircuit M I b ⊆ S`
  for every subset `S ⊆ I` (`mem_cl_iff_fundamentalCircuit_subset`), exchange independence, and
  **level-closure preservation** under minimum-label tip replacement.
- **Exchange-chain state (`ChainEntry`, `Chain`, `ChainState`)** and single-point / whole-record
  pruning updates preserving:
  1. Tip independence (`chains.length ≤ M.rank Set.univ`),
  2. Exact level-closure equality `levelFlat M tips t = levelFlat M history t` for every `t > 0`,
  3. Exact chain gain telescoping (`∑ gain = tip.label`) and strict `α`-growth along chains,
  4. Storage bound `≤ r * L` whole live records after updates (`≤ r * L + 1` including arrival).
- **Discarded mass bound (`pruned_discarded_mass_le`):** `W_del ≤ α^(-L) * W` at every prefix.
- **Compared Theorem 2 (`pruned_fractional_approximation`):**
  `P ≤ (α * k / (1 - α^(-L))) * w(T)` with storage `≤ r * L` live records (`≤ r * L + 1` during arrival).
- **Sharpness of mass coefficient (`pruning_mass_loss_sharp`):** rank-1 geometric stream
  `1, β, ..., β^L` (`β > α`) attains discarded fraction `β^(-L) → α^(-L)`.
- **Exact `(k + ε)` parameters (`epsilon_approximation_parameters`):**
  `α = 1 + ε / (2k)` and `L = max 1 ⌈log(2(k+ε)/ε) / log α⌉` yield `α k / (1 - α^(-L)) ≤ k + ε`.
-/

@[expose] public section

namespace ModularFlatPacking

open Finset

/-- Unique minimal subset of an independent set `I` spanning `b`:
    all points `y ∈ I` whose removal breaks the span of `b`. -/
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

/-- All entries of a chain (newest-first). -/
def Chain.entries {E ι : Type*} (c : Chain E ι) : List (ChainEntry E ι) :=
  c.tip :: c.older

/-- Retained tail of the last `L` entries of a chain. -/
def Chain.tail {E ι : Type*} (L : ℕ) (c : Chain E ι) : List (ChainEntry E ι) :=
  c.entries.take L

/-- Dropped entries outside the last `L` entries of a chain. -/
def Chain.dropped {E ι : Type*} (L : ℕ) (c : Chain E ι) : List (ChainEntry E ι) :=
  c.entries.drop L

/-- Labeled points of active chain tips. -/
def chainTipPts {E ι : Type*} (chains : List (Chain E ι)) : List (E × ℝ) :=
  chains.map (fun c => (c.tip.pt, c.tip.label))

/-- Set of active tip points. -/
noncomputable def chainTipSet {E ι : Type*} (chains : List (Chain E ι)) : Finset E :=
  @List.toFinset E (Classical.decEq E) (chains.map (fun c => c.tip.pt))

/-- Record IDs represented in the retained `L`-tails across all chains. -/
noncomputable def liveRecordIds {E ι : Type*} (L : ℕ) (chains : List (Chain E ι)) : Finset ι :=
  @List.toFinset ι (Classical.decEq ι)
    (chains.flatMap (fun c => (c.tail L).map ChainEntry.recId))

/-- Subsequence of admitted history `H` currently retained in the `L`-tails of `chains`. -/
noncomputable def liveRecords {E ι : Type*} (L : ℕ) (chains : List (Chain E ι))
    (H : List (SavedRecord E ι)) : List (SavedRecord E ι) :=
  H.filter (fun r => @decide (r.id ∈ liveRecordIds L chains) (Classical.propDecidable _))

/-- Subsequence of admitted history `H` dropped (zero references in the `L`-tails of `chains`). -/
noncomputable def droppedRecords {E ι : Type*} (L : ℕ) (chains : List (Chain E ι))
    (H : List (SavedRecord E ι)) : List (SavedRecord E ι) :=
  H.filter (fun r => !(@decide (r.id ∈ liveRecordIds L chains) (Classical.propDecidable _)))

/-- Structural invariant on a list of chains against threshold `α > 1` and chronological history `H`:
    1. Tips are distinct and independent in `M`.
    2. Tip level closures equal full history level closures at every `t > 0`.
    3. Every chain satisfies exact gain telescoping (`e.gain = e.label - prev.label`) and
       strict `α`-growth (`α * older.label < newer.label`, `0 < oldest.label`).
    4. Every entry in every chain corresponds 1-to-1 with a basis point occurrence of some `r ∈ H`
       (recorded via exact total gain sum AND per-ID gain accounting). -/
def ChainTelescoping {E ι : Type*} (α : ℝ) : List (ChainEntry E ι) → Prop
  | [] => True
  | [e] => 0 < e.label ∧ e.gain = e.label
  | e :: e' :: rest =>
      α * e'.label < e.label ∧ e.gain = e.label - e'.label ∧ ChainTelescoping α (e' :: rest)

/-- One point-occurrence insertion into `chains`: either starts a new chain (if `pt ∉ M.cl tips`)
    or appends to a chain whose tip minimizes `label` inside `fundamentalCircuit M tips pt`. -/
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

/-- A valid pruned run with `α > 1` and tail length `L ≥ 1` on stream `(B, w)`:
    tracks both the full admission history `hist k` and the exchange chains `chains k`, where each
    arrival `i` prices `B i` against the **live** records `liveRecords L (chains i.castSucc) (hist i.castSucc)`! -/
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

section FundamentalCircuit

variable {E : Type*} (M : FiniteRankMatroid E)

/-- Intersection of two subsets of an independent set `I` that both span `b` also spans `b`. -/
lemma mem_cl_inter_of_isIndep [DecidableEq E] {I C₁ C₂ : Finset E} (hI : M.IsIndep I)
    (h1 : C₁ ⊆ I) (h2 : C₂ ⊆ I) {b : E}
    (hb1 : b ∈ M.cl (C₁ : Set E)) (hb2 : b ∈ M.cl (C₂ : Set E)) :
    b ∈ M.cl (((C₁ ∩ C₂ : Finset E) : Set E)) := by
  classical
  have hsub := M.rank_submod (insert b (C₁ : Set E)) (insert b (C₂ : Set E))
  have hu : insert b (C₁ : Set E) ∪ insert b (C₂ : Set E) =
      insert b (((C₁ ∪ C₂ : Finset E) : Set E)) := by
    ext x; simp only [Set.mem_union, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_union]; tauto
  have hi : insert b (C₁ : Set E) ∩ insert b (C₂ : Set E) =
      insert b (((C₁ ∩ C₂ : Finset E) : Set E)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_inter]; tauto
  have hU_ind : M.IsIndep (C₁ ∪ C₂) := M.isIndep_subset (Finset.union_subset h1 h2) hI
  have hI_ind : M.IsIndep (C₁ ∩ C₂) :=
    M.isIndep_subset (Finset.Subset.trans Finset.inter_subset_left h1) hI
  have h1_ind : M.IsIndep C₁ := M.isIndep_subset h1 hI
  have h2_ind : M.IsIndep C₂ := M.isIndep_subset h2 hI
  have hbU : b ∈ M.cl (((C₁ ∪ C₂ : Finset E) : Set E)) :=
    M.cl_mono (Finset.coe_subset.mpr Finset.subset_union_left) hb1
  have hrU : M.rank (insert b (((C₁ ∪ C₂ : Finset E) : Set E))) = (C₁ ∪ C₂).card := by
    rw [hbU, hU_ind]
  have hr1 : M.rank (insert b (C₁ : Set E)) = C₁.card := by rw [hb1, h1_ind]
  have hr2 : M.rank (insert b (C₂ : Set E)) = C₂.card := by rw [hb2, h2_ind]
  rw [hu, hi, hrU, hr1, hr2] at hsub
  have hcard := Finset.card_union_add_card_inter C₁ C₂
  have hmono := M.rank_mono (Set.subset_insert b (((C₁ ∩ C₂ : Finset E) : Set E)))
  show M.rank (insert b (((C₁ ∩ C₂ : Finset E) : Set E))) =
    M.rank (((C₁ ∩ C₂ : Finset E) : Set E))
  have hri : M.rank (((C₁ ∩ C₂ : Finset E) : Set E)) = (C₁ ∩ C₂).card := hI_ind
  omega

lemma FiniteRankMatroid.fundamentalCircuit_subset (I : Finset E) (b : E) :
    M.fundamentalCircuit I b ⊆ I :=
  @Finset.filter_subset E
    (fun y => b ∉ M.cl ((@Finset.erase E (Classical.decEq E) I y : Finset E) : Set E))
    (fun _ => Classical.propDecidable _) I

/-- Exact characterization of the fundamental circuit: for independent `I` spanning `b`,
    `S ⊆ I` spans `b` if and only if `M.fundamentalCircuit I b ⊆ S`. -/
theorem mem_cl_iff_fundamentalCircuit_subset {I : Finset E} (hI : M.IsIndep I) {b : E}
    (hb : b ∈ M.cl (I : Set E)) {S : Finset E} (hSI : S ⊆ I) :
    b ∈ M.cl (S : Set E) ↔ M.fundamentalCircuit I b ⊆ S := by
  classical
  -- First show there exists a minimal-cardinality subset Cmin ⊆ I spanning b, and Cmin = fundamentalCircuit I b!
  let F : Finset (Finset E) := I.powerset.filter (fun T => b ∈ M.cl (T : Set E))
  have hFne : F.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hb⟩⟩
  obtain ⟨Cmin, hCmin_mem, hCmin_le⟩ := Finset.exists_min_image F Finset.card hFne
  have hCmin_sub : Cmin ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hCmin_mem).1
  have hCmin_span : b ∈ M.cl (Cmin : Set E) := (Finset.mem_filter.mp hCmin_mem).2
  have hCmin_eq : Cmin = M.fundamentalCircuit I b := by
    ext y
    unfold FiniteRankMatroid.fundamentalCircuit
    rw [@Finset.mem_filter E
      (fun z => b ∉ M.cl ((@Finset.erase E (Classical.decEq E) I z : Finset E) : Set E))
      (fun _ => Classical.propDecidable _) I y]
    constructor
    · intro hyC
      refine ⟨hCmin_sub hyC, fun hspan_erase => ?_⟩
      have hinter_span := mem_cl_inter_of_isIndep M hI hCmin_sub (Finset.erase_subset y I)
        hCmin_span hspan_erase
      have hinter_eq : Cmin ∩ I.erase y = Cmin.erase y := by
        ext z; simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hzC, hzy, _⟩; exact ⟨hzy, hzC⟩
        · rintro ⟨hzy, hzC⟩; exact ⟨hzC, hzy, hCmin_sub hzC⟩
      rw [hinter_eq] at hinter_span
      have hmem_F : Cmin.erase y ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.Subset.trans (Finset.erase_subset y Cmin) hCmin_sub), hinter_span⟩
      have hle := hCmin_le (Cmin.erase y) hmem_F
      have hlt : (Cmin.erase y).card < Cmin.card := Finset.card_erase_lt_of_mem hyC
      omega
    · rintro ⟨hyI, hnot_erase⟩
      by_contra hyC
      have hsub_erase : Cmin ⊆ I.erase y := by
        intro z hz; exact Finset.mem_erase.mpr ⟨fun hzy => hyC (hzy ▸ hz), hCmin_sub hz⟩
      exact hnot_erase (M.cl_mono (Finset.coe_subset.mpr hsub_erase) hCmin_span)
  constructor
  · intro hbS y hyC
    by_contra hyS
    have hsub_erase : S ⊆ I.erase y := by
      intro z hz; exact Finset.mem_erase.mpr ⟨fun hzy => hyS (hzy ▸ hz), hSI hz⟩
    have hy_not := (@Finset.mem_filter E
      (fun z => b ∉ M.cl ((@Finset.erase E (Classical.decEq E) I z : Finset E) : Set E))
      (fun _ => Classical.propDecidable _) I y).mp hyC
    exact hy_not.2 (M.cl_mono (Finset.coe_subset.mpr hsub_erase) hbS)
  · intro hCsub
    rw [← hCmin_eq] at hCsub
    exact M.cl_mono (Finset.coe_subset.mpr hCsub) hCmin_span

lemma fundamentalCircuit_nonempty {I : Finset E} (hI : M.IsIndep I) {b : E}
    (hb : b ∈ M.cl (I : Set E)) (hnonloop : b ∉ M.cl ∅) :
    (M.fundamentalCircuit I b).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hspan := (mem_cl_iff_fundamentalCircuit_subset M hI hb (Finset.empty_subset I)).mpr
    (by rw [hemp])
  rw [Finset.coe_empty] at hspan
  exact hnonloop hspan

/-- Replacing any element `y ∈ fundamentalCircuit M I b` with `b` preserves independence and
    leaves `y` in the closure of the updated circuit `insert b (C.erase y)`. -/
lemma fundamentalCircuit_exchange [DecidableEq E] {I : Finset E} (hI : M.IsIndep I) {b : E}
    (hb : b ∈ M.cl (I : Set E)) {y : E} (hy : y ∈ M.fundamentalCircuit I b) :
    b ∉ I.erase y ∧
    M.IsIndep (insert b (I.erase y)) ∧
    y ∈ M.cl (((insert b ((M.fundamentalCircuit I b).erase y) : Finset E) : Set E)) := by
  have hy_spec := (@Finset.mem_filter E
    (fun z => b ∉ M.cl ((@Finset.erase E (Classical.decEq E) I z : Finset E) : Set E))
    (fun _ => Classical.propDecidable _) I y).mp hy
  have hnot_cl : b ∉ M.cl ((I.erase y : Finset E) : Set E) := by
    convert hy_spec.2
  have hb_not_mem : b ∉ I.erase y := fun h => hnot_cl (M.subset_cl _ h)
  have herase_ind : M.IsIndep (I.erase y) := M.isIndep_subset (Finset.erase_subset y I) hI
  have hins_ind : M.IsIndep (insert b (I.erase y)) :=
    (M.isIndep_insert_iff herase_ind hb_not_mem).mpr hnot_cl
  -- Now prove y ∈ M.cl (insert b (C.erase y))!
  set C := M.fundamentalCircuit I b
  have hC_sub_I : C ⊆ I := M.fundamentalCircuit_subset I b
  have hC_ind : M.IsIndep C := M.isIndep_subset hC_sub_I hI
  have hC_span : b ∈ M.cl (C : Set E) :=
    (mem_cl_iff_fundamentalCircuit_subset M hI hb hC_sub_I).mpr (Finset.Subset.refl C)
  have hCe_ind : M.IsIndep (C.erase y) := M.isIndep_subset (Finset.erase_subset y C) hC_ind
  have hCe_not_span : b ∉ M.cl ((C.erase y : Finset E) : Set E) := fun h =>
    hnot_cl (M.cl_mono (Finset.coe_subset.mpr (Finset.erase_subset_erase y hC_sub_I)) h)
  have hb_not_Ce : b ∉ C.erase y := fun h => hCe_not_span (M.subset_cl _ h)
  have hins_C_ind : M.IsIndep (insert b (C.erase y)) :=
    (M.isIndep_insert_iff hCe_ind hb_not_Ce).mpr hCe_not_span
  have hsub_ins : ((insert b (C.erase y) : Finset E) : Set E) ⊆ insert b (C : Set E) := by
    rw [Finset.coe_insert]
    exact Set.insert_subset_insert (Finset.coe_subset.mpr (Finset.erase_subset y C))
  have hrank_eq : M.rank ((insert b (C.erase y) : Finset E) : Set E) = M.rank (insert b (C : Set E)) := by
    rw [hins_C_ind, Finset.card_insert_of_notMem hb_not_Ce, hC_span, hC_ind]
    have hcard := Finset.card_erase_add_one hy
    omega
  have hcl_eq := M.cl_eq_of_subset_of_rank_eq hsub_ins hrank_eq
  refine ⟨hb_not_mem, hins_ind, ?_⟩
  rw [hcl_eq]
  exact M.subset_cl _ (Set.mem_insert_of_mem b hy)

end FundamentalCircuit

section ChainInvariants

variable {E ι : Type*} (M : FiniteRankMatroid E)

/-- Exact height characterization against independent active tips: if `b ∈ M.cl tips` and
    `c` is a tip minimizing `label` in `fundamentalCircuit M tips b`, then
    `ptHeight M (chainTipPts chains) b = c.tip.label`. -/
lemma ptHeight_eq_min_circuit_tip {chains : List (Chain E ι)}
    (hnodup : (chains.map (fun c => c.tip.pt)).Nodup)
    (hind : M.IsIndep (chainTipSet chains))
    (hpos_lbl : ∀ c ∈ chains, 0 < c.tip.label)
    {b : E} (hnonloop : b ∉ M.cl ∅) (hb : b ∈ M.cl (chainTipSet chains : Set E))
    {c : Chain E ι} (hc_mem : c ∈ chains)
    (hc_circ : c.tip.pt ∈ M.fundamentalCircuit (chainTipSet chains) b)
    (hc_min : ∀ c' ∈ chains, c'.tip.pt ∈ M.fundamentalCircuit (chainTipSet chains) b →
      c.tip.label ≤ c'.tip.label) :
    ptHeight M (chainTipPts chains) b = c.tip.label := by
  classical
  have htips := chainTipSet chains
  have hiff : ∀ t : ℝ, 0 < t → (b ∈ levelFlat M (chainTipPts chains) t ↔ t ≤ c.tip.label) := by
    intro t _
    -- Express levelPts (chainTipPts chains) t as a finset subset St of chainTipSet chains!
    let St : Finset E := (chains.filter (fun ch => decide (t ≤ ch.tip.label))).map (fun ch => ch.tip.pt) |>.toFinset
    have hSt_sub : St ⊆ chainTipSet chains := by
      intro x hx
      simp only [St, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
      obtain ⟨ch, ⟨hch, _⟩, rfl⟩ := hx
      unfold chainTipSet
      rw [@List.mem_toFinset E (Classical.decEq E) _ _]
      exact List.mem_map.mpr ⟨ch, hch, rfl⟩
    have hSt_eq : (St : Set E) = levelPts (chainTipPts chains) t := by
      ext x
      simp only [St, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq, levelPts, Set.mem_ofPred_eq, chainTipPts]
      constructor
      · rintro ⟨ch, ⟨hch, htch⟩, rfl⟩
        exact ⟨(ch.tip.pt, ch.tip.label), ⟨ch, hch, rfl⟩, htch, rfl⟩
      · rintro ⟨p, hp, htp, rfl⟩
        obtain ⟨ch, hch, rfl⟩ := hp
        exact ⟨ch, ⟨hch, htp⟩, rfl⟩
    unfold levelFlat
    rw [← hSt_eq, mem_cl_iff_fundamentalCircuit_subset M hind hb hSt_sub]
    constructor
    · intro hsub
      have hc_in : c.tip.pt ∈ St := hsub hc_circ
      simp only [St, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hc_in
      obtain ⟨ch, ⟨hch, htch⟩, hpt_eq⟩ := hc_in
      -- Since tip points are Nodup, ch = c (so ch.tip.label = c.tip.label)!
      have hch_eq : ch = c := by
        obtain ⟨i, hi, hget_i⟩ := List.getElem_of_mem hch
        obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem hc_mem
        have hmap_eq : (chains.map (fun q => q.tip.pt))[i]'(by rw [List.length_map]; exact hi) =
            (chains.map (fun q => q.tip.pt))[j]'(by rw [List.length_map]; exact hj) := by
          simp only [List.getElem_map, hget_i, hget_j, hpt_eq]
        have hij := (List.Nodup.getElem_inj_iff hnodup).mp hmap_eq
        rw [← hget_i, ← hget_j]; congr
      rwa [hch_eq] at htch
    · intro htc x hxC
      have hx_tip : x ∈ chainTipSet chains := M.fundamentalCircuit_subset _ _ hxC
      unfold chainTipSet at hx_tip
      rw [@List.mem_toFinset E (Classical.decEq E) _ _] at hx_tip
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hx_tip
      have hle_ch : c.tip.label ≤ ch.tip.label := hc_min ch hch hxC
      simp only [St, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨ch, ⟨hch, le_trans htc hle_ch⟩, rfl⟩
  have hc_pos : 0 < c.tip.label := hpos_lbl c hc_mem
  apply le_antisymm
  · by_cases hpos : 0 < ptHeight M (chainTipPts chains) b
    · have hmem := M.mem_levelFlat_ptHeight_of_pos (chainTipPts chains) hpos
      exact (hiff _ hpos).mp hmem
    · linarith
  · exact (M.mem_levelFlat_iff_le_ptHeight (chainTipPts chains) hnonloop hc_pos).mp
      ((hiff c.tip.label hc_pos).mpr (le_refl _))

/-- Single point insertion preserves tip Nodup, tip independence, positive tip labels,
    `ChainTelescoping α`, AND level closures `levelFlat M (chainTipPts chains') t = levelFlat M ((e.pt, e.label) :: chainTipPts chains) t`! -/
lemma chainPointStep_preserves {α : ℝ} (hα : 1 < α)
    {chains chains' : List (Chain E ι)} {e : ChainEntry E ι}
    (hstep : IsChainPointStep M chains chains' e)
    (hnodup : (chains.map (fun c => c.tip.pt)).Nodup)
    (hind : M.IsIndep (chainTipSet chains))
    (htele : ∀ c ∈ chains, ChainTelescoping α c.entries)
    (he_nonloop : e.pt ∉ M.cl ∅)
    (he_gain : e.gain = e.label - ptHeight M (chainTipPts chains) e.pt)
    (he_growth : α * ptHeight M (chainTipPts chains) e.pt < e.label) :
    (chains'.map (fun c => c.tip.pt)).Nodup ∧
    M.IsIndep (chainTipSet chains') ∧
    (∀ c ∈ chains', ChainTelescoping α c.entries) ∧
    (∀ t : ℝ, 0 < t →
      levelFlat M (chainTipPts chains') t =
      levelFlat M ((e.pt, e.label) :: chainTipPts chains) t) := by
  classical
  have hpos_lbl : ∀ c ∈ chains, 0 < c.tip.label := by
    intro c hc
    have ht := htele c hc
    cases h : c.older with
    | nil =>
      simp only [Chain.entries, h, ChainTelescoping] at ht
      exact ht.1
    | cons e' rest =>
      -- By induction on ChainTelescoping, head label is positive
      have hpos_aux : ∀ l : List (ChainEntry E ι), ChainTelescoping α l →
          ∀ x, l = x :: l.tail → 0 < x.label := by
        intro l
        induction l with
        | nil => intro _ _ h'; cases h'
        | cons a as ih =>
          intro hta x hx
          cases hx
          cases as with
          | nil => exact hta.1
          | cons b bs =>
            have hb_pos := ih hta.2.2 b rfl
            have h1 := hta.1
            nlinarith
      exact hpos_aux c.entries ht c.tip rfl
  rcases hstep with ⟨hnot_cl, rfl⟩ | ⟨hmem_cl, pref, suff, c, hchains_eq, hc_circ, hc_min, rfl⟩
  · -- Case 1: independent new point starts a new chain!
    have hpt_not_tip : e.pt ∉ chainTipSet chains := fun h => hnot_cl (M.subset_cl _ h)
    have hpt_not_map : e.pt ∉ chains.map (fun ch => ch.tip.pt) := fun h =>
      hpt_not_tip ((@List.mem_toFinset E (Classical.decEq E) _ _).mpr h)
    have hnodup' : (({ tip := e, older := [] } :: chains).map (fun ch => ch.tip.pt)).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      exact ⟨hpt_not_map, hnodup⟩
    have hset' : chainTipSet ({ tip := e, older := [] } :: chains) =
        insert e.pt (chainTipSet chains) := by
      ext x
      unfold chainTipSet
      rw [@List.mem_toFinset E (Classical.decEq E) _ _, Finset.mem_insert,
          @List.mem_toFinset E (Classical.decEq E) _ _]
      simp
    have hind' : M.IsIndep (chainTipSet ({ tip := e, older := [] } :: chains)) := by
      rw [hset']
      exact (M.isIndep_insert_iff hind hpt_not_tip).mpr hnot_cl
    -- Since e.pt ∉ M.cl (chainTipSet chains), ptHeight M (chainTipPts chains) e.pt = 0!
    have hht0 : ptHeight M (chainTipPts chains) e.pt = 0 := by
      by_contra hne
      have hpos : 0 < ptHeight M (chainTipPts chains) e.pt :=
        lt_of_le_of_ne (M.ptHeight_nonneg _ _) (Ne.symm hne)
      have hmem := M.mem_levelFlat_ptHeight_of_pos (chainTipPts chains) hpos
      have hsub_tips : levelPts (chainTipPts chains) (ptHeight M (chainTipPts chains) e.pt) ⊆
          (chainTipSet chains : Set E) := by
        rintro x ⟨p, hp, _, rfl⟩
        obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hp
        exact (@List.mem_toFinset E (Classical.decEq E) _ _).mpr (List.mem_map.mpr ⟨ch, hch, rfl⟩)
      exact hnot_cl (M.cl_mono hsub_tips hmem)
    have htele' : ∀ ch ∈ ({ tip := e, older := ([] : List (ChainEntry E ι)) } :: chains),
        ChainTelescoping α ch.entries := by
      intro ch hch
      simp only [List.mem_cons] at hch
      rcases hch with rfl | hmem
      · simp only [Chain.entries, ChainTelescoping]
        rw [hht0] at he_gain he_growth
        exact ⟨by linarith, by linarith⟩
      · exact htele ch hmem
    refine ⟨hnodup', hind', htele', fun t _ => ?_⟩
    simp [chainTipPts]
  · -- Case 2: dependent point replaces minimum-label tip `c` in its fundamental circuit!
    have hc_mem : c ∈ chains := by rw [hchains_eq]; simp
    have hht_eq : ptHeight M (chainTipPts chains) e.pt = c.tip.label :=
      ptHeight_eq_min_circuit_tip M hnodup hind hpos_lbl he_nonloop hmem_cl hc_mem hc_circ hc_min
    have hex := fundamentalCircuit_exchange M hind hmem_cl hc_circ
    have htips_erase : chainTipSet (pref ++ suff) = (chainTipSet chains).erase c.tip.pt := by
      ext x
      unfold chainTipSet
      rw [@List.mem_toFinset E (Classical.decEq E) _ _, Finset.mem_erase,
          @List.mem_toFinset E (Classical.decEq E) _ _, hchains_eq]
      rw [hchains_eq, List.map_append, List.map_cons, List.nodup_append] at hnodup
      have hnodup_c := List.nodup_cons.mp hnodup.2.1
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      constructor
      · rintro (hp | hs)
        · refine ⟨?_, Or.inl hp⟩
          intro hxc; subst hxc
          exact hnodup.2.2 _ hp _ (List.mem_cons_self) rfl
        · refine ⟨?_, Or.inr (Or.inr hs)⟩
          intro hxc; subst hxc
          exact hnodup_c.1 hs
      · rintro ⟨hxc, hp | rfl | hs⟩
        · exact Or.inl hp
        · exact (hxc rfl).elim
        · exact Or.inr hs
    have hset' : chainTipSet (pref ++ { tip := e, older := c.tip :: c.older } :: suff) =
        insert e.pt ((chainTipSet chains).erase c.tip.pt) := by
      rw [← htips_erase]
      ext x
      unfold chainTipSet
      rw [@List.mem_toFinset E (Classical.decEq E) _ _, Finset.mem_insert,
          @List.mem_toFinset E (Classical.decEq E) _ _]
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      tauto
    have hind' : M.IsIndep (chainTipSet (pref ++ { tip := e, older := c.tip :: c.older } :: suff)) := by
      rw [hset']; exact hex.2.1
    have hnodup' : ((pref ++ { tip := e, older := c.tip :: c.older } :: suff).map
        (fun ch => ch.tip.pt)).Nodup := by
      have hnot_ps : e.pt ∉ (pref ++ suff).map (fun ch => ch.tip.pt) := by
        intro hm
        have hm' : e.pt ∈ chainTipSet (pref ++ suff) :=
          (@List.mem_toFinset E (Classical.decEq E) _ _).mpr hm
        rw [htips_erase] at hm'
        exact hex.1 hm'
      rw [hchains_eq, List.map_append, List.map_cons] at hnodup
      have hnodup_ps : (pref.map (fun ch => ch.tip.pt) ++ suff.map (fun ch => ch.tip.pt)).Nodup := by
        rw [List.nodup_append] at hnodup ⊢
        refine ⟨hnodup.1, (List.nodup_cons.mp hnodup.2.1).2, fun a ha b hb =>
          hnodup.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
      rw [List.map_append, List.map_cons, List.nodup_append]
      rw [List.nodup_append] at hnodup_ps
      rw [List.map_append, List.mem_append] at hnot_ps
      push Not at hnot_ps
      refine ⟨hnodup_ps.1, List.nodup_cons.mpr ⟨hnot_ps.2, hnodup_ps.2.1⟩, fun a ha b hb => ?_⟩
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hbs
      · intro h; exact hnot_ps.1 (h ▸ ha)
      · exact hnodup_ps.2.2 a ha b hbs
    have htele' : ∀ ch ∈ pref ++ { tip := e, older := c.tip :: c.older } :: suff,
        ChainTelescoping α ch.entries := by
      intro ch hch
      simp only [List.mem_append, List.mem_cons] at hch
      rcases hch with hp | rfl | hs
      · exact htele ch (by rw [hchains_eq]; simp [hp])
      · simp only [Chain.entries, ChainTelescoping]
        rw [hht_eq] at he_gain he_growth
        exact ⟨he_growth, he_gain, htele c hc_mem⟩
      · exact htele ch (by rw [hchains_eq]; simp [hs])
    refine ⟨hnodup', hind', htele', fun t _ => ?_⟩
    -- Prove levelFlat M (chainTipPts chains') t = levelFlat M ((e.pt, e.label) :: chainTipPts chains) t!
    have hsub_lr : levelPts (chainTipPts (pref ++ { tip := e, older := c.tip :: c.older } :: suff)) t ⊆
        levelPts ((e.pt, e.label) :: chainTipPts chains) t := by
      rintro x ⟨p, hp, htp, rfl⟩
      rw [chainTipPts, List.mem_map] at hp
      obtain ⟨ch, hch, rfl⟩ := hp
      simp only [List.mem_append, List.mem_cons] at hch
      rcases hch with hp | rfl | hs
      · exact ⟨(ch.tip.pt, ch.tip.label), List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨ch, by rw [hchains_eq]; simp [hp], rfl⟩), htp, rfl⟩
      · exact ⟨(e.pt, e.label), List.mem_cons_self, htp, rfl⟩
      · exact ⟨(ch.tip.pt, ch.tip.label), List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨ch, by rw [hchains_eq]; simp [hs], rfl⟩), htp, rfl⟩
    apply Set.Subset.antisymm (M.cl_mono hsub_lr)
    -- For the reverse inclusion, show every point in levelPts ((e.pt, e.label) :: chainTipPts chains) t
    -- belongs to levelFlat M (chainTipPts chains') t!
    have hrev : levelPts ((e.pt, e.label) :: chainTipPts chains) t ⊆
        levelFlat M (chainTipPts (pref ++ { tip := e, older := c.tip :: c.older } :: suff)) t := by
      rintro x ⟨p, hp, htp, rfl⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp_old
      · apply M.subset_cl
        exact ⟨(e.pt, e.label), List.mem_map.mpr
          ⟨{ tip := e, older := c.tip :: c.older }, by simp, rfl⟩, htp, rfl⟩
      · rw [chainTipPts, List.mem_map] at hp_old
        obtain ⟨ch, hch, rfl⟩ := hp_old
        rw [hchains_eq, List.mem_append, List.mem_cons] at hch
        rcases hch with hp | heq_ch | hs
        · apply M.subset_cl
          exact ⟨(ch.tip.pt, ch.tip.label), List.mem_map.mpr ⟨ch, by simp [hp], rfl⟩, htp, rfl⟩
        · -- Here ch = c, so x = c.tip.pt and t ≤ c.tip.label!
          -- Every element of insert e.pt ((fundamentalCircuit M tips e.pt).erase c.tip.pt) has label ≥ t!
          rw [heq_ch] at htp ⊢
          have hcirc_sub : ((insert e.pt ((M.fundamentalCircuit (chainTipSet chains) e.pt).erase c.tip.pt) : Finset E) : Set E) ⊆
              levelPts (chainTipPts (pref ++ { tip := e, older := c.tip :: c.older } :: suff)) t := by
            intro z hz
            rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hz
            rcases hz with rfl | ⟨hzc, hzC⟩
            · have he_ge : c.tip.label ≤ e.label := by
                have hcpos := hpos_lbl c hc_mem
                rw [hht_eq] at he_growth; nlinarith
              exact ⟨(e.pt, e.label), List.mem_map.mpr
                ⟨{ tip := e, older := c.tip :: c.older }, by simp, rfl⟩, le_trans htp he_ge, rfl⟩
            · have hz_tip : z ∈ chainTipSet chains := M.fundamentalCircuit_subset _ _ hzC
              unfold chainTipSet at hz_tip
              rw [@List.mem_toFinset E (Classical.decEq E) _ _] at hz_tip
              obtain ⟨ch', hch', rfl⟩ := List.mem_map.mp hz_tip
              have hle_ch' : c.tip.label ≤ ch'.tip.label := hc_min ch' hch' hzC
              rw [hchains_eq, List.mem_append, List.mem_cons] at hch'
              rcases hch' with hp' | heq' | hs'
              · exact ⟨(ch'.tip.pt, ch'.tip.label), List.mem_map.mpr ⟨ch', by simp [hp'], rfl⟩,
                  le_trans htp hle_ch', rfl⟩
              · exact (hzc (congrArg (fun q => q.tip.pt) heq')).elim
              · exact ⟨(ch'.tip.pt, ch'.tip.label), List.mem_map.mpr ⟨ch', by simp [hs'], rfl⟩,
                  le_trans htp hle_ch', rfl⟩
          exact M.cl_mono hcirc_sub hex.2.2
        · apply M.subset_cl
          exact ⟨(ch.tip.pt, ch.tip.label), List.mem_map.mpr ⟨ch, by simp [hs], rfl⟩, htp, rfl⟩
    calc levelFlat M ((e.pt, e.label) :: chainTipPts chains) t
        ⊆ M.cl (levelFlat M (chainTipPts (pref ++ { tip := e, older := c.tip :: c.older } :: suff)) t) :=
          M.cl_mono hrev
      _ = levelFlat M (chainTipPts (pref ++ { tip := e, older := c.tip :: c.older } :: suff)) t :=
          M.cl_idem _

/-- Existence of a valid `IsChainPointStep` for any non-loop entry `e` and independent tips. -/
lemma exists_chainPointStep {chains : List (Chain E ι)}
    (hind : M.IsIndep (chainTipSet chains)) {e : ChainEntry E ι} (hnonloop : e.pt ∉ M.cl ∅) :
    ∃ chains' : List (Chain E ι), IsChainPointStep M chains chains' e := by
  classical
  by_cases hmem : e.pt ∈ M.cl (chainTipSet chains : Set E)
  · -- Filter chains whose tip lies in fundamentalCircuit M (chainTipSet chains) e.pt (nonempty!)
    let C := M.fundamentalCircuit (chainTipSet chains) e.pt
    have hCne : C.Nonempty := fundamentalCircuit_nonempty M hind hmem hnonloop
    let cand : Finset (Chain E ι) := chains.toFinset.filter (fun ch => ch.tip.pt ∈ C)
    have hcand_ne : cand.Nonempty := by
      obtain ⟨x, hxC⟩ := hCne
      have hx_tip : x ∈ chainTipSet chains := M.fundamentalCircuit_subset _ _ hxC
      unfold chainTipSet at hx_tip
      rw [@List.mem_toFinset E (Classical.decEq E) _ _] at hx_tip
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hx_tip
      exact ⟨ch, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hch, hxC⟩⟩
    obtain ⟨c, hc_cand, hc_min⟩ := Finset.exists_min_image cand (fun ch => ch.tip.label) hcand_ne
    have hc_mem : c ∈ chains := List.mem_toFinset.mp (Finset.mem_filter.mp hc_cand).1
    have hc_circ : c.tip.pt ∈ C := (Finset.mem_filter.mp hc_cand).2
    obtain ⟨pref, suff, hsplit⟩ := List.append_of_mem hc_mem
    refine ⟨pref ++ { tip := e, older := c.tip :: c.older } :: suff, Or.inr ⟨hmem, pref, suff, c,
      hsplit, hc_circ, fun c' hc' hc'_circ => ?_, rfl⟩⟩
    exact hc_min c' (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc', hc'_circ⟩)
  · exact ⟨{ tip := e, older := [] } :: chains, Or.inl ⟨hmem, rfl⟩⟩

/-! ### Chain Gain Telescoping and Geometric Tail Bound (`W_del ≤ α^(-L) W`) -/

lemma chain_entries_gain_sum {α : ℝ} :
    ∀ l : List (ChainEntry E ι), ChainTelescoping α l →
      (l.map ChainEntry.gain).sum = match l with | [] => 0 | e :: _ => e.label := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons e rest ih =>
    intro ht
    cases rest with
    | nil => simp [ht.2]
    | cons e' rest' =>
      simp only [List.map_cons, List.sum_cons]
      have hih := ih ht.2.2
      simp only [List.map_cons, List.sum_cons] at hih
      linarith [ht.2.1]

lemma chain_drop_label_le {α : ℝ} (hα : 1 < α) :
    ∀ (k : ℕ) (l : List (ChainEntry E ι)), ChainTelescoping α l →
      (match l.drop k with | [] => (0 : ℝ) | e :: _ => e.label) ≤
      (α ^ k)⁻¹ * (match l with | [] => (0 : ℝ) | e :: _ => e.label) := by
  intro k
  induction k with
  | zero =>
    intro l _
    simp only [List.drop_zero, pow_zero, inv_one, one_mul]
    exact le_refl _
  | succ k ih =>
    intro l ht
    cases l with
    | nil => simp
    | cons e rest =>
      cases rest with
      | nil =>
        simp only [List.drop_succ_cons, List.drop_nil]
        have hpos : 0 ≤ e.label := le_of_lt ht.1
        have hinv : 0 ≤ (α ^ (k + 1))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
        exact mul_nonneg hinv hpos
      | cons e' rest' =>
        simp only [List.drop_succ_cons]
        have hih := ih (e' :: rest') ht.2.2
        have hstep : α * e'.label < e.label := ht.1
        have hα_pos : 0 < α := by linarith
        have hpow_pos : 0 < α ^ k := pow_pos hα_pos k
        have h1 : (α ^ k)⁻¹ * e'.label ≤ (α ^ (k + 1))⁻¹ * e.label := by
          rw [pow_succ, mul_inv, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hpow_pos))
          rw [le_inv_mul_iff₀ hα_pos]
          linarith
        exact le_trans hih h1

lemma chainTelescoping_drop {α : ℝ} :
    ∀ (k : ℕ) (l : List (ChainEntry E ι)), ChainTelescoping α l →
      ChainTelescoping α (l.drop k) := by
  intro k
  induction k with
  | zero => intro l h; simpa using h
  | succ k ih =>
    intro l h
    cases l with
    | nil => simp [ChainTelescoping]
    | cons e rest =>
      cases rest with
      | nil => simp [ChainTelescoping]
      | cons e' rest' =>
        simp only [List.drop_succ_cons]
        exact ih (e' :: rest') h.2.2

/-- On every single chain satisfying `ChainTelescoping α` (`α > 1`), the sum of gains outside the
    `L`-tail is at most `α^(-L)` times the total sum of gains on that chain. -/
lemma chain_dropped_gain_le {α : ℝ} (hα : 1 < α) (L : ℕ) (c : Chain E ι)
    (ht : ChainTelescoping α c.entries) :
    ((c.dropped L).map ChainEntry.gain).sum ≤
      (α ^ L)⁻¹ * (c.entries.map ChainEntry.gain).sum := by
  unfold Chain.dropped
  rw [chain_entries_gain_sum (c.entries.drop L) (chainTelescoping_drop L c.entries ht),
      chain_entries_gain_sum c.entries ht]
  exact chain_drop_label_le hα L c.entries ht

/-- Storage bound: the number of distinct live record IDs in the `L`-tails of `chains` is at most
    `M.rank Set.univ * L` (`r * L`). -/
theorem liveRecordIds_card_le (L : ℕ) {chains : List (Chain E ι)}
    (hnodup : (chains.map (fun c => c.tip.pt)).Nodup)
    (hind : M.IsIndep (chainTipSet chains)) :
    (liveRecordIds L chains).card ≤ M.rank Set.univ * L := by
  classical
  have hchains_le : chains.length ≤ M.rank Set.univ := by
    have hcard : (chainTipSet chains).card = chains.length := by
      unfold chainTipSet
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    rw [← hcard, ← hind]
    exact M.rank_mono (Set.subset_univ _)
  have hflat_le : (chains.flatMap (fun c => (c.tail L).map ChainEntry.recId)).length ≤
      chains.length * L := by
    clear hchains_le hnodup hind
    induction chains with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      have htail : (c.tail L).length ≤ L := List.length_take_le L c.entries
      have hmul : (cs.length + 1) * L = cs.length * L + L := Nat.succ_mul cs.length L
      omega
  calc (liveRecordIds L chains).card
      ≤ (chains.flatMap (fun c => (c.tail L).map ChainEntry.recId)).length :=
        List.toFinset_card_le _
    _ ≤ chains.length * L := hflat_le
    _ ≤ M.rank Set.univ * L := Nat.mul_le_mul_right L hchains_le

/-- Storage bound including one arriving record: at most `M.rank Set.univ * L + 1` records. -/
theorem liveRecordIds_insert_card_le [DecidableEq ι] (L : ℕ) {chains : List (Chain E ι)}
    (hnodup : (chains.map (fun c => c.tip.pt)).Nodup)
    (hind : M.IsIndep (chainTipSet chains)) (incoming : ι) :
    (insert incoming (liveRecordIds L chains)).card ≤ M.rank Set.univ * L + 1 := by
  calc (insert incoming (liveRecordIds L chains)).card
      ≤ (liveRecordIds L chains).card + 1 := Finset.card_insert_le _ _
    _ ≤ M.rank Set.univ * L + 1 := Nat.add_le_add_right (liveRecordIds_card_le M L hnodup hind) 1

/-- Multi-step invariant tracking how every entry in `chains` accounts for the full history `H`:
    all entries in `chains` equal a permutation of `H.flatMap recordChainEntries`! -/
lemma chainPointStep_entries_perm {chains chains' : List (Chain E ι)} {e : ChainEntry E ι}
    (hstep : IsChainPointStep M chains chains' e) :
    (chains'.flatMap Chain.entries).Perm (e :: chains.flatMap Chain.entries) := by
  rcases hstep with ⟨_, rfl⟩ | ⟨_, pref, suff, c, rfl, _, _, rfl⟩
  · simp [Chain.entries]
  · simp only [List.flatMap_append, List.flatMap_cons, Chain.entries]
    have h1 : (pref.flatMap Chain.entries ++ ((e :: c.tip :: c.older) ++ suff.flatMap Chain.entries)).Perm
        ((e :: c.tip :: c.older) ++ (pref.flatMap Chain.entries ++ suff.flatMap Chain.entries)) :=
      List.perm_append_comm.trans
        (by rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)
    have h2 : (pref.flatMap Chain.entries ++ ((c.tip :: c.older) ++ suff.flatMap Chain.entries)).Perm
        ((c.tip :: c.older) ++ (pref.flatMap Chain.entries ++ suff.flatMap Chain.entries)) :=
      List.perm_append_comm.trans
        (by rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)
    exact h1.trans (List.Perm.cons e h2.symm)

lemma chainBatchStep_entries_perm {chains chains' : List (Chain E ι)} {es : List (ChainEntry E ι)}
    (hbatch : IsChainBatchStep M chains es chains') :
    (chains'.flatMap Chain.entries).Perm (es ++ chains.flatMap Chain.entries) := by
  induction hbatch with
  | nil _ => exact List.Perm.refl _
  | cons c₀ c₁ c₂ e es h1 _ ih =>
    have hp1 := chainPointStep_entries_perm M h1
    have h2 : (es ++ c₁.flatMap Chain.entries).Perm (es ++ (e :: c₀.flatMap Chain.entries)) :=
      List.Perm.append_left es hp1
    have h3 : (es ++ (e :: c₀.flatMap Chain.entries)).Perm (e :: (es ++ c₀.flatMap Chain.entries)) :=
      List.perm_middle
    exact ih.trans (h2.trans h3)

/-- Helper: processing an adapted record's basis entries through `IsChainBatchStep` preserves all
    chain invariants AND keeps `levelFlat M (chainTipPts chains') t = levelFlat M (stackPts (H ++ [r])) t`! -/
lemma chainBatchStep_of_record {α : ℝ} (hα : 1 < α)
    {H : List (SavedRecord E ι)} {chains chains' : List (Chain E ι)} {r : SavedRecord E ι}
    (hnodup : (chains.map (fun c => c.tip.pt)).Nodup)
    (hind : M.IsIndep (chainTipSet chains))
    (htele : ∀ c ∈ chains, ChainTelescoping α c.entries)
    (hflat_eq : ∀ t : ℝ, 0 < t → levelFlat M (chainTipPts chains) t = levelFlat M (stackPts H) t)
    (hstep : IsValidAdmissionStep M H r)
    (hpass : r.weight > α * r.price)
    (hbatch : IsChainBatchStep M chains (recordChainEntries r) chains') :
    (chains'.map (fun c => c.tip.pt)).Nodup ∧
    M.IsIndep (chainTipSet chains') ∧
    (∀ c ∈ chains', ChainTelescoping α c.entries) ∧
    (∀ t : ℝ, 0 < t →
      levelFlat M (chainTipPts chains') t = levelFlat M (stackPts (H ++ [r])) t) := by
  -- Prove generalized invariant for suffix k..d of r.basis using Equation (1) (`adapted_basis_span_iff`)!
  have hlen := record_labels_length M hstep
  have hhts_sum := record_heights_sum M hstep
  have hP := stackPts H
  have hnonloop : ∀ (j : ℕ) (hj : j < r.basis.length), r.basis[j] ∉ M.cl ∅ := fun j hj =>
    M.not_mem_cl_empty_of_isIndep hstep.2.2.2.2.1.2.1.2.1
      ((@List.mem_toFinset E (Classical.decEq E) r.basis _).mpr (List.getElem_mem hj))
  -- Each height a_j ≤ r.price, so a_j + r.gain > α * a_j!
  have ha_le_price : ∀ (j : ℕ) (hj : j < r.basis.length),
      ptHeight M (stackPts H) r.basis[j] ≤ r.price := by
    intro j hj
    rw [← hhts_sum, hstep.2.2.2.2.2.1]
    have hmem : ptHeight M (stackPts H) r.basis[j] ∈ r.basis.map (ptHeight M (stackPts H)) :=
      List.mem_map.mpr ⟨r.basis[j], List.getElem_mem hj, rfl⟩
    exact List.single_le_sum (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact M.ptHeight_nonneg _ y) _ hmem
  have hstep_entries : ∀ (k : ℕ) (hk : k ≤ r.basis.length)
      (ch_k ch_end : List (Chain E ι)),
      (ch_k.map (fun c => c.tip.pt)).Nodup →
      M.IsIndep (chainTipSet ch_k) →
      (∀ c ∈ ch_k, ChainTelescoping α c.entries) →
      (∀ t : ℝ, 0 < t →
        levelFlat M (chainTipPts ch_k) t =
          levelFlat M (((r.basis.zip r.labels).take k) ++ stackPts H) t) →
      IsChainBatchStep M ch_k ((recordChainEntries r).drop k) ch_end →
      (ch_end.map (fun c => c.tip.pt)).Nodup ∧
      M.IsIndep (chainTipSet ch_end) ∧
      (∀ c ∈ ch_end, ChainTelescoping α c.entries) ∧
      (∀ t : ℝ, 0 < t →
        levelFlat M (chainTipPts ch_end) t =
          levelFlat M (recordPts r ++ stackPts H) t) := by
    -- Induction on d - k
    suffices ∀ (rem k : ℕ), r.basis.length - k = rem → k ≤ r.basis.length →
        ∀ (ch_k ch_end : List (Chain E ι)),
          (ch_k.map (fun c => c.tip.pt)).Nodup →
          M.IsIndep (chainTipSet ch_k) →
          (∀ c ∈ ch_k, ChainTelescoping α c.entries) →
          (∀ t : ℝ, 0 < t →
            levelFlat M (chainTipPts ch_k) t =
              levelFlat M (((r.basis.zip r.labels).take k) ++ stackPts H) t) →
          IsChainBatchStep M ch_k ((recordChainEntries r).drop k) ch_end →
          (ch_end.map (fun c => c.tip.pt)).Nodup ∧
          M.IsIndep (chainTipSet ch_end) ∧
          (∀ c ∈ ch_end, ChainTelescoping α c.entries) ∧
          (∀ t : ℝ, 0 < t →
            levelFlat M (chainTipPts ch_end) t =
              levelFlat M (recordPts r ++ stackPts H) t) from
      fun k hk => this (r.basis.length - k) k rfl hk
    intro rem
    induction rem with
    | zero =>
      intro k hrem hk ch_k ch_end hnd hi ht hfl hbat
      have hk_eq : k = r.basis.length := by omega
      subst hk_eq
      have hlen_ent : (recordChainEntries r).length = r.basis.length := by
        simp [recordChainEntries, List.length_zip, hlen]
      have hdrop : (recordChainEntries r).drop r.basis.length = [] :=
        List.drop_eq_nil_iff.mpr (by omega)
      rw [hdrop] at hbat
      cases hbat
      refine ⟨hnd, hi, ht, fun t htpos => ?_⟩
      rw [hfl t htpos]
      have htk : (r.basis.zip r.labels).take r.basis.length = recordPts r := by
        unfold recordPts
        exact List.take_of_length_le (by rw [List.length_zip, hlen, Nat.min_self])
      rw [htk]
    | succ rem ih =>
      intro k hrem hk ch_k ch_end hnd hi ht hfl hbat
      have hk_lt : k < r.basis.length := by omega
      have hlen_ent : (recordChainEntries r).length = r.basis.length := by
        simp [recordChainEntries, List.length_zip, hlen]
      have hdrop_eq : (recordChainEntries r).drop k =
          (recordChainEntries r)[k]'(by omega) :: (recordChainEntries r).drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop_eq] at hbat
      cases hbat with
      | cons _ ch₁ _ _ _ hpt_step hbat_rest =>
        set ek := (recordChainEntries r)[k]'(by omega)
        have hek_pt : ek.pt = r.basis[k] := by
          simp [ek, recordChainEntries, List.getElem_zip]
        have hek_lbl : ek.label = ptHeight M (stackPts H) r.basis[k] + r.gain := by
          simp only [ek, recordChainEntries, List.getElem_map, List.getElem_zip]
          rw [← list_getD_eq_getElem r.labels 0 (by omega)]
          exact record_labels_getD_eq M hstep hk_lt
        have hek_gain : ek.gain = r.gain := by
          simp [ek, recordChainEntries]
        -- Show ptHeight M (chainTipPts ch_k) ek.pt = ptHeight M (stackPts H) r.basis[k] using Equation (1)!
        have hht_eq : ptHeight M (chainTipPts ch_k) ek.pt = ptHeight M (stackPts H) r.basis[k] := by
          rw [hek_pt]
          have hnl := hnonloop k hk_lt
          have hiff_t : ∀ t : ℝ, 0 < t →
              (r.basis[k] ∈ levelFlat M (chainTipPts ch_k) t ↔
                t ≤ ptHeight M (stackPts H) r.basis[k]) := by
            intro t htpos
            rw [hfl t htpos]
            constructor
            · intro hm
              have hsub_cl : levelPts (((r.basis.zip r.labels).take k) ++ stackPts H) t ⊆
                  levelFlat M (stackPts H) t ∪ {x : E | x ∈ r.basis.take k} := by
                rintro z ⟨p, hp, htp, rfl⟩
                rw [List.mem_append] at hp
                rcases hp with htk | hH
                · right
                  obtain ⟨j, hj_tk, hget⟩ := List.getElem_of_mem htk
                  rw [List.length_take, List.length_zip, hlen, Nat.min_self] at hj_tk
                  have hjk : j < k := lt_of_lt_of_le hj_tk (Nat.min_le_left _ _)
                  have hjb : j < r.basis.length := lt_trans hjk hk_lt
                  rw [List.getElem_take, List.getElem_zip] at hget
                  have hp1 : p.1 = r.basis[j] := by rw [← hget]
                  rw [hp1]
                  have hj_len : j < (r.basis.take k).length := by rw [List.length_take]; omega
                  have hm' := List.getElem_mem hj_len
                  rwa [List.getElem_take] at hm'
                · exact Or.inl (M.subset_cl _ ⟨p, hH, htp, rfl⟩)
              have hm2 := M.cl_mono hsub_cl hm
              exact (M.adapted_basis_span_iff (stackPts H) hstep.2.2.2.2.1 hstep.2.2.2.1 hk_lt htpos).mp hm2
            · intro hle
              have hmH := (M.mem_levelFlat_iff_le_ptHeight (stackPts H) hnl htpos).mpr hle
              exact M.levelFlat_mono_prefix (fun p hp => List.mem_append_right _ hp) t hmH
          apply le_antisymm
          · by_cases hpos : 0 < ptHeight M (chainTipPts ch_k) r.basis[k]
            · exact (hiff_t _ hpos).mp (M.mem_levelFlat_ptHeight_of_pos _ hpos)
            · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg _ _)
          · by_cases hpos : 0 < ptHeight M (stackPts H) r.basis[k]
            · exact (M.mem_levelFlat_iff_le_ptHeight _ hnl hpos).mp ((hiff_t _ hpos).mpr (le_refl _))
            · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg _ _)
        have hgain_eq : ek.gain = ek.label - ptHeight M (chainTipPts ch_k) ek.pt := by
          rw [hht_eq, hek_lbl, hek_gain]; ring
        have hgrowth : α * ptHeight M (chainTipPts ch_k) ek.pt < ek.label := by
          rw [hht_eq, hek_lbl]
          have ha_le := ha_le_price k hk_lt
          have hg_eq : r.gain = r.weight - r.price := hstep.2.1
          nlinarith
        obtain ⟨hnd₁, hi₁, ht₁, hfl₁⟩ := chainPointStep_preserves M hα hpt_step hnd hi ht
          (hek_pt ▸ hnonloop k hk_lt) hgain_eq hgrowth
        refine ih (k + 1) (by omega) (by omega) ch₁ ch_end hnd₁ hi₁ ht₁ (fun t htpos => ?_) hbat_rest
        rw [hfl₁ t htpos]
        -- Rewrite levelFlat M ((ek.pt, ek.label) :: chainTipPts ch_k) t using hfl!
        have hcl_ins : ∀ (P₁ P₂ : List (E × ℝ)) (q : E × ℝ),
            levelFlat M P₁ t = levelFlat M P₂ t →
            levelFlat M (q :: P₁) t = levelFlat M (q :: P₂) t := by
          intro P₁ P₂ q hEq
          have hpts_cons : ∀ (Q : List (E × ℝ)),
              levelPts (q :: Q) t = (if t ≤ q.2 then {q.1} else ∅) ∪ levelPts Q t := by
            intro Q
            ext z
            by_cases hq : t ≤ q.2
            · simp only [hq, ↓reduceIte, levelPts, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union,
                Set.mem_singleton_iff]
              constructor
              · rintro ⟨p, rfl | hpQ, htp, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨p, hpQ, htp, rfl⟩
              · rintro (rfl | ⟨p, hpQ, htp, rfl⟩)
                · exact ⟨q, Or.inl rfl, hq, rfl⟩
                · exact ⟨p, Or.inr hpQ, htp, rfl⟩
            · simp only [hq, ↓reduceIte, Set.empty_union, levelPts, Set.mem_ofPred_eq, List.mem_cons]
              constructor
              · rintro ⟨p, rfl | hpQ, htp, rfl⟩
                · exact (hq htp).elim
                · exact ⟨p, hpQ, htp, rfl⟩
              · rintro ⟨p, hpQ, htp, rfl⟩
                exact ⟨p, Or.inr hpQ, htp, rfl⟩
          unfold levelFlat at hEq ⊢
          rw [hpts_cons P₁, hpts_cons P₂, ← M.cl_union_cl_right, hEq, M.cl_union_cl_right]
        rw [hcl_ins _ _ (ek.pt, ek.label) (hfl t htpos)]
        -- Show levelPts ((ek.pt, ek.label) :: ((r.basis.zip r.labels).take k ++ stackPts H)) t
        --    = levelPts ((r.basis.zip r.labels).take (k + 1) ++ stackPts H) t!
        have htk1 : (r.basis.zip r.labels).take (k + 1) =
            (r.basis.zip r.labels).take k ++ [(ek.pt, ek.label)] := by
          have hk_zip : k < (r.basis.zip r.labels).length := by
            rw [List.length_zip, hlen, Nat.min_self]; exact hk_lt
          rw [List.take_succ_eq_append_getElem hk_zip]
          congr 1; congr 1
          rw [List.getElem_zip]
          exact Prod.ext hek_pt.symm (by
            rw [hek_lbl, ← record_labels_getD_eq M hstep hk_lt,
                list_getD_eq_getElem r.labels 0 (by omega)])
        unfold levelFlat
        congr 1
        rw [htk1]
        ext z
        simp only [levelPts, Set.mem_ofPred_eq, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false]
        constructor
        · rintro ⟨p, hp | (htk | hH), htp, rfl⟩
          · exact ⟨p, Or.inl (Or.inr hp), htp, rfl⟩
          · exact ⟨p, Or.inl (Or.inl htk), htp, rfl⟩
          · exact ⟨p, Or.inr hH, htp, rfl⟩
        · rintro ⟨p, (htk | hp) | hH, htp, rfl⟩
          · exact ⟨p, Or.inr (Or.inl htk), htp, rfl⟩
          · exact ⟨p, Or.inl hp, htp, rfl⟩
          · exact ⟨p, Or.inr (Or.inr hH), htp, rfl⟩
  have hres := hstep_entries 0 (Nat.zero_le _) chains chains' hnodup hind htele
    (fun t ht => by simpa using hflat_eq t ht) (by simpa using hbatch)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, fun t ht => ?_⟩
  rw [hres.2.2.2 t ht]
  unfold levelFlat
  congr 1
  rw [stackPts_append, stackPts_singleton, levelPts_append, levelPts_append, Set.union_comm]

/-- Helper: because `chainTipPts chains ⊆ stackPts (liveRecords L chains H) ⊆ stackPts H`
    (for `L ≥ 1`), when `levelFlat M (chainTipPts chains) t = levelFlat M (stackPts H) t` for all `t > 0`,
    `levelFlat M (stackPts (liveRecords L chains H)) t = levelFlat M (stackPts H) t` as well! -/
lemma levelFlat_liveRecords_eq_history {L : ℕ} (hL : 1 ≤ L)
    {chains : List (Chain E ι)} {H : List (SavedRecord E ι)}
    (hflat_tip : ∀ t : ℝ, 0 < t → levelFlat M (chainTipPts chains) t = levelFlat M (stackPts H) t)
    (htip_in_H : ∀ c ∈ chains, ∃ r ∈ H, r.id = c.tip.recId ∧ (c.tip.pt, c.tip.label) ∈ recordPts r)
    (t : ℝ) (ht : 0 < t) :
    levelFlat M (stackPts (liveRecords L chains H)) t = levelFlat M (stackPts H) t := by
  apply Set.Subset.antisymm
  · exact M.levelFlat_mono_prefix
      (stackPts_sublist_subset (List.filter_sublist)) t
  · rw [← hflat_tip t ht]
    refine M.levelFlat_mono_prefix (fun p hp => ?_) t
    obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hrH, hrid, hpr⟩ := htip_in_H c hc_mem
    have hlive_id : r.id ∈ liveRecordIds L chains := by
      unfold liveRecordIds
      rw [@List.mem_toFinset ι (Classical.decEq ι) _ _, List.mem_flatMap]
      refine ⟨c, hc_mem, List.mem_map.mpr ⟨c.tip, ?_, hrid.symm⟩⟩
      unfold Chain.tail Chain.entries
      cases L with
      | zero => omega
      | succ L' => simp
    have hr_live : r ∈ liveRecords L chains H := by
      unfold liveRecords
      rw [List.mem_filter]
      exact ⟨hrH, by simp [hlive_id]⟩
    simp only [stackPts, List.mem_flatMap]
    exact ⟨r, hr_live, hpr⟩

/-- Full prefix invariant of a pruned run (`α > 1`, `L ≥ 1`): at EVERY prefix `k : Fin (n + 1)`:
    1. `chains k` has Nodup independent tips and satisfies `ChainTelescoping α`,
    2. `levelFlat M (chainTipPts (chains k)) t = levelFlat M (stackPts (hist k)) t` for all `t > 0`,
    3. `hist k` is a valid unpruned history (every step is valid against the FULL history too!),
    4. All entries in `chains k` are a permutation of `(hist k).flatMap recordChainEntries`. -/
theorem prunedRun_invariants {n : ℕ} {B : Fin n → Set E} {w : Fin n → ℝ} {α : ℝ} (hα : 1 < α)
    {L : ℕ} (hL : 1 ≤ L)
    {hist : Fin (n + 1) → List (SavedRecord E (Fin n))}
    {chains : Fin (n + 1) → List (Chain E (Fin n))}
    (hrun : IsPrunedRun M B w α L hist chains) :
    (∀ k : Fin (n + 1),
      ((chains k).map (fun c => c.tip.pt)).Nodup ∧
      M.IsIndep (chainTipSet (chains k)) ∧
      (∀ c ∈ chains k, ChainTelescoping α c.entries) ∧
      (∀ t : ℝ, 0 < t →
        levelFlat M (chainTipPts (chains k)) t = levelFlat M (stackPts (hist k)) t) ∧
      ((chains k).flatMap Chain.entries).Perm ((hist k).flatMap recordChainEntries)) ∧
    IsUnprunedRun M B w α hist := by
  have hinv : ∀ k : Fin (n + 1),
      ((chains k).map (fun c => c.tip.pt)).Nodup ∧
      M.IsIndep (chainTipSet (chains k)) ∧
      (∀ c ∈ chains k, ChainTelescoping α c.entries) ∧
      (∀ t : ℝ, 0 < t →
        levelFlat M (chainTipPts (chains k)) t = levelFlat M (stackPts (hist k)) t) ∧
      ((chains k).flatMap Chain.entries).Perm ((hist k).flatMap recordChainEntries) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [hrun.1, hrun.2.1]
      refine ⟨List.nodup_nil, M.isIndep_empty, fun _ h => (List.not_mem_nil h).elim,
        fun _ _ => rfl, List.Perm.refl _⟩
    | succ i ih =>
      obtain ⟨hnd, hi, ht, hfl, hperm⟩ := ih
      set H := hist i.castSucc
      set Ch := chains i.castSucc
      set live := liveRecords L Ch H
      -- Every tip of Ch is an entry of H.flatMap recordChainEntries, hence belongs to some r ∈ H!
      have htip_in_H : ∀ c ∈ Ch, ∃ r ∈ H, r.id = c.tip.recId ∧ (c.tip.pt, c.tip.label) ∈ recordPts r := by
        intro c hc
        have hmem_ch : c.tip ∈ Ch.flatMap Chain.entries :=
          List.mem_flatMap.mpr ⟨c, hc, by simp [Chain.entries]⟩
        have hmem_H := hperm.subset hmem_ch
        rw [List.mem_flatMap] at hmem_H
        obtain ⟨r, hrH, hmem_r⟩ := hmem_H
        unfold recordChainEntries at hmem_r
        rw [List.mem_map] at hmem_r
        obtain ⟨p, hp_zip, hp_eq⟩ := hmem_r
        refine ⟨r, hrH, ?_, ?_⟩
        · rw [← hp_eq]
        · have hp_pt : p = (c.tip.pt, c.tip.label) := by rw [← hp_eq]
          rw [← hp_pt]; exact hp_zip
      have hlive_fl : ∀ t : ℝ, 0 < t →
          levelFlat M (stackPts live) t = levelFlat M (stackPts H) t :=
        levelFlat_liveRecords_eq_history M hL hfl htip_in_H
      have hlive_price : flatPrice M (stackPts live) (B i) = flatPrice M (stackPts H) (B i) := by
        have hsub : ptLabels (stackPts live) ⊆ ptLabels (stackPts H) :=
          ptLabels_subset_of_pts_subset (stackPts_sublist_subset List.filter_sublist)
        rw [← M.flatPrice_eq_stepIntegral_superset (stackPts live) (B i) hsub]
        unfold flatPrice
        exact stepIntegral_congr _ (fun t _ htpos => by rw [hlive_fl t htpos])
      by_cases hpass : w i > α * flatPrice M (stackPts live) (B i)
      · obtain ⟨r, hHsucc, hid, hblk, hwt, hstep_live, hbatch⟩ := (hrun.2.2 i).1 hpass
        -- Translate IsValidAdmissionStep M live r → IsValidAdmissionStep M H r using hlive_fl!
        have hpt_ht_eq : ∀ x : E, x ∉ M.cl ∅ →
            ptHeight M (stackPts live) x = ptHeight M (stackPts H) x := by
          intro x hnl
          apply le_antisymm
          · by_cases hpos : 0 < ptHeight M (stackPts live) x
            · have hm := M.mem_levelFlat_ptHeight_of_pos (stackPts live) hpos
              rw [hlive_fl _ hpos] at hm
              exact (M.mem_levelFlat_iff_le_ptHeight (stackPts H) hnl hpos).mp hm
            · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg _ _)
          · by_cases hpos : 0 < ptHeight M (stackPts H) x
            · have hm := M.mem_levelFlat_ptHeight_of_pos (stackPts H) hpos
              rw [← hlive_fl _ hpos] at hm
              exact (M.mem_levelFlat_iff_le_ptHeight (stackPts live) hnl hpos).mp hm
            · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg _ _)
        have hstep_H : IsValidAdmissionStep M H r := by
          rcases hstep_live with ⟨hpr, hgn, hgnpos, hloc, hbas, hhts, hlbls⟩
          have hbas_nl : ∀ x ∈ r.basis, x ∉ M.cl ∅ := fun x hx =>
            M.not_mem_cl_empty_of_isIndep hbas.2.1.2.1
              ((@List.mem_toFinset E (Classical.decEq E) r.basis x).mpr hx)
          have hhts_H : r.heights = r.basis.map (ptHeight M (stackPts H)) := by
            rw [hhts]; exact List.map_congr_left (fun x hx => hpt_ht_eq x (hbas_nl x hx))
          have hlbls_H : r.labels = r.basis.map (fun x => ptHeight M (stackPts H) x + r.gain) := by
            rw [hlbls]; exact List.map_congr_left (fun x hx => by rw [hpt_ht_eq x (hbas_nl x hx)])
          have hpair_H : r.basis.Pairwise (fun x y => ptHeight M (stackPts H) y ≤ ptHeight M (stackPts H) x) := by
            have h1 := List.pairwise_iff_getElem.mp hbas.2.2.1
            rw [List.pairwise_iff_getElem]
            intro a b ha hb hab
            rw [← hpt_ht_eq _ (hbas_nl _ (List.getElem_mem ha)),
                ← hpt_ht_eq _ (hbas_nl _ (List.getElem_mem hb))]
            exact h1 a b ha hb hab
          refine ⟨by rw [hpr, hblk, hlive_price, ← hblk], hgn, hgnpos,
            fun t htpos => by rw [← hlive_fl t htpos]; exact hloc t htpos,
            ⟨hbas.1, hbas.2.1, hpair_H,
             fun t htpos => by rw [← hlive_fl t htpos]; exact hbas.2.2.2 t htpos⟩,
            hhts_H, hlbls_H⟩
        have hpass_r : r.weight > α * r.price := by
          rw [hwt, hstep_live.1, hblk]; exact hpass
        obtain ⟨hnd', hi', ht', hfl'⟩ := chainBatchStep_of_record M hα hnd hi ht hfl hstep_H hpass_r hbatch
        have hperm' : ((chains i.succ).flatMap Chain.entries).Perm
            ((hist i.succ).flatMap recordChainEntries) := by
          rw [hHsucc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hp1 := chainBatchStep_entries_perm M hbatch
          exact hp1.trans ((List.Perm.append_left _ hperm).trans List.perm_append_comm)
        rw [← hHsucc] at hfl'
        exact ⟨hnd', hi', ht', hfl', hperm'⟩
      · obtain ⟨hHsucc, hChsucc⟩ := (hrun.2.2 i).2 hpass
        rw [hHsucc, hChsucc]
        exact ⟨hnd, hi, ht, hfl, hperm⟩
  refine ⟨hinv, hrun.1, fun i => ?_⟩
  obtain ⟨_, _, _, hfl, hperm⟩ := hinv i.castSucc
  set H := hist i.castSucc
  set Ch := chains i.castSucc
  set live := liveRecords L Ch H
  have htip_in_H : ∀ c ∈ Ch, ∃ r ∈ H, r.id = c.tip.recId ∧ (c.tip.pt, c.tip.label) ∈ recordPts r := by
    intro c hc
    have hmem_H := hperm.subset (List.mem_flatMap.mpr ⟨c, hc, show c.tip ∈ c.entries by simp [Chain.entries]⟩)
    rw [List.mem_flatMap] at hmem_H
    obtain ⟨r, hrH, hmem_r⟩ := hmem_H
    unfold recordChainEntries at hmem_r
    rw [List.mem_map] at hmem_r
    obtain ⟨p, hp_zip, hp_eq⟩ := hmem_r
    exact ⟨r, hrH, by rw [← hp_eq], by
      have hp_pt : p = (c.tip.pt, c.tip.label) := by rw [← hp_eq]
      rwa [← hp_pt]⟩
  have hlive_fl : ∀ t : ℝ, 0 < t → levelFlat M (stackPts live) t = levelFlat M (stackPts H) t :=
    levelFlat_liveRecords_eq_history M hL hfl htip_in_H
  have hlive_price : flatPrice M (stackPts live) (B i) = flatPrice M (stackPts H) (B i) := by
    have hsub : ptLabels (stackPts live) ⊆ ptLabels (stackPts H) :=
      ptLabels_subset_of_pts_subset (stackPts_sublist_subset List.filter_sublist)
    rw [← M.flatPrice_eq_stepIntegral_superset (stackPts live) (B i) hsub]
    unfold flatPrice
    exact stepIntegral_congr _ (fun t _ htpos => by rw [hlive_fl t htpos])
  constructor
  · intro hpassH
    have hpassL : w i > α * flatPrice M (stackPts live) (B i) := by rwa [hlive_price]
    obtain ⟨r, hHsucc, hid, hblk, hwt, hstep_live, _⟩ := (hrun.2.2 i).1 hpassL
    have hpt_ht_eq : ∀ x : E, x ∉ M.cl ∅ →
        ptHeight M (stackPts live) x = ptHeight M (stackPts H) x := by
      intro x hnl
      apply le_antisymm
      · by_cases hpos : 0 < ptHeight M (stackPts live) x
        · have hm := M.mem_levelFlat_ptHeight_of_pos (stackPts live) hpos
          rw [hlive_fl _ hpos] at hm
          exact (M.mem_levelFlat_iff_le_ptHeight (stackPts H) hnl hpos).mp hm
        · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg _ _)
      · by_cases hpos : 0 < ptHeight M (stackPts H) x
        · have hm := M.mem_levelFlat_ptHeight_of_pos (stackPts H) hpos
          rw [← hlive_fl _ hpos] at hm
          exact (M.mem_levelFlat_iff_le_ptHeight (stackPts live) hnl hpos).mp hm
        · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg _ _)
    rcases hstep_live with ⟨hpr, hgn, hgnpos, hloc, hbas, hhts, hlbls⟩
    have hbas_nl : ∀ x ∈ r.basis, x ∉ M.cl ∅ := fun x hx =>
      M.not_mem_cl_empty_of_isIndep hbas.2.1.2.1
        ((@List.mem_toFinset E (Classical.decEq E) r.basis x).mpr hx)
    have hpair_H : r.basis.Pairwise (fun x y => ptHeight M (stackPts H) y ≤ ptHeight M (stackPts H) x) := by
      have h1 := List.pairwise_iff_getElem.mp hbas.2.2.1
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [← hpt_ht_eq _ (hbas_nl _ (List.getElem_mem ha)),
          ← hpt_ht_eq _ (hbas_nl _ (List.getElem_mem hb))]
      exact h1 a b ha hb hab
    exact ⟨r, hHsucc, hid, hblk, hwt,
      by rw [hpr, hblk, hlive_price, ← hblk], hgn, hgnpos,
      fun t htpos => by rw [← hlive_fl t htpos]; exact hloc t htpos,
      ⟨hbas.1, hbas.2.1, hpair_H,
       fun t htpos => by rw [← hlive_fl t htpos]; exact hbas.2.2.2 t htpos⟩,
      by rw [hhts]; exact List.map_congr_left (fun x hx => hpt_ht_eq x (hbas_nl x hx)),
      by rw [hlbls]; exact List.map_congr_left (fun x hx => by rw [hpt_ht_eq x (hbas_nl x hx)])⟩
  · intro hfailH
    have hfailL : ¬ (w i > α * flatPrice M (stackPts live) (B i)) := by rwa [hlive_price]
    exact ((hrun.2.2 i).2 hfailL).1

/-- **Discarded Mass Bound (`W_del ≤ α^(-L) * W`):**
    At every prefix `k` of a valid pruned run (`α > 1`, `L ≥ 1`), the rank-weighted gain of
    dropped records is at most `(α ^ L)⁻¹` times the total rank-weighted gain `W` of all admissions. -/
theorem pruned_discarded_mass_le {n : ℕ} {B : Fin n → Set E} {w : Fin n → ℝ}
    {α : ℝ} (hα : 1 < α) {L : ℕ} (hL : 1 ≤ L)
    {hist : Fin (n + 1) → List (SavedRecord E (Fin n))}
    {chains : Fin (n + 1) → List (Chain E (Fin n))}
    (hrun : IsPrunedRun M B w α L hist chains) (k : Fin (n + 1)) :
    totalRankGain M (droppedRecords L (chains k) (hist k)) ≤
      (α ^ L)⁻¹ * totalRankGain M (hist k) := by
  obtain ⟨hinv, hunpruned⟩ := prunedRun_invariants M hα hL hrun
  obtain ⟨_, _, htele, _, hperm⟩ := hinv k
  set H := hist k
  set Ch := chains k
  have hH : IsValidHistory M H := isValidHistory_of_unprunedRun M hunpruned k
  -- Helper: for any record r in a valid history H, (recordChainEntries r).map gain sums to rank(r.block) * r.gain!
  have hr_sum : ∀ r ∈ H, ((recordChainEntries r).map ChainEntry.gain).sum =
      (M.rank r.block : ℝ) * r.gain := by
    intro r hr
    obtain ⟨U, V, hsplit⟩ := List.append_of_mem hr
    obtain ⟨H₀, hstep, _⟩ := isRetainedFromValid_of_sublist M hH (List.Sublist.refl H) U r V hsplit
    have hlen_l := record_labels_length M hstep
    have hlen_b := record_basis_length M hstep
    have hlen_e : (recordChainEntries r).length = M.rank r.block := by
      simp [recordChainEntries, List.length_zip, hlen_l, hlen_b]
    have hmap_const : (recordChainEntries r).map ChainEntry.gain =
        List.replicate (recordChainEntries r).length r.gain := by
      apply List.ext_getElem
      · simp
      · intro j hj1 _
        simp [recordChainEntries]
    rw [hmap_const, List.sum_replicate, nsmul_eq_mul, hlen_e]
  -- Total sum of gains over all entries in Ch equals totalRankGain M H!
  have hW_eq : ((Ch.flatMap Chain.entries).map ChainEntry.gain).sum = totalRankGain M H := by
    rw [(hperm.map ChainEntry.gain).sum_eq]
    have hflat : ∀ (S : List (SavedRecord E (Fin n))),
        (∀ r ∈ S, ((recordChainEntries r).map ChainEntry.gain).sum = (M.rank r.block : ℝ) * r.gain) →
        ((S.flatMap recordChainEntries).map ChainEntry.gain).sum = totalRankGain M S := by
      intro S
      induction S with
      | nil => intro _; simp [totalRankGain]
      | cons r rs ih =>
        intro hS
        simp only [List.flatMap_cons, List.map_append, List.sum_append]
        unfold totalRankGain at ih ⊢
        simp only [List.map_cons, List.sum_cons]
        rw [hS r List.mem_cons_self, ih (fun r' hr' => hS r' (List.mem_cons_of_mem r hr'))]
    exact hflat H hr_sum
  -- Sum of gains over entries with recId ∉ liveRecordIds L Ch equals totalRankGain M (droppedRecords L Ch H)!
  let isDrop : ChainEntry E (Fin n) → Bool :=
    fun e => !(@decide (e.recId ∈ liveRecordIds L Ch) (Classical.propDecidable _))
  have hdrop_eq : (((Ch.flatMap Chain.entries).filter isDrop).map ChainEntry.gain).sum =
      totalRankGain M (droppedRecords L Ch H) := by
    have hpf := (hperm.filter isDrop).map ChainEntry.gain
    rw [hpf.sum_eq]
    have hflat_drop : ∀ (S : List (SavedRecord E (Fin n))),
        (∀ r ∈ S, ((recordChainEntries r).map ChainEntry.gain).sum = (M.rank r.block : ℝ) * r.gain) →
        (((S.flatMap recordChainEntries).filter isDrop).map ChainEntry.gain).sum =
          totalRankGain M (droppedRecords L Ch S) := by
      intro S
      induction S with
      | nil => intro _; simp [droppedRecords, totalRankGain]
      | cons r rs ih =>
        intro hS
        unfold droppedRecords
        simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append,
          List.filter_cons]
        have hrec_filt : (recordChainEntries r).filter isDrop =
            if !(@decide (r.id ∈ liveRecordIds L Ch) (Classical.propDecidable _))
            then recordChainEntries r else [] := by
          split_ifs with hd
          · exact List.filter_eq_self.mpr (fun e he => by
              unfold recordChainEntries at he
              rw [List.mem_map] at he
              obtain ⟨p, _, rfl⟩ := he
              exact hd)
          · exact List.filter_eq_nil_iff.mpr (fun e he => by
              unfold recordChainEntries at he
              rw [List.mem_map] at he
              obtain ⟨p, _, rfl⟩ := he
              exact hd)
        rw [hrec_filt]
        have hih := ih (fun r' hr' => hS r' (List.mem_cons_of_mem r hr'))
        unfold droppedRecords at hih
        rw [hih]
        split_ifs with hd
        · simp only [totalRankGain, List.map_cons, List.sum_cons]
          rw [hS r List.mem_cons_self]
        · simp
    exact hflat_drop H hr_sum
  -- On EVERY chain c ∈ Ch, every entry of c.tail L has recId ∈ liveRecordIds L Ch (so isDrop = false)!
  -- Hence (c.entries.filter isDrop) = (c.dropped L).filter isDrop, and its gain sum ≤ (c.dropped L).map gain sum!
  have hgain_nonneg : ∀ e ∈ Ch.flatMap Chain.entries, 0 ≤ e.gain := by
    intro e he
    have hm := hperm.subset he
    rw [List.mem_flatMap] at hm
    obtain ⟨r, hrH, her⟩ := hm
    obtain ⟨U, V, hsplit⟩ := List.append_of_mem hrH
    obtain ⟨H₀, hstep, _⟩ := isRetainedFromValid_of_sublist M hH (List.Sublist.refl H) U r V hsplit
    unfold recordChainEntries at her
    rw [List.mem_map] at her
    obtain ⟨p, _, rfl⟩ := her
    exact le_of_lt hstep.2.2.1
  have hsum_drop_le :
      (((Ch.flatMap Chain.entries).filter isDrop).map ChainEntry.gain).sum ≤
      ((Ch.flatMap (Chain.dropped L)).map ChainEntry.gain).sum := by
    have hchain_le : ∀ (cs : List (Chain E (Fin n))),
        (∀ c ∈ cs, c ∈ Ch) →
        (((cs.flatMap Chain.entries).filter isDrop).map ChainEntry.gain).sum ≤
        ((cs.flatMap (Chain.dropped L)).map ChainEntry.gain).sum := by
      intro cs
      induction cs with
      | nil => intro _; simp
      | cons c rest ih =>
        intro hcs
        have hcCh : c ∈ Ch := hcs c List.mem_cons_self
        simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append]
        have hih := ih (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))
        -- Split c.entries = c.tail L ++ c.dropped L
        have hsplit_c : c.entries = c.tail L ++ c.dropped L := (List.take_append_drop L c.entries).symm
        have htail_nil : (c.tail L).filter isDrop = [] := by
          refine List.filter_eq_nil_iff.mpr (fun e he => ?_)
          have hid_live : e.recId ∈ liveRecordIds L Ch := by
            unfold liveRecordIds
            rw [@List.mem_toFinset (Fin n) (Classical.decEq (Fin n)) _ _, List.mem_flatMap]
            exact ⟨c, hcCh, List.mem_map.mpr ⟨e, he, rfl⟩⟩
          simp [isDrop, hid_live]
        have hfilt_le : (((c.dropped L).filter isDrop).map ChainEntry.gain).sum ≤
            ((c.dropped L).map ChainEntry.gain).sum := by
          have hnn : ∀ e ∈ c.dropped L, 0 ≤ e.gain := fun e he =>
            hgain_nonneg e (List.mem_flatMap.mpr ⟨c, hcCh, List.mem_of_mem_drop he⟩)
          clear hih htail_nil hsplit_c hcCh hcs ih hgain_nonneg hdrop_eq hW_eq
          generalize c.dropped L = ds at hnn ⊢
          induction ds with
          | nil => simp
          | cons d ds ihd =>
            have hd0 : 0 ≤ d.gain := hnn d List.mem_cons_self
            have hds0 := ihd (fun x hx => hnn x (List.mem_cons_of_mem d hx))
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            split_ifs
            · simp only [List.map_cons, List.sum_cons]; linarith
            · linarith
        have hc_step : ((c.entries.filter isDrop).map ChainEntry.gain).sum ≤
            ((c.dropped L).map ChainEntry.gain).sum := by
          rw [hsplit_c, List.filter_append, htail_nil, List.nil_append]
          exact hfilt_le
        linarith
    exact hchain_le Ch (fun _ h => h)
  -- Sum chain_dropped_gain_le over all c ∈ Ch!
  have hsum_geo :
      ((Ch.flatMap (Chain.dropped L)).map ChainEntry.gain).sum ≤
      (α ^ L)⁻¹ * ((Ch.flatMap Chain.entries).map ChainEntry.gain).sum := by
    clear hsum_drop_le hdrop_eq hW_eq hgain_nonneg hr_sum hperm hH hunpruned hinv
    generalize Ch = Cs at htele ⊢
    induction Cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append]
      have h1 := chain_dropped_gain_le hα L c (htele c List.mem_cons_self)
      have h2 := ih (fun c' hc' => htele c' (List.mem_cons_of_mem c hc'))
      linarith
  rw [← hdrop_eq, ← hW_eq]
  exact le_trans hsum_drop_le hsum_geo

/-- Existence of a valid pruned run whenever every arriving flat is globally modular. -/
theorem exists_prunedRun {n : ℕ} (B : Fin n → Set E) (w : Fin n → ℝ)
    (α : ℝ) (hα : 1 < α) (L : ℕ) (hL : 1 ≤ L)
    (hmod : ∀ i : Fin n, M.IsModularFlat (B i)) :
    ∃ (hist : Fin (n + 1) → List (SavedRecord E (Fin n)))
      (chains : Fin (n + 1) → List (Chain E (Fin n))),
      IsPrunedRun M B w α L hist chains := by
  classical
  -- Construct by Fin.induction, maintaining tip independence at each step so exists_chainPointStep applies!
  have hbuild : ∀ (m : ℕ) (hmn : m ≤ n),
      ∃ (H : List (SavedRecord E (Fin n))) (Ch : List (Chain E (Fin n)))
        (hist : Fin (m + 1) → List (SavedRecord E (Fin n)))
        (chains : Fin (m + 1) → List (Chain E (Fin n))),
        hist (Fin.last m) = H ∧ chains (Fin.last m) = Ch ∧
        hist 0 = [] ∧ chains 0 = [] ∧
        ((Ch.map (fun c => c.tip.pt)).Nodup ∧ M.IsIndep (chainTipSet Ch) ∧
         (∀ c ∈ Ch, ChainTelescoping α c.entries) ∧
         (∀ t : ℝ, 0 < t → levelFlat M (chainTipPts Ch) t = levelFlat M (stackPts H) t) ∧
         (Ch.flatMap Chain.entries).Perm (H.flatMap recordChainEntries)) ∧
        (∀ i : Fin m,
          let Hm := hist i.castSucc
          let Chm := chains i.castSucc
          let live := liveRecords L Chm Hm
          let c := flatPrice M (stackPts live) (B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩)
          (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ > α * c →
            ∃ r : SavedRecord E (Fin n),
              hist i.succ = Hm ++ [r] ∧
              r.id = ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ ∧
              r.block = B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ ∧
              r.weight = w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ ∧
              IsValidAdmissionStep M live r ∧
              IsChainBatchStep M Chm (recordChainEntries r) (chains i.succ)) ∧
          (¬ (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ > α * c) →
            hist i.succ = Hm ∧ chains i.succ = Chm)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨[], [], fun _ => [], fun _ => [], rfl, rfl, rfl, rfl,
        ⟨List.nodup_nil, M.isIndep_empty, fun _ h => (List.not_mem_nil h).elim,
         fun _ _ => rfl, List.Perm.refl _⟩,
        fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro hmn
      obtain ⟨Hm, Chm, histm, chainsm, hHlast, hChlast, hH0, hCh0,
        ⟨hnd, hi, ht, hfl, hperm⟩, hsteps⟩ := ih (Nat.le_of_lt hmn)
      let idx : Fin n := ⟨m, Nat.lt_of_succ_le hmn⟩
      let live := liveRecords L Chm Hm
      let c := flatPrice M (stackPts live) (B idx)
      -- Helper to run a batch of non-loop entries when tips remain independent at each step
      have htip_in_H : ∀ ch ∈ Chm, ∃ r ∈ Hm, r.id = ch.tip.recId ∧ (ch.tip.pt, ch.tip.label) ∈ recordPts r := by
        intro ch hch
        have hmem_H := hperm.subset (List.mem_flatMap.mpr ⟨ch, hch, show ch.tip ∈ ch.entries by simp [Chain.entries]⟩)
        rw [List.mem_flatMap] at hmem_H
        obtain ⟨r, hrH, hmem_r⟩ := hmem_H
        unfold recordChainEntries at hmem_r
        rw [List.mem_map] at hmem_r
        obtain ⟨p, hp_zip, hp_eq⟩ := hmem_r
        exact ⟨r, hrH, by rw [← hp_eq], by
          have hp_pt : p = (ch.tip.pt, ch.tip.label) := by rw [← hp_eq]
          rwa [← hp_pt]⟩
      have hlive_fl : ∀ t : ℝ, 0 < t → levelFlat M (stackPts live) t = levelFlat M (stackPts Hm) t :=
        levelFlat_liveRecords_eq_history M hL hfl htip_in_H
      -- Build next state (H', Ch')
      have hnext : ∃ (H' : List (SavedRecord E (Fin n))) (Ch' : List (Chain E (Fin n))),
          ((Ch'.map (fun ch => ch.tip.pt)).Nodup ∧ M.IsIndep (chainTipSet Ch') ∧
           (∀ ch ∈ Ch', ChainTelescoping α ch.entries) ∧
           (∀ t : ℝ, 0 < t → levelFlat M (chainTipPts Ch') t = levelFlat M (stackPts H') t) ∧
           (Ch'.flatMap Chain.entries).Perm (H'.flatMap recordChainEntries)) ∧
          ((w idx > α * c →
            ∃ r : SavedRecord E (Fin n),
              H' = Hm ++ [r] ∧ r.id = idx ∧ r.block = B idx ∧ r.weight = w idx ∧
              IsValidAdmissionStep M live r ∧ IsChainBatchStep M Chm (recordChainEntries r) Ch') ∧
           (¬ (w idx > α * c) → H' = Hm ∧ Ch' = Chm)) := by
        by_cases hpass : w idx > α * c
        · obtain ⟨b, hb⟩ := M.exists_adapted_basis (stackPts live) (B idx)
          let g := w idx - c
          have hc_nn : 0 ≤ c := stepIntegral_nonneg _ _ (fun _ _ _ => Nat.cast_nonneg _)
          have hg_pos : 0 < g := by dsimp only [g]; nlinarith
          let r : SavedRecord E (Fin n) := {
            id := idx, block := B idx, weight := w idx, price := c, gain := g,
            basis := b, heights := b.map (ptHeight M (stackPts live)),
            labels := b.map (fun x => ptHeight M (stackPts live) x + g)
          }
          have hstep_live : IsValidAdmissionStep M live r :=
            ⟨rfl, rfl, hg_pos, fun t _ => (hmod idx).2 (levelFlat M (stackPts live) t) (M.isFlat_cl _),
             hb, rfl, rfl⟩
          -- Clean batch existence with Nodup + Indep jointly:
          have hbatch_full : ∀ (es : List (ChainEntry E (Fin n))) (Ch0 : List (Chain E (Fin n))),
              (Ch0.map (fun ch => ch.tip.pt)).Nodup →
              M.IsIndep (chainTipSet Ch0) →
              (∀ e ∈ es, e.pt ∉ M.cl ∅) →
              ∃ Ch1, IsChainBatchStep M Ch0 es Ch1 := by
            intro es
            induction es with
            | nil => intro Ch0 _ _ _; exact ⟨Ch0, IsChainBatchStep.nil Ch0⟩
            | cons e es' ihe =>
              intro Ch0 hnd0 hi0 hnl
              obtain ⟨Ch1, hstep1⟩ := exists_chainPointStep M hi0 (hnl e List.mem_cons_self)
              have hnd1_hi1 : (Ch1.map (fun ch => ch.tip.pt)).Nodup ∧ M.IsIndep (chainTipSet Ch1) := by
                rcases hstep1 with ⟨hnc, rfl⟩ | ⟨hmc, pref, suff, ch, hEq, hcc, _, rfl⟩
                · have hpt_not_tip : e.pt ∉ chainTipSet Ch0 := fun h => hnc (M.subset_cl _ h)
                  have hpt_not_map : e.pt ∉ Ch0.map (fun q => q.tip.pt) := fun h =>
                    hpt_not_tip ((@List.mem_toFinset E (Classical.decEq E) _ _).mpr h)
                  have hset : chainTipSet ({ tip := e, older := [] } :: Ch0) =
                      insert e.pt (chainTipSet Ch0) := by
                    ext x; unfold chainTipSet
                    rw [@List.mem_toFinset E (Classical.decEq E) _ _, Finset.mem_insert,
                        @List.mem_toFinset E (Classical.decEq E) _ _]; simp
                  exact ⟨by rw [List.map_cons, List.nodup_cons]; exact ⟨hpt_not_map, hnd0⟩,
                    by rw [hset]; exact (M.isIndep_insert_iff hi0 hpt_not_tip).mpr hnc⟩
                · have hex := fundamentalCircuit_exchange M hi0 hmc hcc
                  have htips_erase : chainTipSet (pref ++ suff) = (chainTipSet Ch0).erase ch.tip.pt := by
                    ext x; unfold chainTipSet
                    rw [@List.mem_toFinset E (Classical.decEq E) _ _, Finset.mem_erase,
                        @List.mem_toFinset E (Classical.decEq E) _ _, hEq]
                    rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hnd0
                    have hnd_c := List.nodup_cons.mp hnd0.2.1
                    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
                    constructor
                    · rintro (hp | hs)
                      · exact ⟨fun hxc => hnd0.2.2 _ (hxc ▸ hp) _ List.mem_cons_self rfl, Or.inl hp⟩
                      · exact ⟨fun hxc => hnd_c.1 (hxc ▸ hs), Or.inr (Or.inr hs)⟩
                    · rintro ⟨hxc, hp | rfl | hs⟩
                      · exact Or.inl hp
                      · exact (hxc rfl).elim
                      · exact Or.inr hs
                  have hset' : chainTipSet (pref ++ { tip := e, older := ch.tip :: ch.older } :: suff) =
                      insert e.pt ((chainTipSet Ch0).erase ch.tip.pt) := by
                    rw [← htips_erase]; ext x; unfold chainTipSet
                    rw [@List.mem_toFinset E (Classical.decEq E) _ _, Finset.mem_insert,
                        @List.mem_toFinset E (Classical.decEq E) _ _]
                    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
                    tauto
                  have hnot_ps : e.pt ∉ (pref ++ suff).map (fun q => q.tip.pt) := fun hm =>
                    hex.1 (htips_erase ▸ ((@List.mem_toFinset E (Classical.decEq E) _ _).mpr hm))
                  rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hnd0
                  rw [List.map_append, List.mem_append] at hnot_ps; push Not at hnot_ps
                  have hnd_s := (List.nodup_cons.mp hnd0.2.1).2
                  refine ⟨?_, by rw [hset']; exact hex.2.1⟩
                  rw [List.map_append, List.map_cons, List.nodup_append]
                  refine ⟨hnd0.1, List.nodup_cons.mpr ⟨hnot_ps.2, hnd_s⟩, fun a ha b hb => ?_⟩
                  simp only [List.mem_cons] at hb
                  rcases hb with rfl | hbs
                  · intro h; exact hnot_ps.1 (h ▸ ha)
                  · exact hnd0.2.2 a ha b (List.mem_cons_of_mem _ hbs)
              obtain ⟨Ch2, hbatch2⟩ := ihe Ch1 hnd1_hi1.1 hnd1_hi1.2
                (fun e' he' => hnl e' (List.mem_cons_of_mem e he'))
              exact ⟨Ch2, IsChainBatchStep.cons _ _ _ _ _ hstep1 hbatch2⟩
          have hnl_r : ∀ e ∈ recordChainEntries r, e.pt ∉ M.cl ∅ := by
            intro e he
            unfold recordChainEntries at he
            rw [List.mem_map] at he
            obtain ⟨p, hp_zip, rfl⟩ := he
            have hp1 : p.1 ∈ r.basis := List.of_mem_zip hp_zip |>.1
            exact M.not_mem_cl_empty_of_isIndep hb.2.1.2.1
              ((@List.mem_toFinset E (Classical.decEq E) r.basis _).mpr hp1)
          obtain ⟨Ch', hbatch⟩ := hbatch_full (recordChainEntries r) Chm hnd hi hnl_r
          -- Translate hstep_live to hstep_H and apply chainBatchStep_of_record!
          have hlive_price : c = flatPrice M (stackPts Hm) (B idx) := by
            have hsub : ptLabels (stackPts live) ⊆ ptLabels (stackPts Hm) :=
              ptLabels_subset_of_pts_subset (stackPts_sublist_subset List.filter_sublist)
            dsimp only [c]
            rw [← M.flatPrice_eq_stepIntegral_superset (stackPts live) (B idx) hsub]
            unfold flatPrice
            exact stepIntegral_congr _ (fun t _ htpos => by rw [hlive_fl t htpos])
          have hpt_ht_eq : ∀ x : E, x ∉ M.cl ∅ →
              ptHeight M (stackPts live) x = ptHeight M (stackPts Hm) x := by
            intro x hnl
            apply le_antisymm
            · by_cases hpos : 0 < ptHeight M (stackPts live) x
              · have hm := M.mem_levelFlat_ptHeight_of_pos (stackPts live) hpos
                rw [hlive_fl _ hpos] at hm
                exact (M.mem_levelFlat_iff_le_ptHeight (stackPts Hm) hnl hpos).mp hm
              · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg _ _)
            · by_cases hpos : 0 < ptHeight M (stackPts Hm) x
              · have hm := M.mem_levelFlat_ptHeight_of_pos (stackPts Hm) hpos
                rw [← hlive_fl _ hpos] at hm
                exact (M.mem_levelFlat_iff_le_ptHeight (stackPts live) hnl hpos).mp hm
              · exact le_trans (le_of_not_gt hpos) (M.ptHeight_nonneg _ _)
          have hbas_nl : ∀ x ∈ b, x ∉ M.cl ∅ := fun x hx =>
            M.not_mem_cl_empty_of_isIndep hb.2.1.2.1
              ((@List.mem_toFinset E (Classical.decEq E) b x).mpr hx)
          have hpair_H : b.Pairwise (fun x y => ptHeight M (stackPts Hm) y ≤ ptHeight M (stackPts Hm) x) := by
            have h1 := List.pairwise_iff_getElem.mp hb.2.2.1
            rw [List.pairwise_iff_getElem]
            intro a b' ha hb' hab
            rw [← hpt_ht_eq _ (hbas_nl _ (List.getElem_mem ha)),
                ← hpt_ht_eq _ (hbas_nl _ (List.getElem_mem hb'))]
            exact h1 a b' ha hb' hab
          have hstep_H : IsValidAdmissionStep M Hm r :=
            ⟨hlive_price, rfl, hg_pos,
             fun t _ => (hmod idx).2 (levelFlat M (stackPts Hm) t) (M.isFlat_cl _),
             ⟨hb.1, hb.2.1, hpair_H,
              fun t htpos => by rw [← hlive_fl t htpos]; exact hb.2.2.2 t htpos⟩,
             List.map_congr_left (fun x hx => hpt_ht_eq x (hbas_nl x hx)),
             List.map_congr_left (fun x hx => by rw [hpt_ht_eq x (hbas_nl x hx)])⟩
          obtain ⟨hnd', hi', ht', hfl'⟩ := chainBatchStep_of_record M hα hnd hi ht hfl hstep_H hpass hbatch
          have hperm' : (Ch'.flatMap Chain.entries).Perm ((Hm ++ [r]).flatMap recordChainEntries) := by
            rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            exact (chainBatchStep_entries_perm M hbatch).trans
              ((List.Perm.append_left _ hperm).trans List.perm_append_comm)
          exact ⟨Hm ++ [r], Ch', ⟨hnd', hi', ht', hfl', hperm'⟩,
            ⟨fun _ => ⟨r, rfl, rfl, rfl, rfl, hstep_live, hbatch⟩, fun h => (h hpass).elim⟩⟩
        · exact ⟨Hm, Chm, ⟨hnd, hi, ht, hfl, hperm⟩,
            ⟨fun h => (hpass h).elim, fun _ => ⟨rfl, rfl⟩⟩⟩
      obtain ⟨H', Ch', hinv', hstep_m⟩ := hnext
      let hist' : Fin (m + 2) → List (SavedRecord E (Fin n)) :=
        Fin.snoc histm H'
      let chains' : Fin (m + 2) → List (Chain E (Fin n)) :=
        Fin.snoc chainsm Ch'
      refine ⟨H', Ch', hist', chains', Fin.snoc_last _ _, Fin.snoc_last _ _,
        (Fin.snoc_castSucc (α := fun _ => List (SavedRecord E (Fin n))) H' histm 0).trans hH0,
        (Fin.snoc_castSucc (α := fun _ => List (Chain E (Fin n))) Ch' chainsm 0).trans hCh0,
        hinv', fun i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · -- Last index m: i = Fin.last m
        have h1 : hist' (Fin.last m).castSucc = Hm := by
          simp only [hist', Fin.snoc_castSucc, hHlast]
        have h2 : chains' (Fin.last m).castSucc = Chm := by
          simp only [chains', Fin.snoc_castSucc, hChlast]
        have h3 : hist' (Fin.last m).succ = H' := by
          dsimp only [hist']; rw [Fin.succ_last]
          exact Fin.snoc_last (α := fun _ => List (SavedRecord E (Fin n))) H' histm
        have h4 : chains' (Fin.last m).succ = Ch' := by
          dsimp only [chains']; rw [Fin.succ_last]
          exact Fin.snoc_last (α := fun _ => List (Chain E (Fin n))) Ch' chainsm
        simp only [h1, h2, h3, h4, Fin.val_last]
        exact hstep_m
      · intro j
        have h1 : hist' j.castSucc.castSucc = histm j.castSucc := Fin.snoc_castSucc _ _ _
        have h2 : chains' j.castSucc.castSucc = chainsm j.castSucc := Fin.snoc_castSucc _ _ _
        have h3 : hist' j.castSucc.succ = histm j.succ := by
          have : j.castSucc.succ = j.succ.castSucc := rfl
          rw [this]; exact Fin.snoc_castSucc _ _ _
        have h4 : chains' j.castSucc.succ = chainsm j.succ := by
          have : j.castSucc.succ = j.succ.castSucc := rfl
          rw [this]; exact Fin.snoc_castSucc _ _ _
        simp only [h1, h2, h3, h4, Fin.val_castSucc]
        exact hsteps j
  obtain ⟨_, _, hist, chains, _, _, hH0, hCh0, _, hsteps⟩ := hbuild n (le_refl n)
  exact ⟨hist, chains, hH0, hCh0, hsteps⟩

end ChainInvariants

/-- **Compared Theorem 2 (Bounded-Memory Exchange-Chain Pruning):**
    For any finite-rank matroid `M`, `α > 1`, `L ≥ 1`, `k ≥ 1`, stream `(B, w)` with
    `1 ≤ ρ(B_i) ≤ k`, and ANY valid pruned run `(hist, chains)` (such a run exists whenever
    every `B_i` is modular, and the guarantees hold even under only local modularity on admitted
    blocks):
    1. At every prefix `k'`, discarded rank-weighted gain satisfies `W_del ≤ α^(-L) * W`,
    2. At every prefix `k'`, storage is at most `M.rank Set.univ * L` live records (`≤ rL + 1`
       including an arriving record),
    3. Reverse scan on the final live records `R_final` yields a valid packing `Tids` satisfying
       `∑ e, w e * x e ≤ (α * k / (1 - α^(-L))) * ∑ e ∈ Tids, w e` for EVERY fractional packing `x`. -/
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
        (α * (k : ℝ) / (1 - (α ^ L)⁻¹)) * ∑ e ∈ Tids, w e) := by
  dsimp only
  obtain ⟨hinv, hunpruned⟩ := prunedRun_invariants M hα hL hrun
  set H := hist (Fin.last n)
  set Ch := chains (Fin.last n)
  set R := liveRecords L Ch H
  set D := droppedRecords L Ch H
  set T := reverseScan M R
  set Tids := @List.toFinset (Fin n) (Classical.decEq (Fin n)) (T.map SavedRecord.id)
  have hH : IsValidHistory M H := isValidHistory_of_unprunedRun M hunpruned (Fin.last n)
  have hR_sub : R.Sublist H := List.filter_sublist
  obtain ⟨hT_sub, hT_pack, hT_gain⟩ := reverseScan_guarantees M hH hR_sub
  obtain ⟨hH_nodup, hH_info⟩ := unprunedRun_ids_lt M hunpruned (Fin.last n)
  have hT_sub_H : T.Sublist H := hT_sub.trans hR_sub
  have hT_nodup : (T.map SavedRecord.id).Nodup := (hT_sub_H.map SavedRecord.id).nodup hH_nodup
  have hT_info : ∀ r ∈ T, r.block = B r.id ∧ r.weight = w r.id := fun r hr =>
    ⟨(hH_info r (hT_sub_H.subset hr)).2.1, (hH_info r (hT_sub_H.subset hr)).2.2⟩
  obtain ⟨hpack_fin, hwt_fin⟩ := list_packing_to_finset M hT_nodup hT_info hT_pack
  refine ⟨fun t => ⟨pruned_discarded_mass_le M hα hL hrun t,
    liveRecordIds_card_le M L (hinv t).1 (hinv t).2.1,
    fun incoming => liveRecordIds_insert_card_le M L (hinv t).1 (hinv t).2.1 incoming⟩,
    hpack_fin, hwt_fin, fun x hx => ?_⟩
  have hfrac := fractional_sum_le_alpha_totalRankGain M (le_of_lt hα) (fun i => (hrank i).1) hunpruned hx
  refine ⟨hfrac, ?_⟩
  have hdrop := pruned_discarded_mass_le M hα hL hrun (Fin.last n)
  -- Split totalRankGain M H = totalRankGain M R + totalRankGain M D!
  have hsplit_W : totalRankGain M R + totalRankGain M D = totalRankGain M H := by
    have haux : ∀ (S : List (SavedRecord E (Fin n))),
        totalRankGain M (liveRecords L Ch S) + totalRankGain M (droppedRecords L Ch S) =
          totalRankGain M S := by
      intro S
      induction S with
      | nil => simp [liveRecords, droppedRecords, totalRankGain]
      | cons r rs ih =>
        unfold liveRecords droppedRecords at ih ⊢
        simp only [List.filter_cons]
        by_cases hmem : r.id ∈ liveRecordIds L Ch
        · simp only [hmem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            totalRankGain, List.map_cons, List.sum_cons] at ih ⊢
          linarith
        · simp only [hmem, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            totalRankGain, List.map_cons, List.sum_cons] at ih ⊢
          linarith
    exact haux H
  -- Bound totalRankGain M R ≤ k * recordGainSum R!
  have hR_le : totalRankGain M R ≤ (k : ℝ) * recordGainSum R := by
    have haux : ∀ (S : List (SavedRecord E (Fin n))),
        (∀ r ∈ S, M.rank r.block ≤ k ∧ 0 < r.gain) →
        totalRankGain M S ≤ (k : ℝ) * recordGainSum S := by
      intro S
      induction S with
      | nil => intro _; simp [totalRankGain, recordGainSum]
      | cons r rs ih =>
        intro hS
        have hr_spec := hS r List.mem_cons_self
        have hrs_spec := ih (fun r' hr' => hS r' (List.mem_cons_of_mem r hr'))
        have hrk : (M.rank r.block : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_spec.1
        simp only [totalRankGain, recordGainSum, List.map_cons, List.sum_cons] at hrs_spec ⊢
        nlinarith [hr_spec.2]
    refine haux R (fun r hr => ?_)
    have hrH : r ∈ H := hR_sub.subset hr
    obtain ⟨U, V, hsp⟩ := List.append_of_mem hrH
    obtain ⟨H₀, hstep, _⟩ := isRetainedFromValid_of_sublist M hH (List.Sublist.refl H) U r V hsp
    exact ⟨by rw [(hH_info r hrH).2.1]; exact (hrank r.id).2, hstep.2.2.1⟩
  have hpow_gt : 1 < α ^ L := one_lt_pow₀ hα (by omega)
  have hq_lt : (α ^ L)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
  have hden_pos : 0 < 1 - (α ^ L)⁻¹ := by linarith
  have hW_bound : (1 - (α ^ L)⁻¹) * totalRankGain M H ≤ (k : ℝ) * recordWeightSum T := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hW_div : totalRankGain M H ≤ ((k : ℝ) / (1 - (α ^ L)⁻¹)) * recordWeightSum T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  rw [← hwt_fin]
  have hα_nn : 0 ≤ α := by linarith
  have hres := mul_le_mul_of_nonneg_left hW_div hα_nn
  have hrew : α * ((k : ℝ) / (1 - (α ^ L)⁻¹) * recordWeightSum T) =
      α * (k : ℝ) / (1 - (α ^ L)⁻¹) * recordWeightSum T := by ring
  linarith

/-- **Exact `(k + ε)` Approximation Parameter Choice:**
    For any `k ≥ 1` and `ε > 0`, taking `α = 1 + ε / (2 * k)` and any integer `L ≥ 1` with
    `L ≥ log(2 * (k + ε) / ε) / log α` (in particular `L = max 1 ⌈log(2(k+ε)/ε) / log α⌉`)
    yields `α > 1` and `α * k / (1 - α^(-L)) ≤ k + ε`. -/
theorem epsilon_approximation_parameters (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    let α : ℝ := 1 + ε / (2 * (k : ℝ))
    1 < α ∧
    ∀ L : ℕ, 1 ≤ L →
      Real.log (2 * ((k : ℝ) + ε) / ε) / Real.log α ≤ (L : ℝ) →
      α * (k : ℝ) / (1 - (α ^ L)⁻¹) ≤ (k : ℝ) + ε := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set α : ℝ := 1 + ε / (2 * (k : ℝ))
  have hα : 1 < α := by
    dsimp only [α]
    have : 0 < ε / (2 * (k : ℝ)) := by positivity
    linarith
  refine ⟨hα, fun L hL hL_log => ?_⟩
  have hlogα_pos : 0 < Real.log α := Real.log_pos hα
  have harg_pos : 0 < 2 * ((k : ℝ) + ε) / ε := by positivity
  have hpow_pos : 0 < α ^ L := pow_pos (by linarith) L
  have hlog_le : Real.log (2 * ((k : ℝ) + ε) / ε) ≤ Real.log (α ^ L) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlogα_pos).mp hL_log
  have hratio_le : 2 * ((k : ℝ) + ε) / ε ≤ α ^ L :=
    (Real.log_le_log_iff harg_pos hpow_pos).mp hlog_le
  have hq_le : (α ^ L)⁻¹ ≤ ε / (2 * ((k : ℝ) + ε)) := by
    have h1 := inv_anti₀ harg_pos hratio_le
    rwa [inv_div] at h1
  have hpow_gt : 1 < α ^ L := one_lt_pow₀ hα (by omega)
  have hden_pos : 0 < 1 - (α ^ L)⁻¹ := by
    have : (α ^ L)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
    linarith
  have hαk : α * (k : ℝ) = (k : ℝ) + ε / 2 := by
    dsimp only [α]; field_simp
  rw [div_le_iff₀ hden_pos, hαk]
  have hke_pos : 0 < (k : ℝ) + ε := by linarith
  have hmul : (α ^ L)⁻¹ * ((k : ℝ) + ε) ≤ ε / 2 := by
    calc (α ^ L)⁻¹ * ((k : ℝ) + ε)
        ≤ (ε / (2 * ((k : ℝ) + ε))) * ((k : ℝ) + ε) :=
          mul_le_mul_of_nonneg_right hq_le (le_of_lt hke_pos)
      _ = ε / 2 := by field_simp
  linarith

lemma rankOneMatroid_rank_empty :
    @ite ℕ (∅ : Set Unit).Nonempty (Classical.propDecidable _) 1 0 = 0 := by simp

lemma rankOneMatroid_rank_mono :
    ∀ ⦃X Y : Set Unit⦄, X ⊆ Y →
      @ite ℕ X.Nonempty (Classical.propDecidable _) 1 0 ≤
      @ite ℕ Y.Nonempty (Classical.propDecidable _) 1 0 := by
  intro X Y hXY
  split_ifs with hX hY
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
  · simp only [hX, hY, ↓reduceIte]
    have hU : (X ∪ Y).Nonempty := hX.mono Set.subset_union_left
    simp only [hU, ↓reduceIte]
    split_ifs <;> omega
  · simp only [hX, hY, ↓reduceIte]
    have hU : (X ∪ Y).Nonempty := hX.mono Set.subset_union_left
    have hI : ¬ (X ∩ Y).Nonempty := fun h => hY (h.mono Set.inter_subset_right)
    simp [hU, hI]
  · simp only [hX, hY, ↓reduceIte]
    have hU : (X ∪ Y).Nonempty := hY.mono Set.subset_union_right
    have hI : ¬ (X ∩ Y).Nonempty := fun h => hX (h.mono Set.inter_subset_left)
    simp [hU, hI]
  · simp only [hX, hY, ↓reduceIte]
    have hU : ¬ (X ∪ Y).Nonempty := by
      rintro ⟨x, hx | hx⟩
      · exact hX ⟨x, hx⟩
      · exact hY ⟨x, hx⟩
    have hI : ¬ (X ∩ Y).Nonempty := fun h => hX (h.mono Set.inter_subset_left)
    simp [hU, hI]

lemma rankOneMatroid_rank_card_le :
    ∀ s : Finset Unit,
      @ite ℕ (s : Set Unit).Nonempty (Classical.propDecidable _) 1 0 ≤ s.card := by
  intro s
  split_ifs with hs
  · exact Finset.one_le_card.mpr (Finset.coe_nonempty.mp hs)
  · exact Nat.zero_le _

lemma rankOneMatroid_rank_finite_witness :
    ∀ X : Set Unit, ∃ s : Finset Unit, (s : Set Unit) ⊆ X ∧
      @ite ℕ (s : Set Unit).Nonempty (Classical.propDecidable _) 1 0 =
      @ite ℕ X.Nonempty (Classical.propDecidable _) 1 0 := by
  intro X
  by_cases hX : X.Nonempty
  · obtain ⟨x, hx⟩ := hX
    refine ⟨{x}, by simpa using hx, ?_⟩
    simp [Set.Nonempty, hx]
  · refine ⟨∅, by simp, ?_⟩
    simp [hX]

/-- Rank-1 matroid on `Unit`: `rank X = 1` if `X.Nonempty`, else `0`. -/
noncomputable def rankOneMatroid : FiniteRankMatroid Unit :=
  ⟨fun X => @ite ℕ X.Nonempty (Classical.propDecidable _) 1 0,
   rankOneMatroid_rank_empty, rankOneMatroid_rank_mono, rankOneMatroid_rank_submod,
   rankOneMatroid_rank_card_le, rankOneMatroid_rank_finite_witness⟩

/-- **Sharpness of the Discarded Mass Coefficient `q = α^(-L)`:**
    For every `α > 1`, `L ≥ 1`, and `β > α`, on the rank-1 matroid with `L + 1` identical
    single-point flats of geometric weights `1, β, ..., β^L`, there exists a valid pruned run
    where every item is admitted and the discarded mass ratio equals `β^(-L)` exactly
    (hence approaches `α^(-L)` arbitrarily closely as `β ↓ α`). -/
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
            (droppedRecords L (chains (Fin.last (L + 1))) (hist (Fin.last (L + 1))))) := by
  dsimp only
  set B : Fin (L + 1) → Set Unit := fun _ => {()}
  have hgeom : ∀ (β : ℝ), α < β →
      ∃ (hist : Fin (L + 2) → List (SavedRecord Unit (Fin (L + 1))))
        (chains : Fin (L + 2) → List (Chain Unit (Fin (L + 1)))),
        IsPrunedRun rankOneMatroid B (fun i => β ^ i.val) α L hist chains ∧
        totalRankGain rankOneMatroid (hist (Fin.last (L + 1))) = β ^ L ∧
        totalRankGain rankOneMatroid
          (droppedRecords L (chains (Fin.last (L + 1))) (hist (Fin.last (L + 1)))) = 1 := by
    intro β hβ
    set w : Fin (L + 1) → ℝ := fun i => β ^ i.val
    have hβ_gt1 : 1 < β := lt_trans hα hβ
    have hβ_pos : 0 < β := by linarith
    have hrk1 : rankOneMatroid.rank ({()} : Set Unit) = 1 := by simp [rankOneMatroid]
    have hunit_flat : rankOneMatroid.IsFlat ({()} : Set Unit) := by
      apply Set.Subset.antisymm _ (rankOneMatroid.subset_cl _)
      intro x _; cases x; rfl
    have hunit_mod : rankOneMatroid.IsModularFlat ({()} : Set Unit) := by
      refine ⟨hunit_flat, fun F _ => ?_⟩
      by_cases hF : F.Nonempty
      · obtain ⟨u, hu⟩ := hF
        cases u
        have hu_eq : ({()} : Set Unit) ∩ F = {()} := by ext z; cases z; simp [hu]
        have hU_eq : ({()} : Set Unit) ∪ F = {()} := by ext z; cases z; simp
        unfold FiniteRankMatroid.rankDrop
        rw [hu_eq, hU_eq, hrk1]
        have hFrk : rankOneMatroid.rank F = 1 := by simp [rankOneMatroid, Set.Nonempty, hu]
        rw [hFrk]
      · have hF0 : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
        subst hF0
        simp [FiniteRankMatroid.rankDrop, rankOneMatroid.rank_empty]
    -- Explicitly construct the exact record r_i and state at step m!
    let prevPrice : ℕ → ℝ := fun i => match i with | 0 => 0 | j + 1 => β ^ j
    let mkRec : (i : Fin (L + 1)) → SavedRecord Unit (Fin (L + 1)) := fun i => {
      id := i
      block := {()}
      weight := β ^ i.val
      price := prevPrice i.val
      gain := β ^ i.val - prevPrice i.val
      basis := [()]
      heights := [prevPrice i.val]
      labels := [β ^ i.val]
    }
    let mkEntry : (i : Fin (L + 1)) → ChainEntry Unit (Fin (L + 1)) := fun i => {
      pt := ()
      label := β ^ i.val
      gain := β ^ i.val - prevPrice i.val
      recId := i
    }
    let histFn : Fin (L + 2) → List (SavedRecord Unit (Fin (L + 1))) := fun k =>
      (List.finRange (L + 1)).take k.val |>.map mkRec
    let chainsFn : Fin (L + 2) → List (Chain Unit (Fin (L + 1))) := fun k =>
      match k.val with
      | 0 => []
      | m + 1 =>
        let entriesRev := ((List.finRange (L + 1)).take (m + 1) |>.map mkEntry).reverse
        match entriesRev with
        | [] => []
        | e :: es => [{ tip := e, older := es }]
    -- First compute flatPrice and ptHeight on any nonempty nonempty-positive-label list of ()!
    have hflat_unit_pts : ∀ (P : List (Unit × ℝ)) (t : ℝ),
        levelFlat rankOneMatroid P t =
          if ∃ p ∈ P, t ≤ p.2 then {()} else ∅ := by
      intro P t
      by_cases hex : ∃ p ∈ P, t ≤ p.2
      · simp only [hex, ↓reduceIte]
        have hpts : levelPts P t = {()} := by
          ext z; cases z
          simp only [levelPts, Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
          obtain ⟨p, hp, htp⟩ := hex
          exact ⟨p, hp, htp, trivial⟩
        unfold levelFlat; rw [hpts, hunit_flat]
      · simp only [hex, ↓reduceIte]
        have hpts : levelPts P t = ∅ := by
          ext z; simp only [levelPts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨p, hp, htp, _⟩; exact hex ⟨p, hp, htp⟩
        unfold levelFlat; rw [hpts]
        apply Set.Subset.antisymm _ (rankOneMatroid.subset_cl _)
        intro z hz
        show z ∈ (∅ : Set Unit)
        have h1 : rankOneMatroid.rank (insert z (∅ : Set Unit)) = 1 := by
          simp [rankOneMatroid, Set.Nonempty]
        have h0 : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
        have hz' : rankOneMatroid.rank (insert z (∅ : Set Unit)) = rankOneMatroid.rank ∅ := hz
        omega
    have hprice_max : ∀ (P : List (Unit × ℝ)) (m : ℝ), 0 ≤ m →
        (∀ p ∈ P, p.2 ≤ m) → (m = 0 ∨ ∃ p ∈ P, p.2 = m) →
        flatPrice rankOneMatroid P {()} = m ∧ ptHeight rankOneMatroid P () = m := by
      intro P m hm hle hatt
      have hpt_ind : ∀ t ∈ ptLabels P, 0 < t →
          (rankOneMatroid.rankDrop ({()} : Set Unit) (levelFlat rankOneMatroid P t) : ℝ) =
            @ite ℝ (t ≤ m) (Classical.propDecidable _) 1 0 := by
        intro t _ htpos
        rw [hflat_unit_pts P t]
        by_cases htm : t ≤ m
        · have hex : ∃ p ∈ P, t ≤ p.2 := by
            rcases hatt with rfl | ⟨p, hp, rfl⟩
            · linarith
            · exact ⟨p, hp, htm⟩
          simp [hex, htm, FiniteRankMatroid.rankDrop, hrk1]
        · have hno : ¬ ∃ p ∈ P, t ≤ p.2 := by
            rintro ⟨p, hp, htp⟩; linarith [hle p hp]
          simp [hno, htm, FiniteRankMatroid.rankDrop, rankOneMatroid.rank_empty]
      have hm_mem : m = 0 ∨ m ∈ ptLabels P := by
        rcases hatt with rfl | ⟨p, hp, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ((mem_ptLabels_iff P p.2).mpr ⟨p, hp, rfl⟩)
      have hprice : flatPrice rankOneMatroid P {()} = m := by
        unfold flatPrice
        rw [stepIntegral_congr (ptLabels P) hpt_ind, stepIntegral_indicator_le (ptLabels P) hm hm_mem]
      have hnl : (() : Unit) ∉ rankOneMatroid.cl ∅ := by
        intro h
        have h1 : rankOneMatroid.rank (insert () (∅ : Set Unit)) = 1 := by
          simp [rankOneMatroid, Set.Nonempty]
        have h0 : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
        have h' : rankOneMatroid.rank (insert () (∅ : Set Unit)) = rankOneMatroid.rank ∅ := h
        omega
      have hht : ptHeight rankOneMatroid P () = m := by
        apply le_antisymm
        · by_cases hpos : 0 < ptHeight rankOneMatroid P ()
          · have hmem := rankOneMatroid.mem_levelFlat_ptHeight_of_pos P hpos
            rw [hflat_unit_pts] at hmem
            split_ifs at hmem with hex
            · obtain ⟨p, hp, htp⟩ := hex
              exact le_trans htp (hle p hp)
            · exact False.elim hmem
          · linarith
        · by_cases hmpos : 0 < m
          · rcases hatt with rfl | ⟨p, hp, rfl⟩
            · linarith
            · apply rankOneMatroid.le_ptHeight_of_mem P hp
              rw [hflat_unit_pts]
              have hex : ∃ q ∈ P, p.2 ≤ q.2 := ⟨p, hp, le_refl _⟩
              simp [hex]
          · exact le_trans (le_of_not_gt hmpos) (rankOneMatroid.ptHeight_nonneg P ())
      exact ⟨hprice, hht⟩
    -- Verify `IsPrunedRun rankOneMatroid B w α L histFn chainsFn`!
    have htake_fin : ∀ (i : Fin (L + 1)),
        (List.finRange (L + 1)).take (i.val + 1) = (List.finRange (L + 1)).take i.val ++ [i] := by
      intro i
      have hi : i.val < (List.finRange (L + 1)).length := by rw [List.length_finRange]; exact i.isLt
      rw [List.take_succ_eq_append_getElem hi, List.getElem_finRange]
      rfl
    have hrun : IsPrunedRun rankOneMatroid B w α L histFn chainsFn := by
      refine ⟨by simp [histFn], by simp [chainsFn], fun i => ?_⟩
      set H := histFn i.castSucc
      set Ch := chainsFn i.castSucc
      set live := liveRecords L Ch H
      -- Compute price & height of live records at step i!
      have hlive_spec : flatPrice rankOneMatroid (stackPts live) {()} = prevPrice i.val ∧
          ptHeight rankOneMatroid (stackPts live) () = prevPrice i.val := by
        cases hi : i.val with
        | zero =>
          have hH0 : H = [] := by simp [H, histFn, hi]
          have hlive0 : live = [] := by simp [live, liveRecords, hH0]
          rw [hlive0]
          exact hprice_max [] 0 (le_refl 0) (fun _ h => (List.not_mem_nil h).elim) (Or.inl rfl)
        | succ j =>
          have hj_lt : j < L + 1 := by omega
          let prevIdx : Fin (L + 1) := ⟨j, hj_lt⟩
          have hCh_eq : Ch = [Chain.mk (mkEntry prevIdx)
              (((List.finRange (L + 1)).take j).map mkEntry).reverse] := by
            have hval : i.castSucc.val = j + 1 := hi
            dsimp only [Ch, chainsFn]
            rw [hval]
            dsimp only
            have htk' : (List.finRange (L + 1)).take (j + 1) =
                (List.finRange (L + 1)).take j ++ [prevIdx] := htake_fin prevIdx
            have hrev : (((List.finRange (L + 1)).take (j + 1)).map mkEntry).reverse =
                mkEntry prevIdx :: (((List.finRange (L + 1)).take j).map mkEntry).reverse := by
              rw [htk', List.map_append, List.map_cons, List.map_nil, List.reverse_append,
                  List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
            rw [hrev]
          have hprev_in_H : mkRec prevIdx ∈ H := by
            dsimp only [H, histFn]
            rw [List.mem_map]
            refine ⟨prevIdx, ?_, rfl⟩
            have hj_len : j < ((List.finRange (L + 1)).take i.castSucc.val).length := by
              rw [List.length_take, List.length_finRange]
              have : i.castSucc.val = j + 1 := hi
              omega
            have hm := List.getElem_mem hj_len
            rw [List.getElem_take, List.getElem_finRange] at hm
            exact hm
          have hprev_live_id : prevIdx ∈ liveRecordIds L Ch := by
            unfold liveRecordIds
            rw [@List.mem_toFinset (Fin (L + 1)) (Classical.decEq (Fin (L + 1))) _ _,
                hCh_eq, List.mem_flatMap]
            refine ⟨_, List.mem_cons_self, List.mem_map.mpr ⟨mkEntry prevIdx, ?_, rfl⟩⟩
            unfold Chain.tail Chain.entries
            cases L with
            | zero => omega
            | succ L' => simp
          have hprev_in_live : mkRec prevIdx ∈ live := by
            unfold live liveRecords
            rw [List.mem_filter]
            exact ⟨hprev_in_H, by simp [hprev_live_id, mkRec]⟩
          have hle_all : ∀ p ∈ stackPts live, p.2 ≤ β ^ j := by
            intro p hp
            simp only [stackPts, List.mem_flatMap] at hp
            obtain ⟨r, hr_live, hp_r⟩ := hp
            have hrH : r ∈ H := (List.mem_filter.mp hr_live).1
            dsimp only [H, histFn] at hrH
            rw [List.mem_map] at hrH
            obtain ⟨q, hq_tk, rfl⟩ := hrH
            obtain ⟨idx_q, hidx_q, hget_q⟩ := List.getElem_of_mem hq_tk
            rw [List.length_take, List.length_finRange] at hidx_q
            have hq_val_le : q.val ≤ j := by
              rw [List.getElem_take, List.getElem_finRange] at hget_q
              have hq_eq : q.val = idx_q := by rw [← hget_q, Fin.val_cast]
              have hcs : i.castSucc.val = j + 1 := hi
              omega
            have hp_snd : p.2 = β ^ q.val := by
              simp only [recordPts, mkRec, List.zip_cons_cons, List.zip_nil_right,
                List.mem_singleton] at hp_r
              rw [hp_r]
            rw [hp_snd]
            exact pow_le_pow_right₀ (le_of_lt hβ_gt1) hq_val_le
          have hatt : ∃ p ∈ stackPts live, p.2 = β ^ j := by
            refine ⟨((), β ^ j), ?_, rfl⟩
            simp only [stackPts, List.mem_flatMap]
            exact ⟨mkRec prevIdx, hprev_in_live, by simp [recordPts, mkRec, prevIdx]⟩
          exact hprice_max (stackPts live) (β ^ j) (pow_nonneg (le_of_lt hβ_pos) j)
            hle_all (Or.inr hatt)
      have hpass_i : w i > α * flatPrice rankOneMatroid (stackPts live) (B i) := by
        dsimp only [B, w]
        rw [hlive_spec.1]
        cases hi : i.val with
        | zero => simp [prevPrice]
        | succ j =>
          simp only [prevPrice, pow_succ]
          have hpow_pos : 0 < β ^ j := pow_pos hβ_pos j
          nlinarith
      refine ⟨fun _ => ?_, fun hfail => (hfail hpass_i).elim⟩
      have hH_succ : histFn i.succ = H ++ [mkRec i] := by
        dsimp only [histFn, H]
        have hsucc_val : i.succ.val = i.val + 1 := rfl
        have hcast_val : i.castSucc.val = i.val := rfl
        rw [hsucc_val, hcast_val, htake_fin i, List.map_append]
        rfl
      have hgain_pos : 0 < (mkRec i).gain := by
        dsimp only [mkRec]
        cases hi : i.val with
        | zero => simp [prevPrice]
        | succ j =>
          simp only [prevPrice, pow_succ]
          have hpow_pos : 0 < β ^ j := pow_pos hβ_pos j
          nlinarith
      have hbas_unit : IsAdaptedBasis rankOneMatroid (stackPts live) {()} [()] := by
        refine ⟨List.nodup_singleton (), ?_, List.pairwise_singleton _ _, fun t _ => ?_⟩
        · refine ⟨by simp, by simp [FiniteRankMatroid.IsIndep, hrk1], by simp [hrk1]⟩
        · rw [hflat_unit_pts]
          split_ifs with hex
          · rw [Set.inter_self]
            convert (show rankOneMatroid.IsBasis ({()} : Set Unit) {()} from
              ⟨by simp, by simp [FiniteRankMatroid.IsIndep, hrk1], by simp [hrk1]⟩)
            ext z; cases z; simp
          · rw [Set.inter_empty]
            convert (show rankOneMatroid.IsBasis (∅ : Set Unit) ∅ from
              ⟨by simp, rankOneMatroid.isIndep_empty, by simp [rankOneMatroid.rank_empty]⟩)
            ext z; simp
      have hstep_r : IsValidAdmissionStep rankOneMatroid live (mkRec i) :=
        ⟨hlive_spec.1.symm, rfl, hgain_pos,
         fun t _ => hunit_mod.2 (levelFlat rankOneMatroid (stackPts live) t) (rankOneMatroid.isFlat_cl _),
         hbas_unit,
         by simp [mkRec, hlive_spec.2],
         by simp only [mkRec, hlive_spec.2, List.map_cons, List.map_nil, List.cons.injEq, and_true]; ring⟩
      have hbatch_i : IsChainBatchStep rankOneMatroid Ch (recordChainEntries (mkRec i)) (chainsFn i.succ) := by
        have hent : recordChainEntries (mkRec i) = [mkEntry i] := by
          simp [recordChainEntries, mkRec, mkEntry]
        rw [hent]
        refine IsChainBatchStep.cons Ch (chainsFn i.succ) (chainsFn i.succ) (mkEntry i) [] ?_
          (IsChainBatchStep.nil _)
        cases hi : i.val with
        | zero =>
          left
          have hCh0 : Ch = [] := by simp [Ch, chainsFn, hi]
          have hCh1 : chainsFn i.succ = [{ tip := mkEntry i, older := [] }] := by
            have hval : i.succ.val = 1 := by change i.val + 1 = 1; omega
            dsimp only [chainsFn]
            rw [hval]
            dsimp only
            have htk : (List.finRange (L + 1)).take 1 = [i] := by
              have h1 := htake_fin i
              rw [hi] at h1
              simpa using h1
            rw [htk]; simp
          refine ⟨?_, by rw [hCh0, hCh1]⟩
          rw [hCh0]
          have hemp : chainTipSet ([] : List (Chain Unit (Fin (L + 1)))) = ∅ := by simp [chainTipSet]
          rw [hemp]
          intro hcl
          rw [Finset.coe_empty] at hcl
          have h1 : rankOneMatroid.rank (insert () (∅ : Set Unit)) = 1 := by
            simp [rankOneMatroid, Set.Nonempty]
          have h0 : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
          have h' : rankOneMatroid.rank (insert () (∅ : Set Unit)) = rankOneMatroid.rank ∅ := hcl
          omega
        | succ j =>
          right
          have hj_lt : j < L + 1 := by omega
          let prevIdx : Fin (L + 1) := ⟨j, hj_lt⟩
          have hCh_eq : Ch = [Chain.mk (mkEntry prevIdx)
              (((List.finRange (L + 1)).take j).map mkEntry).reverse] := by
            have hval : i.castSucc.val = j + 1 := hi
            dsimp only [Ch, chainsFn]
            rw [hval]
            dsimp only
            have htk' : (List.finRange (L + 1)).take (j + 1) =
                (List.finRange (L + 1)).take j ++ [prevIdx] := htake_fin prevIdx
            have hrev : (((List.finRange (L + 1)).take (j + 1)).map mkEntry).reverse =
                mkEntry prevIdx :: (((List.finRange (L + 1)).take j).map mkEntry).reverse := by
              rw [htk', List.map_append, List.map_cons, List.map_nil, List.reverse_append,
                  List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
            rw [hrev]
          have hCh1 : chainsFn i.succ = [Chain.mk (mkEntry i)
              (mkEntry prevIdx :: (((List.finRange (L + 1)).take j).map mkEntry).reverse)] := by
            have hval : i.succ.val = j + 2 := by change i.val + 1 = j + 2; omega
            dsimp only [chainsFn]
            rw [hval]
            dsimp only
            have htk1 := htake_fin i
            have htk0 := htake_fin prevIdx
            have h1 : (List.finRange (L + 1)).take (j + 2) =
                (List.finRange (L + 1)).take j ++ [prevIdx, i] := by
              have htk1' : (List.finRange (L + 1)).take (j + 2) =
                  (List.finRange (L + 1)).take (j + 1) ++ [i] := by
                simpa only [hi] using htk1
              have htk0' : (List.finRange (L + 1)).take (j + 1) =
                  (List.finRange (L + 1)).take j ++ [prevIdx] := htk0
              rw [htk1', htk0', List.append_assoc]
              rfl
            rw [h1, List.map_append, List.map_cons, List.map_cons, List.map_nil, List.reverse_append]
            simp
          have htip_set : chainTipSet Ch = {()} := by
            rw [hCh_eq]; ext z; cases z; simp [chainTipSet, mkEntry]
          have hmem_cl : (mkEntry i).pt ∈ rankOneMatroid.cl (chainTipSet Ch : Set Unit) := by
            rw [htip_set]; apply rankOneMatroid.subset_cl; simp [mkEntry]
          have hcirc : () ∈ rankOneMatroid.fundamentalCircuit (chainTipSet Ch) (mkEntry i).pt := by
            unfold FiniteRankMatroid.fundamentalCircuit
            rw [@Finset.mem_filter Unit _ (fun _ => Classical.propDecidable _) _ ()]
            refine ⟨by rw [htip_set]; simp, ?_⟩
            have her : @Finset.erase Unit (Classical.decEq Unit) (chainTipSet Ch) () = ∅ := by
              rw [htip_set]; simp
            rw [her]
            intro hcl
            rw [Finset.coe_empty] at hcl
            have h1 : rankOneMatroid.rank (insert () (∅ : Set Unit)) = 1 := by
              simp [rankOneMatroid, Set.Nonempty]
            have h0 : rankOneMatroid.rank (∅ : Set Unit) = 0 := rankOneMatroid.rank_empty
            have h' : rankOneMatroid.rank (insert () (∅ : Set Unit)) = rankOneMatroid.rank ∅ := hcl
            omega
          refine ⟨hmem_cl, [], [], Chain.mk (mkEntry prevIdx)
              (((List.finRange (L + 1)).take j).map mkEntry).reverse,
            by simpa using hCh_eq, hcirc, fun c' hc' _ => by
              rw [hCh_eq, List.mem_singleton] at hc'; subst hc'; exact le_refl _,
            by simpa using hCh1⟩
      exact ⟨mkRec i, hH_succ, rfl, rfl, rfl, hstep_r, hbatch_i⟩
    -- Compute exact totalRankGain = β^L and exact dropped totalRankGain = 1!
    have hW_final : totalRankGain rankOneMatroid (histFn (Fin.last (L + 1))) = β ^ L := by
      have hfull : histFn (Fin.last (L + 1)) = (List.finRange (L + 1)).map mkRec := by
        dsimp only [histFn]
        rw [Fin.val_last, List.take_of_length_le (by rw [List.length_finRange])]
      rw [hfull]
      unfold totalRankGain
      rw [List.map_map]
      have htele : ∀ m : ℕ, m ≤ L →
          (((List.finRange (L + 1)).take (m + 1)).map
            (fun i => (rankOneMatroid.rank (mkRec i).block : ℝ) * (mkRec i).gain)).sum = β ^ m := by
        intro m
        induction m with
        | zero =>
          intro _
          have htk : (List.finRange (L + 1)).take 1 = [⟨0, Nat.zero_lt_succ L⟩] := by
            have h1 := htake_fin ⟨0, Nat.zero_lt_succ L⟩
            simpa using h1
          rw [htk]
          simp [mkRec, hrk1, prevPrice]
        | succ m ih =>
          intro hm
          let idx : Fin (L + 1) := ⟨m + 1, by omega⟩
          have htk := htake_fin idx
          have h1 : (List.finRange (L + 1)).take (m + 2) =
              (List.finRange (L + 1)).take (m + 1) ++ [idx] := htk
          rw [h1, List.map_append, List.sum_append, ih (Nat.le_of_lt hm)]
          simp [mkRec, hrk1, prevPrice, idx]
      have hlast := htele L (le_refl L)
      rw [List.take_of_length_le (by rw [List.length_finRange])] at hlast
      exact hlast
    have hdrop_final : totalRankGain rankOneMatroid
        (droppedRecords L (chainsFn (Fin.last (L + 1))) (histFn (Fin.last (L + 1)))) = 1 := by
      -- The final single chain has entries [mkEntry L, mkEntry (L-1), ..., mkEntry 1, mkEntry 0]
      -- Its tail of length L has recIds {1, ..., L}, so 0 is the UNIQUE dropped record!
      have hCh_last : chainsFn (Fin.last (L + 1)) =
          match (((List.finRange (L + 1)).map mkEntry).reverse) with
          | [] => []
          | e :: es => [{ tip := e, older := es }] := by
        dsimp only [chainsFn]
        rw [Fin.val_last]
        simp [List.take_of_length_le (by rw [List.length_finRange] : (List.finRange (L + 1)).length ≤ L + 1)]
      have hlive_iff : ∀ i : Fin (L + 1),
          i ∈ liveRecordIds L (chainsFn (Fin.last (L + 1))) ↔ 1 ≤ i.val := by
        intro i
        -- Compute the tail entries directly from the reversed list of finRange (L + 1)!
        have hrev_ne : ((List.finRange (L + 1)).map mkEntry).reverse ≠ [] := by simp
        obtain ⟨e0, es0, heq_rev⟩ := List.exists_cons_of_ne_nil hrev_ne
        rw [hCh_last, heq_rev]
        unfold liveRecordIds
        rw [@List.mem_toFinset (Fin (L + 1)) (Classical.decEq (Fin (L + 1))) _ _]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Chain.tail, Chain.entries,
          ← heq_rev, List.mem_map]
        -- An entry mkEntry j lies in (map mkEntry (finRange (L+1))).reverse.take L iff j.val ≥ 1!
        have hcons_fin : List.finRange (L + 1) =
            ⟨0, Nat.zero_lt_succ L⟩ :: (List.finRange (L + 1)).drop 1 := by
          have h0 : 0 < (List.finRange (L + 1)).length := by rw [List.length_finRange]; omega
          simpa using List.drop_eq_getElem_cons h0
        have htake_rev : (((List.finRange (L + 1)).map mkEntry).reverse).take L =
            (((List.finRange (L + 1)).drop 1).map mkEntry).reverse := by
          conv_lhs => rw [hcons_fin]
          rw [List.map_cons, List.reverse_cons]
          have hlen_tail : (((List.finRange (L + 1)).drop 1).map mkEntry).reverse.length = L := by
            simp
          rw [List.take_append_of_le_length (le_of_eq hlen_tail.symm),
              List.take_of_length_le (le_of_eq hlen_tail)]
        rw [htake_rev]
        constructor
        · rintro ⟨e, he, rfl⟩
          rw [List.mem_reverse, List.mem_map] at he
          obtain ⟨q, hq_drop, rfl⟩ := he
          obtain ⟨idx_q, hidx_q, hget_q⟩ := List.getElem_of_mem hq_drop
          rw [List.getElem_drop, List.getElem_finRange] at hget_q
          have hqv : q.val = 1 + idx_q := by rw [← hget_q, Fin.val_cast]
          change 1 ≤ q.val
          omega
        · intro hi1
          refine ⟨mkEntry i, ?_, rfl⟩
          rw [List.mem_reverse, List.mem_map]
          refine ⟨i, ?_, rfl⟩
          have hidx : i.val - 1 < ((List.finRange (L + 1)).drop 1).length := by
            rw [List.length_drop, List.length_finRange]; omega
          have hm := List.getElem_mem hidx
          rw [List.getElem_drop, List.getElem_finRange] at hm
          convert hm using 1
          ext
          simp only [Fin.val_cast]
          omega
      have hfull : histFn (Fin.last (L + 1)) = (List.finRange (L + 1)).map mkRec := by
        dsimp only [histFn]
        rw [Fin.val_last, List.take_of_length_le (by rw [List.length_finRange])]
      have hdrop_eq : droppedRecords L (chainsFn (Fin.last (L + 1))) (histFn (Fin.last (L + 1))) =
          [mkRec ⟨0, Nat.zero_lt_succ L⟩] := by
        unfold droppedRecords
        rw [hfull, List.filter_map]
        have hfilt_fin : (List.finRange (L + 1)).filter
            (fun i => !(@decide (i ∈ liveRecordIds L (chainsFn (Fin.last (L + 1))))
              (Classical.propDecidable _))) = [⟨0, Nat.zero_lt_succ L⟩] := by
          have hcons : List.finRange (L + 1) =
              ⟨0, Nat.zero_lt_succ L⟩ :: (List.finRange (L + 1)).drop 1 := by
            have h0 : 0 < (List.finRange (L + 1)).length := by rw [List.length_finRange]; omega
            have hd := List.drop_eq_getElem_cons h0
            simpa using hd
          rw [hcons, List.filter_cons]
          have h0_not : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) ∉
              liveRecordIds L (chainsFn (Fin.last (L + 1))) := by
            rw [hlive_iff]; simp
          simp only [h0_not, decide_false, Bool.not_false, ↓reduceIte]
          congr 1
          refine List.filter_eq_nil_iff.mpr (fun q hq => ?_)
          obtain ⟨idx_q, hidx_q, hget_q⟩ := List.getElem_of_mem hq
          rw [List.getElem_drop, List.getElem_finRange] at hget_q
          have hqv : q.val = 1 + idx_q := by rw [← hget_q, Fin.val_cast]
          have hq_live : q ∈ liveRecordIds L (chainsFn (Fin.last (L + 1))) := by
            rw [hlive_iff]; omega
          simp [hq_live]
        have hcomp : (fun i => !(@decide ((mkRec i).id ∈ liveRecordIds L (chainsFn (Fin.last (L + 1))))
            (Classical.propDecidable _))) =
            (fun i => !(@decide (i ∈ liveRecordIds L (chainsFn (Fin.last (L + 1))))
              (Classical.propDecidable _))) := rfl
        rw [Function.comp_def, hcomp, hfilt_fin]
        rfl
      rw [hdrop_eq]
      simp [totalRankGain, mkRec, hrk1, prevPrice]
    exact ⟨histFn, chainsFn, hrun, hW_final, hdrop_final⟩
  refine ⟨hgeom β hβ, fun c hc => ?_⟩
  have hα_pos : 0 < α := by linarith
  have hpow_pos : 0 < α ^ L := pow_pos hα_pos L
  have hex_β : ∃ β' : ℝ, α < β' ∧ c * β' ^ L < 1 := by
    by_cases hc0 : c ≤ 0
    · refine ⟨α + 1, by linarith, ?_⟩
      have hp : 0 ≤ (α + 1) ^ L := pow_nonneg (by linarith) L
      nlinarith
    · push Not at hc0
      have hcα : c * α ^ L < 1 := by
        have h1 : c * α ^ L < (α ^ L)⁻¹ * α ^ L := mul_lt_mul_of_pos_right hc hpow_pos
        rwa [inv_mul_cancel₀ (ne_of_gt hpow_pos)] at h1
      have hpow_lip : ∀ (m : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 →
          (α + t) ^ m ≤ α ^ m + t * (2 * (α + 1)) ^ m := by
        intro m
        induction m with
        | zero => intro t ht _; simp; linarith
        | succ m ih =>
          intro t ht ht1
          have hih := ih t ht ht1
          have hα_le : α ^ m ≤ (2 * (α + 1)) ^ m :=
            pow_le_pow_left₀ (by linarith) (by linarith) m
          have h2_nn : 0 ≤ (2 * (α + 1)) ^ m := pow_nonneg (by linarith) m
          have hstep1 : (α + t) ^ (m + 1) ≤ (α ^ m + t * (2 * (α + 1)) ^ m) * (α + t) := by
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_right hih (by linarith)
          have hstep2 : α ^ m + (α + t) * (2 * (α + 1)) ^ m ≤
              (2 * (α + 1)) * (2 * (α + 1)) ^ m := by
            nlinarith
          have hstep3 : (α ^ m + t * (2 * (α + 1)) ^ m) * (α + t) =
              α ^ (m + 1) + t * (α ^ m + (α + t) * (2 * (α + 1)) ^ m) := by
            rw [pow_succ]; ring
          have hpow2 : (2 * (α + 1)) ^ (m + 1) = 2 * (α + 1) * (2 * (α + 1)) ^ m := pow_succ' _ m
          nlinarith
      let M : ℝ := (2 * (α + 1)) ^ L
      have hM_pos : 0 < M := pow_pos (by linarith) L
      let t : ℝ := min 1 ((1 - c * α ^ L) / (2 * c * M))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le2 : t ≤ (1 - c * α ^ L) / (2 * c * M) := min_le_right _ _
      have htM : t * (2 * c * M) ≤ 1 - c * α ^ L :=
        (le_div_iff₀ (by positivity)).mp ht_le2
      have hlip := hpow_lip L t (le_of_lt ht_pos) ht_le1
      refine ⟨α + t, by linarith, ?_⟩
      have hcmul : c * (α + t) ^ L ≤ c * (α ^ L + t * M) :=
        mul_le_mul_of_nonneg_left hlip (le_of_lt hc0)
      nlinarith
  obtain ⟨β', hβ', hmul⟩ := hex_β
  obtain ⟨hist, chains, hrun, hW, hD⟩ := hgeom β' hβ'
  exact ⟨β', hist, chains, hβ', hrun, by rw [hW, hD]; exact hmul⟩

end ModularFlatPacking
