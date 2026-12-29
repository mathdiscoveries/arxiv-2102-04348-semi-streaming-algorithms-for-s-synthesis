/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Finite-Level Staircase Integrals (`stepIntegral`)

Let `f` be a left-continuous step function with all positive breakpoints among the
positive levels `0 < t_1 < ... < t_m` of `L`. Assume `f` vanishes above the last level,
or on all positive inputs if the list is empty. The finite sum for `∫_0^∞ f(t) dt` is
`stepIntegral L f = ∑_{i=1}^m (t_i - t_{i-1}) * f(t_i)` with `t_0 = 0`.

The integral is linear and monotone. For endpoints in `{0} ∪ L`, the indicator
`1_{t ≤ a}` integrates to `a` when `0 ≤ a`, and `1_{a < t ≤ b}` integrates to `b - a`
when `0 ≤ a ≤ b`. Under the assumptions above, a nonnegative step function that is
positive somewhere on the positive half-line is positive at some positive level in `L`.
Thus `stepIntegral_pos_of_mem` gives a strictly positive integral.

**Refinement invariance**. If the assumptions above hold for `L₁`, including constancy
on each `(t_{i-1}, t_i]` starting at `t_0 = 0`, then adding breakpoints to `L₁` leaves
the integral unchanged.
-/

@[expose] public section

namespace ModularFlatPacking

open Finset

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

/-- Insert a threshold `x` into a sorted list without duplicating an existing entry. -/
noncomputable def insertLevel (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | t :: ts =>
    @ite (List ℝ) (x < t) (Classical.propDecidable _)
      (x :: t :: ts)
      (@ite (List ℝ) (x = t) (Classical.propDecidable _)
        (t :: ts)
        (t :: insertLevel x ts))

section StaircaseLemmas

lemma posLevels_sorted (L : Finset ℝ) : (posLevels L).Pairwise (· < ·) := by
  let _ : DecidableRel (· ≤ · : ℝ → ℝ → Prop) := Classical.decRel _
  have hle : (posLevels L).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (posLevels L).Nodup := Finset.sort_nodup _ _
  exact (hle.and hnd).imp (fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2)

lemma mem_posLevels_iff (L : Finset ℝ) (t : ℝ) :
    t ∈ posLevels L ↔ t ∈ L ∧ 0 < t := by
  let _ : DecidableRel (· ≤ · : ℝ → ℝ → Prop) := Classical.decRel _
  unfold posLevels
  rw [Finset.mem_sort,
    @Finset.mem_filter ℝ (fun x : ℝ => 0 < x) (fun _ => Classical.propDecidable _) L t]

lemma posLevels_pos (L : Finset ℝ) {t : ℝ} (ht : t ∈ posLevels L) : 0 < t :=
  ((mem_posLevels_iff L t).mp ht).2

lemma posLevels_empty : posLevels ∅ = [] := by
  let _ : DecidableRel (· ≤ · : ℝ → ℝ → Prop) := Classical.decRel _
  unfold posLevels
  simp

lemma posLevels_singleton_pos {a : ℝ} (ha : 0 < a) : posLevels {a} = [a] := by
  let _ : DecidableRel (· ≤ · : ℝ → ℝ → Prop) := Classical.decRel _
  have hfilt : @Finset.filter ℝ (fun t : ℝ => 0 < t) (fun _ => Classical.propDecidable _) {a} = {a} := by
    ext x
    rw [@Finset.mem_filter ℝ (fun t : ℝ => 0 < t) (fun _ => Classical.propDecidable _) {a} x]
    simp only [Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl; exact ⟨rfl, ha⟩
  unfold posLevels
  rw [hfilt, Finset.sort_singleton]

lemma staircaseSum_congr (prev : ℝ) (ts : List ℝ) {f g : ℝ → ℝ}
    (h : ∀ t ∈ ts, f t = g t) : staircaseSum prev ts f = staircaseSum prev ts g := by
  induction ts generalizing prev with
  | nil => rfl
  | cons t rest ih =>
    simp only [staircaseSum]
    rw [h t (by simp), ih t (fun s hs => h s (by simp [hs]))]

lemma staircaseSum_nonneg (prev : ℝ) (ts : List ℝ) (f : ℝ → ℝ)
    (hprev : ∀ t ∈ ts, prev ≤ t) (hsort : ts.Pairwise (· ≤ ·))
    (hf : ∀ t ∈ ts, 0 ≤ f t) : 0 ≤ staircaseSum prev ts f := by
  induction ts generalizing prev with
  | nil => simp [staircaseSum]
  | cons t rest ih =>
    simp only [staircaseSum]
    have ht : prev ≤ t := hprev t (by simp)
    have hft : 0 ≤ f t := hf t (by simp)
    have hpair := List.pairwise_cons.mp hsort
    have hrest := ih t hpair.1 hpair.2 (fun s hs => hf s (by simp [hs]))
    have hterm : 0 ≤ (t - prev) * f t := mul_nonneg (by linarith) hft
    linarith

lemma staircaseSum_add (prev : ℝ) (ts : List ℝ) (f g : ℝ → ℝ) :
    staircaseSum prev ts (fun t => f t + g t) =
      staircaseSum prev ts f + staircaseSum prev ts g := by
  induction ts generalizing prev with
  | nil => simp [staircaseSum]
  | cons t rest ih =>
    simp only [staircaseSum, ih t]
    ring

lemma staircaseSum_sub (prev : ℝ) (ts : List ℝ) (f g : ℝ → ℝ) :
    staircaseSum prev ts (fun t => f t - g t) =
      staircaseSum prev ts f - staircaseSum prev ts g := by
  induction ts generalizing prev with
  | nil => simp [staircaseSum]
  | cons t rest ih =>
    simp only [staircaseSum, ih t]
    ring

lemma staircaseSum_mul_left (prev : ℝ) (ts : List ℝ) (c : ℝ) (f : ℝ → ℝ) :
    staircaseSum prev ts (fun t => c * f t) = c * staircaseSum prev ts f := by
  induction ts generalizing prev with
  | nil => simp [staircaseSum]
  | cons t rest ih =>
    simp only [staircaseSum, ih t]
    ring

lemma staircaseSum_sum {ι : Type*} (prev : ℝ) (ts : List ℝ) (s : Finset ι)
    (f : ι → ℝ → ℝ) :
    staircaseSum prev ts (fun t => ∑ i ∈ s, f i t) =
      ∑ i ∈ s, staircaseSum prev ts (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    induction ts generalizing prev with
    | nil => simp [staircaseSum]
    | cons t rest ih =>
      simp only [Finset.sum_empty] at ih ⊢
      simp [staircaseSum, ih t]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [staircaseSum_add, ih]

lemma staircaseSum_mono (prev : ℝ) (ts : List ℝ) {f g : ℝ → ℝ}
    (hprev : ∀ t ∈ ts, prev ≤ t) (hsort : ts.Pairwise (· ≤ ·))
    (hfg : ∀ t ∈ ts, f t ≤ g t) :
    staircaseSum prev ts f ≤ staircaseSum prev ts g := by
  have hnonneg : 0 ≤ staircaseSum prev ts (fun t => g t - f t) :=
    staircaseSum_nonneg prev ts _ hprev hsort (fun t ht => by linarith [hfg t ht])
  rw [staircaseSum_sub] at hnonneg
  linarith

lemma staircaseSum_pos_of_mem (prev : ℝ) (ts : List ℝ) (f : ℝ → ℝ)
    (hprev : ∀ t ∈ ts, prev < t) (hsort : ts.Pairwise (· < ·))
    (hf : ∀ t ∈ ts, 0 ≤ f t) {t₀ : ℝ} (ht₀ : t₀ ∈ ts) (hpos : 0 < f t₀) :
    0 < staircaseSum prev ts f := by
  induction ts generalizing prev with
  | nil => simp at ht₀
  | cons t rest ih =>
    simp only [staircaseSum]
    have hpair := List.pairwise_cons.mp hsort
    have ht_gt : prev < t := hprev t (by simp)
    have hrest_nonneg : 0 ≤ staircaseSum t rest f :=
      staircaseSum_nonneg t rest f (fun s hs => le_of_lt (hpair.1 s hs))
        (hpair.2.imp le_of_lt) (fun s hs => hf s (by simp [hs]))
    have hterm_nonneg : 0 ≤ (t - prev) * f t :=
      mul_nonneg (by linarith) (hf t (by simp))
    simp only [List.mem_cons] at ht₀
    rcases ht₀ with rfl | hmem
    · have hterm_pos : 0 < (t₀ - prev) * f t₀ := mul_pos (by linarith) hpos
      linarith
    · have hrest_pos := ih t hpair.1 hpair.2 (fun s hs => hf s (by simp [hs])) hmem
      linarith

lemma stepIntegral_congr (L : Finset ℝ) {f g : ℝ → ℝ}
    (h : ∀ t ∈ L, 0 < t → f t = g t) : stepIntegral L f = stepIntegral L g :=
  staircaseSum_congr 0 (posLevels L) (fun t ht =>
    let ⟨htL, htpos⟩ := (mem_posLevels_iff L t).mp ht
    h t htL htpos)

lemma stepIntegral_nonneg (L : Finset ℝ) (f : ℝ → ℝ)
    (hf : ∀ t ∈ L, 0 < t → 0 ≤ f t) : 0 ≤ stepIntegral L f :=
  staircaseSum_nonneg 0 (posLevels L) f
    (fun _ ht => le_of_lt (posLevels_pos L ht))
    ((posLevels_sorted L).imp le_of_lt)
    (fun t ht => let ⟨htL, htpos⟩ := (mem_posLevels_iff L t).mp ht; hf t htL htpos)

lemma stepIntegral_add (L : Finset ℝ) (f g : ℝ → ℝ) :
    stepIntegral L (fun t => f t + g t) = stepIntegral L f + stepIntegral L g :=
  staircaseSum_add 0 (posLevels L) f g

lemma stepIntegral_sub (L : Finset ℝ) (f g : ℝ → ℝ) :
    stepIntegral L (fun t => f t - g t) = stepIntegral L f - stepIntegral L g :=
  staircaseSum_sub 0 (posLevels L) f g

lemma stepIntegral_mul_left (L : Finset ℝ) (c : ℝ) (f : ℝ → ℝ) :
    stepIntegral L (fun t => c * f t) = c * stepIntegral L f :=
  staircaseSum_mul_left 0 (posLevels L) c f

lemma stepIntegral_sum {ι : Type*} (L : Finset ℝ) (s : Finset ι) (f : ι → ℝ → ℝ) :
    stepIntegral L (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, stepIntegral L (f i) :=
  staircaseSum_sum 0 (posLevels L) s f

lemma stepIntegral_mono (L : Finset ℝ) {f g : ℝ → ℝ}
    (hfg : ∀ t ∈ L, 0 < t → f t ≤ g t) : stepIntegral L f ≤ stepIntegral L g :=
  staircaseSum_mono 0 (posLevels L)
    (fun _ ht => le_of_lt (posLevels_pos L ht))
    ((posLevels_sorted L).imp le_of_lt)
    (fun t ht => let ⟨htL, htpos⟩ := (mem_posLevels_iff L t).mp ht; hfg t htL htpos)

lemma stepIntegral_pos_of_mem (L : Finset ℝ) (f : ℝ → ℝ)
    (hf : ∀ t ∈ L, 0 < t → 0 ≤ f t) {t₀ : ℝ} (ht₀L : t₀ ∈ L) (ht₀_pos : 0 < t₀)
    (hpos : 0 < f t₀) : 0 < stepIntegral L f :=
  staircaseSum_pos_of_mem 0 (posLevels L) f
    (fun _ ht => posLevels_pos L ht)
    (posLevels_sorted L)
    (fun t ht => let ⟨htL, htpos⟩ := (mem_posLevels_iff L t).mp ht; hf t htL htpos)
    ((mem_posLevels_iff L t₀).mpr ⟨ht₀L, ht₀_pos⟩)
    hpos

/-! ### Refinement Invariance (`stepIntegral_eq_of_subset`) -/

lemma insertLevel_sorted (x : ℝ) : ∀ ts : List ℝ,
    ts.Pairwise (· < ·) → (insertLevel x ts).Pairwise (· < ·) := by
  intro ts
  induction ts with
  | nil => intro _; simp [insertLevel]
  | cons t rest ih =>
    intro hsort
    have hpair := List.pairwise_cons.mp hsort
    unfold insertLevel
    split_ifs with hlt heq
    · rw [List.pairwise_cons]
      refine ⟨?_, hsort⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hyr
      · exact hlt
      · exact lt_trans hlt (hpair.1 y hyr)
    · exact hsort
    · have hgt : t < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      rw [List.pairwise_cons]
      refine ⟨?_, ih hpair.2⟩
      intro y hy
      have hy' : y = x ∨ y ∈ rest := by
        clear hpair ih hgt hlt heq hsort
        induction rest with
        | nil => simpa [insertLevel] using hy
        | cons u us ihu =>
          unfold insertLevel at hy
          split_ifs at hy
          · simp only [List.mem_cons] at hy
            rcases hy with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons.mpr h)
          · exact Or.inr hy
          · simp only [List.mem_cons] at hy
            rcases hy with rfl | h
            · exact Or.inr List.mem_cons_self
            · rcases ihu h with rfl | hus
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ hus)
      rcases hy' with rfl | hyr
      · exact hgt
      · exact hpair.1 y hyr

lemma mem_insertLevel_iff (x : ℝ) : ∀ (ts : List ℝ) (y : ℝ),
    y ∈ insertLevel x ts ↔ y = x ∨ y ∈ ts := by
  intro ts
  induction ts with
  | nil => intro y; simp [insertLevel]
  | cons t rest ih =>
    intro y
    unfold insertLevel
    split_ifs with hlt heq
    · simp
    · subst heq; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih y]; tauto

lemma posLevels_insert_pos (L : Finset ℝ) {x : ℝ} (hx : 0 < x) :
    posLevels (insert x L) = insertLevel x (posLevels L) := by
  have h1 := posLevels_sorted (insert x L)
  have h2 := insertLevel_sorted x (posLevels L) (posLevels_sorted L)
  have hperm : (posLevels (insert x L)).Perm (insertLevel x (posLevels L)) := by
    rw [List.perm_ext_iff_of_nodup (h1.imp ne_of_lt) (h2.imp ne_of_lt)]
    intro y
    rw [mem_posLevels_iff, Finset.mem_insert, mem_insertLevel_iff, mem_posLevels_iff]
    constructor
    · rintro ⟨rfl | hyL, hypos⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hyL, hypos⟩
    · rintro (rfl | ⟨hyL, hypos⟩)
      · exact ⟨Or.inl rfl, hx⟩
      · exact ⟨Or.inr hyL, hypos⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) h1 h2

lemma staircaseSum_insertLevel (x : ℝ) (f : ℝ → ℝ) :
    ∀ (prev : ℝ) (ts : List ℝ), prev < x → ts.Pairwise (· < ·) →
      (∀ t ∈ ts, x < t → (∀ s ∈ ts, x ≤ s → t ≤ s) → f x = f t) →
      ((∀ s ∈ ts, s < x) → f x = 0) →
      staircaseSum prev (insertLevel x ts) f = staircaseSum prev ts f := by
  intro prev ts
  induction ts generalizing prev with
  | nil =>
    intro _ _ _ hzero
    simp only [insertLevel, staircaseSum, hzero (fun _ h => (List.not_mem_nil h).elim),
      mul_zero, add_zero]
  | cons t rest ih =>
    intro hpx hsort hconst hzero
    have hpair := List.pairwise_cons.mp hsort
    unfold insertLevel
    split_ifs with hlt heq
    · have hfx : f x = f t := hconst t List.mem_cons_self hlt (fun s hs _ => by
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hsr
        · exact le_refl s
        · exact le_of_lt (hpair.1 s hsr))
      simp only [staircaseSum, hfx]
      ring
    · rfl
    · simp only [staircaseSum]
      have hgt : t < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hrest := ih t hgt hpair.2
        (fun u hu hxu hmin => hconst u (List.mem_cons_of_mem t hu) hxu (fun s hs hxs => by
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hsr
          · linarith
          · exact hmin s hsr hxs))
        (fun hall => hzero (fun s hs => by
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hsr
          · exact hgt
          · exact hall s hsr))
      rw [hrest]

lemma posLevels_insert_nonpos (L : Finset ℝ) {x : ℝ} (hx : x ≤ 0) :
    posLevels (insert x L) = posLevels L := by
  have hfilt :
      @Finset.filter ℝ (fun t : ℝ => 0 < t) (fun _ => Classical.propDecidable _) (insert x L) =
      @Finset.filter ℝ (fun t : ℝ => 0 < t) (fun _ => Classical.propDecidable _) L := by
    ext y
    rw [@Finset.mem_filter ℝ (fun t : ℝ => 0 < t) (fun _ => Classical.propDecidable _) (insert x L) y,
        @Finset.mem_filter ℝ (fun t : ℝ => 0 < t) (fun _ => Classical.propDecidable _) L y]
    simp only [Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hyL, hypos⟩
      · linarith
      · exact ⟨hyL, hypos⟩
    · rintro ⟨hyL, hypos⟩
      exact ⟨Or.inr hyL, hypos⟩
  unfold posLevels
  rw [hfilt]

/-- **Refinement invariance of `stepIntegral`**
    Let `t_1 < ... < t_m` be the positive levels of `L₁` and set `t_0 = 0`. Suppose `f` is
    constant on each `(t_{i-1}, t_i]` for `1 ≤ i ≤ m`, including the first interval `(0, t_1]`
    when `m > 0`, and vanishes above `t_m` (on all positive inputs if `m = 0`).
    Then every `L₂ ⊇ L₁` gives the same integral. -/
theorem stepIntegral_eq_of_subset {L₁ L₂ : Finset ℝ} (hsub : L₁ ⊆ L₂) (f : ℝ → ℝ)
    (hconst : ∀ x y : ℝ, 0 < x → x ≤ y → (∀ s ∈ L₁, x ≤ s → y ≤ s) → f x = f y)
    (hzero : ∀ x : ℝ, 0 < x → (∀ s ∈ L₁, s < x) → f x = 0) :
    stepIntegral L₂ f = stepIntegral L₁ f := by
  classical
  have hunion : L₁ ∪ (L₂ \ L₁) = L₂ := Finset.union_sdiff_of_subset hsub
  rw [← hunion]
  generalize (L₂ \ L₁) = extra
  induction extra using Finset.induction_on with
  | empty => simp
  | insert x ex hx ih =>
    rw [Finset.union_insert]
    by_cases hxpos : 0 < x
    · have hstep : stepIntegral (insert x (L₁ ∪ ex)) f = stepIntegral (L₁ ∪ ex) f := by
        unfold stepIntegral
        rw [posLevels_insert_pos (L₁ ∪ ex) hxpos]
        exact staircaseSum_insertLevel x f 0 (posLevels (L₁ ∪ ex)) hxpos
          (posLevels_sorted (L₁ ∪ ex))
          (fun t ht hxt hmin => hconst x t hxpos (le_of_lt hxt) (fun s hs hxs =>
            hmin s ((mem_posLevels_iff (L₁ ∪ ex) s).mpr
              ⟨Finset.mem_union_left ex hs, lt_of_lt_of_le hxpos hxs⟩) hxs))
          (fun hall => hzero x hxpos (fun s hs => by
            by_cases hspos : 0 < s
            · exact hall s ((mem_posLevels_iff (L₁ ∪ ex) s).mpr ⟨Finset.mem_union_left ex hs, hspos⟩)
            · linarith))
      rw [hstep, ih]
    · unfold stepIntegral
      rw [posLevels_insert_nonpos (L₁ ∪ ex) (le_of_not_gt hxpos)]
      exact ih

/-- Integral of the indicator `1_{t ≤ a}` equals `a` whenever `0 ≤ a` and `a = 0 ∨ a ∈ L`. -/
theorem stepIntegral_indicator_le (L : Finset ℝ) {a : ℝ} (ha : 0 ≤ a) (hmem : a = 0 ∨ a ∈ L) :
    stepIntegral L (fun t => @ite ℝ (t ≤ a) (Classical.propDecidable _) 1 0) = a := by
  rcases hmem with rfl | haL
  · have heq := stepIntegral_eq_of_subset (Finset.empty_subset L)
      (fun t => @ite ℝ (t ≤ (0 : ℝ)) (Classical.propDecidable _) 1 0)
      (fun x y hx hxy _ => by
        have hx' : ¬ x ≤ 0 := by linarith
        have hy' : ¬ y ≤ 0 := by linarith
        simp [hx', hy'])
      (fun x hx _ => by
        have hx' : ¬ x ≤ 0 := by linarith
        simp [hx'])
    rw [heq]
    simp [stepIntegral, posLevels_empty, staircaseSum]
  · by_cases ha0 : a = 0
    · subst ha0
      have heq := stepIntegral_eq_of_subset (Finset.empty_subset L)
        (fun t => @ite ℝ (t ≤ (0 : ℝ)) (Classical.propDecidable _) 1 0)
        (fun x y hx hxy _ => by
          have hx' : ¬ x ≤ 0 := by linarith
          have hy' : ¬ y ≤ 0 := by linarith
          simp [hx', hy'])
        (fun x hx _ => by
          have hx' : ¬ x ≤ 0 := by linarith
          simp [hx'])
      rw [heq]
      simp [stepIntegral, posLevels_empty, staircaseSum]
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hsub : ({a} : Finset ℝ) ⊆ L := Finset.singleton_subset_iff.mpr haL
      have heq := stepIntegral_eq_of_subset hsub
        (fun t => @ite ℝ (t ≤ a) (Classical.propDecidable _) 1 0)
        (fun x y _ hxy hmin => by
          by_cases hxa : x ≤ a
          · have hya : y ≤ a := hmin a (Finset.mem_singleton_self a) hxa
            simp [hxa, hya]
          · have hya : ¬ y ≤ a := by linarith
            simp [hxa, hya])
        (fun x _ hall => by
          have hax : a < x := hall a (Finset.mem_singleton_self a)
          have hnot : ¬ x ≤ a := not_le.mpr hax
          simp [hnot])
      rw [heq]
      simp [stepIntegral, posLevels_singleton_pos hapos, staircaseSum]

/-- Integral of the half-open indicator `1_{a < t ≤ b}` equals `b - a` whenever `0 ≤ a ≤ b`
    and both endpoints belong to `{0} ∪ L`. -/
theorem stepIntegral_indicator_Ioc (L : Finset ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ha_mem : a = 0 ∨ a ∈ L) (hb_mem : b = 0 ∨ b ∈ L) :
    stepIntegral L (fun t => @ite ℝ (a < t ∧ t ≤ b) (Classical.propDecidable _) 1 0) = b - a := by
  have hpt : ∀ t : ℝ,
      @ite ℝ (a < t ∧ t ≤ b) (Classical.propDecidable _) 1 0 =
      @ite ℝ (t ≤ b) (Classical.propDecidable _) 1 0 -
        @ite ℝ (t ≤ a) (Classical.propDecidable _) 1 0 := by
    intro t
    by_cases h1 : t ≤ a
    · have h2 : t ≤ b := le_trans h1 hab
      simp [h1, h2]
    · by_cases h2 : t ≤ b
      · have hgt : a < t := lt_of_not_ge h1
        simp [h1, h2, hgt]
      · simp [h1, h2]
  calc stepIntegral L (fun t => @ite ℝ (a < t ∧ t ≤ b) (Classical.propDecidable _) 1 0)
      = stepIntegral L (fun t =>
          @ite ℝ (t ≤ b) (Classical.propDecidable _) 1 0 -
            @ite ℝ (t ≤ a) (Classical.propDecidable _) 1 0) :=
        stepIntegral_congr L (fun t _ _ => hpt t)
    _ = stepIntegral L (fun t => @ite ℝ (t ≤ b) (Classical.propDecidable _) 1 0) -
          stepIntegral L (fun t => @ite ℝ (t ≤ a) (Classical.propDecidable _) 1 0) :=
        stepIntegral_sub L _ _
    _ = b - a := by
        rw [stepIntegral_indicator_le L (le_trans ha hab) hb_mem,
            stepIntegral_indicator_le L ha ha_mem]

end StaircaseLemmas

end ModularFlatPacking
