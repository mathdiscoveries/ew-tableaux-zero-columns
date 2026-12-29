/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EwTableauxEulerian

/-!
# Sanity tests, concrete kernel checks, and binder/hypothesis witnesses (`EwTableauxEulerian.Sanity`)

Contains three distinct sections:
1. Affirmative and negative definition tests covering 100% of the Trusted Definition
   Surface of `Challenge.lean` (including the `EWTableau 2` cardinality test
   `card_ewTableau_concrete` and the one-sided `n = 3` set-valued-law fiber-positivity
   check `ew_set_valued_law_n3_strict_positive`; none invoking the compared theorems).
2. Concrete kernel checks proved without invoking the compared theorems: three
   evaluated directly from the definitions (Conjecture 53 at `n = 2`, permutation
   excedance Eulerian counts at `n = 3`, and both sides of the set-valued `(A, B)` law
   at `n = 2` for `A = {1}` and `B = ∅`) and three graph checks (`K_2`, `K_3`, and `P_3`) that compute the
   orientation counts directly from the definitions while evaluating the `betaInv`
   terms via shared library lemmas (`betaInv_two_vertices_adj`, `betaInv_del_contr`,
   and `betaInv_leaf_eq_zero`).
3. Kernel-matched `∃ binders, True` declarations required by the automated witness
   matcher (`*_nonvacuous` for all 14 compared theorems in `Challenge.lean` plus
   `tauBij_three_sets`): 8 data-only **binder-inhabitation checks** (showing only
   that universally quantified domain types are nonempty) and 7 **hypothesis-satisfiability
   witnesses** (showing only that theorem hypotheses are jointly satisfiable; none
   of these `∃ ..., True` declarations tests the equation sides of the theorem).
-/

@[expose] public section

namespace EwTableauxEulerian.Sanity

/-! ## Concrete sample objects for definition tests -/

/-- Sample size-3 EW-tableau with `nonTopRows = {1}`, `cols = {0, 2}`,
`allOneCols = {0}`, `colsWithZero = {2}`, `allZeroRows = {1}`, `rowsWithOne = ∅`. -/
def sampleTab : EWTableau 3 where
  nonTopRows := {(1 : Fin 3)}
  entry := fun r c => if r = none ∧ c ≠ (1 : Fin 3) then 1 else 0
  top_row_ones := fun c hc => by
    fin_cases c <;> simp_all
  nonTop_row_has_zero := fun r hr => by
    have hr1 : r = (1 : Fin 3) := Finset.mem_singleton.mp hr
    subst hr1
    exact ⟨(2 : Fin 3), by decide, by decide, by decide⟩
  no_forbidden_rect := fun r₁ r₂ c₁ c₂ h11 h12 h21 _ hlt _ => by
    cases r₁ with
    | none =>
      have hc1 : c₁ ≠ (1 : Fin 3) := by simpa using h11.1
      have hc2 : c₂ ≠ (1 : Fin 3) := by simpa using h12.1
      simp [hc1, hc2]
    | some a =>
      cases r₂ with
      | none => exact False.elim hlt
      | some b =>
        have ha : a = (1 : Fin 3) := Finset.mem_singleton.mp h11.2.1
        have hb : b = (1 : Fin 3) := Finset.mem_singleton.mp h21.2.1
        subst ha; subst hb
        exact absurd hlt (lt_irrefl _)
  entry_default := fun r c hnot => by
    cases r with
    | none =>
      have hc : c = (1 : Fin 3) := by
        by_contra hne
        exact hnot ⟨by simpa using hne, trivial⟩
      simp [hc]
    | some _ => simp

/-- Sample size-3 EW-tableau with `nonTopRows = {0}`, `cols = {1, 2}`,
entry `(0, 1) = 0`, entry `(0, 2) = 1`: `colsWithZero = {1}`, `allOneCols = {2}`,
`rowsWithOne = {0}`, `allZeroRows = ∅`. -/
def sampleTabOne : EWTableau 3 where
  nonTopRows := {(0 : Fin 3)}
  entry := fun r c =>
    match r with
    | none => if c ≠ (0 : Fin 3) then 1 else 0
    | some a => if a = (0 : Fin 3) ∧ c = (2 : Fin 3) then 1 else 0
  top_row_ones := fun c hc => by
    fin_cases c <;> simp_all
  nonTop_row_has_zero := fun r hr => by
    have hr0 : r = (0 : Fin 3) := Finset.mem_singleton.mp hr
    subst hr0
    exact ⟨(1 : Fin 3), by decide, by decide, by decide⟩
  no_forbidden_rect := fun r₁ r₂ c₁ c₂ h11 h12 h21 _ hlt _ => by
    cases r₁ with
    | none =>
      have hc1 : c₁ ≠ (0 : Fin 3) := by simpa using h11.1
      have hc2 : c₂ ≠ (0 : Fin 3) := by simpa using h12.1
      simp [hc1, hc2]
    | some a =>
      cases r₂ with
      | none => exact False.elim hlt
      | some b =>
        have ha : a = (0 : Fin 3) := Finset.mem_singleton.mp h11.2.1
        have hb : b = (0 : Fin 3) := Finset.mem_singleton.mp h21.2.1
        subst ha; subst hb
        exact absurd hlt (lt_irrefl _)
  entry_default := fun r c hnot => by
    cases r with
    | none =>
      have hc : c = (0 : Fin 3) := by
        by_contra hne
        exact hnot ⟨by simpa using hne, trivial⟩
      simp [hc]
    | some a =>
      fin_cases a <;> fin_cases c <;> simp_all [isCell]

/-- 3-cycle permutation `[1, 2, 0]` on `Fin 3`. -/
def samplePerm : Equiv.Perm (Fin 3) where
  toFun := fun i => match i with
    | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩
  invFun := fun i => match i with
    | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

/-- Acyclic bipolar orientation `0 → 1` of `K_2`. -/
def k2Ori : Orientation (⊤ : SimpleGraph (Fin 2)) where
  dir := fun u v => decide (u < v)
  adj_of_dir := fun u v h => by
    have hlt : u < v := of_decide_eq_true h
    exact ne_of_lt hlt
  antisymm_of_adj := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all

/-- Cyclic orientation `0 → 1 → 2 → 0` of `K_3`. -/
def c3Ori : Orientation (⊤ : SimpleGraph (Fin 3)) where
  dir := fun u v => decide ((u.val + 1) % 3 = v.val)
  adj_of_dir := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all
  antisymm_of_adj := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all

/-- Size-2 EW-tableau with `nonTopRows = ∅` (`colsWithZero = ∅`, `allOneCols = {0, 1}`). -/
def tab2Empty : EWTableau 2 where
  nonTopRows := ∅
  entry := fun r _ => match r with | none => 1 | some _ => 0
  top_row_ones := fun _ _ => rfl
  nonTop_row_has_zero := fun _ hr => False.elim (by simp at hr)
  no_forbidden_rect := fun r₁ _ _ _ h11 _ _ _ _ _ => by
    cases r₁ with
    | none => simp
    | some _ => simp [isCell] at h11
  entry_default := fun r _ hnot => by
    cases r with
    | none => exact False.elim (hnot ⟨by simp, trivial⟩)
    | some _ => rfl

/-- Size-2 EW-tableau with `nonTopRows = {0}` (`colsWithZero = {1}`, `rowsWithOne = ∅`). -/
def tab2Row0 : EWTableau 2 where
  nonTopRows := {(0 : Fin 2)}
  entry := fun r c =>
    match r with
    | none => if c = (1 : Fin 2) then 1 else 0
    | some _ => 0
  top_row_ones := fun c hc => by
    fin_cases c <;> simp_all
  nonTop_row_has_zero := fun r hr => by
    have hr0 : r = (0 : Fin 2) := Finset.mem_singleton.mp hr
    subst hr0
    exact ⟨(1 : Fin 2), by decide, by decide, rfl⟩
  no_forbidden_rect := fun r₁ r₂ c₁ c₂ h11 h12 h21 _ hlt hclt => by
    cases r₁ with
    | none =>
      have hc1 : c₁ = (1 : Fin 2) := by
        have hne : c₁ ≠ (0 : Fin 2) := by simpa using h11.1
        fin_cases c₁ <;> simp_all
      have hc2 : c₂ = (1 : Fin 2) := by
        have hne : c₂ ≠ (0 : Fin 2) := by simpa using h12.1
        fin_cases c₂ <;> simp_all
      subst hc1; subst hc2
      exact absurd hclt (lt_irrefl _)
    | some a =>
      cases r₂ with
      | none => exact False.elim hlt
      | some b =>
        have ha : a = (0 : Fin 2) := Finset.mem_singleton.mp h11.2.1
        have hb : b = (0 : Fin 2) := Finset.mem_singleton.mp h21.2.1
        subst ha; subst hb
        exact absurd hlt (lt_irrefl _)
  entry_default := fun r c hnot => by
    cases r with
    | none =>
      fin_cases c
      · rfl
      · exact False.elim (hnot ⟨by decide, trivial⟩)
    | some _ => rfl

/-- Sample size-3 EW-tableau with `nonTopRows = {0}`, entry `(0, 1) = 1`, entry `(0, 2) = 0`,
giving `XSet = {2}` and `YSet = {0}` directly from the definition. -/
def sampleTabSetVal : EWTableau 3 where
  nonTopRows := {(0 : Fin 3)}
  entry := fun r c =>
    match r with
    | none => if c ≠ (0 : Fin 3) then 1 else 0
    | some a => if a = (0 : Fin 3) ∧ c = (1 : Fin 3) then 1 else 0
  top_row_ones := fun c hc => by
    fin_cases c <;> simp_all
  nonTop_row_has_zero := fun r hr => by
    have hr0 : r = (0 : Fin 3) := Finset.mem_singleton.mp hr
    subst hr0
    exact ⟨(2 : Fin 3), by decide, by decide, by decide⟩
  no_forbidden_rect := fun r₁ r₂ c₁ c₂ h11 h12 h21 _ hlt _ => by
    cases r₁ with
    | none =>
      have hc1 : c₁ ≠ (0 : Fin 3) := by simpa using h11.1
      have hc2 : c₂ ≠ (0 : Fin 3) := by simpa using h12.1
      simp [hc1, hc2]
    | some a =>
      cases r₂ with
      | none => exact False.elim hlt
      | some b =>
        have ha : a = (0 : Fin 3) := Finset.mem_singleton.mp h11.2.1
        have hb : b = (0 : Fin 3) := Finset.mem_singleton.mp h21.2.1
        subst ha; subst hb
        exact absurd hlt (lt_irrefl _)
  entry_default := fun r c hnot => by
    cases r with
    | none =>
      have hc : c = (0 : Fin 3) := by
        by_contra hne
        exact hnot ⟨by simpa using hne, trivial⟩
      simp [hc]
    | some a =>
      fin_cases a <;> fin_cases c <;> simp_all [isCell]

/-- Path graph `P_3` (`0 - 1 - 2`) on `Fin 3`. -/
def p3Graph : SimpleGraph (Fin 3) where
  Adj a b := (a.val + 1 = b.val) ∨ (b.val + 1 = a.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by omega⟩

instance instDecidableP3Graph : DecidableRel p3Graph.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1 = b.val) ∨ (b.val + 1 = a.val)))

/-- Acyclic bipolar orientation `0 → 1 → 2`, `0 → 2` of `K_3`. -/
def k3Ori : Orientation (⊤ : SimpleGraph (Fin 3)) where
  dir := fun u v => decide (u < v)
  adj_of_dir := fun u v h => ne_of_lt (of_decide_eq_true h)
  antisymm_of_adj := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all

/-- Acyclic bipolar orientation `0 → 1 → 2` of `P_3`. -/
def p3Ori : Orientation p3Graph where
  dir := fun u v => decide (u.val + 1 = v.val)
  adj_of_dir := fun u v h => Or.inl (of_decide_eq_true h)
  antisymm_of_adj := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [p3Graph]

/-- Direct exhaustive classification of `EWTableau 2` from the structure axioms
(without invoking `card_ewTableau`). -/
private theorem ewTableau2_eq_or (T : EWTableau 2) : T = tab2Empty ∨ T = tab2Row0 := by
  have h1 : (1 : Fin 2) ∉ T.nonTopRows := by
    intro hmem
    obtain ⟨c, _, hlt, _⟩ := T.nonTop_row_has_zero (1 : Fin 2) hmem
    fin_cases c <;> simp at hlt
  by_cases h0 : (0 : Fin 2) ∈ T.nonTopRows
  · have hR : T.nonTopRows = {(0 : Fin 2)} := by
      ext x; fin_cases x <;> simp [h0, h1]
    refine Or.inr (EWTableauOn.ext hR ?_)
    intro r c hcell
    cases r with
    | none =>
      have hc : c = (1 : Fin 2) := by
        have hne : c ≠ (0 : Fin 2) := by simpa [hR] using hcell.1
        fin_cases c <;> simp_all
      subst hc
      rw [T.top_row_ones (1 : Fin 2) hcell.1]
      rfl
    | some a =>
      have ha : a = (0 : Fin 2) := by
        have hmem : a ∈ ({(0 : Fin 2)} : Finset (Fin 2)) := hR ▸ hcell.2.1
        exact Finset.mem_singleton.mp hmem
      have hc : c = (1 : Fin 2) := by
        have hlt : a < c := hcell.2.2
        subst ha
        fin_cases c <;> simp_all
      subst ha; subst hc
      obtain ⟨c', _, hlt', he0⟩ := T.nonTop_row_has_zero (0 : Fin 2) h0
      have hc' : c' = (1 : Fin 2) := by
        fin_cases c' <;> simp_all
      subst hc'
      exact he0
  · have hR : T.nonTopRows = ∅ := by
      ext x; fin_cases x <;> simp [h0, h1]
    refine Or.inl (EWTableauOn.ext hR ?_)
    intro r c hcell
    cases r with
    | none =>
      rw [T.top_row_ones c hcell.1]
      rfl
    | some a =>
      have hmem : a ∈ (∅ : Finset (Fin 2)) := hR ▸ hcell.2.1
      exact False.elim (by simp at hmem)

/-- Direct bijection `Bool ≃ EWTableau 2` constructed from `ewTableau2_eq_or`. -/
private def ewTab2Equiv : Bool ≃ EWTableau 2 where
  toFun := fun b => if b then tab2Row0 else tab2Empty
  invFun := fun T => decide ((0 : Fin 2) ∈ T.nonTopRows)
  left_inv := fun b => by cases b <;> decide
  right_inv := fun T => by
    rcases ewTableau2_eq_or T with rfl | rfl <;> simp [tab2Empty, tab2Row0]

/-! ## Affirmative and negative definition tests (100% of Challenge.lean surface) -/

theorem eulerianNumber_values :
    eulerianNumber 3 0 = 1 ∧
    eulerianNumber 3 1 = 4 ∧
    eulerianNumber 3 2 = 1 ∧
    eulerianNumber 4 1 = 11 := by
  decide

theorem eulerianNumber_neg : eulerianNumber 3 3 ≠ 1 := by decide

theorem isCell_positive :
    isCell ({⟨0, by decide⟩} : Finset (Fin 3)) (some ⟨0, by decide⟩) ⟨2, by decide⟩ := by
  decide

theorem isCell_negative_row_ge_col :
    ¬ isCell ({⟨1, by decide⟩} : Finset (Fin 3)) (some ⟨1, by decide⟩) ⟨0, by decide⟩ := by
  decide

theorem rowLt_none_some :
    rowLt (none : Option (Fin 3)) (some ⟨0, by decide⟩) := by
  decide

theorem rowLt_not_some_none :
    ¬ rowLt (some ⟨0, by decide⟩) (none : Option (Fin 3)) := by
  decide

theorem card_ewTableau_concrete : Fintype.card (EWTableau 2) = 2 := by
  rw [← Fintype.card_congr ewTab2Equiv]; decide

theorem card_ewTableau_neg : Fintype.card (EWTableau 2) ≠ 3 := by
  rw [card_ewTableau_concrete]; decide

theorem card_ewTableauOn_pos : Fintype.card (EWTableauOn (Fin 2)) = 2 := by
  change Fintype.card (EWTableau 2) = 2
  exact card_ewTableau_concrete

theorem card_ewTableauOn_neg : Fintype.card (EWTableauOn (Fin 2)) ≠ 3 := by
  change Fintype.card (EWTableau 2) ≠ 3
  exact card_ewTableau_neg

theorem cols_pos : (⟨1, by decide⟩ : Fin 3) ∈ EWTableauOn.cols sampleTabOne := by
  rw [EWTableauOn.mem_cols_iff]; decide

theorem cols_neg : (⟨0, by decide⟩ : Fin 3) ∉ EWTableauOn.cols sampleTabOne := by
  rw [EWTableauOn.mem_cols_iff]; decide

theorem colsWithZero_pos : (⟨1, by decide⟩ : Fin 3) ∈ EWTableauOn.colsWithZero sampleTabOne := by
  rw [EWTableauOn.mem_colsWithZero_iff]
  exact ⟨by decide, ⟨0, by decide⟩, Finset.mem_singleton_self _, by decide, by decide⟩

theorem colsWithZero_neg : (⟨2, by decide⟩ : Fin 3) ∉ EWTableauOn.colsWithZero sampleTabOne := by
  rw [EWTableauOn.mem_colsWithZero_iff]
  rintro ⟨_, r, hr, _, h0⟩
  have hr0 : r = ⟨0, by decide⟩ := Finset.mem_singleton.mp hr
  subst hr0
  exact (by decide : (1 : Fin 2) ≠ 0) h0

theorem xSet_pos : (⟨1, by decide⟩ : Fin 3) ∈ XSet sampleTabOne := colsWithZero_pos

theorem xSet_neg : (⟨2, by decide⟩ : Fin 3) ∉ XSet sampleTabOne := colsWithZero_neg

theorem allOneCols_pos : (⟨2, by decide⟩ : Fin 3) ∈ EWTableauOn.allOneCols sampleTabOne := by
  rw [EWTableauOn.mem_allOneCols_iff]
  refine ⟨by decide, fun r hr _ => ?_⟩
  have hr0 : r = ⟨0, by decide⟩ := Finset.mem_singleton.mp hr
  subst hr0
  rfl

theorem allOneCols_neg : (⟨1, by decide⟩ : Fin 3) ∉ EWTableauOn.allOneCols sampleTabOne := by
  rw [EWTableauOn.mem_allOneCols_iff]
  rintro ⟨_, hall⟩
  have h1 := hall ⟨0, by decide⟩ (Finset.mem_singleton_self _) (by decide)
  exact (by decide : (0 : Fin 2) ≠ 1) h1

theorem rowsWithOne_pos : (⟨0, by decide⟩ : Fin 3) ∈ EWTableauOn.rowsWithOne sampleTabOne := by
  rw [EWTableauOn.mem_rowsWithOne_iff]
  exact ⟨Finset.mem_singleton_self _, ⟨2, by decide⟩, by decide, by decide, rfl⟩

theorem rowsWithOne_neg : (⟨1, by decide⟩ : Fin 3) ∉ EWTableauOn.rowsWithOne sampleTabOne := by
  rw [EWTableauOn.mem_rowsWithOne_iff]
  rintro ⟨h, _⟩
  exact (by decide : (⟨1, by decide⟩ : Fin 3) ∉ ({⟨0, by decide⟩} : Finset (Fin 3))) h

theorem ySet_pos : (⟨0, by decide⟩ : Fin 3) ∈ YSet sampleTabOne := rowsWithOne_pos

theorem ySet_neg : (⟨1, by decide⟩ : Fin 3) ∉ YSet sampleTabOne := rowsWithOne_neg

theorem allZeroRows_pos : (⟨1, by decide⟩ : Fin 3) ∈ EWTableauOn.allZeroRows sampleTab := by
  rw [EWTableauOn.mem_allZeroRows_iff]
  exact ⟨Finset.mem_singleton_self _, fun _ _ _ => by simp [sampleTab]⟩

theorem allZeroRows_neg : (⟨0, by decide⟩ : Fin 3) ∉ EWTableauOn.allZeroRows sampleTabOne := by
  rw [EWTableauOn.mem_allZeroRows_iff]
  rintro ⟨_, hall⟩
  have h0 := hall ⟨2, by decide⟩ (by decide) (by decide)
  exact (by decide : (1 : Fin 2) ≠ 0) h0

theorem descentBottoms_pos : (⟨0, by decide⟩ : Fin 3) ∈ descentBottoms samplePerm := by decide

theorem descentBottoms_neg : (⟨2, by decide⟩ : Fin 3) ∉ descentBottoms samplePerm := by decide

theorem ascentTops_pos : ascentTops samplePerm = {⟨2, by decide⟩} := by
  ext x; fin_cases x <;> decide

theorem ascentTops_neg : (⟨0, by decide⟩ : Fin 3) ∉ ascentTops samplePerm := by decide

theorem ascCount_pos : ascCount samplePerm = 1 := by
  rw [ascCount, ascentTops_pos]; decide

theorem ascCount_neg : ascCount samplePerm ≠ 2 := by
  rw [ascCount_pos]; decide

theorem bigDescentBottoms_pos : bigDescentBottoms samplePerm = {⟨0, by decide⟩} := by
  ext x; fin_cases x <;> decide

theorem bigDescentBottoms_neg :
    (⟨0, by decide⟩ : Fin 3) ∉
      bigDescentBottoms (Equiv.swap (⟨0, by decide⟩ : Fin 3) ⟨1, by decide⟩) := by
  decide

theorem bigDesCount_pos : bigDesCount samplePerm = 1 := by
  rw [bigDesCount, bigDescentBottoms_pos]; decide

theorem bigDesCount_neg : bigDesCount samplePerm ≠ 0 := by
  rw [bigDesCount_pos]; decide

theorem rtlMinima_pos : (⟨0, by decide⟩ : Fin 3) ∈ rtlMinima samplePerm := by decide

theorem rtlMinima_neg : (⟨1, by decide⟩ : Fin 3) ∉ rtlMinima samplePerm := by decide

theorem rtlMaxima_pos : (⟨2, by decide⟩ : Fin 3) ∈ rtlMaxima samplePerm := by decide

theorem rtlMaxima_neg : (⟨1, by decide⟩ : Fin 3) ∉ rtlMaxima samplePerm := by decide

theorem defValues_pos : (⟨0, by decide⟩ : Fin 3) ∈ defValues samplePerm := by decide

theorem defValues_neg : (⟨1, by decide⟩ : Fin 3) ∉ defValues samplePerm := by decide

theorem defValuesOn_pos : (⟨0, by decide⟩ : Fin 3) ∈ defValuesOn samplePerm := by decide

theorem defValuesOn_neg : (⟨1, by decide⟩ : Fin 3) ∉ defValuesOn samplePerm := by decide

theorem excValues_pos : (⟨1, by decide⟩ : Fin 3) ∈ excValues samplePerm := by decide

theorem excValues_neg : (⟨0, by decide⟩ : Fin 3) ∉ excValues samplePerm := by decide

theorem excValuesOn_pos : (⟨1, by decide⟩ : Fin 3) ∈ excValuesOn samplePerm := by decide

theorem excValuesOn_neg : (⟨0, by decide⟩ : Fin 3) ∉ excValuesOn samplePerm := by decide

theorem fixedPoints_pos :
    (⟨0, by decide⟩ : Fin 3) ∈ fixedPoints (Equiv.swap (⟨1, by decide⟩ : Fin 3) ⟨2, by decide⟩) := by
  decide

theorem fixedPoints_neg :
    (⟨1, by decide⟩ : Fin 3) ∉ fixedPoints (Equiv.swap (⟨1, by decide⟩ : Fin 3) ⟨2, by decide⟩) := by
  decide

theorem fixedPointsOn_pos :
    (⟨0, by decide⟩ : Fin 3) ∈ fixedPointsOn (Equiv.swap (⟨1, by decide⟩ : Fin 3) ⟨2, by decide⟩) := by
  decide

theorem fixedPointsOn_neg :
    (⟨1, by decide⟩ : Fin 3) ∉ fixedPointsOn (Equiv.swap (⟨1, by decide⟩ : Fin 3) ⟨2, by decide⟩) := by
  decide

theorem isPsiWord_pos :
    IsPsiWord sampleTab (Equiv.swap (⟨1, by decide⟩ : Fin 3) ⟨2, by decide⟩) := by
  refine ⟨?_, ?_⟩
  · ext x; fin_cases x <;> decide
  · intro r hr c hc hlt
    have hr1 : r = ⟨1, by decide⟩ := Finset.mem_singleton.mp hr
    subst hr1
    fin_cases c
    · exact absurd hlt (by decide)
    · exact absurd (Finset.mem_singleton_self _) hc
    · simp [sampleTab]

theorem isPsiWord_neg : ¬ IsPsiWord sampleTab (Equiv.refl (Fin 3)) := by
  intro h
  have h1 : (⟨1, by decide⟩ : Fin 3) ∈ descentBottoms (Equiv.refl (Fin 3)) :=
    h.1 ▸ Finset.mem_singleton_self _
  exact (by decide : (⟨1, by decide⟩ : Fin 3) ∉ descentBottoms (Equiv.refl (Fin 3))) h1

theorem isFoataCut_pos : IsFoataCut (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) := by
  refine ⟨?_, ?_⟩
  · intro i _ hnot
    exfalso
    exact hnot (by fin_cases i <;> decide)
  · intro i _
    refine ⟨i, le_refl i, fun q hsq hqi => absurd hqi (not_lt.mpr hsq), ?_, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, by decide⟩, rfl, by decide⟩

theorem isFoataCut_negative_wrong_perm :
    ¬ IsFoataCut (Equiv.refl (Fin 2)) (Equiv.swap (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩) := by
  intro h
  have hmin : (Equiv.refl (Fin 2)) ⟨0, by decide⟩ ∈ rtlMinima (Equiv.refl (Fin 2)) := by decide
  obtain ⟨s, hsle, _, _, heq⟩ := h.2 ⟨0, by decide⟩ hmin
  have hs0 : s = ⟨0, by decide⟩ := Fin.ext (Nat.le_zero.mp hsle)
  rw [hs0] at heq
  exact (by decide : Equiv.swap (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ ⟨0, by decide⟩) heq

theorem orientation_pos : Nonempty (Orientation (⊤ : SimpleGraph (Fin 2))) := ⟨k2Ori⟩

theorem orientation_neg : ¬ IsEmpty (Orientation (⊤ : SimpleGraph (Fin 2))) :=
  not_isEmpty_iff.mpr ⟨k2Ori⟩

theorem reachable_pos : Orientation.Reachable k2Ori ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  Relation.TransGen.single rfl

theorem reachable_neg : ¬ Orientation.Reachable k2Ori ⟨1, by decide⟩ ⟨0, by decide⟩ := by
  intro h
  cases h with
  | single h1 => exact (by decide : k2Ori.dir ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ true) h1
  | tail h1 h2 =>
    rename_i b
    fin_cases b
    · exact (by decide : k2Ori.dir ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ true) h2
    · exact (by decide : k2Ori.dir ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ true) h2

theorem isAcyclic_pos : Orientation.IsAcyclic k2Ori := by
  intro v h
  have hlt : ∀ a b : Fin 2, k2Ori.Reachable a b → a < b := by
    intro a b hr
    induction hr with
    | single h1 => exact of_decide_eq_true h1
    | tail _ h2 ih => exact lt_trans ih (of_decide_eq_true h2)
  exact lt_irrefl v (hlt v v h)

theorem isAcyclic_neg : ¬ Orientation.IsAcyclic c3Ori := by
  intro h
  have h01 : c3Ori.Reachable ⟨0, by decide⟩ ⟨1, by decide⟩ := Relation.TransGen.single rfl
  have h02 : c3Ori.Reachable ⟨0, by decide⟩ ⟨2, by decide⟩ := Relation.TransGen.tail h01 rfl
  have h00 : c3Ori.Reachable ⟨0, by decide⟩ ⟨0, by decide⟩ := Relation.TransGen.tail h02 rfl
  exact h ⟨0, by decide⟩ h00

theorem isSource_pos : Orientation.IsSource k2Ori ⟨0, by decide⟩ := by
  intro w; fin_cases w <;> rfl

theorem isSource_neg : ¬ Orientation.IsSource k2Ori ⟨1, by decide⟩ := by
  intro h
  exact (by decide : k2Ori.dir ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ false) (h ⟨0, by decide⟩)

theorem isSink_pos : Orientation.IsSink k2Ori ⟨1, by decide⟩ := by
  intro w; fin_cases w <;> rfl

theorem isSink_neg : ¬ Orientation.IsSink k2Ori ⟨0, by decide⟩ := by
  intro h
  exact (by decide : k2Ori.dir ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ false) (h ⟨1, by decide⟩)

theorem isBipolar_pos : Orientation.IsBipolar k2Ori ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  refine ⟨isAcyclic_pos, ?_, ?_⟩
  · intro x; fin_cases x
    · exact ⟨fun _ => rfl, fun _ => isSource_pos⟩
    · exact ⟨fun h => absurd h isSource_neg, fun h => absurd h (by decide)⟩
  · intro x; fin_cases x
    · exact ⟨fun h => absurd h isSink_neg, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => rfl, fun _ => isSink_pos⟩

theorem isBipolar_neg : ¬ Orientation.IsBipolar k2Ori ⟨1, by decide⟩ ⟨0, by decide⟩ := by
  intro h
  exact isSource_neg ((h.2.1 ⟨1, by decide⟩).mpr rfl)

theorem chromPoly_pos : (chromPoly (⊤ : SimpleGraph (Fin 2))).eval 1 = 0 :=
  chromPoly_eval_one_eq_zero_of_adj (⊤ : SimpleGraph (Fin 2)) (by decide : (⊤ : SimpleGraph (Fin 2)).Adj ⟨0, by decide⟩ ⟨1, by decide⟩)

theorem chromPoly_neg : (chromPoly (⊤ : SimpleGraph (Fin 2))).eval 1 ≠ 1 := by
  rw [chromPoly_pos]; decide

theorem betaInv_pos : betaInv (⊤ : SimpleGraph (Fin 2)) = 1 :=
  betaInv_two_vertices_adj (⊤ : SimpleGraph (Fin 2)) (by decide) (by decide : (⊤ : SimpleGraph (Fin 2)).Adj ⟨0, by decide⟩ ⟨1, by decide⟩)

theorem betaInv_neg : betaInv (⊤ : SimpleGraph (Fin 2)) ≠ 0 := by
  rw [betaInv_pos]; decide

theorem bipolarCount_pos :
    bipolarCount (⊤ : SimpleGraph (Fin 2)) ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by
  unfold bipolarCount
  classical
  have h1 :
      Fintype.card { O : Orientation (⊤ : SimpleGraph (Fin 2)) //
        O.IsBipolar ⟨0, by decide⟩ ⟨1, by decide⟩ } = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨k2Ori, isBipolar_pos⟩, ?_⟩
    rintro ⟨O, hO⟩
    apply Subtype.ext
    have hsrc : O.IsSource ⟨0, by decide⟩ := (hO.2.1 ⟨0, by decide⟩).mpr rfl
    have h10 : O.dir ⟨1, by decide⟩ ⟨0, by decide⟩ = false := hsrc ⟨1, by decide⟩
    have h01 : O.dir ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
      have hanti := O.antisymm_of_adj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      rw [h10] at hanti
      exact hanti
    have h00 : O.dir ⟨0, by decide⟩ ⟨0, by decide⟩ = false := O.dir_self ⟨0, by decide⟩
    have h11 : O.dir ⟨1, by decide⟩ ⟨1, by decide⟩ = false := O.dir_self ⟨1, by decide⟩
    apply Orientation.ext
    funext u v
    fin_cases u <;> fin_cases v
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  convert h1

theorem bipolarCount_neg :
    bipolarCount (⊤ : SimpleGraph (Fin 2)) ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ 0 := by
  rw [bipolarCount_pos]; decide

theorem deleteVertex_pos :
    (deleteVertex (⊤ : SimpleGraph (Fin 3)) ⟨2, by decide⟩).Adj
      ⟨⟨0, by decide⟩, by decide⟩ ⟨⟨1, by decide⟩, by decide⟩ := by
  decide

theorem deleteVertex_neg :
    ¬ (deleteVertex (⊤ : SimpleGraph (Fin 3)) ⟨2, by decide⟩).Adj
      ⟨⟨0, by decide⟩, by decide⟩ ⟨⟨0, by decide⟩, by decide⟩ := by
  decide

theorem ew_set_valued_law_n3_strict_positive :
    0 < Fintype.card { T : EWTableau 3 // XSet T = {⟨2, by decide⟩} ∧ YSet T = {⟨0, by decide⟩} } := by
  rw [Fintype.card_pos_iff]
  refine ⟨⟨sampleTabSetVal, ?_, ?_⟩⟩
  · ext c
    rw [XSet, EWTableauOn.mem_colsWithZero_iff]
    fin_cases c
    · simp [sampleTabSetVal]
    · simp only [Finset.mem_singleton, sampleTabSetVal, Fin.isValue]
      constructor
      · rintro ⟨_, r, hr, _, h0⟩
        subst hr
        exact False.elim ((by decide : (1 : Fin 2) ≠ 0) h0)
      · intro h; exact False.elim ((by decide : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩) h)
    · simp only [Finset.mem_singleton]
      constructor
      · intro _; decide
      · intro _; exact ⟨by decide, ⟨0, by decide⟩, Finset.mem_singleton_self _, by decide, by decide⟩
  · ext r
    rw [YSet, EWTableauOn.mem_rowsWithOne_iff]
    fin_cases r
    · simp only [Finset.mem_singleton]
      constructor
      · intro _; decide
      · intro _; exact ⟨Finset.mem_singleton_self _, ⟨1, by decide⟩, by decide, by decide, by decide⟩
    · simp [sampleTabSetVal]
    · simp [sampleTabSetVal]

/-! ## Concrete kernel checks (no compared theorems invoked; orientation counts direct, graph betaInv via shared lemmas) -/

private theorem tab2Empty_colsWithZero : tab2Empty.colsWithZero = ∅ := by
  ext c
  simp [EWTableauOn.mem_colsWithZero_iff, tab2Empty]

private theorem tab2Row0_colsWithZero : tab2Row0.colsWithZero = {(1 : Fin 2)} := by
  ext c
  rw [EWTableauOn.mem_colsWithZero_iff]
  fin_cases c
  · simp [tab2Row0]
  · simp only [Finset.mem_singleton]
    constructor
    · intro _; decide
    · intro _; exact ⟨by decide, (0 : Fin 2), Finset.mem_singleton_self _, by decide, rfl⟩

private theorem tab2Row0_rowsWithOne : tab2Row0.rowsWithOne = ∅ := by
  ext r
  simp [EWTableauOn.mem_rowsWithOne_iff, tab2Row0]

/-- Direct `n = 2` check of Conjecture 53 (`k = 0, 1`) from `ewTableau2_eq_or`
without invoking `conjecture53_all_n` or `card_ewTableau`. -/
theorem direct_conjecture53_n2 :
    Fintype.card { T : EWTableau 2 // T.colsWithZero.card = 0 } = eulerianNumber 2 0 ∧
    Fintype.card { T : EWTableau 2 // T.colsWithZero.card = 1 } = eulerianNumber 2 1 := by
  have hk0 : Fintype.card { T : EWTableau 2 // T.colsWithZero.card = 0 } = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨tab2Empty, by rw [tab2Empty_colsWithZero]; rfl⟩, ?_⟩
    rintro ⟨T, hT⟩
    apply Subtype.ext
    rcases ewTableau2_eq_or T with rfl | rfl
    · rfl
    · rw [tab2Row0_colsWithZero] at hT; simp at hT
  have hk1 : Fintype.card { T : EWTableau 2 // T.colsWithZero.card = 1 } = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨tab2Row0, by rw [tab2Row0_colsWithZero]; rfl⟩, ?_⟩
    rintro ⟨T, hT⟩
    apply Subtype.ext
    rcases ewTableau2_eq_or T with rfl | rfl
    · rw [tab2Empty_colsWithZero] at hT; simp at hT
    · rfl
  rw [hk0, hk1]
  decide

/-- Direct `n = 3` permutation excedance-count check against `eulerianNumber 3 k`
by kernel decision without invoking `card_perm_excCount_eq_eulerianNumber`. -/
theorem direct_perm_excCount_n3 :
    Fintype.card { τ : Equiv.Perm (Fin 3) // (excValues τ).card = 0 } = eulerianNumber 3 0 ∧
    Fintype.card { τ : Equiv.Perm (Fin 3) // (excValues τ).card = 1 } = eulerianNumber 3 1 ∧
    Fintype.card { τ : Equiv.Perm (Fin 3) // (excValues τ).card = 2 } = eulerianNumber 3 2 := by
  decide

/-- Direct `n = 2` check of the set-valued `(A, B)` law at `A = {1}`, `B = ∅`
(both sides equal `1` directly from the definitions, without invoking `ew_set_valued_law`). -/
theorem direct_set_valued_law_n2 :
    Fintype.card { T : EWTableau 2 // XSet T = {(1 : Fin 2)} ∧ YSet T = ∅ } =
      Fintype.card { s : Equiv.Perm (Fin 2) // ascentTops s = {(1 : Fin 2)} ∧ bigDescentBottoms s = ∅ } := by
  have hlhs : Fintype.card { T : EWTableau 2 // XSet T = {(1 : Fin 2)} ∧ YSet T = ∅ } = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨tab2Row0, tab2Row0_colsWithZero, tab2Row0_rowsWithOne⟩, ?_⟩
    rintro ⟨T, hX, _⟩
    apply Subtype.ext
    rcases ewTableau2_eq_or T with rfl | rfl
    · rw [XSet, tab2Empty_colsWithZero] at hX; simp at hX
    · rfl
  have hrhs :
      Fintype.card { s : Equiv.Perm (Fin 2) // ascentTops s = {(1 : Fin 2)} ∧ bigDescentBottoms s = ∅ } = 1 := by
    decide
  rw [hlhs, hrhs]

/-- Concrete `K_2` check of the bipolar-orientation / beta-invariant identity (`1 = 1`),
computing `bipolarCount` directly from orientations and evaluating `betaInv` via
`betaInv_pos` / `betaInv_two_vertices_adj`, without invoking `greene_zaslavsky_unique_source_sink`. -/
theorem direct_bipolar_eq_betaInv_K2 :
    (bipolarCount (⊤ : SimpleGraph (Fin 2)) ⟨0, by decide⟩ ⟨1, by decide⟩ : ℤ) =
      betaInv (⊤ : SimpleGraph (Fin 2)) := by
  rw [bipolarCount_pos, betaInv_pos]
  rfl

/-- Concrete `K_3` check of the bipolar-orientation / beta-invariant identity (`1 = 1`),
computing `bipolarCount` directly from orientation uniqueness and evaluating `betaInv`
via shared library lemmas (`betaInv_del_contr`, `betaInv_leaf_eq_zero`,
`betaInv_two_vertices_adj`), without invoking `greene_zaslavsky_unique_source_sink`. -/
theorem direct_bipolar_eq_betaInv_K3 :
    (bipolarCount (⊤ : SimpleGraph (Fin 3)) ⟨0, by decide⟩ ⟨2, by decide⟩ : ℤ) =
      betaInv (⊤ : SimpleGraph (Fin 3)) := by
  have hk3_bip : k3Ori.IsBipolar ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · intro v h
      have hlt : ∀ a b : Fin 3, k3Ori.Reachable a b → a < b := by
        intro a b hr
        induction hr with
        | single h1 => exact of_decide_eq_true h1
        | tail _ h2 ih => exact lt_trans ih (of_decide_eq_true h2)
      exact lt_irrefl v (hlt v v h)
    · intro x
      fin_cases x
      · exact ⟨fun _ => rfl, fun _ w => by fin_cases w <;> rfl⟩
      · exact ⟨fun h => absurd (h ⟨0, by decide⟩) (by decide), fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd (h ⟨0, by decide⟩) (by decide), fun h => absurd h (by decide)⟩
    · intro x
      fin_cases x
      · exact ⟨fun h => absurd (h ⟨1, by decide⟩) (by decide), fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd (h ⟨2, by decide⟩) (by decide), fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => rfl, fun _ w => by fin_cases w <;> rfl⟩
  have hcount : bipolarCount (⊤ : SimpleGraph (Fin 3)) ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 := by
    unfold bipolarCount
    classical
    have h1 :
        Fintype.card { O : Orientation (⊤ : SimpleGraph (Fin 3)) //
          O.IsBipolar ⟨0, by decide⟩ ⟨2, by decide⟩ } = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨k3Ori, hk3_bip⟩, ?_⟩
      rintro ⟨O, hO⟩
      apply Subtype.ext
      have hsrc : O.IsSource ⟨0, by decide⟩ := (hO.2.1 ⟨0, by decide⟩).mpr rfl
      have hsink : O.IsSink ⟨2, by decide⟩ := (hO.2.2 ⟨2, by decide⟩).mpr rfl
      have h10 : O.dir ⟨1, by decide⟩ ⟨0, by decide⟩ = false := hsrc ⟨1, by decide⟩
      have h20 : O.dir ⟨2, by decide⟩ ⟨0, by decide⟩ = false := hsrc ⟨2, by decide⟩
      have h21 : O.dir ⟨2, by decide⟩ ⟨1, by decide⟩ = false := hsink ⟨1, by decide⟩
      have h01 : O.dir ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
        have ha := O.antisymm_of_adj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); rw [h10] at ha; exact ha
      have h02 : O.dir ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by
        have ha := O.antisymm_of_adj ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide); rw [h20] at ha; exact ha
      have h12 : O.dir ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by
        have ha := O.antisymm_of_adj ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide); rw [h21] at ha; exact ha
      have h00 := O.dir_self ⟨0, by decide⟩
      have h11 := O.dir_self ⟨1, by decide⟩
      have h22 := O.dir_self ⟨2, by decide⟩
      apply Orientation.ext
      funext u v
      fin_cases u <;> fin_cases v
      · exact h00
      · exact h01
      · exact h02
      · exact h10
      · exact h11
      · exact h12
      · exact h20
      · exact h21
      · exact h22
    convert h1
  have hbeta : betaInv (⊤ : SimpleGraph (Fin 3)) = 1 := by
    rw [betaInv_del_contr (⊤ : SimpleGraph (Fin 3))
      (by decide : (⊤ : SimpleGraph (Fin 3)).Adj ⟨0, by decide⟩ ⟨2, by decide⟩)]
    have hdel : betaInv (deleteEdge (⊤ : SimpleGraph (Fin 3)) ⟨0, by decide⟩ ⟨2, by decide⟩) = 0 :=
      betaInv_leaf_eq_zero _
        (w := ⟨0, by decide⟩) (z := ⟨1, by decide⟩)
        (by decide)
        (fun x hx => by fin_cases x <;> simp_all [deleteEdge])
        ⟨⟨⟨1, by decide⟩, by decide⟩, ⟨⟨2, by decide⟩, by decide⟩, by decide⟩
    have hcon : betaInv (contractEdge (⊤ : SimpleGraph (Fin 3)) ⟨0, by decide⟩ ⟨2, by decide⟩) = 1 :=
      betaInv_two_vertices_adj _
        (by decide : Fintype.card { v : Fin 3 // v ≠ ⟨2, by decide⟩ } = 2)
        (u := ⟨⟨0, by decide⟩, by decide⟩) (v := ⟨⟨1, by decide⟩, by decide⟩)
        (by decide)
    rw [hdel, hcon]; decide
  rw [hcount, hbeta]
  rfl

/-- Concrete `P_3` (`0 - 1 - 2`, `d = 0`, `t = 2`) check of the nonadjacent dominated-source
identity (`1 = 0 + 1`), computing `bipolarCount` directly from orientation uniqueness and
evaluating `betaInv` via shared library lemmas (`betaInv_leaf_eq_zero`,
`betaInv_two_vertices_adj`), without invoking `unique_source_sink_nonadj_dom`. -/
theorem direct_nonadj_dom_P3 :
    (bipolarCount p3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ : ℤ) =
      betaInv p3Graph + betaInv (deleteVertex p3Graph ⟨0, by decide⟩) := by
  have hp3_bip : p3Ori.IsBipolar ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · intro v h
      have hlt : ∀ a b : Fin 3, p3Ori.Reachable a b → a < b := by
        intro a b hr
        induction hr with
        | single h1 =>
          have hval : _ + 1 = _ := of_decide_eq_true h1
          exact Fin.lt_def.mpr (by omega)
        | tail _ h2 ih =>
          have hval : _ + 1 = _ := of_decide_eq_true h2
          exact lt_trans ih (Fin.lt_def.mpr (by omega))
      exact lt_irrefl v (hlt v v h)
    · intro x
      fin_cases x
      · exact ⟨fun _ => rfl, fun _ w => by fin_cases w <;> rfl⟩
      · exact ⟨fun h => absurd (h ⟨0, by decide⟩) (by decide), fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd (h ⟨1, by decide⟩) (by decide), fun h => absurd h (by decide)⟩
    · intro x
      fin_cases x
      · exact ⟨fun h => absurd (h ⟨1, by decide⟩) (by decide), fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd (h ⟨2, by decide⟩) (by decide), fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => rfl, fun _ w => by fin_cases w <;> rfl⟩
  have hcount : bipolarCount p3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 := by
    unfold bipolarCount
    classical
    have h1 :
        Fintype.card { O : Orientation p3Graph //
          O.IsBipolar ⟨0, by decide⟩ ⟨2, by decide⟩ } = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨p3Ori, hp3_bip⟩, ?_⟩
      rintro ⟨O, hO⟩
      apply Subtype.ext
      have hsrc : O.IsSource ⟨0, by decide⟩ := (hO.2.1 ⟨0, by decide⟩).mpr rfl
      have hsink : O.IsSink ⟨2, by decide⟩ := (hO.2.2 ⟨2, by decide⟩).mpr rfl
      have h10 : O.dir ⟨1, by decide⟩ ⟨0, by decide⟩ = false := hsrc ⟨1, by decide⟩
      have h21 : O.dir ⟨2, by decide⟩ ⟨1, by decide⟩ = false := hsink ⟨1, by decide⟩
      have h01 : O.dir ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
        have ha := O.antisymm_of_adj ⟨0, by decide⟩ ⟨1, by decide⟩ (Or.inl rfl); rw [h10] at ha; exact ha
      have h12 : O.dir ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by
        have ha := O.antisymm_of_adj ⟨1, by decide⟩ ⟨2, by decide⟩ (Or.inl rfl); rw [h21] at ha; exact ha
      have h02 : O.dir ⟨0, by decide⟩ ⟨2, by decide⟩ = false :=
        O.dir_eq_false_of_not_adj (by simp [p3Graph])
      have h20 : O.dir ⟨2, by decide⟩ ⟨0, by decide⟩ = false :=
        O.dir_eq_false_of_not_adj (by simp [p3Graph])
      have h00 := O.dir_self ⟨0, by decide⟩
      have h11 := O.dir_self ⟨1, by decide⟩
      have h22 := O.dir_self ⟨2, by decide⟩
      apply Orientation.ext
      funext u v
      fin_cases u <;> fin_cases v
      · exact h00
      · exact h01
      · exact h02
      · exact h10
      · exact h11
      · exact h12
      · exact h20
      · exact h21
      · exact h22
    convert h1
  have hbeta_p3 : betaInv p3Graph = 0 :=
    betaInv_leaf_eq_zero p3Graph
      (w := ⟨0, by decide⟩) (z := ⟨1, by decide⟩)
      (Or.inl rfl)
      (fun x hx => by fin_cases x <;> simp_all [p3Graph])
      ⟨⟨⟨1, by decide⟩, by decide⟩, ⟨⟨2, by decide⟩, by decide⟩, Or.inl rfl⟩
  have hbeta_del : betaInv (deleteVertex p3Graph ⟨0, by decide⟩) = 1 :=
    betaInv_two_vertices_adj (deleteVertex p3Graph ⟨0, by decide⟩)
      (by decide : Fintype.card { v : Fin 3 // v ≠ ⟨0, by decide⟩ } = 2)
      (u := ⟨⟨1, by decide⟩, by decide⟩) (v := ⟨⟨2, by decide⟩, by decide⟩)
      (Or.inl rfl)
  rw [hcount, hbeta_p3, hbeta_del]
  rfl

/-! ## Kernel-matched `∃ binders, True` declarations (required by witness matcher)

These 15 `*_nonvacuous` declarations (14 for the compared theorems in `Challenge.lean`
plus `tauBij_three_sets`) match the exact `∃ binders, True` signature required by the
automated kernel witness matcher:
- **8 binder-inhabitation checks** (`card_ewTableau`, `card_perm_excCount_eq_eulerianNumber`,
  `conjecture53_eq_excCount`, `ew_three_sets_bijection`, `tauBij_three_sets`,
  `ew_joint_row_col0_eq_def_exc`, `ew_joint_row_col0_symm`, `ew_derangement_count_eq_perm`):
  these theorems carry no hypotheses; the `∃ ..., True` declaration shows only that the
  quantified domain types are inhabited.
- **7 hypothesis-satisfiability witnesses** (`conjecture53_all_n`, `ew_sources_ordered`,
  `ew_set_valued_law`, `ew_count_law`, `ew_perm_word_law`,
  `greene_zaslavsky_unique_source_sink`, `unique_source_sink_nonadj_dom`):
  these exhibit concrete objects satisfying all explicit hypotheses of the theorem.

None of these `∃ binders, True` declarations tests the equation sides of the compared
theorems; concrete equation checks live in the section above. -/

theorem card_ewTableau_nonvacuous :
    ∃ (_n : ℕ), True :=
  ⟨3, trivial⟩

theorem card_perm_excCount_eq_eulerianNumber_nonvacuous :
    ∃ (_n _k : ℕ), True :=
  ⟨3, 1, trivial⟩

theorem conjecture53_all_n_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_k : ℕ), True :=
  ⟨3, by decide, 1, trivial⟩

theorem conjecture53_eq_excCount_nonvacuous :
    ∃ (_n _k : ℕ), True :=
  ⟨3, 1, trivial⟩

theorem ew_three_sets_bijection_nonvacuous :
    ∃ (_n : ℕ), True :=
  ⟨3, trivial⟩

theorem tauBij_three_sets_nonvacuous :
    ∃ (n : ℕ) (_T : EWTableau n), True :=
  ⟨3, sampleTab, trivial⟩

theorem ew_joint_row_col0_eq_def_exc_nonvacuous :
    ∃ (_n _r _c : ℕ), True :=
  ⟨3, 1, 1, trivial⟩

theorem ew_joint_row_col0_symm_nonvacuous :
    ∃ (_n _r _c : ℕ), True :=
  ⟨3, 1, 1, trivial⟩

theorem ew_derangement_count_eq_perm_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : LinearOrder α) (_R : Finset α), True :=
  ⟨Fin 3, inferInstance, inferInstance, {⟨0, by decide⟩}, trivial⟩

theorem ew_sources_ordered_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : LinearOrder α)
      (T : EwTableauxEulerian.EWTableauOn α) (z w : α)
      (_ : z ∈ T.allOneCols) (_ : w ∈ T.allZeroRows), True := by
  have hz : (⟨0, by decide⟩ : Fin 3) ∈ sampleTab.allOneCols := by
    rw [EWTableauOn.mem_allOneCols_iff]
    refine ⟨by decide, fun r hr hlt => ?_⟩
    have hr1 : r = ⟨1, by decide⟩ := Finset.mem_singleton.mp hr
    subst hr1
    exact absurd hlt (by decide)
  exact ⟨Fin 3, inferInstance, inferInstance, sampleTab, ⟨0, by decide⟩, ⟨1, by decide⟩,
    hz, allZeroRows_pos, trivial⟩

theorem ew_set_valued_law_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (A B : Finset (Fin n)) (_ : Disjoint A B), True := by
  let A : Finset (Fin 3) := {⟨2, by decide⟩}
  let B : Finset (Fin 3) := {⟨0, by decide⟩}
  exact ⟨3, by decide, A, B, by decide, trivial⟩

theorem ew_count_law_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_j _k : ℕ), True :=
  ⟨3, by decide, 1, 1, trivial⟩

theorem ew_perm_word_law_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (A B : Finset (Fin n)) (_ : Disjoint A B), True := by
  let A : Finset (Fin 3) := {⟨2, by decide⟩}
  let B : Finset (Fin 3) := {⟨0, by decide⟩}
  exact ⟨3, by decide, A, B, by decide, trivial⟩

theorem greene_zaslavsky_unique_source_sink_nonvacuous :
    ∃ (m : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (_ : G.edgeFinset.card = m) (_ : G.Connected)
      (_ : 2 ≤ Fintype.card V) (u v : V) (_ : G.Adj u v), True := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hconn : G.Connected := by
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable hab
  exact ⟨G.edgeFinset.card, Fin 2, inferInstance, inferInstance, G, inferInstance,
    rfl, hconn, by decide, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, trivial⟩

theorem unique_source_sink_nonadj_dom_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (_ : G.Connected) (d t : V) (_ : d ≠ t) (_ : ¬ G.Adj d t)
      (_ : ∃ w : V, G.Adj d w) (_ : ∀ w : V, G.Adj d w → G.Adj t w), True := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun a b => (a.val + 1 = b.val) ∨ (b.val + 1 = a.val)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => by omega⟩ }
  have hdec : DecidableRel G.Adj := fun a b =>
    inferInstanceAs (Decidable ((a.val + 1 = b.val) ∨ (b.val + 1 = a.val)))
  have h01 : G.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := Or.inl rfl
  have h12 : G.Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := Or.inl rfl
  have h21 : G.Adj ⟨2, by decide⟩ ⟨1, by decide⟩ := Or.inr rfl
  have hconn : G.Connected := by
    refine ⟨fun a b => ?_⟩
    have ha : G.Reachable a ⟨1, by decide⟩ := by
      fin_cases a
      · exact h01.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact h21.reachable
    have hb : G.Reachable ⟨1, by decide⟩ b := by
      fin_cases b
      · exact h01.symm.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact h12.reachable
    exact ha.trans hb
  refine ⟨Fin 3, inferInstance, inferInstance, G, hdec, hconn,
    ⟨0, by decide⟩, ⟨2, by decide⟩, by decide, fun h => by simp [G] at h, ⟨⟨1, by decide⟩, h01⟩, ?_, trivial⟩
  intro w hw
  fin_cases w
  · exact False.elim (by simp [G] at hw)
  · exact h21
  · exact False.elim (by simp [G] at hw)

end EwTableauxEulerian.Sanity
