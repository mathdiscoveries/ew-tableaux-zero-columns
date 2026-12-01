/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EwTableauxEulerian.Conjecture53
public import EwTableauxEulerian.GreeneZaslavsky

import Mathlib.Tactic

/-!
# Set-Valued `(A, B)` EW-Tableau Law — R23-2-2 (`EwTableauxEulerian.SetValuedLaw`)

100% unconditional, pure-kernel formalization of the set-valued `(A, B)` law for EW-tableaux
(`R23-2-2`, Steps 1–4 of `PROOF-R23-2-2.md` plus Gap 1 repair):

For every `n ≥ 1` and all disjoint `A, B ⊆ Fin n`:
- `XSet T := T.colsWithZero` (columns containing a `0`),
- `YSet T := T.rowsWithOne` (non-top rows containing a `1`),
- `ascentTops s` (ascent tops `{s_{i+1} : s_i < s_{i+1}}`),
- `bigDescentBottoms s` (big-descent bottoms `{s_{i+1} : s_i ≥ s_{i+1} + 2}`).

Main theorems:
- `r23_2_2_set_valued_law`:
  `Fintype.card {T : EWTableau n // XSet T = A ∧ YSet T = B} =`
  `Fintype.card {s : Equiv.Perm (Fin n) // ascentTops s = A ∧ bigDescentBottoms s = B}`.
- `r23_2_2_count_law`: equinumerosity of `(colsWithZero.card = j, rowsWithOne.card = k)` on
  `EWTableau n` with `(ascCount s = j, bigDesCount s = k)` on `Equiv.Perm (Fin n)`.
- `r23_2_2_perm_word_law`: equivalent permutation-word form via `Ψ` (Gap 1 repair).
- Pure-kernel concrete sanity checks for `n = 1, 2, 3, 4`.
-/

@[expose] public section

namespace EwTableauxEulerian

open Finset

/-! ## Section 1: Notation, Auxiliary Subsets, and Step 1 (Sources Are Ordered) -/

/-- Columns containing a `0` (`X(T)`). -/
abbrev XSet {n : ℕ} (T : EWTableau n) : Finset (Fin n) := T.colsWithZero

/-- Non-top rows containing a `1` (`Y(T)`). -/
abbrev YSet {n : ℕ} (T : EWTableau n) : Finset (Fin n) := T.rowsWithOne

/-- Number of ascents of `s ∈ S_n`. -/
def ascCount {n : ℕ} (s : Equiv.Perm (Fin n)) : ℕ := (ascentTops s).card

/-- Number of big descents (`s_i ≥ s_{i+1} + 2`) of `s ∈ S_n`. -/
def bigDesCount {n : ℕ} (s : Equiv.Perm (Fin n)) : ℕ := (bigDescentBottoms s).card

/-- Subtype of labels in `A ∪ B`, inheriting `Fintype` and `LinearOrder` from `Fin n`. -/
abbrev LabelSub {n : ℕ} (A B : Finset (Fin n)) := { x : Fin n // x ∈ A ∪ B }

/-- Row-label subset inside `LabelSub A B` corresponding to `B`. -/
def rowSub {n : ℕ} (A B : Finset (Fin n)) : Finset (LabelSub A B) :=
  Finset.univ.filter (fun x => x.val ∈ B)

theorem mem_rowSub_iff {n : ℕ} {A B : Finset (Fin n)} (x : LabelSub A B) :
    x ∈ rowSub A B ↔ x.val ∈ B := by
  simp [rowSub]

theorem not_mem_rowSub_iff {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (x : LabelSub A B) :
    x ∉ rowSub A B ↔ x.val ∈ A := by
  rw [mem_rowSub_iff]
  have hx := Finset.mem_union.mp x.property
  constructor
  · intro hnot; exact hx.resolve_right hnot
  · intro ha; exact Finset.disjoint_left.mp hdisj ha

/-- Number of EW-tableaux on `A ∪ B` with column set `A`, row set `B`, and no all-`1` column. -/
noncomputable def derCount {n : ℕ} (A B : Finset (Fin n)) : ℕ := by
  classical
  exact Fintype.card { T : EWTableauOn (LabelSub A B) //
    T.nonTopRows = rowSub A B ∧ T.allOneCols = ∅ }

/-- `c_1(A, B; d)`: cores on `A ∪ B` with no all-`0` row and every all-`1` column label `> d`. -/
noncomputable def c1Count {n : ℕ} (A B : Finset (Fin n)) (d : Fin n) : ℕ := by
  classical
  exact Fintype.card { T0 : EWTableauOn (LabelSub A B) //
    T0.nonTopRows = rowSub A B ∧ T0.allZeroRows = ∅ ∧ ∀ a ∈ T0.allOneCols, d < a.val }

/-- `c_2(A, B; d)`: cores on `A ∪ B` with no all-`1` column and every all-`0` row label `< d`. -/
noncomputable def c2Count {n : ℕ} (A B : Finset (Fin n)) (d : Fin n) : ℕ := by
  classical
  exact Fintype.card { T0 : EWTableauOn (LabelSub A B) //
    T0.nonTopRows = rowSub A B ∧ T0.allOneCols = ∅ ∧ ∀ b ∈ T0.allZeroRows, b.val < d }

/-- **Step 1 (Sources are independent / ordered):** Every all-`1` column label `z` is strictly
smaller than every all-`0` non-top row label `w`. -/
theorem ew_sources_ordered {α : Type*} [Fintype α] [LinearOrder α]
    (T : EWTableauOn α) {z w : α} (hz : z ∈ T.allOneCols) (hw : w ∈ T.allZeroRows) :
    z < w := by
  rw [EWTableauOn.mem_allOneCols_iff] at hz
  rw [EWTableauOn.mem_allZeroRows_iff] at hw
  have hne : z ≠ w := fun h => hz.1 (h ▸ hw.1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exfalso
    have h1 := hz.2 w hw.1 hgt
    have h0 := hw.2 z hz.1 hgt
    rw [h0] at h1
    exact absurd h1 (by decide)

/-- Every EW-tableau on a nonempty label set has at least one source (either an all-`1` column
or an all-`0` non-top row). -/
theorem ew_has_source_of_nonempty {α : Type*} [Fintype α] [LinearOrder α]
    (T : EWTableauOn α) [Nonempty α] :
    T.allOneCols.Nonempty ∨ T.allZeroRows.Nonempty := by
  classical
  let Sopt : Finset (Option α) := (Finset.univ : Finset α).image some
  have hne : Sopt.Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨some a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  obtain ⟨v, hv, hsrc⟩ :=
    Orientation.exists_source_in_finset (ewToOrientation T) (ewToOrientation_isAcyclic T) Sopt hne
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
  have hglob : (ewToOrientation T).IsSource (some x) := by
    intro w
    cases w with
    | none => exact ((ewToOrientation_isSink_iff T none).mpr rfl) (some x)
    | some y => exact hsrc (some y) (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
  by_cases hxR : x ∈ T.nonTopRows
  · exact Or.inr ⟨x, (ewToOrientation_isSource_row_iff T hxR).mp hglob⟩
  · exact Or.inl ⟨x, (ewToOrientation_isSource_col_iff T hxR).mp hglob⟩

/-- `X(T)` and `Y(T)` are always disjoint, and the remaining labels `D = (X(T) ∪ Y(T))ᶜ`
partition into `Z(T) = T.allOneCols` and `W(T) = T.allZeroRows`. -/
theorem ew_four_way_partition {α : Type*} [Fintype α] [LinearOrder α] (T : EWTableauOn α) :
    Disjoint T.colsWithZero T.rowsWithOne ∧
    T.allOneCols ∪ T.allZeroRows = (T.colsWithZero ∪ T.rowsWithOne)ᶜ := by
  constructor
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact ((EWTableauOn.mem_colsWithZero_iff T x).mp hx1).1
      ((EWTableauOn.mem_rowsWithOne_iff T x).mp hx2).1
  · ext x
    simp only [Finset.mem_union, Finset.mem_compl, not_or]
    by_cases hxR : x ∈ T.nonTopRows
    · have h1 : x ∉ T.allOneCols := fun h => ((EWTableauOn.mem_allOneCols_iff T x).mp h).1 hxR
      have h2 : x ∉ T.colsWithZero := fun h => ((EWTableauOn.mem_colsWithZero_iff T x).mp h).1 hxR
      have h3 : x ∈ T.rowsWithOne ∨ x ∈ T.allZeroRows := by
        rw [← Finset.mem_union, EWTableauOn.rowsWithOne_union_allZeroRows]; exact hxR
      have hdisj := EWTableauOn.disjoint_rowsWithOne_allZeroRows T
      constructor
      · intro h
        refine ⟨h2, fun hy => ?_⟩
        exact Finset.disjoint_left.mp hdisj hy (h.resolve_left h1)
      · rintro ⟨_, hny⟩
        exact Or.inr (h3.resolve_left hny)
    · have h1 : x ∉ T.allZeroRows := fun h => hxR ((EWTableauOn.mem_allZeroRows_iff T x).mp h).1
      have h2 : x ∉ T.rowsWithOne := fun h => hxR ((EWTableauOn.mem_rowsWithOne_iff T x).mp h).1
      have h3 : x ∈ T.colsWithZero ∨ x ∈ T.allOneCols := by
        rw [← Finset.mem_union, EWTableauOn.colsWithZero_union_allOneCols]
        exact (EWTableauOn.mem_cols_iff T x).mpr hxR
      have hdisj := EWTableauOn.disjoint_colsWithZero_allOneCols T
      constructor
      · intro h
        refine ⟨fun hx => Finset.disjoint_left.mp hdisj hx (h.resolve_right h1), h2⟩
      · rintro ⟨hnx, _⟩
        exact Or.inl (h3.resolve_left hnx)

/-! ## Section 2: Step 2 — Core Decomposition on EW-Tableaux -/

/-- Helper: restrict an EW-tableau `T` with `X(T) = A, Y(T) = B` to its core on `A ∪ B`. -/
private def restrictCore {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (T : EWTableau n) (hX : XSet T = A) (hY : YSet T = B) :
    EWTableauOn (LabelSub A B) where
  nonTopRows := rowSub A B
  entry r c := T.entry (r.map Subtype.val) c.val
  top_row_ones := fun c hc => by
    have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hc
    have hcX : c.val ∈ T.colsWithZero := by change c.val ∈ XSet T; rw [hX]; exact hcA
    exact T.top_row_ones c.val ((EWTableauOn.mem_colsWithZero_iff T c.val).mp hcX).1
  nonTop_row_has_zero := fun r hr => by
    have hrB : r.val ∈ B := (mem_rowSub_iff r).mp hr
    have hrY : r.val ∈ T.rowsWithOne := by change r.val ∈ YSet T; rw [hY]; exact hrB
    have hrR : r.val ∈ T.nonTopRows := ((EWTableauOn.mem_rowsWithOne_iff T r.val).mp hrY).1
    obtain ⟨c, hcNotR, hrc, h0⟩ := T.nonTop_row_has_zero r.val hrR
    have hcA : c ∈ A := by
      rw [← hX, EWTableauOn.mem_colsWithZero_iff]
      exact ⟨hcNotR, r.val, hrR, hrc, h0⟩
    refine ⟨⟨c, Finset.mem_union_left B hcA⟩, ?_, hrc, h0⟩
    exact (not_mem_rowSub_iff hdisj ⟨c, Finset.mem_union_left B hcA⟩).mpr hcA
  no_forbidden_rect := fun r₁ r₂ c₁ c₂ hc11 hc12 hc21 hc22 hrl hcl => by
    have hcell : ∀ r c, isCell (rowSub A B) r c → isCell T.nonTopRows (r.map Subtype.val) c.val := by
      intro r c ⟨hc, hr⟩
      have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hc
      have hcX : c.val ∈ T.colsWithZero := by change c.val ∈ XSet T; rw [hX]; exact hcA
      have hcNotR : c.val ∉ T.nonTopRows := ((EWTableauOn.mem_colsWithZero_iff T c.val).mp hcX).1
      refine ⟨hcNotR, ?_⟩
      cases r with
      | none => trivial
      | some r' =>
        obtain ⟨hr'B, hr'c⟩ := hr
        have hr'Y : r'.val ∈ T.rowsWithOne := by
          change r'.val ∈ YSet T; rw [hY]; exact (mem_rowSub_iff r').mp hr'B
        have hr'R : r'.val ∈ T.nonTopRows := ((EWTableauOn.mem_rowsWithOne_iff T r'.val).mp hr'Y).1
        exact ⟨hr'R, hr'c⟩
    have hrl' : rowLt (r₁.map Subtype.val) (r₂.map Subtype.val) := by
      cases r₁ <;> cases r₂ <;> simp only [Option.map, rowLt] at hrl ⊢
      exact hrl
    exact T.no_forbidden_rect (r₁.map Subtype.val) (r₂.map Subtype.val) c₁.val c₂.val
      (hcell r₁ c₁ hc11) (hcell r₁ c₂ hc12) (hcell r₂ c₁ hc21) (hcell r₂ c₂ hc22) hrl' hcl
  entry_default := fun r c hnc => by
    apply T.entry_default
    intro hc
    apply hnc
    refine ⟨?_, ?_⟩
    · intro hmem
      have hcB : c.val ∈ B := (mem_rowSub_iff c).mp hmem
      have hcY : c.val ∈ T.rowsWithOne := by change c.val ∈ YSet T; rw [hY]; exact hcB
      exact hc.1 ((EWTableauOn.mem_rowsWithOne_iff T c.val).mp hcY).1
    · cases r with
      | none => trivial
      | some r' =>
        obtain ⟨hr'R, hr'c⟩ := hc.2
        have hr'B : r'.val ∈ B := by
          by_contra hnotB
          have hr'A : r'.val ∈ A := (Finset.mem_union.mp r'.property).resolve_right hnotB
          have hr'X : r'.val ∈ T.colsWithZero := by change r'.val ∈ XSet T; rw [hX]; exact hr'A
          exact ((EWTableauOn.mem_colsWithZero_iff T r'.val).mp hr'X).1 hr'R
        exact ⟨(mem_rowSub_iff r').mpr hr'B, hr'c⟩

/-- Helper: rebuild an EW-tableau on `Fin n` from a core `T0` on `A ∪ B` and a split `(Z, W)` of
`D = (A ∪ B)ᶜ` where every `z ∈ Z` is below every `w ∈ W`, and every `w ∈ W` has some `a ∈ A`
with `w < a`. -/
private def rebuildFromCore {n : ℕ} {A B Z W : Finset (Fin n)}
    (hdisj : Disjoint A B)
    (hZW_union : Z ∪ W = (A ∪ B)ᶜ) (hZW_ord : ∀ z ∈ Z, ∀ w ∈ W, z < w)
    (hW_col : ∀ w ∈ W, ∃ a ∈ A, w < a)
    (T0 : EWTableauOn (LabelSub A B)) (hT0R : T0.nonTopRows = rowSub A B) :
    EWTableau n where
  nonTopRows := B ∪ W
  entry r c :=
    match r with
    | none => if c ∉ B ∪ W then 1 else 0
    | some r' =>
      if r' ∈ B ∪ W ∧ c ∉ B ∪ W ∧ r' < c then
        if h : r' ∈ B ∧ c ∈ A then
          T0.entry (some ⟨r', Finset.mem_union_right A h.1⟩) ⟨c, Finset.mem_union_left B h.2⟩
        else if c ∈ Z then 1
        else 0
      else 0
  top_row_ones := fun c hc => by simp [hc]
  nonTop_row_has_zero := fun r hr => by
    rcases Finset.mem_union.mp hr with hrB | hrW
    · have hr0 : ⟨r, Finset.mem_union_right A hrB⟩ ∈ T0.nonTopRows := by
        rw [hT0R, mem_rowSub_iff]; exact hrB
      obtain ⟨c, hc0, hrc, h0⟩ := T0.nonTop_row_has_zero ⟨r, Finset.mem_union_right A hrB⟩ hr0
      rw [hT0R] at hc0
      have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hc0
      have hcNotBW : c.val ∉ B ∪ W := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hcB | hcW
        · exact Finset.disjoint_left.mp hdisj hcA hcB
        · have hcD : c.val ∈ (A ∪ B)ᶜ := hZW_union ▸ Finset.mem_union_right Z hcW
          rw [Finset.mem_compl] at hcD
          exact hcD (Finset.mem_union_left B hcA)
      refine ⟨c.val, hcNotBW, hrc, ?_⟩
      simp only [hr, hcNotBW, show r < c.val from hrc, hrB, hcA, and_self, ↓reduceDIte]
      exact h0
    · obtain ⟨a, haA, hra⟩ := hW_col r hrW
      have haNotBW : a ∉ B ∪ W := by
        intro hmem
        rcases Finset.mem_union.mp hmem with haB | haW
        · exact Finset.disjoint_left.mp hdisj haA haB
        · have haD : a ∈ (A ∪ B)ᶜ := hZW_union ▸ Finset.mem_union_right Z haW
          rw [Finset.mem_compl] at haD
          exact haD (Finset.mem_union_left B haA)
      have hrNotB : r ∉ B := by
        intro hrB
        have hrD : r ∈ (A ∪ B)ᶜ := hZW_union ▸ Finset.mem_union_right Z hrW
        rw [Finset.mem_compl] at hrD
        exact hrD (Finset.mem_union_right A hrB)
      have haNotZ : a ∉ Z := by
        intro haZ
        have haD : a ∈ (A ∪ B)ᶜ := hZW_union ▸ Finset.mem_union_left W haZ
        rw [Finset.mem_compl] at haD
        exact haD (Finset.mem_union_left B haA)
      refine ⟨a, haNotBW, hra, ?_⟩
      simp [hr, haNotBW, hra, hrNotB, haNotZ]
  no_forbidden_rect := fun r₁ r₂ c₁ c₂ hc11 hc12 hc21 hc22 hrl hcl => by
    cases r₁ with
    | none =>
      simp only [isCell] at hc11 hc12
      simp [hc11.1, hc12.1]
    | some a =>
      cases r₂ with
      | none => simp [rowLt] at hrl
      | some b =>
        simp only [isCell] at hc11 hc12 hc21 hc22
        obtain ⟨hc1, ha, ha1⟩ := hc11
        obtain ⟨hc2, _, ha2⟩ := hc12
        obtain ⟨_, hb, hb1⟩ := hc21
        obtain ⟨_, _, hb2⟩ := hc22
        have hcol_split : ∀ c : Fin n, c ∉ B ∪ W → (c ∈ A ∧ c ∉ Z) ∨ (c ∈ Z ∧ c ∉ A) := by
          intro c hc
          by_cases hcA : c ∈ A
          · refine Or.inl ⟨hcA, fun hcZ => ?_⟩
            have hcD : c ∈ (A ∪ B)ᶜ := hZW_union ▸ Finset.mem_union_left W hcZ
            rw [Finset.mem_compl] at hcD
            exact hcD (Finset.mem_union_left B hcA)
          · have hcNotAB : c ∉ A ∪ B := by
              rw [Finset.mem_union]; push Not
              exact ⟨hcA, fun h => hc (Finset.mem_union_left W h)⟩
            have hcZW : c ∈ Z ∪ W := hZW_union.symm ▸ Finset.mem_compl.mpr hcNotAB
            have hcZ : c ∈ Z := (Finset.mem_union.mp hcZW).resolve_right (fun h => hc (Finset.mem_union_right B h))
            exact Or.inr ⟨hcZ, hcA⟩
        have hrow_disj : ∀ r : Fin n, r ∈ B → r ∉ W := fun r hrB hrW => by
          have hrD : r ∈ (A ∪ B)ᶜ := hZW_union ▸ Finset.mem_union_right Z hrW
          rw [Finset.mem_compl] at hrD
          exact hrD (Finset.mem_union_right A hrB)
        have hnotW_Z : ∀ r c, r ∈ W → c ∈ Z → ¬ (r < c) := fun r c hrW hcZ hlt =>
          lt_irrefl r (lt_trans hlt (hZW_ord c hcZ r hrW))
        rcases Finset.mem_union.mp ha with haB | haW
        · rcases Finset.mem_union.mp hb with hbB | hbW
          · rcases hcol_split c₁ hc1 with ⟨hc1A, hc1nZ⟩ | ⟨hc1Z, hc1nA⟩
            · rcases hcol_split c₂ hc2 with ⟨hc2A, hc2nZ⟩ | ⟨hc2Z, hc2nA⟩
              · have hc0_11 : isCell T0.nonTopRows (some ⟨a, Finset.mem_union_right A haB⟩) ⟨c₁, Finset.mem_union_left B hc1A⟩ := by
                  rw [hT0R]; exact ⟨(not_mem_rowSub_iff hdisj _).mpr hc1A, (mem_rowSub_iff _).mpr haB, ha1⟩
                have hc0_12 : isCell T0.nonTopRows (some ⟨a, Finset.mem_union_right A haB⟩) ⟨c₂, Finset.mem_union_left B hc2A⟩ := by
                  rw [hT0R]; exact ⟨(not_mem_rowSub_iff hdisj _).mpr hc2A, (mem_rowSub_iff _).mpr haB, ha2⟩
                have hc0_21 : isCell T0.nonTopRows (some ⟨b, Finset.mem_union_right A hbB⟩) ⟨c₁, Finset.mem_union_left B hc1A⟩ := by
                  rw [hT0R]; exact ⟨(not_mem_rowSub_iff hdisj _).mpr hc1A, (mem_rowSub_iff _).mpr hbB, hb1⟩
                have hc0_22 : isCell T0.nonTopRows (some ⟨b, Finset.mem_union_right A hbB⟩) ⟨c₂, Finset.mem_union_left B hc2A⟩ := by
                  rw [hT0R]; exact ⟨(not_mem_rowSub_iff hdisj _).mpr hc2A, (mem_rowSub_iff _).mpr hbB, hb2⟩
                have hno := T0.no_forbidden_rect _ _ _ _ hc0_11 hc0_12 hc0_21 hc0_22 hrl hcl
                simpa [ha, hb, hc1, hc2, ha1, ha2, hb1, hb2, haB, hbB, hc1A, hc2A] using hno
              · simp [ha, hb, hc1, hc2, ha1, ha2, hb1, hb2, hc2nA, hc2Z]
            · simp [ha, hb, hc1, hc2, ha1, ha2, hb1, hb2, hc1nA, hc1Z]
          · have hbnB : b ∉ B := fun h => hrow_disj b h hbW
            rcases hcol_split c₁ hc1 with ⟨_, hc1nZ⟩ | ⟨hc1Z, _⟩
            · rcases hcol_split c₂ hc2 with ⟨_, hc2nZ⟩ | ⟨hc2Z, _⟩
              · simp [ha, hb, hc1, hc2, ha1, ha2, hb1, hb2, hbnB, hc1nZ, hc2nZ]
              · exact absurd hb2 (hnotW_Z b c₂ hbW hc2Z)
            · exact absurd hb1 (hnotW_Z b c₁ hbW hc1Z)
        · have hanB : a ∉ B := fun h => hrow_disj a h haW
          rcases hcol_split c₁ hc1 with ⟨_, hc1nZ⟩ | ⟨hc1Z, _⟩
          · rcases hcol_split c₂ hc2 with ⟨_, hc2nZ⟩ | ⟨hc2Z, _⟩
            · simp [ha, hb, hc1, hc2, ha1, ha2, hb1, hb2, hanB, hc1nZ, hc2nZ]
            · exact absurd ha2 (hnotW_Z a c₂ haW hc2Z)
          · exact absurd ha1 (hnotW_Z a c₁ haW hc1Z)
  entry_default := fun r c hnc => by
    cases r with
    | none =>
      have : c ∈ B ∪ W := by by_contra h; exact hnc ⟨h, trivial⟩
      simp [this]
    | some r' =>
      have hnot : ¬ (r' ∈ B ∪ W ∧ c ∉ B ∪ W ∧ r' < c) := fun h => hnc ⟨h.2.1, h.1, h.2.2⟩
      simp only [hnot, ↓reduceIte]

/-- Step 2, Case 1: if `Fin.last m ∈ B`, no EW-tableau has `Y(T) = B`. -/
theorem ew_count_last_mem_B {m : ℕ} {A B : Finset (Fin (m + 1))} (hlast : Fin.last m ∈ B) :
    Fintype.card { T : EWTableau (m + 1) // XSet T = A ∧ YSet T = B } = 0 := by
  classical
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨T, _, hY⟩ => ?_⟩
  have hm : Fin.last m ∈ T.rowsWithOne := by change Fin.last m ∈ YSet T; rw [hY]; exact hlast
  exact EWTableauOn.last_not_mem_nonTopRows T ((EWTableauOn.mem_rowsWithOne_iff T _).mp hm).1

/-- Step 2, Case 2: if `Fin.last m ∉ A ∪ B`, then `N(A, B) = Der(A, B)`. -/
theorem ew_count_last_mem_D {m : ℕ} {A B : Finset (Fin (m + 1))}
    (hdisj : Disjoint A B) (hlast : Fin.last m ∉ A ∪ B) :
    Fintype.card { T : EWTableau (m + 1) // XSet T = A ∧ YSet T = B } = derCount A B := by
  classical
  let D : Finset (Fin (m + 1)) := (A ∪ B)ᶜ
  have hlastD : Fin.last m ∈ D := Finset.mem_compl.mpr hlast
  unfold derCount
  refine Fintype.card_congr
    { toFun := fun ⟨T, hX, hY⟩ =>
        let T0 := restrictCore hdisj T hX hY
        have hW_empty : T.allZeroRows = ∅ := by
          have hlastCol : Fin.last m ∈ T.allOneCols := by
            have hpart := (ew_four_way_partition T).2
            rw [show T.colsWithZero = A from hX, show T.rowsWithOne = B from hY] at hpart
            have hlastZW : Fin.last m ∈ T.allOneCols ∪ T.allZeroRows := hpart.symm ▸ hlastD
            rcases Finset.mem_union.mp hlastZW with h1 | h2
            · exact h1
            · exact absurd ((EWTableauOn.mem_allZeroRows_iff T _).mp h2).1
                (EWTableauOn.last_not_mem_nonTopRows T)
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hlt := ew_sources_ordered T hlastCol hw
          exact not_lt.mpr (Fin.le_last w) hlt
        have hZ_empty : T0.allOneCols = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rw [EWTableauOn.mem_allOneCols_iff] at hc
          have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hc.1
          have hcX : c.val ∈ T.colsWithZero := by change c.val ∈ XSet T; rw [hX]; exact hcA
          obtain ⟨_, r, hrR, hrc, h0⟩ := (EWTableauOn.mem_colsWithZero_iff T c.val).mp hcX
          have hrB : r ∈ B := by
            rw [← hY]
            have hr_or : r ∈ T.rowsWithOne ∨ r ∈ T.allZeroRows := by
              rw [← Finset.mem_union, EWTableauOn.rowsWithOne_union_allZeroRows]; exact hrR
            rw [hW_empty] at hr_or
            exact hr_or.resolve_right (Finset.notMem_empty r)
          have h1 := hc.2 ⟨r, Finset.mem_union_right A hrB⟩ ((mem_rowSub_iff _).mpr hrB) hrc
          change T.entry (some r) c.val = 1 at h1
          rw [h0] at h1
          exact absurd h1 (by decide)
        ⟨T0, rfl, hZ_empty⟩
      invFun := fun ⟨T0, hT0R, hT0Z⟩ =>
        let T := rebuildFromCore (Z := D) (W := ∅) hdisj (by simp [D])
          (fun _ _ _ hw => absurd hw (Finset.notMem_empty _))
          (fun _ hw => absurd hw (Finset.notMem_empty _)) T0 hT0R
        have hTR : T.nonTopRows = B := by simp [T, rebuildFromCore]
        have hTX : XSet T = A := by
          ext c
          rw [EWTableauOn.mem_colsWithZero_iff, hTR]
          constructor
          · rintro ⟨hcNotB, r, hrB, hrc, h0⟩
            by_contra hcNotA
            have hcD : c ∈ D := Finset.mem_compl.mpr (by simp [hcNotA, hcNotB])
            dsimp only [T, rebuildFromCore] at h0
            simp [hrB, hcNotB, hrc, hcNotA, hcD] at h0
          · intro hcA
            have hcNotB : c ∉ B := Finset.disjoint_left.mp hdisj hcA
            refine ⟨hcNotB, ?_⟩
            have hc_not_all1 : ⟨c, Finset.mem_union_left B hcA⟩ ∉ T0.allOneCols := by
              rw [hT0Z]; exact Finset.notMem_empty _
            rw [EWTableauOn.mem_allOneCols_iff] at hc_not_all1
            push Not at hc_not_all1
            obtain ⟨r, hrR, hrc, hne1⟩ := hc_not_all1 (by rw [hT0R]; exact (not_mem_rowSub_iff hdisj _).mpr hcA)
            rw [hT0R, mem_rowSub_iff] at hrR
            refine ⟨r.val, hrR, hrc, ?_⟩
            have h0 : T0.entry (some r) ⟨c, Finset.mem_union_left B hcA⟩ = 0 := (fin2_ne_one_iff _).mp hne1
            dsimp only [T, rebuildFromCore]
            simp [hrR, hcNotB, show r.val < c from hrc, hcA, h0]
        have hTY : YSet T = B := by
          ext r
          rw [EWTableauOn.mem_rowsWithOne_iff, hTR]
          constructor
          · rintro ⟨hrB, _⟩; exact hrB
          · intro hrB
            have hlastNotB : Fin.last m ∉ B := fun h => hlast (Finset.mem_union_right A h)
            have hlastNotA : Fin.last m ∉ A := fun h => hlast (Finset.mem_union_left B h)
            have hne : r ≠ Fin.last m := fun h => hlastNotB (h ▸ hrB)
            have hlt : r < Fin.last m := lt_of_le_of_ne (Fin.le_last r) hne
            refine ⟨hrB, Fin.last m, hlastNotB, hlt, ?_⟩
            dsimp only [T, rebuildFromCore]
            simp [hrB, hlastNotB, hlt, hlastNotA, hlastD]
        ⟨T, hTX, hTY⟩
      left_inv := fun ⟨T, hX, hY⟩ => by
        apply Subtype.ext
        have hW_empty : T.allZeroRows = ∅ := by
          have hlastCol : Fin.last m ∈ T.allOneCols := by
            have hpart := (ew_four_way_partition T).2
            rw [show T.colsWithZero = A from hX, show T.rowsWithOne = B from hY] at hpart
            have hlastZW : Fin.last m ∈ T.allOneCols ∪ T.allZeroRows := hpart.symm ▸ hlastD
            rcases Finset.mem_union.mp hlastZW with h1 | h2
            · exact h1
            · exact absurd ((EWTableauOn.mem_allZeroRows_iff T _).mp h2).1
                (EWTableauOn.last_not_mem_nonTopRows T)
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          exact not_lt.mpr (Fin.le_last w) (ew_sources_ordered T hlastCol hw)
        have hTR : T.nonTopRows = B := by
          rw [← EWTableauOn.rowsWithOne_union_allZeroRows T, hW_empty, Finset.union_empty]
          exact hY
        refine EWTableauOn.ext (by simp [rebuildFromCore, hTR]) ?_
        intro r c hcell
        cases r with
        | none =>
          simp only [isCell, rebuildFromCore, Finset.union_empty] at hcell ⊢
          simp only [hcell.1, not_false_eq_true, ↓reduceIte]
          exact (T.top_row_ones c (hTR.symm ▸ hcell.1)).symm
        | some r' =>
          simp only [isCell, rebuildFromCore, Finset.union_empty] at hcell ⊢
          obtain ⟨hcNotB, hrB, hrc⟩ := hcell
          simp only [hrB, hcNotB, hrc, not_false_eq_true, and_self, ↓reduceIte]
          by_cases hcA : c ∈ A
          · simp [hcA, restrictCore]
          · have hcD : c ∈ D := Finset.mem_compl.mpr (by simp [hcA, hcNotB])
            have hcZ : c ∈ T.allOneCols := by
              have hpart := (ew_four_way_partition T).2
              rw [show T.colsWithZero = A from hX, show T.rowsWithOne = B from hY,
                hW_empty, Finset.union_empty] at hpart
              exact hpart.symm ▸ hcD
            simp only [hcA, and_false, ↓reduceDIte, hcD, ↓reduceIte]
            exact ((EWTableauOn.mem_allOneCols_iff T c).mp hcZ).2 r' (hTR.symm ▸ hrB) hrc |>.symm
      right_inv := fun ⟨T0, hT0R, _⟩ => by
        apply Subtype.ext
        refine EWTableauOn.ext (by simp [restrictCore, hT0R]) ?_
        intro r c hcell
        cases r with
        | none =>
          simp only [isCell, restrictCore, rebuildFromCore, Finset.union_empty] at hcell ⊢
          have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcell.1
          have hcNotB : c.val ∉ B := Finset.disjoint_left.mp hdisj hcA
          rw [T0.top_row_ones c (hT0R.symm ▸ hcell.1)]
          simp [hcNotB]
        | some r' =>
          simp only [isCell, restrictCore, rebuildFromCore, Finset.union_empty] at hcell ⊢
          obtain ⟨hcNotR, hr'R, hrc⟩ := hcell
          have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcNotR
          have hcNotB : c.val ∉ B := Finset.disjoint_left.mp hdisj hcA
          have hr'B : r'.val ∈ B := (mem_rowSub_iff r').mp hr'R
          simp [hr'B, hcNotB, show r'.val < c.val from hrc, hcA] }

/-- Step 2, Case 3: if `Fin.last m ∈ A`, then
`N(A, B) = ∑ d ∈ (A ∪ B)ᶜ, (c1Count A B d + c2Count A B d)`. -/
theorem ew_count_last_mem_A {m : ℕ} {A B : Finset (Fin (m + 1))}
    (hdisj : Disjoint A B) (hlast : Fin.last m ∈ A) :
    Fintype.card { T : EWTableau (m + 1) // XSet T = A ∧ YSet T = B } =
      ∑ d ∈ (A ∪ B)ᶜ, (c1Count A B d + c2Count A B d) := by
  classical
  let D : Finset (Fin (m + 1)) := (A ∪ B)ᶜ
  have : Nonempty (LabelSub A B) := ⟨⟨Fin.last m, Finset.mem_union_left B hlast⟩⟩
  let S1 (d : Fin (m + 1)) :=
    { T0 : EWTableauOn (LabelSub A B) //
      T0.nonTopRows = rowSub A B ∧ T0.allZeroRows = ∅ ∧ ∀ a ∈ T0.allOneCols, d < a.val }
  let S2 (d : Fin (m + 1)) :=
    { T0 : EWTableauOn (LabelSub A B) //
      T0.nonTopRows = rowSub A B ∧ T0.allOneCols = ∅ ∧ ∀ b ∈ T0.allZeroRows, b.val < d }
  have hrhs : ∑ d ∈ D, (c1Count A B d + c2Count A B d) =
      Fintype.card (Σ d : { d : Fin (m + 1) // d ∈ D }, S1 d.val ⊕ S2 d.val) := by
    rw [Fintype.card_sigma, Finset.univ_eq_attach]
    rw [← Finset.sum_attach (s := D) (f := fun d => c1Count A B d + c2Count A B d)]
    apply Finset.sum_congr rfl
    intro d _
    rw [Fintype.card_sum]
    rfl
  rw [hrhs]
  have hcore_char : ∀ (T : EWTableau (m + 1)) (hX : XSet T = A) (hY : YSet T = B),
      let T0 := restrictCore hdisj T hX hY
      (∀ a ∈ T0.allOneCols, ∃ w ∈ T.allZeroRows, w < a.val) ∧
      (∀ b ∈ T0.allZeroRows, ∃ z ∈ T.allOneCols, b.val < z) := by
    intro T hX hY T0
    constructor
    · intro a ha
      rw [EWTableauOn.mem_allOneCols_iff] at ha
      have haA : a.val ∈ A := (not_mem_rowSub_iff hdisj a).mp ha.1
      have haX : a.val ∈ T.colsWithZero := by change a.val ∈ XSet T; rw [hX]; exact haA
      obtain ⟨_, w, hwR, hwa, h0⟩ := (EWTableauOn.mem_colsWithZero_iff T a.val).mp haX
      have hwNotB : w ∉ B := by
        intro hwB
        have h1 := ha.2 ⟨w, Finset.mem_union_right A hwB⟩ ((mem_rowSub_iff _).mpr hwB) hwa
        change T.entry (some w) a.val = 1 at h1
        rw [h0] at h1; exact absurd h1 (by decide)
      have hwW : w ∈ T.allZeroRows := by
        have h := EWTableauOn.rowsWithOne_union_allZeroRows T
        have hm : w ∈ T.rowsWithOne ∪ T.allZeroRows := h.symm ▸ hwR
        exact (Finset.mem_union.mp hm).resolve_left (by rwa [show T.rowsWithOne = B from hY])
      exact ⟨w, hwW, hwa⟩
    · intro b hb
      rw [EWTableauOn.mem_allZeroRows_iff] at hb
      have hbB : b.val ∈ B := (mem_rowSub_iff b).mp hb.1
      have hbY : b.val ∈ T.rowsWithOne := by change b.val ∈ YSet T; rw [hY]; exact hbB
      obtain ⟨_, z, hzNotR, hbz, h1⟩ := (EWTableauOn.mem_rowsWithOne_iff T b.val).mp hbY
      have hzNotA : z ∉ A := by
        intro hzA
        have h0 := hb.2 ⟨z, Finset.mem_union_left B hzA⟩
          ((not_mem_rowSub_iff hdisj _).mpr hzA) hbz
        change T.entry (some b.val) z = 0 at h0
        rw [h0] at h1; exact absurd h1 (by decide)
      have hzZ : z ∈ T.allOneCols := by
        have h := EWTableauOn.colsWithZero_union_allOneCols T
        have hm : z ∈ T.colsWithZero ∪ T.allOneCols := h.symm ▸ (EWTableauOn.mem_cols_iff T z).mpr hzNotR
        exact (Finset.mem_union.mp hm).resolve_left (by rwa [show T.colsWithZero = A from hX])
      exact ⟨z, hzZ, hbz⟩
  have hnot_both : ∀ (T : EWTableau (m + 1)) (hX : XSet T = A) (hY : YSet T = B),
      let T0 := restrictCore hdisj T hX hY
      ¬ (T0.allOneCols.Nonempty ∧ T0.allZeroRows.Nonempty) := by
    intro T hX hY T0 ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨h1, h2⟩ := hcore_char T hX hY
    obtain ⟨w, hw, hwa⟩ := h1 a ha
    obtain ⟨z, hz, hbz⟩ := h2 b hb
    have hab : a.val < b.val := ew_sources_ordered T0 ha hb
    have hzw : z < w := ew_sources_ordered T hz hw
    exact lt_irrefl w (lt_trans hwa (lt_trans hab (lt_trans hbz hzw)))
  let toF : { T : EWTableau (m + 1) // XSet T = A ∧ YSet T = B } →
      (Σ d : { d : Fin (m + 1) // d ∈ D }, S1 d.val ⊕ S2 d.val) := fun ⟨T, hX, hY⟩ =>
    let T0 := restrictCore hdisj T hX hY
    have hpart := (ew_four_way_partition T).2
    have hpart' : T.allOneCols ∪ T.allZeroRows = D := by
      rwa [show T.colsWithZero = A from hX, show T.rowsWithOne = B from hY] at hpart
    if hZ : T0.allOneCols.Nonempty then
      have hW0 : T0.allZeroRows = ∅ := by
        by_contra hne
        exact hnot_both T hX hY ⟨hZ, Finset.nonempty_iff_ne_empty.mpr hne⟩
      have hTW_ne : T.allZeroRows.Nonempty := by
        obtain ⟨a, ha⟩ := hZ
        obtain ⟨w, hw, _⟩ := (hcore_char T hX hY).1 a ha
        exact ⟨w, hw⟩
      let d := T.allZeroRows.min' hTW_ne
      have hdW : d ∈ T.allZeroRows := Finset.min'_mem _ _
      have hdD : d ∈ D := hpart' ▸ Finset.mem_union_right _ hdW
      ⟨⟨d, hdD⟩, Sum.inl ⟨T0, rfl, hW0, fun a ha => by
        obtain ⟨w, hw, hwa⟩ := (hcore_char T hX hY).1 a ha
        exact lt_of_le_of_lt (Finset.min'_le _ w hw) hwa⟩⟩
    else
      have hZ0 : T0.allOneCols = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZ
      have hW0_ne : T0.allZeroRows.Nonempty :=
        (ew_has_source_of_nonempty T0).resolve_left hZ
      have hTZ_ne : T.allOneCols.Nonempty := by
        obtain ⟨b, hb⟩ := hW0_ne
        obtain ⟨z, hz, _⟩ := (hcore_char T hX hY).2 b hb
        exact ⟨z, hz⟩
      let d := T.allOneCols.max' hTZ_ne
      have hdZ : d ∈ T.allOneCols := Finset.max'_mem _ _
      have hdD : d ∈ D := hpart' ▸ Finset.mem_union_left _ hdZ
      ⟨⟨d, hdD⟩, Sum.inr ⟨T0, rfl, hZ0, fun b hb => by
        obtain ⟨z, hz, hbz⟩ := (hcore_char T hX hY).2 b hb
        exact lt_of_lt_of_le hbz (Finset.le_max' _ z hz)⟩⟩
  let invF : (Σ d : { d : Fin (m + 1) // d ∈ D }, S1 d.val ⊕ S2 d.val) →
      { T : EWTableau (m + 1) // XSet T = A ∧ YSet T = B } := fun ⟨⟨d, hdD⟩, s⟩ =>
    match s with
    | Sum.inl ⟨T0, hT0R, hT0W, hT0gt⟩ =>
      let Z := D.filter (· < d)
      let W := D.filter (d ≤ ·)
      have hZW : Z ∪ W = D := by
        ext x; simp only [Z, W, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases lt_or_ge x d with hlt | hge
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hge⟩
      have hWcol : ∀ w ∈ W, ∃ a ∈ A, w < a := fun w hw => by
        have hwD : w ∈ D := (Finset.mem_filter.mp hw).1
        have hne : w ≠ Fin.last m := fun h => by
          rw [h] at hwD
          exact (Finset.mem_compl.mp hwD) (Finset.mem_union_left B hlast)
        exact ⟨Fin.last m, hlast, lt_of_le_of_ne (Fin.le_last w) hne⟩
      let T := rebuildFromCore (Z := Z) (W := W) hdisj hZW
        (fun z hz w hw => lt_of_lt_of_le (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hw).2)
        hWcol T0 hT0R
      have hTX : XSet T = A := by
        ext c
        rw [EWTableauOn.mem_colsWithZero_iff]
        simp only [T, rebuildFromCore]
        constructor
        · rintro ⟨hcNotBW, r, hrBW, hrc, h0⟩
          by_contra hcNotA
          have hcD : c ∈ D := Finset.mem_compl.mpr (by
            rw [Finset.mem_union]; push Not
            exact ⟨hcNotA, fun h => hcNotBW (Finset.mem_union_left W h)⟩)
          have hcZ : c ∈ Z := by
            have := hZW.symm ▸ hcD
            exact (Finset.mem_union.mp this).resolve_right (fun h => hcNotBW (Finset.mem_union_right B h))
          simp [hrBW, hcNotBW, hrc, hcNotA, hcZ] at h0
        · intro hcA
          have hcNotD : c ∉ D := fun h => (Finset.mem_compl.mp h) (Finset.mem_union_left B hcA)
          have hcNotBW : c ∉ B ∪ W := by
            rw [Finset.mem_union]; push Not
            exact ⟨Finset.disjoint_left.mp hdisj hcA, fun h => hcNotD (Finset.mem_filter.mp h).1⟩
          have hcNotZ : c ∉ Z := fun h => hcNotD (Finset.mem_filter.mp h).1
          refine ⟨hcNotBW, ?_⟩
          by_cases hc1 : ⟨c, Finset.mem_union_left B hcA⟩ ∈ T0.allOneCols
          · have hdc : d < c := hT0gt _ hc1
            have hdW : d ∈ W := Finset.mem_filter.mpr ⟨hdD, le_refl d⟩
            have hdNotB : d ∉ B := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_right A h)
            refine ⟨d, Finset.mem_union_right B hdW, hdc, ?_⟩
            simp [Finset.mem_union_right B hdW, hcNotBW, hdc, hdNotB, hcNotZ]
          · rw [EWTableauOn.mem_allOneCols_iff] at hc1
            push Not at hc1
            obtain ⟨r, hrR, hrc, hne1⟩ := hc1 (by rw [hT0R]; exact (not_mem_rowSub_iff hdisj _).mpr hcA)
            rw [hT0R, mem_rowSub_iff] at hrR
            refine ⟨r.val, Finset.mem_union_left W hrR, hrc, ?_⟩
            have h0 := (fin2_ne_one_iff _).mp hne1
            simp [Finset.mem_union_left W hrR, hcNotBW, show r.val < c from hrc, hrR, hcA, h0]
      have hTY : YSet T = B := by
        ext r
        rw [EWTableauOn.mem_rowsWithOne_iff]
        simp only [T, rebuildFromCore]
        constructor
        · rintro ⟨hrBW, c, hcNotBW, hrc, h1⟩
          rcases Finset.mem_union.mp hrBW with hrB | hrW
          · exact hrB
          · exfalso
            have hrNotB : r ∉ B := fun h => (Finset.mem_compl.mp (Finset.mem_filter.mp hrW).1) (Finset.mem_union_right A h)
            have hcNotZ : c ∉ Z := fun hcZ =>
              lt_irrefl r (lt_trans hrc (lt_of_lt_of_le (Finset.mem_filter.mp hcZ).2 (Finset.mem_filter.mp hrW).2))
            simp [hrBW, hcNotBW, hrc, hrNotB, hcNotZ] at h1
        · intro hrB
          refine ⟨Finset.mem_union_left W hrB, ?_⟩
          have hrNot0 : ⟨r, Finset.mem_union_right A hrB⟩ ∉ T0.allZeroRows := by
            rw [hT0W]; exact Finset.notMem_empty _
          rw [EWTableauOn.mem_allZeroRows_iff] at hrNot0
          push Not at hrNot0
          obtain ⟨c, hcNotR, hrc, hne0⟩ := hrNot0 (by rw [hT0R, mem_rowSub_iff]; exact hrB)
          rw [hT0R] at hcNotR
          have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcNotR
          have hcNotBW : c.val ∉ B ∪ W := by
            rw [Finset.mem_union]; push Not
            exact ⟨Finset.disjoint_left.mp hdisj hcA, fun h =>
              (Finset.mem_compl.mp (Finset.mem_filter.mp h).1) (Finset.mem_union_left B hcA)⟩
          refine ⟨c.val, hcNotBW, hrc, ?_⟩
          have h1 := (fin2_ne_zero_iff _).mp hne0
          simp [Finset.mem_union_left W hrB, hcNotBW, show r < c.val from hrc, hrB, hcA, h1]
      ⟨T, hTX, hTY⟩
    | Sum.inr ⟨T0, hT0R, hT0Z, hT0lt⟩ =>
      let Z := D.filter (· ≤ d)
      let W := D.filter (d < ·)
      have hZW : Z ∪ W = D := by
        ext x; simp only [Z, W, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt x d with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      have hWcol : ∀ w ∈ W, ∃ a ∈ A, w < a := fun w hw => by
        have hwD : w ∈ D := (Finset.mem_filter.mp hw).1
        have hne : w ≠ Fin.last m := fun h => by
          rw [h] at hwD
          exact (Finset.mem_compl.mp hwD) (Finset.mem_union_left B hlast)
        exact ⟨Fin.last m, hlast, lt_of_le_of_ne (Fin.le_last w) hne⟩
      let T := rebuildFromCore (Z := Z) (W := W) hdisj hZW
        (fun z hz w hw => lt_of_le_of_lt (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hw).2)
        hWcol T0 hT0R
      have hTX : XSet T = A := by
        ext c
        rw [EWTableauOn.mem_colsWithZero_iff]
        simp only [T, rebuildFromCore]
        constructor
        · rintro ⟨hcNotBW, r, hrBW, hrc, h0⟩
          by_contra hcNotA
          have hcD : c ∈ D := Finset.mem_compl.mpr (by
            rw [Finset.mem_union]; push Not
            exact ⟨hcNotA, fun h => hcNotBW (Finset.mem_union_left W h)⟩)
          have hcZ : c ∈ Z := by
            have := hZW.symm ▸ hcD
            exact (Finset.mem_union.mp this).resolve_right (fun h => hcNotBW (Finset.mem_union_right B h))
          simp [hrBW, hcNotBW, hrc, hcNotA, hcZ] at h0
        · intro hcA
          have hcNotD : c ∉ D := fun h => (Finset.mem_compl.mp h) (Finset.mem_union_left B hcA)
          have hcNotBW : c ∉ B ∪ W := by
            rw [Finset.mem_union]; push Not
            exact ⟨Finset.disjoint_left.mp hdisj hcA, fun h => hcNotD (Finset.mem_filter.mp h).1⟩
          refine ⟨hcNotBW, ?_⟩
          have hcNot1 : ⟨c, Finset.mem_union_left B hcA⟩ ∉ T0.allOneCols := by
            rw [hT0Z]; exact Finset.notMem_empty _
          rw [EWTableauOn.mem_allOneCols_iff] at hcNot1
          push Not at hcNot1
          obtain ⟨r, hrR, hrc, hne1⟩ := hcNot1 (by rw [hT0R]; exact (not_mem_rowSub_iff hdisj _).mpr hcA)
          rw [hT0R, mem_rowSub_iff] at hrR
          refine ⟨r.val, Finset.mem_union_left W hrR, hrc, ?_⟩
          have h0 := (fin2_ne_one_iff _).mp hne1
          simp [Finset.mem_union_left W hrR, hcNotBW, show r.val < c from hrc, hrR, hcA, h0]
      have hTY : YSet T = B := by
        ext r
        rw [EWTableauOn.mem_rowsWithOne_iff]
        simp only [T, rebuildFromCore]
        constructor
        · rintro ⟨hrBW, c, hcNotBW, hrc, h1⟩
          rcases Finset.mem_union.mp hrBW with hrB | hrW
          · exact hrB
          · exfalso
            have hrNotB : r ∉ B := fun h => (Finset.mem_compl.mp (Finset.mem_filter.mp hrW).1) (Finset.mem_union_right A h)
            have hcNotZ : c ∉ Z := fun hcZ =>
              lt_irrefl r (lt_trans hrc (lt_of_le_of_lt (Finset.mem_filter.mp hcZ).2 (Finset.mem_filter.mp hrW).2))
            simp [hrBW, hcNotBW, hrc, hrNotB, hcNotZ] at h1
        · intro hrB
          refine ⟨Finset.mem_union_left W hrB, ?_⟩
          by_cases hr0 : ⟨r, Finset.mem_union_right A hrB⟩ ∈ T0.allZeroRows
          · have hrd : r < d := hT0lt _ hr0
            have hdZ : d ∈ Z := Finset.mem_filter.mpr ⟨hdD, le_refl d⟩
            have hdNotBW : d ∉ B ∪ W := by
              rw [Finset.mem_union]; push Not
              exact ⟨fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_right A h),
                fun h => lt_irrefl d (Finset.mem_filter.mp h).2⟩
            have hdNotA : d ∉ A := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_left B h)
            refine ⟨d, hdNotBW, hrd, ?_⟩
            simp [Finset.mem_union_left W hrB, hdNotBW, hrd, hdNotA, hdZ]
          · rw [EWTableauOn.mem_allZeroRows_iff] at hr0
            push Not at hr0
            obtain ⟨c, hcNotR, hrc, hne0⟩ := hr0 (by rw [hT0R, mem_rowSub_iff]; exact hrB)
            rw [hT0R] at hcNotR
            have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcNotR
            have hcNotBW : c.val ∉ B ∪ W := by
              rw [Finset.mem_union]; push Not
              exact ⟨Finset.disjoint_left.mp hdisj hcA, fun h =>
                (Finset.mem_compl.mp (Finset.mem_filter.mp h).1) (Finset.mem_union_left B hcA)⟩
            refine ⟨c.val, hcNotBW, hrc, ?_⟩
            have h1 := (fin2_ne_zero_iff _).mp hne0
            simp [Finset.mem_union_left W hrB, hcNotBW, show r < c.val from hrc, hrB, hcA, h1]
      ⟨T, hTX, hTY⟩
  refine Fintype.card_congr
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨T, hX, hY⟩ => by
        apply Subtype.ext
        have hpart := (ew_four_way_partition T).2
        have hpart' : T.allOneCols ∪ T.allZeroRows = D := by
          rwa [show T.colsWithZero = A from hX, show T.rowsWithOne = B from hY] at hpart
        by_cases hZ : (restrictCore hdisj T hX hY).allOneCols.Nonempty
        · have hW0 : (restrictCore hdisj T hX hY).allZeroRows = ∅ := by
            by_contra hne
            exact hnot_both T hX hY ⟨hZ, Finset.nonempty_iff_ne_empty.mpr hne⟩
          have hTW_ne : T.allZeroRows.Nonempty := by
            obtain ⟨a, ha⟩ := hZ
            obtain ⟨w, hw, _⟩ := (hcore_char T hX hY).1 a ha
            exact ⟨w, hw⟩
          let d := T.allZeroRows.min' hTW_ne
          have hdD : d ∈ D := hpart' ▸ Finset.mem_union_right _ (Finset.min'_mem _ _)
          have hto : toF ⟨T, hX, hY⟩ =
              ⟨⟨d, hdD⟩, Sum.inl ⟨restrictCore hdisj T hX hY, rfl, hW0, fun a ha => by
                obtain ⟨w, hw, hwa⟩ := (hcore_char T hX hY).1 a ha
                exact lt_of_le_of_lt (Finset.min'_le _ w hw) hwa⟩⟩ := by
            dsimp only [toF]
            simp only [hZ, ↓reduceDIte]
            rfl
          rw [hto]
          dsimp only [invF]
          have hW_eq : D.filter (d ≤ ·) = T.allZeroRows := by
            ext x
            rw [Finset.mem_filter]
            constructor
            · rintro ⟨hxD, hdx⟩
              have hxZW := hpart'.symm ▸ hxD
              rcases Finset.mem_union.mp hxZW with hxZ | hxW
              · exact absurd (lt_of_le_of_lt hdx (ew_sources_ordered T hxZ (Finset.min'_mem _ _))) (lt_irrefl _)
              · exact hxW
            · intro hxW
              exact ⟨hpart' ▸ Finset.mem_union_right _ hxW, Finset.min'_le _ x hxW⟩
          have hZ_eq : D.filter (· < d) = T.allOneCols := by
            ext x
            rw [Finset.mem_filter]
            constructor
            · rintro ⟨hxD, hxd⟩
              have hxZW := hpart'.symm ▸ hxD
              rcases Finset.mem_union.mp hxZW with hxZ | hxW
              · exact hxZ
              · exact absurd (lt_of_le_of_lt (Finset.min'_le _ x hxW) hxd) (lt_irrefl _)
            · intro hxZ
              exact ⟨hpart' ▸ Finset.mem_union_left _ hxZ, ew_sources_ordered T hxZ (Finset.min'_mem _ _)⟩
          have hR_eq : B ∪ D.filter (d ≤ ·) = T.nonTopRows := by
            rw [hW_eq, ← hY, EWTableauOn.rowsWithOne_union_allZeroRows]
          refine EWTableauOn.ext (by simp only [rebuildFromCore, hR_eq]) ?_
          intro r c hcell
          cases r with
          | none =>
            simp only [isCell, rebuildFromCore] at hcell ⊢
            simp only [hcell.1, not_false_eq_true, ↓reduceIte]
            exact (T.top_row_ones c (hR_eq ▸ hcell.1)).symm
          | some r' =>
            simp only [isCell, rebuildFromCore] at hcell ⊢
            obtain ⟨hcNotBW, hrBW, hrc⟩ := hcell
            simp only [hrBW, hcNotBW, hrc, not_false_eq_true, and_self, ↓reduceIte]
            by_cases hBA : r' ∈ B ∧ c ∈ A
            · simp [hBA, restrictCore]
            · simp only [hBA, ↓reduceDIte]
              by_cases hcZ : c ∈ D.filter (· < d)
              · simp only [hcZ, ↓reduceIte]
                rw [hZ_eq] at hcZ
                exact ((EWTableauOn.mem_allOneCols_iff T c).mp hcZ).2 r' (hR_eq ▸ hrBW) hrc |>.symm
              · simp only [hcZ, ↓reduceIte]
                have hrW : r' ∈ T.allZeroRows := by
                  rw [← hW_eq]
                  rcases Finset.mem_union.mp hrBW with hrB | hrW'
                  · exfalso
                    have hcA : c ∈ A := by
                      have hcCol : c ∈ T.cols := (EWTableauOn.mem_cols_iff T c).mpr (hR_eq ▸ hcNotBW)
                      rw [← EWTableauOn.colsWithZero_union_allOneCols, show T.colsWithZero = A from hX, ← hZ_eq, Finset.mem_union] at hcCol
                      exact hcCol.resolve_right hcZ
                    exact hBA ⟨hrB, hcA⟩
                  · exact hrW'
                exact ((EWTableauOn.mem_allZeroRows_iff T r').mp hrW).2 c (hR_eq ▸ hcNotBW) hrc |>.symm
        · have hZ0 : (restrictCore hdisj T hX hY).allOneCols = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZ
          have hW0_ne : (restrictCore hdisj T hX hY).allZeroRows.Nonempty :=
            (ew_has_source_of_nonempty _).resolve_left hZ
          have hTZ_ne : T.allOneCols.Nonempty := by
            obtain ⟨b, hb⟩ := hW0_ne
            obtain ⟨z, hz, _⟩ := (hcore_char T hX hY).2 b hb
            exact ⟨z, hz⟩
          let d := T.allOneCols.max' hTZ_ne
          have hdD : d ∈ D := hpart' ▸ Finset.mem_union_left _ (Finset.max'_mem _ _)
          have hto : toF ⟨T, hX, hY⟩ =
              ⟨⟨d, hdD⟩, Sum.inr ⟨restrictCore hdisj T hX hY, rfl, hZ0, fun b hb => by
                obtain ⟨z, hz, hbz⟩ := (hcore_char T hX hY).2 b hb
                exact lt_of_lt_of_le hbz (Finset.le_max' _ z hz)⟩⟩ := by
            dsimp only [toF]
            simp only [hZ, ↓reduceDIte]
            rfl
          rw [hto]
          dsimp only [invF]
          have hZ_eq : D.filter (· ≤ d) = T.allOneCols := by
            ext x
            rw [Finset.mem_filter]
            constructor
            · rintro ⟨hxD, hxd⟩
              have hxZW := hpart'.symm ▸ hxD
              rcases Finset.mem_union.mp hxZW with hxZ | hxW
              · exact hxZ
              · exact absurd (lt_of_le_of_lt hxd (ew_sources_ordered T (Finset.max'_mem _ _) hxW)) (lt_irrefl _)
            · intro hxZ
              exact ⟨hpart' ▸ Finset.mem_union_left _ hxZ, Finset.le_max' _ x hxZ⟩
          have hW_eq : D.filter (d < ·) = T.allZeroRows := by
            ext x
            rw [Finset.mem_filter]
            constructor
            · rintro ⟨hxD, hdx⟩
              have hxZW := hpart'.symm ▸ hxD
              rcases Finset.mem_union.mp hxZW with hxZ | hxW
              · exact absurd (lt_of_le_of_lt (Finset.le_max' _ x hxZ) hdx) (lt_irrefl _)
              · exact hxW
            · intro hxW
              exact ⟨hpart' ▸ Finset.mem_union_right _ hxW, ew_sources_ordered T (Finset.max'_mem _ _) hxW⟩
          have hR_eq : B ∪ D.filter (d < ·) = T.nonTopRows := by
            rw [hW_eq, ← hY, EWTableauOn.rowsWithOne_union_allZeroRows]
          refine EWTableauOn.ext (by simp only [rebuildFromCore, hR_eq]) ?_
          intro r c hcell
          cases r with
          | none =>
            simp only [isCell, rebuildFromCore] at hcell ⊢
            simp only [hcell.1, not_false_eq_true, ↓reduceIte]
            exact (T.top_row_ones c (hR_eq ▸ hcell.1)).symm
          | some r' =>
            simp only [isCell, rebuildFromCore] at hcell ⊢
            obtain ⟨hcNotBW, hrBW, hrc⟩ := hcell
            simp only [hrBW, hcNotBW, hrc, not_false_eq_true, and_self, ↓reduceIte]
            by_cases hBA : r' ∈ B ∧ c ∈ A
            · simp [hBA, restrictCore]
            · simp only [hBA, ↓reduceDIte]
              by_cases hcZ : c ∈ D.filter (· ≤ d)
              · simp only [hcZ, ↓reduceIte]
                rw [hZ_eq] at hcZ
                exact ((EWTableauOn.mem_allOneCols_iff T c).mp hcZ).2 r' (hR_eq ▸ hrBW) hrc |>.symm
              · simp only [hcZ, ↓reduceIte]
                have hrW : r' ∈ T.allZeroRows := by
                  rw [← hW_eq]
                  rcases Finset.mem_union.mp hrBW with hrB | hrW'
                  · exfalso
                    have hcA : c ∈ A := by
                      have hcCol : c ∈ T.cols := (EWTableauOn.mem_cols_iff T c).mpr (hR_eq ▸ hcNotBW)
                      rw [← EWTableauOn.colsWithZero_union_allOneCols, show T.colsWithZero = A from hX, ← hZ_eq, Finset.mem_union] at hcCol
                      exact hcCol.resolve_right hcZ
                    exact hBA ⟨hrB, hcA⟩
                  · exact hrW'
                exact ((EWTableauOn.mem_allZeroRows_iff T r').mp hrW).2 c (hR_eq ▸ hcNotBW) hrc |>.symm
      right_inv := fun ⟨⟨d, hdD⟩, s⟩ => by
        cases s with
        | inl s1 =>
          obtain ⟨T0, hT0R, hT0W, hT0gt⟩ := s1
          have hT0Z_ne : T0.allOneCols.Nonempty :=
            (ew_has_source_of_nonempty T0).resolve_right (by simp [hT0W])
          dsimp only [toF, invF]
          have hcore_eq : ∀ h1 h2 h3 hX hY,
              restrictCore hdisj (rebuildFromCore (Z := D.filter (· < d)) (W := D.filter (d ≤ ·))
                hdisj h1 h2 h3 T0 hT0R) hX hY = T0 := by
            intro h1 h2 h3 hX hY
            refine EWTableauOn.ext (by simp [restrictCore, hT0R]) ?_
            intro r c hcell
            cases r with
            | none =>
              simp only [isCell, restrictCore, rebuildFromCore] at hcell ⊢
              have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcell.1
              have hcNotBW : c.val ∉ B ∪ D.filter (d ≤ ·) := by
                rw [Finset.mem_union]; push Not
                exact ⟨Finset.disjoint_left.mp hdisj hcA, fun h =>
                  (Finset.mem_compl.mp (Finset.mem_filter.mp h).1) (Finset.mem_union_left B hcA)⟩
              simp only [hcNotBW]
              exact (T0.top_row_ones c (hT0R.symm ▸ hcell.1)).symm
            | some r' =>
              simp only [isCell, restrictCore, rebuildFromCore] at hcell ⊢
              obtain ⟨hcNotR, hr'R, hrc⟩ := hcell
              have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcNotR
              have hr'B : r'.val ∈ B := (mem_rowSub_iff r').mp hr'R
              have hcNotBW : c.val ∉ B ∪ D.filter (d ≤ ·) := by
                rw [Finset.mem_union]; push Not
                exact ⟨Finset.disjoint_left.mp hdisj hcA, fun h =>
                  (Finset.mem_compl.mp (Finset.mem_filter.mp h).1) (Finset.mem_union_left B hcA)⟩
              simp [Finset.mem_union_left _ hr'B, hcNotBW, show r'.val < c.val from hrc, hr'B, hcA]
          have hW_rec : ∀ h1 h2 h3, (rebuildFromCore (Z := D.filter (· < d)) (W := D.filter (d ≤ ·))
              hdisj h1 h2 h3 T0 hT0R).allZeroRows = D.filter (d ≤ ·) := by
            intro h1 h2 h3
            ext r
            rw [EWTableauOn.mem_allZeroRows_iff, Finset.mem_filter]
            simp only [rebuildFromCore]
            constructor
            · rintro ⟨hrBW, hall⟩
              rcases Finset.mem_union.mp hrBW with hrB | hrW
              · exfalso
                have hrNot0 : ⟨r, Finset.mem_union_right A hrB⟩ ∉ T0.allZeroRows := by
                  rw [hT0W]; exact Finset.notMem_empty _
                rw [EWTableauOn.mem_allZeroRows_iff] at hrNot0
                push Not at hrNot0
                obtain ⟨c, hcNotR, hrc, hne0⟩ := hrNot0 (by rw [hT0R, mem_rowSub_iff]; exact hrB)
                rw [hT0R] at hcNotR
                have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcNotR
                have hcNotBW : c.val ∉ B ∪ D.filter (d ≤ ·) := by
                  rw [Finset.mem_union]; push Not
                  exact ⟨Finset.disjoint_left.mp hdisj hcA, fun h =>
                    (Finset.mem_compl.mp (Finset.mem_filter.mp h).1) (Finset.mem_union_left B hcA)⟩
                have h0 := hall c.val hcNotBW hrc
                simp [hrBW, hcNotBW, show r < c.val from hrc, hrB, hcA] at h0
                exact hne0 h0
              · exact Finset.mem_filter.mp hrW
            · rintro ⟨hrD, hdr⟩
              have hrW : r ∈ D.filter (d ≤ ·) := Finset.mem_filter.mpr ⟨hrD, hdr⟩
              have hrNotB : r ∉ B := fun h => (Finset.mem_compl.mp hrD) (Finset.mem_union_right A h)
              refine ⟨Finset.mem_union_right B hrW, fun c hcNotBW hrc => ?_⟩
              have hcNotZ : c ∉ D.filter (· < d) := fun h =>
                lt_irrefl r (lt_trans hrc (lt_of_lt_of_le (Finset.mem_filter.mp h).2 hdr))
              simp [Finset.mem_union_right B hrW, hcNotBW, hrc, hrNotB, hcNotZ]
          have hd_min : ∀ h1 h2 h3 hne, (rebuildFromCore (Z := D.filter (· < d)) (W := D.filter (d ≤ ·))
              hdisj h1 h2 h3 T0 hT0R).allZeroRows.min' hne = d := by
            intro h1 h2 h3 hne
            apply le_antisymm
            · apply Finset.min'_le
              rw [hW_rec h1 h2 h3]
              exact Finset.mem_filter.mpr ⟨hdD, le_refl d⟩
            · set x := (rebuildFromCore (Z := D.filter (· < d)) (W := D.filter (d ≤ ·))
                  hdisj h1 h2 h3 T0 hT0R).allZeroRows.min' hne
              have hm : x ∈ (rebuildFromCore (Z := D.filter (· < d)) (W := D.filter (d ≤ ·))
                  hdisj h1 h2 h3 T0 hT0R).allZeroRows := Finset.min'_mem _ hne
              rw [hW_rec h1 h2 h3] at hm
              exact (Finset.mem_filter.mp hm).2
          simp only [hcore_eq, hT0Z_ne, ↓reduceDIte]
          have hsigma : ∀ (d' : Fin (m + 1)) (hd' : d' ∈ D) (_ : d' = d)
              (hp : T0.nonTopRows = rowSub A B ∧ T0.allZeroRows = ∅ ∧ ∀ a ∈ T0.allOneCols, d' < a.val),
              (⟨⟨d', hd'⟩, Sum.inl ⟨T0, hp⟩⟩ : (d : ↥D) × (S1 d.val ⊕ S2 d.val)) =
                ⟨⟨d, hdD⟩, Sum.inl ⟨T0, hT0R, hT0W, hT0gt⟩⟩ := by
            rintro _ _ rfl _; rfl
          exact hsigma _ _ (hd_min _ _ _ _) _
        | inr s2 =>
          obtain ⟨T0, hT0R, hT0Z, hT0lt⟩ := s2
          dsimp only [toF, invF]
          have hcore_eq : ∀ h1 h2 h3 hX hY,
              restrictCore hdisj (rebuildFromCore (Z := D.filter (· ≤ d)) (W := D.filter (d < ·))
                hdisj h1 h2 h3 T0 hT0R) hX hY = T0 := by
            intro h1 h2 h3 hX hY
            refine EWTableauOn.ext (by simp [restrictCore, hT0R]) ?_
            intro r c hcell
            cases r with
            | none =>
              simp only [isCell, restrictCore, rebuildFromCore] at hcell ⊢
              have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcell.1
              have hcNotBW : c.val ∉ B ∪ D.filter (d < ·) := by
                rw [Finset.mem_union]; push Not
                exact ⟨Finset.disjoint_left.mp hdisj hcA, fun h =>
                  (Finset.mem_compl.mp (Finset.mem_filter.mp h).1) (Finset.mem_union_left B hcA)⟩
              simp only [hcNotBW]
              exact (T0.top_row_ones c (hT0R.symm ▸ hcell.1)).symm
            | some r' =>
              simp only [isCell, restrictCore, rebuildFromCore] at hcell ⊢
              obtain ⟨hcNotR, hr'R, hrc⟩ := hcell
              have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcNotR
              have hr'B : r'.val ∈ B := (mem_rowSub_iff r').mp hr'R
              have hcNotBW : c.val ∉ B ∪ D.filter (d < ·) := by
                rw [Finset.mem_union]; push Not
                exact ⟨Finset.disjoint_left.mp hdisj hcA, fun h =>
                  (Finset.mem_compl.mp (Finset.mem_filter.mp h).1) (Finset.mem_union_left B hcA)⟩
              simp [Finset.mem_union_left _ hr'B, hcNotBW, show r'.val < c.val from hrc, hr'B, hcA]
          have hZ_rec : ∀ h1 h2 h3, (rebuildFromCore (Z := D.filter (· ≤ d)) (W := D.filter (d < ·))
              hdisj h1 h2 h3 T0 hT0R).allOneCols = D.filter (· ≤ d) := by
            intro h1 h2 h3
            ext c
            rw [EWTableauOn.mem_allOneCols_iff, Finset.mem_filter]
            simp only [rebuildFromCore]
            constructor
            · rintro ⟨hcNotBW, hall⟩
              by_cases hcA : c ∈ A
              · exfalso
                have hcNot1 : ⟨c, Finset.mem_union_left B hcA⟩ ∉ T0.allOneCols := by
                  rw [hT0Z]; exact Finset.notMem_empty _
                rw [EWTableauOn.mem_allOneCols_iff] at hcNot1
                push Not at hcNot1
                obtain ⟨r, hrR, hrc, hne1⟩ := hcNot1 (by rw [hT0R]; exact (not_mem_rowSub_iff hdisj _).mpr hcA)
                rw [hT0R, mem_rowSub_iff] at hrR
                have h1 := hall r.val (Finset.mem_union_left _ hrR) hrc
                simp [Finset.mem_union_left _ hrR, hcNotBW, show r.val < c from hrc, hrR, hcA] at h1
                exact hne1 h1
              · have hcD : c ∈ D := Finset.mem_compl.mpr (by
                  rw [Finset.mem_union]; push Not
                  exact ⟨hcA, fun h => hcNotBW (Finset.mem_union_left _ h)⟩)
                have hle : c ≤ d := by
                  by_contra hgt
                  exact hcNotBW (Finset.mem_union_right B (Finset.mem_filter.mpr ⟨hcD, not_le.mp hgt⟩))
                exact ⟨hcD, hle⟩
            · rintro ⟨hcD, hcd⟩
              have hcZ : c ∈ D.filter (· ≤ d) := Finset.mem_filter.mpr ⟨hcD, hcd⟩
              have hcNotBW : c ∉ B ∪ D.filter (d < ·) := by
                rw [Finset.mem_union]; push Not
                exact ⟨fun h => (Finset.mem_compl.mp hcD) (Finset.mem_union_right A h),
                  fun h => not_lt.mpr hcd (Finset.mem_filter.mp h).2⟩
              have hcNotA : c ∉ A := fun h => (Finset.mem_compl.mp hcD) (Finset.mem_union_left B h)
              refine ⟨hcNotBW, fun r hrBW hrc => ?_⟩
              simp [hrBW, hcNotBW, hrc, hcNotA, hcZ]
          have hnot_ne : ¬ T0.allOneCols.Nonempty := by simp [hT0Z]
          have hd_max : ∀ h1 h2 h3 hne, (rebuildFromCore (Z := D.filter (· ≤ d)) (W := D.filter (d < ·))
              hdisj h1 h2 h3 T0 hT0R).allOneCols.max' hne = d := by
            intro h1 h2 h3 hne
            apply le_antisymm
            · set x := (rebuildFromCore (Z := D.filter (· ≤ d)) (W := D.filter (d < ·))
                  hdisj h1 h2 h3 T0 hT0R).allOneCols.max' hne
              have hm : x ∈ (rebuildFromCore (Z := D.filter (· ≤ d)) (W := D.filter (d < ·))
                  hdisj h1 h2 h3 T0 hT0R).allOneCols := Finset.max'_mem _ hne
              rw [hZ_rec h1 h2 h3] at hm
              exact (Finset.mem_filter.mp hm).2
            · apply Finset.le_max'
              rw [hZ_rec h1 h2 h3]
              exact Finset.mem_filter.mpr ⟨hdD, le_refl d⟩
          simp only [hcore_eq, hnot_ne, ↓reduceDIte]
          have hsigma : ∀ (d' : Fin (m + 1)) (hd' : d' ∈ D) (_ : d' = d)
              (hp : T0.nonTopRows = rowSub A B ∧ T0.allOneCols = ∅ ∧ ∀ b ∈ T0.allZeroRows, b.val < d'),
              (⟨⟨d', hd'⟩, Sum.inr ⟨T0, hp⟩⟩ : (d : ↥D) × (S1 d.val ⊕ S2 d.val)) =
                ⟨⟨d, hdD⟩, Sum.inr ⟨T0, hT0R, hT0Z, hT0lt⟩⟩ := by
            rintro _ _ rfl _; rfl
          exact hsigma _ _ (hd_max _ _ _ _) _ }

/-! ## Section 3: Step 3 — Permutation Side `P(A, B)` via Shifted Foata Bijection `ρ` -/

/-- Cyclic shift `x ↦ x + 1` on `Fin (m + 1)` (`Fin.last m ↦ 0`). -/
def shiftPerm (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun x := if h : x.val + 1 < m + 1 then ⟨x.val + 1, h⟩ else ⟨0, Nat.zero_lt_succ m⟩
  invFun y := if h : 0 < y.val then ⟨y.val - 1, by have := y.isLt; omega⟩ else Fin.last m
  left_inv x := by
    dsimp only
    by_cases h1 : x.val + 1 < m + 1
    · simp only [h1, ↓reduceDIte]
      have h2 : 0 < x.val + 1 := by omega
      simp only [h2, ↓reduceDIte]
      ext; simp
    · simp only [h1, ↓reduceDIte]
      have h2 : ¬ (0 < (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val) := by simp
      simp only [h2, ↓reduceDIte]
      ext; have := x.isLt; simp [Fin.val_last]; omega
  right_inv y := by
    dsimp only
    by_cases h1 : 0 < y.val
    · simp only [h1, ↓reduceDIte]
      have h2 : (⟨y.val - 1, by have := y.isLt; omega⟩ : Fin (m + 1)).val + 1 < m + 1 := by
        dsimp only; have := y.isLt; omega
      simp only [h2, ↓reduceDIte]
      ext; dsimp only; omega
    · simp only [h1, ↓reduceDIte]
      have h2 : ¬ ((Fin.last m).val + 1 < m + 1) := by simp [Fin.val_last]
      simp only [h2, ↓reduceDIte]
      ext; dsimp only; omega

/-- The Step 3 bijection `ρ(s) := foataCut(s) ∘ shiftPerm` on `Equiv.Perm (Fin (m + 1))`. -/
noncomputable def rhoBij (m : ℕ) : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1)) :=
  (foataCut (m + 1)).trans
    { toFun := fun τ => (shiftPerm m).trans τ
      invFun := fun ρ => (shiftPerm m).symm.trans ρ
      left_inv := fun τ => by ext x; simp
      right_inv := fun ρ => by ext x; simp }

theorem rhoBij_apply {m : ℕ} (s : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1)) :
    rhoBij m s x = foataCutFun s (shiftPerm m x) := rfl

theorem zero_mem_rtlMinima {m : ℕ} (s : Equiv.Perm (Fin (m + 1))) :
    (0 : Fin (m + 1)) ∈ rtlMinima s := by
  rw [mem_rtlMinima_iff]
  intro j hj
  have hne : s j ≠ 0 := fun h => by
    have := s.injective (h.trans (Equiv.apply_symm_apply s 0).symm)
    exact ne_of_gt hj this
  exact lt_of_le_of_ne (Fin.zero_le _) hne.symm

theorem rhoBij_last {m : ℕ} (s : Equiv.Perm (Fin (m + 1))) :
    rhoBij m s (Fin.last m) = s 0 := by
  rw [rhoBij_apply, foataCutFun_apply]
  have hsh : shiftPerm m (Fin.last m) = 0 := by
    ext; simp [shiftPerm]
  rw [hsh]
  unfold foataPosMap
  have h0 : s (s.symm 0) ∈ rtlMinima s := by
    rw [Equiv.apply_symm_apply]; exact zero_mem_rtlMinima s
  simp only [h0, ↓reduceDIte]
  have hps : pieceStart s (s.symm 0) = 0 := by
    unfold pieceStart
    have hemp : Finset.univ.filter (fun q : Fin (m + 1) => q < s.symm 0 ∧ s q ∈ rtlMinima s) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hlt := (mem_rtlMinima_iff s (s q)).mp hq.2 (s.symm 0) (by simpa using hq.1)
      rw [Equiv.apply_symm_apply] at hlt
      exact not_lt.mpr (Fin.zero_le (s q)) hlt
    have hnot : ¬ (Finset.univ.filter (fun q : Fin (m + 1) => q < s.symm 0 ∧ s q ∈ rtlMinima s)).Nonempty := by
      simp [hemp]
    simp [hnot]
  rw [hps]

theorem rhoBij_symm_apply {m : ℕ} (s : Equiv.Perm (Fin (m + 1))) (y : Fin (m + 1)) :
    (rhoBij m s).symm y = (shiftPerm m).symm (s (foataPosInv s (s.symm y))) := by
  change (shiftPerm m).symm ((foataCut (m + 1) s).symm y) = _
  rw [show (foataCut (m + 1) s).symm y = (foataCutFun s).symm y from rfl, foataCutFun_symm_apply]

theorem shiftPerm_symm_val_of_pos {m : ℕ} {x' : Fin (m + 1)} (hpos : 0 < x'.val) :
    ((shiftPerm m).symm x').val + 1 = x'.val := by
  change (if h : 0 < x'.val then (⟨x'.val - 1, _⟩ : Fin (m + 1)) else Fin.last m).val + 1 = x'.val
  simp only [hpos, ↓reduceDIte]
  omega

theorem shiftPerm_symm_ne_last_of_pos {m : ℕ} {x' : Fin (m + 1)} (hpos : 0 < x'.val) :
    (shiftPerm m).symm x' ≠ Fin.last m := by
  intro heq
  have h1 := shiftPerm_symm_val_of_pos hpos
  have h2 := congrArg Fin.val heq
  simp only [Fin.val_last] at h2
  have := x'.isLt
  omega

/-- Helper: `s (pieceEnd s j) ≤ s j` for every position `j`. -/
private theorem pieceEnd_le_letter_sub {m : ℕ} (s : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    s (pieceEnd s j) ≤ s j := by
  let S := Finset.univ.filter (fun q : Fin (m + 1) => j ≤ q)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_refl j⟩
  obtain ⟨q0, hq0S, hq0_min⟩ := Finset.exists_min_image S s ⟨j, hjS⟩
  have hq0_ge : j ≤ q0 := (Finset.mem_filter.mp hq0S).2
  have hq0_rtl : s q0 ∈ rtlMinima s := by
    rw [mem_rtlMinima_iff, Equiv.symm_apply_apply]
    intro r hr
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_trans hq0_ge (le_of_lt hr)⟩
    have hle := hq0_min r hrS
    have hne : s q0 ≠ s r := fun h => ne_of_lt hr (s.injective h)
    exact lt_of_le_of_ne hle hne
  have hpe_le : pieceEnd s j ≤ q0 := pieceEnd_le s hq0_ge hq0_rtl
  rcases eq_or_lt_of_le hpe_le with heq | hlt
  · rw [heq]; exact hq0_min j hjS
  · have hpe_rtl := pieceEnd_mem_rtlMinima s j
    have h1 := (mem_rtlMinima_iff s (s (pieceEnd s j))).mp hpe_rtl q0 (by simpa using hlt)
    exact le_trans (le_of_lt h1) (hq0_min j hjS)

/-- Step 3 exact set equality (1): `ascentTops s = excValues (rhoBij m s)`. -/
theorem rhoBij_ascentTops {m : ℕ} (s : Equiv.Perm (Fin (m + 1))) :
    ascentTops s = excValues (rhoBij m s) := by
  ext y
  rw [mem_ascentTops_iff]
  change (∃ h : 0 < (s.symm y).val, s ⟨(s.symm y).val - 1, _⟩ < y) ↔
    y ∈ Finset.univ.filter (fun z => (rhoBij m s).symm z < z)
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, rhoBij_symm_apply]
  by_cases hj0 : (s.symm y).val = 0
  · have hy0 : y = s 0 := by
      have : s.symm y = 0 := Fin.ext hj0
      rw [← Equiv.apply_symm_apply s y, this]
    have hlast : (rhoBij m s).symm y = Fin.last m := by
      rw [hy0, ← rhoBij_last s, Equiv.symm_apply_apply]
    rw [← rhoBij_symm_apply, hlast]
    constructor
    · rintro ⟨h0, _⟩; omega
    · intro hlt; exact absurd hlt (not_lt.mpr (Fin.le_last y))
  · have hpos_j : 0 < (s.symm y).val := Nat.pos_of_ne_zero hj0
    let jm1 : Fin (m + 1) := ⟨(s.symm y).val - 1, by have := (s.symm y).isLt; omega⟩
    by_cases hrtl : s jm1 ∈ rtlMinima s
    · have hnot_ex : ¬ ∃ h0 : 0 < (s.symm y).val,
          s ⟨(s.symm y).val - 1, by have := (s.symm y).isLt; omega⟩ ∉ rtlMinima s := by
        rintro ⟨_, hn⟩; exact hn hrtl
      unfold foataPosInv
      simp only [hnot_ex, ↓reduceDIte]
      have hjm1_lt_y : s jm1 < y := by
        have h1 := (mem_rtlMinima_iff s (s jm1)).mp hrtl (s.symm y)
          (by rw [Equiv.symm_apply_apply]; change jm1.val < (s.symm y).val; dsimp [jm1]; omega)
        rwa [Equiv.apply_symm_apply] at h1
      have hpe_gt : s jm1 < s (pieceEnd s (s.symm y)) := by
        have hje : s.symm y ≤ pieceEnd s (s.symm y) := le_pieceEnd s (s.symm y)
        have hjm1_lt_pe : jm1 < pieceEnd s (s.symm y) := by
          change jm1.val < (pieceEnd s (s.symm y)).val
          have : (s.symm y).val ≤ (pieceEnd s (s.symm y)).val := hje
          dsimp [jm1]; omega
        exact (mem_rtlMinima_iff s (s jm1)).mp hrtl (pieceEnd s (s.symm y))
          (by rwa [Equiv.symm_apply_apply])
      have hpe_pos : 0 < (s (pieceEnd s (s.symm y))).val := by
        have : (s jm1).val < (s (pieceEnd s (s.symm y))).val := hpe_gt
        omega
      have hpe_le_y : s (pieceEnd s (s.symm y)) ≤ y := by
        have h1 := pieceEnd_le_letter_sub s (s.symm y)
        rwa [Equiv.apply_symm_apply] at h1
      have hx_lt_y : (shiftPerm m).symm (s (pieceEnd s (s.symm y))) < y := by
        have hv := shiftPerm_symm_val_of_pos hpe_pos
        have hle_v : (s (pieceEnd s (s.symm y))).val ≤ y.val := hpe_le_y
        change ((shiftPerm m).symm (s (pieceEnd s (s.symm y)))).val < y.val
        omega
      exact ⟨fun _ => hx_lt_y, fun _ => ⟨hpos_j, hjm1_lt_y⟩⟩
    · have hex : ∃ h0 : 0 < (s.symm y).val,
          s ⟨(s.symm y).val - 1, by have := (s.symm y).isLt; omega⟩ ∉ rtlMinima s :=
        ⟨hpos_j, hrtl⟩
      unfold foataPosInv
      simp only [hex, ↓reduceDIte]
      have hne0 : s jm1 ≠ 0 := fun h0 => hrtl (h0 ▸ zero_mem_rtlMinima s)
      have hpos_x' : 0 < (s jm1).val := by
        have : (s jm1).val ≠ 0 := fun h => hne0 (Fin.ext h)
        omega
      have hne_y : s jm1 ≠ y := fun h => by
        have h1 := congrArg Fin.val (s.injective (h.trans (Equiv.apply_symm_apply s y).symm))
        dsimp [jm1] at h1; omega
      have hv := shiftPerm_symm_val_of_pos hpos_x'
      have hne_val : (s jm1).val ≠ y.val := fun h => hne_y (Fin.ext h)
      constructor
      · rintro ⟨_, hlt⟩
        have hlt_v : (s jm1).val < y.val := hlt
        change ((shiftPerm m).symm (s jm1)).val < y.val
        omega
      · intro hlt
        have hlt_v : ((shiftPerm m).symm (s jm1)).val < y.val := hlt
        refine ⟨hpos_j, ?_⟩
        change (s jm1).val < y.val
        omega

/-- Step 3 exact set equality (2):
`bigDescentBottoms s = (defValues (rhoBij m s)).erase (rhoBij m s (Fin.last m))`. -/
theorem rhoBij_bigDescentBottoms {m : ℕ} (s : Equiv.Perm (Fin (m + 1))) :
    bigDescentBottoms s = (defValues (rhoBij m s)).erase (rhoBij m s (Fin.last m)) := by
  ext y
  rw [mem_bigDescentBottoms_iff, Finset.mem_erase]
  change (∃ h : 0 < (s.symm y).val, y.val + 2 ≤ (s ⟨(s.symm y).val - 1, _⟩).val) ↔
    y ≠ rhoBij m s (Fin.last m) ∧ y ∈ Finset.univ.filter (fun z => z < (rhoBij m s).symm z)
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, rhoBij_last]
  by_cases hj0 : (s.symm y).val = 0
  · have hy0 : y = s 0 := by
      have : s.symm y = 0 := Fin.ext hj0
      rw [← Equiv.apply_symm_apply s y, this]
    constructor
    · rintro ⟨h0, _⟩; omega
    · rintro ⟨hne, _⟩; exact absurd hy0 hne
  · have hpos_j : 0 < (s.symm y).val := Nat.pos_of_ne_zero hj0
    have hy_ne0 : y ≠ s 0 := fun h => hj0 (by
      have h1 := congrArg s.symm h
      rw [Equiv.symm_apply_apply] at h1
      rw [h1]; rfl)
    rw [rhoBij_symm_apply]
    set jm1 : Fin (m + 1) := ⟨(s.symm y).val - 1, by have := (s.symm y).isLt; omega⟩
    by_cases hrtl : s jm1 ∈ rtlMinima s
    · have hnot_ex : ¬ ∃ h0 : 0 < (s.symm y).val,
          s ⟨(s.symm y).val - 1, by have := (s.symm y).isLt; omega⟩ ∉ rtlMinima s := by
        rintro ⟨_, hn⟩; exact hn hrtl
      unfold foataPosInv
      simp only [hnot_ex, ↓reduceDIte]
      have hjm1_lt_y : s jm1 < y := by
        have h1 := (mem_rtlMinima_iff s (s jm1)).mp hrtl (s.symm y)
          (by rw [Equiv.symm_apply_apply]; change jm1.val < (s.symm y).val; dsimp [jm1]; omega)
        rwa [Equiv.apply_symm_apply] at h1
      have hpe_gt : s jm1 < s (pieceEnd s (s.symm y)) := by
        have hje : s.symm y ≤ pieceEnd s (s.symm y) := le_pieceEnd s (s.symm y)
        have hjm1_lt_pe : jm1 < pieceEnd s (s.symm y) := by
          change jm1.val < (pieceEnd s (s.symm y)).val
          have : (s.symm y).val ≤ (pieceEnd s (s.symm y)).val := hje
          dsimp [jm1]; omega
        exact (mem_rtlMinima_iff s (s jm1)).mp hrtl (pieceEnd s (s.symm y))
          (by rwa [Equiv.symm_apply_apply])
      have hpe_pos : 0 < (s (pieceEnd s (s.symm y))).val := by
        have : (s jm1).val < (s (pieceEnd s (s.symm y))).val := hpe_gt
        omega
      have hpe_le_y : s (pieceEnd s (s.symm y)) ≤ y := by
        have h1 := pieceEnd_le_letter_sub s (s.symm y)
        rwa [Equiv.apply_symm_apply] at h1
      have hx_lt_y : (shiftPerm m).symm (s (pieceEnd s (s.symm y))) < y := by
        have hv := shiftPerm_symm_val_of_pos hpe_pos
        have hle_v : (s (pieceEnd s (s.symm y))).val ≤ y.val := hpe_le_y
        change ((shiftPerm m).symm (s (pieceEnd s (s.symm y)))).val < y.val
        omega
      constructor
      · rintro ⟨_, hge⟩
        have hlt_v : (s jm1).val < y.val := hjm1_lt_y
        change y.val + 2 ≤ (s jm1).val at hge
        omega
      · rintro ⟨_, hlt⟩
        exact absurd (lt_trans hlt hx_lt_y) (lt_irrefl _)
    · have hex : ∃ h0 : 0 < (s.symm y).val,
          s ⟨(s.symm y).val - 1, by have := (s.symm y).isLt; omega⟩ ∉ rtlMinima s :=
        ⟨hpos_j, hrtl⟩
      unfold foataPosInv
      simp only [hex, ↓reduceDIte]
      have hne0 : s jm1 ≠ 0 := fun h0 => hrtl (h0 ▸ zero_mem_rtlMinima s)
      have hpos_x' : 0 < (s jm1).val := by
        have : (s jm1).val ≠ 0 := fun h => hne0 (Fin.ext h)
        omega
      have hv := shiftPerm_symm_val_of_pos hpos_x'
      constructor
      · rintro ⟨_, hge⟩
        refine ⟨hy_ne0, ?_⟩
        change y.val + 2 ≤ (s jm1).val at hge
        change y.val < ((shiftPerm m).symm (s jm1)).val
        omega
      · rintro ⟨_, hlt⟩
        have hlt_v : y.val < ((shiftPerm m).symm (s jm1)).val := hlt
        exact ⟨hpos_j, by change y.val + 2 ≤ (s jm1).val; omega⟩

/-- Reusable equivalence: permutations `ρ` of `Fin n` with `excValues ρ = C` and `defValues ρ = R`
(for disjoint `C, R`) are equinumerous with `derCount C R` (via restriction to `LabelSub C R` and
the generalized `(R1)` derangement theorem `ew_derangement_count_eq_perm`). -/
theorem card_perm_exc_def_eq_derCount {n : ℕ} {C R : Finset (Fin n)} (hdisj : Disjoint C R) :
    Fintype.card { ρ : Equiv.Perm (Fin n) // excValues ρ = C ∧ defValues ρ = R } =
      derCount C R := by
  classical
  have hder : derCount C R =
      Fintype.card { τ : Equiv.Perm (LabelSub C R) // defValuesOn τ = rowSub C R ∧ fixedPointsOn τ = ∅ } := by
    unfold derCount
    convert ew_derangement_count_eq_perm (rowSub C R)
  rw [hder]
  refine Fintype.card_congr
    { toFun := fun ⟨ρ, hE, hD⟩ =>
        have hfix : ∀ x : Fin n, x ∉ C ∪ R → ρ x = x := fun x hx => by
          rw [Finset.mem_union, not_or] at hx
          have h1 : ¬ (ρ.symm x < x) := by
            intro hlt
            have hm : x ∈ excValues ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
            rw [hE] at hm; exact hx.1 hm
          have h2 : ¬ (x < ρ.symm x) := by
            intro hlt
            have hm : x ∈ defValues ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
            rw [hD] at hm; exact hx.2 hm
          have hsym : ρ.symm x = x := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          exact ((Equiv.symm_apply_eq ρ).mp hsym).symm
        have hpres : ∀ x : Fin n, x ∈ C ∪ R → ρ x ∈ C ∪ R := fun x hx => by
          by_contra hnot
          have := hfix (ρ x) hnot
          have hfx := ρ.injective this
          rw [hfx] at hnot
          exact hnot hx
        have hpres_inv : ∀ x : Fin n, x ∈ C ∪ R → ρ.symm x ∈ C ∪ R := fun x hx => by
          by_contra hnot
          have := hfix (ρ.symm x) hnot
          rw [Equiv.apply_symm_apply] at this
          rw [← this] at hnot
          exact hnot hx
        let τ : Equiv.Perm (LabelSub C R) :=
          { toFun := fun x => ⟨ρ x.val, hpres x.val x.property⟩
            invFun := fun y => ⟨ρ.symm y.val, hpres_inv y.val y.property⟩
            left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply ρ x.val)
            right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply ρ y.val) }
        ⟨τ, by
          ext y
          simp only [defValuesOn, Finset.mem_filter, Finset.mem_univ, true_and, mem_rowSub_iff]
          have hm : y.val ∈ defValues ρ ↔ y.val ∈ R := by rw [hD]
          change y.val < ρ.symm y.val ↔ y.val ∈ R
          simpa [defValues, defValuesOn] using hm,
        by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [mem_fixedPointsOn_iff] at hy
          have hyeq : ρ y.val = y.val := congrArg Subtype.val hy
          have hsym : ρ.symm y.val = y.val := (Equiv.symm_apply_eq ρ).mpr hyeq.symm
          rcases Finset.mem_union.mp y.property with hC | hR
          · have hyE : y.val ∈ excValues ρ := by rw [hE]; exact hC
            have hlt : ρ.symm y.val < y.val := (Finset.mem_filter.mp hyE).2
            rw [hsym] at hlt; exact lt_irrefl _ hlt
          · have hyD : y.val ∈ defValues ρ := by rw [hD]; exact hR
            have hlt : y.val < ρ.symm y.val := (Finset.mem_filter.mp hyD).2
            rw [hsym] at hlt; exact lt_irrefl _ hlt⟩
      invFun := fun ⟨τ, hD, hF⟩ =>
        let ρ : Equiv.Perm (Fin n) :=
          { toFun := fun x => if h : x ∈ C ∪ R then (τ ⟨x, h⟩).val else x
            invFun := fun y => if h : y ∈ C ∪ R then (τ.symm ⟨y, h⟩).val else y
            left_inv := fun x => by
              dsimp only
              by_cases h : x ∈ C ∪ R
              · simp only [h, ↓reduceDIte, (τ ⟨x, h⟩).property]
                exact congrArg Subtype.val (Equiv.symm_apply_apply τ ⟨x, h⟩)
              · simp only [h, ↓reduceDIte]
            right_inv := fun y => by
              dsimp only
              by_cases h : y ∈ C ∪ R
              · simp only [h, ↓reduceDIte, (τ.symm ⟨y, h⟩).property]
                exact congrArg Subtype.val (Equiv.apply_symm_apply τ ⟨y, h⟩)
              · simp only [h, ↓reduceDIte] }
        ⟨ρ, by
          ext y
          change y ∈ Finset.univ.filter (fun z => ρ.symm z < z) ↔ y ∈ C
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          by_cases hy : y ∈ C ∪ R
          · have hsym : ρ.symm y = (τ.symm ⟨y, hy⟩).val := by
              dsimp only [ρ, Equiv.coe_fn_symm_mk]; simp only [hy, ↓reduceDIte]
            rw [hsym]
            have hne : τ.symm ⟨y, hy⟩ ≠ ⟨y, hy⟩ := fun h => by
              have hfix : ⟨y, hy⟩ ∈ fixedPointsOn τ := by
                rw [mem_fixedPointsOn_iff]
                exact ((Equiv.symm_apply_eq τ).mp h).symm
              rw [hF] at hfix; exact Finset.notMem_empty _ hfix
            have hD' : (⟨y, hy⟩ : LabelSub C R) < τ.symm ⟨y, hy⟩ ↔ y ∈ R := by
              have hm : (⟨y, hy⟩ : LabelSub C R) ∈ defValuesOn τ ↔ (⟨y, hy⟩ : LabelSub C R) ∈ rowSub C R := by
                rw [hD]
              simpa [defValuesOn, mem_rowSub_iff] using hm
            constructor
            · intro hlt
              have hnotR : y ∉ R := fun hR => lt_irrefl _ (lt_trans hlt (hD'.mpr hR))
              exact (Finset.mem_union.mp hy).resolve_right hnotR
            · intro hC
              have hnotR : y ∉ R := Finset.disjoint_left.mp hdisj hC
              have hle : τ.symm ⟨y, hy⟩ ≤ ⟨y, hy⟩ := not_lt.mp (fun h => hnotR (hD'.mp h))
              exact show (τ.symm ⟨y, hy⟩ : LabelSub C R) < ⟨y, hy⟩ from lt_of_le_of_ne hle hne
          · have hsym : ρ.symm y = y := by
              dsimp only [ρ, Equiv.coe_fn_symm_mk]; simp only [hy, ↓reduceDIte]
            rw [hsym]
            exact ⟨fun h => absurd h (lt_irrefl _), fun hC => absurd (Finset.mem_union_left R hC) hy⟩,
        by
          ext y
          change y ∈ Finset.univ.filter (fun z => z < ρ.symm z) ↔ y ∈ R
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          by_cases hy : y ∈ C ∪ R
          · have hsym : ρ.symm y = (τ.symm ⟨y, hy⟩).val := by
              dsimp only [ρ, Equiv.coe_fn_symm_mk]; simp only [hy, ↓reduceDIte]
            rw [hsym]
            have hm : (⟨y, hy⟩ : LabelSub C R) ∈ defValuesOn τ ↔ (⟨y, hy⟩ : LabelSub C R) ∈ rowSub C R := by
              rw [hD]
            change (⟨y, hy⟩ : LabelSub C R) < τ.symm ⟨y, hy⟩ ↔ y ∈ R
            simpa [defValuesOn, mem_rowSub_iff] using hm
          · have hsym : ρ.symm y = y := by
              dsimp only [ρ, Equiv.coe_fn_symm_mk]; simp only [hy, ↓reduceDIte]
            rw [hsym]
            exact ⟨fun h => absurd h (lt_irrefl _), fun hR => absurd (Finset.mem_union_right C hR) hy⟩⟩
      left_inv := fun ⟨ρ, hE, hD⟩ => by
        apply Subtype.ext
        ext x
        dsimp only [Equiv.coe_fn_mk]
        by_cases hx : x ∈ C ∪ R
        · simp only [hx, ↓reduceDIte]
        · simp only [hx, ↓reduceDIte]
          rw [Finset.mem_union, not_or] at hx
          have h1 : ¬ (ρ.symm x < x) := fun hlt => by
            have hm : x ∈ excValues ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
            rw [hE] at hm; exact hx.1 hm
          have h2 : ¬ (x < ρ.symm x) := fun hlt => by
            have hm : x ∈ defValues ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
            rw [hD] at hm; exact hx.2 hm
          have hsym : ρ.symm x = x := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          exact congrArg Fin.val ((Equiv.symm_apply_eq ρ).mp hsym)
      right_inv := fun ⟨τ, _, _⟩ => by
        apply Subtype.ext
        ext x
        dsimp only [Equiv.coe_fn_mk]
        simp only [x.property, ↓reduceDIte] }

/-- **Step 3, Case 1 (`Fin.last m ∈ B`):** `P(A, B) = 0`. -/
theorem perm_count_last_mem_B {m : ℕ} {A B : Finset (Fin (m + 1))} (hlast : Fin.last m ∈ B) :
    Fintype.card { s : Equiv.Perm (Fin (m + 1)) // ascentTops s = A ∧ bigDescentBottoms s = B } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨s, _, hB⟩ => ?_⟩
  rw [← hB, mem_bigDescentBottoms_iff] at hlast
  obtain ⟨hpos, hge⟩ := hlast
  have hlt := (s ⟨(s.symm (Fin.last m)).val - 1, by have := (s.symm (Fin.last m)).isLt; omega⟩).isLt
  simp only [Fin.val_last] at hge
  omega

/-- **Step 3, Case 2 (`Fin.last m ∉ A ∪ B`):** `P(A, B) = derCount A B`. -/
theorem perm_count_last_mem_D {m : ℕ} {A B : Finset (Fin (m + 1))} (hdisj : Disjoint A B)
    (hlastA : Fin.last m ∉ A) :
    Fintype.card { s : Equiv.Perm (Fin (m + 1)) // ascentTops s = A ∧ bigDescentBottoms s = B } =
      derCount A B := by
  rw [← card_perm_exc_def_eq_derCount hdisj]
  have hrho_last_fix : ∀ ρ : Equiv.Perm (Fin (m + 1)), excValues ρ = A →
      ρ (Fin.last m) = Fin.last m := fun ρ hE => by
    have hnot : Fin.last m ∉ excValues ρ := hE.symm ▸ hlastA
    have hnotlt : ¬ (ρ.symm (Fin.last m) < Fin.last m) := fun hlt =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hsym : ρ.symm (Fin.last m) = Fin.last m :=
      le_antisymm (Fin.le_last _) (not_lt.mp hnotlt)
    exact ((Equiv.symm_apply_eq ρ).mp hsym).symm
  have herase_last : ∀ ρ : Equiv.Perm (Fin (m + 1)),
      (defValues ρ).erase (Fin.last m) = defValues ρ := fun ρ => by
    apply Finset.erase_eq_of_notMem
    intro hm
    have hlt : Fin.last m < ρ.symm (Fin.last m) := (Finset.mem_filter.mp hm).2
    exact not_lt.mpr (Fin.le_last _) hlt
  refine Fintype.card_congr
    { toFun := fun ⟨s, hA, hB⟩ =>
        ⟨rhoBij m s, by
          have h1 : excValues (rhoBij m s) = A := by rw [← rhoBij_ascentTops s]; exact hA
          have hfix := hrho_last_fix (rhoBij m s) h1
          have h2 : (defValues (rhoBij m s)).erase (rhoBij m s (Fin.last m)) = B := by
            rw [← rhoBij_bigDescentBottoms s]; exact hB
          rw [hfix, herase_last] at h2
          exact ⟨h1, h2⟩⟩
      invFun := fun ⟨ρ, hE, hD⟩ =>
        ⟨(rhoBij m).symm ρ, by
          have hfix := hrho_last_fix ρ hE
          have h1 : ascentTops ((rhoBij m).symm ρ) = A := by
            rw [rhoBij_ascentTops, Equiv.apply_symm_apply]; exact hE
          have h2 : bigDescentBottoms ((rhoBij m).symm ρ) = B := by
            rw [rhoBij_bigDescentBottoms, Equiv.apply_symm_apply, hfix, herase_last]; exact hD
          exact ⟨h1, h2⟩⟩
      left_inv := fun ⟨s, _, _⟩ => Subtype.ext ((rhoBij m).symm_apply_apply s)
      right_inv := fun ⟨ρ, _, _⟩ => Subtype.ext ((rhoBij m).apply_symm_apply ρ) }

/-- Splice `Fin.last m` out of its cycle in `ρ`: fixes `Fin.last m` and maps `ρ⁻¹(last) ↦ ρ(last)`. -/
private def spliceOut {m : ℕ} (ρ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 1)) :=
  (Equiv.swap (ρ.symm (Fin.last m)) (Fin.last m)).trans ρ

/-- Inverse of `spliceOut`: splice `Fin.last m` immediately before `d` in `ρ'`. -/
private def spliceIn {m : ℕ} (d : Fin (m + 1)) (ρ' : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (m + 1)) :=
  (Equiv.swap (ρ'.symm d) (Fin.last m)).trans ρ'

private theorem spliceOut_symm_apply {m : ℕ} (ρ : Equiv.Perm (Fin (m + 1))) (y : Fin (m + 1)) :
    (spliceOut ρ).symm y =
      if y = Fin.last m then Fin.last m
      else if y = ρ (Fin.last m) then ρ.symm (Fin.last m)
      else ρ.symm y := by
  have hsym : (spliceOut ρ).symm y = Equiv.swap (ρ.symm (Fin.last m)) (Fin.last m) (ρ.symm y) := rfl
  rw [hsym]
  by_cases hyl : y = Fin.last m
  · subst y; simp [Equiv.swap_apply_left]
  · by_cases hyd : y = ρ (Fin.last m)
    · simp only [hyl, ↓reduceIte]
      simp only [hyd, ↓reduceIte]
      rw [Equiv.symm_apply_apply, Equiv.swap_apply_right]
    · simp only [hyl, hyd, ↓reduceIte]
      have h1 : ρ.symm y ≠ ρ.symm (Fin.last m) := fun h => hyl (ρ.symm.injective h)
      have h2 : ρ.symm y ≠ Fin.last m := fun h => hyd (by rw [← h, Equiv.apply_symm_apply])
      exact Equiv.swap_apply_of_ne_of_ne h1 h2

private theorem spliceIn_symm_apply {m : ℕ} (d : Fin (m + 1)) (ρ' : Equiv.Perm (Fin (m + 1)))
    (hfix : ρ' (Fin.last m) = Fin.last m) (y : Fin (m + 1)) :
    (spliceIn d ρ').symm y =
      if y = Fin.last m then ρ'.symm d
      else if y = d then Fin.last m
      else ρ'.symm y := by
  have hsym : (spliceIn d ρ').symm y = Equiv.swap (ρ'.symm d) (Fin.last m) (ρ'.symm y) := rfl
  rw [hsym]
  have hfix_s : ρ'.symm (Fin.last m) = Fin.last m := (Equiv.symm_apply_eq ρ').mpr hfix.symm
  by_cases hyl : y = Fin.last m
  · subst y; simp only [↓reduceIte, hfix_s, Equiv.swap_apply_right]
  · by_cases hyd : y = d
    · subst y; simp only [hyl, ↓reduceIte, Equiv.swap_apply_left]
    · simp only [hyl, hyd, ↓reduceIte]
      have h1 : ρ'.symm y ≠ ρ'.symm d := fun h => hyd (ρ'.symm.injective h)
      have h2 : ρ'.symm y ≠ Fin.last m := fun h => hyl (by rw [← hfix, ← h, Equiv.apply_symm_apply])
      exact Equiv.swap_apply_of_ne_of_ne h1 h2

private theorem spliceIn_last {m : ℕ} (d : Fin (m + 1)) (ρ' : Equiv.Perm (Fin (m + 1))) :
    spliceIn d ρ' (Fin.last m) = d := by
  dsimp only [spliceIn, Equiv.trans_apply]
  rw [Equiv.swap_apply_right, Equiv.apply_symm_apply]

private theorem spliceIn_spliceOut {m : ℕ} (ρ : Equiv.Perm (Fin (m + 1))) :
    spliceIn (ρ (Fin.last m)) (spliceOut ρ) = ρ := by
  have hsym : (spliceOut ρ).symm (ρ (Fin.last m)) = ρ.symm (Fin.last m) := by
    change Equiv.swap (ρ.symm (Fin.last m)) (Fin.last m) (ρ.symm (ρ (Fin.last m))) = _
    rw [Equiv.symm_apply_apply, Equiv.swap_apply_right]
  conv_lhs => unfold spliceIn; rw [hsym]; unfold spliceOut
  ext x; simp

private theorem spliceOut_spliceIn {m : ℕ} (d : Fin (m + 1)) (ρ' : Equiv.Perm (Fin (m + 1)))
    (hfix : ρ' (Fin.last m) = Fin.last m) :
    spliceOut (spliceIn d ρ') = ρ' := by
  have hsym : (spliceIn d ρ').symm (Fin.last m) = ρ'.symm d := by
    rw [spliceIn_symm_apply d ρ' hfix (Fin.last m)]; simp
  conv_lhs => unfold spliceOut; rw [hsym]; unfold spliceIn
  ext x; simp

/-- **Step 3, Case 3 (`Fin.last m ∈ A`):** deleting `Fin.last m` from its cycle in `ρ` gives
`P(A, B) = ∑ d ∈ (A ∪ B)ᶜ, (derCount (insert d A') B + derCount A' (insert d B) + derCount A' B)`
where `A' = A.erase (Fin.last m)`. -/
theorem perm_count_last_mem_A {m : ℕ} {A B : Finset (Fin (m + 1))} (hdisj : Disjoint A B)
    (hlast : Fin.last m ∈ A) :
    Fintype.card { s : Equiv.Perm (Fin (m + 1)) // ascentTops s = A ∧ bigDescentBottoms s = B } =
      ∑ d ∈ (A ∪ B)ᶜ,
        (derCount (insert d (A.erase (Fin.last m))) B +
         derCount (A.erase (Fin.last m)) (insert d B) +
         derCount (A.erase (Fin.last m)) B) := by
  classical
  let A' := A.erase (Fin.last m)
  let D := (A ∪ B)ᶜ
  have h1 : Fintype.card { s : Equiv.Perm (Fin (m + 1)) // ascentTops s = A ∧ bigDescentBottoms s = B } =
      Fintype.card { ρ : Equiv.Perm (Fin (m + 1)) //
        excValues ρ = A ∧ (defValues ρ).erase (ρ (Fin.last m)) = B } :=
    Fintype.card_congr
      { toFun := fun ⟨s, hA, hB⟩ =>
          ⟨rhoBij m s, (rhoBij_ascentTops s).symm.trans hA,
            (rhoBij_bigDescentBottoms s).symm.trans hB⟩
        invFun := fun ⟨ρ, hE, hD⟩ =>
          ⟨(rhoBij m).symm ρ, by rw [rhoBij_ascentTops, Equiv.apply_symm_apply]; exact hE,
            by rw [rhoBij_bigDescentBottoms, Equiv.apply_symm_apply]; exact hD⟩
        left_inv := fun ⟨s, _, _⟩ => Subtype.ext ((rhoBij m).symm_apply_apply s)
        right_inv := fun ⟨ρ, _, _⟩ => Subtype.ext ((rhoBij m).apply_symm_apply ρ) }
  rw [h1]
  let P1 (d : Fin (m + 1)) := { ρ' : Equiv.Perm (Fin (m + 1)) // excValues ρ' = insert d A' ∧ defValues ρ' = B }
  let P2 (d : Fin (m + 1)) := { ρ' : Equiv.Perm (Fin (m + 1)) // excValues ρ' = A' ∧ defValues ρ' = insert d B }
  let P3 := { ρ' : Equiv.Perm (Fin (m + 1)) // excValues ρ' = A' ∧ defValues ρ' = B }
  have hrhs : ∑ d ∈ D, (derCount (insert d A') B + derCount A' (insert d B) + derCount A' B) =
      Fintype.card (Σ d : { d : Fin (m + 1) // d ∈ D }, (P1 d.val ⊕ P2 d.val) ⊕ P3) := by
    rw [Fintype.card_sigma, Finset.univ_eq_attach,
      ← Finset.sum_attach (s := D) (f := fun d => derCount (insert d A') B + derCount A' (insert d B) + derCount A' B)]
    apply Finset.sum_congr rfl
    intro ⟨d, hdD⟩ _
    have hdNotA : d ∉ A := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_left B h)
    have hdNotB : d ∉ B := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_right A h)
    have hdNotA' : d ∉ A' := fun h => hdNotA (Finset.mem_of_mem_erase h)
    have hdisj0 : Disjoint A' B := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj
    have hdisj1 : Disjoint (insert d A') B := Finset.disjoint_insert_left.mpr ⟨hdNotB, hdisj0⟩
    have hdisj2 : Disjoint A' (insert d B) := Finset.disjoint_insert_right.mpr ⟨hdNotA', hdisj0⟩
    rw [Fintype.card_sum, Fintype.card_sum,
      ← card_perm_exc_def_eq_derCount hdisj1,
      ← card_perm_exc_def_eq_derCount hdisj2,
      ← card_perm_exc_def_eq_derCount hdisj0]
  rw [hrhs]
  have hfix_of_exc_A' : ∀ (ρ' : Equiv.Perm (Fin (m + 1))) (C' : Finset (Fin (m + 1))),
      excValues ρ' = C' → Fin.last m ∉ C' → ρ' (Fin.last m) = Fin.last m := fun ρ' C' hE hnot => by
    have h1 : Fin.last m ∉ excValues ρ' := hE.symm ▸ hnot
    have h2 : ¬ (ρ'.symm (Fin.last m) < Fin.last m) := fun hlt =>
      h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    exact ((Equiv.symm_apply_eq ρ').mp (le_antisymm (Fin.le_last _) (not_lt.mp h2))).symm
  have hrebuild_ok : ∀ (d : Fin (m + 1)) (hdD : d ∈ D) (ρ' : Equiv.Perm (Fin (m + 1)))
      (hfix : ρ' (Fin.last m) = Fin.last m)
      (hE' : ∀ y, y ≠ d → y ≠ Fin.last m → (y ∈ excValues ρ' ↔ y ∈ A'))
      (hD' : ∀ y, y ≠ d → y ≠ Fin.last m → (y ∈ defValues ρ' ↔ y ∈ B)),
      excValues (spliceIn d ρ') = A ∧
        (defValues (spliceIn d ρ')).erase ((spliceIn d ρ') (Fin.last m)) = B := by
    intro d hdD ρ' hfix hE' hD'
    have hdNotA : d ∉ A := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_left B h)
    have hdNotB : d ∉ B := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_right A h)
    have hd_ne : d ≠ Fin.last m := fun h => hdNotA (h ▸ hlast)
    have hsym_d_lt : ρ'.symm d < Fin.last m := by
      have hne : ρ'.symm d ≠ Fin.last m := fun h => hd_ne (by
        have := congrArg ρ' h; rwa [Equiv.apply_symm_apply, hfix] at this)
      exact lt_of_le_of_ne (Fin.le_last _) hne
    constructor
    · ext y
      change y ∈ Finset.univ.filter (fun z => (spliceIn d ρ').symm z < z) ↔ y ∈ A
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, spliceIn_symm_apply d ρ' hfix y]
      by_cases hyl : y = Fin.last m
      · subst y; simp [hlast, hsym_d_lt]
      · by_cases hyd : y = d
        · subst y; simp [hyl, hdNotA, not_lt.mpr (Fin.le_last d)]
        · simp only [hyl, hyd, ↓reduceIte]
          have h1 := hE' y hyd hyl
          simp only [excValues, excValuesOn, Finset.mem_filter, Finset.mem_univ, true_and, A',
            Finset.mem_erase, hyl, ne_eq, not_false_eq_true] at h1
          exact h1
    · rw [spliceIn_last]
      ext y
      rw [Finset.mem_erase]
      change y ≠ d ∧ y ∈ Finset.univ.filter (fun z => z < (spliceIn d ρ').symm z) ↔ y ∈ B
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, spliceIn_symm_apply d ρ' hfix y]
      by_cases hyd : y = d
      · subst y; simp [hdNotB]
      · by_cases hyl : y = Fin.last m
        · subst y
          have hnotB : Fin.last m ∉ B := Finset.disjoint_left.mp hdisj hlast
          simp [hyd, hnotB, not_lt.mpr (Fin.le_last _)]
        · simp only [hyd, hyl, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
          have h1 := hD' y hyd hyl
          simpa [defValues, defValuesOn] using h1
  let toF : { ρ : Equiv.Perm (Fin (m + 1)) //
        excValues ρ = A ∧ (defValues ρ).erase (ρ (Fin.last m)) = B } →
      (Σ d : { d : Fin (m + 1) // d ∈ D }, (P1 d.val ⊕ P2 d.val) ⊕ P3) := fun ⟨ρ, hE, hD⟩ =>
    let d := ρ (Fin.last m)
    let u := ρ.symm (Fin.last m)
    let ρ' := spliceOut ρ
    have hd_ne : d ≠ Fin.last m := fun h => by
      have hlt : u < Fin.last m := by
        have hm : Fin.last m ∈ excValues ρ := hE.symm ▸ hlast
        exact (Finset.mem_filter.mp hm).2
      have hu : u = Fin.last m := (Equiv.symm_apply_eq ρ).mpr h.symm
      rw [hu] at hlt; exact lt_irrefl _ hlt
    have hdD : d ∈ D := by
      rw [Finset.mem_compl, Finset.mem_union, not_or]
      refine ⟨fun hdA => ?_, fun hdB => ?_⟩
      · rw [← hE] at hdA
        have hlt : ρ.symm d < d := (Finset.mem_filter.mp hdA).2
        have hsd : ρ.symm d = Fin.last m := Equiv.symm_apply_apply ρ _
        rw [hsd] at hlt; exact not_lt.mpr (Fin.le_last d) hlt
      · rw [← hD] at hdB
        exact (Finset.mem_erase.mp hdB).1 rfl
    have hE_other : ∀ y, y ≠ d → y ≠ Fin.last m → (y ∈ excValues ρ' ↔ y ∈ A') := fun y hyd hyl => by
      change y ∈ Finset.univ.filter (fun z => (spliceOut ρ).symm z < z) ↔ y ∈ A.erase (Fin.last m)
      rw [Finset.mem_filter, Finset.mem_erase, spliceOut_symm_apply]
      have hyd' : y ≠ ρ (Fin.last m) := hyd
      simp only [Finset.mem_univ, true_and, hyl, hyd', ↓reduceIte, ne_eq, not_false_eq_true]
      have hm : y ∈ excValues ρ ↔ y ∈ A := by rw [hE]
      simpa [excValues, excValuesOn] using hm
    have hD_other : ∀ y, y ≠ d → y ≠ Fin.last m → (y ∈ defValues ρ' ↔ y ∈ B) := fun y hyd hyl => by
      change y ∈ Finset.univ.filter (fun z => z < (spliceOut ρ).symm z) ↔ y ∈ B
      rw [Finset.mem_filter, spliceOut_symm_apply]
      have hyd' : y ≠ ρ (Fin.last m) := hyd
      simp only [Finset.mem_univ, true_and, hyl, hyd', ↓reduceIte]
      have hm : y ∈ (defValues ρ).erase d ↔ y ∈ B := by rw [hD]
      simpa [defValues, defValuesOn, hyd] using hm
    have hlast_notE : Fin.last m ∉ excValues ρ' := by
      intro hm
      have hlt : (spliceOut ρ).symm (Fin.last m) < Fin.last m := (Finset.mem_filter.mp hm).2
      rw [spliceOut_symm_apply] at hlt
      simp at hlt
    have hlast_notD : Fin.last m ∉ defValues ρ' := by
      intro hm
      have hlt : Fin.last m < (spliceOut ρ).symm (Fin.last m) := (Finset.mem_filter.mp hm).2
      exact not_lt.mpr (Fin.le_last _) hlt
    have hlast_notB : Fin.last m ∉ B := Finset.disjoint_left.mp hdisj hlast
    have hd_sym : ρ'.symm d = u := by
      change (spliceOut ρ).symm (ρ (Fin.last m)) = ρ.symm (Fin.last m)
      rw [spliceOut_symm_apply]
      have hd_ne' : ρ (Fin.last m) ≠ Fin.last m := hd_ne
      simp only [hd_ne', ↓reduceIte]
    if h1 : u < d then
      ⟨⟨d, hdD⟩, Sum.inl (Sum.inl ⟨ρ', by
        ext y
        by_cases hyl : y = Fin.last m
        · subst y; simp [hlast_notE, A', hd_ne.symm]
        · by_cases hyd : y = d
          · subst y; simp [excValues, excValuesOn, hd_sym, h1]
          · simp [hyd, hE_other y hyd hyl],
      by
        ext y
        by_cases hyl : y = Fin.last m
        · subst y; simp [hlast_notD, hlast_notB]
        · by_cases hyd : y = d
          · subst y
            have hdNotB : d ∉ B := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_right A h)
            simp [defValues, defValuesOn, hd_sym, not_lt.mpr (le_of_lt h1), hdNotB]
          · exact hD_other y hyd hyl⟩)⟩
    else if h2 : d < u then
      ⟨⟨d, hdD⟩, Sum.inl (Sum.inr ⟨ρ', by
        ext y
        by_cases hyl : y = Fin.last m
        · subst y; simp [hlast_notE, A']
        · by_cases hyd : y = d
          · subst y
            have hdNotA' : d ∉ A' := fun h => (Finset.mem_compl.mp hdD)
              (Finset.mem_union_left B (Finset.mem_of_mem_erase h))
            simp [excValues, excValuesOn, hd_sym, not_lt.mpr (le_of_lt h2), hdNotA']
          · exact hE_other y hyd hyl,
      by
        ext y
        by_cases hyl : y = Fin.last m
        · subst y; simp [hlast_notD, hlast_notB, hd_ne.symm]
        · by_cases hyd : y = d
          · subst y; simp [defValues, defValuesOn, hd_sym, h2]
          · simp [hyd, hD_other y hyd hyl]⟩)⟩
    else
      have hud : u = d := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      ⟨⟨d, hdD⟩, Sum.inr ⟨ρ', by
        ext y
        by_cases hyl : y = Fin.last m
        · subst y; simp [hlast_notE, A']
        · by_cases hyd : y = d
          · subst y
            have hdNotA' : d ∉ A' := fun h => (Finset.mem_compl.mp hdD)
              (Finset.mem_union_left B (Finset.mem_of_mem_erase h))
            simp [excValues, excValuesOn, hd_sym, hud, hdNotA']
          · exact hE_other y hyd hyl,
      by
        ext y
        by_cases hyl : y = Fin.last m
        · subst y; simp [hlast_notD, hlast_notB]
        · by_cases hyd : y = d
          · subst y
            have hdNotB : d ∉ B := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_right A h)
            simp [defValues, defValuesOn, hd_sym, hud, hdNotB]
          · exact hD_other y hyd hyl⟩⟩
  let invF : (Σ d : { d : Fin (m + 1) // d ∈ D }, (P1 d.val ⊕ P2 d.val) ⊕ P3) →
      { ρ : Equiv.Perm (Fin (m + 1)) //
        excValues ρ = A ∧ (defValues ρ).erase (ρ (Fin.last m)) = B } := fun ⟨⟨d, hdD⟩, s⟩ =>
    have hdNotA : d ∉ A := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_left B h)
    have hd_ne : d ≠ Fin.last m := fun h => hdNotA (h ▸ hlast)
    match s with
    | Sum.inl (Sum.inl ⟨ρ', hE', hD'⟩) =>
      have hfix := hfix_of_exc_A' ρ' (insert d A') hE' (by simp [A', hd_ne.symm])
      ⟨spliceIn d ρ', hrebuild_ok d hdD ρ' hfix
        (fun y hyd _ => by rw [hE', Finset.mem_insert]; simp [hyd])
        (fun y _ _ => by rw [hD'])⟩
    | Sum.inl (Sum.inr ⟨ρ', hE', hD'⟩) =>
      have hfix := hfix_of_exc_A' ρ' A' hE' (by simp [A'])
      ⟨spliceIn d ρ', hrebuild_ok d hdD ρ' hfix
        (fun y _ _ => by rw [hE'])
        (fun y hyd _ => by rw [hD', Finset.mem_insert]; simp [hyd])⟩
    | Sum.inr ⟨ρ', hE', hD'⟩ =>
      have hfix := hfix_of_exc_A' ρ' A' hE' (by simp [A'])
      ⟨spliceIn d ρ', hrebuild_ok d hdD ρ' hfix
        (fun y _ _ => by rw [hE'])
        (fun y _ _ => by rw [hD'])⟩
  have hleft : Function.LeftInverse invF toF := fun ⟨ρ, hE, hD⟩ => by
    apply Subtype.ext
    dsimp only [toF]
    split_ifs <;> exact spliceIn_spliceOut ρ
  have hright : Function.RightInverse invF toF := by
    rintro ⟨⟨d, hdD⟩, s⟩
    have hdNotA : d ∉ A := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_left B h)
    have hdNotB : d ∉ B := fun h => (Finset.mem_compl.mp hdD) (Finset.mem_union_right A h)
    have hdNotA' : d ∉ A' := fun h => hdNotA (Finset.mem_of_mem_erase h)
    have hd_ne : d ≠ Fin.last m := fun h => hdNotA (h ▸ hlast)
    rcases s with (⟨ρ', hE', hD'⟩ | ⟨ρ', hE', hD'⟩) | ⟨ρ', hE', hD'⟩
    · have hfix := hfix_of_exc_A' ρ' (insert d A') hE' (by simp [A', hd_ne.symm])
      have hm : d ∈ excValues ρ' := by rw [hE']; exact Finset.mem_insert_self d A'
      have hlt : ρ'.symm d < d := (Finset.mem_filter.mp hm).2
      have hcond : (spliceIn d ρ').symm (Fin.last m) < spliceIn d ρ' (Fin.last m) := by
        rw [spliceIn_symm_apply d ρ' hfix (Fin.last m), spliceIn_last]; simpa using hlt
      have hd_in : spliceIn d ρ' (Fin.last m) ∈ D := by rw [spliceIn_last]; exact hdD
      have hE_sp : excValues (spliceOut (spliceIn d ρ')) = insert (spliceIn d ρ' (Fin.last m)) A' := by
        rw [spliceOut_spliceIn d ρ' hfix, spliceIn_last]; exact hE'
      have hD_sp : defValues (spliceOut (spliceIn d ρ')) = B := by
        rw [spliceOut_spliceIn d ρ' hfix]; exact hD'
      have hto_eq : toF (invF ⟨⟨d, hdD⟩, Sum.inl (Sum.inl ⟨ρ', hE', hD'⟩)⟩) =
          ⟨⟨spliceIn d ρ' (Fin.last m), hd_in⟩,
            Sum.inl (Sum.inl ⟨spliceOut (spliceIn d ρ'), hE_sp, hD_sp⟩)⟩ := by
        dsimp only [invF, toF]; simp only [hcond, ↓reduceDIte]
      rw [hto_eq]
      refine Sigma.ext (Subtype.ext (spliceIn_last d ρ')) ?_
      have h1 : spliceIn d ρ' (Fin.last m) = d := spliceIn_last d ρ'
      have h2 : spliceOut (spliceIn d ρ') = ρ' := spliceOut_spliceIn d ρ' hfix
      clear hto_eq
      revert hd_in hE_sp hD_sp
      rw [h1, h2]
      intro _ _ _
      rfl
    · have hfix := hfix_of_exc_A' ρ' A' hE' (by simp [A'])
      have hm : d ∈ defValues ρ' := by rw [hD']; exact Finset.mem_insert_self d B
      have hgt : d < ρ'.symm d := (Finset.mem_filter.mp hm).2
      have hcond1 : ¬ ((spliceIn d ρ').symm (Fin.last m) < spliceIn d ρ' (Fin.last m)) := by
        rw [spliceIn_symm_apply d ρ' hfix (Fin.last m), spliceIn_last]; simp [not_lt.mpr (le_of_lt hgt)]
      have hcond2 : spliceIn d ρ' (Fin.last m) < (spliceIn d ρ').symm (Fin.last m) := by
        rw [spliceIn_symm_apply d ρ' hfix (Fin.last m), spliceIn_last]; simpa using hgt
      have hd_in : spliceIn d ρ' (Fin.last m) ∈ D := by rw [spliceIn_last]; exact hdD
      have hE_sp : excValues (spliceOut (spliceIn d ρ')) = A' := by
        rw [spliceOut_spliceIn d ρ' hfix]; exact hE'
      have hD_sp : defValues (spliceOut (spliceIn d ρ')) = insert (spliceIn d ρ' (Fin.last m)) B := by
        rw [spliceOut_spliceIn d ρ' hfix, spliceIn_last]; exact hD'
      have hto_eq : toF (invF ⟨⟨d, hdD⟩, Sum.inl (Sum.inr ⟨ρ', hE', hD'⟩)⟩) =
          ⟨⟨spliceIn d ρ' (Fin.last m), hd_in⟩,
            Sum.inl (Sum.inr ⟨spliceOut (spliceIn d ρ'), hE_sp, hD_sp⟩)⟩ := by
        dsimp only [invF, toF]; simp only [hcond1, hcond2, ↓reduceDIte]
      rw [hto_eq]
      refine Sigma.ext (Subtype.ext (spliceIn_last d ρ')) ?_
      have h1 : spliceIn d ρ' (Fin.last m) = d := spliceIn_last d ρ'
      have h2 : spliceOut (spliceIn d ρ') = ρ' := spliceOut_spliceIn d ρ' hfix
      clear hto_eq
      revert hd_in hE_sp hD_sp
      rw [h1, h2]
      intro _ _ _
      rfl
    · have hfix := hfix_of_exc_A' ρ' A' hE' (by simp [A'])
      have hnot1 : ¬ (ρ'.symm d < d) := fun h =>
        hdNotA' (hE' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩)
      have hnot2 : ¬ (d < ρ'.symm d) := fun h =>
        hdNotB (hD' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩)
      have hcond1 : ¬ ((spliceIn d ρ').symm (Fin.last m) < spliceIn d ρ' (Fin.last m)) := by
        rw [spliceIn_symm_apply d ρ' hfix (Fin.last m), spliceIn_last]; simpa using hnot1
      have hcond2 : ¬ (spliceIn d ρ' (Fin.last m) < (spliceIn d ρ').symm (Fin.last m)) := by
        rw [spliceIn_symm_apply d ρ' hfix (Fin.last m), spliceIn_last]; simpa using hnot2
      have hd_in : spliceIn d ρ' (Fin.last m) ∈ D := by rw [spliceIn_last]; exact hdD
      have hE_sp : excValues (spliceOut (spliceIn d ρ')) = A' := by
        rw [spliceOut_spliceIn d ρ' hfix]; exact hE'
      have hD_sp : defValues (spliceOut (spliceIn d ρ')) = B := by
        rw [spliceOut_spliceIn d ρ' hfix]; exact hD'
      have hto_eq : toF (invF ⟨⟨d, hdD⟩, Sum.inr ⟨ρ', hE', hD'⟩⟩) =
          ⟨⟨spliceIn d ρ' (Fin.last m), hd_in⟩,
            Sum.inr ⟨spliceOut (spliceIn d ρ'), hE_sp, hD_sp⟩⟩ := by
        dsimp only [invF, toF]; simp only [hcond1, hcond2, ↓reduceDIte]
      rw [hto_eq]
      refine Sigma.ext (Subtype.ext (spliceIn_last d ρ')) ?_
      have h1 : spliceIn d ρ' (Fin.last m) = d := spliceIn_last d ρ'
      have h2 : spliceOut (spliceIn d ρ') = ρ' := spliceOut_spliceIn d ρ' hfix
      clear hto_eq
      revert hd_in hE_sp hD_sp
      rw [h1, h2]
      intro _ _ _
      rfl
  exact Fintype.card_congr ⟨toF, invF, hleft, hright⟩

/-! ## Section 4: Step 4 — Graph-Theoretic Reduction via Greene–Zaslavsky Theorem 7.2 -/

/-- The Ferrers graph `G(C, R)` on `Option (LabelSub C R)` with top row `none`, column set `C`,
and non-top row set `R`. -/
abbrev ferrersG {n : ℕ} (C R : Finset (Fin n)) : SimpleGraph (Option (LabelSub C R)) :=
  ferrersGraphOn (LabelSub C R) (rowSub C R)

/-- Connectedness and `|V| ≥ 2` for every Ferrers graph whose column set contains `Fin.last m`
(addressing Gap 2 / `ERRATA.md` connectedness condition for Greene–Zaslavsky Theorem 7.2). -/
theorem ferrersGraphOn_connected_of_last_col {m : ℕ} {C R : Finset (Fin (m + 1))}
    (hdisj : Disjoint C R) (hlast : Fin.last m ∈ C) :
    (ferrersG C R).Connected ∧ 2 ≤ Fintype.card (Option (LabelSub C R)) := by
  let cLast : LabelSub C R := ⟨Fin.last m, Finset.mem_union_left R hlast⟩
  have hcLast_notR : cLast ∉ rowSub C R := (not_mem_rowSub_iff hdisj cLast).mpr hlast
  have hadj_top : (ferrersG C R).Adj none (some cLast) := by
    simp [ferrersG, ferrersGraphOn, hcLast_notR]
  have hreach_none : ∀ v : Option (LabelSub C R), (ferrersG C R).Reachable none v := by
    intro v
    cases v with
    | none => exact SimpleGraph.Reachable.refl none
    | some x =>
      by_cases hxR : x ∈ rowSub C R
      · have hxB : x.val ∈ R := (mem_rowSub_iff x).mp hxR
        have hx_ne : x.val ≠ Fin.last m := fun h => Finset.disjoint_right.mp hdisj hxB (h ▸ hlast)
        have hx_lt : x < cLast := show x.val < Fin.last m from lt_of_le_of_ne (Fin.le_last x.val) hx_ne
        have hadj_xc : (ferrersG C R).Adj (some cLast) (some x) := by
          simp [ferrersG, ferrersGraphOn, hxR, hcLast_notR, hx_lt]
        exact (SimpleGraph.Adj.reachable hadj_top).trans (SimpleGraph.Adj.reachable hadj_xc)
      · have hadj_nx : (ferrersG C R).Adj none (some x) := by
          simp [ferrersG, ferrersGraphOn, hxR]
        exact SimpleGraph.Adj.reachable hadj_nx
  refine ⟨⟨fun a b => (hreach_none a).symm.trans (hreach_none b)⟩, ?_⟩
  have hpair : ({none, some cLast} : Finset (Option (LabelSub C R))).card = 2 :=
    Finset.card_pair (Option.some_ne_none cLast).symm
  have hle : ({none, some cLast} : Finset (Option (LabelSub C R))).card ≤
      Fintype.card (Option (LabelSub C R)) := by
    simpa using Finset.card_le_univ ({none, some cLast} : Finset (Option (LabelSub C R)))
  omega

/-- EW-tableaux on `α` with non-top row set `R`, unique all-`1` column `d`, and no all-`0` row
biject with bipolar acyclic orientations of `ferrersGraphOn α R` with source `some d` and sink `none`. -/
private theorem ew_bipolar_col_card {α : Type*} [Fintype α] [LinearOrder α]
    (R : Finset α) (d : α) (hd : d ∉ R) :
    Fintype.card { T : EWTableauOn α // T.nonTopRows = R ∧ T.allOneCols = {d} ∧ T.allZeroRows = ∅ } =
    bipolarCount (ferrersGraphOn α R) (some d) none := by
  classical
  unfold bipolarCount
  have hsrc_iff : ∀ T : EWTableauOn α, T.nonTopRows = R →
      ((∀ x, (ewToOrientation T).IsSource x ↔ x = some d) ↔
        (T.allOneCols = {d} ∧ T.allZeroRows = ∅)) := by
    intro T hR
    subst hR
    have hnone : ¬ (ewToOrientation T).IsSource none := by
      intro hs
      have hdir : (ewToOrientation T).dir (some d) none = true := by
        simp [ewToOrientation, hd]
      exact absurd hdir (by simp [hs (some d)])
    constructor
    · intro hsrc
      constructor
      · ext a
        rw [Finset.mem_singleton]
        by_cases haR : a ∈ T.nonTopRows
        · exact ⟨fun h => absurd haR ((EWTableauOn.mem_allOneCols_iff T a).mp h).1,
            fun h => absurd (h ▸ haR) hd⟩
        · rw [← ewToOrientation_isSource_col_iff T haR, hsrc (some a)]
          simp
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have haR : a ∈ T.nonTopRows := ((EWTableauOn.mem_allZeroRows_iff T a).mp ha).1
        have h1 := (ewToOrientation_isSource_row_iff T haR).mpr ha
        have heq := Option.some.inj ((hsrc (some a)).mp h1)
        exact hd (heq ▸ haR)
    · rintro ⟨hZ, hW⟩ x
      cases x with
      | none => exact ⟨fun h => absurd h hnone, fun h => absurd h (Option.some_ne_none d).symm⟩
      | some a =>
        by_cases haR : a ∈ T.nonTopRows
        · rw [ewToOrientation_isSource_row_iff T haR, hW]
          exact ⟨fun h => absurd h (Finset.notMem_empty a),
            fun h => absurd (Option.some.inj h ▸ haR) hd⟩
        · rw [ewToOrientation_isSource_col_iff T haR, hZ, Finset.mem_singleton]
          simp
  let e := ewEquivUniqueSink α R
  refine Fintype.card_congr
    { toFun := fun ⟨T, hR, hZ, hW⟩ =>
        ⟨(e ⟨T, hR⟩).val, by
          have h1 := (e ⟨T, hR⟩).property
          refine ⟨h1.1, ?_, h1.2⟩
          cases hR
          exact (hsrc_iff T rfl).mpr ⟨hZ, hW⟩⟩
      invFun := fun ⟨O, hacyc, hsrc, hsnk⟩ =>
        let Tsub := e.symm ⟨O, hacyc, hsnk⟩
        ⟨Tsub.val, Tsub.property, by
          have heq : e Tsub = ⟨O, hacyc, hsnk⟩ := e.apply_symm_apply ⟨O, hacyc, hsnk⟩
          have hOeq : (e Tsub).val = O := congrArg Subtype.val heq
          have hR := Tsub.property
          have hsrc' : ∀ x, (ewToOrientation Tsub.val).IsSource x ↔ x = some d := by
            rcases Tsub with ⟨T, hR'⟩
            dsimp only at hOeq ⊢
            subst hR'
            change ewToOrientation T = O at hOeq
            rw [hOeq]
            exact hsrc
          exact (hsrc_iff Tsub.val hR).mp hsrc'⟩
      left_inv := fun ⟨T, hR, _, _⟩ => by
        apply Subtype.ext
        dsimp only
        have h : e.symm (e ⟨T, hR⟩) = ⟨T, hR⟩ := e.symm_apply_apply ⟨T, hR⟩
        exact congrArg Subtype.val h
      right_inv := fun ⟨O, hacyc, _, hsnk⟩ => by
        apply Subtype.ext
        dsimp only
        have h : e (e.symm ⟨O, hacyc, hsnk⟩) = ⟨O, hacyc, hsnk⟩ := e.apply_symm_apply ⟨O, hacyc, hsnk⟩
        exact congrArg Subtype.val h }

/-- EW-tableaux on `α` with non-top row set `R`, no all-`1` column, and unique all-`0` row `d`
biject with bipolar acyclic orientations of `ferrersGraphOn α R` with source `some d` and sink `none`. -/
private theorem ew_bipolar_row_card {α : Type*} [Fintype α] [LinearOrder α]
    (R : Finset α) (d : α) (hd : d ∈ R) (hcol : ∃ c : α, c ∉ R) :
    Fintype.card { T : EWTableauOn α // T.nonTopRows = R ∧ T.allOneCols = ∅ ∧ T.allZeroRows = {d} } =
    bipolarCount (ferrersGraphOn α R) (some d) none := by
  classical
  unfold bipolarCount
  have hsrc_iff : ∀ T : EWTableauOn α, T.nonTopRows = R →
      ((∀ x, (ewToOrientation T).IsSource x ↔ x = some d) ↔
        (T.allOneCols = ∅ ∧ T.allZeroRows = {d})) := by
    intro T hR
    subst hR
    have hnone : ¬ (ewToOrientation T).IsSource none := by
      intro hs
      obtain ⟨c, hc⟩ := hcol
      have hdir : (ewToOrientation T).dir (some c) none = true := by
        simp [ewToOrientation, hc]
      exact absurd hdir (by simp [hs (some c)])
    constructor
    · intro hsrc
      constructor
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have haNotR : a ∉ T.nonTopRows := ((EWTableauOn.mem_allOneCols_iff T a).mp ha).1
        have h1 := (ewToOrientation_isSource_col_iff T haNotR).mpr ha
        have heq := Option.some.inj ((hsrc (some a)).mp h1)
        exact haNotR (heq.symm ▸ hd)
      · ext a
        rw [Finset.mem_singleton]
        by_cases haR : a ∈ T.nonTopRows
        · rw [← ewToOrientation_isSource_row_iff T haR, hsrc (some a)]
          simp
        · exact ⟨fun h => absurd ((EWTableauOn.mem_allZeroRows_iff T a).mp h).1 haR,
            fun h => absurd (h ▸ hd) haR⟩
    · rintro ⟨hZ, hW⟩ x
      cases x with
      | none => exact ⟨fun h => absurd h hnone, fun h => absurd h (Option.some_ne_none d).symm⟩
      | some a =>
        by_cases haR : a ∈ T.nonTopRows
        · rw [ewToOrientation_isSource_row_iff T haR, hW, Finset.mem_singleton]
          simp
        · rw [ewToOrientation_isSource_col_iff T haR, hZ]
          exact ⟨fun h => absurd h (Finset.notMem_empty a),
            fun h => absurd (Option.some.inj h ▸ hd) haR⟩
  let e := ewEquivUniqueSink α R
  refine Fintype.card_congr
    { toFun := fun ⟨T, hR, hZ, hW⟩ =>
        ⟨(e ⟨T, hR⟩).val, by
          have h1 := (e ⟨T, hR⟩).property
          refine ⟨h1.1, ?_, h1.2⟩
          cases hR
          exact (hsrc_iff T rfl).mpr ⟨hZ, hW⟩⟩
      invFun := fun ⟨O, hacyc, hsrc, hsnk⟩ =>
        let Tsub := e.symm ⟨O, hacyc, hsnk⟩
        ⟨Tsub.val, Tsub.property, by
          have heq : e Tsub = ⟨O, hacyc, hsnk⟩ := e.apply_symm_apply ⟨O, hacyc, hsnk⟩
          have hOeq : (e Tsub).val = O := congrArg Subtype.val heq
          have hR := Tsub.property
          have hsrc' : ∀ x, (ewToOrientation Tsub.val).IsSource x ↔ x = some d := by
            rcases Tsub with ⟨T, hR'⟩
            dsimp only at hOeq ⊢
            subst hR'
            change ewToOrientation T = O at hOeq
            rw [hOeq]
            exact hsrc
          exact (hsrc_iff Tsub.val hR).mp hsrc'⟩
      left_inv := fun ⟨T, hR, _, _⟩ => by
        apply Subtype.ext
        dsimp only
        have h : e.symm (e ⟨T, hR⟩) = ⟨T, hR⟩ := e.symm_apply_apply ⟨T, hR⟩
        exact congrArg Subtype.val h
      right_inv := fun ⟨O, hacyc, _, hsnk⟩ => by
        apply Subtype.ext
        dsimp only
        have h : e (e.symm ⟨O, hacyc, hsnk⟩) = ⟨O, hacyc, hsnk⟩ := e.apply_symm_apply ⟨O, hacyc, hsnk⟩
        exact congrArg Subtype.val h }

/-- Step 4 reduction for `c2Count`: for ANY disjoint `C', R'` and `d ∉ C' ∪ R'`,
`c2Count C' R' d = bipolarCount (ferrersG (insert d C') R') (some d̂) none`. -/
theorem c2Count_eq_bipolarCount {m : ℕ} {C' R' : Finset (Fin (m + 1))} (hdisj : Disjoint C' R')
    {d : Fin (m + 1)} (hdC : d ∉ C') (hdR : d ∉ R') :
    c2Count C' R' d =
      bipolarCount (ferrersG (insert d C') R')
        (some ⟨d, Finset.mem_union_left R' (Finset.mem_insert_self d C')⟩) none := by
  let dHat : LabelSub (insert d C') R' :=
    ⟨d, Finset.mem_union_left R' (Finset.mem_insert_self d C')⟩
  have hdisj' : Disjoint (insert d C') R' := Finset.disjoint_insert_left.mpr ⟨hdR, hdisj⟩
  have hd_notR : dHat ∉ rowSub (insert d C') R' := (not_mem_rowSub_iff hdisj' dHat).mpr (Finset.mem_insert_self d C')
  have hbip : Fintype.card { T : EWTableauOn (LabelSub (insert d C') R') //
        T.nonTopRows = rowSub (insert d C') R' ∧ T.allOneCols = {dHat} ∧ T.allZeroRows = ∅ } =
      bipolarCount (ferrersG (insert d C') R') (some dHat) none := by
    convert ew_bipolar_col_card (rowSub (insert d C') R') dHat hd_notR
  rw [← hbip]
  classical
  unfold c2Count
  have hsub_mem : ∀ x : LabelSub C' R', x.val ∈ insert d C' ∪ R' := fun x => by
    rcases Finset.mem_union.mp x.property with hC | hR
    · exact Finset.mem_union_left R' (Finset.mem_insert_of_mem hC)
    · exact Finset.mem_union_right _ hR
  have hne_d : ∀ x : LabelSub C' R', x.val ≠ d := fun x h => by
    rcases Finset.mem_union.mp x.property with hC | hR
    · exact hdC (h ▸ hC)
    · exact hdR (h ▸ hR)
  refine Fintype.card_congr
    { toFun := fun ⟨T0, hT0R, hT0Z, hT0lt⟩ =>
        let T : EWTableauOn (LabelSub (insert d C') R') :=
          { nonTopRows := rowSub (insert d C') R'
            entry := fun r c =>
              if hc : c = dHat then
                match r with
                | none => 1
                | some r' => if r' ∈ rowSub (insert d C') R' ∧ r' < c then 1 else 0
              else
                have hc_mem : c.val ∈ C' ∪ R' := by
                  rcases Finset.mem_union.mp c.property with hC | hR
                  · rcases Finset.mem_insert.mp hC with hcd | hC'
                    · exact absurd (Subtype.ext hcd) hc
                    · exact Finset.mem_union_left R' hC'
                  · exact Finset.mem_union_right C' hR
                match r with
                | none => if c ∉ rowSub (insert d C') R' then 1 else 0
                | some r' =>
                  if hr : r'.val ∈ C' ∪ R' then T0.entry (some ⟨r'.val, hr⟩) ⟨c.val, hc_mem⟩ else 0
            top_row_ones := fun c hc => by
              dsimp only
              by_cases hcd : c = dHat
              · simp [hcd]
              · simp [hcd, hc]
            nonTop_row_has_zero := fun r hr => by
              have hrR : r.val ∈ R' := (mem_rowSub_iff r).mp hr
              have hr_mem : r.val ∈ C' ∪ R' := Finset.mem_union_right C' hrR
              have hrT0 : (⟨r.val, hr_mem⟩ : LabelSub C' R') ∈ T0.nonTopRows := by
                rw [hT0R, mem_rowSub_iff]; exact hrR
              obtain ⟨c, hcNotR, hrc, h0⟩ := T0.nonTop_row_has_zero ⟨r.val, hr_mem⟩ hrT0
              rw [hT0R] at hcNotR
              have hcC : c.val ∈ C' := (not_mem_rowSub_iff hdisj c).mp hcNotR
              let c' : LabelSub (insert d C') R' := ⟨c.val, hsub_mem c⟩
              have hc'ne : c' ≠ dHat := fun h => hne_d c (congrArg Subtype.val h)
              refine ⟨c', (not_mem_rowSub_iff hdisj' c').mpr (Finset.mem_insert_of_mem hcC), hrc, ?_⟩
              simp only [hc'ne, ↓reduceDIte, hr_mem]
              exact h0
            no_forbidden_rect := fun r₁ r₂ c₁ c₂ hc11 hc12 hc21 hc22 hrl hcl hrect => by
              have hcol_dHat_ne0 : ∀ r c, c = dHat → isCell (rowSub (insert d C') R') r c →
                  (if hc : c = dHat then
                    match r with
                    | none => 1
                    | some r' => if r' ∈ rowSub (insert d C') R' ∧ r' < c then 1 else 0
                  else
                    have hc_mem : c.val ∈ C' ∪ R' := by
                      rcases Finset.mem_union.mp c.property with hC | hR
                      · rcases Finset.mem_insert.mp hC with hcd | hC'
                        · exact absurd (Subtype.ext hcd) hc
                        · exact Finset.mem_union_left R' hC'
                      · exact Finset.mem_union_right C' hR
                    match r with
                    | none => if c ∉ rowSub (insert d C') R' then 1 else 0
                    | some r' =>
                      if hr : r'.val ∈ C' ∪ R' then T0.entry (some ⟨r'.val, hr⟩) ⟨c.val, hc_mem⟩ else 0) ≠ (0 : Fin 2) := by
                intro r c hc hr
                subst hc
                cases r with
                | none => simp
                | some r' => simp [hr.2.1, hr.2.2]
              have htop_ne0 : ∀ c, isCell (rowSub (insert d C') R') none c →
                  (if hc : c = dHat then
                    match (none : Option (LabelSub (insert d C') R')) with
                    | none => 1
                    | some r' => if r' ∈ rowSub (insert d C') R' ∧ r' < c then 1 else 0
                  else
                    have hc_mem : c.val ∈ C' ∪ R' := by
                      rcases Finset.mem_union.mp c.property with hC | hR
                      · rcases Finset.mem_insert.mp hC with hcd | hC'
                        · exact absurd (Subtype.ext hcd) hc
                        · exact Finset.mem_union_left R' hC'
                      · exact Finset.mem_union_right C' hR
                    match (none : Option (LabelSub (insert d C') R')) with
                    | none => if c ∉ rowSub (insert d C') R' then 1 else 0
                    | some r' =>
                      if hr : r'.val ∈ C' ∪ R' then T0.entry (some ⟨r'.val, hr⟩) ⟨c.val, hc_mem⟩ else 0) ≠ (0 : Fin 2) := by
                intro c hc
                by_cases hcd : c = dHat
                · simp [hcd]
                · simp [hcd, hc.1]
              have hc1_ne : c₁ ≠ dHat := fun h => by
                rcases hrect with ⟨h11, _, _, _⟩ | ⟨_, _, _, h21⟩
                · exact hcol_dHat_ne0 r₁ c₁ h hc11 h11
                · exact hcol_dHat_ne0 r₂ c₁ h hc21 h21
              have hc2_ne : c₂ ≠ dHat := fun h => by
                rcases hrect with ⟨_, h22, _, _⟩ | ⟨_, _, h12, _⟩
                · exact hcol_dHat_ne0 r₂ c₂ h hc22 h22
                · exact hcol_dHat_ne0 r₁ c₂ h hc12 h12
              have hc1_mem : c₁.val ∈ C' ∪ R' := by
                rcases Finset.mem_union.mp c₁.property with hC | hR
                · exact Finset.mem_union_left R' ((Finset.mem_insert.mp hC).resolve_left
                    (fun h => hc1_ne (Subtype.ext h)))
                · exact Finset.mem_union_right C' hR
              have hc2_mem : c₂.val ∈ C' ∪ R' := by
                rcases Finset.mem_union.mp c₂.property with hC | hR
                · exact Finset.mem_union_left R' ((Finset.mem_insert.mp hC).resolve_left
                    (fun h => hc2_ne (Subtype.ext h)))
                · exact Finset.mem_union_right C' hR
              have hc1_notR : (⟨c₁.val, hc1_mem⟩ : LabelSub C' R') ∉ T0.nonTopRows := by
                rw [hT0R, mem_rowSub_iff]; exact fun h => hc11.1 ((mem_rowSub_iff c₁).mpr h)
              have hc2_notR : (⟨c₂.val, hc2_mem⟩ : LabelSub C' R') ∉ T0.nonTopRows := by
                rw [hT0R, mem_rowSub_iff]; exact fun h => hc12.1 ((mem_rowSub_iff c₂).mpr h)
              cases r₂ with
              | none => cases r₁ <;> simp [rowLt] at hrl
              | some r₂' =>
                have hr2R : r₂'.val ∈ R' := (mem_rowSub_iff r₂').mp hc21.2.1
                have hr2_mem : r₂'.val ∈ C' ∪ R' := Finset.mem_union_right C' hr2R
                have hr2T0 : (⟨r₂'.val, hr2_mem⟩ : LabelSub C' R') ∈ T0.nonTopRows := by
                  rw [hT0R, mem_rowSub_iff]; exact hr2R
                cases r₁ with
                | none =>
                  rcases hrect with ⟨h11, _, _, _⟩ | ⟨_, _, h12, _⟩
                  · exact htop_ne0 c₁ hc11 h11
                  · exact htop_ne0 c₂ hc12 h12
                | some r₁' =>
                  have hr1R : r₁'.val ∈ R' := (mem_rowSub_iff r₁').mp hc11.2.1
                  have hr1_mem : r₁'.val ∈ C' ∪ R' := Finset.mem_union_right C' hr1R
                  have hr1T0 : (⟨r₁'.val, hr1_mem⟩ : LabelSub C' R') ∈ T0.nonTopRows := by
                    rw [hT0R, mem_rowSub_iff]; exact hr1R
                  rcases hrect with ⟨h11, h22, h12, h21⟩ | ⟨h11, h22, h12, h21⟩
                  · simp only [hc1_ne, hc2_ne, hr1_mem, hr2_mem, ↓reduceDIte] at h11 h22 h12 h21
                    exact T0.no_forbidden_rect (some ⟨r₁'.val, hr1_mem⟩) (some ⟨r₂'.val, hr2_mem⟩)
                      ⟨c₁.val, hc1_mem⟩ ⟨c₂.val, hc2_mem⟩
                      ⟨hc1_notR, hr1T0, hc11.2.2⟩ ⟨hc2_notR, hr1T0, hc12.2.2⟩
                      ⟨hc1_notR, hr2T0, hc21.2.2⟩ ⟨hc2_notR, hr2T0, hc22.2.2⟩
                      hrl hcl (Or.inl ⟨h11, h22, h12, h21⟩)
                  · simp only [hc1_ne, hc2_ne, hr1_mem, hr2_mem, ↓reduceDIte] at h11 h22 h12 h21
                    exact T0.no_forbidden_rect (some ⟨r₁'.val, hr1_mem⟩) (some ⟨r₂'.val, hr2_mem⟩)
                      ⟨c₁.val, hc1_mem⟩ ⟨c₂.val, hc2_mem⟩
                      ⟨hc1_notR, hr1T0, hc11.2.2⟩ ⟨hc2_notR, hr1T0, hc12.2.2⟩
                      ⟨hc1_notR, hr2T0, hc21.2.2⟩ ⟨hc2_notR, hr2T0, hc22.2.2⟩
                      hrl hcl (Or.inr ⟨h11, h22, h12, h21⟩)
            entry_default := fun r c hnc => by
              cases r with
              | none =>
                have hcR : c ∈ rowSub (insert d C') R' := by
                  by_contra hnot; exact hnc ⟨hnot, trivial⟩
                have hcne : c ≠ dHat := fun h => hd_notR (h ▸ hcR)
                simp [hcne, hcR]
              | some r' =>
                by_cases hcd : c = dHat
                · subst hcd
                  have hnot : ¬ (r' ∈ rowSub (insert d C') R' ∧ r' < dHat) := fun h =>
                    hnc ⟨hd_notR, h.1, h.2⟩
                  simp [hnot]
                · simp only [hcd, ↓reduceDIte]
                  split_ifs with hr
                  · apply T0.entry_default
                    rintro ⟨hcNotR0, hrR0, hrc⟩
                    apply hnc
                    refine ⟨?_, ?_, hrc⟩
                    · rw [mem_rowSub_iff]; rw [hT0R, mem_rowSub_iff] at hcNotR0; exact hcNotR0
                    · rw [mem_rowSub_iff]; rw [hT0R, mem_rowSub_iff] at hrR0; exact hrR0
                  · rfl }
        ⟨T, rfl, by
          ext c
          rw [EWTableauOn.mem_allOneCols_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hcNotR, hall⟩
            by_contra hcd
            have hcC' : c.val ∈ C' :=
              (Finset.mem_insert.mp ((not_mem_rowSub_iff hdisj' c).mp hcNotR)).resolve_left
                (fun h => hcd (Subtype.ext h))
            have hc_mem : c.val ∈ C' ∪ R' := Finset.mem_union_left R' hcC'
            have hnot1 : (⟨c.val, hc_mem⟩ : LabelSub C' R') ∉ T0.allOneCols := by
              rw [hT0Z]; exact Finset.notMem_empty _
            rw [EWTableauOn.mem_allOneCols_iff] at hnot1
            push Not at hnot1
            obtain ⟨r, hrR, hrc, hne1⟩ := hnot1 (by rw [hT0R]; exact (not_mem_rowSub_iff hdisj _).mpr hcC')
            rw [hT0R, mem_rowSub_iff] at hrR
            have h1 := hall ⟨r.val, hsub_mem r⟩ ((mem_rowSub_iff _).mpr hrR) hrc
            simp only [T, hcd, ↓reduceDIte, r.property] at h1
            exact hne1 h1
          · rintro rfl
            refine ⟨hd_notR, fun r hr hrc => ?_⟩
            simp [T, hr, hrc],
        by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          rw [EWTableauOn.mem_allZeroRows_iff] at hr
          obtain ⟨hrR, hall⟩ := hr
          have hrR' : r.val ∈ R' := (mem_rowSub_iff r).mp hrR
          have hr_mem : r.val ∈ C' ∪ R' := Finset.mem_union_right C' hrR'
          have hr0 : (⟨r.val, hr_mem⟩ : LabelSub C' R') ∈ T0.allZeroRows := by
            rw [EWTableauOn.mem_allZeroRows_iff]
            refine ⟨by rw [hT0R, mem_rowSub_iff]; exact hrR', fun c hcNotR hrc => ?_⟩
            rw [hT0R] at hcNotR
            have hcC' : c.val ∈ C' := (not_mem_rowSub_iff hdisj c).mp hcNotR
            let c' : LabelSub (insert d C') R' := ⟨c.val, hsub_mem c⟩
            have hc'ne : c' ≠ dHat := fun h => hne_d c (congrArg Subtype.val h)
            have h0 := hall c' ((not_mem_rowSub_iff hdisj' c').mpr (Finset.mem_insert_of_mem hcC')) hrc
            simpa [T, hc'ne, hr_mem] using h0
          have hlt_d : r < dHat := hT0lt ⟨r.val, hr_mem⟩ hr0
          have h0 := hall dHat hd_notR hlt_d
          simp [T, hrR, hlt_d] at h0⟩
      invFun := fun ⟨T, hTR, hTZ, hTW⟩ =>
        let T0 : EWTableauOn (LabelSub C' R') :=
          { nonTopRows := rowSub C' R'
            entry := fun r c => T.entry (r.map (fun x => ⟨x.val, hsub_mem x⟩)) ⟨c.val, hsub_mem c⟩
            top_row_ones := fun c hc => by
              have hcC' : c.val ∈ C' := (not_mem_rowSub_iff hdisj c).mp hc
              exact T.top_row_ones ⟨c.val, hsub_mem c⟩
                (hTR.symm ▸ (not_mem_rowSub_iff hdisj' _).mpr (Finset.mem_insert_of_mem hcC'))
            nonTop_row_has_zero := fun r hr => by
              have hrR' : r.val ∈ R' := (mem_rowSub_iff r).mp hr
              have hrTR : (⟨r.val, hsub_mem r⟩ : LabelSub (insert d C') R') ∈ T.nonTopRows := by
                rw [hTR, mem_rowSub_iff]; exact hrR'
              obtain ⟨c, hcNotR, hrc, h0⟩ := T.nonTop_row_has_zero ⟨r.val, hsub_mem r⟩ hrTR
              have hcne : c ≠ dHat := fun h => by
                subst h
                have hd1 : dHat ∈ T.allOneCols := hTZ.symm ▸ Finset.mem_singleton_self dHat
                have h1 := ((EWTableauOn.mem_allOneCols_iff T dHat).mp hd1).2 ⟨r.val, hsub_mem r⟩ hrTR hrc
                rw [h0] at h1; exact absurd h1 (by decide)
              rw [hTR] at hcNotR
              have hcC' : c.val ∈ C' :=
                (Finset.mem_insert.mp ((not_mem_rowSub_iff hdisj' c).mp hcNotR)).resolve_left
                  (fun h => hcne (Subtype.ext h))
              refine ⟨⟨c.val, Finset.mem_union_left R' hcC'⟩,
                (not_mem_rowSub_iff hdisj _).mpr hcC', hrc, h0⟩
            no_forbidden_rect := fun r₁ r₂ c₁ c₂ hc11 hc12 hc21 hc22 hrl hcl => by
              have hcell : ∀ r c, isCell (rowSub C' R') r c →
                  isCell T.nonTopRows (r.map (fun x => ⟨x.val, hsub_mem x⟩)) ⟨c.val, hsub_mem c⟩ := by
                intro r c ⟨hc, hr⟩
                have hcC' : c.val ∈ C' := (not_mem_rowSub_iff hdisj c).mp hc
                refine ⟨hTR.symm ▸ (not_mem_rowSub_iff hdisj' _).mpr (Finset.mem_insert_of_mem hcC'), ?_⟩
                cases r with
                | none => trivial
                | some r' =>
                  exact ⟨hTR.symm ▸ (mem_rowSub_iff _).mpr ((mem_rowSub_iff r').mp hr.1), hr.2⟩
              have hrl' : rowLt (r₁.map (fun x : LabelSub C' R' => (⟨x.val, hsub_mem x⟩ : LabelSub (insert d C') R')))
                  (r₂.map (fun x : LabelSub C' R' => (⟨x.val, hsub_mem x⟩ : LabelSub (insert d C') R'))) := by
                cases r₁ <;> cases r₂ <;> simp only [Option.map, rowLt] at hrl ⊢
                exact hrl
              exact T.no_forbidden_rect _ _ _ _ (hcell _ _ hc11) (hcell _ _ hc12)
                (hcell _ _ hc21) (hcell _ _ hc22) hrl' hcl
            entry_default := fun r c hnc => by
              apply T.entry_default
              intro hc
              apply hnc
              refine ⟨?_, ?_⟩
              · rw [mem_rowSub_iff]
                have := hTR ▸ hc.1
                rwa [mem_rowSub_iff] at this
              · cases r with
                | none => trivial
                | some r' =>
                  have hr1 := hTR ▸ hc.2.1
                  rw [mem_rowSub_iff] at hr1
                  exact ⟨(mem_rowSub_iff r').mpr hr1, hc.2.2⟩ }
        ⟨T0, rfl, by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rw [EWTableauOn.mem_allOneCols_iff] at hc
          have hcC' : c.val ∈ C' := (not_mem_rowSub_iff hdisj c).mp hc.1
          have hc1 : (⟨c.val, hsub_mem c⟩ : LabelSub (insert d C') R') ∈ T.allOneCols := by
            rw [EWTableauOn.mem_allOneCols_iff]
            refine ⟨hTR.symm ▸ (not_mem_rowSub_iff hdisj' _).mpr (Finset.mem_insert_of_mem hcC'),
              fun r hr hrc => ?_⟩
            rw [hTR, mem_rowSub_iff] at hr
            exact hc.2 ⟨r.val, Finset.mem_union_right C' hr⟩ ((mem_rowSub_iff _).mpr hr) hrc
          rw [hTZ, Finset.mem_singleton] at hc1
          exact hne_d c (congrArg Subtype.val hc1),
        fun b hb => by
          rw [EWTableauOn.mem_allZeroRows_iff] at hb
          have hbR' : b.val ∈ R' := (mem_rowSub_iff b).mp hb.1
          have hbNot0 : (⟨b.val, hsub_mem b⟩ : LabelSub (insert d C') R') ∉ T.allZeroRows := by
            rw [hTW]; exact Finset.notMem_empty _
          rw [EWTableauOn.mem_allZeroRows_iff] at hbNot0
          push Not at hbNot0
          obtain ⟨c, hcNotR, hbc, hne0⟩ := hbNot0 (by rw [hTR, mem_rowSub_iff]; exact hbR')
          by_cases hcd : c = dHat
          · subst hcd; exact hbc
          · exfalso
            rw [hTR] at hcNotR
            have hcC' : c.val ∈ C' :=
              (Finset.mem_insert.mp ((not_mem_rowSub_iff hdisj' c).mp hcNotR)).resolve_left
                (fun h => hcd (Subtype.ext h))
            have h0 := hb.2 ⟨c.val, Finset.mem_union_left R' hcC'⟩
              ((not_mem_rowSub_iff hdisj _).mpr hcC') hbc
            exact hne0 h0⟩
      left_inv := fun ⟨T0, hT0R, _, _⟩ => by
        apply Subtype.ext
        refine EWTableauOn.ext (by simp [hT0R]) ?_
        intro r c hcell
        have hcne : (⟨c.val, hsub_mem c⟩ : LabelSub (insert d C') R') ≠ dHat :=
          fun h => hne_d c (congrArg Subtype.val h)
        cases r with
        | none =>
          simp only [isCell] at hcell
          have hcC' : c.val ∈ C' := (not_mem_rowSub_iff hdisj c).mp hcell.1
          have hcNotR' : (⟨c.val, hsub_mem c⟩ : LabelSub (insert d C') R') ∉ rowSub (insert d C') R' :=
            (not_mem_rowSub_iff hdisj' _).mpr (Finset.mem_insert_of_mem hcC')
          simp only [Option.map, hcne, hcNotR', not_false_eq_true, ↓reduceDIte, ↓reduceIte]
          exact (T0.top_row_ones c (hT0R.symm ▸ hcell.1)).symm
        | some r' =>
          simp [hcne, r'.property]
      right_inv := fun ⟨T, hTR, hTZ, _⟩ => by
        apply Subtype.ext
        refine EWTableauOn.ext (by simp [hTR]) ?_
        intro r c hcell
        cases r with
        | none =>
          simp only [isCell] at hcell
          by_cases hcd : c = dHat
          · subst hcd
            simp only [↓reduceDIte]
            exact (T.top_row_ones dHat (hTR.symm ▸ hd_notR)).symm
          · simp only [hcd, ↓reduceDIte, hcell.1, not_false_eq_true, ↓reduceIte]
            exact (T.top_row_ones c (hTR.symm ▸ hcell.1)).symm
        | some r' =>
          simp only [isCell] at hcell
          by_cases hcd : c = dHat
          · subst hcd
            simp only [↓reduceDIte, hcell.2.1, hcell.2.2, and_self, ↓reduceIte]
            have hd1 : dHat ∈ T.allOneCols := hTZ.symm ▸ Finset.mem_singleton_self dHat
            exact (((EWTableauOn.mem_allOneCols_iff T dHat).mp hd1).2 r' (hTR.symm ▸ hcell.2.1) hcell.2.2).symm
          · have hr_mem : r'.val ∈ C' ∪ R' := Finset.mem_union_right C' ((mem_rowSub_iff r').mp hcell.2.1)
            simp [hcd, hr_mem] }

/-- Step 4 reduction for `derCount` (3-line corollary of `c2Count_eq_bipolarCount` at `d = Fin.last m`). -/
theorem derCount_eq_bipolarCount_last {m : ℕ} {C' R' : Finset (Fin (m + 1))} (hdisj : Disjoint C' R')
    (hlastC : Fin.last m ∉ C') (hlastR : Fin.last m ∉ R') :
    derCount C' R' =
      bipolarCount (ferrersG (insert (Fin.last m) C') R')
        (some ⟨Fin.last m, Finset.mem_union_left R' (Finset.mem_insert_self _ C')⟩) none := by
  have heq : derCount C' R' = c2Count C' R' (Fin.last m) := by
    classical
    unfold derCount c2Count
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun T0 => ?_)
    have hall : ∀ b ∈ T0.allZeroRows, b.val < Fin.last m := fun b _ => by
      have hne : b.val ≠ Fin.last m := fun h => by
        rcases Finset.mem_union.mp b.property with hC | hR
        · exact hlastC (h ▸ hC)
        · exact hlastR (h ▸ hR)
      exact lt_of_le_of_ne (Fin.le_last b.val) hne
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hall⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
  rw [heq]
  exact c2Count_eq_bipolarCount hdisj hlastC hlastR

/-- Step 4 reduction for `c1Count`: when `Fin.last m ∈ A` and `d ∉ A ∪ B`,
`c1Count A B d = bipolarCount (ferrersG A (insert d B)) (some d̂) none`. -/
theorem c1Count_eq_bipolarCount {m : ℕ} {A B : Finset (Fin (m + 1))} (hdisj : Disjoint A B)
    (hlast : Fin.last m ∈ A) {d : Fin (m + 1)} (hdA : d ∉ A) (hdB : d ∉ B) :
    c1Count A B d =
      bipolarCount (ferrersG A (insert d B))
        (some ⟨d, Finset.mem_union_right A (Finset.mem_insert_self d B)⟩) none := by
  let dHat : LabelSub A (insert d B) :=
    ⟨d, Finset.mem_union_right A (Finset.mem_insert_self d B)⟩
  have hdisj' : Disjoint A (insert d B) := Finset.disjoint_insert_right.mpr ⟨hdA, hdisj⟩
  have hd_R : dHat ∈ rowSub A (insert d B) := (mem_rowSub_iff dHat).mpr (Finset.mem_insert_self d B)
  have hcol_last : ∃ c : LabelSub A (insert d B), c ∉ rowSub A (insert d B) :=
    ⟨⟨Fin.last m, Finset.mem_union_left _ hlast⟩, (not_mem_rowSub_iff hdisj' _).mpr hlast⟩
  have hbip : Fintype.card { T : EWTableauOn (LabelSub A (insert d B)) //
        T.nonTopRows = rowSub A (insert d B) ∧ T.allOneCols = ∅ ∧ T.allZeroRows = {dHat} } =
      bipolarCount (ferrersG A (insert d B)) (some dHat) none := by
    convert ew_bipolar_row_card (rowSub A (insert d B)) dHat hd_R hcol_last
  rw [← hbip]
  classical
  unfold c1Count
  have hsub_mem : ∀ x : LabelSub A B, x.val ∈ A ∪ insert d B := fun x => by
    rcases Finset.mem_union.mp x.property with hA | hB
    · exact Finset.mem_union_left _ hA
    · exact Finset.mem_union_right A (Finset.mem_insert_of_mem hB)
  have hne_d : ∀ x : LabelSub A B, x.val ≠ d := fun x h => by
    rcases Finset.mem_union.mp x.property with hA | hB
    · exact hdA (h ▸ hA)
    · exact hdB (h ▸ hB)
  have hd_lt_last : d < Fin.last m :=
    lt_of_le_of_ne (Fin.le_last d) (fun h => hdA (h ▸ hlast))
  refine Fintype.card_congr
    { toFun := fun ⟨T0, hT0R, hT0W, hT0gt⟩ =>
        let T : EWTableauOn (LabelSub A (insert d B)) :=
          { nonTopRows := rowSub A (insert d B)
            entry := fun r c =>
              match r with
              | none => if c ∉ rowSub A (insert d B) then 1 else 0
              | some r' =>
                if hr : r' = dHat then 0
                else if hcm : c.val ∈ A ∪ B then
                  have hr_mem : r'.val ∈ A ∪ B := by
                    rcases Finset.mem_union.mp r'.property with hA | hB
                    · exact Finset.mem_union_left B hA
                    · exact Finset.mem_union_right A ((Finset.mem_insert.mp hB).resolve_left
                        (fun h => hr (Subtype.ext h)))
                  T0.entry (some ⟨r'.val, hr_mem⟩) ⟨c.val, hcm⟩
                else 0
            top_row_ones := fun c hc => by simp [hc]
            nonTop_row_has_zero := fun r hr => by
              by_cases hrd : r = dHat
              · subst hrd
                refine ⟨⟨Fin.last m, Finset.mem_union_left _ hlast⟩,
                  (not_mem_rowSub_iff hdisj' _).mpr hlast, hd_lt_last, by simp⟩
              · have hrB : r.val ∈ B :=
                  (Finset.mem_insert.mp ((mem_rowSub_iff r).mp hr)).resolve_left
                    (fun h => hrd (Subtype.ext h))
                have hr_mem : r.val ∈ A ∪ B := Finset.mem_union_right A hrB
                obtain ⟨c, hcNotR, hrc, h0⟩ :=
                  T0.nonTop_row_has_zero ⟨r.val, hr_mem⟩ (by rw [hT0R, mem_rowSub_iff]; exact hrB)
                rw [hT0R] at hcNotR
                have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcNotR
                refine ⟨⟨c.val, hsub_mem c⟩, (not_mem_rowSub_iff hdisj' _).mpr hcA, hrc, ?_⟩
                simp [hrd, c.property, h0]
            no_forbidden_rect := fun r₁ r₂ c₁ c₂ hc11 hc12 hc21 hc22 hrl hcl hrect => by
              have hc1A : c₁.val ∈ A := (not_mem_rowSub_iff hdisj' c₁).mp hc11.1
              have hc2A : c₂.val ∈ A := (not_mem_rowSub_iff hdisj' c₂).mp hc12.1
              have hc1_mem : c₁.val ∈ A ∪ B := Finset.mem_union_left B hc1A
              have hc2_mem : c₂.val ∈ A ∪ B := Finset.mem_union_left B hc2A
              cases r₂ with
              | none => cases r₁ <;> simp [rowLt] at hrl
              | some r₂' =>
                have hr2_ne : r₂' ≠ dHat := fun h => by
                  subst h
                  rcases hrect with ⟨_, _, _, h21⟩ | ⟨_, h22, _, _⟩
                  · simp at h21
                  · simp at h22
                have hr2B : r₂'.val ∈ B :=
                  (Finset.mem_insert.mp ((mem_rowSub_iff r₂').mp hc21.2.1)).resolve_left
                    (fun h => hr2_ne (Subtype.ext h))
                have hr2_mem : r₂'.val ∈ A ∪ B := Finset.mem_union_right A hr2B
                cases r₁ with
                | none =>
                  rcases hrect with ⟨h11, _, _, _⟩ | ⟨_, _, h12, _⟩
                  · simp [hc11.1] at h11
                  · simp [hc12.1] at h12
                | some r₁' =>
                  have hr1_ne : r₁' ≠ dHat := fun h => by
                    subst h
                    rcases hrect with ⟨_, _, h12, _⟩ | ⟨h11, _, _, _⟩
                    · simp at h12
                    · simp at h11
                  have hr1B : r₁'.val ∈ B :=
                    (Finset.mem_insert.mp ((mem_rowSub_iff r₁').mp hc11.2.1)).resolve_left
                      (fun h => hr1_ne (Subtype.ext h))
                  have hr1_mem : r₁'.val ∈ A ∪ B := Finset.mem_union_right A hr1B
                  have hc1_notR : (⟨c₁.val, hc1_mem⟩ : LabelSub A B) ∉ T0.nonTopRows := by
                    rw [hT0R]; exact (not_mem_rowSub_iff hdisj _).mpr hc1A
                  have hc2_notR : (⟨c₂.val, hc2_mem⟩ : LabelSub A B) ∉ T0.nonTopRows := by
                    rw [hT0R]; exact (not_mem_rowSub_iff hdisj _).mpr hc2A
                  have hr1T0 : (⟨r₁'.val, hr1_mem⟩ : LabelSub A B) ∈ T0.nonTopRows := by
                    rw [hT0R, mem_rowSub_iff]; exact hr1B
                  have hr2T0 : (⟨r₂'.val, hr2_mem⟩ : LabelSub A B) ∈ T0.nonTopRows := by
                    rw [hT0R, mem_rowSub_iff]; exact hr2B
                  rcases hrect with ⟨h11, h22, h12, h21⟩ | ⟨h11, h22, h12, h21⟩
                  · simp only [hr1_ne, hr2_ne, hc1_mem, hc2_mem, ↓reduceDIte] at h11 h22 h12 h21
                    exact T0.no_forbidden_rect (some ⟨r₁'.val, hr1_mem⟩) (some ⟨r₂'.val, hr2_mem⟩)
                      ⟨c₁.val, hc1_mem⟩ ⟨c₂.val, hc2_mem⟩
                      ⟨hc1_notR, hr1T0, hc11.2.2⟩ ⟨hc2_notR, hr1T0, hc12.2.2⟩
                      ⟨hc1_notR, hr2T0, hc21.2.2⟩ ⟨hc2_notR, hr2T0, hc22.2.2⟩
                      hrl hcl (Or.inl ⟨h11, h22, h12, h21⟩)
                  · simp only [hr1_ne, hr2_ne, hc1_mem, hc2_mem, ↓reduceDIte] at h11 h22 h12 h21
                    exact T0.no_forbidden_rect (some ⟨r₁'.val, hr1_mem⟩) (some ⟨r₂'.val, hr2_mem⟩)
                      ⟨c₁.val, hc1_mem⟩ ⟨c₂.val, hc2_mem⟩
                      ⟨hc1_notR, hr1T0, hc11.2.2⟩ ⟨hc2_notR, hr1T0, hc12.2.2⟩
                      ⟨hc1_notR, hr2T0, hc21.2.2⟩ ⟨hc2_notR, hr2T0, hc22.2.2⟩
                      hrl hcl (Or.inr ⟨h11, h22, h12, h21⟩)
            entry_default := fun r c hnc => by
              cases r with
              | none =>
                have hcR : c ∈ rowSub A (insert d B) := by
                  by_contra hnot; exact hnc ⟨hnot, trivial⟩
                simp [hcR]
              | some r' =>
                by_cases hrd : r' = dHat
                · simp [hrd]
                · simp only [hrd, ↓reduceDIte]
                  split_ifs with hcm
                  · apply T0.entry_default
                    rintro ⟨hcNotR0, hrR0, hrc⟩
                    apply hnc
                    refine ⟨?_, ?_, hrc⟩
                    · rw [mem_rowSub_iff]; rw [hT0R, mem_rowSub_iff] at hcNotR0
                      exact fun h => hcNotR0 ((Finset.mem_insert.mp h).resolve_left
                        (fun heq => by
                          have hnotA : c.val ∉ A := fun hA => hdA (heq ▸ hA)
                          have hnotB : c.val ∉ B := fun hB => hdB (heq ▸ hB)
                          rcases Finset.mem_union.mp hcm with h1 | h2
                          · exact hnotA h1
                          · exact hnotB h2))
                    · rw [mem_rowSub_iff]; rw [hT0R, mem_rowSub_iff] at hrR0
                      exact Finset.mem_insert_of_mem hrR0
                  · rfl }
        ⟨T, rfl, by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rw [EWTableauOn.mem_allOneCols_iff] at hc
          obtain ⟨hcNotR, hall⟩ := hc
          have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj' c).mp hcNotR
          have hc_mem : c.val ∈ A ∪ B := Finset.mem_union_left B hcA
          have hc1 : (⟨c.val, hc_mem⟩ : LabelSub A B) ∈ T0.allOneCols := by
            rw [EWTableauOn.mem_allOneCols_iff]
            refine ⟨by rw [hT0R]; exact (not_mem_rowSub_iff hdisj _).mpr hcA, fun r hr hrc => ?_⟩
            rw [hT0R, mem_rowSub_iff] at hr
            let r' : LabelSub A (insert d B) := ⟨r.val, hsub_mem r⟩
            have hr'ne : r' ≠ dHat := fun h => hne_d r (congrArg Subtype.val h)
            have h1 := hall r' ((mem_rowSub_iff r').mpr (Finset.mem_insert_of_mem hr)) hrc
            simpa [T, hr'ne, hc_mem] using h1
          have hgt : dHat < c := hT0gt ⟨c.val, hc_mem⟩ hc1
          have h1 := hall dHat hd_R hgt
          simp [T] at h1,
        by
          ext r
          rw [EWTableauOn.mem_allZeroRows_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hrR, hall⟩
            by_contra hrd
            have hrB : r.val ∈ B :=
              (Finset.mem_insert.mp ((mem_rowSub_iff r).mp hrR)).resolve_left
                (fun h => hrd (Subtype.ext h))
            have hr_mem : r.val ∈ A ∪ B := Finset.mem_union_right A hrB
            have hnot0 : (⟨r.val, hr_mem⟩ : LabelSub A B) ∉ T0.allZeroRows := by
              rw [hT0W]; exact Finset.notMem_empty _
            rw [EWTableauOn.mem_allZeroRows_iff] at hnot0
            push Not at hnot0
            obtain ⟨c, hcNotR, hrc, hne0⟩ := hnot0 (by rw [hT0R, mem_rowSub_iff]; exact hrB)
            rw [hT0R] at hcNotR
            have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcNotR
            have h0 := hall ⟨c.val, hsub_mem c⟩ ((not_mem_rowSub_iff hdisj' _).mpr hcA) hrc
            simp only [T, hrd, ↓reduceDIte, c.property] at h0
            exact hne0 h0
          · rintro rfl
            exact ⟨hd_R, fun c _ _ => by simp [T]⟩⟩
      invFun := fun ⟨T, hTR, hTZ, hTW⟩ =>
        let T0 : EWTableauOn (LabelSub A B) :=
          { nonTopRows := rowSub A B
            entry := fun r c => T.entry (r.map (fun x => ⟨x.val, hsub_mem x⟩)) ⟨c.val, hsub_mem c⟩
            top_row_ones := fun c hc => by
              have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hc
              exact T.top_row_ones ⟨c.val, hsub_mem c⟩
                (hTR.symm ▸ (not_mem_rowSub_iff hdisj' _).mpr hcA)
            nonTop_row_has_zero := fun r hr => by
              have hrB : r.val ∈ B := (mem_rowSub_iff r).mp hr
              have hrTR : (⟨r.val, hsub_mem r⟩ : LabelSub A (insert d B)) ∈ T.nonTopRows := by
                rw [hTR, mem_rowSub_iff]; exact Finset.mem_insert_of_mem hrB
              obtain ⟨c, hcNotR, hrc, h0⟩ := T.nonTop_row_has_zero ⟨r.val, hsub_mem r⟩ hrTR
              rw [hTR] at hcNotR
              have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj' c).mp hcNotR
              exact ⟨⟨c.val, Finset.mem_union_left B hcA⟩,
                (not_mem_rowSub_iff hdisj _).mpr hcA, hrc, h0⟩
            no_forbidden_rect := fun r₁ r₂ c₁ c₂ hc11 hc12 hc21 hc22 hrl hcl => by
              have hcell : ∀ r c, isCell (rowSub A B) r c →
                  isCell T.nonTopRows (r.map (fun x => ⟨x.val, hsub_mem x⟩)) ⟨c.val, hsub_mem c⟩ := by
                intro r c ⟨hc, hr⟩
                have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hc
                refine ⟨hTR.symm ▸ (not_mem_rowSub_iff hdisj' _).mpr hcA, ?_⟩
                cases r with
                | none => trivial
                | some r' =>
                  exact ⟨hTR.symm ▸ (mem_rowSub_iff _).mpr (Finset.mem_insert_of_mem ((mem_rowSub_iff r').mp hr.1)), hr.2⟩
              have hrl' : rowLt (r₁.map (fun x : LabelSub A B => (⟨x.val, hsub_mem x⟩ : LabelSub A (insert d B))))
                  (r₂.map (fun x : LabelSub A B => (⟨x.val, hsub_mem x⟩ : LabelSub A (insert d B)))) := by
                cases r₁ <;> cases r₂ <;> simp only [Option.map, rowLt] at hrl ⊢
                exact hrl
              exact T.no_forbidden_rect _ _ _ _ (hcell _ _ hc11) (hcell _ _ hc12)
                (hcell _ _ hc21) (hcell _ _ hc22) hrl' hcl
            entry_default := fun r c hnc => by
              apply T.entry_default
              intro hc
              apply hnc
              refine ⟨?_, ?_⟩
              · rw [mem_rowSub_iff]
                have := hTR ▸ hc.1
                rw [mem_rowSub_iff] at this
                exact fun h => this (Finset.mem_insert_of_mem h)
              · cases r with
                | none => trivial
                | some r' =>
                  have hr1 := hTR ▸ hc.2.1
                  rw [mem_rowSub_iff] at hr1
                  exact ⟨(mem_rowSub_iff r').mpr ((Finset.mem_insert.mp hr1).resolve_left (hne_d r')), hc.2.2⟩ }
        ⟨T0, rfl, by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          rw [EWTableauOn.mem_allZeroRows_iff] at hr
          have hrB : r.val ∈ B := (mem_rowSub_iff r).mp hr.1
          have hr0 : (⟨r.val, hsub_mem r⟩ : LabelSub A (insert d B)) ∈ T.allZeroRows := by
            rw [EWTableauOn.mem_allZeroRows_iff]
            refine ⟨hTR.symm ▸ (mem_rowSub_iff _).mpr (Finset.mem_insert_of_mem hrB),
              fun c hcNotR hrc => ?_⟩
            rw [hTR] at hcNotR
            have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj' c).mp hcNotR
            exact hr.2 ⟨c.val, Finset.mem_union_left B hcA⟩ ((not_mem_rowSub_iff hdisj _).mpr hcA) hrc
          rw [hTW, Finset.mem_singleton] at hr0
          exact hne_d r (congrArg Subtype.val hr0),
        fun a ha => by
          rw [EWTableauOn.mem_allOneCols_iff] at ha
          have haA : a.val ∈ A := (not_mem_rowSub_iff hdisj a).mp ha.1
          have haNot1 : (⟨a.val, hsub_mem a⟩ : LabelSub A (insert d B)) ∉ T.allOneCols := by
            rw [hTZ]; exact Finset.notMem_empty _
          rw [EWTableauOn.mem_allOneCols_iff] at haNot1
          push Not at haNot1
          obtain ⟨r, hrR, hra, hne1⟩ :=
            haNot1 (by rw [hTR]; exact (not_mem_rowSub_iff hdisj' _).mpr haA)
          by_cases hrd : r = dHat
          · subst hrd; exact hra
          · exfalso
            rw [hTR, mem_rowSub_iff] at hrR
            have hrB : r.val ∈ B := (Finset.mem_insert.mp hrR).resolve_left (fun h => hrd (Subtype.ext h))
            have h1 := ha.2 ⟨r.val, Finset.mem_union_right A hrB⟩ ((mem_rowSub_iff _).mpr hrB) hra
            exact hne1 h1⟩
      left_inv := fun ⟨T0, hT0R, _, _⟩ => by
        apply Subtype.ext
        refine EWTableauOn.ext (by simp [hT0R]) ?_
        intro r c hcell
        cases r with
        | none =>
          simp only [isCell] at hcell
          have hcA : c.val ∈ A := (not_mem_rowSub_iff hdisj c).mp hcell.1
          have hcNotR' : (⟨c.val, hsub_mem c⟩ : LabelSub A (insert d B)) ∉ rowSub A (insert d B) :=
            (not_mem_rowSub_iff hdisj' _).mpr hcA
          simp only [Option.map, hcNotR', not_false_eq_true, ↓reduceIte]
          exact (T0.top_row_ones c (hT0R.symm ▸ hcell.1)).symm
        | some r' =>
          have hrne : (⟨r'.val, hsub_mem r'⟩ : LabelSub A (insert d B)) ≠ dHat :=
            fun h => hne_d r' (congrArg Subtype.val h)
          simp [hrne, c.property]
      right_inv := fun ⟨T, hTR, _, hTW⟩ => by
        apply Subtype.ext
        refine EWTableauOn.ext (by simp [hTR]) ?_
        intro r c hcell
        cases r with
        | none =>
          simp only [isCell] at hcell
          simp only [hcell.1, not_false_eq_true, ↓reduceIte]
          exact (T.top_row_ones c (hTR.symm ▸ hcell.1)).symm
        | some r' =>
          simp only [isCell] at hcell
          by_cases hrd : r' = dHat
          · subst hrd
            simp only [↓reduceDIte]
            have hd0 : dHat ∈ T.allZeroRows := hTW.symm ▸ Finset.mem_singleton_self dHat
            exact (((EWTableauOn.mem_allZeroRows_iff T dHat).mp hd0).2 c (hTR.symm ▸ hcell.1) hcell.2.2).symm
          · have hc_mem : c.val ∈ A ∪ B :=
              Finset.mem_union_left B ((not_mem_rowSub_iff hdisj' c).mp hcell.1)
            simp [hrd, hc_mem] }

/-- **Step 4 Term-by-Term Identity:** for every `d ∉ A ∪ B` (when `Fin.last m ∈ A`),
`c1Count A B d + c2Count A B d = derCount (insert d A') B + derCount A' (insert d B) + derCount A' B`.
Proved unconditionally from `greene_zaslavsky_unique_source_sink` and `unique_source_sink_nonadj_dom`. -/
theorem step4_term_identity {m : ℕ} {A B : Finset (Fin (m + 1))} (hdisj : Disjoint A B)
    (hlast : Fin.last m ∈ A) {d : Fin (m + 1)} (hd : d ∈ (A ∪ B)ᶜ) :
    c1Count A B d + c2Count A B d =
      derCount (insert d (A.erase (Fin.last m))) B +
      derCount (A.erase (Fin.last m)) (insert d B) +
      derCount (A.erase (Fin.last m)) B := by
  classical
  let A' := A.erase (Fin.last m)
  have hdNotA : d ∉ A := fun h => (Finset.mem_compl.mp hd) (Finset.mem_union_left B h)
  have hdNotB : d ∉ B := fun h => (Finset.mem_compl.mp hd) (Finset.mem_union_right A h)
  have hdNotA' : d ∉ A' := fun h => hdNotA (Finset.mem_of_mem_erase h)
  have hd_ne_last : d ≠ Fin.last m := fun h => hdNotA (h ▸ hlast)
  have hlast_notA' : Fin.last m ∉ A' := Finset.notMem_erase _ _
  have hlast_notB : Fin.last m ∉ B := Finset.disjoint_left.mp hdisj hlast
  have hlast_not_insA' : Fin.last m ∉ insert d A' := by
    rw [Finset.mem_insert, not_or]; exact ⟨hd_ne_last.symm, hlast_notA'⟩
  have hlast_not_insB : Fin.last m ∉ insert d B := by
    rw [Finset.mem_insert, not_or]; exact ⟨hd_ne_last.symm, hlast_notB⟩
  have hdisj0 : Disjoint A' B := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj
  have hdisj1 : Disjoint (insert d A') B := Finset.disjoint_insert_left.mpr ⟨hdNotB, hdisj0⟩
  have hdisj2 : Disjoint A' (insert d B) := Finset.disjoint_insert_right.mpr ⟨hdNotA', hdisj0⟩
  have hdisj_A_insB : Disjoint A (insert d B) := Finset.disjoint_insert_right.mpr ⟨hdNotA, hdisj⟩
  have hdisj_insA_B : Disjoint (insert d A) B := Finset.disjoint_insert_left.mpr ⟨hdNotB, hdisj⟩
  have hins_last_A' : insert (Fin.last m) A' = A := Finset.insert_erase hlast
  have hins_last_dA' : insert (Fin.last m) (insert d A') = insert d A := by
    rw [Finset.insert_comm, hins_last_A']
  -- Step 4a: prove `c2Count A B d = derCount (insert d A') B` via `G2 = ferrersG (insert d A) B`
  have hc2_eq : (c2Count A B d : ℤ) = (derCount (insert d A') B : ℤ) := by
    rw [c2Count_eq_bipolarCount hdisj hdNotA hdNotB,
      derCount_eq_bipolarCount_last hdisj1 hlast_not_insA' hlast_notB]
    obtain ⟨hconn2, hcard2⟩ :=
      ferrersGraphOn_connected_of_last_col hdisj_insA_B (Finset.mem_insert_of_mem hlast)
    have hadj_d : (ferrersG (insert d A) B).Adj
        (some ⟨d, Finset.mem_union_left B (Finset.mem_insert_self d A)⟩) none := by
      have hnotR : (⟨d, Finset.mem_union_left B (Finset.mem_insert_self d A)⟩ : LabelSub (insert d A) B) ∉
          rowSub (insert d A) B := (not_mem_rowSub_iff hdisj_insA_B _).mpr (Finset.mem_insert_self d A)
      simp [ferrersG, ferrersGraphOn, hnotR]
    have hadj_last : (ferrersG (insert (Fin.last m) (insert d A')) B).Adj
        (some ⟨Fin.last m, Finset.mem_union_left B (Finset.mem_insert_self _ _)⟩) none := by
      have hdisj_l : Disjoint (insert (Fin.last m) (insert d A')) B := by
        rw [hins_last_dA']; exact hdisj_insA_B
      have hnotR : (⟨Fin.last m, Finset.mem_union_left B (Finset.mem_insert_self _ _)⟩ :
          LabelSub (insert (Fin.last m) (insert d A')) B) ∉ rowSub (insert (Fin.last m) (insert d A')) B :=
        (not_mem_rowSub_iff hdisj_l _).mpr (Finset.mem_insert_self _ _)
      simp [ferrersG, ferrersGraphOn, hnotR]
    obtain ⟨hconn2', hcard2'⟩ := by
      have hdisj_l : Disjoint (insert (Fin.last m) (insert d A')) B := by
        rw [hins_last_dA']; exact hdisj_insA_B
      exact ferrersGraphOn_connected_of_last_col hdisj_l (Finset.mem_insert_self _ _)
    rw [greene_zaslavsky_unique_source_sink _ (ferrersG (insert d A) B) rfl hconn2 hcard2 hadj_d,
      greene_zaslavsky_unique_source_sink _ (ferrersG (insert (Fin.last m) (insert d A')) B) rfl
        hconn2' hcard2' hadj_last]
    apply betaInv_congr
    have heq_set : ∀ x : Fin (m + 1), x ∈ insert d A ∪ B ↔ x ∈ insert (Fin.last m) (insert d A') ∪ B := by
      rw [hins_last_dA']; intro _; exact Iff.rfl
    exact
      { toEquiv := Equiv.optionCongr
          { toFun := fun x => ⟨x.val, (heq_set x.val).mp x.property⟩
            invFun := fun x => ⟨x.val, (heq_set x.val).mpr x.property⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
        map_rel_iff' := by
          intro a b
          cases a <;> cases b <;> simp [ferrersG, ferrersGraphOn, rowSub] }
  -- Step 4b: prove `c1Count A B d = derCount A' (insert d B) + derCount A' B` via `G1` & `G0`
  have hc1_eq : (c1Count A B d : ℤ) = (derCount A' (insert d B) : ℤ) + (derCount A' B : ℤ) := by
    rw [c1Count_eq_bipolarCount hdisj hlast hdNotA hdNotB,
      derCount_eq_bipolarCount_last hdisj2 hlast_notA' hlast_not_insB,
      derCount_eq_bipolarCount_last hdisj0 hlast_notA' hlast_notB]
    obtain ⟨hconn1, hcard1⟩ := ferrersGraphOn_connected_of_last_col hdisj_A_insB hlast
    obtain ⟨hconn0, hcard0⟩ := ferrersGraphOn_connected_of_last_col hdisj hlast
    let dHat : LabelSub A (insert d B) :=
      ⟨d, Finset.mem_union_right A (Finset.mem_insert_self d B)⟩
    have hdHat_R : dHat ∈ rowSub A (insert d B) := (mem_rowSub_iff dHat).mpr (Finset.mem_insert_self d B)
    have hnot_adj : ¬ (ferrersG A (insert d B)).Adj (some dHat) none := by
      simp [ferrersG, ferrersGraphOn, hdHat_R]
    have hd_nbr : ∃ w, (ferrersG A (insert d B)).Adj (some dHat) w := by
      let cLast : LabelSub A (insert d B) := ⟨Fin.last m, Finset.mem_union_left _ hlast⟩
      have hcLast : cLast ∉ rowSub A (insert d B) := (not_mem_rowSub_iff hdisj_A_insB cLast).mpr hlast
      have hlt : dHat < cLast := show d < Fin.last m from lt_of_le_of_ne (Fin.le_last d) hd_ne_last
      exact ⟨some cLast, by simp [ferrersG, ferrersGraphOn, hdHat_R, hcLast, hlt]⟩
    have hdom : ∀ w, (ferrersG A (insert d B)).Adj (some dHat) w →
        (ferrersG A (insert d B)).Adj none w := by
      intro w hw
      cases w with
      | none => exact absurd hw hnot_adj
      | some c =>
        simp only [ferrersG, ferrersGraphOn] at hw ⊢
        rcases hw with ⟨_, hcNotR, _⟩ | ⟨hcR, hnotd, _⟩
        · exact hcNotR
        · exact absurd hdHat_R hnotd
    rw [unique_source_sink_nonadj_dom (ferrersG A (insert d B)) hconn1
        (Option.some_ne_none dHat) hnot_adj hd_nbr hdom]
    -- Identify `bipolarCount G1 (some last) none = betaInv G1`
    have hder1 : (bipolarCount (ferrersG (insert (Fin.last m) A') (insert d B))
        (some ⟨Fin.last m, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩) none : ℤ) =
        betaInv (ferrersG A (insert d B)) := by
      have hdisj_l : Disjoint (insert (Fin.last m) A') (insert d B) := by
        rw [hins_last_A']; exact hdisj_A_insB
      obtain ⟨hconn1', hcard1'⟩ := ferrersGraphOn_connected_of_last_col hdisj_l (Finset.mem_insert_self _ _)
      have hadj1' : (ferrersG (insert (Fin.last m) A') (insert d B)).Adj
          (some ⟨Fin.last m, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩) none := by
        have hnotR : (⟨Fin.last m, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩ :
            LabelSub (insert (Fin.last m) A') (insert d B)) ∉ rowSub (insert (Fin.last m) A') (insert d B) :=
          (not_mem_rowSub_iff hdisj_l _).mpr (Finset.mem_insert_self _ _)
        simp [ferrersG, ferrersGraphOn, hnotR]
      rw [greene_zaslavsky_unique_source_sink _ _ rfl hconn1' hcard1' hadj1']
      apply betaInv_congr
      have heq_set : ∀ x : Fin (m + 1), x ∈ insert (Fin.last m) A' ∪ insert d B ↔ x ∈ A ∪ insert d B := by
        rw [hins_last_A']; intro _; exact Iff.rfl
      exact
        { toEquiv := Equiv.optionCongr
            { toFun := fun x => ⟨x.val, (heq_set x.val).mp x.property⟩
              invFun := fun x => ⟨x.val, (heq_set x.val).mpr x.property⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          map_rel_iff' := by
            intro a b
            cases a <;> cases b <;> simp [ferrersG, ferrersGraphOn, rowSub] }
    -- Identify `bipolarCount G0 (some last) none = betaInv G0`
    have hder0 : (bipolarCount (ferrersG (insert (Fin.last m) A') B)
        (some ⟨Fin.last m, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩) none : ℤ) =
        betaInv (ferrersG A B) := by
      have hdisj_l : Disjoint (insert (Fin.last m) A') B := by
        rw [hins_last_A']; exact hdisj
      obtain ⟨hconn0', hcard0'⟩ := ferrersGraphOn_connected_of_last_col hdisj_l (Finset.mem_insert_self _ _)
      have hadj0' : (ferrersG (insert (Fin.last m) A') B).Adj
          (some ⟨Fin.last m, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩) none := by
        have hnotR : (⟨Fin.last m, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩ :
            LabelSub (insert (Fin.last m) A') B) ∉ rowSub (insert (Fin.last m) A') B :=
          (not_mem_rowSub_iff hdisj_l _).mpr (Finset.mem_insert_self _ _)
        simp [ferrersG, ferrersGraphOn, hnotR]
      rw [greene_zaslavsky_unique_source_sink _ _ rfl hconn0' hcard0' hadj0']
      apply betaInv_congr
      have heq_set : ∀ x : Fin (m + 1), x ∈ insert (Fin.last m) A' ∪ B ↔ x ∈ A ∪ B := by
        rw [hins_last_A']; intro _; exact Iff.rfl
      exact
        { toEquiv := Equiv.optionCongr
            { toFun := fun x => ⟨x.val, (heq_set x.val).mp x.property⟩
              invFun := fun x => ⟨x.val, (heq_set x.val).mpr x.property⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          map_rel_iff' := by
            intro a b
            cases a <;> cases b <;> simp [ferrersG, ferrersGraphOn, rowSub] }
    -- Identify `deleteVertex G1 (some dHat) ≃g G0`
    have hdel_iso : betaInv (deleteVertex (ferrersG A (insert d B)) (some dHat)) =
        betaInv (ferrersG A B) := by
      apply betaInv_congr
      have hmem_iff : ∀ x : LabelSub A (insert d B), x ≠ dHat → x.val ∈ A ∪ B := fun x hne => by
        rcases Finset.mem_union.mp x.property with hA | hB
        · exact Finset.mem_union_left B hA
        · exact Finset.mem_union_right A ((Finset.mem_insert.mp hB).resolve_left (fun h => hne (Subtype.ext h)))
      have hsub_in : ∀ x : LabelSub A B, x.val ∈ A ∪ insert d B := fun x => by
        rcases Finset.mem_union.mp x.property with hA | hB
        · exact Finset.mem_union_left _ hA
        · exact Finset.mem_union_right A (Finset.mem_insert_of_mem hB)
      have hne_sub : ∀ x : LabelSub A B, (⟨x.val, hsub_in x⟩ : LabelSub A (insert d B)) ≠ dHat := fun x h => by
        have hv : x.val = d := congrArg Subtype.val h
        rcases Finset.mem_union.mp x.property with hA | hB
        · exact hdNotA (hv ▸ hA)
        · exact hdNotB (hv ▸ hB)
      exact
        { toEquiv :=
            { toFun := fun ⟨v, hv⟩ =>
                match v with
                | none => none
                | some x => some ⟨x.val, hmem_iff x (fun h => hv (congrArg some h))⟩
              invFun := fun v =>
                match v with
                | none => ⟨none, (Option.some_ne_none dHat).symm⟩
                | some x => ⟨some ⟨x.val, hsub_in x⟩, fun h => hne_sub x (Option.some.inj h)⟩
              left_inv := fun ⟨v, hv⟩ => by cases v <;> rfl
              right_inv := fun v => by cases v <;> rfl }
          map_rel_iff' := by
            intro ⟨a, ha⟩ ⟨b, hb⟩
            cases a with
            | none =>
              cases b with
              | none => simp [deleteVertex, ferrersG, ferrersGraphOn]
              | some y =>
                have hne : y.val ≠ d := fun h => hb (congrArg some (Subtype.ext h))
                simp [deleteVertex, ferrersG, ferrersGraphOn, rowSub, hne]
            | some x =>
              have hnex : x.val ≠ d := fun h => ha (congrArg some (Subtype.ext h))
              cases b with
              | none => simp [deleteVertex, ferrersG, ferrersGraphOn, rowSub, hnex]
              | some y =>
                have hney : y.val ≠ d := fun h => hb (congrArg some (Subtype.ext h))
                simp [deleteVertex, ferrersG, ferrersGraphOn, rowSub, hnex, hney] }
    rw [hder1, hder0, hdel_iso]
  dsimp only [A'] at hc1_eq hc2_eq
  omega

/-! ## Section 5: Headline Theorems (R23-2-2) & Concrete Pure-Kernel Sanity Checks -/

/-- **Headline Theorem (R23-2-2 Set-Valued `(A, B)` Law — 100% Unconditional):**
For every `n ≥ 1` and every pair of disjoint subsets `A, B ⊆ Fin n`, the number of EW-tableaux
of size `n` with `XSet T = A` (columns containing `0`) and `YSet T = B` (non-top rows containing
`1`) equals the number of permutations `s ∈ S_n` with `ascentTops s = A` and
`bigDescentBottoms s = B`. -/
theorem r23_2_2_set_valued_law (n : ℕ) (hn : 1 ≤ n) (A B : Finset (Fin n)) (hdisj : Disjoint A B) :
    Fintype.card { T : EWTableau n // XSet T = A ∧ YSet T = B } =
    Fintype.card { s : Equiv.Perm (Fin n) // ascentTops s = A ∧ bigDescentBottoms s = B } := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  by_cases hlastB : Fin.last m ∈ B
  · rw [ew_count_last_mem_B hlastB, perm_count_last_mem_B hlastB]
  · by_cases hlastA : Fin.last m ∈ A
    · rw [ew_count_last_mem_A hdisj hlastA, perm_count_last_mem_A hdisj hlastA]
      apply Finset.sum_congr rfl
      intro d hd
      exact step4_term_identity hdisj hlastA hd
    · have hnotAB : Fin.last m ∉ A ∪ B := by
        rw [Finset.mem_union]; exact not_or.mpr ⟨hlastA, hlastB⟩
      rw [ew_count_last_mem_D hdisj hnotAB, perm_count_last_mem_D hdisj hlastA]

/-- **Count-Level Joint Distribution Law (`r23_2_2_count_law`):**
For every `n ≥ 1` and all `j, k : ℕ`, the joint distribution of `(colsWithZero.card, rowsWithOne.card)`
on `EWTableau n` equals the joint distribution of `(ascCount, bigDesCount)` on `Equiv.Perm (Fin n)`. -/
theorem r23_2_2_count_law (n : ℕ) (hn : 1 ≤ n) (j k : ℕ) :
    Fintype.card { T : EWTableau n // (XSet T).card = j ∧ (YSet T).card = k } =
    Fintype.card { s : Equiv.Perm (Fin n) // ascCount s = j ∧ bigDesCount s = k } := by
  classical
  let P := { p : Finset (Fin n) × Finset (Fin n) //
    Disjoint p.1 p.2 ∧ p.1.card = j ∧ p.2.card = k }
  have hL : Fintype.card { T : EWTableau n // (XSet T).card = j ∧ (YSet T).card = k } =
      ∑ p : P, Fintype.card { T : EWTableau n // XSet T = p.val.1 ∧ YSet T = p.val.2 } := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun ⟨T, hX, hY⟩ =>
          ⟨⟨(XSet T, YSet T), (ew_four_way_partition T).1, hX, hY⟩, ⟨T, rfl, rfl⟩⟩
        invFun := fun ⟨⟨⟨A, B⟩, _, hA, hB⟩, ⟨T, hTA, hTB⟩⟩ =>
          ⟨T, by dsimp only at hTA; rw [hTA]; exact hA, by dsimp only at hTB; rw [hTB]; exact hB⟩
        left_inv := fun ⟨T, _, _⟩ => rfl
        right_inv := fun ⟨⟨⟨A, B⟩, _, _, _⟩, ⟨T, hTA, hTB⟩⟩ => by
          dsimp only at hTA hTB
          refine Sigma.ext (Subtype.ext (Prod.ext hTA hTB)) ?_
          cases hTA; cases hTB; rfl }
  have hdisj_perm : ∀ s : Equiv.Perm (Fin n), Disjoint (ascentTops s) (bigDescentBottoms s) := by
    intro s
    rw [Finset.disjoint_left]
    intro y h1 h2
    rw [mem_ascentTops_iff] at h1
    rw [mem_bigDescentBottoms_iff] at h2
    have hlt : (s ⟨(s.symm y).val - 1, _⟩).val < y.val := h1.2
    have hge : y.val + 2 ≤ (s ⟨(s.symm y).val - 1, _⟩).val := h2.2
    omega
  have hR : Fintype.card { s : Equiv.Perm (Fin n) // ascCount s = j ∧ bigDesCount s = k } =
      ∑ p : P, Fintype.card { s : Equiv.Perm (Fin n) // ascentTops s = p.val.1 ∧ bigDescentBottoms s = p.val.2 } := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun ⟨s, hA, hB⟩ =>
          ⟨⟨(ascentTops s, bigDescentBottoms s), hdisj_perm s, hA, hB⟩, ⟨s, rfl, rfl⟩⟩
        invFun := fun ⟨⟨⟨A, B⟩, _, hA, hB⟩, ⟨s, hsA, hsB⟩⟩ =>
          ⟨s, by unfold ascCount; dsimp only at hsA; rw [hsA]; exact hA,
              by unfold bigDesCount; dsimp only at hsB; rw [hsB]; exact hB⟩
        left_inv := fun ⟨s, _, _⟩ => rfl
        right_inv := fun ⟨⟨⟨A, B⟩, _, _, _⟩, ⟨s, hsA, hsB⟩⟩ => by
          dsimp only at hsA hsB
          refine Sigma.ext (Subtype.ext (Prod.ext hsA hsB)) ?_
          cases hsA; cases hsB; rfl }
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro p _
  exact r23_2_2_set_valued_law n hn p.val.1 p.val.2 p.property.1

/-- **Permutation-Word Form of R23-2-2 (Gap 1 repair via `Ψ`):**
For every `n ≥ 1` and disjoint `A, B ⊆ Fin n`, permutations `π ∈ S_n` with
`univ \ (descentBottoms π ∪ rtlMinima π) = A` and `descentBottoms π \ rtlMaxima π = B`
are equinumerous with permutations `s ∈ S_n` having `ascentTops s = A` and `bigDescentBottoms s = B`. -/
theorem r23_2_2_perm_word_law (n : ℕ) (hn : 1 ≤ n) (A B : Finset (Fin n)) (hdisj : Disjoint A B) :
    Fintype.card { π : Equiv.Perm (Fin n) //
      Finset.univ \ (descentBottoms π ∪ rtlMinima π) = A ∧
      descentBottoms π \ rtlMaxima π = B } =
    Fintype.card { s : Equiv.Perm (Fin n) // ascentTops s = A ∧ bigDescentBottoms s = B } := by
  rw [← r23_2_2_set_valued_law n hn A B hdisj]
  refine Fintype.card_congr
    { toFun := fun ⟨π, hA, hB⟩ =>
        ⟨(Psi n).symm π, by
          have h1 := psi_colsWithZero_eq ((Psi n).symm π)
          have h2 := psi_rowsWithOne_eq ((Psi n).symm π)
          simp only [Equiv.apply_symm_apply] at h1 h2
          exact ⟨h1.trans hA, h2.trans hB⟩⟩
      invFun := fun ⟨T, hA, hB⟩ =>
        ⟨Psi n T, (psi_colsWithZero_eq T).symm.trans hA, (psi_rowsWithOne_eq T).symm.trans hB⟩
      left_inv := fun ⟨π, _, _⟩ => Subtype.ext ((Psi n).apply_symm_apply π)
      right_inv := fun ⟨T, _, _⟩ => Subtype.ext ((Psi n).symm_apply_apply T) }

/-! ### Pure-Kernel Concrete Sanity Checks (`n = 1, 2, 3, 4`) -/

theorem sanity_card_ewTableau_1_2_3_4 :
    Fintype.card (EWTableau 1) = 1 ∧
    Fintype.card (EWTableau 2) = 2 ∧
    Fintype.card (EWTableau 3) = 6 ∧
    Fintype.card (EWTableau 4) = 24 := by
  simp [card_ewTableau, Nat.factorial]

theorem sanity_conjecture53_n3 :
    Fintype.card { T : EWTableau 3 // T.colsWithZero.card = 0 } = 1 ∧
    Fintype.card { T : EWTableau 3 // T.colsWithZero.card = 1 } = 4 ∧
    Fintype.card { T : EWTableau 3 // T.colsWithZero.card = 2 } = 1 := by
  rw [conjecture53_all_n 3 (by decide) 0,
      conjecture53_all_n 3 (by decide) 1,
      conjecture53_all_n 3 (by decide) 2]
  decide

theorem sanity_conjecture53_n4 :
    Fintype.card { T : EWTableau 4 // T.colsWithZero.card = 0 } = 1 ∧
    Fintype.card { T : EWTableau 4 // T.colsWithZero.card = 1 } = 11 ∧
    Fintype.card { T : EWTableau 4 // T.colsWithZero.card = 2 } = 11 ∧
    Fintype.card { T : EWTableau 4 // T.colsWithZero.card = 3 } = 1 := by
  rw [conjecture53_all_n 4 (by decide) 0,
      conjecture53_all_n 4 (by decide) 1,
      conjecture53_all_n 4 (by decide) 2,
      conjecture53_all_n 4 (by decide) 3]
  decide

/-- Non-vacuity witness at `n = 3`: for `A = {2}` and `B = {0}`, there is at least one EW-tableau
(in fact, witness `s = [1, 2, 0]` proves exact count ≥ 1 via `r23_2_2_set_valued_law`). -/
theorem sanity_r23_2_2_n3_nonvacuous :
    0 < Fintype.card { T : EWTableau 3 // XSet T = {⟨2, by decide⟩} ∧ YSet T = {⟨0, by decide⟩} } := by
  let A3 : Finset (Fin 3) := {⟨2, by decide⟩}
  let B3 : Finset (Fin 3) := {⟨0, by decide⟩}
  have hdisj : Disjoint A3 B3 := by decide
  change 0 < Fintype.card { T : EWTableau 3 // XSet T = A3 ∧ YSet T = B3 }
  rw [r23_2_2_set_valued_law 3 (by decide) A3 B3 hdisj]
  rw [Fintype.card_pos_iff]
  let s : Equiv.Perm (Fin 3) :=
    { toFun := fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩
      invFun := fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  refine ⟨⟨s, ?_, ?_⟩⟩
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide

/-- Non-vacuity witness at `n = 4`: for `A = {2, 3}` and `B = {0}`, `s = [1, 2, 3, 0]` proves
strictly positive count on `EWTableau 4` via `r23_2_2_set_valued_law`. -/
theorem sanity_r23_2_2_n4_nonvacuous :
    0 < Fintype.card { T : EWTableau 4 //
      XSet T = {⟨2, by decide⟩, ⟨3, by decide⟩} ∧ YSet T = {⟨0, by decide⟩} } := by
  let A4 : Finset (Fin 4) := {⟨2, by decide⟩, ⟨3, by decide⟩}
  let B4 : Finset (Fin 4) := {⟨0, by decide⟩}
  have hdisj : Disjoint A4 B4 := by decide
  change 0 < Fintype.card { T : EWTableau 4 // XSet T = A4 ∧ YSet T = B4 }
  rw [r23_2_2_set_valued_law 4 (by decide) A4 B4 hdisj]
  rw [Fintype.card_pos_iff]
  let s : Equiv.Perm (Fin 4) :=
    { toFun := fun i => match i with
        | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩
        | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩
      invFun := fun i => match i with
        | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩
        | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  refine ⟨⟨s, ?_, ?_⟩⟩
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide

end EwTableauxEulerian
