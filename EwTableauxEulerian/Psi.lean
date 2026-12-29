/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EwTableauxEulerian.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.OfFn

public import Mathlib.Tactic.Push

/-!
# Direct Bijection `Ψ : EWTableau n ≃ Equiv.Perm (Fin n)` (`EwTableauxEulerian.Psi`)

Self-contained, pure-kernel formalization of the peeling bijection `Ψ` from
Selig–Smith–Steingrímsson (Electron. J. Combin. 25(3) (2018) #P3.14, Definition 7,
Lemma 10, Propositions 11–12, Corollary 14), including direct surjectivity without any
external count (repairing the printed Lemma 1.3 citation slip):

- Permutation word statistics on `Equiv.Perm (Fin n)`:
  `descentBottoms`, `ascentTops`, `bigDescentBottoms`, `rtlMinima`, `rtlMaxima`.
- Alternating 1-free column / 0-free row peeling `psiStep`, `psiList`, `psiFun`.
- Direct inverse filling `psiInvFun`.
- `(F1)` `Psi : EWTableau n ≃ Equiv.Perm (Fin n)` and `card_ewTableau`.
- `(F2)` `psi_nonTopRows`: `T.nonTopRows = descentBottoms (Psi T)`.
- `(F3)` `psi_cell_one_iff`: for `r ∈ T.nonTopRows`, `c ∉ T.nonTopRows`, `r < c`,
  `T.entry (some r) c = 1 ↔ (Psi T).symm r < (Psi T).symm c`.
- Word characterizations of `colsWithZero` and `rowsWithOne`:
  `psi_colsWithZero_eq`, `psi_allOneCols_eq`, `psi_rowsWithOne_eq`.
-/

@[expose] public section

namespace EwTableauxEulerian

open Finset

/-! ## Section 1: Permutation Word Statistics on `Equiv.Perm (Fin n)` -/

/-- Descent bottoms of a permutation `π` read as the word `π 0, π 1, ..., π (n - 1)`:
letters `π (i + 1)` with `π (i + 1) < π i`. -/
def descentBottoms {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun b =>
    ∃ i : Fin n, ∃ hi : i.val + 1 < n, π ⟨i.val + 1, hi⟩ = b ∧ b < π i)

/-- Ascent tops of a permutation `π`: letters `π (i + 1)` with `π i < π (i + 1)`. -/
def ascentTops {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun b =>
    ∃ i : Fin n, ∃ hi : i.val + 1 < n, π ⟨i.val + 1, hi⟩ = b ∧ π i < b)

/-- Big-descent bottoms of a permutation `π`: letters `π (i + 1)` with `π (i + 1) + 2 ≤ π i`. -/
def bigDescentBottoms {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun b =>
    ∃ i : Fin n, ∃ hi : i.val + 1 < n, π ⟨i.val + 1, hi⟩ = b ∧ b.val + 2 ≤ (π i).val)

/-- Right-to-left minima of `π`: letters `c` smaller than every letter to their right. -/
def rtlMinima {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun c => ∀ j : Fin n, π.symm c < j → c < π j)

/-- Right-to-left maxima of `π`: letters `r` larger than every letter to their right. -/
def rtlMaxima {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun r => ∀ j : Fin n, π.symm r < j → π j < r)

theorem mem_descentBottoms_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (b : Fin n) :
    b ∈ descentBottoms π ↔
      ∃ h : 0 < (π.symm b).val, b < π ⟨(π.symm b).val - 1, by omega⟩ := by
  simp only [descentBottoms, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, heq, hlt⟩
    have hpos : π.symm b = ⟨i.val + 1, hi⟩ := by
      rw [← heq, Equiv.symm_apply_apply]
    have h0 : 0 < (π.symm b).val := by rw [hpos]; simp
    refine ⟨h0, ?_⟩
    have hprev : (⟨(π.symm b).val - 1, by omega⟩ : Fin n) = i := by
      ext; dsimp only; rw [hpos]; simp
    rwa [hprev]
  · rintro ⟨h0, hlt⟩
    let i : Fin n := ⟨(π.symm b).val - 1, by omega⟩
    have hi : i.val + 1 < n := by
      dsimp [i]
      have := (π.symm b).isLt
      omega
    refine ⟨i, hi, ?_, hlt⟩
    have heq : (⟨i.val + 1, hi⟩ : Fin n) = π.symm b := by
      ext; dsimp [i]; omega
    rw [heq, Equiv.apply_symm_apply]

theorem mem_ascentTops_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (b : Fin n) :
    b ∈ ascentTops π ↔
      ∃ h : 0 < (π.symm b).val, π ⟨(π.symm b).val - 1, by omega⟩ < b := by
  simp only [ascentTops, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, heq, hlt⟩
    have hpos : π.symm b = ⟨i.val + 1, hi⟩ := by
      rw [← heq, Equiv.symm_apply_apply]
    have h0 : 0 < (π.symm b).val := by rw [hpos]; simp
    refine ⟨h0, ?_⟩
    have hprev : (⟨(π.symm b).val - 1, by omega⟩ : Fin n) = i := by
      ext; dsimp only; rw [hpos]; simp
    rwa [hprev]
  · rintro ⟨h0, hlt⟩
    let i : Fin n := ⟨(π.symm b).val - 1, by omega⟩
    have hi : i.val + 1 < n := by
      dsimp [i]
      have := (π.symm b).isLt
      omega
    refine ⟨i, hi, ?_, hlt⟩
    have heq : (⟨i.val + 1, hi⟩ : Fin n) = π.symm b := by
      ext; dsimp [i]; omega
    rw [heq, Equiv.apply_symm_apply]

theorem mem_bigDescentBottoms_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (b : Fin n) :
    b ∈ bigDescentBottoms π ↔
      ∃ h : 0 < (π.symm b).val, b.val + 2 ≤ (π ⟨(π.symm b).val - 1, by omega⟩).val := by
  simp only [bigDescentBottoms, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, heq, hle⟩
    have hpos : π.symm b = ⟨i.val + 1, hi⟩ := by
      rw [← heq, Equiv.symm_apply_apply]
    have h0 : 0 < (π.symm b).val := by rw [hpos]; simp
    refine ⟨h0, ?_⟩
    have hprev : (⟨(π.symm b).val - 1, by omega⟩ : Fin n) = i := by
      ext; dsimp only; rw [hpos]; simp
    rwa [hprev]
  · rintro ⟨h0, hle⟩
    let i : Fin n := ⟨(π.symm b).val - 1, by omega⟩
    have hi : i.val + 1 < n := by
      dsimp [i]
      have := (π.symm b).isLt
      omega
    refine ⟨i, hi, ?_, hle⟩
    have heq : (⟨i.val + 1, hi⟩ : Fin n) = π.symm b := by
      ext; dsimp [i]; omega
    rw [heq, Equiv.apply_symm_apply]

theorem mem_rtlMinima_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin n) :
    c ∈ rtlMinima π ↔ ∀ j : Fin n, π.symm c < j → c < π j := by
  simp [rtlMinima]

theorem mem_rtlMaxima_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (r : Fin n) :
    r ∈ rtlMaxima π ↔ ∀ j : Fin n, π.symm r < j → π j < r := by
  simp [rtlMaxima]

theorem first_not_mem_descentBottoms {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n) :
    π ⟨0, hn⟩ ∉ descentBottoms π := by
  rw [mem_descentBottoms_iff]
  rintro ⟨h0, _⟩
  simp at h0

theorem succ_mem_descentBottoms_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin n) (hi : i.val + 1 < n) :
    π ⟨i.val + 1, hi⟩ ∈ descentBottoms π ↔ π ⟨i.val + 1, hi⟩ < π i := by
  rw [mem_descentBottoms_iff]
  have hsym : π.symm (π ⟨i.val + 1, hi⟩) = ⟨i.val + 1, hi⟩ := Equiv.symm_apply_apply π _
  constructor
  · rintro ⟨_, hlt⟩
    have hprev : (⟨(π.symm (π ⟨i.val + 1, hi⟩)).val - 1, by omega⟩ : Fin n) = i := by
      ext; dsimp only; rw [hsym]; simp
    rwa [hprev] at hlt
  · intro hlt
    refine ⟨by rw [hsym]; simp, ?_⟩
    have hprev : (⟨(π.symm (π ⟨i.val + 1, hi⟩)).val - 1, by omega⟩ : Fin n) = i := by
      ext; dsimp only; rw [hsym]; simp
    rwa [hprev]

theorem succ_not_mem_descentBottoms_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin n) (hi : i.val + 1 < n) :
    π ⟨i.val + 1, hi⟩ ∉ descentBottoms π ↔ π i < π ⟨i.val + 1, hi⟩ := by
  rw [succ_mem_descentBottoms_iff]
  have hne : π ⟨i.val + 1, hi⟩ ≠ π i := by
    intro h
    have hval := congrArg Fin.val (π.injective h)
    simp at hval
  constructor
  · intro hnot
    exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  · intro hlt
    exact not_lt.mpr (le_of_lt hlt)

theorem disjoint_ascentTops_bigDescentBottoms {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Disjoint (ascentTops π) (bigDescentBottoms π) := by
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  rw [mem_ascentTops_iff] at hb1
  rw [mem_bigDescentBottoms_iff] at hb2
  obtain ⟨_, hlt⟩ := hb1
  obtain ⟨_, hle⟩ := hb2
  have : (π ⟨(π.symm b).val - 1, by omega⟩).val < b.val := hlt
  omega

/-! ## Section 2: Alternating 1-Free Column / 0-Free Row Peeling (`Psi`) -/

/-- Remaining columns in `S` containing no `1` in any remaining non-top row of `S`. -/
def freeCols {n : ℕ} (T : EWTableau n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun c => c ∉ T.nonTopRows ∧ ∀ r ∈ S, r ∈ T.nonTopRows → r < c → T.entry (some r) c = 0)

/-- Remaining non-top rows in `S` containing no `0` in any remaining column of `S`. -/
def freeRows {n : ℕ} (T : EWTableau n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun r => r ∈ T.nonTopRows ∧ ∀ c ∈ S, c ∉ T.nonTopRows → r < c → T.entry (some r) c = 1)

theorem freeCols_subset {n : ℕ} (T : EWTableau n) (S : Finset (Fin n)) :
    freeCols T S ⊆ S := Finset.filter_subset _ _

theorem freeRows_subset {n : ℕ} (T : EWTableau n) (S : Finset (Fin n)) :
    freeRows T S ⊆ S := Finset.filter_subset _ _

theorem mem_freeCols_iff {n : ℕ} (T : EWTableau n) (S : Finset (Fin n)) (c : Fin n) :
    c ∈ freeCols T S ↔
      c ∈ S ∧ c ∉ T.nonTopRows ∧ ∀ r ∈ S, r ∈ T.nonTopRows → r < c → T.entry (some r) c = 0 := by
  simp [freeCols]

theorem mem_freeRows_iff {n : ℕ} (T : EWTableau n) (S : Finset (Fin n)) (r : Fin n) :
    r ∈ freeRows T S ↔
      r ∈ S ∧ r ∈ T.nonTopRows ∧ ∀ c ∈ S, c ∉ T.nonTopRows → r < c → T.entry (some r) c = 1 := by
  simp [freeRows]

/-- Turn invariant for the alternating peeling algorithm:
- on a column turn (`colTurn = true`), no remaining row is 0-free;
- on a row turn (`colTurn = false`), no remaining column is 1-free. -/
def ValidState {n : ℕ} (T : EWTableau n) (colTurn : Bool) (S : Finset (Fin n)) : Prop :=
  if colTurn then freeRows T S = ∅ else freeCols T S = ∅

theorem validState_univ {n : ℕ} (T : EWTableau n) : ValidState T true Finset.univ := by
  simp only [ValidState, ↓reduceIte, Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_freeRows_iff] at hr
  obtain ⟨_, hrR, hall⟩ := hr
  obtain ⟨c, hc, hrc, h0⟩ := T.nonTop_row_has_zero r hrR
  have h1 := hall c (Finset.mem_univ c) hc hrc
  rw [h0] at h1
  exact absurd h1 (by decide)

private theorem exists_freeCol_or_freeRow {n : ℕ} (T : EWTableau n)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    (freeCols T S).Nonempty ∨ (freeRows T S).Nonempty := by
  let Sopt : Finset (Option (Fin n)) := S.image some
  have hSopt : Sopt.Nonempty := hS.image some
  obtain ⟨v, hvS, hsink⟩ :=
    Orientation.exists_sink_in_finset (ewToOrientation T) (ewToOrientation_isAcyclic T) Sopt hSopt
  obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hvS
  by_cases hxR : x ∈ T.nonTopRows
  · refine Or.inr ⟨x, (mem_freeRows_iff T S x).mpr ⟨hxS, hxR, fun c hcS hcR hxc => ?_⟩⟩
    have h0 := hsink (some c) (Finset.mem_image.mpr ⟨c, hcS, rfl⟩)
    rw [ewToOrientation_dir_row_col T hxR hcR hxc] at h0
    have hne : T.entry (some x) c ≠ 0 := by simpa using h0
    exact (fin2_ne_zero_iff _).mp hne
  · refine Or.inl ⟨x, (mem_freeCols_iff T S x).mpr ⟨hxS, hxR, fun r hrS hrR hrx => ?_⟩⟩
    have h0 := hsink (some r) (Finset.mem_image.mpr ⟨r, hrS, rfl⟩)
    rw [ewToOrientation_dir_col_row T hrR hxR hrx] at h0
    have hne : T.entry (some r) x ≠ 1 := by simpa using h0
    exact (fin2_ne_one_iff _).mp hne

theorem freeCols_nonempty_of_valid {n : ℕ} (T : EWTableau n)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hv : ValidState T true S) :
    (freeCols T S).Nonempty := by
  simp only [ValidState, ↓reduceIte] at hv
  rcases exists_freeCol_or_freeRow T S hS with hC | hR
  · exact hC
  · rw [hv] at hR
    exact absurd hR Finset.not_nonempty_empty

theorem freeRows_nonempty_of_valid {n : ℕ} (T : EWTableau n)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hv : ValidState T false S) :
    (freeRows T S).Nonempty := by
  simp only [ValidState, Bool.false_eq_true, ↓reduceIte] at hv
  rcases exists_freeCol_or_freeRow T S hS with hC | hR
  · rw [hv] at hC
    exact absurd hC Finset.not_nonempty_empty
  · exact hR

theorem validState_sdiff_freeCols {n : ℕ} (T : EWTableau n) (S : Finset (Fin n)) :
    ValidState T false (S \ freeCols T S) := by
  simp only [ValidState, Bool.false_eq_true, ↓reduceIte, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [mem_freeCols_iff] at hc
  obtain ⟨hcDiff, hcR, hall⟩ := hc
  rw [Finset.mem_sdiff] at hcDiff
  obtain ⟨hcS, hcNotFree⟩ := hcDiff
  apply hcNotFree
  rw [mem_freeCols_iff]
  refine ⟨hcS, hcR, fun r hrS hrR hrc => ?_⟩
  have hrNotFree : r ∉ freeCols T S := by
    rw [mem_freeCols_iff]
    rintro ⟨_, hnr, _⟩
    exact hnr hrR
  exact hall r (Finset.mem_sdiff.mpr ⟨hrS, hrNotFree⟩) hrR hrc

theorem validState_sdiff_freeRows {n : ℕ} (T : EWTableau n) (S : Finset (Fin n)) :
    ValidState T true (S \ freeRows T S) := by
  simp only [ValidState, ↓reduceIte, Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_freeRows_iff] at hr
  obtain ⟨hrDiff, hrR, hall⟩ := hr
  rw [Finset.mem_sdiff] at hrDiff
  obtain ⟨hrS, hrNotFree⟩ := hrDiff
  apply hrNotFree
  rw [mem_freeRows_iff]
  refine ⟨hrS, hrR, fun c hcS hcR hrc => ?_⟩
  have hcNotFree : c ∉ freeRows T S := by
    rw [mem_freeRows_iff]
    rintro ⟨_, hcr, _⟩
    exact hcR hcr
  exact hall c (Finset.mem_sdiff.mpr ⟨hcS, hcNotFree⟩) hcR hrc

/-- Recursive alternating peeling producing the word `Ψ(T)` from remaining labels `S`. -/
def psiStep {n : ℕ} (T : EWTableau n) (colTurn : Bool) (S : Finset (Fin n)) : List (Fin n) :=
  if colTurn then
    if (freeCols T S).Nonempty then
      (freeCols T S).sort (· ≤ ·) ++ psiStep T false (S \ freeCols T S)
    else []
  else
    if (freeRows T S).Nonempty then
      (freeRows T S).sort (· ≥ ·) ++ psiStep T true (S \ freeRows T S)
    else []
termination_by S.card
decreasing_by
  · have hsub : freeCols T S ⊆ S := freeCols_subset T S
    have hpos : 0 < (freeCols T S).card := Finset.card_pos.mpr ‹_›
    have hcard : (S \ freeCols T S).card = S.card - (freeCols T S).card :=
      Finset.card_sdiff_of_subset hsub
    have hle : (freeCols T S).card ≤ S.card := Finset.card_le_card hsub
    omega
  · have hsub : freeRows T S ⊆ S := freeRows_subset T S
    have hpos : 0 < (freeRows T S).card := Finset.card_pos.mpr ‹_›
    have hcard : (S \ freeRows T S).card = S.card - (freeRows T S).card :=
      Finset.card_sdiff_of_subset hsub
    have hle : (freeRows T S).card ≤ S.card := Finset.card_le_card hsub
    omega

/-- The word produced by Definition 7 (`Ψ`) on an EW-tableau `T`. -/
def psiList {n : ℕ} (T : EWTableau n) : List (Fin n) :=
  psiStep T true Finset.univ

theorem psiStep_empty {n : ℕ} (T : EWTableau n) (colTurn : Bool) :
    psiStep T colTurn ∅ = [] := by
  unfold psiStep
  cases colTurn <;> simp [freeCols, freeRows]

theorem psiStep_mem_and_nodup {n : ℕ} (T : EWTableau n) :
    ∀ (k : ℕ) (colTurn : Bool) (S : Finset (Fin n)), S.card = k → ValidState T colTurn S →
      (∀ x, x ∈ psiStep T colTurn S ↔ x ∈ S) ∧ (psiStep T colTurn S).Nodup := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro colTurn S hcard hv
    by_cases hS : S = ∅
    · subst hS
      rw [psiStep_empty]
      simp
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      cases colTurn
      · have hB : (freeRows T S).Nonempty := freeRows_nonempty_of_valid T hSne hv
        have hsub : freeRows T S ⊆ S := freeRows_subset T S
        have hlt : (S \ freeRows T S).card < k := by
          have := Finset.card_sdiff_of_subset hsub
          have := Finset.card_pos.mpr hB
          have := Finset.card_le_card hsub
          omega
        obtain ⟨hmem_rec, hnd_rec⟩ :=
          ih (S \ freeRows T S).card hlt true (S \ freeRows T S) rfl (validState_sdiff_freeRows T S)
        have hunfold : psiStep T false S =
            (freeRows T S).sort (· ≥ ·) ++ psiStep T true (S \ freeRows T S) := by
          conv_lhs => unfold psiStep
          simp [hB]
        rw [hunfold]
        refine ⟨fun x => ?_, ?_⟩
        · rw [List.mem_append, Finset.mem_sort, hmem_rec, Finset.mem_sdiff]
          constructor
          · rintro (h | ⟨h, _⟩)
            · exact hsub h
            · exact h
          · intro hx
            by_cases hxb : x ∈ freeRows T S
            · exact Or.inl hxb
            · exact Or.inr ⟨hx, hxb⟩
        · rw [List.nodup_append]
          refine ⟨Finset.sort_nodup _ _, hnd_rec, fun x hx1 y hx2 hxy => ?_⟩
          subst hxy
          rw [Finset.mem_sort] at hx1
          rw [hmem_rec, Finset.mem_sdiff] at hx2
          exact hx2.2 hx1
      · have hB : (freeCols T S).Nonempty := freeCols_nonempty_of_valid T hSne hv
        have hsub : freeCols T S ⊆ S := freeCols_subset T S
        have hlt : (S \ freeCols T S).card < k := by
          have := Finset.card_sdiff_of_subset hsub
          have := Finset.card_pos.mpr hB
          have := Finset.card_le_card hsub
          omega
        obtain ⟨hmem_rec, hnd_rec⟩ :=
          ih (S \ freeCols T S).card hlt false (S \ freeCols T S) rfl (validState_sdiff_freeCols T S)
        have hunfold : psiStep T true S =
            (freeCols T S).sort (· ≤ ·) ++ psiStep T false (S \ freeCols T S) := by
          conv_lhs => unfold psiStep
          simp [hB]
        rw [hunfold]
        refine ⟨fun x => ?_, ?_⟩
        · rw [List.mem_append, Finset.mem_sort, hmem_rec, Finset.mem_sdiff]
          constructor
          · rintro (h | ⟨h, _⟩)
            · exact hsub h
            · exact h
          · intro hx
            by_cases hxb : x ∈ freeCols T S
            · exact Or.inl hxb
            · exact Or.inr ⟨hx, hxb⟩
        · rw [List.nodup_append]
          refine ⟨Finset.sort_nodup _ _, hnd_rec, fun x hx1 y hx2 hxy => ?_⟩
          subst hxy
          rw [Finset.mem_sort] at hx1
          rw [hmem_rec, Finset.mem_sdiff] at hx2
          exact hx2.2 hx1

theorem psiStep_length {n : ℕ} (T : EWTableau n) (colTurn : Bool) (S : Finset (Fin n))
    (hv : ValidState T colTurn S) :
    (psiStep T colTurn S).length = S.card := by
  obtain ⟨hmem, hnd⟩ := psiStep_mem_and_nodup T S.card colTurn S rfl hv
  have hset : (psiStep T colTurn S).toFinset = S := by
    ext x
    rw [List.mem_toFinset, hmem]
  rw [← List.toFinset_card_of_nodup hnd, hset]

theorem psiList_mem {n : ℕ} (T : EWTableau n) (x : Fin n) : x ∈ psiList T :=
  ((psiStep_mem_and_nodup T _ true Finset.univ rfl (validState_univ T)).1 x).mpr (Finset.mem_univ x)

theorem psiList_nodup {n : ℕ} (T : EWTableau n) : (psiList T).Nodup :=
  (psiStep_mem_and_nodup T _ true Finset.univ rfl (validState_univ T)).2

theorem psiList_length {n : ℕ} (T : EWTableau n) : (psiList T).length = n := by
  rw [psiList, psiStep_length T true Finset.univ (validState_univ T)]
  simp

/-- The permutation `Ψ(T) ∈ S_n` read from `psiList T`. -/
noncomputable def psiFun {n : ℕ} (T : EWTableau n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i : Fin n => (psiList T)[i.val]'(by rw [psiList_length]; exact i.isLt))
    (by
      have hinj : Function.Injective
          (fun i : Fin n => (psiList T)[i.val]'(by rw [psiList_length]; exact i.isLt)) := by
        intro i j hij
        have hnd := psiList_nodup T
        rw [List.nodup_iff_injective_getElem] at hnd
        have hi : i.val < (psiList T).length := by rw [psiList_length]; exact i.isLt
        have hj : j.val < (psiList T).length := by rw [psiList_length]; exact j.isLt
        have hval := congrArg Fin.val (@hnd ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij)
        exact Fin.ext hval
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

theorem psiFun_apply {n : ℕ} (T : EWTableau n) (i : Fin n) :
    psiFun T i = (psiList T)[i.val]'(by rw [psiList_length]; exact i.isLt) := rfl

/-! ## Section 3: Proof of (F3) — Cell Rule from Peeling Order -/

private theorem psiStep_order {n : ℕ} (T : EWTableau n) :
    ∀ (k : ℕ) (colTurn : Bool) (S : Finset (Fin n)), S.card = k → ValidState T colTurn S →
      ∀ (r c : Fin n) (i j : ℕ)
        (hi : i < (psiStep T colTurn S).length) (hj : j < (psiStep T colTurn S).length),
        r ∈ T.nonTopRows → c ∉ T.nonTopRows → r < c →
        (psiStep T colTurn S)[i]'hi = r → (psiStep T colTurn S)[j]'hj = c →
        (T.entry (some r) c = 1 → i < j) ∧ (T.entry (some r) c = 0 → j < i) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro colTurn S hcard hv r c i j hi hj hrR hcR hrc hri hcj
    have hrS : r ∈ S := by
      have hm : r ∈ psiStep T colTurn S := hri ▸ List.getElem_mem hi
      exact ((psiStep_mem_and_nodup T S.card colTurn S rfl hv).1 r).mp hm
    have hcS : c ∈ S := by
      have hm : c ∈ psiStep T colTurn S := hcj ▸ List.getElem_mem hj
      exact ((psiStep_mem_and_nodup T S.card colTurn S rfl hv).1 c).mp hm
    have hSne : S.Nonempty := ⟨r, hrS⟩
    cases colTurn
    · have hB : (freeRows T S).Nonempty := freeRows_nonempty_of_valid T hSne hv
      have hsub : freeRows T S ⊆ S := freeRows_subset T S
      have hlt : (S \ freeRows T S).card < k := by
        have := Finset.card_sdiff_of_subset hsub
        have := Finset.card_pos.mpr hB
        have := Finset.card_le_card hsub
        omega
      let pfx := (freeRows T S).sort (· ≥ ·)
      let sfx := psiStep T true (S \ freeRows T S)
      have hunfold : psiStep T false S = pfx ++ sfx := by
        conv_lhs => unfold psiStep
        simp [hB, pfx, sfx]
      have hcj' : (pfx ++ sfx)[j]'(hunfold ▸ hj) = c := by simpa [hunfold] using hcj
      have hri' : (pfx ++ sfx)[i]'(hunfold ▸ hi) = r := by simpa [hunfold] using hri
      have hcNotPfx : c ∉ pfx := by
        rw [Finset.mem_sort, mem_freeRows_iff]
        rintro ⟨_, hcr, _⟩
        exact hcR hcr
      have hj_ge : pfx.length ≤ j := by
        by_contra hltj
        have hltj' : j < pfx.length := not_le.mp hltj
        have hm : pfx[j]'hltj' ∈ pfx := List.getElem_mem hltj'
        rw [List.getElem_append_left hltj'] at hcj'
        rw [hcj'] at hm
        exact hcNotPfx hm
      have hcj_sfx : sfx[j - pfx.length]'(by
          have : j < (pfx ++ sfx).length := hunfold ▸ hj
          rw [List.length_append] at this; omega) = c := by
        rw [List.getElem_append_right hj_ge] at hcj'
        exact hcj'
      by_cases hi_lt : i < pfx.length
      · have hrInB : r ∈ freeRows T S := by
          have hm : pfx[i]'hi_lt ∈ pfx := List.getElem_mem hi_lt
          rw [List.getElem_append_left hi_lt] at hri'
          rw [hri'] at hm
          exact (Finset.mem_sort _).mp hm
        have h1 : T.entry (some r) c = 1 := ((mem_freeRows_iff T S r).mp hrInB).2.2 c hcS hcR hrc
        refine ⟨fun _ => by omega, fun h0 => ?_⟩
        rw [h1] at h0; exact absurd h0 (by decide)
      · have hi_ge : pfx.length ≤ i := not_lt.mp hi_lt
        have hri_sfx : sfx[i - pfx.length]'(by
            have : i < (pfx ++ sfx).length := hunfold ▸ hi
            rw [List.length_append] at this; omega) = r := by
          rw [List.getElem_append_right hi_ge] at hri'
          exact hri'
        have hi_len : i < pfx.length + sfx.length := by
          have : i < (pfx ++ sfx).length := hunfold ▸ hi
          rwa [List.length_append] at this
        have hj_len : j < pfx.length + sfx.length := by
          have : j < (pfx ++ sfx).length := hunfold ▸ hj
          rwa [List.length_append] at this
        have hi_sfx : i - pfx.length < (psiStep T true (S \ freeRows T S)).length := by
          change i - pfx.length < sfx.length; omega
        have hj_sfx : j - pfx.length < (psiStep T true (S \ freeRows T S)).length := by
          change j - pfx.length < sfx.length; omega
        have hrec := ih (S \ freeRows T S).card hlt true (S \ freeRows T S) rfl
          (validState_sdiff_freeRows T S) r c (i - pfx.length) (j - pfx.length)
          hi_sfx hj_sfx
          hrR hcR hrc hri_sfx hcj_sfx
        exact ⟨fun h1 => by have := hrec.1 h1; omega, fun h0 => by have := hrec.2 h0; omega⟩
    · have hB : (freeCols T S).Nonempty := freeCols_nonempty_of_valid T hSne hv
      have hsub : freeCols T S ⊆ S := freeCols_subset T S
      have hlt : (S \ freeCols T S).card < k := by
        have := Finset.card_sdiff_of_subset hsub
        have := Finset.card_pos.mpr hB
        have := Finset.card_le_card hsub
        omega
      let pfx := (freeCols T S).sort (· ≤ ·)
      let sfx := psiStep T false (S \ freeCols T S)
      have hunfold : psiStep T true S = pfx ++ sfx := by
        conv_lhs => unfold psiStep
        simp [hB, pfx, sfx]
      have hcj' : (pfx ++ sfx)[j]'(hunfold ▸ hj) = c := by simpa [hunfold] using hcj
      have hri' : (pfx ++ sfx)[i]'(hunfold ▸ hi) = r := by simpa [hunfold] using hri
      have hrNotPfx : r ∉ pfx := by
        rw [Finset.mem_sort, mem_freeCols_iff]
        rintro ⟨_, hnr, _⟩
        exact hnr hrR
      have hi_ge : pfx.length ≤ i := by
        by_contra hlti
        have hlti' : i < pfx.length := not_le.mp hlti
        have hm : pfx[i]'hlti' ∈ pfx := List.getElem_mem hlti'
        rw [List.getElem_append_left hlti'] at hri'
        rw [hri'] at hm
        exact hrNotPfx hm
      have hri_sfx : sfx[i - pfx.length]'(by
          have : i < (pfx ++ sfx).length := hunfold ▸ hi
          rw [List.length_append] at this; omega) = r := by
        rw [List.getElem_append_right hi_ge] at hri'
        exact hri'
      by_cases hj_lt : j < pfx.length
      · have hcInB : c ∈ freeCols T S := by
          have hm : pfx[j]'hj_lt ∈ pfx := List.getElem_mem hj_lt
          rw [List.getElem_append_left hj_lt] at hcj'
          rw [hcj'] at hm
          exact (Finset.mem_sort _).mp hm
        have h0 : T.entry (some r) c = 0 := ((mem_freeCols_iff T S c).mp hcInB).2.2 r hrS hrR hrc
        refine ⟨fun h1 => ?_, fun _ => by omega⟩
        rw [h0] at h1; exact absurd h1 (by decide)
      · have hj_ge : pfx.length ≤ j := not_lt.mp hj_lt
        have hcj_sfx : sfx[j - pfx.length]'(by
            have : j < (pfx ++ sfx).length := hunfold ▸ hj
            rw [List.length_append] at this; omega) = c := by
          rw [List.getElem_append_right hj_ge] at hcj'
          exact hcj'
        have hi_len : i < pfx.length + sfx.length := by
          have : i < (pfx ++ sfx).length := hunfold ▸ hi
          rwa [List.length_append] at this
        have hj_len : j < pfx.length + sfx.length := by
          have : j < (pfx ++ sfx).length := hunfold ▸ hj
          rwa [List.length_append] at this
        have hi_sfx : i - pfx.length < (psiStep T false (S \ freeCols T S)).length := by
          change i - pfx.length < sfx.length; omega
        have hj_sfx : j - pfx.length < (psiStep T false (S \ freeCols T S)).length := by
          change j - pfx.length < sfx.length; omega
        have hrec := ih (S \ freeCols T S).card hlt false (S \ freeCols T S) rfl
          (validState_sdiff_freeCols T S) r c (i - pfx.length) (j - pfx.length)
          hi_sfx hj_sfx
          hrR hcR hrc hri_sfx hcj_sfx
        exact ⟨fun h1 => by have := hrec.1 h1; omega, fun h0 => by have := hrec.2 h0; omega⟩

/-- **(F3) (Corollary 14):** For any non-top row `r` and column `c` with `r < c`, cell `(r, c)`
holds `1` if and only if `r` precedes `c` in `Ψ(T)`. -/
theorem psiFun_cell_one_iff {n : ℕ} (T : EWTableau n) {r c : Fin n}
    (hr : r ∈ T.nonTopRows) (hc : c ∉ T.nonTopRows) (hrc : r < c) :
    T.entry (some r) c = 1 ↔ (psiFun T).symm r < (psiFun T).symm c := by
  let i := (psiFun T).symm r
  let j := (psiFun T).symm c
  have hi : i.val < (psiList T).length := by rw [psiList_length]; exact i.isLt
  have hj : j.val < (psiList T).length := by rw [psiList_length]; exact j.isLt
  have hri : (psiList T)[i.val]'hi = r := by
    change psiFun T ((psiFun T).symm r) = r
    exact Equiv.apply_symm_apply _ _
  have hcj : (psiList T)[j.val]'hj = c := by
    change psiFun T ((psiFun T).symm c) = c
    exact Equiv.apply_symm_apply _ _
  have hord := psiStep_order T _ true Finset.univ rfl (validState_univ T) r c i.val j.val hi hj
    hr hc hrc hri hcj
  constructor
  · intro h1
    exact hord.1 h1
  · intro hlt
    rcases fin2_eq_zero_or_one (T.entry (some r) c) with h0 | h1
    · have hgt : j.val < i.val := hord.2 h0
      have : i.val < j.val := hlt
      omega
    · exact h1

/-- Complementary form of **(F3)**: cell `(r, c)` holds `0` iff `c` precedes `r` in `Ψ(T)`. -/
theorem psiFun_cell_zero_iff {n : ℕ} (T : EWTableau n) {r c : Fin n}
    (hr : r ∈ T.nonTopRows) (hc : c ∉ T.nonTopRows) (hrc : r < c) :
    T.entry (some r) c = 0 ↔ (psiFun T).symm c < (psiFun T).symm r := by
  have hne : (psiFun T).symm r ≠ (psiFun T).symm c := fun h => by
    have hrc' := (psiFun T).symm.injective h
    exact hc (hrc' ▸ hr)
  rw [← fin2_ne_one_iff, ne_eq, psiFun_cell_one_iff T hr hc hrc]
  exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) hne.symm, fun h => not_lt.mpr (le_of_lt h)⟩

/-! ## Section 4: Proof of (F2) — Non-Top Rows = Descent Bottoms -/

private theorem pairwise_lt_sort_le {n : ℕ} (B : Finset (Fin n)) :
    (B.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort B (· ≤ ·)
  have hnd := Finset.sort_nodup B (· ≤ ·)
  exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)

private theorem pairwise_gt_sort_ge {n : ℕ} (B : Finset (Fin n)) :
    (B.sort (· ≥ ·)).Pairwise (· > ·) := by
  have hge := Finset.pairwise_sort B (· ≥ ·)
  have hnd := Finset.sort_nodup B (· ≥ ·)
  exact (hge.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2.symm)

private theorem psiStep_head_mem {n : ℕ} (T : EWTableau n) (colTurn : Bool)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hv : ValidState T colTurn S) :
    ∃ hlen : 0 < (psiStep T colTurn S).length,
      (if colTurn then
        (psiStep T colTurn S)[0]'hlen ∈ freeCols T S
      else
        (psiStep T colTurn S)[0]'hlen ∈ freeRows T S) := by
  have hlen : 0 < (psiStep T colTurn S).length := by
    rw [psiStep_length T colTurn S hv]
    exact Finset.card_pos.mpr hS
  refine ⟨hlen, ?_⟩
  cases colTurn
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hB : (freeRows T S).Nonempty := freeRows_nonempty_of_valid T hS hv
    have hunfold : psiStep T false S =
        (freeRows T S).sort (· ≥ ·) ++ psiStep T true (S \ freeRows T S) := by
      conv_lhs => unfold psiStep
      simp [hB]
    have hBlen : 0 < ((freeRows T S).sort (· ≥ ·)).length := by
      rw [Finset.length_sort]; exact Finset.card_pos.mpr hB
    have hget : (psiStep T false S)[0]'hlen = ((freeRows T S).sort (· ≥ ·))[0]'hBlen := by
      simp [hunfold, List.getElem_append_left hBlen]
    rw [hget]
    exact (Finset.mem_sort _).mp (List.getElem_mem hBlen)
  · simp only [↓reduceIte]
    have hB : (freeCols T S).Nonempty := freeCols_nonempty_of_valid T hS hv
    have hunfold : psiStep T true S =
        (freeCols T S).sort (· ≤ ·) ++ psiStep T false (S \ freeCols T S) := by
      conv_lhs => unfold psiStep
      simp [hB]
    have hBlen : 0 < ((freeCols T S).sort (· ≤ ·)).length := by
      rw [Finset.length_sort]; exact Finset.card_pos.mpr hB
    have hget : (psiStep T true S)[0]'hlen = ((freeCols T S).sort (· ≤ ·))[0]'hBlen := by
      simp [hunfold, List.getElem_append_left hBlen]
    rw [hget]
    exact (Finset.mem_sort _).mp (List.getElem_mem hBlen)

private theorem psiStep_adjacent_descent {n : ℕ} (T : EWTableau n) :
    ∀ (k : ℕ) (colTurn : Bool) (S : Finset (Fin n)), S.card = k → ValidState T colTurn S →
      ∀ (i : ℕ) (hi : i + 1 < (psiStep T colTurn S).length),
        (psiStep T colTurn S)[i + 1]'hi < (psiStep T colTurn S)[i]'(by omega) ↔
          (psiStep T colTurn S)[i + 1]'hi ∈ T.nonTopRows := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro colTurn S hcard hv i hi
    have hSne : S.Nonempty := by
      rw [psiStep_length T colTurn S hv] at hi
      exact Finset.card_pos.mp (by omega)
    cases colTurn
    · have hB : (freeRows T S).Nonempty := freeRows_nonempty_of_valid T hSne hv
      have hsub : freeRows T S ⊆ S := freeRows_subset T S
      have hlt : (S \ freeRows T S).card < k := by
        have := Finset.card_sdiff_of_subset hsub
        have := Finset.card_pos.mpr hB
        have := Finset.card_le_card hsub
        omega
      let pfx := (freeRows T S).sort (· ≥ ·)
      let sfx := psiStep T true (S \ freeRows T S)
      have hunfold : psiStep T false S = pfx ++ sfx := by
        conv_lhs => unfold psiStep
        simp [hB, pfx, sfx]
      have hplen : 0 < pfx.length := by
        dsimp [pfx]; rw [Finset.length_sort]; exact Finset.card_pos.mpr hB
      have hi' : i + 1 < (pfx ++ sfx).length := hunfold ▸ hi
      have hget1 : (psiStep T false S)[i + 1]'hi = (pfx ++ sfx)[i + 1]'hi' := by
        simp [hunfold]
      have hget0 : (psiStep T false S)[i]'(by omega) = (pfx ++ sfx)[i]'(by omega) := by
        simp [hunfold]
      rw [hget1, hget0]
      have hpfx_gt : pfx.Pairwise (· > ·) := pairwise_gt_sort_ge (freeRows T S)
      by_cases h1 : i + 1 < pfx.length
      · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
        have hgt : pfx[i + 1]'h1 < pfx[i]'(by omega) :=
          List.pairwise_iff_getElem.mp hpfx_gt
            i (i + 1) (by omega) h1 (by omega)
        have hmem : pfx[i + 1]'h1 ∈ T.nonTopRows :=
          ((mem_freeRows_iff T S _).mp ((Finset.mem_sort _).mp (List.getElem_mem h1))).2.1
        simp [hgt, hmem]
      · by_cases h2 : i + 1 = pfx.length
        · have hslen : 0 < sfx.length := by
            have hlen_app : i + 1 < pfx.length + sfx.length := by
              rwa [List.length_append] at hi'
            omega
          have hsne : (S \ freeRows T S).Nonempty := by
            have hslen' : 0 < (psiStep T true (S \ freeRows T S)).length := hslen
            rw [psiStep_length T true (S \ freeRows T S) (validState_sdiff_freeRows T S)] at hslen'
            exact Finset.card_pos.mp hslen'
          obtain ⟨hs0, hhead⟩ :=
            psiStep_head_mem T true (S \ freeRows T S) hsne (validState_sdiff_freeRows T S)
          simp only [↓reduceIte] at hhead
          have hright : (pfx ++ sfx)[i + 1]'hi' = sfx[0]'hs0 := by
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          have hleft : (pfx ++ sfx)[i]'(by omega) = pfx[pfx.length - 1]'(by omega) := by
            rw [List.getElem_append_left (by omega)]
            congr 1; omega
          rw [hright, hleft]
          let y := sfx[0]'hs0
          have hyFree : y ∈ freeCols T (S \ freeRows T S) := hhead
          obtain ⟨hyDiff, hyNotR, hyAll⟩ := (mem_freeCols_iff T _ y).mp hyFree
          have hyS : y ∈ S := (Finset.mem_sdiff.mp hyDiff).1
          have hyNotFreeS : y ∉ freeCols T S := by
            simp only [ValidState, Bool.false_eq_true, ↓reduceIte] at hv
            rw [hv]; simp
          have hexR : ∃ r ∈ S, r ∈ T.nonTopRows ∧ r < y ∧ T.entry (some r) y ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hyNotFreeS ((mem_freeCols_iff T S y).mpr ⟨hyS, hyNotR, hall⟩)
          obtain ⟨r, hrS, hrR, hry, hne0⟩ := hexR
          have hrInB : r ∈ freeRows T S := by
            by_contra hrNotB
            have h0 := hyAll r (Finset.mem_sdiff.mpr ⟨hrS, hrNotB⟩) hrR hry
            exact hne0 h0
          have hlast_le_r : pfx[pfx.length - 1]'(by omega) ≤ r := by
            have hrMem : r ∈ pfx := (Finset.mem_sort _).mpr hrInB
            obtain ⟨t, ht, hrt⟩ := List.getElem_of_mem hrMem
            by_cases hteq : t = pfx.length - 1
            · have heq_el : pfx[pfx.length - 1]'(by omega) = pfx[t]'ht := by
                congr 1; exact hteq.symm
              rw [heq_el, hrt]
            · have ht_lt : t < pfx.length - 1 := by omega
              have hgt : pfx[pfx.length - 1]'(by omega) < pfx[t]'ht :=
                List.pairwise_iff_getElem.mp hpfx_gt
                  t (pfx.length - 1) ht (by omega) ht_lt
              rw [hrt] at hgt
              exact le_of_lt hgt
          have hlt_xy : pfx[pfx.length - 1]'(by omega) < y := lt_of_le_of_lt hlast_le_r hry
          have hnot : ¬ (y < pfx[pfx.length - 1]'(by omega)) := not_lt.mpr (le_of_lt hlt_xy)
          simp [y, hnot, hyNotR]
        · have hge : pfx.length ≤ i := by omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right hge]
          have hsub1 : i + 1 - pfx.length = (i - pfx.length) + 1 := by omega
          have hi_sfx : (i - pfx.length) + 1 < sfx.length := by
            rw [List.length_append] at hi'; omega
          have hrec := ih (S \ freeRows T S).card hlt true (S \ freeRows T S) rfl
            (validState_sdiff_freeRows T S) (i - pfx.length) hi_sfx
          simpa [hsub1] using hrec
    · have hB : (freeCols T S).Nonempty := freeCols_nonempty_of_valid T hSne hv
      have hsub : freeCols T S ⊆ S := freeCols_subset T S
      have hlt : (S \ freeCols T S).card < k := by
        have := Finset.card_sdiff_of_subset hsub
        have := Finset.card_pos.mpr hB
        have := Finset.card_le_card hsub
        omega
      let pfx := (freeCols T S).sort (· ≤ ·)
      let sfx := psiStep T false (S \ freeCols T S)
      have hunfold : psiStep T true S = pfx ++ sfx := by
        conv_lhs => unfold psiStep
        simp [hB, pfx, sfx]
      have hplen : 0 < pfx.length := by
        dsimp [pfx]; rw [Finset.length_sort]; exact Finset.card_pos.mpr hB
      have hi' : i + 1 < (pfx ++ sfx).length := hunfold ▸ hi
      have hget1 : (psiStep T true S)[i + 1]'hi = (pfx ++ sfx)[i + 1]'hi' := by
        simp [hunfold]
      have hget0 : (psiStep T true S)[i]'(by omega) = (pfx ++ sfx)[i]'(by omega) := by
        simp [hunfold]
      rw [hget1, hget0]
      have hpfx_lt : pfx.Pairwise (· < ·) := pairwise_lt_sort_le (freeCols T S)
      by_cases h1 : i + 1 < pfx.length
      · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
        have hlt_pair : pfx[i]'(by omega) < pfx[i + 1]'h1 :=
          List.pairwise_iff_getElem.mp hpfx_lt
            i (i + 1) (by omega) h1 (by omega)
        have hnotR : pfx[i + 1]'h1 ∉ T.nonTopRows :=
          ((mem_freeCols_iff T S _).mp ((Finset.mem_sort _).mp (List.getElem_mem h1))).2.1
        have hnotlt : ¬ (pfx[i + 1]'h1 < pfx[i]'(by omega)) := not_lt.mpr (le_of_lt hlt_pair)
        simp [hnotlt, hnotR]
      · by_cases h2 : i + 1 = pfx.length
        · have hslen : 0 < sfx.length := by
            have hlen_app : i + 1 < pfx.length + sfx.length := by
              rwa [List.length_append] at hi'
            omega
          have hsne : (S \ freeCols T S).Nonempty := by
            have hslen' : 0 < (psiStep T false (S \ freeCols T S)).length := hslen
            rw [psiStep_length T false (S \ freeCols T S) (validState_sdiff_freeCols T S)] at hslen'
            exact Finset.card_pos.mp hslen'
          obtain ⟨hs0, hhead⟩ :=
            psiStep_head_mem T false (S \ freeCols T S) hsne (validState_sdiff_freeCols T S)
          simp only [Bool.false_eq_true, ↓reduceIte] at hhead
          have hright : (pfx ++ sfx)[i + 1]'hi' = sfx[0]'hs0 := by
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          have hleft : (pfx ++ sfx)[i]'(by omega) = pfx[pfx.length - 1]'(by omega) := by
            rw [List.getElem_append_left (by omega)]
            congr 1; omega
          rw [hright, hleft]
          let y := sfx[0]'hs0
          have hyFree : y ∈ freeRows T (S \ freeCols T S) := hhead
          obtain ⟨hyDiff, hyR, hyAll⟩ := (mem_freeRows_iff T _ y).mp hyFree
          have hyS : y ∈ S := (Finset.mem_sdiff.mp hyDiff).1
          have hyNotFreeS : y ∉ freeRows T S := by
            simp only [ValidState, ↓reduceIte] at hv
            rw [hv]; simp
          have hexC : ∃ c ∈ S, c ∉ T.nonTopRows ∧ y < c ∧ T.entry (some y) c ≠ 1 := by
            by_contra hall
            push Not at hall
            exact hyNotFreeS ((mem_freeRows_iff T S y).mpr ⟨hyS, hyR, hall⟩)
          obtain ⟨c, hcS, hcR, hyc, hne1⟩ := hexC
          have hcInB : c ∈ freeCols T S := by
            by_contra hcNotB
            have h1 := hyAll c (Finset.mem_sdiff.mpr ⟨hcS, hcNotB⟩) hcR hyc
            exact hne1 h1
          have hc_le_last : c ≤ pfx[pfx.length - 1]'(by omega) := by
            have hcMem : c ∈ pfx := (Finset.mem_sort _).mpr hcInB
            obtain ⟨t, ht, hct⟩ := List.getElem_of_mem hcMem
            by_cases hteq : t = pfx.length - 1
            · have heq_el : pfx[pfx.length - 1]'(by omega) = pfx[t]'ht := by
                congr 1; exact hteq.symm
              rw [heq_el, hct]
            · have ht_lt : t < pfx.length - 1 := by omega
              have hlt_t : pfx[t]'ht < pfx[pfx.length - 1]'(by omega) :=
                List.pairwise_iff_getElem.mp hpfx_lt
                  t (pfx.length - 1) ht (by omega) ht_lt
              rw [hct] at hlt_t
              exact le_of_lt hlt_t
          have hlt_yx : y < pfx[pfx.length - 1]'(by omega) := lt_of_lt_of_le hyc hc_le_last
          simp [y, hlt_yx, hyR]
        · have hge : pfx.length ≤ i := by omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right hge]
          have hsub1 : i + 1 - pfx.length = (i - pfx.length) + 1 := by omega
          have hi_sfx : (i - pfx.length) + 1 < sfx.length := by
            rw [List.length_append] at hi'; omega
          have hrec := ih (S \ freeCols T S).card hlt false (S \ freeCols T S) rfl
            (validState_sdiff_freeCols T S) (i - pfx.length) hi_sfx
          simpa [hsub1] using hrec

/-- **(F2) (Lemma 10 & Proposition 11):** The non-top row labels of `T` are exactly the
descent bottoms of `Ψ(T)`. -/
theorem psiFun_nonTopRows {n : ℕ} (T : EWTableau n) :
    T.nonTopRows = descentBottoms (psiFun T) := by
  ext b
  rw [mem_descentBottoms_iff]
  let j := (psiFun T).symm b
  have hjb : psiFun T j = b := Equiv.apply_symm_apply _ _
  by_cases hj0 : j.val = 0
  · have hpos : ¬ (0 < j.val) := by omega
    have hbNotR : b ∉ T.nonTopRows := by
      have hSne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨b, Finset.mem_univ b⟩
      obtain ⟨h0, hhead⟩ := psiStep_head_mem T true Finset.univ hSne (validState_univ T)
      simp only [↓reduceIte] at hhead
      have hget : (psiStep T true Finset.univ)[0]'h0 = b := by
        have := hjb
        rw [psiFun_apply] at this
        change (psiStep T true Finset.univ)[j.val]'(by rw [← psiList, psiList_length]; exact j.isLt) = b at this
        simpa [hj0] using this
      rw [hget] at hhead
      exact ((mem_freeCols_iff T _ b).mp hhead).2.1
    exact ⟨fun h => absurd h hbNotR, fun ⟨h0, _⟩ => absurd h0 hpos⟩
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    have hi : (j.val - 1) + 1 < (psiStep T true Finset.univ).length := by
      change (j.val - 1) + 1 < (psiList T).length
      rw [psiList_length]
      have := j.isLt
      omega
    have hadj := psiStep_adjacent_descent T _ true Finset.univ rfl (validState_univ T) (j.val - 1) hi
    have h1 : (psiStep T true Finset.univ)[(j.val - 1) + 1]'hi = b := by
      have : (psiStep T true Finset.univ)[j.val]'(by change j.val < (psiList T).length; rw [psiList_length]; exact j.isLt) = b := hjb
      simpa [Nat.sub_add_cancel hpos] using this
    have h0 : (psiStep T true Finset.univ)[j.val - 1]'(by omega) = psiFun T ⟨j.val - 1, by omega⟩ := rfl
    change b ∈ T.nonTopRows ↔ ∃ _ : 0 < j.val, b < psiFun T ⟨j.val - 1, by omega⟩
    rw [h1, h0] at hadj
    exact ⟨fun hr => ⟨hpos, hadj.mpr hr⟩, fun ⟨_, hlt⟩ => hadj.mp hlt⟩

/-- Injectivity of `Ψ`, proved directly from `(F2)` and `(F3)` without any external count. -/
theorem psiFun_injective {n : ℕ} : Function.Injective (@psiFun n) := by
  intro T₁ T₂ hEq
  have hR : T₁.nonTopRows = T₂.nonTopRows := by
    rw [psiFun_nonTopRows T₁, psiFun_nonTopRows T₂, hEq]
  apply EWTableauOn.ext hR
  intro r c hcell
  cases r with
  | none =>
    simp only [isCell] at hcell
    rw [T₁.top_row_ones c hcell.1, T₂.top_row_ones c (hR ▸ hcell.1)]
  | some r' =>
    simp only [isCell] at hcell
    obtain ⟨hc, hr, hrc⟩ := hcell
    have h1_iff : T₁.entry (some r') c = 1 ↔ T₂.entry (some r') c = 1 := by
      rw [psiFun_cell_one_iff T₁ hr hc hrc, psiFun_cell_one_iff T₂ (hR ▸ hr) (hR ▸ hc) hrc, hEq]
    rcases fin2_eq_zero_or_one (T₁.entry (some r') c) with h0 | h1
    · rcases fin2_eq_zero_or_one (T₂.entry (some r') c) with h0' | h1'
      · rw [h0, h0']
      · exfalso
        have := h1_iff.mpr h1'
        rw [h0] at this; exact absurd this (by decide)
    · rw [h1, h1_iff.mp h1]

/-! ## Section 5: Direct Surjectivity via `psiInvFun` and `(F1)` -/

/-- Direct inverse construction `π ↦ T(π)`: row labels are `descentBottoms π`, top row is all `1`,
and cell `(some r, c)` (`r < c`) holds `1` iff `r` precedes `c` in `π`. -/
def psiInvFun {n : ℕ} (π : Equiv.Perm (Fin n)) : EWTableau n where
  nonTopRows := descentBottoms π
  entry r c :=
    match r with
    | none => if c ∉ descentBottoms π then 1 else 0
    | some r' =>
      if r' ∈ descentBottoms π ∧ c ∉ descentBottoms π ∧ r' < c then
        if π.symm r' < π.symm c then 1 else 0
      else 0
  top_row_ones := fun c hc => by simp [hc]
  nonTop_row_has_zero := fun r hr => by
    have hrun : ∀ k : ℕ, ∀ hk : k < n, π ⟨k, hk⟩ ∈ descentBottoms π →
        ∃ i : Fin n, i.val < k ∧ π i ∉ descentBottoms π ∧ π ⟨k, hk⟩ < π i := by
      intro k
      induction k with
      | zero =>
        intro hk hmem
        exact absurd hmem (first_not_mem_descentBottoms π hk)
      | succ m ih =>
        intro hk hmem
        have hm : m < n := by omega
        have hlt : π ⟨m + 1, hk⟩ < π ⟨m, hm⟩ :=
          (succ_mem_descentBottoms_iff π ⟨m, hm⟩ hk).mp hmem
        by_cases hmR : π ⟨m, hm⟩ ∈ descentBottoms π
        · obtain ⟨i, hik, hiNotR, hlt'⟩ := ih hm hmR
          exact ⟨i, by omega, hiNotR, lt_trans hlt hlt'⟩
        · exact ⟨⟨m, hm⟩, by simp, hmR, hlt⟩
    let j := π.symm r
    have hjb : π j = r := Equiv.apply_symm_apply _ _
    have hmem_j : π ⟨j.val, j.isLt⟩ ∈ descentBottoms π := by
      change π j ∈ descentBottoms π
      rwa [hjb]
    obtain ⟨i, hij, hiNotR, hlt⟩ := hrun j.val j.isLt hmem_j
    have hlt_r : r < π i := by
      change π j < π i at hlt
      rwa [hjb] at hlt
    refine ⟨π i, hiNotR, hlt_r, ?_⟩
    have hnotlt : ¬ (π.symm r < i) := not_lt.mpr (le_of_lt hij)
    simp [hr, hiNotR, hlt_r, hnotlt]
  no_forbidden_rect := fun r₁ r₂ c₁ c₂ hc11 hc12 hc21 hc22 hrl _ => by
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
        simp only [ha, hb, hc1, hc2, ha1, ha2, hb1, hb2]
        have hne_a1 : π.symm a ≠ π.symm c₁ := fun h => hc1 (π.symm.injective h ▸ ha)
        have hne_a2 : π.symm a ≠ π.symm c₂ := fun h => hc2 (π.symm.injective h ▸ ha)
        have hne_b1 : π.symm b ≠ π.symm c₁ := fun h => hc1 (π.symm.injective h ▸ hb)
        have hne_b2 : π.symm b ≠ π.symm c₂ := fun h => hc2 (π.symm.injective h ▸ hb)
        rintro (⟨h11, h22, h12, h21⟩ | ⟨h11, h22, h12, h21⟩)
        · have p11 : π.symm c₁ < π.symm a := by
            by_cases h : π.symm a < π.symm c₁
            · simp [h] at h11
            · exact lt_of_le_of_ne (not_lt.mp h) hne_a1.symm
          have p22 : π.symm c₂ < π.symm b := by
            by_cases h : π.symm b < π.symm c₂
            · simp [h] at h22
            · exact lt_of_le_of_ne (not_lt.mp h) hne_b2.symm
          have p12 : π.symm a < π.symm c₂ := by
            by_contra h; simp [h] at h12
          have p21 : π.symm b < π.symm c₁ := by
            by_contra h; simp [h] at h21
          exact lt_irrefl _ (lt_trans (lt_trans p11 p12) (lt_trans p22 p21))
        · have p12 : π.symm c₂ < π.symm a := by
            by_cases h : π.symm a < π.symm c₂
            · simp [h] at h12
            · exact lt_of_le_of_ne (not_lt.mp h) hne_a2.symm
          have p21 : π.symm c₁ < π.symm b := by
            by_cases h : π.symm b < π.symm c₁
            · simp [h] at h21
            · exact lt_of_le_of_ne (not_lt.mp h) hne_b1.symm
          have p11 : π.symm a < π.symm c₁ := by
            by_contra h; simp [h] at h11
          have p22 : π.symm b < π.symm c₂ := by
            by_contra h; simp [h] at h22
          exact lt_irrefl _ (lt_trans (lt_trans p12 p11) (lt_trans p21 p22))
  entry_default := fun r c hnc => by
    cases r with
    | none =>
      have : c ∈ descentBottoms π := by
        by_contra hc; exact hnc ⟨hc, trivial⟩
      simp [this]
    | some r' =>
      have : ¬ (r' ∈ descentBottoms π ∧ c ∉ descentBottoms π ∧ r' < c) :=
        fun h => hnc ⟨h.2.1, h.1, h.2.2⟩
      simp [this]

private theorem eq_of_perm_of_pairwise_strict {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂) (h1 : l₁.Pairwise r) (h2 : l₂.Pairwise r) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact List.Perm.nil_eq hperm
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd (List.Perm.nil_eq hperm.symm).symm (List.cons_ne_nil a t₁)
    | cons b t₂ =>
      have hab : a = b := by
        by_contra hne
        have ha2 : a ∈ b :: t₂ := hperm.subset List.mem_cons_self
        have hb1 : b ∈ a :: t₁ := hperm.symm.subset List.mem_cons_self
        have ha_in : a ∈ t₂ := (List.mem_cons.mp ha2).resolve_left hne
        have hb_in : b ∈ t₁ := (List.mem_cons.mp hb1).resolve_left (Ne.symm hne)
        have hba : r b a := (List.pairwise_cons.mp h2).1 a ha_in
        have hab' : r a b := (List.pairwise_cons.mp h1).1 b hb_in
        exact hirr a (htrans hab' hba)
      subst hab
      congr 1
      exact ih ((List.perm_cons a).mp hperm) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2

private theorem sort_le_eq_of_pairwise_lt {n : ℕ} (L : List (Fin n)) (hL : L.Pairwise (· < ·)) :
    L.toFinset.sort (· ≤ ·) = L := by
  have hnd : L.Nodup := hL.imp ne_of_lt
  have hperm : (L.toFinset.sort (· ≤ ·)).Perm L :=
    (Finset.sort_perm_toList _ _).trans
      ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr (fun x => by simp))
  exact eq_of_perm_of_pairwise_strict lt_irrefl lt_trans hperm (pairwise_lt_sort_le L.toFinset) hL

private theorem sort_ge_eq_of_pairwise_gt {n : ℕ} (L : List (Fin n)) (hL : L.Pairwise (· > ·)) :
    L.toFinset.sort (· ≥ ·) = L := by
  have hnd : L.Nodup := hL.imp ne_of_gt
  have hperm : (L.toFinset.sort (· ≥ ·)).Perm L :=
    (Finset.sort_perm_toList _ _).trans
      ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr (fun x => by simp))
  exact eq_of_perm_of_pairwise_strict (r := (· > ·)) (fun a h => lt_irrefl a h)
    (fun h1 h2 => lt_trans h2 h1) hperm (pairwise_gt_sort_ge L.toFinset) hL

private theorem exists_block_end {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {k : ℕ} (hklt : k < n) (hk : P ⟨k, hklt⟩) :
    ∃ p : ℕ, p ≤ n ∧ k < p ∧
      (∀ j : Fin n, k ≤ j.val → j.val < p → P j) ∧
      (∀ hp : p < n, ¬ P ⟨p, hp⟩) := by
  let after : Finset (Fin n) := Finset.univ.filter (fun j => k ≤ j.val ∧ ¬ P j)
  by_cases hne : after.Nonempty
  · let m := after.min' hne
    have hm := Finset.mem_filter.mp (Finset.min'_mem after hne)
    refine ⟨m.val, le_of_lt m.isLt, ?_, ?_, ?_⟩
    · have hne_k : m.val ≠ k := fun heq => hm.2.2 (by
        have hfin : m = ⟨k, hklt⟩ := Fin.ext heq
        change P m
        rw [hfin]; exact hk)
      have hge : k ≤ m.val := hm.2.1
      omega
    · intro j hkj hjm
      by_contra hnot
      have hjmem : j ∈ after := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj, hnot⟩
      have hle : m ≤ j := Finset.min'_le after j hjmem
      have : m.val ≤ j.val := hle
      omega
    · intro _
      exact hm.2.2
  · refine ⟨n, le_refl n, hklt, ?_, fun hp => absurd hp (lt_irrefl n)⟩
    intro j hkj _
    by_contra hnot
    exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj, hnot⟩⟩

private theorem blk_map_toFinset {n : ℕ} (π : Equiv.Perm (Fin n)) {k p : ℕ} (hkp : k ≤ p) (hpn : p ≤ n) :
    ((((List.finRange n).drop k).take (p - k)).map π).toFinset =
      Finset.univ.filter (fun x => k ≤ (π.symm x).val ∧ (π.symm x).val < p) := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlen : (((List.finRange n).drop k).take (p - k)).length = p - k := by
    simp [List.length_take, List.length_drop]; omega
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Equiv.symm_apply_apply]
    obtain ⟨t, ht, hjt⟩ := List.getElem_of_mem hj
    rw [List.getElem_take, List.getElem_drop, List.getElem_finRange] at hjt
    have hv : j.val = k + t := by rw [← hjt]; simp
    rw [hlen] at ht
    omega
  · intro ⟨hkx, hxp⟩
    refine ⟨π.symm x, ?_, Equiv.apply_symm_apply π x⟩
    have ht : (π.symm x).val - k < (((List.finRange n).drop k).take (p - k)).length := by
      rw [hlen]; omega
    have hget : (((List.finRange n).drop k).take (p - k))[(π.symm x).val - k]'ht = π.symm x := by
      rw [List.getElem_take, List.getElem_drop, List.getElem_finRange]
      ext; simp; omega
    rw [← hget]
    exact List.getElem_mem ht

private theorem psiStep_psiInvFun_suffix {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ (m k : ℕ), n - k = m → k ≤ n →
      ∀ (colTurn : Bool),
        (∀ hk : k < n, colTurn = true ↔ π ⟨k, hk⟩ ∉ descentBottoms π) →
        psiStep (psiInvFun π) colTurn (Finset.univ.filter (fun x => k ≤ (π.symm x).val)) =
          ((List.finRange n).drop k).map π := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k hmk hkn colTurn hturn
    by_cases hkn_eq : k = n
    · subst hkn_eq
      have hSempty : Finset.univ.filter (fun x : Fin k => k ≤ (π.symm x).val) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact not_le.mpr (π.symm x).isLt
      rw [hSempty, psiStep_empty]
      simp
    · have hklt : k < n := lt_of_le_of_ne hkn hkn_eq
      let S : Finset (Fin n) := Finset.univ.filter (fun x => k ≤ (π.symm x).val)
      change psiStep (psiInvFun π) colTurn S = ((List.finRange n).drop k).map π
      cases colTurn
      · have hkRow : π ⟨k, hklt⟩ ∈ descentBottoms π := by
          have h := hturn hklt
          simpa using h
        obtain ⟨p, hp_le, hkp, hallRow, hpCol⟩ :=
          exists_block_end (fun j : Fin n => π j ∈ descentBottoms π) hklt hkRow
        have hfree : freeRows (psiInvFun π) S =
            Finset.univ.filter (fun x => k ≤ (π.symm x).val ∧ (π.symm x).val < p) := by
          ext r
          rw [mem_freeRows_iff]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hkr, hrR, hall⟩
            have hrD : r ∈ descentBottoms π := hrR
            refine ⟨hkr, ?_⟩
            by_contra hge
            have hpr : p ≤ (π.symm r).val := not_lt.mp hge
            have hp_lt : p < n := lt_of_le_of_lt hpr (π.symm r).isLt
            let colIdxs : Finset (Fin n) :=
              Finset.univ.filter (fun j => j.val < (π.symm r).val ∧ π j ∉ descentBottoms π)
            have hp_ne : p ≠ (π.symm r).val := by
              intro heq
              have hfin : (⟨p, hp_lt⟩ : Fin n) = π.symm r := Fin.ext heq
              have hnot := hpCol hp_lt
              rw [hfin, Equiv.apply_symm_apply] at hnot
              exact hnot hrD
            have hp_lt_r : p < (π.symm r).val := by omega
            have hp_in : (⟨p, hp_lt⟩ : Fin n) ∈ colIdxs :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_lt_r, hpCol hp_lt⟩
            let jmax := colIdxs.max' ⟨⟨p, hp_lt⟩, hp_in⟩
            have hjmax_mem := Finset.mem_filter.mp (Finset.max'_mem colIdxs ⟨⟨p, hp_lt⟩, hp_in⟩)
            have hjmax_lt : jmax.val < (π.symm r).val := hjmax_mem.2.1
            have hjmax_col : π jmax ∉ descentBottoms π := hjmax_mem.2.2
            have hp_le_jmax : p ≤ jmax.val := Finset.le_max' colIdxs ⟨p, hp_lt⟩ hp_in
            have hchain : ∀ d : ℕ, ∀ hd : jmax.val + d ≤ (π.symm r).val,
                ∀ hlt_n : jmax.val + d < n,
                0 < d → π ⟨jmax.val + d, hlt_n⟩ < π jmax := by
              intro d
              induction d with
              | zero => intro _ _ h0; omega
              | succ d' ihd =>
                intro hd hlt_n _
                have hcur_row : π ⟨jmax.val + d' + 1, hlt_n⟩ ∈ descentBottoms π := by
                  by_cases hlast : jmax.val + d' + 1 = (π.symm r).val
                  · have : (⟨jmax.val + d' + 1, hlt_n⟩ : Fin n) = π.symm r := Fin.ext hlast
                    rw [this, Equiv.apply_symm_apply]
                    exact hrD
                  · by_contra hnotR
                    have hlt_r' : jmax.val + d' + 1 < (π.symm r).val := by omega
                    have hmem_c : (⟨jmax.val + d' + 1, hlt_n⟩ : Fin n) ∈ colIdxs :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r', hnotR⟩
                    have hle_max : (⟨jmax.val + d' + 1, hlt_n⟩ : Fin n) ≤ jmax :=
                      Finset.le_max' colIdxs _ hmem_c
                    have : jmax.val + d' + 1 ≤ jmax.val := hle_max
                    omega
                have hstep : π ⟨jmax.val + d' + 1, hlt_n⟩ < π ⟨jmax.val + d', by omega⟩ :=
                  (succ_mem_descentBottoms_iff π ⟨jmax.val + d', by omega⟩ hlt_n).mp hcur_row
                by_cases hd0 : d' = 0
                · subst hd0; simpa using hstep
                · exact lt_trans hstep (ihd (by omega) (by omega) (by omega))
            have hr_lt_c : r < π jmax := by
              have hlt_n' : jmax.val + ((π.symm r).val - jmax.val) < n := by
                have := (π.symm r).isLt; omega
              have hlt_step := hchain ((π.symm r).val - jmax.val) (by omega) hlt_n' (by omega)
              have heq : (⟨jmax.val + ((π.symm r).val - jmax.val), hlt_n'⟩ : Fin n) = π.symm r := by
                ext; dsimp only; omega
              rw [heq, Equiv.apply_symm_apply] at hlt_step
              exact hlt_step
            have h1 := hall (π jmax) (by rw [Equiv.symm_apply_apply]; omega) hjmax_col hr_lt_c
            have hnotlt : ¬ (π.symm r < jmax) := not_lt.mpr (le_of_lt hjmax_lt)
            change (if r ∈ descentBottoms π ∧ π jmax ∉ descentBottoms π ∧ r < π jmax then
              if π.symm r < π.symm (π jmax) then (1 : Fin 2) else 0 else 0) = 1 at h1
            simp only [hrD, hjmax_col, hr_lt_c, Equiv.symm_apply_apply, hnotlt, and_true,
              ↓reduceIte] at h1
            exact absurd h1 (by decide)
          · rintro ⟨hkr, hrp⟩
            have hrR : r ∈ descentBottoms π := by
              have := hallRow (π.symm r) hkr hrp
              rwa [Equiv.apply_symm_apply] at this
            refine ⟨hkr, hrR, fun c hkc hcNotR hrc => ?_⟩
            have hpc : p ≤ (π.symm c).val := by
              by_contra hlt_cp
              have := hallRow (π.symm c) hkc (not_le.mp hlt_cp)
              rw [Equiv.apply_symm_apply] at this
              exact hcNotR this
            have hlt_pos : π.symm r < π.symm c := by
              change (π.symm r).val < (π.symm c).val
              omega
            have hcD : c ∉ descentBottoms π := hcNotR
            change (if r ∈ descentBottoms π ∧ c ∉ descentBottoms π ∧ r < c then
              if π.symm r < π.symm c then (1 : Fin 2) else 0 else 0) = 1
            simp [hrR, hcD, hrc, hlt_pos]
        let blk : List (Fin n) := (((List.finRange n).drop k).take (p - k)).map π
        have hblk_toFinset : blk.toFinset = freeRows (psiInvFun π) S := by
          rw [hfree]; exact blk_map_toFinset π (le_of_lt hkp) hp_le
        have hblk_gt : blk.Pairwise (· > ·) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          have hlen : blk.length = p - k := by
            simp [blk, List.length_take, List.length_drop]; omega
          rw [hlen] at ha hb
          have hstep : ∀ (d : ℕ) (_hd : k + a + d < p), 0 < d →
              π ⟨k + a + d, by omega⟩ < π ⟨k + a, by omega⟩ := by
            intro d
            induction d with
            | zero => intro _ h0; omega
            | succ d' ihd =>
              intro hlt_p _
              have hmemR : π ⟨k + a + d' + 1, by omega⟩ ∈ descentBottoms π :=
                hallRow ⟨k + a + d' + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have h1 := (succ_mem_descentBottoms_iff π ⟨k + a + d', by omega⟩ (by dsimp only; omega)).mp hmemR
              by_cases hd0 : d' = 0
              · subst hd0; simpa using h1
              · exact lt_trans h1 (ihd (by omega) (by omega))
          have hlt_ab := hstep (b - a) (by omega) (by omega)
          have hga : blk[a]'(by omega) = π ⟨k + a, by omega⟩ := by
            simp [blk, List.getElem_map, List.getElem_take, List.getElem_drop]
          have hgb : blk[b]'(by omega) = π ⟨k + a + (b - a), by omega⟩ := by
            simp only [blk, List.getElem_map, List.getElem_take, List.getElem_drop,
              List.getElem_finRange]
            congr 1; ext; simp; omega
          rw [hga, hgb]
          exact hlt_ab
        have hsort : (freeRows (psiInvFun π) S).sort (· ≥ ·) = blk := by
          rw [← hblk_toFinset]
          exact sort_ge_eq_of_pairwise_gt blk hblk_gt
        have hBne : (freeRows (psiInvFun π) S).Nonempty := by
          rw [hfree]
          exact ⟨π ⟨k, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp [hkp]⟩⟩
        have hsdiff : S \ freeRows (psiInvFun π) S =
            Finset.univ.filter (fun x => p ≤ (π.symm x).val) := by
          rw [hfree]
          ext x
          simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hunfold : psiStep (psiInvFun π) false S =
            (freeRows (psiInvFun π) S).sort (· ≥ ·) ++
              psiStep (psiInvFun π) true (S \ freeRows (psiInvFun π) S) := by
          conv_lhs => unfold psiStep
          simp [hBne]
        rw [hunfold, hsort, hsdiff]
        rw [ih (n - p) (by omega) p rfl hp_le true (fun hp => by simp [hpCol hp])]
        have hsplit : (List.finRange n).drop k =
            ((List.finRange n).drop k).take (p - k) ++ (List.finRange n).drop p := by
          have h1 := (List.take_append_drop (p - k) ((List.finRange n).drop k)).symm
          rw [List.drop_drop, show k + (p - k) = p by omega] at h1
          exact h1
        rw [hsplit, List.map_append]
      · have hkCol : π ⟨k, hklt⟩ ∉ descentBottoms π := (hturn hklt).mp rfl
        obtain ⟨p, hp_le, hkp, hallCol, hpRow_not⟩ :=
          exists_block_end (fun j : Fin n => π j ∉ descentBottoms π) hklt hkCol
        have hpRow : ∀ hp : p < n, π ⟨p, hp⟩ ∈ descentBottoms π := fun hp =>
          not_not.mp (hpRow_not hp)
        have hfree : freeCols (psiInvFun π) S =
            Finset.univ.filter (fun x => k ≤ (π.symm x).val ∧ (π.symm x).val < p) := by
          ext c
          rw [mem_freeCols_iff]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hkc, hcNotR, hall⟩
            have hcD : c ∉ descentBottoms π := hcNotR
            refine ⟨hkc, ?_⟩
            by_contra hge
            have hpc : p ≤ (π.symm c).val := not_lt.mp hge
            have hp_lt : p < n := lt_of_le_of_lt hpc (π.symm c).isLt
            let rowIdxs : Finset (Fin n) :=
              Finset.univ.filter (fun j => j.val < (π.symm c).val ∧ π j ∈ descentBottoms π)
            have hp_ne : p ≠ (π.symm c).val := by
              intro heq
              have hfin : (⟨p, hp_lt⟩ : Fin n) = π.symm c := Fin.ext heq
              have hrow := hpRow hp_lt
              rw [hfin, Equiv.apply_symm_apply] at hrow
              exact hcD hrow
            have hp_lt_c : p < (π.symm c).val := by omega
            have hp_in : (⟨p, hp_lt⟩ : Fin n) ∈ rowIdxs :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_lt_c, hpRow hp_lt⟩
            let jmax := rowIdxs.max' ⟨⟨p, hp_lt⟩, hp_in⟩
            have hjmax_mem := Finset.mem_filter.mp (Finset.max'_mem rowIdxs ⟨⟨p, hp_lt⟩, hp_in⟩)
            have hjmax_lt : jmax.val < (π.symm c).val := hjmax_mem.2.1
            have hjmax_row : π jmax ∈ descentBottoms π := hjmax_mem.2.2
            have hp_le_jmax : p ≤ jmax.val := Finset.le_max' rowIdxs ⟨p, hp_lt⟩ hp_in
            have hchain : ∀ d : ℕ, ∀ hd : jmax.val + d ≤ (π.symm c).val,
                ∀ hlt_n : jmax.val + d < n,
                0 < d → π jmax < π ⟨jmax.val + d, hlt_n⟩ := by
              intro d
              induction d with
              | zero => intro _ _ h0; omega
              | succ d' ihd =>
                intro hd hlt_n _
                have hcur_col : π ⟨jmax.val + d' + 1, hlt_n⟩ ∉ descentBottoms π := by
                  by_cases hlast : jmax.val + d' + 1 = (π.symm c).val
                  · have : (⟨jmax.val + d' + 1, hlt_n⟩ : Fin n) = π.symm c := Fin.ext hlast
                    rw [this, Equiv.apply_symm_apply]
                    exact hcD
                  · intro hR
                    have hlt_c' : jmax.val + d' + 1 < (π.symm c).val := by omega
                    have hmem_r : (⟨jmax.val + d' + 1, hlt_n⟩ : Fin n) ∈ rowIdxs :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_c', hR⟩
                    have hle_max : (⟨jmax.val + d' + 1, hlt_n⟩ : Fin n) ≤ jmax :=
                      Finset.le_max' rowIdxs _ hmem_r
                    have : jmax.val + d' + 1 ≤ jmax.val := hle_max
                    omega
                have hstep : π ⟨jmax.val + d', by omega⟩ < π ⟨jmax.val + d' + 1, hlt_n⟩ :=
                  (succ_not_mem_descentBottoms_iff π ⟨jmax.val + d', by omega⟩ hlt_n).mp hcur_col
                by_cases hd0 : d' = 0
                · subst hd0; simpa using hstep
                · exact lt_trans (ihd (by omega) (by omega) (by omega)) hstep
            have hr_lt_c : π jmax < c := by
              have hlt_n' : jmax.val + ((π.symm c).val - jmax.val) < n := by
                have := (π.symm c).isLt; omega
              have hlt_step := hchain ((π.symm c).val - jmax.val) (by omega) hlt_n' (by omega)
              have heq : (⟨jmax.val + ((π.symm c).val - jmax.val), hlt_n'⟩ : Fin n) = π.symm c := by
                ext; dsimp only; omega
              rw [heq, Equiv.apply_symm_apply] at hlt_step
              exact hlt_step
            have h0 := hall (π jmax) (by rw [Equiv.symm_apply_apply]; omega) hjmax_row hr_lt_c
            have hlt_pos : jmax < π.symm c := hjmax_lt
            change (if π jmax ∈ descentBottoms π ∧ c ∉ descentBottoms π ∧ π jmax < c then
              if π.symm (π jmax) < π.symm c then (1 : Fin 2) else 0 else 0) = 0 at h0
            simp only [hjmax_row, hcD, hr_lt_c, Equiv.symm_apply_apply, hlt_pos, and_true,
              ↓reduceIte] at h0
            exact absurd h0 (by decide)
          · rintro ⟨hkc, hcp⟩
            have hcNotR : c ∉ descentBottoms π := by
              have := hallCol (π.symm c) hkc hcp
              rwa [Equiv.apply_symm_apply] at this
            refine ⟨hkc, hcNotR, fun r hkr hrR hrc => ?_⟩
            have hrD : r ∈ descentBottoms π := hrR
            have hpr : p ≤ (π.symm r).val := by
              by_contra hlt_rp
              exact hallCol (π.symm r) hkr (not_le.mp hlt_rp) (by simpa using hrD)
            have hnotlt : ¬ (π.symm r < π.symm c) := by
              change ¬ ((π.symm r).val < (π.symm c).val)
              omega
            change (if r ∈ descentBottoms π ∧ c ∉ descentBottoms π ∧ r < c then
              if π.symm r < π.symm c then (1 : Fin 2) else 0 else 0) = 0
            simp [hrD, hcNotR, hrc, hnotlt]
        let blk : List (Fin n) := (((List.finRange n).drop k).take (p - k)).map π
        have hblk_toFinset : blk.toFinset = freeCols (psiInvFun π) S := by
          rw [hfree]; exact blk_map_toFinset π (le_of_lt hkp) hp_le
        have hblk_lt : blk.Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          have hlen : blk.length = p - k := by
            simp [blk, List.length_take, List.length_drop]; omega
          rw [hlen] at ha hb
          have hstep : ∀ (d : ℕ) (_hd : k + a + d < p), 0 < d →
              π ⟨k + a, by omega⟩ < π ⟨k + a + d, by omega⟩ := by
            intro d
            induction d with
            | zero => intro _ h0; omega
            | succ d' ihd =>
              intro hlt_p _
              have hmemC : π ⟨k + a + d' + 1, by omega⟩ ∉ descentBottoms π :=
                hallCol ⟨k + a + d' + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have h1 := (succ_not_mem_descentBottoms_iff π ⟨k + a + d', by omega⟩ (by dsimp only; omega)).mp hmemC
              by_cases hd0 : d' = 0
              · subst hd0; simpa using h1
              · exact lt_trans (ihd (by omega) (by omega)) h1
          have hlt_ab := hstep (b - a) (by omega) (by omega)
          have hga : blk[a]'(by omega) = π ⟨k + a, by omega⟩ := by
            simp [blk, List.getElem_map, List.getElem_take, List.getElem_drop]
          have hgb : blk[b]'(by omega) = π ⟨k + a + (b - a), by omega⟩ := by
            simp only [blk, List.getElem_map, List.getElem_take, List.getElem_drop,
              List.getElem_finRange]
            congr 1; ext; simp; omega
          rw [hga, hgb]
          exact hlt_ab
        have hsort : (freeCols (psiInvFun π) S).sort (· ≤ ·) = blk := by
          rw [← hblk_toFinset]
          exact sort_le_eq_of_pairwise_lt blk hblk_lt
        have hBne : (freeCols (psiInvFun π) S).Nonempty := by
          rw [hfree]
          exact ⟨π ⟨k, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp [hkp]⟩⟩
        have hsdiff : S \ freeCols (psiInvFun π) S =
            Finset.univ.filter (fun x => p ≤ (π.symm x).val) := by
          rw [hfree]
          ext x
          simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hunfold : psiStep (psiInvFun π) true S =
            (freeCols (psiInvFun π) S).sort (· ≤ ·) ++
              psiStep (psiInvFun π) false (S \ freeCols (psiInvFun π) S) := by
          conv_lhs => unfold psiStep
          simp [hBne]
        rw [hunfold, hsort, hsdiff]
        rw [ih (n - p) (by omega) p rfl hp_le false (fun hp => by simp [hpRow hp])]
        have hsplit : (List.finRange n).drop k =
            ((List.finRange n).drop k).take (p - k) ++ (List.finRange n).drop p := by
          have h1 := (List.take_append_drop (p - k) ((List.finRange n).drop k)).symm
          rw [List.drop_drop, show k + (p - k) = p by omega] at h1
          exact h1
        rw [hsplit, List.map_append]

theorem psiFun_psiInvFun {n : ℕ} (π : Equiv.Perm (Fin n)) :
    psiFun (psiInvFun π) = π := by
  ext i
  rw [psiFun_apply]
  have hlist : psiList (psiInvFun π) = (List.finRange n).map π := by
    have h := psiStep_psiInvFun_suffix π n 0 (by omega) (Nat.zero_le n) true
      (fun h0 => by simp [first_not_mem_descentBottoms π h0])
    simpa [psiList] using h
  simp [hlist]

theorem psiInvFun_psiFun {n : ℕ} (T : EWTableau n) :
    psiInvFun (psiFun T) = T :=
  psiFun_injective (psiFun_psiInvFun (psiFun T))

/-- **(F1) (Proposition 12):** Direct bijection `Ψ : EWTableau n ≃ Equiv.Perm (Fin n)`
proved unconditionally from scratch. -/
noncomputable def Psi (n : ℕ) : EWTableau n ≃ Equiv.Perm (Fin n) where
  toFun := psiFun
  invFun := psiInvFun
  left_inv := psiInvFun_psiFun
  right_inv := psiFun_psiInvFun

/-- Exact cardinality of EW-tableaux of size `n`: `|EWTableau n| = n!`. -/
theorem card_ewTableau (n : ℕ) : Fintype.card (EWTableau n) = Nat.factorial n := by
  rw [Fintype.card_congr (Psi n), Fintype.card_perm, Fintype.card_fin]

/-- **(F2)** stated on `Psi`. -/
theorem psi_nonTopRows {n : ℕ} (T : EWTableau n) :
    T.nonTopRows = descentBottoms (Psi n T) :=
  psiFun_nonTopRows T

/-- **(F3)** stated on `Psi`. -/
theorem psi_cell_one_iff {n : ℕ} (T : EWTableau n) {r c : Fin n}
    (hr : r ∈ T.nonTopRows) (hc : c ∉ T.nonTopRows) (hrc : r < c) :
    T.entry (some r) c = 1 ↔ (Psi n T).symm r < (Psi n T).symm c :=
  psiFun_cell_one_iff T hr hc hrc

/-! ## Section 6: Word Characterizations of `colsWithZero`, `allOneCols`, `rowsWithOne` -/

/-- Peeling-word step: a column `c` contains a `0` iff `c` is not a right-to-left minimum of `Ψ(T)`. -/
theorem psi_col_has_zero_iff_not_rtlMin {n : ℕ} (T : EWTableau n) {c : Fin n}
    (hc : c ∉ T.nonTopRows) :
    c ∈ T.colsWithZero ↔ c ∉ rtlMinima (Psi n T) := by
  let π := Psi n T
  rw [EWTableauOn.mem_colsWithZero_iff, mem_rtlMinima_iff]
  push Not
  constructor
  · rintro ⟨_, r, hr, hrc, h0⟩
    have hlt_pos : π.symm c < π.symm r := (psiFun_cell_zero_iff T hr hc hrc).mp h0
    refine ⟨π.symm r, hlt_pos, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact le_of_lt hrc
  · rintro ⟨j, hjgt, hjle⟩
    refine ⟨hc, ?_⟩
    have hne : π j ≠ c := fun h => by
      have := π.injective (h.trans (Equiv.apply_symm_apply π c).symm)
      exact ne_of_gt hjgt this
    have hjlt : π j < c := lt_of_le_of_ne hjle hne
    let afterSmaller : Finset (Fin n) :=
      Finset.univ.filter (fun t => π.symm c < t ∧ π t < c)
    have hneS : afterSmaller.Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjgt, hjlt⟩⟩
    let jmin := afterSmaller.min' hneS
    have hjmin_mem := Finset.min'_mem afterSmaller hneS
    simp only [afterSmaller, Finset.mem_filter, Finset.mem_univ, true_and] at hjmin_mem
    have hpos : 0 < jmin.val := by
      have : (π.symm c).val < jmin.val := hjmin_mem.1
      omega
    let prev : Fin n := ⟨jmin.val - 1, by omega⟩
    have hprev_ge : π.symm c ≤ prev := by
      change (π.symm c).val ≤ jmin.val - 1
      have : (π.symm c).val < jmin.val := hjmin_mem.1
      omega
    have hc_le_prev : c ≤ π prev := by
      by_cases hpeq : prev = π.symm c
      · rw [hpeq, Equiv.apply_symm_apply]
      · have hgt : π.symm c < prev := lt_of_le_of_ne hprev_ge (Ne.symm hpeq)
        by_contra hlt_p
        have hmem_p : prev ∈ afterSmaller :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ prev, hgt, not_le.mp hlt_p⟩
        have hle_min := Finset.min'_le afterSmaller prev hmem_p
        have : jmin.val ≤ jmin.val - 1 := hle_min
        omega
    have hz_lt_prev : π jmin < π prev := lt_of_lt_of_le hjmin_mem.2 hc_le_prev
    have hz_desc : π jmin ∈ descentBottoms π := by
      have hsucc : prev.val + 1 < n := by dsimp [prev]; have := jmin.isLt; omega
      have heq : (⟨prev.val + 1, hsucc⟩ : Fin n) = jmin := by ext; dsimp [prev]; omega
      rw [← heq]
      rw [succ_mem_descentBottoms_iff π prev hsucc, heq]
      exact hz_lt_prev
    have hz_row : π jmin ∈ T.nonTopRows := by
      rw [psi_nonTopRows T]
      exact hz_desc
    refine ⟨π jmin, hz_row, hjmin_mem.2, ?_⟩
    rw [psiFun_cell_zero_iff T hz_row hc hjmin_mem.2]
    change π.symm c < π.symm (π jmin)
    rw [Equiv.symm_apply_apply]
    exact hjmin_mem.1

/-- `colsWithZero T` = letters of `Ψ(T)` that are neither descent bottoms nor right-to-left minima. -/
theorem psi_colsWithZero_eq {n : ℕ} (T : EWTableau n) :
    T.colsWithZero = Finset.univ \ (descentBottoms (Psi n T) ∪ rtlMinima (Psi n T)) := by
  ext c
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
  rw [← psi_nonTopRows T]
  constructor
  · intro hc0
    have hc : c ∉ T.nonTopRows := ((EWTableauOn.mem_colsWithZero_iff T c).mp hc0).1
    exact ⟨hc, (psi_col_has_zero_iff_not_rtlMin T hc).mp hc0⟩
  · rintro ⟨hc, hnotmin⟩
    exact (psi_col_has_zero_iff_not_rtlMin T hc).mpr hnotmin

/-- `allOneCols T` = right-to-left minima of `Ψ(T)` that are not descent bottoms. -/
theorem psi_allOneCols_eq {n : ℕ} (T : EWTableau n) :
    T.allOneCols = rtlMinima (Psi n T) \ descentBottoms (Psi n T) := by
  ext c
  rw [Finset.mem_sdiff, ← psi_nonTopRows T]
  constructor
  · intro hc1
    have hc : c ∉ T.nonTopRows := ((EWTableauOn.mem_allOneCols_iff T c).mp hc1).1
    have hnot0 : c ∉ T.colsWithZero :=
      Finset.disjoint_right.mp (EWTableauOn.disjoint_colsWithZero_allOneCols T) hc1
    have hmin : c ∈ rtlMinima (Psi n T) := by
      by_contra hnotm
      exact hnot0 ((psi_col_has_zero_iff_not_rtlMin T hc).mpr hnotm)
    exact ⟨hmin, hc⟩
  · rintro ⟨hmin, hc⟩
    have hnot0 : c ∉ T.colsWithZero := fun h0 =>
      (psi_col_has_zero_iff_not_rtlMin T hc).mp h0 hmin
    have hcol : c ∈ T.cols := (EWTableauOn.mem_cols_iff T c).mpr hc
    rw [← EWTableauOn.colsWithZero_union_allOneCols T, Finset.mem_union] at hcol
    exact hcol.resolve_left hnot0

/-- Permutation-word characterization: `rowsWithOne T` = descent bottoms of `Ψ(T)` that are not
right-to-left maxima of `Ψ(T)`. -/
theorem psi_rowsWithOne_eq {n : ℕ} (T : EWTableau n) :
    T.rowsWithOne = descentBottoms (Psi n T) \ rtlMaxima (Psi n T) := by
  let π := Psi n T
  ext r
  rw [EWTableauOn.mem_rowsWithOne_iff, Finset.mem_sdiff, ← psi_nonTopRows T, mem_rtlMaxima_iff]
  push Not
  constructor
  · rintro ⟨hr, c, hc, hrc, h1⟩
    have hlt_pos : π.symm r < π.symm c := (psi_cell_one_iff T hr hc hrc).mp h1
    refine ⟨hr, π.symm c, hlt_pos, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact le_of_lt hrc
  · rintro ⟨hr, j, hjgt, hjge⟩
    refine ⟨hr, ?_⟩
    let afterSet : Finset (Fin n) := Finset.univ.filter (fun t => π.symm r < t)
    have hne : afterSet.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjgt⟩⟩
    obtain ⟨jmax, hjmax_mem, hjmax_max⟩ := Finset.exists_max_image afterSet π hne
    have hjmax_gt : π.symm r < jmax := (Finset.mem_filter.mp hjmax_mem).2
    have hr_le_max : r ≤ π jmax := le_trans hjge (hjmax_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjgt⟩))
    have hne_rmax : π jmax ≠ r := fun h => by
      have := π.injective (h.trans (Equiv.apply_symm_apply π r).symm)
      exact ne_of_gt hjmax_gt this
    have hr_lt_max : r < π jmax := lt_of_le_of_ne hr_le_max hne_rmax.symm
    have hpos : 0 < jmax.val := by
      have : (π.symm r).val < jmax.val := hjmax_gt
      omega
    let prev : Fin n := ⟨jmax.val - 1, by omega⟩
    have hprev_lt : π prev < π jmax := by
      by_cases hpeq : prev = π.symm r
      · rw [hpeq, Equiv.apply_symm_apply]
        exact hr_lt_max
      · have hgt_p : π.symm r < prev := by
          have hle : (π.symm r).val ≤ prev.val := by
            dsimp [prev]; have : (π.symm r).val < jmax.val := hjmax_gt; omega
          exact lt_of_le_of_ne hle (Ne.symm hpeq)
        have hle_m := hjmax_max prev (Finset.mem_filter.mpr ⟨Finset.mem_univ prev, hgt_p⟩)
        have hne_p : π prev ≠ π jmax := fun h => by
          have := congrArg Fin.val (π.injective h)
          dsimp [prev] at this
          omega
        exact lt_of_le_of_ne hle_m hne_p
    have hcNotR : π jmax ∉ T.nonTopRows := by
      rw [psi_nonTopRows T]
      have hsucc : prev.val + 1 < n := by dsimp [prev]; have := jmax.isLt; omega
      have heq : (⟨prev.val + 1, hsucc⟩ : Fin n) = jmax := by ext; dsimp [prev]; omega
      rw [← heq, succ_not_mem_descentBottoms_iff π prev hsucc, heq]
      exact hprev_lt
    refine ⟨π jmax, hcNotR, hr_lt_max, ?_⟩
    rw [psi_cell_one_iff T hr hcNotR hr_lt_max]
    change π.symm r < π.symm (π jmax)
    rw [Equiv.symm_apply_apply]
    exact hjmax_gt

end EwTableauxEulerian
