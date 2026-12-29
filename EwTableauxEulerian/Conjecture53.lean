/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EwTableauxEulerian.Psi
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.WLOG

/-!
# Foata's Fundamental Transformation and Proof of Conjecture 53 (`EwTableauxEulerian.Conjecture53`)

Unconditional, pure-kernel formalization proving Conjecture 53 of
Selig–Smith–Steingrímsson (Electron. J. Combin. 25(3) (2018) #P3.14) for every `n ≥ 1`,
the symmetric joint `(rows - 1, cols_with_0)` distribution, and the generalized set-valued
`(R1)` theorem on arbitrary finite linear orders `α`:

- `defValuesOn`, `excValuesOn`, `fixedPointsOn` (and `Fin n` specializations).
- Foata's cycle-cutting bijection `foataCut : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n)`
  (cutting after each right-to-left minimum and reading pieces as cycles).
- Composite bijection `tauBij (n : ℕ) : EWTableau n ≃ Equiv.Perm (Fin n)`.
- Three exact set equalities (`tauBij_three_sets`):
  - `T.nonTopRows = defValues (tauBij n T)`,
  - `T.colsWithZero = excValues (tauBij n T)`,
  - `T.allOneCols = fixedPoints (tauBij n T)`.
- Symmetric joint distribution (`ew_joint_row_col0_eq_def_exc`, `ew_joint_row_col0_symm`).
- Eulerian numbers `eulerianNumber n k` proved equal to descent, ascent, and excedance counts
  on `Equiv.Perm (Fin n)`.
- **Conjecture 53 (`conjecture53_all_n`)**: for every `n ≥ 1` and `k : ℕ`,
  `Fintype.card {T : EWTableau n // T.colsWithZero.card = k} = eulerianNumber n k`.
- Generalized set-valued `(R1)` (`tauBijOn`, `tauBijOn_three_sets`, `ew_derangement_count_eq_perm`).
-/

@[expose] public section

namespace EwTableauxEulerian

open Finset

/-! ## Section 1: Excedance, Deficiency, and Fixed-Point Value Sets -/

/-- Deficiency (anti-excedance) value set `{τ x | τ x < x} = {y | y < τ⁻¹ y}`. -/
def defValuesOn {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) : Finset α :=
  Finset.univ.filter (fun y => y < τ.symm y)

/-- Excedance value set `{τ x | x < τ x} = {y | τ⁻¹ y < y}`. -/
def excValuesOn {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) : Finset α :=
  Finset.univ.filter (fun y => τ.symm y < y)

/-- Fixed-point set `{x | τ x = x}`. -/
def fixedPointsOn {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) : Finset α :=
  Finset.univ.filter (fun y => τ y = y)

abbrev defValues {n : ℕ} (τ : Equiv.Perm (Fin n)) : Finset (Fin n) := defValuesOn τ
abbrev excValues {n : ℕ} (τ : Equiv.Perm (Fin n)) : Finset (Fin n) := excValuesOn τ
abbrev fixedPoints {n : ℕ} (τ : Equiv.Perm (Fin n)) : Finset (Fin n) := fixedPointsOn τ

theorem mem_defValuesOn_iff {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) (y : α) :
    y ∈ defValuesOn τ ↔ ∃ x : α, τ x = y ∧ y < x := by
  simp only [defValuesOn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hlt
    exact ⟨τ.symm y, Equiv.apply_symm_apply τ y, hlt⟩
  · rintro ⟨x, rfl, hlt⟩
    simpa using hlt

theorem mem_excValuesOn_iff {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) (y : α) :
    y ∈ excValuesOn τ ↔ ∃ x : α, τ x = y ∧ x < y := by
  simp only [excValuesOn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hlt
    exact ⟨τ.symm y, Equiv.apply_symm_apply τ y, hlt⟩
  · rintro ⟨x, rfl, hlt⟩
    simpa using hlt

theorem mem_fixedPointsOn_iff {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) (y : α) :
    y ∈ fixedPointsOn τ ↔ τ y = y := by
  simp [fixedPointsOn]

theorem card_defValuesOn {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) :
    (defValuesOn τ).card = (Finset.univ.filter (fun x => τ x < x)).card := by
  apply Finset.card_bij (fun y _ => τ.symm y)
  · intro y hy
    simp only [defValuesOn, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa using hy
  · intro y₁ _ y₂ _ h
    exact τ.symm.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨τ x, ?_, Equiv.symm_apply_apply τ x⟩
    simp only [defValuesOn, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact hx

theorem card_excValuesOn {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) :
    (excValuesOn τ).card = (Finset.univ.filter (fun x => x < τ x)).card := by
  apply Finset.card_bij (fun y _ => τ.symm y)
  · intro y hy
    simp only [excValuesOn, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa using hy
  · intro y₁ _ y₂ _ h
    exact τ.symm.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨τ x, ?_, Equiv.symm_apply_apply τ x⟩
    simp only [excValuesOn, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact hx

theorem card_defValuesOn_symm {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) :
    (defValuesOn τ.symm).card = (excValuesOn τ).card := by
  rw [card_excValuesOn]
  congr 1

theorem card_excValuesOn_symm {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) :
    (excValuesOn τ.symm).card = (defValuesOn τ).card := by
  rw [card_defValuesOn]
  congr 1

/-! ## Section 2: Foata's Cycle-Cutting Transformation (`foataCut`) -/

theorem last_mem_rtlMinima {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n) :
    π ⟨n - 1, by omega⟩ ∈ rtlMinima π := by
  rw [mem_rtlMinima_iff, Equiv.symm_apply_apply]
  intro j hj
  have : j.val < n := j.isLt
  have : n - 1 < j.val := hj
  omega

/-- Start position of the right-to-left-minimum piece containing `i` (when `π i ∈ rtlMinima π`,
or in general the position right after the largest right-to-left minimum strictly before `i`). -/
def pieceStart {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  let prev := Finset.univ.filter (fun q : Fin n => q < i ∧ π q ∈ rtlMinima π)
  if h : prev.Nonempty then
    ⟨(prev.max' h).val + 1, by
      have hm : prev.max' h < i := (Finset.mem_filter.mp (Finset.max'_mem prev h)).2.1
      have : (prev.max' h).val < i.val := hm
      have : i.val < n := i.isLt
      omega⟩
  else
    ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩

/-- End position of the right-to-left-minimum piece containing `i`: the smallest `q ≥ i`
whose letter `π q` is a right-to-left minimum. -/
def pieceEnd {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  let after := Finset.univ.filter (fun q : Fin n => i ≤ q ∧ π q ∈ rtlMinima π)
  have hne : after.Nonempty := by
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, last_mem_rtlMinima π hn⟩⟩
    change i.val ≤ n - 1
    have := i.isLt
    omega
  after.min' hne

theorem pieceEnd_mem_rtlMinima {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    π (pieceEnd π i) ∈ rtlMinima π := by
  unfold pieceEnd
  have hm := Finset.min'_mem (Finset.univ.filter (fun q : Fin n => i ≤ q ∧ π q ∈ rtlMinima π)) (by
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, last_mem_rtlMinima π hn⟩⟩
    change i.val ≤ n - 1; have := i.isLt; omega)
  exact (Finset.mem_filter.mp hm).2.2

theorem le_pieceEnd {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    i ≤ pieceEnd π i := by
  unfold pieceEnd
  have hm := Finset.min'_mem (Finset.univ.filter (fun q : Fin n => i ≤ q ∧ π q ∈ rtlMinima π)) (by
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, last_mem_rtlMinima π hn⟩⟩
    change i.val ≤ n - 1; have := i.isLt; omega)
  exact (Finset.mem_filter.mp hm).2.1

theorem pieceEnd_le {n : ℕ} (π : Equiv.Perm (Fin n)) {i q : Fin n}
    (hiq : i ≤ q) (hq : π q ∈ rtlMinima π) :
    pieceEnd π i ≤ q := by
  unfold pieceEnd
  exact Finset.min'_le _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hiq, hq⟩)

theorem pieceStart_le {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    pieceStart π i ≤ i := by
  unfold pieceStart
  dsimp only
  split_ifs with h
  · have hm : (Finset.univ.filter (fun q : Fin n => q < i ∧ π q ∈ rtlMinima π)).max' h < i :=
      (Finset.mem_filter.mp (Finset.max'_mem _ h)).2.1
    change ((Finset.univ.filter (fun q : Fin n => q < i ∧ π q ∈ rtlMinima π)).max' h).val + 1 ≤ i.val
    have : ((Finset.univ.filter (fun q : Fin n => q < i ∧ π q ∈ rtlMinima π)).max' h).val < i.val := hm
    omega
  · exact Nat.zero_le i.val

theorem pieceStart_is_start {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ∀ h : 0 < (pieceStart π i).val,
      π ⟨(pieceStart π i).val - 1, by have := (pieceStart π i).isLt; omega⟩ ∈ rtlMinima π := by
  unfold pieceStart
  dsimp only
  split_ifs with hne
  · intro _
    have hm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    have heq : (⟨((Finset.univ.filter (fun q : Fin n => q < i ∧ π q ∈ rtlMinima π)).max' hne).val + 1 - 1,
        by have := ((Finset.univ.filter (fun q : Fin n => q < i ∧ π q ∈ rtlMinima π)).max' hne).isLt; omega⟩ : Fin n) =
        (Finset.univ.filter (fun q : Fin n => q < i ∧ π q ∈ rtlMinima π)).max' hne := by
      ext; simp
    rw [heq]
    exact hm.2.2
  · intro h0
    simp at h0

theorem pieceEnd_pieceStart {n : ℕ} (π : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : π i ∈ rtlMinima π) :
    pieceEnd π (pieceStart π i) = i := by
  apply le_antisymm
  · exact pieceEnd_le π (pieceStart_le π i) hi
  · by_contra hlt
    have hlt' : pieceEnd π (pieceStart π i) < i := not_le.mp hlt
    let prev := Finset.univ.filter (fun q : Fin n => q < i ∧ π q ∈ rtlMinima π)
    have hmem : pieceEnd π (pieceStart π i) ∈ prev :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', pieceEnd_mem_rtlMinima π _⟩
    have hne : prev.Nonempty := ⟨_, hmem⟩
    have hle_max : pieceEnd π (pieceStart π i) ≤ prev.max' hne := Finset.le_max' prev _ hmem
    have hps : (pieceStart π i).val = (prev.max' hne).val + 1 := by
      simp [pieceStart, prev, hne]
    have hge_ps : pieceStart π i ≤ pieceEnd π (pieceStart π i) := le_pieceEnd π _
    have : (pieceStart π i).val ≤ (pieceEnd π (pieceStart π i)).val := hge_ps
    have : (pieceEnd π (pieceStart π i)).val ≤ (prev.max' hne).val := hle_max
    omega

theorem pieceStart_pieceEnd {n : ℕ} (π : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : ∀ h0 : 0 < j.val, π ⟨j.val - 1, by have := j.isLt; omega⟩ ∈ rtlMinima π) :
    pieceStart π (pieceEnd π j) = j := by
  let e := pieceEnd π j
  let prev := Finset.univ.filter (fun q : Fin n => q < e ∧ π q ∈ rtlMinima π)
  by_cases hj0 : j.val = 0
  · have hemp : prev = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      simp only [prev, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hjle : j ≤ q := by change j.val ≤ q.val; omega
      have hele : e ≤ q := pieceEnd_le π hjle hq.2
      exact not_lt.mpr hele hq.1
    have hnotne : ¬ prev.Nonempty := by simp [hemp]
    ext
    simp [pieceStart, prev, e, hnotne, hj0]
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    let jm1 : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hjm1_lt : jm1 < e := by
      have hje : j ≤ e := le_pieceEnd π j
      change j.val - 1 < e.val
      have : j.val ≤ e.val := hje
      omega
    have hjm1_mem : jm1 ∈ prev :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm1_lt, hj hpos⟩
    have hne : prev.Nonempty := ⟨jm1, hjm1_mem⟩
    have hmax_eq : prev.max' hne = jm1 := by
      apply le_antisymm
      · by_contra hgt
        have hj_le_max : j ≤ prev.max' hne := by
          have hlt' : jm1 < prev.max' hne := not_le.mp hgt
          change j.val ≤ (prev.max' hne).val
          have : j.val - 1 < (prev.max' hne).val := hlt'
          omega
        have hmem_max := Finset.mem_filter.mp (Finset.max'_mem prev hne)
        have hele : e ≤ prev.max' hne := pieceEnd_le π hj_le_max hmem_max.2.2
        exact not_lt.mpr hele hmem_max.2.1
      · exact Finset.le_max' prev jm1 hjm1_mem
    ext
    simp only [pieceStart, prev, e, hne, ↓reduceDIte, hmax_eq, jm1]
    omega

/-- Position-level action of Foata's cycle-cutting bijection. -/
def foataPosMap {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  if h : π i ∈ rtlMinima π then
    pieceStart π i
  else
    ⟨i.val + 1, by
      have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hne : i.val ≠ n - 1 := by
        intro heq
        have hfin : i = ⟨n - 1, by omega⟩ := Fin.ext heq
        rw [hfin] at h
        exact h (last_mem_rtlMinima π hn)
      have := i.isLt
      omega⟩

/-- Inverse of `foataPosMap` on positions. -/
def foataPosInv {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Fin n :=
  if h : ∃ h0 : 0 < j.val, π ⟨j.val - 1, by have := j.isLt; omega⟩ ∉ rtlMinima π then
    ⟨j.val - 1, by have := j.isLt; omega⟩
  else
    pieceEnd π j

theorem foataPosInv_foataPosMap {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    foataPosInv π (foataPosMap π i) = i := by
  unfold foataPosMap
  split_ifs with hmin
  · unfold foataPosInv
    have hnot : ¬ ∃ h0 : 0 < (pieceStart π i).val,
        π ⟨(pieceStart π i).val - 1, by have := (pieceStart π i).isLt; omega⟩ ∉ rtlMinima π := by
      rintro ⟨h0, hnotm⟩
      exact hnotm (pieceStart_is_start π i h0)
    simp only [hnot, ↓reduceDIte]
    exact pieceEnd_pieceStart π hmin
  · unfold foataPosInv
    have hex : ∃ h0 : 0 < i.val + 1,
        π ⟨i.val + 1 - 1, by have := i.isLt; omega⟩ ∉ rtlMinima π := by
      refine ⟨by omega, ?_⟩
      simpa using hmin
    simp only [hex, ↓reduceDIte]
    ext; simp

theorem foataPosMap_foataPosInv {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    foataPosMap π (foataPosInv π j) = j := by
  unfold foataPosInv
  split_ifs with hex
  · obtain ⟨h0, hnotm⟩ := hex
    unfold foataPosMap
    simp only [hnotm, ↓reduceDIte]
    ext; dsimp only; omega
  · push Not at hex
    unfold foataPosMap
    have hmin : π (pieceEnd π j) ∈ rtlMinima π := pieceEnd_mem_rtlMinima π j
    simp only [hmin, ↓reduceDIte]
    exact pieceStart_pieceEnd π hex

/-- Position-level equivalence of Foata's cycle-cutting permutation. -/
def foataPosEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) where
  toFun := foataPosMap π
  invFun := foataPosInv π
  left_inv := foataPosInv_foataPosMap π
  right_inv := foataPosMap_foataPosInv π

/-- Foata's fundamental transformation (right-to-left minima last): cuts `π` after each
right-to-left minimum and reads each piece as a cycle. -/
def foataCutFun {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π.symm.trans ((foataPosEquiv π).trans π)

theorem foataCutFun_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    foataCutFun π x = π (foataPosMap π (π.symm x)) := rfl

theorem foataCutFun_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (y : Fin n) :
    (foataCutFun π).symm y = π (foataPosInv π (π.symm y)) := rfl

/-! ### Step 2: Every piece ends with its strict minimum, giving the three set equalities -/

/-- Every letter `π j` is at least the right-to-left minimum `π (pieceEnd π j)` ending its piece. -/
theorem pieceEnd_le_letter {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    π (pieceEnd π j) ≤ π j := by
  let e := pieceEnd π j
  by_contra hlt
  have hlt' : π j < π e := not_le.mp hlt
  let seg : Finset (Fin n) := Finset.univ.filter (fun q : Fin n => j ≤ q ∧ q ≤ e)
  have hj_mem : j ∈ seg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_refl j, le_pieceEnd π j⟩
  obtain ⟨q, hq_mem, hq_min⟩ := Finset.exists_min_image seg π ⟨j, hj_mem⟩
  simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and] at hq_mem
  have hq_le_j : π q ≤ π j := hq_min j hj_mem
  have hq_lt_e : π q < π e := lt_of_le_of_lt hq_le_j hlt'
  have hq_ne_e : q ≠ e := fun h => ne_of_lt hq_lt_e (congrArg π h)
  have hq_rtl : π q ∈ rtlMinima π := by
    rw [mem_rtlMinima_iff, Equiv.symm_apply_apply]
    intro t ht
    by_cases hte : t ≤ e
    · have ht_mem : t ∈ seg := Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_trans hq_mem.1 (le_of_lt ht), hte⟩
      have hle := hq_min t ht_mem
      have hne : π q ≠ π t := fun h => ne_of_lt ht (π.injective h)
      exact lt_of_le_of_ne hle hne
    · have het : e < t := not_le.mp hte
      have he_rtl := pieceEnd_mem_rtlMinima π j
      rw [mem_rtlMinima_iff, Equiv.symm_apply_apply] at he_rtl
      exact lt_trans hq_lt_e (he_rtl t het)
  have hele : e ≤ q := pieceEnd_le π hq_mem.1 hq_rtl
  exact hq_ne_e (le_antisymm hq_mem.2 hele)

/-- The deficiency values of `foataCutFun π` are the descent bottoms of `π`.
The excedance values are the letters that are neither descent bottoms nor right-to-left
minima, and the fixed points are the right-to-left minima that are not descent bottoms. -/
theorem foataCutFun_defValues {n : ℕ} (π : Equiv.Perm (Fin n)) :
    defValues (foataCutFun π) = descentBottoms π := by
  ext y
  change y ∈ Finset.univ.filter (fun z => z < (foataCutFun π).symm z) ↔ y ∈ descentBottoms π
  rw [Finset.mem_filter, mem_descentBottoms_iff]
  simp only [Finset.mem_univ, true_and, foataCutFun_symm_apply]
  unfold foataPosInv
  split_ifs with hex
  · obtain ⟨h0, _⟩ := hex
    exact ⟨fun hlt => ⟨h0, hlt⟩, fun ⟨_, hlt⟩ => hlt⟩
  · push Not at hex
    constructor
    · intro hlt
      have hle : π (pieceEnd π (π.symm y)) ≤ π (π.symm y) := pieceEnd_le_letter π (π.symm y)
      rw [Equiv.apply_symm_apply] at hle
      exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
    · rintro ⟨h0, hlt⟩
      have hprev_rtl := hex h0
      rw [mem_rtlMinima_iff, Equiv.symm_apply_apply] at hprev_rtl
      have hprev_lt : π ⟨(π.symm y).val - 1, by have := (π.symm y).isLt; omega⟩ < π (π.symm y) :=
        hprev_rtl (π.symm y) (by change (π.symm y).val - 1 < (π.symm y).val; omega)
      rw [Equiv.apply_symm_apply] at hprev_lt
      exact absurd (lt_trans hlt hprev_lt) (lt_irrefl _)

theorem foataCutFun_fixedPoints {n : ℕ} (π : Equiv.Perm (Fin n)) :
    fixedPoints (foataCutFun π) = rtlMinima π \ descentBottoms π := by
  ext y
  rw [mem_fixedPointsOn_iff, Finset.mem_sdiff, ← foataCutFun_defValues π]
  have hfix_iff : foataCutFun π y = y ↔ (foataCutFun π).symm y = y := by
    constructor
    · intro h; exact (Equiv.symm_apply_eq _).mpr h.symm
    · intro h; exact ((Equiv.symm_apply_eq _).mp h).symm
  rw [hfix_iff]
  change (foataCutFun π).symm y = y ↔
    y ∈ rtlMinima π ∧ y ∉ Finset.univ.filter (fun z => z < (foataCutFun π).symm z)
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, foataCutFun_symm_apply]
  unfold foataPosInv
  split_ifs with hex
  · obtain ⟨h0, hnotm⟩ := hex
    constructor
    · intro heq
      have hinv := π.injective (heq.trans (Equiv.apply_symm_apply π y).symm)
      have hval := congrArg Fin.val hinv
      dsimp only at hval
      omega
    · rintro ⟨hy_rtl, hnot_lt⟩
      exfalso
      have hprev_ne : π ⟨(π.symm y).val - 1, by have := (π.symm y).isLt; omega⟩ ≠ y := fun h => by
        have hval := congrArg Fin.val (π.injective (h.trans (Equiv.apply_symm_apply π y).symm))
        dsimp only at hval
        omega
      have hprev_lt_y : π ⟨(π.symm y).val - 1, by have := (π.symm y).isLt; omega⟩ < y :=
        lt_of_le_of_ne (not_lt.mp hnot_lt) hprev_ne
      apply hnotm
      rw [mem_rtlMinima_iff, Equiv.symm_apply_apply]
      intro t ht
      by_cases hty : t = π.symm y
      · rw [hty, Equiv.apply_symm_apply]
        exact hprev_lt_y
      · have hgt : π.symm y < t := by
          have : (π.symm y).val - 1 < t.val := ht
          have hne : t.val ≠ (π.symm y).val := fun h => hty (Fin.ext h)
          change (π.symm y).val < t.val
          omega
        exact lt_trans hprev_lt_y ((mem_rtlMinima_iff π y).mp hy_rtl t hgt)
  · constructor
    · intro heq
      have he_eq : pieceEnd π (π.symm y) = π.symm y :=
        π.injective (heq.trans (Equiv.apply_symm_apply π y).symm)
      have hy_rtl : y ∈ rtlMinima π := by
        have := pieceEnd_mem_rtlMinima π (π.symm y)
        rwa [he_eq, Equiv.apply_symm_apply] at this
      exact ⟨hy_rtl, by rw [heq]; exact lt_irrefl y⟩
    · rintro ⟨hy_rtl, _⟩
      have he_eq : pieceEnd π (π.symm y) = π.symm y := by
        apply le_antisymm
        · exact pieceEnd_le π (le_refl _) (by rwa [Equiv.apply_symm_apply])
        · exact le_pieceEnd π _
      rw [he_eq, Equiv.apply_symm_apply]

theorem foataCutFun_excValues {n : ℕ} (π : Equiv.Perm (Fin n)) :
    excValues (foataCutFun π) = Finset.univ \ (descentBottoms π ∪ rtlMinima π) := by
  ext y
  rw [Finset.mem_sdiff, Finset.mem_union]
  simp only [excValues, excValuesOn, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
  have hdef : y ∈ defValues (foataCutFun π) ↔ y ∈ descentBottoms π := by
    rw [foataCutFun_defValues]
  have hfix : y ∈ fixedPoints (foataCutFun π) ↔ y ∈ rtlMinima π \ descentBottoms π := by
    rw [foataCutFun_fixedPoints]
  simp only [defValues, defValuesOn, fixedPoints, fixedPointsOn, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_sdiff] at hdef hfix
  have hfix_iff : foataCutFun π y = y ↔ (foataCutFun π).symm y = y := by
    constructor
    · intro h; exact (Equiv.symm_apply_eq _).mpr h.symm
    · intro h; exact ((Equiv.symm_apply_eq _).mp h).symm
  rw [hfix_iff] at hfix
  constructor
  · intro hlt
    have hnotdef : y ∉ descentBottoms π := fun hd =>
      lt_irrefl _ (lt_trans hlt (hdef.mpr hd))
    have hnotrtl : y ∉ rtlMinima π := fun hr =>
      ne_of_lt hlt (hfix.mpr ⟨hr, hnotdef⟩)
    exact ⟨hnotdef, hnotrtl⟩
  · rintro ⟨hnotdef, hnotrtl⟩
    have h1 : ¬ (y < (foataCutFun π).symm y) := fun h => hnotdef (hdef.mp h)
    have h2 : (foataCutFun π).symm y ≠ y := fun h => hnotrtl (hfix.mp h).1
    exact lt_of_le_of_ne (not_lt.mp h1) h2

/-! ### Step 3: Bijectivity of `foataCutFun` via Cycle-Minimum Lexicographic Sort -/

private theorem exists_pow_eq_self {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ k ∈ Finset.Icc 1 n, (τ ^ k) x = x := by
  let f : Fin (n + 1) → Fin n := fun i => (τ ^ i.val) x
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hne.symm hab.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
  refine ⟨b.val - a.val, Finset.mem_Icc.mpr ⟨by omega, by have := b.isLt; omega⟩, ?_⟩
  have hpow : (τ ^ a.val) ((τ ^ (b.val - a.val)) x) = (τ ^ a.val) x := by
    change ((τ ^ a.val) * (τ ^ (b.val - a.val))) x = (τ ^ a.val) x
    rw [← pow_add, show a.val + (b.val - a.val) = b.val by omega]
    exact hab.symm
  exact (τ ^ a.val).injective hpow

def cycleOrder {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => (τ ^ k) x = x)).min' (by
    obtain ⟨k, hk, hkx⟩ := exists_pow_eq_self τ x
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkx⟩⟩)

private theorem cycleOrder_pos {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    1 ≤ cycleOrder τ x ∧ cycleOrder τ x ≤ n := by
  unfold cycleOrder
  have hm := Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.Icc 1 n).filter (fun k => (τ ^ k) x = x)) (by
      obtain ⟨k, hk, hkx⟩ := exists_pow_eq_self τ x
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkx⟩⟩))
  exact Finset.mem_Icc.mp hm.1

private theorem pow_cycleOrder_self {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    (τ ^ cycleOrder τ x) x = x := by
  unfold cycleOrder
  exact (Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.Icc 1 n).filter (fun k => (τ ^ k) x = x)) (by
      obtain ⟨k, hk, hkx⟩ := exists_pow_eq_self τ x
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkx⟩⟩))).2

private theorem cycleOrder_le_of_pow_self {n : ℕ} (τ : Equiv.Perm (Fin n)) {x : Fin n}
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hkx : (τ ^ k) x = x) :
    cycleOrder τ x ≤ k :=
  Finset.min'_le ((Finset.Icc 1 n).filter (fun j => (τ ^ j) x = x)) k
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, hkx⟩)

private theorem pow_mod_cycleOrder {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) :
    (τ ^ k) x = (τ ^ (k % cycleOrder τ x)) x := by
  have hq : ∀ q : ℕ, (τ ^ (cycleOrder τ x * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add]
      change (τ ^ (cycleOrder τ x * q)) ((τ ^ cycleOrder τ x) x) = x
      rw [pow_cycleOrder_self, ih]
  conv_lhs => rw [← Nat.div_add_mod k (cycleOrder τ x)]
  rw [pow_add]
  change (τ ^ (cycleOrder τ x * (k / cycleOrder τ x))) ((τ ^ (k % cycleOrder τ x)) x) = _
  rw [show (τ ^ (cycleOrder τ x * (k / cycleOrder τ x))) ((τ ^ (k % cycleOrder τ x)) x) =
      (τ ^ (k % cycleOrder τ x)) ((τ ^ (cycleOrder τ x * (k / cycleOrder τ x))) x) by
    change ((τ ^ _) * (τ ^ _)) x = ((τ ^ _) * (τ ^ _)) x
    rw [← pow_add, ← pow_add, add_comm]]
  rw [hq]

def reachSet {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Finset.Icc 1 n).image (fun k => (τ ^ k) x)

private theorem self_mem_reachSet {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ reachSet τ x := by
  rw [reachSet, Finset.mem_image]
  exact ⟨cycleOrder τ x, Finset.mem_Icc.mpr (cycleOrder_pos τ x), pow_cycleOrder_self τ x⟩

private theorem pow_mem_reachSet {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) :
    (τ ^ k) x ∈ reachSet τ x := by
  rw [pow_mod_cycleOrder τ x k]
  by_cases hm : k % cycleOrder τ x = 0
  · rw [hm]; simpa using self_mem_reachSet τ x
  · rw [reachSet, Finset.mem_image]
    have hpos := cycleOrder_pos τ x
    have hlt := Nat.mod_lt k (by omega : 0 < cycleOrder τ x)
    exact ⟨k % cycleOrder τ x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

private theorem reachSet_eq_of_mem {n : ℕ} (τ : Equiv.Perm (Fin n)) {x y : Fin n}
    (h : y ∈ reachSet τ x) : reachSet τ y = reachSet τ x := by
  rw [reachSet, Finset.mem_image] at h
  obtain ⟨k, _, rfl⟩ := h
  have hsub : ∀ z, z ∈ reachSet τ ((τ ^ k) x) → z ∈ reachSet τ x := by
    intro z hz
    rw [reachSet, Finset.mem_image] at hz
    obtain ⟨j, _, rfl⟩ := hz
    change ((τ ^ j) * (τ ^ k)) x ∈ reachSet τ x
    rw [← pow_add]
    exact pow_mem_reachSet τ x (j + k)
  ext z
  constructor
  · exact hsub z
  · intro hz
    rw [reachSet, Finset.mem_image] at hz
    obtain ⟨j, _, rfl⟩ := hz
    let d := cycleOrder τ x
    have hd : 0 < d := (cycleOrder_pos τ x).1
    have hstep : (τ ^ ((d - k % d) + j)) ((τ ^ k) x) = (τ ^ j) x := by
      change ((τ ^ ((d - k % d) + j)) * (τ ^ k)) x = (τ ^ j) x
      rw [← pow_add, pow_mod_cycleOrder τ x, pow_mod_cycleOrder τ x j]
      congr 1
      have hlt : k % d < d := Nat.mod_lt k hd
      have h1 : (d - k % d + j + k) % d = (d - k % d + k % d + j) % d := by
        conv_lhs => rw [Nat.add_mod (d - k % d + j) k]
        conv_rhs => rw [show d - k % d + k % d + j = (d - k % d + j) + k % d by omega,
          Nat.add_mod, Nat.mod_mod]
      rw [h1, show d - k % d + k % d = d by omega, Nat.add_mod_left]
    rw [← hstep]
    exact pow_mem_reachSet τ ((τ ^ k) x) _

def cycMin {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (reachSet τ x).min' ⟨x, by
    rw [reachSet, Finset.mem_image]
    exact ⟨cycleOrder τ x, Finset.mem_Icc.mpr (cycleOrder_pos τ x), pow_cycleOrder_self τ x⟩⟩

private theorem cycMin_le {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) : cycMin τ x ≤ x :=
  Finset.min'_le _ x (self_mem_reachSet τ x)

private theorem cycMin_mem_reachSet {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    cycMin τ x ∈ reachSet τ x :=
  Finset.min'_mem _ _

private theorem cycMin_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    cycMin τ (τ x) = cycMin τ x := by
  have hmem : τ x ∈ reachSet τ x := by
    have := pow_mem_reachSet τ x 1
    simpa using this
  have hreach : reachSet τ (τ x) = reachSet τ x := reachSet_eq_of_mem τ hmem
  simp only [cycMin, hreach]

private theorem cycMin_cycMin {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    cycMin τ (cycMin τ x) = cycMin τ x := by
  have hreach : reachSet τ (cycMin τ x) = reachSet τ x := reachSet_eq_of_mem τ (cycMin_mem_reachSet τ x)
  apply le_antisymm
  · exact Finset.min'_le _ _ (hreach.symm ▸ cycMin_mem_reachSet τ x)
  · exact Finset.min'_le _ _ (hreach ▸ cycMin_mem_reachSet τ (cycMin τ x))

def stepsAfterMin {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => (τ ^ k) (cycMin τ x) = x)).min' (by
    have hx : x ∈ reachSet τ (cycMin τ x) := by
      rw [reachSet_eq_of_mem τ (cycMin_mem_reachSet τ x)]
      exact self_mem_reachSet τ x
    rw [reachSet, Finset.mem_image] at hx
    obtain ⟨k, hk, hkx⟩ := hx
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkx⟩⟩)

private theorem stepsAfterMin_spec {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    1 ≤ stepsAfterMin τ x ∧ stepsAfterMin τ x ≤ n ∧
      (τ ^ stepsAfterMin τ x) (cycMin τ x) = x := by
  unfold stepsAfterMin
  have hm := Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.Icc 1 n).filter (fun k => (τ ^ k) (cycMin τ x) = x)) (by
      have hx : x ∈ reachSet τ (cycMin τ x) := by
        rw [reachSet_eq_of_mem τ (cycMin_mem_reachSet τ x)]
        exact self_mem_reachSet τ x
      rw [reachSet, Finset.mem_image] at hx
      obtain ⟨k, hk, hkx⟩ := hx
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkx⟩⟩))
  have hi := Finset.mem_Icc.mp hm.1
  exact ⟨hi.1, hi.2, hm.2⟩

private theorem stepsAfterMin_le {n : ℕ} (τ : Equiv.Perm (Fin n)) {x : Fin n} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hkx : (τ ^ k) (cycMin τ x) = x) :
    stepsAfterMin τ x ≤ k :=
  Finset.min'_le ((Finset.Icc 1 n).filter (fun j => (τ ^ j) (cycMin τ x) = x)) k
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, hkx⟩)

private theorem stepsAfterMin_le_cycleOrder {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    stepsAfterMin τ x ≤ cycleOrder τ (cycMin τ x) := by
  set m := cycMin τ x
  set k := stepsAfterMin τ x
  have hspec := stepsAfterMin_spec τ x
  have hord := cycleOrder_pos τ m
  by_cases hmod : k % cycleOrder τ m = 0
  · have heq : x = m := by
      rw [← hspec.2.2, pow_mod_cycleOrder τ m k, hmod]
      simp
    have hkx : (τ ^ cycleOrder τ m) (cycMin τ x) = x := by
      change (τ ^ cycleOrder τ m) m = x
      rw [heq]; exact pow_cycleOrder_self τ m
    exact stepsAfterMin_le τ hord.1 hord.2 hkx
  · have hlt : k % cycleOrder τ m < cycleOrder τ m := Nat.mod_lt k (by omega)
    have hkx : (τ ^ (k % cycleOrder τ m)) (cycMin τ x) = x := by
      rw [← pow_mod_cycleOrder τ m k]
      exact hspec.2.2
    have hle : k ≤ k % cycleOrder τ m := stepsAfterMin_le τ (by omega) (by omega) hkx
    omega

private theorem stepsAfterMin_of_eq_cycMin {n : ℕ} (τ : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : x = cycMin τ x) :
    stepsAfterMin τ x = cycleOrder τ (cycMin τ x) := by
  apply le_antisymm (stepsAfterMin_le_cycleOrder τ x)
  have hspec := stepsAfterMin_spec τ x
  apply cycleOrder_le_of_pow_self τ hspec.1 hspec.2.1
  rw [hspec.2.2, ← hx]

private theorem stepsAfterMin_lt_of_ne_cycMin {n : ℕ} (τ : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : x ≠ cycMin τ x) :
    stepsAfterMin τ x < cycleOrder τ (cycMin τ x) := by
  apply lt_of_le_of_ne (stepsAfterMin_le_cycleOrder τ x)
  intro heq
  have hspec := stepsAfterMin_spec τ x
  rw [heq, pow_cycleOrder_self] at hspec
  exact hx hspec.2.2.symm

private theorem stepsAfterMin_apply_of_ne_cycMin {n : ℕ} (τ : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : x ≠ cycMin τ x) :
    stepsAfterMin τ (τ x) = stepsAfterMin τ x + 1 := by
  have hspec := stepsAfterMin_spec τ x
  have hlt := stepsAfterMin_lt_of_ne_cycMin τ hx
  have hord := cycleOrder_pos τ (cycMin τ x)
  have hle : stepsAfterMin τ (τ x) ≤ stepsAfterMin τ x + 1 := by
    apply stepsAfterMin_le τ (by omega) (by omega)
    rw [cycMin_apply, pow_succ']
    change τ ((τ ^ stepsAfterMin τ x) (cycMin τ x)) = τ x
    rw [hspec.2.2]
  apply le_antisymm hle
  by_contra hlt'
  have hlt2 : stepsAfterMin τ (τ x) ≤ stepsAfterMin τ x := by omega
  have hspec2 := stepsAfterMin_spec τ (τ x)
  rw [cycMin_apply] at hspec2
  by_cases h1 : stepsAfterMin τ (τ x) = 1
  · rw [h1, pow_one] at hspec2
    exact hx (τ.injective hspec2.2.2.symm)
  · have hpos : 1 ≤ stepsAfterMin τ (τ x) - 1 := by omega
    have hprev : (τ ^ (stepsAfterMin τ (τ x) - 1)) (cycMin τ x) = x := by
      apply τ.injective
      have := hspec2.2.2
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ stepsAfterMin τ (τ x)), pow_succ'] at this
      exact this
    have hle' := stepsAfterMin_le τ hpos (by omega) hprev
    omega

private theorem stepsAfterMin_apply_cycMin {n : ℕ} (τ : Equiv.Perm (Fin n)) {m : Fin n}
    (hm : m = cycMin τ m) :
    stepsAfterMin τ (τ m) = 1 := by
  have hspec := stepsAfterMin_spec τ (τ m)
  apply le_antisymm _ hspec.1
  have hn : 1 ≤ n := by have := m.isLt; omega
  apply stepsAfterMin_le τ (le_refl 1) hn
  rw [cycMin_apply, ← hm, pow_one]

def foataLe {n : ℕ} (τ : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  cycMin τ a < cycMin τ b ∨ (cycMin τ a = cycMin τ b ∧ stepsAfterMin τ a ≤ stepsAfterMin τ b)

instance instDecidableFoataLe {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    DecidableRel (foataLe τ) := fun a b => by
  unfold foataLe; infer_instance

theorem foataLe_antisymm {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Std.Antisymm (foataLe τ) := ⟨by
  intro a b hab hba
  rcases hab with h1 | ⟨hm, hs1⟩ <;> rcases hba with h2 | ⟨hm2, hs2⟩
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · rw [hm2] at h1; exact absurd h1 (lt_irrefl _)
  · rw [hm] at h2; exact absurd h2 (lt_irrefl _)
  · have hseq : stepsAfterMin τ a = stepsAfterMin τ b := le_antisymm hs1 hs2
    have ha := (stepsAfterMin_spec τ a).2.2
    have hb := (stepsAfterMin_spec τ b).2.2
    rw [← ha, ← hb, hm, hseq]⟩

theorem foataLe_trans {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    IsTrans (Fin n) (foataLe τ) := ⟨by
  intro a b c hab hbc
  rcases hab with h1 | ⟨hm1, hs1⟩ <;> rcases hbc with h2 | ⟨hm2, hs2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (hm2 ▸ h1)
  · exact Or.inl (hm1.symm ▸ h2)
  · exact Or.inr ⟨hm1.trans hm2, le_trans hs1 hs2⟩⟩

theorem foataLe_total {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Std.Total (foataLe τ) := ⟨by
  intro a b
  rcases lt_trichotomy (cycMin τ a) (cycMin τ b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total (stepsAfterMin τ a) (stepsAfterMin τ b) with h1 | h2
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
  · exact Or.inr (Or.inl hgt)⟩

def uncutList {n : ℕ} (τ : Equiv.Perm (Fin n)) : List (Fin n) :=
  letI : IsTrans (Fin n) (foataLe τ) := foataLe_trans τ
  letI : Std.Antisymm (foataLe τ) := foataLe_antisymm τ
  letI : Std.Total (foataLe τ) := foataLe_total τ
  (Finset.univ : Finset (Fin n)).sort (foataLe τ)

private theorem uncutList_length {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (uncutList τ).length = n := by
  let : IsTrans (Fin n) (foataLe τ) := foataLe_trans τ
  let : Std.Antisymm (foataLe τ) := foataLe_antisymm τ
  let : Std.Total (foataLe τ) := foataLe_total τ
  change ((Finset.univ : Finset (Fin n)).sort (foataLe τ)).length = n
  rw [Finset.length_sort, Finset.card_fin]

private theorem uncutList_nodup {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (uncutList τ).Nodup := by
  let : IsTrans (Fin n) (foataLe τ) := foataLe_trans τ
  let : Std.Antisymm (foataLe τ) := foataLe_antisymm τ
  let : Std.Total (foataLe τ) := foataLe_total τ
  exact Finset.sort_nodup _ _

private theorem uncutList_pairwise {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (uncutList τ).Pairwise (foataLe τ) := by
  let : IsTrans (Fin n) (foataLe τ) := foataLe_trans τ
  let : Std.Antisymm (foataLe τ) := foataLe_antisymm τ
  let : Std.Total (foataLe τ) := foataLe_total τ
  exact Finset.pairwise_sort _ _

/-- Inverse of `foataCutFun`: orders each cycle with its minimum last, then concatenates cycles
by increasing minimum. -/
noncomputable def foataUncutFun {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i : Fin n => (uncutList τ)[i.val]'(by rw [uncutList_length]; exact i.isLt))
    (by
      have hinj : Function.Injective
          (fun i : Fin n => (uncutList τ)[i.val]'(by rw [uncutList_length]; exact i.isLt)) := by
        intro i j hij
        have hnd := uncutList_nodup τ
        rw [List.nodup_iff_injective_getElem] at hnd
        have hfin : (⟨i.val, by rw [uncutList_length]; exact i.isLt⟩ : Fin (uncutList τ).length) =
            ⟨j.val, by rw [uncutList_length]; exact j.isLt⟩ := hnd hij
        exact Fin.ext (congrArg (Fin.val (n := (uncutList τ).length)) hfin)
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

private theorem foataUncutFun_lt_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (foataUncutFun τ).symm a < (foataUncutFun τ).symm b ↔ (foataLe τ a b ∧ a ≠ b) := by
  have hpw := List.pairwise_iff_getElem.mp (uncutList_pairwise τ)
  have hget : ∀ x : Fin n,
      (uncutList τ)[((foataUncutFun τ).symm x).val]'(by rw [uncutList_length]; exact ((foataUncutFun τ).symm x).isLt) = x := by
    intro x
    change foataUncutFun τ ((foataUncutFun τ).symm x) = x
    exact Equiv.apply_symm_apply _ _
  constructor
  · intro hlt
    have hle := hpw ((foataUncutFun τ).symm a).val ((foataUncutFun τ).symm b).val
      (by rw [uncutList_length]; exact ((foataUncutFun τ).symm a).isLt)
      (by rw [uncutList_length]; exact ((foataUncutFun τ).symm b).isLt) hlt
    rw [hget a, hget b] at hle
    exact ⟨hle, fun h => ne_of_lt hlt (congrArg (foataUncutFun τ).symm h)⟩
  · rintro ⟨hle, hne⟩
    by_contra hnot
    have hge : (foataUncutFun τ).symm b ≤ (foataUncutFun τ).symm a := not_lt.mp hnot
    have hneq : (foataUncutFun τ).symm b ≠ (foataUncutFun τ).symm a :=
      fun h => hne ((foataUncutFun τ).symm.injective h).symm
    have hlt_ba : (foataUncutFun τ).symm b < (foataUncutFun τ).symm a :=
      lt_of_le_of_ne hge hneq
    have hle_ba := hpw ((foataUncutFun τ).symm b).val ((foataUncutFun τ).symm a).val
      (by rw [uncutList_length]; exact ((foataUncutFun τ).symm b).isLt)
      (by rw [uncutList_length]; exact ((foataUncutFun τ).symm a).isLt) hlt_ba
    rw [hget b, hget a] at hle_ba
    exact hne ((foataLe_antisymm τ).antisymm a b hle hle_ba)

private theorem rtlMinima_foataUncutFun {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ rtlMinima (foataUncutFun τ) ↔ x = cycMin τ x := by
  let π := foataUncutFun τ
  rw [mem_rtlMinima_iff]
  constructor
  · intro hrtl
    by_contra hne
    have hle : foataLe τ x (cycMin τ x) := by
      refine Or.inr ⟨(cycMin_cycMin τ x).symm, ?_⟩
      rw [stepsAfterMin_of_eq_cycMin τ (cycMin_cycMin τ x).symm, cycMin_cycMin]
      exact le_of_lt (stepsAfterMin_lt_of_ne_cycMin τ hne)
    have hpos : π.symm x < π.symm (cycMin τ x) :=
      (foataUncutFun_lt_iff τ x (cycMin τ x)).mpr ⟨hle, hne⟩
    have hlt := hrtl (π.symm (cycMin τ x)) hpos
    rw [Equiv.apply_symm_apply] at hlt
    exact not_lt.mpr (cycMin_le τ x) hlt
  · intro hxm j hj
    have hlt_pos : π.symm x < π.symm (π j) := by simpa using hj
    obtain ⟨hle, hne⟩ := (foataUncutFun_lt_iff τ x (π j)).mp hlt_pos
    rcases hle with hcm | ⟨hcm, hst⟩
    · rw [← hxm] at hcm
      exact lt_of_lt_of_le hcm (cycMin_le τ (π j))
    · exfalso
      have hmax := stepsAfterMin_of_eq_cycMin τ hxm
      have hle_ord := stepsAfterMin_le_cycleOrder τ (π j)
      rw [← hcm] at hle_ord
      have hseq : stepsAfterMin τ x = stepsAfterMin τ (π j) := le_antisymm hst (hmax ▸ hle_ord)
      have ha := (stepsAfterMin_spec τ x).2.2
      have hb := (stepsAfterMin_spec τ (π j)).2.2
      exact hne (by rw [← ha, ← hb, hcm, hseq])

theorem foataCutFun_foataUncutFun {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    foataCutFun (foataUncutFun τ) = τ := by
  let π := foataUncutFun τ
  ext x
  rw [foataCutFun_apply]
  unfold foataPosMap
  split_ifs with hmin
  · rw [Equiv.apply_symm_apply] at hmin
    have hxm : x = cycMin τ x := (rtlMinima_foataUncutFun τ x).mp hmin
    have hpos_eq : pieceStart π (π.symm x) = π.symm (τ x) := by
      apply le_antisymm
      · by_contra hgt
        have hlt : π.symm (τ x) < pieceStart π (π.symm x) := not_le.mp hgt
        have hpos_ps : 0 < (pieceStart π (π.symm x)).val := by
          have : (π.symm (τ x)).val < (pieceStart π (π.symm x)).val := hlt
          omega
        let prevIdx : Fin n := ⟨(pieceStart π (π.symm x)).val - 1,
          by have := (pieceStart π (π.symm x)).isLt; omega⟩
        have hprev_rtl : π prevIdx ∈ rtlMinima π := pieceStart_is_start π (π.symm x) hpos_ps
        have hprev_cm : π prevIdx = cycMin τ (π prevIdx) :=
          (rtlMinima_foataUncutFun τ (π prevIdx)).mp hprev_rtl
        have hprev_lt_x : π.symm (π prevIdx) < π.symm x := by
          rw [Equiv.symm_apply_apply]
          have hps_le := pieceStart_le π (π.symm x)
          change (pieceStart π (π.symm x)).val - 1 < (π.symm x).val
          have : (pieceStart π (π.symm x)).val ≤ (π.symm x).val := hps_le
          omega
        have hle1 := ((foataUncutFun_lt_iff τ (π prevIdx) x).mp hprev_lt_x).1
        have hcm_lt : cycMin τ (π prevIdx) < cycMin τ x := by
          rcases hle1 with h | ⟨heq, _⟩
          · exact h
          · exfalso
            have hne := ((foataUncutFun_lt_iff τ (π prevIdx) x).mp hprev_lt_x).2
            exact hne (by rw [hprev_cm, heq, ← hxm])
        have htx_le_prev : π.symm (τ x) ≤ prevIdx := by
          change (π.symm (τ x)).val ≤ (pieceStart π (π.symm x)).val - 1
          have : (π.symm (τ x)).val < (pieceStart π (π.symm x)).val := hlt
          omega
        by_cases hteq : π.symm (τ x) = prevIdx
        · have htx_eq : τ x = π prevIdx := by rw [← hteq, Equiv.apply_symm_apply]
          have hcm_tx : cycMin τ (τ x) = cycMin τ x := cycMin_apply τ x
          rw [htx_eq] at hcm_tx
          exact ne_of_lt hcm_lt hcm_tx
        · have htx_lt_prev : π.symm (τ x) < π.symm (π prevIdx) := by
            rw [Equiv.symm_apply_apply]
            exact lt_of_le_of_ne htx_le_prev hteq
          have hle2 := ((foataUncutFun_lt_iff τ (τ x) (π prevIdx)).mp htx_lt_prev).1
          have hcm_tx : cycMin τ (τ x) = cycMin τ x := cycMin_apply τ x
          rcases hle2 with h | ⟨heq, _⟩
          · rw [hcm_tx] at h
            exact lt_irrefl _ (lt_trans hcm_lt h)
          · rw [hcm_tx] at heq
            exact ne_of_lt hcm_lt heq.symm
      · by_contra hgt
        have hlt : pieceStart π (π.symm x) < π.symm (τ x) := not_le.mp hgt
        let y := π (pieceStart π (π.symm x))
        have hy_lt_tx : π.symm y < π.symm (τ x) := by
          simpa [y] using hlt
        have hle_ytx := ((foataUncutFun_lt_iff τ y (τ x)).mp hy_lt_tx).1
        have hcm_tx : cycMin τ (τ x) = cycMin τ x := cycMin_apply τ x
        have hst_tx : stepsAfterMin τ (τ x) = 1 := stepsAfterMin_apply_cycMin τ hxm
        have hcm_y_lt : cycMin τ y < cycMin τ x := by
          rcases hle_ytx with h | ⟨heq, hst⟩
          · rwa [hcm_tx] at h
          · exfalso
            have hst_y1 : stepsAfterMin τ y = 1 := le_antisymm (hst_tx ▸ hst) (stepsAfterMin_spec τ y).1
            have hy_eq : y = τ x := by
              have h1 := (stepsAfterMin_spec τ y).2.2
              have h2 := (stepsAfterMin_spec τ (τ x)).2.2
              rw [← h1, ← h2, heq, hst_y1, hst_tx]
            exact ((foataUncutFun_lt_iff τ y (τ x)).mp hy_lt_tx).2 hy_eq
        have hcm_y_le : foataLe τ y (cycMin τ y) := by
          refine Or.inr ⟨(cycMin_cycMin τ y).symm, ?_⟩
          rw [stepsAfterMin_of_eq_cycMin τ (cycMin_cycMin τ y).symm, cycMin_cycMin]
          exact stepsAfterMin_le_cycleOrder τ y
        have hps_le_cmy : pieceStart π (π.symm x) ≤ π.symm (cycMin τ y) := by
          by_cases heq : y = cycMin τ y
          · rw [← heq]; simp [y]
          · exact le_of_lt (by
              have := (foataUncutFun_lt_iff τ y (cycMin τ y)).mpr ⟨hcm_y_le, heq⟩
              simpa [π, y] using this)
        have hcmy_lt_x : π.symm (cycMin τ y) < π.symm x :=
          (foataUncutFun_lt_iff τ (cycMin τ y) x).mpr
            ⟨Or.inl (by rw [cycMin_cycMin]; exact hcm_y_lt),
             fun h => ne_of_lt hcm_y_lt (by rw [← h, cycMin_cycMin])⟩
        have hcmy_rtl : π (π.symm (cycMin τ y)) ∈ rtlMinima π := by
          rw [Equiv.apply_symm_apply]
          exact (rtlMinima_foataUncutFun τ (cycMin τ y)).mpr (cycMin_cycMin τ y).symm
        have hpe_le : pieceEnd π (pieceStart π (π.symm x)) ≤ π.symm (cycMin τ y) :=
          pieceEnd_le π hps_le_cmy hcmy_rtl
        have hpe_eq : pieceEnd π (pieceStart π (π.symm x)) = π.symm x :=
          pieceEnd_pieceStart π (by rwa [Equiv.apply_symm_apply])
        rw [hpe_eq] at hpe_le
        exact not_lt.mpr hpe_le hcmy_lt_x
    rw [hpos_eq, Equiv.apply_symm_apply]
  · rw [Equiv.apply_symm_apply] at hmin
    have hx_ne : x ≠ cycMin τ x := fun h => hmin ((rtlMinima_foataUncutFun τ x).mpr h)
    have hcm_eq : cycMin τ (τ x) = cycMin τ x := cycMin_apply τ x
    have hst_eq : stepsAfterMin τ (τ x) = stepsAfterMin τ x + 1 :=
      stepsAfterMin_apply_of_ne_cycMin τ hx_ne
    have hne_xtx : x ≠ τ x := fun h => by
      have := congrArg (stepsAfterMin τ) h
      omega
    have hlt_xtx : π.symm x < π.symm (τ x) :=
      (foataUncutFun_lt_iff τ x (τ x)).mpr
        ⟨Or.inr ⟨hcm_eq.symm, by omega⟩, hne_xtx⟩
    have hsucc_eq : (⟨(π.symm x).val + 1, by
        have : (π.symm x).val < (π.symm (τ x)).val := hlt_xtx
        have := (π.symm (τ x)).isLt
        omega⟩ : Fin n) = π.symm (τ x) := by
      apply le_antisymm
      · change (π.symm x).val + 1 ≤ (π.symm (τ x)).val
        have : (π.symm x).val < (π.symm (τ x)).val := hlt_xtx
        omega
      · by_contra hgt
        let z := π ⟨(π.symm x).val + 1, by
          have : (π.symm x).val < (π.symm (τ x)).val := hlt_xtx
          have := (π.symm (τ x)).isLt
          omega⟩
        have hx_lt_z : π.symm x < π.symm z := by
          dsimp [z]; rw [Equiv.symm_apply_apply]
          change (π.symm x).val < (π.symm x).val + 1; omega
        have hz_lt_tx : π.symm z < π.symm (τ x) := by
          have hlt' : (⟨(π.symm x).val + 1, _⟩ : Fin n) < π.symm (τ x) := not_le.mp hgt
          simpa [z] using hlt'
        obtain ⟨hle1, hne1⟩ := (foataUncutFun_lt_iff τ x z).mp hx_lt_z
        obtain ⟨hle2, hne2⟩ := (foataUncutFun_lt_iff τ z (τ x)).mp hz_lt_tx
        rcases hle1 with hcm1 | ⟨hcm1, hs1⟩ <;> rcases hle2 with hcm2 | ⟨hcm2, hs2⟩
        · rw [hcm_eq] at hcm2; exact lt_irrefl _ (lt_trans hcm1 hcm2)
        · rw [hcm_eq] at hcm2; rw [hcm2] at hcm1; exact lt_irrefl _ hcm1
        · rw [hcm_eq] at hcm2; rw [← hcm1] at hcm2; exact lt_irrefl _ hcm2
        · have hst_cases : stepsAfterMin τ z = stepsAfterMin τ x ∨
              stepsAfterMin τ z = stepsAfterMin τ x + 1 := by omega
          rcases hst_cases with hsz | hsz
          · have ha := (stepsAfterMin_spec τ x).2.2
            have hb := (stepsAfterMin_spec τ z).2.2
            exact hne1 (by rw [← ha, ← hb, hcm1, hsz])
          · have ha := (stepsAfterMin_spec τ z).2.2
            have hb := (stepsAfterMin_spec τ (τ x)).2.2
            exact hne2 (by rw [← ha, ← hb, hcm2, hst_eq, hsz])
    have hidx : (⟨(π.symm x).val + 1, _⟩ : Fin n) = π.symm (τ x) := hsucc_eq
    rw [hidx, Equiv.apply_symm_apply]

theorem foataCutFun_bijective (n : ℕ) : Function.Bijective (@foataCutFun n) := by
  have hsurj : Function.Surjective (@foataCutFun n) :=
    fun τ => ⟨foataUncutFun τ, foataCutFun_foataUncutFun τ⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- Foata's fundamental transformation `foataCut n : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n)`. -/
noncomputable def foataCut (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  Equiv.ofBijective (@foataCutFun n) (foataCutFun_bijective n)

theorem foataCut_apply {n : ℕ} (π : Equiv.Perm (Fin n)) :
    foataCut n π = foataCutFun π := rfl

/-! ## Section 3: Composite Bijection `tauBij` and Three Set Equalities -/

/-- The Foata–peeling bijection `T ↦ τ(T) := foataCut (Ψ(T))` from `EWTableau n` onto `S_n`. -/
noncomputable def tauBij (n : ℕ) : EWTableau n ≃ Equiv.Perm (Fin n) :=
  (Psi n).trans (foataCut n)

/-- **Main Structural Theorem:** `tauBij n` carries:
1. `T.nonTopRows` to `{τ(x) : τ(x) < x}`,
2. `T.colsWithZero` to `{τ(x) : τ(x) > x}`,
3. `T.allOneCols` to `{x : τ(x) = x}`. -/
theorem tauBij_three_sets {n : ℕ} (T : EWTableau n) :
    T.nonTopRows = defValues (tauBij n T) ∧
    T.colsWithZero = excValues (tauBij n T) ∧
    T.allOneCols = fixedPoints (tauBij n T) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [psi_nonTopRows T, ← foataCutFun_defValues (Psi n T)]; rfl
  · rw [psi_colsWithZero_eq T, ← foataCutFun_excValues (Psi n T)]; rfl
  · rw [psi_allOneCols_eq T, ← foataCutFun_fixedPoints (Psi n T)]; rfl

/-- Relational characterization of the Selig–Smith–Steingrímsson word `π = Ψ(T)`:
`T`'s non-top rows are the descent bottoms of `π`, and cell `(r, c)` holds `1` iff
`r` precedes `c` in `π`. -/
def IsPsiWord {n : ℕ} (T : EWTableau n) (π : Equiv.Perm (Fin n)) : Prop :=
  T.nonTopRows = descentBottoms π ∧
  ∀ r ∈ T.nonTopRows, ∀ c : Fin n, c ∉ T.nonTopRows → r < c →
    ((T.entry (some r) c).val = 1 ↔ π.symm r < π.symm c)

/-- Relational characterization of Foata's right-to-left-minimum cycle cut `τ = F(π)`:
every non-minimum letter maps to the next letter in `π`, and every right-to-left minimum
maps back to the start of its piece. -/
def IsFoataCut {n : ℕ} (π τ : Equiv.Perm (Fin n)) : Prop :=
  (∀ (i : Fin n) (hi : i.val + 1 < n), π i ∉ rtlMinima π → τ (π i) = π ⟨i.val + 1, hi⟩) ∧
  (∀ (i : Fin n), π i ∈ rtlMinima π →
    ∃ s : Fin n, s ≤ i ∧
      (∀ q : Fin n, s ≤ q → q < i → π q ∉ rtlMinima π) ∧
      (s.val = 0 ∨ ∃ q : Fin n, q.val + 1 = s.val ∧ π q ∈ rtlMinima π) ∧
      τ (π i) = π s)

private theorem foataCutFun_isFoataCut {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsFoataCut π (foataCutFun π) := by
  refine ⟨?_, ?_⟩
  · intro i hi hnot
    rw [foataCutFun_apply, Equiv.symm_apply_apply]
    unfold foataPosMap
    simp only [hnot, ↓reduceDIte]
  · intro i hmin
    refine ⟨pieceStart π i, pieceStart_le π i, ?_, ?_, ?_⟩
    · intro q hsq hqi hqmin
      let prev := Finset.univ.filter (fun p : Fin n => p < i ∧ π p ∈ rtlMinima π)
      have hqmem : q ∈ prev := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqi, hqmin⟩
      have hne : prev.Nonempty := ⟨q, hqmem⟩
      have hle : q ≤ prev.max' hne := Finset.le_max' prev q hqmem
      have hps : (pieceStart π i).val = (prev.max' hne).val + 1 := by
        simp [pieceStart, prev, hne]
      have hsqv : (pieceStart π i).val ≤ q.val := hsq
      have hlev : q.val ≤ (prev.max' hne).val := hle
      omega
    · rcases Nat.eq_zero_or_pos (pieceStart π i).val with h0 | hpos
      · exact Or.inl h0
      · right
        refine ⟨⟨(pieceStart π i).val - 1, by have := (pieceStart π i).isLt; omega⟩, ?_, ?_⟩
        · dsimp only; omega
        · exact pieceStart_is_start π i hpos
    · rw [foataCutFun_apply, Equiv.symm_apply_apply]
      unfold foataPosMap
      simp only [hmin, ↓reduceDIte]

/-- Main Structural Theorem (bijective three-set law): for every `n`, there exist
bijections `ψ τ : EWTableau n ≃ Equiv.Perm (Fin n)` such that for every `T : EWTableau n`,
`ψ T` is the Selig–Smith–Steingrímsson word `Ψ(T)`, `τ T` is its Foata cycle cut `F(Ψ(T))`,
and `T.nonTopRows = defValues (τ T)`, `T.colsWithZero = excValues (τ T)`, and
`T.allOneCols = fixedPoints (τ T)`. -/
theorem ew_three_sets_bijection (n : ℕ) :
    ∃ (ψ τ : EWTableau n ≃ Equiv.Perm (Fin n)), ∀ T : EWTableau n,
      IsPsiWord T (ψ T) ∧
      IsFoataCut (ψ T) (τ T) ∧
      T.nonTopRows = defValues (τ T) ∧
      T.colsWithZero = excValues (τ T) ∧
      T.allOneCols = fixedPoints (τ T) :=
  ⟨Psi n, tauBij n, fun T =>
    ⟨⟨psi_nonTopRows T, fun _ hr _ hc hrc =>
        ⟨fun h => (psi_cell_one_iff T hr hc hrc).mp (Fin.ext h),
         fun h => congrArg Fin.val ((psi_cell_one_iff T hr hc hrc).mpr h)⟩⟩,
     foataCutFun_isFoataCut (Psi n T),
     (tauBij_three_sets T).1, (tauBij_three_sets T).2.1, (tauBij_three_sets T).2.2⟩⟩

/-- Joint distribution of `(rows - 1, cols containing 0)` on `EWTableau n` equals the joint
`(def, exc)` distribution on `S_n`. -/
theorem ew_joint_row_col0_eq_def_exc (n r c : ℕ) :
    Fintype.card { T : EWTableau n // T.nonTopRows.card = r ∧ T.colsWithZero.card = c } =
    Fintype.card { τ : Equiv.Perm (Fin n) // (defValues τ).card = r ∧ (excValues τ).card = c } := by
  refine Fintype.card_congr
    { toFun := fun ⟨T, hr, hc⟩ =>
        ⟨tauBij n T, by
          obtain ⟨h1, h2, _⟩ := tauBij_three_sets T
          exact ⟨h1 ▸ hr, h2 ▸ hc⟩⟩
      invFun := fun ⟨τ, hr, hc⟩ =>
        ⟨(tauBij n).symm τ, by
          obtain ⟨h1, h2, _⟩ := tauBij_three_sets ((tauBij n).symm τ)
          simp only [Equiv.apply_symm_apply] at h1 h2
          exact ⟨h1.symm ▸ hr, h2.symm ▸ hc⟩⟩
      left_inv := fun ⟨T, _, _⟩ => Subtype.ext ((tauBij n).symm_apply_apply T)
      right_inv := fun ⟨τ, _, _⟩ => Subtype.ext ((tauBij n).apply_symm_apply τ) }

/-- Symmetry of the joint `(rows - 1, cols containing 0)` distribution on EW-tableaux of size `n`
(via `τ ↦ τ⁻¹`). -/
theorem ew_joint_row_col0_symm (n r c : ℕ) :
    Fintype.card { T : EWTableau n // T.nonTopRows.card = r ∧ T.colsWithZero.card = c } =
    Fintype.card { T : EWTableau n // T.nonTopRows.card = c ∧ T.colsWithZero.card = r } := by
  rw [ew_joint_row_col0_eq_def_exc n r c, ew_joint_row_col0_eq_def_exc n c r]
  refine Fintype.card_congr
    { toFun := fun ⟨τ, hr, hc⟩ =>
        ⟨τ.symm, by rw [card_defValuesOn_symm, card_excValuesOn_symm]; exact ⟨hc, hr⟩⟩
      invFun := fun ⟨τ, hc, hr⟩ =>
        ⟨τ.symm, by rw [card_defValuesOn_symm, card_excValuesOn_symm]; exact ⟨hr, hc⟩⟩
      left_inv := fun ⟨τ, _, _⟩ => Subtype.ext (Equiv.symm_symm τ)
      right_inv := fun ⟨τ, _, _⟩ => Subtype.ext (Equiv.symm_symm τ) }

/-! ## Section 4: Eulerian Numbers & Unconditional Proof of Conjecture 53 -/

/-- Eulerian numbers `A(n, k)` via the classical Eulerian recurrence:
- `A(0, 0) = 1`, `A(0, k + 1) = 0`;
- `A(m + 1, 0) = 1`;
- `A(m + 1, k + 1) = (k + 2) * A(m, k + 1) + (m - k) * A(m, k)`. -/
def eulerianNumber : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => (k + 2) * eulerianNumber m (k + 1) + (m - k) * eulerianNumber m k

/-- Insert `Fin.last m` at position `p : Fin (m + 1)` into a permutation `σ : Equiv.Perm (Fin m)`. -/
def insertLast {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) where
  toFun i :=
    if hlt : i.val < p.val then
      (σ ⟨i.val, by have := p.isLt; omega⟩).castSucc
    else if heq : i.val = p.val then
      Fin.last m
    else
      (σ ⟨i.val - 1, by have := i.isLt; omega⟩).castSucc
  invFun y :=
    if hlast : y.val = m then
      p
    else
      let j := σ.symm ⟨y.val, by have := y.isLt; omega⟩
      if j.val < p.val then ⟨j.val, by have := j.isLt; omega⟩
      else ⟨j.val + 1, by have := j.isLt; omega⟩
  left_inv i := by
    dsimp only
    by_cases hlt : i.val < p.val
    · simp only [hlt, ↓reduceDIte]
      have hne : ((σ ⟨i.val, by have := p.isLt; omega⟩).castSucc).val ≠ m := by
        simp; exact ne_of_lt (σ _).isLt
      simp only [hne, ↓reduceDIte]
      have hsym : σ.symm ⟨((σ ⟨i.val, by have := p.isLt; omega⟩).castSucc).val,
          by have := (σ ⟨i.val, by have := p.isLt; omega⟩).isLt; omega⟩ =
          ⟨i.val, by have := p.isLt; omega⟩ := by
        simp
      simp only [hsym, hlt, ↓reduceIte]
    · by_cases heq : i.val = p.val
      · simp only [hlt, ↓reduceDIte]
        simp only [heq, ↓reduceDIte, Fin.val_last]
        exact Fin.ext heq.symm
      · simp only [hlt, heq, ↓reduceDIte]
        have hne : ((σ ⟨i.val - 1, by have := i.isLt; omega⟩).castSucc).val ≠ m := by
          simp; exact ne_of_lt (σ _).isLt
        simp only [hne, ↓reduceDIte]
        have hsym : σ.symm ⟨((σ ⟨i.val - 1, by have := i.isLt; omega⟩).castSucc).val,
            by have := (σ ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; omega⟩ =
            ⟨i.val - 1, by have := i.isLt; omega⟩ := by
          simp
        have hnotlt : ¬ (i.val - 1 < p.val) := by omega
        simp only [hsym, hnotlt, ↓reduceIte]
        ext; dsimp only; omega
  right_inv y := by
    dsimp only
    by_cases hlast : y.val = m
    · simp only [hlast, ↓reduceDIte, lt_irrefl]
      ext; simp [hlast]
    · simp only [hlast, ↓reduceDIte]
      let j := σ.symm ⟨y.val, by have := y.isLt; omega⟩
      have hj : σ j = ⟨y.val, by have := y.isLt; omega⟩ := Equiv.apply_symm_apply σ _
      by_cases hjp : j.val < p.val
      · simp only [j, hjp, ↓reduceIte, ↓reduceDIte]
        ext; change (σ j).val = y.val; rw [hj]
      · have hnotlt : ¬ (j.val + 1 < p.val) := by omega
        have hne : j.val + 1 ≠ p.val := by omega
        simp only [j, hjp, ↓reduceIte, hnotlt, hne, ↓reduceDIte]
        ext; change (σ ⟨j.val + 1 - 1, _⟩).val = y.val
        have : (⟨j.val + 1 - 1, by have := j.isLt; omega⟩ : Fin m) = j := by ext; simp
        rw [this, hj]

/-- `S_m × Fin (m + 1) ≃ S_{m+1}` inserts `Fin.last m` at the prescribed position. -/
def permSuccEquiv (m : ℕ) : Equiv.Perm (Fin m) × Fin (m + 1) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun := fun ⟨σ, p⟩ => insertLast σ p
  invFun π :=
    let p := π.symm (Fin.last m)
    have hnotlast : ∀ i : Fin m,
        (π (if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)).val < m := by
      intro i
      let idx : Fin (m + 1) := if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hne_p : idx ≠ p := by
        dsimp only [idx]
        split_ifs with h <;> intro heq <;> have hval := congrArg Fin.val heq <;> dsimp only at hval <;> omega
      have hne_last : π idx ≠ Fin.last m := by
        intro h
        apply hne_p
        exact π.injective (h.trans (Equiv.apply_symm_apply π (Fin.last m)).symm)
      have hlt := (π idx).isLt
      have hval_ne : (π idx).val ≠ m := fun hv => hne_last (Fin.ext (by simp [hv]))
      change (π idx).val < m
      omega
    have hnotlast_inv : ∀ y : Fin m, (π.symm y.castSucc).val ≠ p.val := by
      intro y heq
      have hfin : π.symm y.castSucc = p := Fin.ext heq
      have := congrArg π hfin
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      have hval := congrArg Fin.val this
      simp at hval
      exact ne_of_lt y.isLt hval
    let σ : Equiv.Perm (Fin m) :=
      { toFun := fun i => ⟨(π (if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)).val, hnotlast i⟩
        invFun := fun y =>
          let idx := π.symm y.castSucc
          if hlt : idx.val < p.val then ⟨idx.val, by have := p.isLt; omega⟩
          else ⟨idx.val - 1, by have := idx.isLt; have := hnotlast_inv y; omega⟩
        left_inv := fun i => by
          dsimp only
          let j : Fin (m + 1) := if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
          have hcast : (⟨(π j).val, hnotlast i⟩ : Fin m).castSucc = π j := Fin.ext rfl
          have hsym : π.symm (⟨(π j).val, hnotlast i⟩ : Fin m).castSucc = j := by
            rw [hcast, Equiv.symm_apply_apply]
          by_cases h : i.val < p.val
          · have hlt : (π.symm (⟨(π j).val, hnotlast i⟩ : Fin m).castSucc).val < p.val := by
              rw [hsym]; simp [j, h]
            simp only [j, hlt, ↓reduceDIte]
            ext; dsimp only; rw [hsym]; simp [j, h]
          · have hnot : ¬ ((π.symm (⟨(π j).val, hnotlast i⟩ : Fin m).castSucc).val < p.val) := by
              rw [hsym]; simp only [j, h, ↓reduceIte]; omega
            simp only [j, hnot, ↓reduceDIte]
            ext; dsimp only; rw [hsym]; simp [j, h]
        right_inv := fun y => by
          dsimp only
          let idx := π.symm y.castSucc
          have hne := hnotlast_inv y
          by_cases hlt : idx.val < p.val
          · simp only [idx, hlt, ↓reduceDIte, ↓reduceIte]
            ext; dsimp only
            have : (⟨idx.val, by omega⟩ : Fin (m + 1)) = idx := Fin.ext rfl
            rw [this, Equiv.apply_symm_apply]; rfl
          · have hnot : ¬ (idx.val - 1 < p.val) := by omega
            simp only [idx, hlt, ↓reduceDIte, hnot, ↓reduceIte]
            ext; dsimp only
            have : (⟨idx.val - 1 + 1, by have := idx.isLt; omega⟩ : Fin (m + 1)) = idx := by
              ext; dsimp only; omega
            rw [this, Equiv.apply_symm_apply]; rfl }
    (σ, p)
  left_inv := fun ⟨σ, p⟩ => by
    have hp : (insertLast σ p).symm (Fin.last m) = p := by
      simp [insertLast]
    apply Prod.ext
    · ext i
      change (insertLast σ p (if i.val < ((insertLast σ p).symm (Fin.last m)).val
        then ⟨i.val, _⟩ else ⟨i.val + 1, _⟩)).val = (σ i).val
      rw [hp]
      by_cases h : i.val < p.val
      · simp only [h, ↓reduceIte]
        unfold insertLast
        simp only [Equiv.coe_fn_mk, h, ↓reduceDIte]
        rfl
      · simp only [h, ↓reduceIte]
        have h1 : ¬ (i.val + 1 < p.val) := by omega
        have h2 : i.val + 1 ≠ p.val := by omega
        change (insertLast σ p ⟨i.val + 1, _⟩).val = (σ i).val
        unfold insertLast
        simp only [Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
        simp
    · exact hp
  right_inv := fun π => by
    ext i
    let p := π.symm (Fin.last m)
    change (insertLast _ p i).val = (π i).val
    unfold insertLast
    simp only [Equiv.coe_fn_mk]
    by_cases hlt : i.val < p.val
    · simp only [hlt, ↓reduceDIte]
      change (π (if i.val < p.val then ⟨i.val, _⟩ else ⟨i.val + 1, _⟩)).val = (π i).val
      simp only [hlt, ↓reduceIte]
    · by_cases heq : i.val = p.val
      · simp only [hlt, ↓reduceDIte]
        simp only [heq, ↓reduceDIte]
        have : i = p := Fin.ext heq
        rw [this, Equiv.apply_symm_apply]
      · simp only [hlt, heq, ↓reduceDIte]
        have hnot : ¬ (i.val - 1 < p.val) := by omega
        change (π (if i.val - 1 < p.val then ⟨i.val - 1, _⟩ else ⟨i.val - 1 + 1, _⟩)).val = (π i).val
        simp only [hnot, ↓reduceIte]
        have : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (m + 1)) = i := by
          ext; dsimp only; omega
        rw [this]

/-- Descent-position set of a permutation `π`, equinumerous with `descentBottoms π`. -/
def descentPos {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => ∃ hi : i.val + 1 < n, π ⟨i.val + 1, hi⟩ < π i)

theorem card_descentBottoms_eq_card_descentPos {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (descentBottoms π).card = (descentPos π).card := by
  apply Finset.card_bij (fun b _ => ⟨(π.symm b).val - 1, by have := (π.symm b).isLt; omega⟩)
  · intro b hb
    rw [mem_descentBottoms_iff] at hb
    obtain ⟨h0, hlt⟩ := hb
    simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by have := (π.symm b).isLt; omega, ?_⟩
    have heq : (⟨(π.symm b).val - 1 + 1, by have := (π.symm b).isLt; omega⟩ : Fin n) = π.symm b := by
      ext; dsimp only; omega
    rwa [heq, Equiv.apply_symm_apply]
  · intro b₁ hb₁ b₂ hb₂ h
    rw [mem_descentBottoms_iff] at hb₁ hb₂
    have hval := congrArg Fin.val h
    dsimp only at hval
    have h1 := hb₁.1
    have h2 := hb₂.1
    exact π.symm.injective (Fin.ext (by omega))
  · intro i hi
    simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hi', hlt⟩ := hi
    refine ⟨π ⟨i.val + 1, hi'⟩, (succ_mem_descentBottoms_iff π i hi').mpr hlt, ?_⟩
    ext; simp

/-- Predicate for insertion positions `p` that preserve the descent count of `σ : S_m` (`m ≥ 1`):
either `p = Fin.last m` or `(p - 1)` is already a descent position of `σ`. -/
def isPreservingPos {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Fin (m + 1)) : Prop :=
  p.val = m ∨ ∃ hp0 : 0 < p.val, ∃ hpm : p.val < m, σ ⟨p.val, hpm⟩ < σ ⟨p.val - 1, by omega⟩

instance instDecidableIsPreservingPos {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Fin (m + 1)) :
    Decidable (isPreservingPos σ p) := by
  unfold isPreservingPos; infer_instance

private theorem card_preservingPos {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter (fun p : Fin (m + 1) => isPreservingPos σ p)).card =
      (descentPos σ).card + 1 := by
  let S := Finset.univ.filter (fun p : Fin (m + 1) => isPreservingPos σ p)
  have hlast : Fin.last m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  rw [← Finset.card_erase_add_one hlast]
  congr 1
  apply Finset.card_bij (fun p _ => ⟨p.val - 1, by
    have hp := (Finset.mem_erase.mp ‹_›).1
    have hlt := p.isLt
    have hne : p.val ≠ m := fun hv => hp (Fin.ext (by simp [hv]))
    omega⟩)
  · intro p hp
    rw [Finset.mem_erase] at hp
    obtain ⟨hne, hpS⟩ := hp
    dsimp only [S] at hpS
    rw [Finset.mem_filter] at hpS
    have hpS' : isPreservingPos σ p := hpS.2
    unfold isPreservingPos at hpS'
    have hne_m : p.val ≠ m := fun hv => hne (Fin.ext (by simp [hv]))
    rcases hpS' with hm | ⟨hp0, hpm, hlt⟩
    · exact absurd hm hne_m
    · simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ?_⟩
      have heq : (⟨p.val - 1 + 1, by omega⟩ : Fin m) = ⟨p.val, hpm⟩ := by ext; dsimp only; omega
      rwa [heq]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_erase] at hp₁ hp₂
    have hne1 : p₁.val ≠ m := fun hv => hp₁.1 (Fin.ext (by simp [hv]))
    have hne2 : p₂.val ≠ m := fun hv => hp₂.1 (Fin.ext (by simp [hv]))
    have h1 := (Finset.mem_filter.mp hp₁.2).2.resolve_left hne1
    have h2 := (Finset.mem_filter.mp hp₂.2).2.resolve_left hne2
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have := h1.1
    have := h2.1
    exact Fin.ext (by omega)
  · intro i hi
    simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hi', hlt⟩ := hi
    refine ⟨⟨i.val + 1, by omega⟩, ?_, by ext; simp⟩
    rw [Finset.mem_erase]
    refine ⟨by intro h; have := congrArg Fin.val h; simp at this; omega, ?_⟩
    dsimp only [S]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Or.inr ⟨by dsimp only; omega, hi', ?_⟩⟩
    simpa using hlt

private theorem card_descentPos_insertLast {m : ℕ} (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m)) (p : Fin (m + 1)) :
    (descentPos (insertLast σ p)).card =
      if isPreservingPos σ p then (descentPos σ).card else (descentPos σ).card + 1 := by
  let π := insertLast σ p
  have hval_lt : ∀ (i : Fin (m + 1)) (hi : i.val < p.val),
      π i = (σ ⟨i.val, by have := p.isLt; omega⟩).castSucc := fun i hi => by
    change insertLast σ p i = _
    unfold insertLast
    simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte]
  have hval_eq : π p = Fin.last m := by
    change insertLast σ p p = _
    unfold insertLast
    simp only [Equiv.coe_fn_mk, lt_irrefl, ↓reduceDIte]
  have hval_gt : ∀ (i : Fin (m + 1)) (hi : p.val < i.val),
      π i = (σ ⟨i.val - 1, by have := i.isLt; omega⟩).castSucc := fun i hi => by
    have h1 : ¬ (i.val < p.val) := by omega
    have h2 : i.val ≠ p.val := by omega
    change insertLast σ p i = _
    unfold insertLast
    simp only [Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
  have hstep_map : ∀ i : Fin (m + 1), ∀ hi : i.val + 1 < m + 1,
      (π ⟨i.val + 1, hi⟩ < π i) ↔
        (if h1 : i.val + 1 < p.val then
          σ ⟨i.val + 1, by have := p.isLt; omega⟩ < σ ⟨i.val, by have := p.isLt; omega⟩
        else if i.val + 1 = p.val then
          False
        else if i.val = p.val then
          True
        else
          σ ⟨i.val, by omega⟩ < σ ⟨i.val - 1, by omega⟩) := by
    intro i hi
    split_ifs with h1 h2 h3
    · rw [hval_lt ⟨i.val + 1, hi⟩ h1, hval_lt i (by omega)]
      simp
    · have hfin : (⟨i.val + 1, hi⟩ : Fin (m + 1)) = p := Fin.ext h2
      rw [hfin, hval_eq, hval_lt i (by omega)]
      simp only [iff_false, not_lt]
      exact Fin.le_last _
    · have hfin : i = p := Fin.ext h3
      have hgt_step : p.val < (⟨i.val + 1, hi⟩ : Fin (m + 1)).val := by dsimp only; omega
      rw [hval_gt ⟨i.val + 1, hi⟩ hgt_step, show π i = Fin.last m by rw [hfin]; exact hval_eq]
      simp only [iff_true]
      exact Fin.castSucc_lt_last _
    · have hgt1 : p.val < (⟨i.val + 1, hi⟩ : Fin (m + 1)).val := by dsimp only; omega
      have hgt2 : p.val < i.val := by omega
      rw [hval_gt ⟨i.val + 1, hi⟩ hgt1, hval_gt i hgt2]
      simp
  by_cases hpm : p.val = m
  · have hpres : isPreservingPos σ p := Or.inl hpm
    simp only [hpres, ↓reduceIte]
    apply Finset.card_bij (fun i _ => ⟨i.val, by
      have hi := (Finset.mem_filter.mp ‹_›).2
      obtain ⟨hi', _⟩ := hi
      omega⟩)
    · intro i hi
      simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨hi', hlt⟩ := hi
      rw [hstep_map i hi'] at hlt
      by_cases h1 : i.val + 1 < p.val
      · simp only [h1, ↓reduceDIte] at hlt
        exact ⟨by omega, hlt⟩
      · have h2 : i.val + 1 = p.val := by omega
        simp only [h1, ↓reduceDIte] at hlt
        simp only [h2, ↓reduceIte] at hlt
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (Fin.val (n := m)) heq)
    · intro j hj
      simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨hj', hlt⟩ := hj
      refine ⟨j.castSucc, ?_, by ext; rfl⟩
      simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and]
      have hj_lt : j.castSucc.val + 1 < m + 1 := Nat.lt_succ_of_lt hj'
      refine ⟨hj_lt, ?_⟩
      rw [hstep_map j.castSucc hj_lt]
      have h1 : j.castSucc.val + 1 < p.val := by simp [hpm, hj']
      simp only [h1, ↓reduceDIte]
      exact hlt
  · have hplt : p.val < m := by have := p.isLt; omega
    have hp_in : p ∈ descentPos π := by
      simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ?_⟩
      rw [hstep_map p (by omega)]
      have h1 : ¬ (p.val + 1 < p.val) := by omega
      have h2 : p.val + 1 ≠ p.val := by omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
    rw [← Finset.card_erase_add_one hp_in]
    by_cases hp0 : p.val = 0
    · have hnotpres : ¬ isPreservingPos σ p := by
        unfold isPreservingPos
        rintro (h | ⟨h0, _⟩) <;> omega
      simp only [hnotpres, ↓reduceIte]
      congr 1
      apply Finset.card_bij (fun i _ => ⟨i.val - 1, by
        have := (Finset.mem_erase.mp ‹_›).1
        have := i.isLt
        omega⟩)
      · intro i hi
        rw [Finset.mem_erase] at hi
        obtain ⟨hne, hiD⟩ := hi
        simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hiD ⊢
        obtain ⟨hi', hlt⟩ := hiD
        rw [hstep_map i hi'] at hlt
        have hi0 : i.val ≠ 0 := fun hv => hne (Fin.ext (by omega))
        have h1 : ¬ (i.val + 1 < p.val) := by omega
        have h2 : i.val + 1 ≠ p.val := by omega
        have h3 : i.val ≠ p.val := by omega
        simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at hlt
        refine ⟨by omega, ?_⟩
        have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ := by
          ext; dsimp only; omega
        rwa [heq]
      · intro i₁ hi₁ i₂ hi₂ heq
        have hne1 : i₁.val ≠ 0 := fun hv => (Finset.mem_erase.mp hi₁).1 (Fin.ext (by omega))
        have hne2 : i₂.val ≠ 0 := fun hv => (Finset.mem_erase.mp hi₂).1 (Fin.ext (by omega))
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact Fin.ext (by omega)
      · intro j hj
        simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨hj', hlt⟩ := hj
        refine ⟨⟨j.val + 1, by omega⟩, ?_, by ext; simp⟩
        rw [Finset.mem_erase]
        refine ⟨by intro h; have := congrArg Fin.val h; dsimp only at this; omega, ?_⟩
        simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and]
        have hj_lt : (⟨j.val + 1, by omega⟩ : Fin (m + 1)).val + 1 < m + 1 := by dsimp only; omega
        refine ⟨hj_lt, ?_⟩
        rw [hstep_map ⟨j.val + 1, by omega⟩ hj_lt]
        have h1 : ¬ ((⟨j.val + 1, by omega⟩ : Fin (m + 1)).val + 1 < p.val) := by dsimp only; omega
        have h2 : (⟨j.val + 1, by omega⟩ : Fin (m + 1)).val + 1 ≠ p.val := by dsimp only; omega
        have h3 : (⟨j.val + 1, by omega⟩ : Fin (m + 1)).val ≠ p.val := by dsimp only; omega
        simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
        simpa using hlt
    · have hppos : 0 < p.val := Nat.pos_of_ne_zero hp0
      let pm1 : Fin m := ⟨p.val - 1, by omega⟩
      have hcard_er : ((descentPos π).erase p).card = ((descentPos σ).erase pm1).card := by
        apply Finset.card_bij (fun i _ =>
          if hil : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by
            have := i.isLt
            have hne := (Finset.mem_erase.mp ‹_›).1
            have : i.val ≠ p.val := fun hv => hne (Fin.ext hv)
            omega⟩)
        · intro i hi
          rw [Finset.mem_erase] at hi ⊢
          obtain ⟨hne, hiD⟩ := hi
          simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hiD ⊢
          obtain ⟨hi', hlt⟩ := hiD
          rw [hstep_map i hi'] at hlt
          have hne_v : i.val ≠ p.val := fun hv => hne (Fin.ext hv)
          by_cases hil : i.val < p.val
          · by_cases h2 : i.val + 1 = p.val
            · have h1 : ¬ (i.val + 1 < p.val) := by omega
              simp only [h1, ↓reduceDIte] at hlt
              simp only [h2, ↓reduceIte] at hlt
            · have h1 : i.val + 1 < p.val := by omega
              simp only [h1, ↓reduceDIte] at hlt
              simp only [hil, ↓reduceDIte]
              refine ⟨by intro h; have := congrArg Fin.val h; dsimp only [pm1] at this; omega,
                by omega, hlt⟩
          · have h1 : ¬ (i.val + 1 < p.val) := by omega
            have h2 : i.val + 1 ≠ p.val := by omega
            simp only [h1, h2, hne_v, ↓reduceDIte, ↓reduceIte] at hlt
            simp only [hil, ↓reduceDIte]
            refine ⟨by intro h; have := congrArg Fin.val h; dsimp only [pm1] at this; omega,
              by omega, ?_⟩
            have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ := by
              ext; dsimp only; omega
            rwa [heq]
        · intro i₁ hi₁ i₂ hi₂ heq
          have hne1 : i₁.val ≠ p.val := fun hv => (Finset.mem_erase.mp hi₁).1 (Fin.ext hv)
          have hne2 : i₂.val ≠ p.val := fun hv => (Finset.mem_erase.mp hi₂).1 (Fin.ext hv)
          have hval := congrArg Fin.val heq
          by_cases h1 : i₁.val < p.val <;> by_cases h2 : i₂.val < p.val
          · simp only [h1, h2, ↓reduceDIte] at hval; exact Fin.ext hval
          · simp only [h1, h2, ↓reduceDIte] at hval
            have hi1D := (Finset.mem_erase.mp hi₁).2
            simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi1D
            obtain ⟨hi1', hlt1⟩ := hi1D
            rw [hstep_map i₁ hi1'] at hlt1
            by_cases h1eq : i₁.val + 1 = p.val
            · have hn1 : ¬ (i₁.val + 1 < p.val) := by omega
              simp only [hn1, ↓reduceDIte] at hlt1
              simp only [h1eq, ↓reduceIte] at hlt1
            · omega
          · simp only [h1, h2, ↓reduceDIte] at hval
            have hi2D := (Finset.mem_erase.mp hi₂).2
            simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi2D
            obtain ⟨hi2', hlt2⟩ := hi2D
            rw [hstep_map i₂ hi2'] at hlt2
            by_cases h2eq : i₂.val + 1 = p.val
            · have hn2 : ¬ (i₂.val + 1 < p.val) := by omega
              simp only [hn2, ↓reduceDIte] at hlt2
              simp only [h2eq, ↓reduceIte] at hlt2
            · omega
          · simp only [h1, h2, ↓reduceDIte] at hval; exact Fin.ext (by omega)
        · intro j hj
          rw [Finset.mem_erase] at hj
          obtain ⟨hne, hjD⟩ := hj
          simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hjD
          obtain ⟨hj', hlt⟩ := hjD
          have hne_v : j.val ≠ p.val - 1 := fun hv => hne (Fin.ext hv)
          by_cases hjl : j.val < p.val - 1
          · refine ⟨j.castSucc, ?_, by simp [show j.val < p.val by omega]⟩
            rw [Finset.mem_erase]
            refine ⟨by intro h; have := congrArg Fin.val h; simp at this; omega, ?_⟩
            simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and]
            have hj_lt : j.castSucc.val + 1 < m + 1 := Nat.lt_succ_of_lt hj'
            refine ⟨hj_lt, ?_⟩
            rw [hstep_map j.castSucc hj_lt]
            have h1 : j.castSucc.val + 1 < p.val := by simp [Fin.val_castSucc]; omega
            simp only [h1, ↓reduceDIte]
            exact hlt
          · refine ⟨⟨j.val + 1, by omega⟩, ?_, by
              have hnot : ¬ (j.val + 1 < p.val) := by omega
              simp [hnot]⟩
            rw [Finset.mem_erase]
            refine ⟨by intro h; have := congrArg Fin.val h; dsimp only at this; omega, ?_⟩
            simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and]
            have hj_lt : (⟨j.val + 1, by omega⟩ : Fin (m + 1)).val + 1 < m + 1 := by dsimp only; omega
            refine ⟨hj_lt, ?_⟩
            rw [hstep_map ⟨j.val + 1, by omega⟩ hj_lt]
            have h1 : ¬ ((⟨j.val + 1, by omega⟩ : Fin (m + 1)).val + 1 < p.val) := by dsimp only; omega
            have h2 : (⟨j.val + 1, by omega⟩ : Fin (m + 1)).val + 1 ≠ p.val := by dsimp only; omega
            have h3 : (⟨j.val + 1, by omega⟩ : Fin (m + 1)).val ≠ p.val := by dsimp only; omega
            simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
            simpa using hlt
      rw [hcard_er]
      have hpm1_iff : pm1 ∈ descentPos σ ↔ isPreservingPos σ p := by
        simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and, isPreservingPos, pm1]
        constructor
        · rintro ⟨_, hlt⟩
          right
          refine ⟨hppos, hplt, ?_⟩
          have heq : (⟨p.val - 1 + 1, by omega⟩ : Fin m) = ⟨p.val, hplt⟩ := by
            ext; dsimp only; omega
          rwa [heq] at hlt
        · rintro (h | ⟨_, _, hlt⟩)
          · exact absurd h hpm
          · refine ⟨by omega, ?_⟩
            have heq : (⟨p.val - 1 + 1, by omega⟩ : Fin m) = ⟨p.val, hplt⟩ := by
              ext; dsimp only; omega
            rwa [heq]
      by_cases hpres : isPreservingPos σ p
      · simp only [hpres, ↓reduceIte]
        exact Finset.card_erase_add_one (hpm1_iff.mpr hpres)
      · simp only [hpres, ↓reduceIte]
        rw [Finset.erase_eq_of_notMem (mt hpm1_iff.mp hpres)]

/-- Number of permutations of `Fin n` with `k` descents equals `eulerianNumber n k`. -/
theorem card_perm_desCount_eq_eulerianNumber :
    ∀ (n k : ℕ), Fintype.card { π : Equiv.Perm (Fin n) // (descentBottoms π).card = k } =
      eulerianNumber n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      simp only [eulerianNumber]
      have hcard : Fintype.card { π : Equiv.Perm (Fin 0) // (descentBottoms π).card = 0 } = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨1, by simp [descentBottoms]⟩, fun ⟨π, _⟩ => Subtype.ext (Subsingleton.elim π 1)⟩
      exact hcard
    | succ k =>
      simp only [eulerianNumber]
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨π, h⟩ => ?_⟩
      have h0 : (descentBottoms π).card = 0 := by simp [descentBottoms]
      omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      intro k
      cases k with
      | zero =>
        simp only [eulerianNumber]
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨1, ?_⟩, fun ⟨π, _⟩ => Subtype.ext (Equiv.ext fun x => Fin.ext (by
          have := x.isLt; have := (π x).isLt; omega))⟩
        rw [card_descentBottoms_eq_card_descentPos, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨hi', _⟩ := hi
        omega
      | succ k =>
        simp only [eulerianNumber, mul_zero, zero_add, Nat.zero_sub, zero_mul]
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨π, h⟩ => ?_⟩
        rw [card_descentBottoms_eq_card_descentPos] at h
        have h0 : (descentPos π).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro i hi
          simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          obtain ⟨hi', _⟩ := hi
          omega
        omega
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      intro k
      have hconv : ∀ n' k',
          Fintype.card { π : Equiv.Perm (Fin n') // (descentBottoms π).card = k' } =
          Fintype.card { π : Equiv.Perm (Fin n') // (descentPos π).card = k' } := fun n' k' => by
        refine Fintype.card_congr
          (Equiv.subtypeEquivRight (fun π => by rw [card_descentBottoms_eq_card_descentPos]))
      rw [hconv (m + 1) k]
      have hbij : Fintype.card { π : Equiv.Perm (Fin (m + 1)) // (descentPos π).card = k } =
          Fintype.card { sp : Equiv.Perm (Fin m) × Fin (m + 1) //
            (if isPreservingPos sp.1 sp.2 then (descentPos sp.1).card else (descentPos sp.1).card + 1) = k } := by
        refine Fintype.card_congr
          { toFun := fun ⟨π, hπ⟩ =>
              ⟨(permSuccEquiv m).symm π, by
                have h := card_descentPos_insertLast hm1 ((permSuccEquiv m).symm π).1 ((permSuccEquiv m).symm π).2
                have heq : insertLast ((permSuccEquiv m).symm π).1 ((permSuccEquiv m).symm π).2 = π := by
                  simpa [permSuccEquiv] using (permSuccEquiv m).apply_symm_apply π
                rw [heq] at h
                omega⟩
            invFun := fun ⟨sp, hsp⟩ =>
              ⟨permSuccEquiv m sp, by
                change (descentPos (insertLast sp.1 sp.2)).card = k
                rw [card_descentPos_insertLast hm1 sp.1 sp.2]; exact hsp⟩
            left_inv := fun ⟨π, _⟩ => Subtype.ext ((permSuccEquiv m).apply_symm_apply π)
            right_inv := fun ⟨sp, _⟩ => Subtype.ext ((permSuccEquiv m).symm_apply_apply sp) }
      rw [hbij]
      cases k with
      | zero =>
        simp only [eulerianNumber]
        have hsplit : Fintype.card { sp : Equiv.Perm (Fin m) × Fin (m + 1) //
              (if isPreservingPos sp.1 sp.2 then (descentPos sp.1).card else (descentPos sp.1).card + 1) = 0 } =
            ∑ σ : Equiv.Perm (Fin m),
              (Finset.univ.filter (fun p : Fin (m + 1) =>
                (if isPreservingPos σ p then (descentPos σ).card else (descentPos σ).card + 1) = 0)).card := by
          classical
          rw [Fintype.card_subtype, ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
          congr 1; funext σ; rw [Finset.card_filter]
        rw [hsplit]
        have hterm : ∀ σ : Equiv.Perm (Fin m),
            (Finset.univ.filter (fun p : Fin (m + 1) =>
              (if isPreservingPos σ p then (descentPos σ).card else (descentPos σ).card + 1) = 0)).card =
            if (descentPos σ).card = 0 then 1 else 0 := by
          intro σ
          by_cases hd0 : (descentPos σ).card = 0
          · simp only [hd0, ↓reduceIte]
            have hfilt : Finset.univ.filter (fun p : Fin (m + 1) =>
                (if isPreservingPos σ p then 0 else 1) = 0) =
                Finset.univ.filter (fun p : Fin (m + 1) => isPreservingPos σ p) := by
              ext p; simp
            rw [hfilt, card_preservingPos, hd0]
          · simp only [hd0, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            split_ifs at hp
            omega
        simp_rw [hterm, ← Finset.card_filter, ← Fintype.card_subtype, ← hconv m 0, ih 0]
        cases m with
        | zero => omega
        | succ m' => rfl
      | succ k =>
        simp only [eulerianNumber]
        have hsplit : Fintype.card { sp : Equiv.Perm (Fin m) × Fin (m + 1) //
              (if isPreservingPos sp.1 sp.2 then (descentPos sp.1).card else (descentPos sp.1).card + 1) = k + 1 } =
            ∑ σ : Equiv.Perm (Fin m),
              (Finset.univ.filter (fun p : Fin (m + 1) =>
                (if isPreservingPos σ p then (descentPos σ).card else (descentPos σ).card + 1) = k + 1)).card := by
          classical
          rw [Fintype.card_subtype, ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
          congr 1; funext σ; rw [Finset.card_filter]
        rw [hsplit]
        have hterm : ∀ σ : Equiv.Perm (Fin m),
            (Finset.univ.filter (fun p : Fin (m + 1) =>
              (if isPreservingPos σ p then (descentPos σ).card else (descentPos σ).card + 1) = k + 1)).card =
            (if (descentPos σ).card = k + 1 then k + 2 else 0) +
            (if (descentPos σ).card = k then m - k else 0) := by
          intro σ
          by_cases hk1 : (descentPos σ).card = k + 1
          · have hne : k + 1 ≠ k := by omega
            simp only [hk1, hne, ↓reduceIte, add_zero]
            have hfilt : Finset.univ.filter (fun p : Fin (m + 1) =>
                (if isPreservingPos σ p then k + 1 else k + 1 + 1) = k + 1) =
                Finset.univ.filter (fun p : Fin (m + 1) => isPreservingPos σ p) := by
              ext p
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs <;> simp_all
            rw [hfilt, card_preservingPos, hk1]
          · by_cases hk0 : (descentPos σ).card = k
            · have hne : k ≠ k + 1 := by omega
              simp only [hk0, hne, ↓reduceIte, zero_add]
              have hfilt : Finset.univ.filter (fun p : Fin (m + 1) =>
                  (if isPreservingPos σ p then k else k + 1) = k + 1) =
                  Finset.univ.filter (fun p : Fin (m + 1) => ¬ isPreservingPos σ p) := by
                ext p
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                split_ifs <;> simp_all
              rw [hfilt]
              have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
                (p := fun p => isPreservingPos σ p)
              rw [card_preservingPos, hk0, Finset.card_fin] at hcompl
              omega
            · simp only [hk1, hk0, ↓reduceIte, add_zero, Finset.card_eq_zero,
                Finset.eq_empty_iff_forall_notMem]
              intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              split_ifs at hp <;> omega
        simp_rw [hterm, Finset.sum_add_distrib]
        have hs1 : (∑ σ : Equiv.Perm (Fin m), if (descentPos σ).card = k + 1 then k + 2 else 0) =
            (k + 2) * Fintype.card { σ : Equiv.Perm (Fin m) // (descentPos σ).card = k + 1 } := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            mul_comm, Fintype.card_subtype]
        have hs2 : (∑ σ : Equiv.Perm (Fin m), if (descentPos σ).card = k then m - k else 0) =
            (m - k) * Fintype.card { σ : Equiv.Perm (Fin m) // (descentPos σ).card = k } := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            mul_comm, Fintype.card_subtype]
        rw [hs1, hs2, ← hconv m (k + 1), ← hconv m k, ih (k + 1), ih k]

/-- Excedance count on `S_n` equals `eulerianNumber n k`. -/
theorem card_perm_excCount_eq_eulerianNumber (n k : ℕ) :
    Fintype.card { τ : Equiv.Perm (Fin n) // (excValues τ).card = k } = eulerianNumber n k := by
  rw [← card_perm_desCount_eq_eulerianNumber n k]
  refine Fintype.card_congr
    { toFun := fun ⟨τ, hτ⟩ =>
        ⟨(foataCut n).symm τ.symm, by
          have h := foataCutFun_defValues ((foataCut n).symm τ.symm)
          change defValues (foataCut n ((foataCut n).symm τ.symm)) = _ at h
          rw [Equiv.apply_symm_apply] at h
          rw [← h, card_defValuesOn_symm]
          exact hτ⟩
      invFun := fun ⟨π, hπ⟩ =>
        ⟨(foataCut n π).symm, by
          rw [card_excValuesOn_symm]
          change (defValues (foataCutFun π)).card = k
          rw [foataCutFun_defValues]
          exact hπ⟩
      left_inv := fun ⟨τ, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨π, _⟩ => Subtype.ext (by simp) }

/-- Ascent count on `S_n` equals `eulerianNumber n k` (via word reversal `i ↦ π (Fin.rev i)`). -/
theorem card_perm_ascCount_eq_eulerianNumber (n k : ℕ) :
    Fintype.card { π : Equiv.Perm (Fin n) // (ascentTops π).card = k } = eulerianNumber n k := by
  rw [← card_perm_desCount_eq_eulerianNumber n k]
  let revPerm : Equiv.Perm (Fin n) := Fin.revPerm
  have hrev_card : ∀ π : Equiv.Perm (Fin n),
      (ascentTops π).card = (descentBottoms (revPerm.trans π)).card := by
    intro π
    rw [card_descentBottoms_eq_card_descentPos]
    apply Finset.card_bij (fun b _ => Fin.rev ⟨(π.symm b).val, (π.symm b).isLt⟩)
    · intro b hb
      rw [mem_ascentTops_iff] at hb
      obtain ⟨h0, hlt⟩ := hb
      simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt_n : (Fin.rev (π.symm b)).val + 1 < n := by
        simp [Fin.val_rev]; have := (π.symm b).isLt; omega
      refine ⟨hlt_n, ?_⟩
      change π (Fin.rev ⟨(Fin.rev (π.symm b)).val + 1, hlt_n⟩) < π (Fin.rev (Fin.rev (π.symm b)))
      rw [Fin.rev_rev, Equiv.apply_symm_apply]
      have hprev : Fin.rev ⟨(Fin.rev (π.symm b)).val + 1, hlt_n⟩ = ⟨(π.symm b).val - 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; have := (π.symm b).isLt; omega
      rwa [hprev]
    · intro b₁ _ b₂ _ h
      exact π.symm.injective (Fin.rev_injective h)
    · intro i hi
      simp only [descentPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨hi', hlt⟩ := hi
      refine ⟨π (Fin.rev i), ?_, by ext; simp [Fin.val_rev]; omega⟩
      rw [mem_ascentTops_iff]
      have hsym : π.symm (π (Fin.rev i)) = Fin.rev i := Equiv.symm_apply_apply _ _
      have hpos : 0 < (π.symm (π (Fin.rev i))).val := by
        rw [hsym, Fin.val_rev]; omega
      refine ⟨hpos, ?_⟩
      have hprev : (⟨(π.symm (π (Fin.rev i))).val - 1, by omega⟩ : Fin n) = Fin.rev ⟨i.val + 1, hi'⟩ := by
        ext; dsimp only; rw [hsym]; simp [Fin.val_rev]; omega
      rw [hprev]
      exact hlt
  refine Fintype.card_congr
    { toFun := fun ⟨π, hπ⟩ => ⟨revPerm.trans π, by rw [← hrev_card π]; exact hπ⟩
      invFun := fun ⟨σ, hσ⟩ => ⟨revPerm.trans σ, by
        rw [hrev_card (revPerm.trans σ)]
        have hcomp : revPerm.trans (revPerm.trans σ) = σ := by
          ext i; simp [revPerm]
        rw [hcomp]; exact hσ⟩
      left_inv := fun ⟨π, _⟩ => Subtype.ext (by ext i; simp [revPerm])
      right_inv := fun ⟨σ, _⟩ => Subtype.ext (by ext i; simp [revPerm]) }

/-- **Conjecture 53 of Selig–Smith–Steingrímsson (EJC 25(3) 2018, #P3.14), proved for EVERY
`n ≥ 1` and `k : ℕ`:** the number of EW-tableaux of size `n` with `k` columns containing a `0`
equals the Eulerian number `A(n, k)` (counting `n`-permutations with `k` excedances). -/
theorem conjecture53_all_n (n : ℕ) (_hn : 1 ≤ n) (k : ℕ) :
    Fintype.card { T : EWTableau n // T.colsWithZero.card = k } = eulerianNumber n k := by
  rw [← card_perm_excCount_eq_eulerianNumber n k]
  refine Fintype.card_congr
    { toFun := fun ⟨T, hT⟩ => ⟨tauBij n T, by rw [← (tauBij_three_sets T).2.1]; exact hT⟩
      invFun := fun ⟨τ, hτ⟩ => ⟨(tauBij n).symm τ, by
        have h := (tauBij_three_sets ((tauBij n).symm τ)).2.1
        simp only [Equiv.apply_symm_apply] at h
        rw [h]; exact hτ⟩
      left_inv := fun ⟨T, _⟩ => Subtype.ext ((tauBij n).symm_apply_apply T)
      right_inv := fun ⟨τ, _⟩ => Subtype.ext ((tauBij n).apply_symm_apply τ) }

/-- Direct equinumerosity form of Conjecture 53 (valid for all `n : ℕ`, including `n = 0`). -/
theorem conjecture53_eq_excCount (n k : ℕ) :
    Fintype.card { T : EWTableau n // T.colsWithZero.card = k } =
    Fintype.card { τ : Equiv.Perm (Fin n) // (Finset.univ.filter (fun x => x < τ x)).card = k } := by
  have h1 : Fintype.card { T : EWTableau n // T.colsWithZero.card = k } =
      Fintype.card { τ : Equiv.Perm (Fin n) // (excValues τ).card = k } := by
    refine Fintype.card_congr
      { toFun := fun ⟨T, hT⟩ => ⟨tauBij n T, by rw [← (tauBij_three_sets T).2.1]; exact hT⟩
        invFun := fun ⟨τ, hτ⟩ => ⟨(tauBij n).symm τ, by
          have h := (tauBij_three_sets ((tauBij n).symm τ)).2.1
          simp only [Equiv.apply_symm_apply] at h
          rw [h]; exact hτ⟩
        left_inv := fun ⟨T, _⟩ => Subtype.ext ((tauBij n).symm_apply_apply T)
        right_inv := fun ⟨τ, _⟩ => Subtype.ext ((tauBij n).apply_symm_apply τ) }
  rw [h1]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun τ => by rw [card_excValuesOn]))

/-! ## Section 5: Generalized Set-Valued `(R1)` on Arbitrary Finite Linear Orders -/

/-- Conjugation of `tauBij` to an arbitrary finite linearly ordered label set `α` via
`Fintype.orderIsoFinOfCardEq`. -/
noncomputable def tauBijOn (α : Type*) [Fintype α] [LinearOrder α] :
    EWTableauOn α ≃ Equiv.Perm α :=
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  let conjPerm : Equiv.Perm (Fin (Fintype.card α)) ≃ Equiv.Perm α :=
    { toFun := fun τ => (e.toEquiv.trans τ).trans e.toEquiv.symm
      invFun := fun σ => (e.toEquiv.symm.trans σ).trans e.toEquiv
      left_inv := fun τ => by ext i; simp
      right_inv := fun σ => by ext x; simp }
  ((EWTableauOn.mapOrderIso e).trans (tauBij (Fintype.card α))).trans conjPerm

/-- **(R1) in full set-valued generality:** for any finite linear order `α`, `tauBijOn α`
carries `(nonTopRows, colsWithZero, allOneCols)` to `(defValuesOn, excValuesOn, fixedPointsOn)`. -/
theorem tauBijOn_three_sets {α : Type*} [Fintype α] [LinearOrder α] (T : EWTableauOn α) :
    T.nonTopRows = defValuesOn (tauBijOn α T) ∧
    T.colsWithZero = excValuesOn (tauBijOn α T) ∧
    T.allOneCols = fixedPointsOn (tauBijOn α T) := by
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  let T' := EWTableauOn.mapOrderIso e T
  let τ' := tauBij (Fintype.card α) T'
  obtain ⟨h1, h2, h3⟩ := tauBij_three_sets T'
  have hsymm : ∀ y : α, (tauBijOn α T).symm y = e.symm (τ'.symm (e y)) := fun y => rfl
  have happly : ∀ y : α, tauBijOn α T y = e.symm (τ' (e y)) := fun y => rfl
  refine ⟨?_, ?_, ?_⟩
  · ext y
    have hm : e y ∈ T'.nonTopRows ↔ y ∈ T.nonTopRows := by
      rw [EWTableauOn.mapOrderIso_nonTopRows]
      simp
    rw [← hm, h1]
    simp only [defValues, defValuesOn, Finset.mem_filter, Finset.mem_univ, true_and, hsymm]
    exact ⟨fun h => by simpa using e.symm.lt_iff_lt.mpr h,
           fun h => by simpa using e.lt_iff_lt.mpr h⟩
  · ext y
    have hm : e y ∈ T'.colsWithZero ↔ y ∈ T.colsWithZero := by
      rw [EWTableauOn.mapOrderIso_colsWithZero]
      simp
    rw [← hm, h2]
    simp only [excValues, excValuesOn, Finset.mem_filter, Finset.mem_univ, true_and, hsymm]
    exact ⟨fun h => by simpa using e.symm.lt_iff_lt.mpr h,
           fun h => by simpa using e.lt_iff_lt.mpr h⟩
  · ext y
    have hm : e y ∈ T'.allOneCols ↔ y ∈ T.allOneCols := by
      rw [EWTableauOn.mapOrderIso_allOneCols]
      simp
    rw [← hm, h3]
    simp only [fixedPoints, fixedPointsOn, Finset.mem_filter, Finset.mem_univ, true_and, happly]
    exact ⟨fun h => by rw [h, e.symm_apply_apply],
           fun h => by have := congrArg e h; simpa using this⟩

/-- Set-valued derangement corollary of **(R1)** used in the set-valued joint law:
EW-tableaux on `α` with non-top row set `R` and NO all-`1` columns are equinumerous with
derangements of `α` whose deficiency value set is `R` (equivalently excedance value set `Rᶜ`). -/
theorem ew_derangement_count_eq_perm {α : Type*} [Fintype α] [LinearOrder α] (R : Finset α) :
    Fintype.card { T : EWTableauOn α // T.nonTopRows = R ∧ T.allOneCols = ∅ } =
    Fintype.card { τ : Equiv.Perm α // defValuesOn τ = R ∧ fixedPointsOn τ = ∅ } := by
  refine Fintype.card_congr
    { toFun := fun ⟨T, hR, hZ⟩ =>
        ⟨tauBijOn α T, by
          obtain ⟨h1, _, h3⟩ := tauBijOn_three_sets T
          exact ⟨h1 ▸ hR, h3 ▸ hZ⟩⟩
      invFun := fun ⟨τ, hR, hZ⟩ =>
        ⟨(tauBijOn α).symm τ, by
          obtain ⟨h1, _, h3⟩ := tauBijOn_three_sets ((tauBijOn α).symm τ)
          simp only [Equiv.apply_symm_apply] at h1 h3
          exact ⟨h1.symm ▸ hR, h3.symm ▸ hZ⟩⟩
      left_inv := fun ⟨T, _, _⟩ => Subtype.ext ((tauBijOn α).symm_apply_apply T)
      right_inv := fun ⟨τ, _, _⟩ => Subtype.ext ((tauBijOn α).apply_symm_apply τ) }

end EwTableauxEulerian
