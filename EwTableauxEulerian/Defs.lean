/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Sort
public import Mathlib.Logic.Relation

public import Mathlib.Tactic.SplitIfs

/-!
# Core Definitions, Ferrers Orientations, and the Unique-Sink Bijection (`EwTableauxEulerian.Defs`)

Foundational definitions and unconditional theorems for Selig–Smith–Steingrímsson
(Electron. J. Combin. 25(3) (2018) #P3.14):

- **Graph orientations and bipolar counts:**
  - `Orientation`, `Orientation.Reachable`, `Orientation.IsAcyclic`, `Orientation.IsSource`,
    `Orientation.IsSink`, `Orientation.IsBipolar`, `bipolarCount`.
- **Literal Definition 1 of EW-tableaux:**
  - `EWTableauOn α` on any finite linear order `α`, and `EWTableau n := EWTableauOn (Fin n)`,
  - `cols`, `colsWithZero`, `allOneCols`, `rowsWithOne`, `allZeroRows`,
  - `EWTableauOn.mapOrderIso`.
- **Ferrers graph orientation equivalence:**
  - `ferrersGraphOn`, `ewEquivUniqueSink`: literal equivalence between EW-tableaux of shape
    `nonTopRows = R` and acyclic orientations of the Ferrers graph with unique sink `none`.
-/

@[expose] public section

namespace EwTableauxEulerian

open Finset

/-! ## Section 1: Graph Orientations, Acyclicity, Sources, Sinks, and Bipolar Counts -/

/-- An orientation of a simple graph `G`, represented as a Boolean adjacency predicate
selecting exactly one direction for every edge of `G` and `false` on non-edges. -/
@[ext]
structure Orientation {V : Type*} (G : SimpleGraph V) where
  dir : V → V → Bool
  adj_of_dir : ∀ u v, dir u v = true → G.Adj u v
  antisymm_of_adj : ∀ u v, G.Adj u v → dir u v = !dir v u

instance Orientation.instDecidableEq {V : Type*} [Fintype V] {G : SimpleGraph V} :
    DecidableEq (Orientation G) := fun O₁ O₂ =>
  decidable_of_iff (O₁.dir = O₂.dir) ⟨fun h => Orientation.ext h, fun h => congrArg Orientation.dir h⟩

instance Orientation.instFintype {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Fintype (Orientation G) :=
  Fintype.ofEquiv
    { d : V → V → Bool //
        (∀ u v, d u v = true → G.Adj u v) ∧
        (∀ u v, G.Adj u v → d u v = !d v u) }
    { toFun := fun ⟨d, h1, h2⟩ => ⟨d, h1, h2⟩
      invFun := fun O => ⟨O.dir, O.adj_of_dir, O.antisymm_of_adj⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

namespace Orientation

variable {V : Type*} {G : SimpleGraph V}

theorem dir_eq_false_of_not_adj (O : Orientation G) {u v : V} (h : ¬ G.Adj u v) :
    O.dir u v = false := by
  cases hdir : O.dir u v
  · rfl
  · exact absurd (O.adj_of_dir u v hdir) h

theorem dir_self (O : Orientation G) (v : V) : O.dir v v = false :=
  O.dir_eq_false_of_not_adj (G.loopless.irrefl v)

theorem dir_symm_eq_false (O : Orientation G) {u v : V} (h : O.dir u v = true) :
    O.dir v u = false := by
  have hadj := O.adj_of_dir u v h
  have hanti := O.antisymm_of_adj u v hadj
  rw [h] at hanti
  cases hvu : O.dir v u
  · rfl
  · rw [hvu] at hanti
    cases hanti

theorem dir_or_dir_of_adj (O : Orientation G) {u v : V} (h : G.Adj u v) :
    O.dir u v = true ∨ O.dir v u = true := by
  have hanti := O.antisymm_of_adj u v h
  cases huv : O.dir u v <;> cases hvu : O.dir v u <;> rw [huv, hvu] at hanti
  · cases hanti
  · exact Or.inr rfl
  · exact Or.inl rfl
  · cases hanti

theorem dir_eq_false_iff_rev_of_adj (O : Orientation G) {u v : V} (h : G.Adj u v) :
    O.dir u v = false ↔ O.dir v u = true := by
  have hanti := O.antisymm_of_adj u v h
  cases huv : O.dir u v <;> cases hvu : O.dir v u <;> rw [huv, hvu] at hanti
  · cases hanti
  · simp
  · simp
  · cases hanti

/-- Nonempty directed path reachability in `O`. -/
def Reachable (O : Orientation G) (u v : V) : Prop :=
  Relation.TransGen (fun x y => O.dir x y = true) u v

/-- An orientation is acyclic if no vertex has a nonempty directed path to itself. -/
def IsAcyclic (O : Orientation G) : Prop :=
  ∀ v : V, ¬ O.Reachable v v

/-- A vertex is a source if it has no incoming directed edge. -/
def IsSource (O : Orientation G) (u : V) : Prop :=
  ∀ w : V, O.dir w u = false

/-- A vertex is a sink if it has no outgoing directed edge. -/
def IsSink (O : Orientation G) (v : V) : Prop :=
  ∀ w : V, O.dir v w = false

/-- An orientation is bipolar with source `u` and sink `v` if it is acyclic, `u` is its
unique source, and `v` is its unique sink. -/
def IsBipolar (O : Orientation G) (u v : V) : Prop :=
  O.IsAcyclic ∧ (∀ x : V, O.IsSource x ↔ x = u) ∧ (∀ x : V, O.IsSink x ↔ x = v)

theorem not_isSource_of_dir (O : Orientation G) {w u : V} (h : O.dir w u = true) :
    ¬ O.IsSource u := by
  intro hs
  have := hs w
  simp [h] at this

theorem not_isSink_of_dir (O : Orientation G) {v w : V} (h : O.dir v w = true) :
    ¬ O.IsSink v := by
  intro hs
  have := hs w
  simp [h] at this

/-- Every nonempty finite subset of vertices in an acyclic orientation contains a local
source (a vertex with no incoming edge from within the subset). -/
theorem exists_source_in_finset [DecidableEq V] (O : Orientation G) (hacyc : O.IsAcyclic)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ u ∈ S, ∀ w ∈ S, O.dir w u = false := by
  classical
  let f : V → ℕ := fun x => (S.filter (fun z => O.Reachable z x)).card
  obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image S f hS
  refine ⟨u, huS, ?_⟩
  intro w hwS
  cases hwu : O.dir w u
  · rfl
  · exfalso
    have hss : S.filter (fun z => O.Reachable z w) ⊂ S.filter (fun z => O.Reachable z u) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨w, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨hwS, Relation.TransGen.single hwu⟩
        · simp [hacyc w]
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, Relation.TransGen.tail hz.2 hwu⟩
    have hlt : f w < f u := Finset.card_lt_card hss
    have hle : f u ≤ f w := hmin w hwS
    omega

/-- Every nonempty finite subset of vertices in an acyclic orientation contains a local
sink (a vertex with no outgoing edge to within the subset). -/
theorem exists_sink_in_finset [DecidableEq V] (O : Orientation G) (hacyc : O.IsAcyclic)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, O.dir v w = false := by
  classical
  let f : V → ℕ := fun x => (S.filter (fun z => O.Reachable x z)).card
  obtain ⟨v, hvS, hmin⟩ := Finset.exists_min_image S f hS
  refine ⟨v, hvS, ?_⟩
  intro w hwS
  cases hvw : O.dir v w
  · rfl
  · exfalso
    have hss : S.filter (fun z => O.Reachable w z) ⊂ S.filter (fun z => O.Reachable v z) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨w, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨hwS, Relation.TransGen.single hvw⟩
        · simp [hacyc w]
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, Relation.TransGen.head hvw hz.2⟩
    have hlt : f w < f v := Finset.card_lt_card hss
    have hle : f v ≤ f w := hmin w hwS
    omega

/-- In a finite acyclic orientation with unique source `u`, every vertex `x ≠ u` is
reachable from `u` by a nonempty directed path. -/
theorem reachable_of_unique_source [Fintype V] [DecidableEq V] (O : Orientation G)
    (hacyc : O.IsAcyclic) {u : V} (hsrc : ∀ x, O.IsSource x ↔ x = u) :
    ∀ x : V, x ≠ u → O.Reachable u x := by
  classical
  let f : V → ℕ := fun x => (Finset.univ.filter (fun z => O.Reachable z x)).card
  have main : ∀ k : ℕ, ∀ x : V, f x = k → x ≠ u → O.Reachable u x := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x hfx hxu
      have hns : ¬ O.IsSource x := by
        rw [hsrc]
        exact hxu
      unfold IsSource at hns
      push Not at hns
      obtain ⟨w, hwx⟩ := hns
      have hwx' : O.dir w x = true := by
        cases h : O.dir w x <;> simp_all
      by_cases hwu : w = u
      · subst hwu
        exact Relation.TransGen.single hwx'
      · have hss : Finset.univ.filter (fun z => O.Reachable z w) ⊂
            Finset.univ.filter (fun z => O.Reachable z x) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨w, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, Relation.TransGen.single hwx'⟩
            · simp [hacyc w]
          · intro z hz
            rw [Finset.mem_filter] at hz ⊢
            exact ⟨Finset.mem_univ z, Relation.TransGen.tail hz.2 hwx'⟩
        have hlt : f w < k := by
          rw [← hfx]
          exact Finset.card_lt_card hss
        exact Relation.TransGen.tail (ih (f w) hlt w rfl hwu) hwx'
  intro x hxu
  exact main (f x) x rfl hxu

/-- In a finite acyclic orientation with unique sink `v`, every vertex `x ≠ v` can reach
`v` by a nonempty directed path. -/
theorem reachable_of_unique_sink [Fintype V] [DecidableEq V] (O : Orientation G)
    (hacyc : O.IsAcyclic) {v : V} (hsnk : ∀ x, O.IsSink x ↔ x = v) :
    ∀ x : V, x ≠ v → O.Reachable x v := by
  classical
  let f : V → ℕ := fun x => (Finset.univ.filter (fun z => O.Reachable x z)).card
  have main : ∀ k : ℕ, ∀ x : V, f x = k → x ≠ v → O.Reachable x v := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x hfx hxv
      have hns : ¬ O.IsSink x := by
        rw [hsnk]
        exact hxv
      unfold IsSink at hns
      push Not at hns
      obtain ⟨w, hxw⟩ := hns
      have hxw' : O.dir x w = true := by
        cases h : O.dir x w <;> simp_all
      by_cases hwv : w = v
      · subst hwv
        exact Relation.TransGen.single hxw'
      · have hss : Finset.univ.filter (fun z => O.Reachable w z) ⊂
            Finset.univ.filter (fun z => O.Reachable x z) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨w, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, Relation.TransGen.single hxw'⟩
            · simp [hacyc w]
          · intro z hz
            rw [Finset.mem_filter] at hz ⊢
            exact ⟨Finset.mem_univ z, Relation.TransGen.head hxw' hz.2⟩
        have hlt : f w < k := by
          rw [← hfx]
          exact Finset.card_lt_card hss
        exact Relation.TransGen.head hxw' (ih (f w) hlt w rfl hwv)
  intro x hxv
  exact main (f x) x rfl hxv

end Orientation

/-- Number of bipolar (acyclic, unique source `u`, unique sink `v`) orientations of `G`. -/
noncomputable def bipolarCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ := by
  classical
  exact Fintype.card { O : Orientation G // O.IsBipolar u v }

/-! ## Section 2: Literal Definition 1 of EW-Tableaux -/

/-- Strict order on row labels `Option α` where `none` is the top row `0` (strictly below
every non-top row `some r`). -/
def rowLt {α : Type*} [LinearOrder α] : Option α → Option α → Prop
  | none, some _ => True
  | some r₁, some r₂ => r₁ < r₂
  | _, _ => False

instance instDecidableRowLt {α : Type*} [LinearOrder α] : DecidableRel (@rowLt α _) := by
  intro a b
  cases a <;> cases b <;> unfold rowLt <;> infer_instance

/-- Cell predicate of the Ferrers shape with non-top row labels `R ⊆ α` and column labels `Rᶜ`:
the top row `none` meets every column `c ∉ R`, and a non-top row `some r` (`r ∈ R`) meets
column `c ∉ R` iff `r < c`. -/
def isCell {α : Type*} [LinearOrder α] (R : Finset α) (r : Option α) (c : α) : Prop :=
  c ∉ R ∧ match r with
    | none => True
    | some r' => r' ∈ R ∧ r' < c

instance instDecidableIsCell {α : Type*} [LinearOrder α] (R : Finset α) (r : Option α) (c : α) :
    Decidable (isCell R r c) := by
  cases r <;> unfold isCell <;> infer_instance

/-- Literal Definition 1 of an EW-tableau on a finite linearly ordered label set `α`
(Selig–Smith–Steingrímsson, Electron. J. Combin. 25(3) (2018) #P3.14):
1. `top_row_ones`: the top row (`none`) holds `1` in every cell;
2. `nonTop_row_has_zero`: every non-top row `r ∈ nonTopRows` contains at least one `0`;
3. `no_forbidden_rect`: no four cells forming the corners of a rectangle have `0`s in two
   diagonally opposite corners and `1`s in the other two.
Cells outside the shape are normalized to `0` (`entry_default`) so equality is extensional. -/
structure EWTableauOn (α : Type*) [Fintype α] [LinearOrder α] where
  nonTopRows : Finset α
  entry : Option α → α → Fin 2
  top_row_ones : ∀ c : α, c ∉ nonTopRows → entry none c = 1
  nonTop_row_has_zero : ∀ r ∈ nonTopRows,
    ∃ c : α, c ∉ nonTopRows ∧ r < c ∧ entry (some r) c = 0
  no_forbidden_rect : ∀ (r₁ r₂ : Option α) (c₁ c₂ : α),
    isCell nonTopRows r₁ c₁ → isCell nonTopRows r₁ c₂ →
    isCell nonTopRows r₂ c₁ → isCell nonTopRows r₂ c₂ →
    rowLt r₁ r₂ → c₁ < c₂ →
    ¬ ((entry r₁ c₁ = 0 ∧ entry r₂ c₂ = 0 ∧ entry r₁ c₂ = 1 ∧ entry r₂ c₁ = 1) ∨
       (entry r₁ c₁ = 1 ∧ entry r₂ c₂ = 1 ∧ entry r₁ c₂ = 0 ∧ entry r₂ c₁ = 0))
  entry_default : ∀ (r : Option α) (c : α), ¬ isCell nonTopRows r c → entry r c = 0

/-- An EW-tableau of size `n` (south-east border labels `0, 1, ..., n` represented as top
row `none` and `Fin n` for `1, ..., n`). -/
abbrev EWTableau (n : ℕ) := EWTableauOn (Fin n)

@[ext]
theorem EWTableauOn.ext {α : Type*} [Fintype α] [LinearOrder α]
    {T₁ T₂ : EWTableauOn α}
    (hR : T₁.nonTopRows = T₂.nonTopRows)
    (hE : ∀ (r : Option α) (c : α), isCell T₁.nonTopRows r c → T₁.entry r c = T₂.entry r c) :
    T₁ = T₂ := by
  cases T₁ with | mk R₁ e₁ t₁ z₁ f₁ d₁ =>
  cases T₂ with | mk R₂ e₂ t₂ z₂ f₂ d₂ =>
  simp only at hR hE
  subst hR
  congr
  funext r c
  by_cases hc : isCell R₁ r c
  · exact hE r c hc
  · rw [d₁ r c hc, d₂ r c hc]

instance EWTableauOn.instDecidableEq {α : Type*} [Fintype α] [LinearOrder α] :
    DecidableEq (EWTableauOn α) := fun T₁ T₂ =>
  decidable_of_iff (T₁.nonTopRows = T₂.nonTopRows ∧ T₁.entry = T₂.entry)
    ⟨fun ⟨hR, hE⟩ => EWTableauOn.ext hR (fun r c _ => congrFun (congrFun hE r) c),
     fun h => h ▸ ⟨rfl, rfl⟩⟩

noncomputable instance EWTableauOn.instFintype {α : Type*} [Fintype α] [LinearOrder α] :
    Fintype (EWTableauOn α) := by
  classical
  exact Fintype.ofEquiv
    { p : Finset α × (Option α → α → Fin 2) //
        (∀ c : α, c ∉ p.1 → p.2 none c = 1) ∧
        (∀ r ∈ p.1, ∃ c : α, c ∉ p.1 ∧ r < c ∧ p.2 (some r) c = 0) ∧
        (∀ (r₁ r₂ : Option α) (c₁ c₂ : α),
          isCell p.1 r₁ c₁ → isCell p.1 r₁ c₂ →
          isCell p.1 r₂ c₁ → isCell p.1 r₂ c₂ →
          rowLt r₁ r₂ → c₁ < c₂ →
          ¬ ((p.2 r₁ c₁ = 0 ∧ p.2 r₂ c₂ = 0 ∧ p.2 r₁ c₂ = 1 ∧ p.2 r₂ c₁ = 1) ∨
             (p.2 r₁ c₁ = 1 ∧ p.2 r₂ c₂ = 1 ∧ p.2 r₁ c₂ = 0 ∧ p.2 r₂ c₁ = 0))) ∧
        (∀ (r : Option α) (c : α), ¬ isCell p.1 r c → p.2 r c = 0) }
    { toFun := fun ⟨⟨R, e⟩, h1, h2, h3, h4⟩ => ⟨R, e, h1, h2, h3, h4⟩
      invFun := fun T => ⟨⟨T.nonTopRows, T.entry⟩, T.top_row_ones, T.nonTop_row_has_zero,
        T.no_forbidden_rect, T.entry_default⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by omega

theorem fin2_ne_zero_iff (x : Fin 2) : x ≠ 0 ↔ x = 1 := by omega

theorem fin2_ne_one_iff (x : Fin 2) : x ≠ 1 ↔ x = 0 := by omega

namespace EWTableauOn

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Column label set `C = α \ R`. -/
def cols (T : EWTableauOn α) : Finset α := T.nonTopRowsᶜ

/-- Labels of columns containing at least one `0` (`X(T)`). -/
def colsWithZero (T : EWTableauOn α) : Finset α :=
  T.cols.filter (fun c => ∃ r ∈ T.nonTopRows, r < c ∧ T.entry (some r) c = 0)

/-- Labels of all-`1` columns (`Z(T)`). -/
def allOneCols (T : EWTableauOn α) : Finset α :=
  T.cols.filter (fun c => ∀ r ∈ T.nonTopRows, r < c → T.entry (some r) c = 1)

/-- Labels of non-top rows containing at least one `1` (`Y(T)`). -/
def rowsWithOne (T : EWTableauOn α) : Finset α :=
  T.nonTopRows.filter (fun r => ∃ c ∈ T.cols, r < c ∧ T.entry (some r) c = 1)

/-- Labels of all-`0` non-top rows (`W(T)`). -/
def allZeroRows (T : EWTableauOn α) : Finset α :=
  T.nonTopRows.filter (fun r => ∀ c ∈ T.cols, r < c → T.entry (some r) c = 0)

theorem mem_cols_iff (T : EWTableauOn α) (c : α) :
    c ∈ T.cols ↔ c ∉ T.nonTopRows := by
  simp [cols]

theorem mem_colsWithZero_iff (T : EWTableauOn α) (c : α) :
    c ∈ T.colsWithZero ↔ c ∉ T.nonTopRows ∧ ∃ r ∈ T.nonTopRows, r < c ∧ T.entry (some r) c = 0 := by
  simp [colsWithZero, cols]

theorem mem_allOneCols_iff (T : EWTableauOn α) (c : α) :
    c ∈ T.allOneCols ↔ c ∉ T.nonTopRows ∧ ∀ r ∈ T.nonTopRows, r < c → T.entry (some r) c = 1 := by
  simp [allOneCols, cols]

theorem mem_rowsWithOne_iff (T : EWTableauOn α) (r : α) :
    r ∈ T.rowsWithOne ↔ r ∈ T.nonTopRows ∧ ∃ c, c ∉ T.nonTopRows ∧ r < c ∧ T.entry (some r) c = 1 := by
  simp [rowsWithOne, cols]

theorem mem_allZeroRows_iff (T : EWTableauOn α) (r : α) :
    r ∈ T.allZeroRows ↔ r ∈ T.nonTopRows ∧ ∀ c, c ∉ T.nonTopRows → r < c → T.entry (some r) c = 0 := by
  simp [allZeroRows, cols]

theorem disjoint_colsWithZero_allOneCols (T : EWTableauOn α) :
    Disjoint T.colsWithZero T.allOneCols := by
  rw [Finset.disjoint_left]
  intro c hc0 hc1
  rw [mem_colsWithZero_iff] at hc0
  rw [mem_allOneCols_iff] at hc1
  obtain ⟨_, r, hr, hrc, h0⟩ := hc0
  have h1 := hc1.2 r hr hrc
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem colsWithZero_union_allOneCols (T : EWTableauOn α) :
    T.colsWithZero ∪ T.allOneCols = T.cols := by
  ext c
  simp only [Finset.mem_union, mem_colsWithZero_iff, mem_allOneCols_iff, mem_cols_iff]
  constructor
  · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  · intro hc
    by_cases h : ∃ r ∈ T.nonTopRows, r < c ∧ T.entry (some r) c = 0
    · exact Or.inl ⟨hc, h⟩
    · refine Or.inr ⟨hc, fun r hr hrc => ?_⟩
      have hne : T.entry (some r) c ≠ 0 := fun h0 => h ⟨r, hr, hrc, h0⟩
      exact (fin2_ne_zero_iff _).mp hne

theorem disjoint_rowsWithOne_allZeroRows (T : EWTableauOn α) :
    Disjoint T.rowsWithOne T.allZeroRows := by
  rw [Finset.disjoint_left]
  intro r hr1 hr0
  rw [mem_rowsWithOne_iff] at hr1
  rw [mem_allZeroRows_iff] at hr0
  obtain ⟨_, c, hc, hrc, h1⟩ := hr1
  have h0 := hr0.2 c hc hrc
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem rowsWithOne_union_allZeroRows (T : EWTableauOn α) :
    T.rowsWithOne ∪ T.allZeroRows = T.nonTopRows := by
  ext r
  simp only [Finset.mem_union, mem_rowsWithOne_iff, mem_allZeroRows_iff]
  constructor
  · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  · intro hr
    by_cases h : ∃ c, c ∉ T.nonTopRows ∧ r < c ∧ T.entry (some r) c = 1
    · exact Or.inl ⟨hr, h⟩
    · refine Or.inr ⟨hr, fun c hc hrc => ?_⟩
      have hne : T.entry (some r) c ≠ 1 := fun h1 => h ⟨c, hc, hrc, h1⟩
      exact (fin2_ne_one_iff _).mp hne

/-- The maximum border label is never a non-top row (equivalently, label `n` is always a column). -/
theorem last_not_mem_nonTopRows {n : ℕ} (T : EWTableau (n + 1)) :
    Fin.last n ∉ T.nonTopRows := by
  intro hmem
  obtain ⟨c, _, hlt, _⟩ := T.nonTop_row_has_zero (Fin.last n) hmem
  exact not_lt.mpr (Fin.le_last c) hlt

/-- Order-agnostic form of Condition 3: no 4-cycle of alternating `0` and `1` entries exists. -/
theorem no_directed_four_cycle (T : EWTableauOn α)
    {r₁ r₂ c₁ c₂ : α} (hr₁ : r₁ ∈ T.nonTopRows) (hr₂ : r₂ ∈ T.nonTopRows)
    (hc₁ : c₁ ∉ T.nonTopRows) (hc₂ : c₂ ∉ T.nonTopRows)
    (hrne : r₁ ≠ r₂) (hcne : c₁ ≠ c₂)
    (h11 : r₁ < c₁) (h12 : r₁ < c₂) (h21 : r₂ < c₁) (h22 : r₂ < c₂) :
    ¬ (T.entry (some r₁) c₁ = 0 ∧ T.entry (some r₂) c₁ = 1 ∧
       T.entry (some r₂) c₂ = 0 ∧ T.entry (some r₁) c₂ = 1) := by
  rintro ⟨e11, e21, e22, e12⟩
  have c11 : isCell T.nonTopRows (some r₁) c₁ := ⟨hc₁, hr₁, h11⟩
  have c12 : isCell T.nonTopRows (some r₁) c₂ := ⟨hc₂, hr₁, h12⟩
  have c21 : isCell T.nonTopRows (some r₂) c₁ := ⟨hc₁, hr₂, h21⟩
  have c22 : isCell T.nonTopRows (some r₂) c₂ := ⟨hc₂, hr₂, h22⟩
  rcases lt_or_gt_of_ne hrne with hrr | hrr <;> rcases lt_or_gt_of_ne hcne with hcc | hcc
  · exact T.no_forbidden_rect (some r₁) (some r₂) c₁ c₂ c11 c12 c21 c22 hrr hcc
      (Or.inl ⟨e11, e22, e12, e21⟩)
  · exact T.no_forbidden_rect (some r₁) (some r₂) c₂ c₁ c12 c11 c22 c21 hrr hcc
      (Or.inr ⟨e12, e21, e11, e22⟩)
  · exact T.no_forbidden_rect (some r₂) (some r₁) c₁ c₂ c21 c22 c11 c12 hrr hcc
      (Or.inr ⟨e21, e12, e22, e11⟩)
  · exact T.no_forbidden_rect (some r₂) (some r₁) c₂ c₁ c22 c21 c12 c11 hrr hcc
      (Or.inl ⟨e22, e11, e21, e12⟩)

/-- Transport an EW-tableau along an order isomorphism `e : α ≃o β`. -/
def mapOrderIso {β : Type*} [Fintype β] [LinearOrder β] (e : α ≃o β) :
    EWTableauOn α ≃ EWTableauOn β where
  toFun T :=
    { nonTopRows := T.nonTopRows.map e.toEquiv.toEmbedding
      entry := fun r c => T.entry (r.map e.symm) (e.symm c)
      top_row_ones := fun c hc => by
        have hc' : e.symm c ∉ T.nonTopRows := by
          intro hm
          apply hc
          exact Finset.mem_map.mpr ⟨e.symm c, hm, e.apply_symm_apply c⟩
        exact T.top_row_ones (e.symm c) hc'
      nonTop_row_has_zero := fun r hr => by
        obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.mp hr
        obtain ⟨c₀, hc₀, hlt, h0⟩ := T.nonTop_row_has_zero r₀ hr₀
        refine ⟨e c₀, ?_, e.lt_iff_lt.mpr hlt, ?_⟩
        · intro hm
          obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hm
          exact hc₀ (e.injective hxe ▸ hx)
        · simpa using h0
      no_forbidden_rect := fun r₁ r₂ c₁ c₂ hc11 hc12 hc21 hc22 hrl hcl => by
        have hcell : ∀ r c, isCell (T.nonTopRows.map e.toEquiv.toEmbedding) r c →
            isCell T.nonTopRows (r.map e.symm) (e.symm c) := by
          intro r c ⟨hc, hr⟩
          refine ⟨?_, ?_⟩
          · intro hm
            exact hc (Finset.mem_map.mpr ⟨e.symm c, hm, e.apply_symm_apply c⟩)
          · cases r with
            | none => trivial
            | some x =>
              obtain ⟨hxR, hxc⟩ := hr
              obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hxR
              refine ⟨by simpa using hx₀, ?_⟩
              simpa [e.symm.lt_iff_lt] using e.symm.lt_iff_lt.mpr hxc
        have hrl' : rowLt (r₁.map e.symm) (r₂.map e.symm) := by
          cases r₁ <;> cases r₂ <;> simp only [Option.map, rowLt] at hrl ⊢
          exact e.symm.lt_iff_lt.mpr hrl
        exact T.no_forbidden_rect (r₁.map e.symm) (r₂.map e.symm) (e.symm c₁) (e.symm c₂)
          (hcell r₁ c₁ hc11) (hcell r₁ c₂ hc12) (hcell r₂ c₁ hc21) (hcell r₂ c₂ hc22)
          hrl' (e.symm.lt_iff_lt.mpr hcl)
      entry_default := fun r c hnc => by
        apply T.entry_default
        intro hc
        apply hnc
        refine ⟨?_, ?_⟩
        · intro hm
          obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hm
          have hxc : e.symm c = x := by
            apply e.injective
            rw [e.apply_symm_apply]
            exact hxe.symm
          exact hc.1 (hxc ▸ hx)
        · cases r with
          | none => trivial
          | some x =>
            obtain ⟨hxR, hxc⟩ := hc.2
            refine ⟨Finset.mem_map.mpr ⟨e.symm x, hxR, e.apply_symm_apply x⟩, ?_⟩
            simpa using e.lt_iff_lt.mpr hxc }
  invFun T :=
    { nonTopRows := T.nonTopRows.map e.symm.toEquiv.toEmbedding
      entry := fun r c => T.entry (r.map e) (e c)
      top_row_ones := fun c hc => by
        have hc' : e c ∉ T.nonTopRows := by
          intro hm
          apply hc
          exact Finset.mem_map.mpr ⟨e c, hm, e.symm_apply_apply c⟩
        exact T.top_row_ones (e c) hc'
      nonTop_row_has_zero := fun r hr => by
        obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.mp hr
        obtain ⟨c₀, hc₀, hlt, h0⟩ := T.nonTop_row_has_zero r₀ hr₀
        refine ⟨e.symm c₀, ?_, e.symm.lt_iff_lt.mpr hlt, ?_⟩
        · intro hm
          obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hm
          exact hc₀ (e.symm.injective hxe ▸ hx)
        · simpa using h0
      no_forbidden_rect := fun r₁ r₂ c₁ c₂ hc11 hc12 hc21 hc22 hrl hcl => by
        have hcell : ∀ r c, isCell (T.nonTopRows.map e.symm.toEquiv.toEmbedding) r c →
            isCell T.nonTopRows (r.map e) (e c) := by
          intro r c ⟨hc, hr⟩
          refine ⟨?_, ?_⟩
          · intro hm
            exact hc (Finset.mem_map.mpr ⟨e c, hm, e.symm_apply_apply c⟩)
          · cases r with
            | none => trivial
            | some x =>
              obtain ⟨hxR, hxc⟩ := hr
              obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hxR
              refine ⟨by simpa using hx₀, ?_⟩
              simpa [e.lt_iff_lt] using e.lt_iff_lt.mpr hxc
        have hrl' : rowLt (r₁.map e) (r₂.map e) := by
          cases r₁ <;> cases r₂ <;> simp only [Option.map, rowLt] at hrl ⊢
          exact e.lt_iff_lt.mpr hrl
        exact T.no_forbidden_rect (r₁.map e) (r₂.map e) (e c₁) (e c₂)
          (hcell r₁ c₁ hc11) (hcell r₁ c₂ hc12) (hcell r₂ c₁ hc21) (hcell r₂ c₂ hc22)
          hrl' (e.lt_iff_lt.mpr hcl)
      entry_default := fun r c hnc => by
        apply T.entry_default
        intro hc
        apply hnc
        refine ⟨?_, ?_⟩
        · intro hm
          obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hm
          have hxc : e c = x := by
            apply e.symm.injective
            rw [e.symm_apply_apply]
            exact hxe.symm
          exact hc.1 (hxc ▸ hx)
        · cases r with
          | none => trivial
          | some x =>
            obtain ⟨hxR, hxc⟩ := hc.2
            refine ⟨Finset.mem_map.mpr ⟨e x, hxR, e.symm_apply_apply x⟩, ?_⟩
            simpa using e.symm.lt_iff_lt.mpr hxc }
  left_inv T := by
    apply EWTableauOn.ext
    · ext x
      simp
    · intro r c _
      cases r <;> simp
  right_inv T := by
    apply EWTableauOn.ext
    · ext x
      simp
    · intro r c _
      cases r <;> simp

theorem mapOrderIso_nonTopRows {β : Type*} [Fintype β] [LinearOrder β] (e : α ≃o β)
    (T : EWTableauOn α) :
    (mapOrderIso e T).nonTopRows = T.nonTopRows.map e.toEquiv.toEmbedding := rfl

theorem mapOrderIso_colsWithZero {β : Type*} [Fintype β] [LinearOrder β] (e : α ≃o β)
    (T : EWTableauOn α) :
    (mapOrderIso e T).colsWithZero = T.colsWithZero.map e.toEquiv.toEmbedding := by
  ext y
  rw [mem_colsWithZero_iff, Finset.mem_map]
  constructor
  · rintro ⟨hy, r, hr, hry, h0⟩
    obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.mp hr
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_colsWithZero_iff]
    refine ⟨?_, r₀, hr₀, ?_, ?_⟩
    · intro hm
      exact hy (Finset.mem_map.mpr ⟨e.symm y, hm, e.apply_symm_apply y⟩)
    · simpa using e.symm.lt_iff_lt.mpr hry
    · simpa [mapOrderIso] using h0
  · rintro ⟨x, hx, rfl⟩
    rw [mem_colsWithZero_iff] at hx
    obtain ⟨hxR, r₀, hr₀, hrx, h0⟩ := hx
    refine ⟨?_, e r₀, Finset.mem_map.mpr ⟨r₀, hr₀, rfl⟩, e.lt_iff_lt.mpr hrx, ?_⟩
    · intro hm
      obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp hm
      exact hxR (e.injective hze ▸ hz)
    · simpa [mapOrderIso] using h0

theorem mapOrderIso_allOneCols {β : Type*} [Fintype β] [LinearOrder β] (e : α ≃o β)
    (T : EWTableauOn α) :
    (mapOrderIso e T).allOneCols = T.allOneCols.map e.toEquiv.toEmbedding := by
  ext y
  rw [mem_allOneCols_iff, Finset.mem_map]
  constructor
  · rintro ⟨hy, hall⟩
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_allOneCols_iff]
    refine ⟨?_, fun r₀ hr₀ hlt => ?_⟩
    · intro hm
      exact hy (Finset.mem_map.mpr ⟨e.symm y, hm, e.apply_symm_apply y⟩)
    · have h1 := hall (e r₀) (Finset.mem_map.mpr ⟨r₀, hr₀, rfl⟩)
        (by simpa using e.lt_iff_lt.mpr hlt)
      simpa [mapOrderIso] using h1
  · rintro ⟨x, hx, rfl⟩
    rw [mem_allOneCols_iff] at hx
    obtain ⟨hxR, hall⟩ := hx
    refine ⟨?_, fun r hr hlt => ?_⟩
    · intro hm
      obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp hm
      exact hxR (e.injective hze ▸ hz)
    · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.mp hr
      have h1 := hall r₀ hr₀ (e.lt_iff_lt.mp hlt)
      simpa [mapOrderIso] using h1

end EWTableauOn

/-! ## Section 3: Ferrers Graph & Acyclic Unique-Sink Orientation Equivalence -/

/-- The Ferrers graph `F(α \ R, R)` on vertex set `Option α` (`none` is the top row `t_0`,
`some r` with `r ∈ R` is a non-top row, `some c` with `c ∉ R` is a column), with edges
between every row `r` and column `c` whenever `r < c` (top row `none` is adjacent to every
column `some c`). -/
def ferrersGraphOn (α : Type*) [LinearOrder α] (R : Finset α) : SimpleGraph (Option α) where
  Adj u v := match u, v with
    | none, some c => c ∉ R
    | some c, none => c ∉ R
    | some a, some b => (a ∈ R ∧ b ∉ R ∧ a < b) ∨ (b ∈ R ∧ a ∉ R ∧ b < a)
    | none, none => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp_all [or_comm]⟩
  loopless := ⟨by
    intro u
    cases u with
    | none => simp
    | some a =>
      simp only [not_or, not_and]
      exact ⟨fun ha hna _ => hna ha, fun ha hna _ => hna ha⟩⟩

instance instDecidableFerrersGraphOn {α : Type*} [LinearOrder α] (R : Finset α) :
    DecidableRel (ferrersGraphOn α R).Adj := by
  intro u v
  cases u <;> cases v <;> unfold ferrersGraphOn <;> dsimp only <;> infer_instance

/-- Orientation of `ferrersGraphOn α T.nonTopRows` associated with an EW-tableau `T`:
edge `{r, c}` points `r → c` iff `T.entry r c = 0`, and `c → r` iff `T.entry r c = 1`
(in particular every column points to the top row `none`). -/
def ewToOrientation {α : Type*} [Fintype α] [LinearOrder α] (T : EWTableauOn α) :
    Orientation (ferrersGraphOn α T.nonTopRows) where
  dir u v := match u, v with
    | some c, none => decide (c ∉ T.nonTopRows)
    | some r, some c =>
      if r ∈ T.nonTopRows ∧ c ∉ T.nonTopRows ∧ r < c then
        decide (T.entry (some r) c = 0)
      else if c ∈ T.nonTopRows ∧ r ∉ T.nonTopRows ∧ c < r then
        decide (T.entry (some c) r = 1)
      else
        false
    | _, _ => false
  adj_of_dir := by
    intro u v h
    cases u with
    | none => simp at h
    | some a =>
      cases v with
      | none =>
        simpa [ferrersGraphOn] using h
      | some b =>
        dsimp only at h
        split_ifs at h with h1 h2
        · exact Or.inl h1
        · exact Or.inr h2
  antisymm_of_adj := by
    intro u v hadj
    cases u with
    | none =>
      cases v with
      | none => simp [ferrersGraphOn] at hadj
      | some c =>
        simp only [ferrersGraphOn] at hadj
        simp [hadj]
    | some a =>
      cases v with
      | none =>
        simp only [ferrersGraphOn] at hadj
        simp [hadj]
      | some b =>
        simp only [ferrersGraphOn] at hadj
        rcases hadj with ⟨ha, hnb, hab⟩ | ⟨hb, hna, hba⟩
        · rcases fin2_eq_zero_or_one (T.entry (some a) b) with h0 | h1
          · simp [ha, hnb, hab, h0]
          · simp [ha, hnb, hab, h1]
        · rcases fin2_eq_zero_or_one (T.entry (some b) a) with h0 | h1
          · simp [hb, hna, hba, h0]
          · simp [hb, hna, hba, h1]

theorem ewToOrientation_dir_row_col {α : Type*} [Fintype α] [LinearOrder α]
    (T : EWTableauOn α) {r c : α} (hr : r ∈ T.nonTopRows) (hc : c ∉ T.nonTopRows) (hrc : r < c) :
    (ewToOrientation T).dir (some r) (some c) = decide (T.entry (some r) c = 0) := by
  simp [ewToOrientation, hr, hc, hrc]

theorem ewToOrientation_dir_col_row {α : Type*} [Fintype α] [LinearOrder α]
    (T : EWTableauOn α) {r c : α} (hr : r ∈ T.nonTopRows) (hc : c ∉ T.nonTopRows) (hrc : r < c) :
    (ewToOrientation T).dir (some c) (some r) = decide (T.entry (some r) c = 1) := by
  simp [ewToOrientation, hr, hc, hrc]

theorem ewToOrientation_isSink_iff {α : Type*} [Fintype α] [LinearOrder α]
    (T : EWTableauOn α) (x : Option α) :
    (ewToOrientation T).IsSink x ↔ x = none := by
  constructor
  · intro hs
    cases x with
    | none => rfl
    | some a =>
      by_cases ha : a ∈ T.nonTopRows
      · obtain ⟨c, hc, hac, h0⟩ := T.nonTop_row_has_zero a ha
        have hdir : (ewToOrientation T).dir (some a) (some c) = true := by
          rw [ewToOrientation_dir_row_col T ha hc hac]
          simp [h0]
        exact absurd (hs (some c)) (by simp [hdir])
      · have hdir : (ewToOrientation T).dir (some a) none = true := by
          simp [ewToOrientation, ha]
        exact absurd (hs none) (by simp [hdir])
  · rintro rfl w
    cases w <;> rfl

theorem ewToOrientation_isSource_col_iff {α : Type*} [Fintype α] [LinearOrder α]
    (T : EWTableauOn α) {c : α} (hc : c ∉ T.nonTopRows) :
    (ewToOrientation T).IsSource (some c) ↔ c ∈ T.allOneCols := by
  rw [EWTableauOn.mem_allOneCols_iff]
  constructor
  · intro hsrc
    refine ⟨hc, fun r hr hrc => ?_⟩
    have h0 := hsrc (some r)
    rw [ewToOrientation_dir_row_col T hr hc hrc] at h0
    have hne : T.entry (some r) c ≠ 0 := by simpa using h0
    exact (fin2_ne_zero_iff _).mp hne
  · rintro ⟨_, hall⟩ w
    cases w with
    | none => rfl
    | some a =>
      by_cases ha : a ∈ T.nonTopRows
      · by_cases hac : a < c
        · rw [ewToOrientation_dir_row_col T ha hc hac]
          have h1 := hall a ha hac
          simp [h1]
        · apply (ewToOrientation T).dir_eq_false_of_not_adj
          simp [ferrersGraphOn, ha, hc, hac]
      · apply (ewToOrientation T).dir_eq_false_of_not_adj
        simp [ferrersGraphOn, ha, hc]

theorem ewToOrientation_isSource_row_iff {α : Type*} [Fintype α] [LinearOrder α]
    (T : EWTableauOn α) {r : α} (hr : r ∈ T.nonTopRows) :
    (ewToOrientation T).IsSource (some r) ↔ r ∈ T.allZeroRows := by
  rw [EWTableauOn.mem_allZeroRows_iff]
  constructor
  · intro hsrc
    refine ⟨hr, fun c hc hrc => ?_⟩
    have h0 := hsrc (some c)
    rw [ewToOrientation_dir_col_row T hr hc hrc] at h0
    have hne : T.entry (some r) c ≠ 1 := by simpa using h0
    exact (fin2_ne_one_iff _).mp hne
  · rintro ⟨_, hall⟩ w
    cases w with
    | none => rfl
    | some a =>
      by_cases ha : a ∈ T.nonTopRows
      · apply (ewToOrientation T).dir_eq_false_of_not_adj
        simp [ferrersGraphOn, ha, hr]
      · by_cases hra : r < a
        · rw [ewToOrientation_dir_col_row T hr ha hra]
          have h0 := hall a ha hra
          simp [h0]
        · apply (ewToOrientation T).dir_eq_false_of_not_adj
          simp [ferrersGraphOn, ha, hr, hra]

private theorem transGen_to_cycle {V : Type*} {r : V → V → Prop} {v : V}
    (h : Relation.TransGen r v v) :
    ∃ cyc : List V, 1 ≤ cyc.length ∧
      ∀ (i : ℕ) (hi : i < cyc.length),
        r (cyc[i]'hi) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
  have toPath : ∀ {a b : V}, Relation.TransGen r a b →
      ∃ L : List V, ∃ hlen : 1 ≤ L.length, L[0]'(by omega) = a ∧
        (∀ (i : ℕ) (hi : i + 1 < L.length), r (L[i]'(by omega)) (L[i + 1]'hi)) ∧
        r (L[L.length - 1]'(by omega)) b := by
    intro a b hab
    induction hab with
    | single h1 =>
      exact ⟨[a], by simp, rfl, fun i hi => by simp at hi, by simpa using h1⟩
    | @tail b' c' _ hstep ih =>
      obtain ⟨L, hlen, h0, hconsec, hlast⟩ := ih
      have hlen' : 1 ≤ (L ++ [b']).length := by simp
      refine ⟨L ++ [b'], hlen', ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]
        exact h0
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
          exact hconsec i hilt
        · have hieq : i = L.length - 1 := by omega
          subst hieq
          have hi1 : L.length - 1 + 1 = L.length := by omega
          rw [List.getElem_append_left (by omega)]
          have hright : (L ++ [b'])[L.length - 1 + 1]'(by simp; omega) = b' := by
            simp [hi1]
          rw [hright]
          exact hlast
      · have hlastElem : (L ++ [b'])[(L ++ [b']).length - 1]'(by omega) = b' := by simp
        rw [hlastElem]
        exact hstep
  obtain ⟨L, hlen, h0, hconsec, hlast⟩ := toPath h
  refine ⟨L, hlen, fun i hi => ?_⟩
  by_cases hilt : i + 1 < L.length
  · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hilt
    simp only [hmod]
    exact hconsec i hilt
  · have hieq : i = L.length - 1 := by omega
    subst hieq
    have hmod : (L.length - 1 + 1) % L.length = 0 := by
      have : L.length - 1 + 1 = L.length := by omega
      rw [this, Nat.mod_self]
    simp only [hmod, h0]
    exact hlast

/-- Acyclicity of `ewToOrientation T`: any shortest directed cycle on the Ferrers graph
would collapse via a chord from its smallest row to a directed 4-cycle, violating
`no_directed_four_cycle` (Condition 3 of Definition 1). -/
theorem ewToOrientation_isAcyclic {α : Type*} [Fintype α] [LinearOrder α]
    (T : EWTableauOn α) : (ewToOrientation T).IsAcyclic := by
  intro v hv
  obtain ⟨cyc, hlen, hstep⟩ := transGen_to_cycle hv
  have no_cycle : ∀ k : ℕ, 1 ≤ k →
      ∀ (L : List (Option α)) (hLk : L.length = k),
        (∀ (i : ℕ) (hi : i < k),
          (ewToOrientation T).dir (L[i]'(hLk ▸ hi))
            (L[(i + 1) % k]'(hLk ▸ Nat.mod_lt _ (by omega))) = true) →
        False := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk L hLk hL
      have hne_none : ∀ (i : ℕ) (hi : i < k), L[i]'(hLk ▸ hi) ≠ none := by
        intro i hi hnone
        have hd := hL i hi
        rw [hnone] at hd
        have hs := (ewToOrientation_isSink_iff T none).mpr rfl
          (L[(i + 1) % k]'(hLk ▸ Nat.mod_lt _ (by omega)))
        simp [hs] at hd
      by_cases hdup : ∃ (i j : ℕ) (hi : i < k) (hj : j < k),
          i < j ∧ L[i]'(hLk ▸ hi) = L[j]'(hLk ▸ hj)
      · obtain ⟨i, j, hi, hj, hij, heq⟩ := hdup
        let L' := (L.drop i).take (j - i)
        have hL'len : L'.length = j - i := by
          simp [L', List.length_take, List.length_drop, hLk]
          omega
        apply ih (j - i) (by omega) (by omega) L' hL'len
        intro t ht
        have ht1 : L'[t]'(hL'len ▸ ht) = L[i + t]'(hLk ▸ by omega) := by
          simp [L']
        by_cases hlast : t + 1 < j - i
        · have hmod : (t + 1) % (j - i) = t + 1 := Nat.mod_eq_of_lt hlast
          have ht2 : L'[(t + 1) % (j - i)]'(hL'len ▸ Nat.mod_lt _ (by omega)) =
              L[i + t + 1]'(hLk ▸ by omega) := by
            simp only [L', hmod, List.getElem_take, List.getElem_drop]
            congr 1
          rw [ht1, ht2]
          have hd := hL (i + t) (by omega)
          have hmodk : (i + t + 1) % k = i + t + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hmodk] using hd
        · have hmod : (t + 1) % (j - i) = 0 := by
            have : t + 1 = j - i := by omega
            rw [this, Nat.mod_self]
          have ht2 : L'[(t + 1) % (j - i)]'(hL'len ▸ Nat.mod_lt _ (by omega)) =
              L[j]'(hLk ▸ hj) := by
            simp only [hmod]
            rw [← heq]
            simp [L']
          rw [ht1, ht2]
          have hd := hL (i + t) (by omega)
          have hmodk : (i + t + 1) % k = j := by
            have : i + t + 1 = j := by omega
            rw [this, Nat.mod_eq_of_lt hj]
          simpa [hmodk] using hd
      · push Not at hdup
        have hex : ∀ i : Fin k, ∃ a : α, L[i.val]'(hLk ▸ i.isLt) = some a := fun i =>
          Option.ne_none_iff_exists'.mp (hne_none i.val i.isLt)
        let lbl : Fin k → α := fun i => (hex i).choose
        have hlbl : ∀ i : Fin k, L[i.val]'(hLk ▸ i.isLt) = some (lbl i) := fun i =>
          (hex i).choose_spec
        have hstep_adj : ∀ i : Fin k,
            (ewToOrientation T).dir (some (lbl i))
              (some (lbl ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) = true := by
          intro i
          have hd := hL i.val i.isLt
          rw [hlbl i, hlbl ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩] at hd
          exact hd
        have halt : ∀ i : Fin k,
            (lbl i ∈ T.nonTopRows ∧ lbl ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ∉ T.nonTopRows ∧
              lbl i < lbl ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ∨
            (lbl ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ∈ T.nonTopRows ∧ lbl i ∉ T.nonTopRows ∧
              lbl ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ < lbl i) := by
          intro i
          exact (ewToOrientation T).adj_of_dir _ _ (hstep_adj i)
        let rowIdxs : Finset (Fin k) := Finset.univ.filter (fun i => lbl i ∈ T.nonTopRows)
        have hrow_ne : rowIdxs.Nonempty := by
          let i0 : Fin k := ⟨0, by omega⟩
          rcases halt i0 with ⟨hr, _⟩ | ⟨hr, _⟩
          · exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
          · exact ⟨⟨(0 + 1) % k, Nat.mod_lt _ (by omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
        obtain ⟨idx, hidx_mem, hidx_min⟩ := Finset.exists_min_image rowIdxs lbl hrow_ne
        have hidx_row : lbl idx ∈ T.nonTopRows := (Finset.mem_filter.mp hidx_mem).2
        have hk4 : 4 ≤ k := by
          by_contra hlt4
          have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk_cases with rfl | rfl | rfl
          · have hd := hstep_adj idx
            have h0 : (⟨(idx.val + 1) % 1, Nat.mod_lt _ (by omega)⟩ : Fin 1) = idx := by
              ext; omega
            rw [h0] at hd
            simp [(ewToOrientation T).dir_self] at hd
          · let j1 : Fin 2 := ⟨(idx.val + 1) % 2, Nat.mod_lt _ (by omega)⟩
            have hd1 := hstep_adj idx
            have hd2 := hstep_adj j1
            have hback : (⟨(j1.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = idx := by
              ext; dsimp [j1]; omega
            rw [hback] at hd2
            have hsym := (ewToOrientation T).dir_symm_eq_false hd1
            rw [hsym] at hd2
            cases hd2
          · let j1 : Fin 3 := ⟨(idx.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
            let j2 : Fin 3 := ⟨(j1.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
            have h1 : lbl j1 ∉ T.nonTopRows := by
              rcases halt idx with ⟨_, hc, _⟩ | ⟨_, hnc, _⟩
              · exact hc
              · exact absurd hidx_row hnc
            have h2 : lbl j2 ∈ T.nonTopRows := by
              rcases halt j1 with ⟨hr, _⟩ | ⟨hr, _⟩
              · exact absurd hr h1
              · exact hr
            have h3 : (⟨(j2.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = idx := by
              ext; dsimp [j2, j1]; omega
            rcases halt j2 with ⟨_, hc, _⟩ | ⟨_, hnc, _⟩
            · rw [h3] at hc
              exact hc hidx_row
            · exact hnc h2
        let i1 : Fin k := ⟨(idx.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        let i2 : Fin k := ⟨(idx.val + 2) % k, Nat.mod_lt _ (by omega)⟩
        let i3 : Fin k := ⟨(idx.val + 3) % k, Nat.mod_lt _ (by omega)⟩
        have hi1_succ : (⟨(i1.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i2 := by
          ext; dsimp [i1, i2]; rw [Nat.mod_add_mod, Nat.add_assoc]
        have hi2_succ : (⟨(i2.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i3 := by
          ext; dsimp [i2, i3]; rw [Nat.mod_add_mod, Nat.add_assoc]
        have hstep01 : (ewToOrientation T).dir (some (lbl idx)) (some (lbl i1)) = true := hstep_adj idx
        have hstep12 : (ewToOrientation T).dir (some (lbl i1)) (some (lbl i2)) = true := by
          have := hstep_adj i1
          rwa [hi1_succ] at this
        have hstep23 : (ewToOrientation T).dir (some (lbl i2)) (some (lbl i3)) = true := by
          have := hstep_adj i2
          rwa [hi2_succ] at this
        have hc1_col : lbl i1 ∉ T.nonTopRows := by
          rcases halt idx with ⟨_, hc, _⟩ | ⟨_, hnc, _⟩
          · exact hc
          · exact absurd hidx_row hnc
        have hr0_lt_c1 : lbl idx < lbl i1 := by
          rcases halt idx with ⟨_, _, hlt⟩ | ⟨_, hnc, _⟩
          · exact hlt
          · exact absurd hidx_row hnc
        have hr2_row : lbl i2 ∈ T.nonTopRows ∧ lbl i2 < lbl i1 := by
          have hadj12 := (ewToOrientation T).adj_of_dir _ _ hstep12
          rcases hadj12 with ⟨h1, _, _⟩ | ⟨h2, _, hlt⟩
          · exact absurd h1 hc1_col
          · exact ⟨h2, hlt⟩
        have hc2_col : lbl i3 ∉ T.nonTopRows ∧ lbl i2 < lbl i3 := by
          have hadj23 := (ewToOrientation T).adj_of_dir _ _ hstep23
          rcases hadj23 with ⟨_, hc, hlt⟩ | ⟨_, hnc, _⟩
          · exact ⟨hc, hlt⟩
          · exact absurd hr2_row.1 hnc
        have hr0_le_r2 : lbl idx ≤ lbl i2 :=
          hidx_min i2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2_row.1⟩)
        have hr0_lt_c2 : lbl idx < lbl i3 := lt_of_le_of_lt hr0_le_r2 hc2_col.2
        have hinj : Function.Injective lbl := by
          intro a b hab
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact hdup a.val b.val a.isLt b.isLt hlt (by rw [hlbl a, hlbl b, hab])
          · exact hdup b.val a.val b.isLt a.isLt hlt (by rw [hlbl b, hlbl a, hab])
        have hrne : lbl idx ≠ lbl i2 := fun h => by
          have hval : idx.val = i2.val := congrArg Fin.val (hinj h)
          dsimp [i2] at hval
          have hlt_idx : idx.val < k := idx.isLt
          rcases lt_or_ge (idx.val + 2) k with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hval; omega
        have hcne : lbl i1 ≠ lbl i3 := fun h => by
          have hval : i1.val = i3.val := congrArg Fin.val (hinj h)
          dsimp [i1, i3] at hval
          have hlt_idx : idx.val < k := idx.isLt
          have hmod_eq : (idx.val + 1) % k = (idx.val + 3) % k := hval
          rcases lt_or_ge (idx.val + 1) k with h1 | h1 <;>
          rcases lt_or_ge (idx.val + 3) k with h3 | h3
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3] at hmod_eq; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at hmod_eq
            omega
          · omega
          · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at hmod_eq
            omega
        have hchord_adj : (ferrersGraphOn α T.nonTopRows).Adj (some (lbl idx)) (some (lbl i3)) :=
          Or.inl ⟨hidx_row, hc2_col.1, hr0_lt_c2⟩
        rcases (ewToOrientation T).dir_or_dir_of_adj hchord_adj with hfwd | hback
        · by_cases hk4eq : k = 4
          · subst hk4eq
            have hi3_succ : (⟨(i3.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = idx := by
              ext; dsimp [i3]; omega
            have hstep30 : (ewToOrientation T).dir (some (lbl i3)) (some (lbl idx)) = true := by
              have := hstep_adj i3
              rwa [hi3_succ] at this
            have hsym := (ewToOrientation T).dir_symm_eq_false hfwd
            simp [hsym] at hstep30
          · let m := k - 2
            let L' : List (Option α) := List.ofFn (fun t : Fin m =>
              if t.val = 0 then some (lbl idx)
              else some (lbl ⟨(idx.val + t.val + 2) % k, Nat.mod_lt _ (by omega)⟩))
            have hL'len : L'.length = m := by simp [L']
            apply ih m (by omega) (by omega) L' hL'len
            intro t ht
            have hget : ∀ (s : ℕ) (hs : s < m),
                L'[s]'(hL'len ▸ hs) =
                  if s = 0 then some (lbl idx)
                  else some (lbl ⟨(idx.val + s + 2) % k, Nat.mod_lt _ (by omega)⟩) := by
              intro s hs
              simp [L']
            rw [hget t ht, hget ((t + 1) % m) (Nat.mod_lt _ (by omega))]
            by_cases ht0 : t = 0
            · subst ht0
              have hm1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
              simp only [↓reduceIte, hm1, one_ne_zero]
              have hidx3 : (⟨(idx.val + 1 + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i3 := by
                ext; dsimp [i3]
              rw [hidx3]
              exact hfwd
            · by_cases htlast : t + 1 = m
              · have hm0 : (t + 1) % m = 0 := by rw [htlast, Nat.mod_self]
                simp only [ht0, ↓reduceIte, hm0]
                have hstep := hstep_adj ⟨(idx.val + t + 2) % k, Nat.mod_lt _ (by omega)⟩
                have hwrap : (⟨((idx.val + t + 2) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = idx := by
                  ext
                  dsimp only
                  have hlt_idx : idx.val < k := idx.isLt
                  have hteq : t + 3 = k := by omega
                  have h1 : ((idx.val + t + 2) % k + 1) % k = (idx.val + (t + 3)) % k := by
                    rw [Nat.mod_add_mod]
                    congr 1
                  rw [h1, hteq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_idx]
                rwa [hwrap] at hstep
              · have hmlt : t + 1 < m := by omega
                have hmod : (t + 1) % m = t + 1 := Nat.mod_eq_of_lt hmlt
                have hne0 : t + 1 ≠ 0 := by omega
                simp only [ht0, ↓reduceIte, hmod, hne0]
                have hstep := hstep_adj ⟨(idx.val + t + 2) % k, Nat.mod_lt _ (by omega)⟩
                have hnext : (⟨((idx.val + t + 2) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                    ⟨(idx.val + (t + 1) + 2) % k, Nat.mod_lt _ (by omega)⟩ := by
                  ext
                  dsimp only
                  rw [Nat.mod_add_mod]
                  congr 1
                rwa [hnext] at hstep
        · have e01 : T.entry (some (lbl idx)) (lbl i1) = 0 := by
            rw [ewToOrientation_dir_row_col T hidx_row hc1_col hr0_lt_c1] at hstep01
            exact of_decide_eq_true hstep01
          have e21 : T.entry (some (lbl i2)) (lbl i1) = 1 := by
            rw [ewToOrientation_dir_col_row T hr2_row.1 hc1_col hr2_row.2] at hstep12
            exact of_decide_eq_true hstep12
          have e23 : T.entry (some (lbl i2)) (lbl i3) = 0 := by
            rw [ewToOrientation_dir_row_col T hr2_row.1 hc2_col.1 hc2_col.2] at hstep23
            exact of_decide_eq_true hstep23
          have e03 : T.entry (some (lbl idx)) (lbl i3) = 1 := by
            rw [ewToOrientation_dir_col_row T hidx_row hc2_col.1 hr0_lt_c2] at hback
            exact of_decide_eq_true hback
          exact T.no_directed_four_cycle hidx_row hr2_row.1 hc1_col hc2_col.1 hrne hcne
            hr0_lt_c1 hr0_lt_c2 hr2_row.2 hc2_col.2 ⟨e01, e21, e23, e03⟩
  exact no_cycle cyc.length hlen cyc rfl hstep

/-- Exact equivalence between EW-tableaux on `α` with non-top row set `R` and acyclic
orientations of `ferrersGraphOn α R` whose unique sink is the top row `none`. -/
def ewEquivUniqueSink (α : Type*) [Fintype α] [LinearOrder α] (R : Finset α) :
    { T : EWTableauOn α // T.nonTopRows = R } ≃
    { O : Orientation (ferrersGraphOn α R) // O.IsAcyclic ∧ ∀ x, O.IsSink x ↔ x = none } where
  toFun := fun ⟨T, hR⟩ =>
    ⟨hR ▸ ewToOrientation T,
     by subst hR; exact ⟨ewToOrientation_isAcyclic T, ewToOrientation_isSink_iff T⟩⟩
  invFun := fun ⟨O, hacyc, hsnk⟩ =>
    ⟨{ nonTopRows := R
       entry := fun r c =>
         match r with
         | none => if c ∉ R then 1 else 0
         | some r' =>
           if r' ∈ R ∧ c ∉ R ∧ r' < c then
             if O.dir (some r') (some c) = true then 0 else 1
           else 0
       top_row_ones := fun c hc => by simp [hc]
       nonTop_row_has_zero := fun r hr => by
         have hns : ¬ O.IsSink (some r) := by
           rw [hsnk]; exact Option.some_ne_none r
         unfold Orientation.IsSink at hns
         push Not at hns
         obtain ⟨w, hw⟩ := hns
         have hw' : O.dir (some r) w = true := by cases h : O.dir (some r) w <;> simp_all
         have hadj := O.adj_of_dir _ _ hw'
         cases w with
         | none =>
           simp [ferrersGraphOn, hr] at hadj
         | some c =>
           simp only [ferrersGraphOn] at hadj
           rcases hadj with ⟨_, hc, hrc⟩ | ⟨_, hnr, _⟩
           · refine ⟨c, hc, hrc, ?_⟩
             simp [hr, hc, hrc, hw']
           · exact absurd hr hnr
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
             have adj11 : (ferrersGraphOn α R).Adj (some a) (some c₁) := Or.inl ⟨ha, hc1, ha1⟩
             have adj12 : (ferrersGraphOn α R).Adj (some a) (some c₂) := Or.inl ⟨ha, hc2, ha2⟩
             have adj21 : (ferrersGraphOn α R).Adj (some b) (some c₁) := Or.inl ⟨hb, hc1, hb1⟩
             have adj22 : (ferrersGraphOn α R).Adj (some b) (some c₂) := Or.inl ⟨hb, hc2, hb2⟩
             simp only [ha, hb, hc1, hc2, ha1, ha2, hb1, hb2]
             rintro (⟨h11, h22, h12, h21⟩ | ⟨h11, h22, h12, h21⟩)
             · have d11 : O.dir (some a) (some c₁) = true := by
                 by_contra h; simp [h] at h11
               have d22 : O.dir (some b) (some c₂) = true := by
                 by_contra h; simp [h] at h22
               have d12f : O.dir (some a) (some c₂) = false := by
                 cases h : O.dir (some a) (some c₂)
                 · rfl
                 · simp [h] at h12
               have d21f : O.dir (some b) (some c₁) = false := by
                 cases h : O.dir (some b) (some c₁)
                 · rfl
                 · simp [h] at h21
               have d12 : O.dir (some c₂) (some a) = true :=
                 (O.dir_eq_false_iff_rev_of_adj adj12).mp d12f
               have d21 : O.dir (some c₁) (some b) = true :=
                 (O.dir_eq_false_iff_rev_of_adj adj21).mp d21f
               have hcyc : O.Reachable (some a) (some a) :=
                 Relation.TransGen.head d11
                   (Relation.TransGen.head d21
                     (Relation.TransGen.head d22 (Relation.TransGen.single d12)))
               exact hacyc (some a) hcyc
             · have d12 : O.dir (some a) (some c₂) = true := by
                 by_contra h; simp [h] at h12
               have d21 : O.dir (some b) (some c₁) = true := by
                 by_contra h; simp [h] at h21
               have d11f : O.dir (some a) (some c₁) = false := by
                 cases h : O.dir (some a) (some c₁)
                 · rfl
                 · simp [h] at h11
               have d22f : O.dir (some b) (some c₂) = false := by
                 cases h : O.dir (some b) (some c₂)
                 · rfl
                 · simp [h] at h22
               have d11 : O.dir (some c₁) (some a) = true :=
                 (O.dir_eq_false_iff_rev_of_adj adj11).mp d11f
               have d22 : O.dir (some c₂) (some b) = true :=
                 (O.dir_eq_false_iff_rev_of_adj adj22).mp d22f
               have hcyc : O.Reachable (some a) (some a) :=
                 Relation.TransGen.head d12
                   (Relation.TransGen.head d22
                     (Relation.TransGen.head d21 (Relation.TransGen.single d11)))
               exact hacyc (some a) hcyc
       entry_default := fun r c hnc => by
         cases r with
         | none =>
           have : c ∈ R := by
             by_contra hc
             exact hnc ⟨hc, trivial⟩
           simp [this]
         | some r' =>
           have : ¬ (r' ∈ R ∧ c ∉ R ∧ r' < c) := fun h => hnc ⟨h.2.1, h.1, h.2.2⟩
           simp [this] },
     rfl⟩
  left_inv := fun ⟨T, hR⟩ => by
    subst hR
    apply Subtype.ext
    dsimp only
    refine EWTableauOn.ext rfl ?_
    intro r c hcell
    cases r with
    | none =>
      simp only [isCell] at hcell
      simp [hcell.1, T.top_row_ones c hcell.1]
    | some r' =>
      simp only [isCell] at hcell
      obtain ⟨hc, hr, hrc⟩ := hcell
      simp only [hr, hc, hrc, ewToOrientation_dir_row_col T hr hc hrc]
      rcases fin2_eq_zero_or_one (T.entry (some r') c) with h0 | h1
      · simp [h0]
      · simp [h1]
  right_inv := fun ⟨O, hacyc, hsnk⟩ => by
    apply Subtype.ext
    ext u v
    cases u with
    | none =>
      have hns := (hsnk none).mpr rfl v
      simp [ewToOrientation, hns]
    | some a =>
      cases v with
      | none =>
        by_cases ha : a ∈ R
        · have hadj : ¬ (ferrersGraphOn α R).Adj (some a) none := by
            simp [ferrersGraphOn, ha]
          simp [ewToOrientation, ha, O.dir_eq_false_of_not_adj hadj]
        · have hadj : (ferrersGraphOn α R).Adj (some a) none := by
            simp [ferrersGraphOn, ha]
          have hrev : O.dir none (some a) = false := (hsnk none).mpr rfl (some a)
          have hdir : O.dir (some a) none = true := (O.dir_eq_false_iff_rev_of_adj hadj.symm).mp hrev
          simp [ewToOrientation, ha, hdir]
      | some b =>
        dsimp only [ewToOrientation]
        by_cases h1 : a ∈ R ∧ b ∉ R ∧ a < b
        · simp only [h1]
          cases hdir : O.dir (some a) (some b) <;> simp
        · by_cases h2 : b ∈ R ∧ a ∉ R ∧ b < a
          · simp only [h2]
            have hadj : (ferrersGraphOn α R).Adj (some b) (some a) := Or.inl h2
            cases hdir : O.dir (some b) (some a)
            · have hrev := (O.dir_eq_false_iff_rev_of_adj hadj).mp hdir
              simp [hrev]
            · have hrev := O.dir_symm_eq_false hdir
              simp [hrev]
          · simp only [h1, h2, ↓reduceIte]
            have hadj : ¬ (ferrersGraphOn α R).Adj (some a) (some b) := by
              simp [ferrersGraphOn, h1, h2]
            exact (O.dir_eq_false_of_not_adj hadj).symm

end EwTableauxEulerian
