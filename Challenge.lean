/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Sort
public import Mathlib.Logic.Relation

/-!
# Palomar Challenge: Eulerian zero-columns and a set-valued law for EW-tableaux

Self-contained problem specification for the 14 compared declarations of
`EwTableauxEulerian`:
- Conjecture 53 and bijective three-set law (`conjecture53_all_n`,
  `conjecture53_eq_excCount`, `ew_three_sets_bijection`,
  `card_perm_excCount_eq_eulerianNumber`, `card_ewTableau`),
- Symmetric joint row/zero-column and derangement laws
  (`ew_joint_row_col0_eq_def_exc`, `ew_joint_row_col0_symm`,
  `ew_derangement_count_eq_perm`, `ew_sources_ordered`),
- Set-valued and count-level joint laws (`ew_set_valued_law`,
  `ew_count_law`, `ew_perm_word_law`),
- Bipolar orientation / beta-invariant theorems
  (`greene_zaslavsky_unique_source_sink`, `unique_source_sink_nonadj_dom`).
-/

@[expose] public section

namespace EwTableauxEulerian

open Finset

/-! ## Core Definitions -/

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

end Orientation

/-- Number of bipolar (acyclic, unique source `u`, unique sink `v`) orientations of `G`. -/
noncomputable def bipolarCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  open scoped Classical in
  Fintype.card { O : Orientation G // O.IsBipolar u v }

/-- Strict order on row labels `Option α` where `none` is the top row `0`. -/
def rowLt {α : Type*} [LinearOrder α] : Option α → Option α → Prop
  | none, some _ => True
  | some r₁, some r₂ => r₁ < r₂
  | _, _ => False

instance instDecidableRowLt {α : Type*} [LinearOrder α] : DecidableRel (@rowLt α _)
  | none, some _ => isTrue trivial
  | some r₁, some r₂ => inferInstanceAs (Decidable (r₁ < r₂))
  | none, none => isFalse id
  | some _, none => isFalse id

/-- Cell predicate of the Ferrers shape with non-top row labels `R ⊆ α` and column labels `Rᶜ`. -/
def isCell {α : Type*} [LinearOrder α] (R : Finset α) (r : Option α) (c : α) : Prop :=
  c ∉ R ∧ match r with
    | none => True
    | some r' => r' ∈ R ∧ r' < c

instance instDecidableIsCell {α : Type*} [LinearOrder α] (R : Finset α) (r : Option α) (c : α) :
    Decidable (isCell R r c) :=
  match r with
  | none => inferInstanceAs (Decidable (c ∉ R ∧ True))
  | some r' => inferInstanceAs (Decidable (c ∉ R ∧ r' ∈ R ∧ r' < c))

/-- EW-tableau on a finite linearly ordered label set `α`. -/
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

/-- An EW-tableau of size `n`. -/
abbrev EWTableau (n : ℕ) := EWTableauOn (Fin n)

noncomputable instance EWTableauOn.instFintype {α : Type*} [Fintype α] [LinearOrder α] :
    Fintype (EWTableauOn α) :=
  open scoped Classical in
  Fintype.ofEquiv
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

end EWTableauOn

/-- Descent bottoms of a permutation `π` of `Fin n`. -/
def descentBottoms {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun b =>
    ∃ i : Fin n, ∃ hi : i.val + 1 < n, π ⟨i.val + 1, hi⟩ = b ∧ b < π i)

/-- Ascent tops of a permutation `π` of `Fin n`. -/
def ascentTops {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun b =>
    ∃ i : Fin n, ∃ hi : i.val + 1 < n, π ⟨i.val + 1, hi⟩ = b ∧ π i < b)

/-- Big-descent bottoms (`π(i) ≥ π(i+1) + 2`) of a permutation `π` of `Fin n`. -/
def bigDescentBottoms {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun b =>
    ∃ i : Fin n, ∃ hi : i.val + 1 < n, π ⟨i.val + 1, hi⟩ = b ∧ b.val + 2 ≤ (π i).val)

/-- Right-to-left minima of a permutation `π` of `Fin n`. -/
def rtlMinima {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun c => ∀ j : Fin n, π.symm c < j → c < π j)

/-- Right-to-left maxima of a permutation `π` of `Fin n`. -/
def rtlMaxima {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun r => ∀ j : Fin n, π.symm r < j → π j < r)

/-- Deficiency values `{ y | y < τ⁻¹(y) }` of a permutation `τ` on `α`. -/
def defValuesOn {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) : Finset α :=
  Finset.univ.filter (fun y => y < τ.symm y)

/-- Excedance values `{ y | τ⁻¹(y) < y }` of a permutation `τ` on `α`. -/
def excValuesOn {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) : Finset α :=
  Finset.univ.filter (fun y => τ.symm y < y)

/-- Fixed points `{ y | τ(y) = y }` of a permutation `τ` on `α`. -/
def fixedPointsOn {α : Type*} [Fintype α] [LinearOrder α] (τ : Equiv.Perm α) : Finset α :=
  Finset.univ.filter (fun y => τ y = y)

abbrev defValues {n : ℕ} (τ : Equiv.Perm (Fin n)) : Finset (Fin n) := defValuesOn τ
abbrev excValues {n : ℕ} (τ : Equiv.Perm (Fin n)) : Finset (Fin n) := excValuesOn τ
abbrev fixedPoints {n : ℕ} (τ : Equiv.Perm (Fin n)) : Finset (Fin n) := fixedPointsOn τ

/-- Eulerian numbers `A(n, k)` counting permutations in `S_n` with `k` descents/excedances. -/
def eulerianNumber : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => (k + 2) * eulerianNumber m (k + 1) + (m - k) * eulerianNumber m k

/-- Induced subgraph obtained by deleting vertex `w` from `G`. -/
def deleteVertex {V : Type*} (G : SimpleGraph V) (w : V) : SimpleGraph { v : V // v ≠ w } where
  Adj a b := G.Adj a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => G.loopless.irrefl a.val h⟩

instance instDecidableDeleteVertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    DecidableRel (deleteVertex G w).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a.val b.val))

/-- Chromatic polynomial of `G` via Whitney's subset expansion. -/
noncomputable def chromPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℤ :=
  ∑ S ∈ G.edgeFinset.powerset,
    ((-1 : ℤ) ^ S.card) •
      (Polynomial.X : Polynomial ℤ) ^
        Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent

/-- Equals Crapo's beta invariant `β(G) = (-1)^|V| χ'_G(1)` for connected graphs with at least
two vertices (gives `-1` vs Crapo `0` on `K_1`, and `-1` vs Crapo `+1` on disconnected `K_2 ⊔ K_1`). -/
noncomputable def betaInv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  (-1 : ℤ) ^ Fintype.card V * (Polynomial.derivative (chromPoly G)).eval 1

abbrev XSet {n : ℕ} (T : EWTableau n) : Finset (Fin n) := T.colsWithZero
abbrev YSet {n : ℕ} (T : EWTableau n) : Finset (Fin n) := T.rowsWithOne
def ascCount {n : ℕ} (s : Equiv.Perm (Fin n)) : ℕ := (ascentTops s).card
def bigDesCount {n : ℕ} (s : Equiv.Perm (Fin n)) : ℕ := (bigDescentBottoms s).card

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

/-! ## Compared Declarations -/

/-- Total number of EW-tableaux of size `n` is `n!`. -/
theorem card_ewTableau (n : ℕ) : Fintype.card (EWTableau n) = Nat.factorial n := by sorry

/-- Permutations in `S_n` with `k` excedance values are counted by `eulerianNumber n k`. -/
theorem card_perm_excCount_eq_eulerianNumber (n k : ℕ) :
    Fintype.card { τ : Equiv.Perm (Fin n) // (excValues τ).card = k } = eulerianNumber n k := by sorry

/-- Main Theorem 1: EW-tableaux of size `n ≥ 1` with `k` columns containing a `0` are
counted by the Eulerian number `eulerianNumber n k`. -/
theorem conjecture53_all_n (n : ℕ) (_hn : 1 ≤ n) (k : ℕ) :
    Fintype.card { T : EWTableau n // T.colsWithZero.card = k } = eulerianNumber n k := by sorry

/-- Direct permutation-excedance form of Conjecture 53 for all `n, k`. -/
theorem conjecture53_eq_excCount (n k : ℕ) :
    Fintype.card { T : EWTableau n // T.colsWithZero.card = k } =
    Fintype.card { τ : Equiv.Perm (Fin n) // (Finset.univ.filter (fun x => x < τ x)).card = k } := by sorry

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
      T.allOneCols = fixedPoints (τ T) := by sorry

/-- Joint distribution of `(nonTopRows.card, colsWithZero.card)` on `EWTableau n` equals
`(defValues.card, excValues.card)` on `S_n`. -/
theorem ew_joint_row_col0_eq_def_exc (n r c : ℕ) :
    Fintype.card { T : EWTableau n // T.nonTopRows.card = r ∧ T.colsWithZero.card = c } =
    Fintype.card { τ : Equiv.Perm (Fin n) // (defValues τ).card = r ∧ (excValues τ).card = c } := by sorry

/-- Symmetry of the joint distribution `(nonTopRows.card, colsWithZero.card)` on `EWTableau n`. -/
theorem ew_joint_row_col0_symm (n r c : ℕ) :
    Fintype.card { T : EWTableau n // T.nonTopRows.card = r ∧ T.colsWithZero.card = c } =
    Fintype.card { T : EWTableau n // T.nonTopRows.card = c ∧ T.colsWithZero.card = r } := by sorry

/-- On any finite linear order `α`, EW-tableaux with `nonTopRows = R` and no all-`1` columns
are equinumerous with derangements with `defValuesOn τ = R`. -/
theorem ew_derangement_count_eq_perm {α : Type*} [Fintype α] [LinearOrder α] (R : Finset α) :
    Fintype.card { T : EWTableauOn α // T.nonTopRows = R ∧ T.allOneCols = ∅ } =
    Fintype.card { τ : Equiv.Perm α // defValuesOn τ = R ∧ fixedPointsOn τ = ∅ } := by sorry

/-- Every all-`1` column label of an EW-tableau is strictly smaller than every all-`0` row label. -/
theorem ew_sources_ordered {α : Type*} [Fintype α] [LinearOrder α]
    (T : EWTableauOn α) {z w : α} (hz : z ∈ T.allOneCols) (hw : w ∈ T.allZeroRows) :
    z < w := by sorry

/-- Main Theorem 2 (set-valued joint law): the pair `(XSet T, YSet T)` on `EWTableau n`
has the exact same set-valued distribution as `(ascentTops s, bigDescentBottoms s)` on `S_n`. -/
theorem ew_set_valued_law (n : ℕ) (hn : 1 ≤ n) (A B : Finset (Fin n)) (hdisj : Disjoint A B) :
    Fintype.card { T : EWTableau n // XSet T = A ∧ YSet T = B } =
    Fintype.card { s : Equiv.Perm (Fin n) // ascentTops s = A ∧ bigDescentBottoms s = B } := by sorry

/-- Count-level joint law for `(|XSet T|, |YSet T|)` vs `(ascCount s, bigDesCount s)`. -/
theorem ew_count_law (n : ℕ) (hn : 1 ≤ n) (j k : ℕ) :
    Fintype.card { T : EWTableau n // (XSet T).card = j ∧ (YSet T).card = k } =
    Fintype.card { s : Equiv.Perm (Fin n) // ascCount s = j ∧ bigDesCount s = k } := by sorry

/-- Permutation-word counterpart of the set-valued joint law. -/
theorem ew_perm_word_law (n : ℕ) (hn : 1 ≤ n) (A B : Finset (Fin n)) (hdisj : Disjoint A B) :
    Fintype.card { π : Equiv.Perm (Fin n) //
      Finset.univ \ (descentBottoms π ∪ rtlMinima π) = A ∧
      descentBottoms π \ rtlMaxima π = B } =
    Fintype.card { s : Equiv.Perm (Fin n) // ascentTops s = A ∧ bigDescentBottoms s = B } := by sorry

/-- Adjacent unique-source unique-sink bipolar orientation count equals Crapo's beta invariant. -/
theorem greene_zaslavsky_unique_source_sink :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      G.Connected → 2 ≤ Fintype.card V →
      ∀ {u v : V}, G.Adj u v →
        (bipolarCount G u v : ℤ) = betaInv G := by sorry

/-- Nonadjacent dominated vertex extension: `bipolarCount G d t = betaInv G + betaInv (G - d)`. -/
theorem unique_source_sink_nonadj_dom {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {d t : V} (hdt : d ≠ t) (hnot : ¬ G.Adj d t)
    (hd_nbr : ∃ w : V, G.Adj d w)
    (hdom : ∀ w : V, G.Adj d w → G.Adj t w) :
    (bipolarCount G d t : ℤ) = betaInv G + betaInv (deleteVertex G d) := by sorry

end EwTableauxEulerian
