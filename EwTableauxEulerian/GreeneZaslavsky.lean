/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EwTableauxEulerian.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Self-Contained Proof of the Greene–Zaslavsky Bipolar Orientation Formula (`EwTableauxEulerian.GreeneZaslavsky`)

100% unconditional, pure-kernel formalization of:
- `chromPoly G : Polynomial ℤ` (Whitney subset expansion `∑_{S ⊆ E} (-1)^|S| X^{c(V, S)}`),
- `properColoringCount G k` and Whitney's theorem `chromPoly_eval_nat`,
- Graph operations `deleteEdge`, `addEdge`, `deleteVertex`, `contractEdge`,
- Chromatic polynomial deletion-contraction `chromPoly_del_contr`,
- The signed derivative `betaInv G := (-1)^|V| * (derivative (chromPoly G)).eval 1` and `betaInv_del_contr`,
  with `betaInv` equal to Crapo's beta invariant on connected finite simple graphs with at least two vertices,
- Exact bipolar orientation deletion-contraction `bipolarCount_del_contr`,
- **Bipolar orientation formula (`greene_zaslavsky_unique_source_sink`, credited to Greene and Zaslavsky via Yang 2026, `arXiv:2608.11487v2`, Theorem 3.26)**: for every
  connected finite simple graph `G` with `2 ≤ Fintype.card V` and every adjacent edge
  `G.Adj u v`, `(bipolarCount G u v : ℤ) = betaInv G`,
- **Non-adjacent dominance lemma (`unique_source_sink_nonadj_dom`)**: for every connected
  finite simple graph `G`, non-adjacent `d ≠ t` with `∃ w, G.Adj d w` and `∀ w, G.Adj d w → G.Adj t w`,
  `(bipolarCount G d t : ℤ) = betaInv G + betaInv (deleteVertex G d)`.
-/

@[expose] public section

namespace EwTableauxEulerian

open Finset Polynomial

/-! ## Section 1: Proper Colorings and Whitney Chromatic Polynomial -/

/-- Number of proper `k`-colorings of a finite simple graph `G`. -/
noncomputable def properColoringCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card { c : V → Fin k // ∀ a b : V, G.Adj a b → c a ≠ c b }

/-- Chromatic polynomial of a finite simple graph `G` via Whitney's subset expansion
`χ_G(X) = ∑_{S ⊆ E(G)} (-1)^|S| X^{c(V, S)}`. -/
noncomputable def chromPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℤ :=
  ∑ S ∈ G.edgeFinset.powerset,
    ((-1 : ℤ) ^ S.card) •
      (Polynomial.X : Polynomial ℤ) ^
        Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent

/-- Equals Crapo's beta invariant `b(G) = (-1)^|V| χ'_G(1)` for connected graphs with at least
two vertices (gives `-1` vs Crapo `0` on `K_1`, and `-1` vs Crapo `+1` on disconnected `K_2 ⊔ K_1`). -/
noncomputable def betaInv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  (-1 : ℤ) ^ Fintype.card V * (Polynomial.derivative (chromPoly G)).eval 1

private theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (B : Finset α) :
    (∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card) = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard : ∀ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card = - ((-1 : ℤ) ^ x.card) := by
          intro x hx
          have hax : a ∉ x := fun hm => ha (Finset.mem_powerset.mp hx hm)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun hm => ha (Finset.mem_powerset.mp hx hm)
        have hay : a ∉ y := fun hm => ha (Finset.mem_powerset.mp hy hm)
        have := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_image] at ht2
      obtain ⟨x, _, rfl⟩ := ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a x))

private theorem card_const_on_edges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (k : ℕ) :
    Nat.card { c : V → Fin k // ∀ a b : V, H.Adj a b → c a = c b } =
      k ^ Nat.card H.ConnectedComponent := by
  have heq : { c : V → Fin k // ∀ a b : V, H.Adj a b → c a = c b } ≃
      (H.ConnectedComponent → Fin k) :=
    { toFun := fun ⟨c, hc⟩ comp =>
        have hwalk : ∀ {a b : V}, H.Walk a b → c a = c b := fun w => by
          induction w with
          | nil => rfl
          | @cons u v _ huv _ ih => exact (hc u v huv).trans ih
        SimpleGraph.ConnectedComponent.lift c (fun _ _ w _ => hwalk w) comp
      invFun := fun f =>
        ⟨fun v => f (H.connectedComponentMk v), fun a b hab =>
          congrArg f (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hab))⟩
      left_inv := fun ⟨c, _⟩ => by ext v; rfl
      right_inv := fun f => by
        funext comp
        induction comp using SimpleGraph.ConnectedComponent.ind with
        | h v => rfl }
  rw [Nat.card_congr heq, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Whitney's Theorem:** evaluating `chromPoly G` at any natural number `k` gives the exact
number of proper `k`-colorings of `G`. -/
theorem chromPoly_eval_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (chromPoly G).eval (k : ℤ) = (properColoringCount G k : ℤ) := by
  classical
  unfold chromPoly properColoringCount
  rw [Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : ∀ S ∈ G.edgeFinset.powerset,
      (k : ℤ) ^ Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent =
      ∑ c : V → Fin k, if (∀ a b : V, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj a b → c a = c b)
        then (1 : ℤ) else 0 := by
    intro S _
    rw [← Nat.cast_pow, ← card_const_on_edges (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))) k]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp
  rw [Finset.sum_congr rfl (fun S hS => by rw [hpow S hS, Finset.mul_sum])]
  rw [Finset.sum_comm]
  let badEdges : (V → Fin k) → Finset (Sym2 V) := fun c =>
    G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => c a = c b, fun _ _ => propext eq_comm⟩ e)
  have hinner : ∀ c : V → Fin k,
      (∑ S ∈ G.edgeFinset.powerset,
        (-1 : ℤ) ^ S.card *
          if (∀ a b : V, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj a b → c a = c b)
          then (1 : ℤ) else 0) =
      if (∀ a b : V, G.Adj a b → c a ≠ c b) then 1 else 0 := by
    intro c
    have hcond : ∀ S ∈ G.edgeFinset.powerset,
        (∀ a b : V, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj a b → c a = c b) ↔
          S ⊆ badEdges c := by
      intro S hS
      have hSG : S ⊆ G.edgeFinset := Finset.mem_powerset.mp hS
      constructor
      · intro h e he
        rw [Finset.mem_filter]
        refine ⟨hSG he, ?_⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hadjG : G.Adj a b := G.mem_edgeFinset.mp (hSG he)
          have hadjS : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj a b :=
            ⟨he, hadjG.ne⟩
          exact h a b hadjS
      · intro hsub a b hab
        have he : s(a, b) ∈ S := hab.1
        have hbad := hsub he
        rw [Finset.mem_filter] at hbad
        exact hbad.2
    have hsum1 : (∑ S ∈ G.edgeFinset.powerset,
        (-1 : ℤ) ^ S.card *
          if (∀ a b : V, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj a b → c a = c b)
          then (1 : ℤ) else 0) =
        ∑ S ∈ (badEdges c).powerset, (-1 : ℤ) ^ S.card := by
      have hsub_pow : (badEdges c).powerset ⊆ G.edgeFinset.powerset :=
        Finset.powerset_mono.mpr (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub_pow]
      · apply Finset.sum_congr rfl
        intro S hS
        have hS' : S ⊆ badEdges c := Finset.mem_powerset.mp hS
        have hc' := (hcond S (hsub_pow hS)).mpr hS'
        rw [ite_eq_left_iff.mpr (fun h => absurd hc' h), mul_one]
      · intro S hS hnot
        have hnot' : ¬ S ⊆ badEdges c := fun hs => hnot (Finset.mem_powerset.mpr hs)
        have hc' := mt (hcond S hS).mp hnot'
        rw [ite_eq_right_iff.mpr (fun h => absurd h hc'), mul_zero]
    rw [hsum1, sum_powerset_neg_one_pow]
    have hemp : badEdges c = ∅ ↔ ∀ a b : V, G.Adj a b → c a ≠ c b := by
      rw [Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro h a b hab heq
        apply h s(a, b)
        exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hab, heq⟩
      · intro h e he
        rw [Finset.mem_filter] at he
        induction e using Sym2.ind with
        | _ a b => exact h a b (G.mem_edgeFinset.mp he.1) he.2
    simp [hemp]
  simp_rw [hinner]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  simp

/-- Two integer polynomials agreeing on all natural numbers are identical. -/
theorem poly_eq_of_eval_nat {P Q : Polynomial ℤ}
    (h : ∀ k : ℕ, P.eval (k : ℤ) = Q.eval (k : ℤ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let N := (P - Q).natDegree + 1
  let rootsFin : Finset ℤ := (Finset.range N).image (fun k : ℕ => (k : ℤ))
  have hsub_roots : rootsFin.val ⊆ (P - Q).roots := by
    intro x hx
    have hx' : x ∈ rootsFin := hx
    rw [Finset.mem_image] at hx'
    obtain ⟨k, _, rfl⟩ := hx'
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, h k, sub_self]
  have hle : rootsFin.card ≤ (P - Q).roots.card :=
    Multiset.card_le_card (Multiset.le_iff_subset rootsFin.nodup |>.mpr hsub_roots)
  have hdeg : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  have hcard : rootsFin.card = N := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  omega

/-- Chromatic polynomial is invariant under graph isomorphism. -/
theorem chromPoly_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : chromPoly G = chromPoly H := by
  apply poly_eq_of_eval_nat
  intro k
  rw [chromPoly_eval_nat, chromPoly_eval_nat]
  congr 1
  unfold properColoringCount
  refine Nat.card_congr
    { toFun := fun ⟨c, hc⟩ => ⟨fun w => c (e.symm w), fun a b hab =>
        hc (e.symm a) (e.symm b) (e.symm.map_rel_iff.mpr hab)⟩
      invFun := fun ⟨c, hc⟩ => ⟨fun v => c (e v), fun a b hab =>
        hc (e a) (e b) (e.map_rel_iff.mpr hab)⟩
      left_inv := fun ⟨c, _⟩ => by ext v; simp
      right_inv := fun ⟨c, _⟩ => by ext w; simp }

theorem betaInv_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : betaInv G = betaInv H := by
  unfold betaInv
  rw [chromPoly_congr e, Fintype.card_congr e.toEquiv]

/-! ## Section 2: Graph Operations and Chromatic / Beta Identities -/

/-- Edge deletion `G - {x, y}`. -/
def deleteEdge {V : Type*} (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ s(a, b) ≠ s(x, y)
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun a ⟨h, _⟩ => G.loopless.irrefl a h⟩

instance instDecidableDeleteEdge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    DecidableRel (deleteEdge G x y).Adj := fun a b => by
  unfold deleteEdge; dsimp only; infer_instance

/-- Edge addition `G + {x, y}` (no-op if `x = y` or already adjacent). -/
def addEdge {V : Type*} (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ s(a, b) = s(x, y))
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm)
    (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, by rwa [Sym2.eq_swap]⟩)⟩
  loopless := ⟨fun a h => h.elim (G.loopless.irrefl a) (fun ⟨hne, _⟩ => hne rfl)⟩

instance instDecidableAddEdge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    DecidableRel (addEdge G x y).Adj := fun a b => by
  unfold addEdge; dsimp only; infer_instance

/-- Vertex deletion `G - w` on vertex subtype `{v : V // v ≠ w}`. -/
def deleteVertex {V : Type*} (G : SimpleGraph V) (w : V) : SimpleGraph { v : V // v ≠ w } where
  Adj a b := G.Adj a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => G.loopless.irrefl a.val h⟩

instance instDecidableDeleteVertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    DecidableRel (deleteVertex G w).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a.val b.val))

/-- Simple edge contraction `G / {x, y}` merging `y` into `x`, represented on vertex set
`{v : V // v ≠ y}` (parallel edges automatically collapsed). -/
def contractEdge {V : Type*} (G : SimpleGraph V) (x y : V) : SimpleGraph { v : V // v ≠ y } where
  Adj a b := a ≠ b ∧ (G.Adj a.val b.val ∨ (a.val = x ∧ G.Adj y b.val) ∨ (b.val = x ∧ G.Adj a.val y))
  symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableContractEdge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    DecidableRel (contractEdge G x y).Adj := fun a b => by
  unfold contractEdge; dsimp only; infer_instance

/-- Vertex map `V → {v // v ≠ y}` collapsing `y` onto `x`. -/
def contractMap {V : Type*} [DecidableEq V] (x y : V) (hxy : x ≠ y) (v : V) :
    { w : V // w ≠ y } :=
  if h : v = y then ⟨x, hxy⟩ else ⟨v, h⟩

theorem deleteEdge_addEdge_of_not_adj {V : Type*} {G : SimpleGraph V} {x y : V}
    (hnot : ¬ G.Adj x y) :
    deleteEdge (addEdge G x y) x y = G := by
  ext a b
  simp only [deleteEdge, addEdge]
  constructor
  · rintro ⟨h1 | ⟨_, h2⟩, hne⟩
    · exact h1
    · exact absurd h2 hne
  · intro hab
    refine ⟨Or.inl hab, fun heq => ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hab
    · exact hnot hab.symm

theorem contractEdge_addEdge_of_dom {V : Type*} {G : SimpleGraph V} {t d : V}
    (hdom : ∀ w : V, G.Adj d w → G.Adj t w) :
    contractEdge (addEdge G d t) t d = deleteVertex G d := by
  ext a b
  simp only [contractEdge, addEdge, deleteVertex]
  constructor
  · rintro ⟨hne, h⟩
    rcases h with (h1 | ⟨_, heq⟩) | ⟨hat, h1 | ⟨_, heq⟩⟩ | ⟨hbt, h1 | ⟨_, heq⟩⟩
    · exact h1
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨had, _⟩ | ⟨_, hbd⟩
      · exact absurd had a.property
      · exact absurd hbd b.property
    · rw [hat]; exact hdom b.val h1
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hbt⟩ | ⟨_, hbd⟩
      · exact absurd (Subtype.ext (hat.trans hbt.symm)) hne
      · exact absurd hbd b.property
    · rw [hbt]; exact (hdom a.val h1.symm).symm
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨had, _⟩ | ⟨hat, _⟩
      · exact absurd had a.property
      · exact absurd (Subtype.ext (hat.trans hbt.symm)) hne
  · intro hab
    refine ⟨fun h => G.loopless.irrefl a.val (h ▸ hab), Or.inl (Or.inl hab)⟩

/-- Deletion-contraction for proper `k`-colorings. -/
theorem properColoringCount_del_contr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x y : V} (hadj : G.Adj x y) (k : ℕ) :
    properColoringCount (deleteEdge G x y) k =
      properColoringCount G k + properColoringCount (contractEdge G x y) k := by
  classical
  unfold properColoringCount
  let A := { c : V → Fin k // ∀ a b, (deleteEdge G x y).Adj a b → c a ≠ c b }
  let B := { c : V → Fin k // ∀ a b, G.Adj a b → c a ≠ c b }
  let C := { c : { v : V // v ≠ y } → Fin k // ∀ a b, (contractEdge G x y).Adj a b → c a ≠ c b }
  have hxy : x ≠ y := hadj.ne
  have heq : A ≃ B ⊕ C :=
    { toFun := fun ⟨c, hc⟩ =>
        if h : c x = c y then
          Sum.inr ⟨fun a => c a.val, fun a b hab => by
            rcases hab.2 with h1 | ⟨hat, h1⟩ | ⟨hbt, h1⟩
            · exact hc a.val b.val ⟨h1, fun heq => by
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, hby⟩ | ⟨hay, _⟩
                · exact b.property hby
                · exact a.property hay⟩
            · dsimp only
              rw [hat, h]
              exact hc y b.val ⟨h1, fun heq => by
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hyx, _⟩ | ⟨_, hbx⟩
                · exact hxy hyx.symm
                · exact hab.1 (Subtype.ext (hat.trans hbx.symm))⟩
            · dsimp only
              rw [hbt, h]
              exact hc a.val y ⟨h1, fun heq => by
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hax, _⟩ | ⟨_, hyx⟩
                · exact hab.1 (Subtype.ext (hax.trans hbt.symm))
                · exact hxy hyx.symm⟩⟩
        else
          Sum.inl ⟨c, fun a b hab => by
            by_cases heq : s(a, b) = s(x, y)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h
              · exact Ne.symm h
            · exact hc a b ⟨hab, heq⟩⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨c, hc⟩ => ⟨c, fun a b hab => hc a b hab.1⟩
        | Sum.inr ⟨c, hc⟩ =>
          ⟨fun v => c (contractMap x y hxy v), fun a b ⟨hab, hne⟩ => by
            by_cases hay : a = y
            · have hby : b ≠ y := fun hb => hab.ne (hay.trans hb.symm)
              have hbx : b ≠ x := fun hb => hne (by rw [hay, hb, Sym2.eq_swap])
              simp only [contractMap, hay, ↓reduceDIte, hby]
              exact hc ⟨x, hxy⟩ ⟨b, hby⟩ ⟨fun heq => hbx (congrArg Subtype.val heq).symm,
                Or.inr (Or.inl ⟨rfl, hay ▸ hab⟩)⟩
            · by_cases hby : b = y
              · have hax : a ≠ x := fun ha => hne (by rw [ha, hby])
                simp only [contractMap, hay, hby, ↓reduceDIte]
                exact hc ⟨a, hay⟩ ⟨x, hxy⟩ ⟨fun heq => hax (congrArg Subtype.val heq),
                  Or.inr (Or.inr ⟨rfl, hby ▸ hab⟩)⟩
              · simp only [contractMap, hay, hby, ↓reduceDIte]
                exact hc ⟨a, hay⟩ ⟨b, hby⟩ ⟨fun heq => hab.ne (congrArg Subtype.val heq),
                  Or.inl hab⟩⟩
      left_inv := fun ⟨c, hc⟩ => by
        dsimp only
        split_ifs with h
        · apply Subtype.ext; funext v
          dsimp only [contractMap]
          split_ifs with hvy
          · rw [hvy, h]
          · rfl
        · rfl
      right_inv := fun s => by
        cases s with
        | inl b =>
          obtain ⟨c, hc⟩ := b
          have hne : c x ≠ c y := hc x y hadj
          simp [hne]
        | inr c' =>
          obtain ⟨c, hc⟩ := c'
          have heq_xy : c (contractMap x y hxy x) = c (contractMap x y hxy y) := by
            simp [contractMap, hxy]
          simp only [heq_xy, ↓reduceDIte]
          congr 1; apply Subtype.ext; funext a
          simp [contractMap, a.property] }
  rw [Nat.card_congr heq, Nat.card_sum]

/-- **Deletion-Contraction for Chromatic Polynomial:** `χ_G = χ_{G - e} - χ_{G / e}`. -/
theorem chromPoly_del_contr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hadj : G.Adj x y) :
    chromPoly G = chromPoly (deleteEdge G x y) - chromPoly (contractEdge G x y) := by
  apply poly_eq_of_eval_nat
  intro k
  rw [Polynomial.eval_sub, chromPoly_eval_nat, chromPoly_eval_nat, chromPoly_eval_nat]
  have h := properColoringCount_del_contr G hadj k
  omega

/-- **Deletion-Contraction for Beta Invariant:** `b(G) = b(G - e) + b(G / e)` unconditionally
for every finite simple graph `G` and edge `G.Adj x y`. -/
theorem betaInv_del_contr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hadj : G.Adj x y) :
    betaInv G = betaInv (deleteEdge G x y) + betaInv (contractEdge G x y) := by
  unfold betaInv
  rw [chromPoly_del_contr G hadj, map_sub, Polynomial.eval_sub]
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨y⟩
  have hcard : Fintype.card V = Fintype.card { v : V // v ≠ y } + 1 := by
    have h1 : Fintype.card { v : V // v ≠ y } = Fintype.card V - Fintype.card { v : V // v = y } :=
      Fintype.card_subtype_compl (fun v : V => v = y)
    have h2 : Fintype.card { v : V // v = y } = 1 := Fintype.card_unique
    omega
  rw [hcard, pow_succ]
  ring

theorem chromPoly_eval_one_eq_zero_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    (chromPoly G).eval 1 = 0 := by
  have h := chromPoly_eval_nat G 1
  simp only [Nat.cast_one] at h
  rw [h]
  have h0 : properColoringCount G 1 = 0 := by
    classical
    unfold properColoringCount
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨c, hc⟩ => hc u v hadj (Subsingleton.elim _ _)⟩
  simp [h0]

theorem betaInv_two_vertices_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 2)
    {u v : V} (hadj : G.Adj u v) :
    betaInv G = 1 := by
  have hchi : chromPoly G = Polynomial.X * (Polynomial.X - 1) := by
    apply poly_eq_of_eval_nat
    intro k
    rw [chromPoly_eval_nat, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one]
    have hpair : ∀ w : V, w = u ∨ w = v := by
      intro w
      by_contra h
      push Not at h
      have h3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.symm]
        simp [h.1.symm, hadj.ne]
      have hle : ({u, v, w} : Finset V).card ≤ Fintype.card V := by
        simpa using Finset.card_le_univ ({u, v, w} : Finset V)
      omega
    have hcol : properColoringCount G k = k * (k - 1) := by
      unfold properColoringCount
      have heq : { c : V → Fin k // ∀ a b, G.Adj a b → c a ≠ c b } ≃
          { p : Fin k × Fin k // p.1 ≠ p.2 } :=
        { toFun := fun ⟨c, hc⟩ => ⟨(c u, c v), hc u v hadj⟩
          invFun := fun ⟨⟨cu, cv⟩, hne⟩ =>
            ⟨fun w => if w = u then cu else cv, fun a b hab => by
              rcases hpair a with ha | ha <;> rcases hpair b with hb | hb
              · rw [ha, hb] at hab; exact absurd hab (G.loopless.irrefl u)
              · simp [ha, hb, hadj.ne.symm, hne]
              · simp [ha, hb, hadj.ne.symm, hne.symm]
              · rw [ha, hb] at hab; exact absurd hab (G.loopless.irrefl v)⟩
          left_inv := fun ⟨c, _⟩ => by
            apply Subtype.ext; funext w
            rcases hpair w with hw | hw
            · simp [hw]
            · simp [hw, hadj.ne.symm]
          right_inv := fun ⟨⟨cu, cv⟩, _⟩ => by
            apply Subtype.ext; simp [hadj.ne.symm] }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)).card +
          (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card = k * k := by
        have := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin k × Fin k))) (p := fun p => p.1 ≠ p.2)
        simpa [not_not] using this
      have hdiag : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card = k := by
        have heq_d : Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2) =
            Finset.univ.image (fun x : Fin k => (x, x)) := by
          ext ⟨a, b⟩; simp [eq_comm]
        rw [heq_d, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin]
      cases k with
      | zero => simp at hfilt ⊢
      | succ k' =>
        have hmul : (k' + 1) * (k' + 1) = (k' + 1) * k' + (k' + 1) := by ring
        simp only [Nat.add_sub_cancel]
        omega
    rw [hcol]
    cases k with
    | zero => simp
    | succ k' => push_cast; ring
  unfold betaInv
  rw [hcard, hchi]
  simp [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X]

/-- If `w` is a leaf (unique neighbor `z`) and `deleteVertex G w` still has an edge, then `b(G) = 0`. -/
theorem betaInv_leaf_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w z : V}
    (hwz : G.Adj w z) (huniq : ∀ x : V, G.Adj w x → x = z)
    (hedge : ∃ a b : { v : V // v ≠ w }, (deleteVertex G w).Adj a b) :
    betaInv G = 0 := by
  have hchi : chromPoly G = (Polynomial.X - 1) * chromPoly (deleteVertex G w) := by
    apply poly_eq_of_eval_nat
    intro k
    rw [chromPoly_eval_nat, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, chromPoly_eval_nat]
    cases k with
    | zero =>
      have h0 : properColoringCount G 0 = 0 := by
        classical
        unfold properColoringCount
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨c, _⟩ => Fin.elim0 (c w)⟩
      have h0' : properColoringCount (deleteVertex G w) 0 = 0 := by
        classical
        unfold properColoringCount
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨c, _⟩ => Fin.elim0 (c ⟨z, hwz.ne.symm⟩)⟩
      simp [h0, h0']
    | succ k' =>
      have hcol : properColoringCount G (k' + 1) =
          k' * properColoringCount (deleteVertex G w) (k' + 1) := by
        classical
        unfold properColoringCount
        let C' := { c : { v : V // v ≠ w } → Fin (k' + 1) //
          ∀ a b, (deleteVertex G w).Adj a b → c a ≠ c b }
        have hsum : Nat.card { c : V → Fin (k' + 1) // ∀ a b, G.Adj a b → c a ≠ c b } =
            Nat.card (Σ c' : C', { col : Fin (k' + 1) // col ≠ c'.val ⟨z, hwz.ne.symm⟩ }) := by
          refine Nat.card_congr
            { toFun := fun ⟨c, hc⟩ =>
                ⟨⟨fun a => c a.val, fun a b hab => hc a.val b.val hab⟩,
                 ⟨c w, hc w z hwz⟩⟩
              invFun := fun ⟨⟨c', hc'⟩, ⟨col, hcol⟩⟩ =>
                ⟨fun v => if hv : v = w then col else c' ⟨v, hv⟩, fun a b hab => by
                  by_cases haw : a = w
                  · subst haw
                    have hbz : b = z := huniq b hab
                    subst hbz
                    simp [hwz.ne.symm, hcol]
                  · by_cases hbw : b = w
                    · subst hbw
                      have haz : a = z := huniq a hab.symm
                      subst haz
                      simp [hwz.ne.symm, hcol.symm]
                    · simp [haw, hbw, hc' ⟨a, haw⟩ ⟨b, hbw⟩ hab]⟩
              left_inv := fun ⟨c, _⟩ => by
                apply Subtype.ext; funext v
                by_cases hv : v = w <;> simp [hv]
              right_inv := fun ⟨⟨c', hc'⟩, ⟨col, hcol⟩⟩ => by
                dsimp only
                refine Sigma.ext (Subtype.ext (funext fun a => by simp [a.property])) ?_
                apply (Subtype.heq_iff_coe_eq (fun _ => by simp [hwz.ne.symm])).mpr
                simp }
        rw [hsum, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
        have hfiber : ∀ c' : C',
            Fintype.card { col : Fin (k' + 1) // col ≠ c'.val ⟨z, hwz.ne.symm⟩ } = k' := by
          intro c'
          have h1 : Fintype.card { col : Fin (k' + 1) // col ≠ c'.val ⟨z, hwz.ne.symm⟩ } =
              Fintype.card (Fin (k' + 1)) -
              Fintype.card { col : Fin (k' + 1) // col = c'.val ⟨z, hwz.ne.symm⟩ } :=
            Fintype.card_subtype_compl (fun col : Fin (k' + 1) => col = c'.val ⟨z, hwz.ne.symm⟩)
          have h2 : Fintype.card { col : Fin (k' + 1) // col = c'.val ⟨z, hwz.ne.symm⟩ } = 1 :=
            Fintype.card_unique
          have h3 : Fintype.card (Fin (k' + 1)) = k' + 1 := Fintype.card_fin _
          omega
        simp_rw [hfiber, Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_univ]
        rfl
      rw [hcol]
      push_cast; ring
  unfold betaInv
  rw [hchi, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_one, sub_zero, one_mul]
  obtain ⟨a, b, hab⟩ := hedge
  have hev : (chromPoly (deleteVertex G w)).eval 1 = 0 :=
    chromPoly_eval_one_eq_zero_of_adj (deleteVertex G w) hab
  simp [hev]

/-- If `G` splits into two vertex-disjoint parts with no edges between them, each containing at
least one edge, then `b(G) = 0`. -/
theorem betaInv_disconnected_of_two_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P]
    (hcut : ∀ a b : V, P a → ¬ P b → ¬ G.Adj a b)
    (he1 : ∃ a b : V, P a ∧ P b ∧ G.Adj a b)
    (he2 : ∃ a b : V, ¬ P a ∧ ¬ P b ∧ G.Adj a b) :
    betaInv G = 0 := by
  let G1 : SimpleGraph { v : V // P v } :=
    { Adj := fun a b => G.Adj a.val b.val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl a.val h⟩ }
  let G2 : SimpleGraph { v : V // ¬ P v } :=
    { Adj := fun a b => G.Adj a.val b.val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl a.val h⟩ }
  let : DecidableRel G1.Adj := fun a b => by dsimp [G1]; infer_instance
  let : DecidableRel G2.Adj := fun a b => by dsimp [G2]; infer_instance
  have hchi : chromPoly G = chromPoly G1 * chromPoly G2 := by
    apply poly_eq_of_eval_nat
    intro k
    rw [chromPoly_eval_nat, Polynomial.eval_mul, chromPoly_eval_nat, chromPoly_eval_nat]
    rw [← Nat.cast_mul]
    congr 1
    unfold properColoringCount
    have heq : { c : V → Fin k // ∀ a b, G.Adj a b → c a ≠ c b } ≃
        { c : { v : V // P v } → Fin k // ∀ a b, G1.Adj a b → c a ≠ c b } ×
        { c : { v : V // ¬ P v } → Fin k // ∀ a b, G2.Adj a b → c a ≠ c b } :=
      { toFun := fun ⟨c, hc⟩ =>
          (⟨fun a => c a.val, fun a b hab => hc a.val b.val hab⟩,
           ⟨fun a => c a.val, fun a b hab => hc a.val b.val hab⟩)
        invFun := fun ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ =>
          ⟨fun v => if hv : P v then c1 ⟨v, hv⟩ else c2 ⟨v, hv⟩, fun a b hab => by
            by_cases ha : P a <;> by_cases hb : P b
            · simp [ha, hb, h1 ⟨a, ha⟩ ⟨b, hb⟩ hab]
            · exact absurd hab (hcut a b ha hb)
            · exact absurd hab.symm (hcut b a hb ha)
            · simp [ha, hb, h2 ⟨a, ha⟩ ⟨b, hb⟩ hab]⟩
        left_inv := fun ⟨c, _⟩ => by
          apply Subtype.ext; funext v
          by_cases hv : P v <;> simp [hv]
        right_inv := fun ⟨⟨c1, _⟩, ⟨c2, _⟩⟩ => by
          ext a
          · simp [a.property]
          · simp [a.property] }
    rw [Nat.card_congr heq, Nat.card_prod]
  unfold betaInv
  rw [hchi, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
  obtain ⟨a1, b1, ha1, hb1, hab1⟩ := he1
  obtain ⟨a2, b2, ha2, hb2, hab2⟩ := he2
  have h1 : (chromPoly G1).eval 1 = 0 :=
    chromPoly_eval_one_eq_zero_of_adj G1 (u := ⟨a1, ha1⟩) (v := ⟨b1, hb1⟩) hab1
  have h2 : (chromPoly G2).eval 1 = 0 :=
    chromPoly_eval_one_eq_zero_of_adj G2 (u := ⟨a2, ha2⟩) (v := ⟨b2, hb2⟩) hab2
  simp [h1, h2]

/-! ## Section 3: Exact Deletion-Contraction for Bipolar Orientations -/

private def restrictEdge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (x y : V) (O : Orientation G) : Orientation (deleteEdge G x y) where
  dir a b := if s(a, b) = s(x, y) then false else O.dir a b
  adj_of_dir := fun a b h => by
    split_ifs at h with heq
    exact ⟨O.adj_of_dir a b h, heq⟩
  antisymm_of_adj := fun a b ⟨hab, hne⟩ => by
    have hne' : s(b, a) ≠ s(x, y) := by rwa [Sym2.eq_swap]
    simp [hne, hne', O.antisymm_of_adj a b hab]

private def extendEdge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hadj : G.Adj x y) (O' : Orientation (deleteEdge G x y)) : Orientation G where
  dir a b :=
    if a = x ∧ b = y then true
    else if a = y ∧ b = x then false
    else O'.dir a b
  adj_of_dir := fun a b h => by
    split_ifs at h with h1 h2
    · rw [h1.1, h1.2]; exact hadj
    · exact (O'.adj_of_dir a b h).1
  antisymm_of_adj := fun a b hab => by
    have hxy : x ≠ y := hadj.ne
    by_cases h1 : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hxy, hxy.symm]
    · by_cases h2 : a = y ∧ b = x
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hxy, hxy.symm]
      · have hne : s(a, b) ≠ s(x, y) := by
          intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1 ⟨rfl, rfl⟩
          · exact h2 ⟨rfl, rfl⟩
        have h1' : ¬ (b = x ∧ a = y) := fun h => h2 ⟨h.2, h.1⟩
        have h2' : ¬ (b = y ∧ a = x) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2, h1', h2', O'.antisymm_of_adj a b ⟨hab, hne⟩]

private def extendEdgeRev {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hadj : G.Adj x y) (O' : Orientation (deleteEdge G x y)) : Orientation G where
  dir a b :=
    if a = y ∧ b = x then true
    else if a = x ∧ b = y then false
    else O'.dir a b
  adj_of_dir := fun a b h => by
    split_ifs at h with h1 h2
    · rw [h1.1, h1.2]; exact hadj.symm
    · exact (O'.adj_of_dir a b h).1
  antisymm_of_adj := fun a b hab => by
    have hxy : x ≠ y := hadj.ne
    by_cases h1 : a = y ∧ b = x
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hxy, hxy.symm]
    · by_cases h2 : a = x ∧ b = y
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hxy, hxy.symm]
      · have hne : s(a, b) ≠ s(x, y) := by
          intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h2 ⟨rfl, rfl⟩
          · exact h1 ⟨rfl, rfl⟩
        have h1' : ¬ (b = y ∧ a = x) := fun h => h2 ⟨h.2, h.1⟩
        have h2' : ¬ (b = x ∧ a = y) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2, h1', h2', O'.antisymm_of_adj a b ⟨hab, hne⟩]

private theorem restrictEdge_extendEdge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hadj : G.Adj x y) (O' : Orientation (deleteEdge G x y)) :
    restrictEdge x y (extendEdge hadj O') = O' := by
  ext a b
  dsimp only [restrictEdge, extendEdge]
  by_cases heq : s(a, b) = s(x, y)
  · simp only [heq, ↓reduceIte]
    exact (O'.dir_eq_false_of_not_adj (fun h => h.2 heq)).symm
  · have h1 : ¬ (a = x ∧ b = y) := fun h => heq (by rw [h.1, h.2])
    have h2 : ¬ (a = y ∧ b = x) := fun h => heq (by rw [h.1, h.2, Sym2.eq_swap])
    simp [heq, h1, h2]

private theorem restrictEdge_extendEdgeRev {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hadj : G.Adj x y) (O' : Orientation (deleteEdge G x y)) :
    restrictEdge x y (extendEdgeRev hadj O') = O' := by
  ext a b
  dsimp only [restrictEdge, extendEdgeRev]
  by_cases heq : s(a, b) = s(x, y)
  · simp only [heq, ↓reduceIte]
    exact (O'.dir_eq_false_of_not_adj (fun h => h.2 heq)).symm
  · have h1 : ¬ (a = y ∧ b = x) := fun h => heq (by rw [h.1, h.2, Sym2.eq_swap])
    have h2 : ¬ (a = x ∧ b = y) := fun h => heq (by rw [h.1, h.2])
    simp [heq, h1, h2]

private theorem extendEdge_eq_or_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hadj : G.Adj x y) (O : Orientation G) :
    O = extendEdge hadj (restrictEdge x y O) ∨ O = extendEdgeRev hadj (restrictEdge x y O) := by
  rcases O.dir_or_dir_of_adj hadj with hxy | hyx
  · left
    ext a b
    dsimp only [extendEdge, restrictEdge]
    split_ifs with h1 h2 h3
    · rw [h1.1, h1.2, hxy]
    · rw [h2.1, h2.2, O.dir_symm_eq_false hxy]
    · exfalso; rw [Sym2.eq_iff] at h3
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1 ⟨rfl, rfl⟩
      · exact h2 ⟨rfl, rfl⟩
    · rfl
  · right
    ext a b
    dsimp only [extendEdgeRev, restrictEdge]
    split_ifs with h1 h2 h3
    · rw [h1.1, h1.2, hyx]
    · rw [h2.1, h2.2, O.dir_symm_eq_false hyx]
    · exfalso; rw [Sym2.eq_iff] at h3
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2 ⟨rfl, rfl⟩
      · exact h1 ⟨rfl, rfl⟩
    · rfl

private theorem extendEdge_ne_rev {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hadj : G.Adj x y) (O' : Orientation (deleteEdge G x y)) :
    extendEdge hadj O' ≠ extendEdgeRev hadj O' := by
  intro heq
  have h := congrFun (congrFun (congrArg Orientation.dir heq) x) y
  simp [extendEdge, extendEdgeRev, hadj.ne] at h

private theorem reachable_exists_out {V : Type*} {G : SimpleGraph V}
    (O : Orientation G) {a b : V} (h : O.Reachable a b) :
    ∃ w : V, O.dir a w = true := by
  induction h with
  | single hstep => exact ⟨_, hstep⟩
  | tail _ _ ih => exact ih

private theorem extendEdge_isAcyclic_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hadj : G.Adj x y) (O' : Orientation (deleteEdge G x y)) :
    (extendEdge hadj O').IsAcyclic ↔ O'.IsAcyclic ∧ ¬ O'.Reachable y x := by
  have hsub : ∀ a b, O'.dir a b = true → (extendEdge hadj O').dir a b = true := by
    intro a b h
    have hadj' := O'.adj_of_dir a b h
    have h1 : ¬ (a = x ∧ b = y) := fun h' => hadj'.2 (by rw [h'.1, h'.2])
    have h2 : ¬ (a = y ∧ b = x) := fun h' => hadj'.2 (by rw [h'.1, h'.2, Sym2.eq_swap])
    simp only [extendEdge, h1, h2, ↓reduceIte, h]
  have hreach_sub : ∀ {a b}, O'.Reachable a b → (extendEdge hadj O').Reachable a b := fun {a b} h =>
    Relation.TransGen.mono hsub a b h
  have hdir_xy : (extendEdge hadj O').dir x y = true := by simp [extendEdge]
  constructor
  · intro hacyc
    refine ⟨fun v hv => hacyc v (hreach_sub hv), fun hyx =>
      hacyc x (Relation.TransGen.head hdir_xy (hreach_sub hyx))⟩
  · rintro ⟨hacyc', hnotyx⟩ v hv
    have hsplit : ∀ {a b}, (extendEdge hadj O').Reachable a b →
        O'.Reachable a b ∨
          ((a = x ∨ O'.Reachable a x) ∧ (y = b ∨ O'.Reachable y b)) := by
      intro a b hab
      induction hab with
      | @single b hstep =>
        dsimp only [extendEdge] at hstep
        split_ifs at hstep with h1 h2
        · exact Or.inr ⟨Or.inl h1.1, Or.inl h1.2.symm⟩
        · exact Or.inl (Relation.TransGen.single hstep)
      | @tail b c _ hstep ih =>
        dsimp only [extendEdge] at hstep
        split_ifs at hstep with h1 h2
        · rcases ih with h1' | ⟨ha, _⟩
          · exact Or.inr ⟨Or.inr (h1.1 ▸ h1'), Or.inl h1.2.symm⟩
          · exact Or.inr ⟨ha, Or.inl h1.2.symm⟩
        · rcases ih with h1' | ⟨ha, hb⟩
          · exact Or.inl (Relation.TransGen.tail h1' hstep)
          · refine Or.inr ⟨ha, Or.inr ?_⟩
            rcases hb with rfl | hyb
            · exact Relation.TransGen.single hstep
            · exact Relation.TransGen.tail hyb hstep
    rcases hsplit hv with hv' | ⟨hvx, hyv⟩
    · exact hacyc' v hv'
    · rcases hvx with rfl | hvx <;> rcases hyv with rfl | hyv
      · exact hadj.ne rfl
      · exact hnotyx hyv
      · exact hnotyx hvx
      · exact hnotyx (Relation.TransGen.trans hyv hvx)

private theorem extendEdgeRev_isAcyclic_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hadj : G.Adj x y) (O' : Orientation (deleteEdge G x y)) :
    (extendEdgeRev hadj O').IsAcyclic ↔ O'.IsAcyclic ∧ ¬ O'.Reachable x y := by
  have hsub : ∀ a b, O'.dir a b = true → (extendEdgeRev hadj O').dir a b = true := by
    intro a b h
    have hadj' := O'.adj_of_dir a b h
    have h1 : ¬ (a = y ∧ b = x) := fun h' => hadj'.2 (by rw [h'.1, h'.2, Sym2.eq_swap])
    have h2 : ¬ (a = x ∧ b = y) := fun h' => hadj'.2 (by rw [h'.1, h'.2])
    simp only [extendEdgeRev, h1, h2, ↓reduceIte, h]
  have hreach_sub : ∀ {a b}, O'.Reachable a b → (extendEdgeRev hadj O').Reachable a b := fun {a b} h =>
    Relation.TransGen.mono hsub a b h
  have hdir_yx : (extendEdgeRev hadj O').dir y x = true := by simp [extendEdgeRev]
  constructor
  · intro hacyc
    refine ⟨fun v hv => hacyc v (hreach_sub hv), fun hxy =>
      hacyc y (Relation.TransGen.head hdir_yx (hreach_sub hxy))⟩
  · rintro ⟨hacyc', hnotxy⟩ v hv
    have hsplit : ∀ {a b}, (extendEdgeRev hadj O').Reachable a b →
        O'.Reachable a b ∨
          ((a = y ∨ O'.Reachable a y) ∧ (x = b ∨ O'.Reachable x b)) := by
      intro a b hab
      induction hab with
      | @single b hstep =>
        dsimp only [extendEdgeRev] at hstep
        split_ifs at hstep with h1 h2
        · exact Or.inr ⟨Or.inl h1.1, Or.inl h1.2.symm⟩
        · exact Or.inl (Relation.TransGen.single hstep)
      | @tail b c _ hstep ih =>
        dsimp only [extendEdgeRev] at hstep
        split_ifs at hstep with h1 h2
        · rcases ih with h1' | ⟨ha, _⟩
          · exact Or.inr ⟨Or.inr (h1.1 ▸ h1'), Or.inl h1.2.symm⟩
          · exact Or.inr ⟨ha, Or.inl h1.2.symm⟩
        · rcases ih with h1' | ⟨ha, hb⟩
          · exact Or.inl (Relation.TransGen.tail h1' hstep)
          · refine Or.inr ⟨ha, Or.inr ?_⟩
            rcases hb with rfl | hxb
            · exact Relation.TransGen.single hstep
            · exact Relation.TransGen.tail hxb hstep
    rcases hsplit hv with hv' | ⟨hvy, hxv⟩
    · exact hacyc' v hv'
    · rcases hvy with rfl | hvy <;> rcases hxv with rfl | hxv
      · exact hadj.ne.symm rfl
      · exact hnotxy hxv
      · exact hnotxy hvy
      · exact hnotxy (Relation.TransGen.trans hxv hvy)

private def liftContract {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (hxy : x ≠ y) (O_c : Orientation (contractEdge G x y)) :
    Orientation (deleteEdge G x y) where
  dir a b :=
    if (deleteEdge G x y).Adj a b then
      O_c.dir (contractMap x y hxy a) (contractMap x y hxy b)
    else false
  adj_of_dir := fun a b h => by
    split_ifs at h with hadj
    exact hadj
  antisymm_of_adj := fun a b hadj => by
    have hadj_sym : (deleteEdge G x y).Adj b a := hadj.symm
    have hcm_adj : (contractEdge G x y).Adj (contractMap x y hxy a) (contractMap x y hxy b) := by
      dsimp only [contractMap]
      split_ifs with hay hby hby
      · exact absurd (hay.trans hby.symm) hadj.1.ne
      · refine ⟨fun h => ?_, Or.inr (Or.inl ⟨rfl, hay ▸ hadj.1⟩)⟩
        have hxb : x = b := congrArg Subtype.val h
        exact hadj.2 (by rw [hay, ← hxb, Sym2.eq_swap])
      · refine ⟨fun h => ?_, Or.inr (Or.inr ⟨rfl, hby ▸ hadj.1⟩)⟩
        have hax : a = x := congrArg Subtype.val h
        exact hadj.2 (by rw [hax, hby])
      · exact ⟨fun h => hadj.1.ne (congrArg Subtype.val h), Or.inl hadj.1⟩
    simp [hadj, hadj_sym, O_c.antisymm_of_adj _ _ hcm_adj]

private theorem liftContract_injective {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y) :
    Function.Injective (@liftContract V _ G _ x y hxy) := by
  intro O₁ O₂ heq
  ext a b
  by_cases hadj : (contractEdge G x y).Adj a b
  · rcases hadj.2 with h1 | ⟨hat, h1⟩ | ⟨hbt, h1⟩
    · have hdel : (deleteEdge G x y).Adj a.val b.val := ⟨h1, fun h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact b.property hb
        · exact a.property ha⟩
      have hdir := congrFun (congrFun (congrArg Orientation.dir heq) a.val) b.val
      simp only [liftContract, hdel, ↓reduceIte, contractMap, a.property, b.property, ↓reduceDIte] at hdir
      exact hdir
    · have hdel : (deleteEdge G x y).Adj y b.val := ⟨h1, fun h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨hyx, _⟩ | ⟨_, hbx⟩
        · exact hxy hyx.symm
        · exact hadj.1 (Subtype.ext (hat.trans hbx.symm))⟩
      have hdir := congrFun (congrFun (congrArg Orientation.dir heq) y) b.val
      simp only [liftContract, hdel, ↓reduceIte, contractMap, b.property, ↓reduceDIte] at hdir
      have ha_eq : (⟨x, hxy⟩ : { v : V // v ≠ y }) = a := Subtype.ext hat.symm
      rwa [ha_eq] at hdir
    · have hdel : (deleteEdge G x y).Adj a.val y := ⟨h1, fun h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨hax, _⟩ | ⟨_, hyx⟩
        · exact hadj.1 (Subtype.ext (hax.trans hbt.symm))
        · exact hxy hyx.symm⟩
      have hdir := congrFun (congrFun (congrArg Orientation.dir heq) a.val) y
      simp only [liftContract, hdel, ↓reduceIte, contractMap, a.property, ↓reduceDIte] at hdir
      have hb_eq : (⟨x, hxy⟩ : { v : V // v ≠ y }) = b := Subtype.ext hbt.symm
      rwa [hb_eq] at hdir
  · rw [O₁.dir_eq_false_of_not_adj hadj, O₂.dir_eq_false_of_not_adj hadj]

private theorem liftContract_isAcyclic_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y) (O' : Orientation (deleteEdge G x y)) :
    (∃ O_c : Orientation (contractEdge G x y), O_c.IsAcyclic ∧ liftContract hxy O_c = O') ↔
      (O'.IsAcyclic ∧ ¬ O'.Reachable x y ∧ ¬ O'.Reachable y x) := by
  constructor
  · rintro ⟨O_c, hacyc_c, rfl⟩
    have hproj : ∀ {a b : V}, (liftContract hxy O_c).Reachable a b →
        O_c.Reachable (contractMap x y hxy a) (contractMap x y hxy b) := by
      intro a b hab
      induction hab with
      | @single b hstep =>
        dsimp only [liftContract] at hstep
        split_ifs at hstep with hadj
        exact Relation.TransGen.single hstep
      | @tail b c _ hstep ih =>
        dsimp only [liftContract] at hstep
        split_ifs at hstep with hadj
        exact Relation.TransGen.tail ih hstep
    refine ⟨fun v hv => hacyc_c _ (hproj hv),
      fun h => hacyc_c ⟨x, hxy⟩ (by
        have hp := hproj h
        simpa [contractMap, hxy] using hp),
      fun h => hacyc_c ⟨x, hxy⟩ (by
        have hp := hproj h
        simpa [contractMap, hxy] using hp)⟩
  · rintro ⟨hacyc', hnotxy, hnotyx⟩
    have hagree : ∀ z : V, (deleteEdge G x y).Adj x z → (deleteEdge G x y).Adj y z →
        O'.dir x z = O'.dir y z := by
      intro z hxz hyz
      cases h1 : O'.dir x z <;> cases h2 : O'.dir y z
      · rfl
      · exfalso
        have hzx : O'.dir z x = true := (O'.dir_eq_false_iff_rev_of_adj hxz).mp h1
        exact hnotyx (Relation.TransGen.head h2 (Relation.TransGen.single hzx))
      · exfalso
        have hzy : O'.dir z y = true := (O'.dir_eq_false_iff_rev_of_adj hyz).mp h2
        exact hnotxy (Relation.TransGen.head h1 (Relation.TransGen.single hzy))
      · rfl
    have hagree_in : ∀ z : V, (deleteEdge G x y).Adj z x → (deleteEdge G x y).Adj z y →
        O'.dir z x = O'.dir z y := by
      intro z hzx hzy
      have h := hagree z hzx.symm hzy.symm
      rw [O'.antisymm_of_adj x z hzx.symm, O'.antisymm_of_adj y z hzy.symm] at h
      cases h1 : O'.dir z x <;> cases h2 : O'.dir z y <;> simp_all
    let O_c : Orientation (contractEdge G x y) :=
      { dir := fun a b =>
          if a = b then false
          else if a.val = x then
            if G.Adj x b.val then O'.dir x b.val else O'.dir y b.val
          else if b.val = x then
            if G.Adj a.val x then O'.dir a.val x else O'.dir a.val y
          else O'.dir a.val b.val
        adj_of_dir := fun a b h => by
          split_ifs at h with hab hax h1 hbx h2
          · exact ⟨hab, Or.inl (hax ▸ h1)⟩
          · exact ⟨hab, Or.inr (Or.inl ⟨hax, (O'.adj_of_dir y b.val h).1⟩)⟩
          · exact ⟨hab, Or.inl (hbx ▸ h2)⟩
          · exact ⟨hab, Or.inr (Or.inr ⟨hbx, (O'.adj_of_dir a.val y h).1⟩)⟩
          · exact ⟨hab, Or.inl (O'.adj_of_dir a.val b.val h).1⟩
        antisymm_of_adj := fun a b ⟨hab, h⟩ => by
          have hab' : b ≠ a := hab.symm
          by_cases hax : a.val = x
          · have hbx : b.val ≠ x := fun hb => hab (Subtype.ext (hax.trans hb.symm))
            simp only [hab, hab', hax, hbx, ↓reduceIte]
            by_cases hxb : G.Adj x b.val
            · have hbx' : G.Adj b.val x := hxb.symm
              simp only [hxb, hbx', ↓reduceIte]
              have hdel : (deleteEdge G x y).Adj x b.val := ⟨hxb, fun heq => by
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, hby⟩ | ⟨hxy', _⟩
                · exact b.property hby
                · exact hxy hxy'⟩
              exact O'.antisymm_of_adj x b.val hdel
            · have hbx' : ¬ G.Adj b.val x := fun h' => hxb h'.symm
              simp only [hxb, hbx', ↓reduceIte]
              have hyb : G.Adj y b.val := by
                rcases h with h1 | ⟨_, h2⟩ | ⟨h2, _⟩
                · exact absurd (hax ▸ h1) hxb
                · exact h2
                · exact absurd h2 hbx
              have hdel : (deleteEdge G x y).Adj y b.val := ⟨hyb, fun heq => by
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hyx, _⟩ | ⟨_, hbx''⟩
                · exact hxy hyx.symm
                · exact hbx hbx''⟩
              exact O'.antisymm_of_adj y b.val hdel
          · by_cases hbx : b.val = x
            · simp only [hab, hab', hax, hbx, ↓reduceIte]
              by_cases hax' : G.Adj a.val x
              · have hxa' : G.Adj x a.val := hax'.symm
                simp only [hax', hxa', ↓reduceIte]
                have hdel : (deleteEdge G x y).Adj a.val x := ⟨hax', fun heq => by
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨_, hxy'⟩ | ⟨hay, _⟩
                  · exact hxy hxy'
                  · exact a.property hay⟩
                exact O'.antisymm_of_adj a.val x hdel
              · have hxa' : ¬ G.Adj x a.val := fun h' => hax' h'.symm
                simp only [hax', hxa', ↓reduceIte]
                have hay : G.Adj a.val y := by
                  rcases h with h1 | ⟨h2, _⟩ | ⟨_, h2⟩
                  · exact absurd (hbx ▸ h1) hax'
                  · exact absurd h2 hax
                  · exact h2
                have hdel : (deleteEdge G x y).Adj a.val y := ⟨hay, fun heq => by
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨hax'', _⟩ | ⟨_, hyx⟩
                  · exact hax hax''
                  · exact hxy hyx.symm⟩
                exact O'.antisymm_of_adj a.val y hdel
            · simp only [hab, hab', hax, hbx, ↓reduceIte]
              have habG : G.Adj a.val b.val := by
                rcases h with h1 | ⟨h2, _⟩ | ⟨h2, _⟩
                · exact h1
                · exact absurd h2 hax
                · exact absurd h2 hbx
              have hdel : (deleteEdge G x y).Adj a.val b.val := ⟨habG, fun heq => by
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, hb⟩ | ⟨ha, _⟩
                · exact b.property hb
                · exact a.property ha⟩
              exact O'.antisymm_of_adj a.val b.val hdel }
    have hlift : liftContract hxy O_c = O' := by
      ext a b
      dsimp only [liftContract]
      by_cases hdel : (deleteEdge G x y).Adj a b
      · simp only [hdel, ↓reduceIte]
        have hne_cm : contractMap x y hxy a ≠ contractMap x y hxy b := by
          dsimp only [contractMap]
          split_ifs with hay hby hby
          · exact absurd (hay.trans hby.symm) hdel.1.ne
          · intro h; have hxb : x = b := congrArg Subtype.val h
            exact hdel.2 (by rw [hay, ← hxb, Sym2.eq_swap])
          · intro h; have hax : a = x := congrArg Subtype.val h
            exact hdel.2 (by rw [hax, hby])
          · intro h; exact hdel.1.ne (congrArg Subtype.val h)
        by_cases hay : a = y
        · subst a
          have hby : b ≠ y := hdel.1.ne.symm
          have hbx : b ≠ x := fun h => hdel.2 (by rw [h, Sym2.eq_swap])
          have hne' : (⟨x, hxy⟩ : { v : V // v ≠ y }) ≠ ⟨b, hby⟩ := fun h => hbx (congrArg Subtype.val h).symm
          dsimp only [contractMap, O_c]
          simp only [↓reduceDIte, hby, hne', ↓reduceIte]
          by_cases hxb : G.Adj x b
          · simp only [hxb, ↓reduceIte]
            exact hagree b ⟨hxb, fun heq => by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hby'⟩ | ⟨hxy', _⟩
              · exact hby hby'
              · exact hxy hxy'⟩ hdel
          · simp only [hxb, ↓reduceIte]
        · by_cases hby : b = y
          · subst b
            have hax : a ≠ x := fun h => hdel.2 (by rw [h])
            have hne' : (⟨a, hay⟩ : { v : V // v ≠ y }) ≠ ⟨x, hxy⟩ := fun h => hax (congrArg Subtype.val h)
            dsimp only [contractMap, O_c]
            simp only [hay, ↓reduceDIte, hne', hax, ↓reduceIte]
            by_cases haxG : G.Adj a x
            · simp only [haxG, ↓reduceIte]
              exact hagree_in a ⟨haxG, fun heq => by
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, hxy'⟩ | ⟨hay', _⟩
                · exact hxy hxy'
                · exact hay hay'⟩ hdel
            · simp only [haxG, ↓reduceIte]
          · have hne' : (⟨a, hay⟩ : { v : V // v ≠ y }) ≠ ⟨b, hby⟩ := fun h => hdel.1.ne (congrArg Subtype.val h)
            simp only [contractMap, hay, hby, ↓reduceDIte, O_c, hne', ↓reduceIte]
            by_cases hax : a = x
            · subst hax; simp [hdel.1]
            · by_cases hbx : b = x
              · subst hbx; simp [hax, hdel.1]
              · simp [hax, hbx]
      · simp only [hdel, ↓reduceIte]
        exact (O'.dir_eq_false_of_not_adj hdel).symm
    have hacyc_c : O_c.IsAcyclic := by
      have hstep_lift : ∀ a b : { v : V // v ≠ y }, O_c.dir a b = true →
          ∃ a' b' : V, contractMap x y hxy a' = a ∧ contractMap x y hxy b' = b ∧
            O'.dir a' b' = true := by
        intro a b hdir
        dsimp only [O_c] at hdir
        split_ifs at hdir with h1 h2 h3 h4 h5
        · have ha : (⟨x, hxy⟩ : { v : V // v ≠ y }) = a := Subtype.ext h2.symm
          exact ⟨x, b.val, by simp [contractMap, hxy, ha],
            by simp [contractMap, b.property], hdir⟩
        · have ha : (⟨x, hxy⟩ : { v : V // v ≠ y }) = a := Subtype.ext h2.symm
          exact ⟨y, b.val, by simp [contractMap, ha],
            by simp [contractMap, b.property], hdir⟩
        · have hb : (⟨x, hxy⟩ : { v : V // v ≠ y }) = b := Subtype.ext h4.symm
          exact ⟨a.val, x, by simp [contractMap, a.property],
            by simp [contractMap, hxy, hb], hdir⟩
        · have hb : (⟨x, hxy⟩ : { v : V // v ≠ y }) = b := Subtype.ext h4.symm
          exact ⟨a.val, y, by simp [contractMap, a.property],
            by simp [contractMap, hb], hdir⟩
        · exact ⟨a.val, b.val, by simp [contractMap, a.property],
            by simp [contractMap, b.property], hdir⟩
      have hreach_lift : ∀ {a b : { v : V // v ≠ y }}, O_c.Reachable a b →
          ∃ a' b' : V, contractMap x y hxy a' = a ∧ contractMap x y hxy b' = b ∧
            (O'.Reachable a' b' ∨
              ((O'.Reachable a' x ∨ O'.Reachable a' y) ∧ (O'.Reachable x b' ∨ O'.Reachable y b'))) := by
        intro a b hab
        induction hab with
        | @single b hstep =>
          obtain ⟨a', b', ha', hb', hdir⟩ := hstep_lift a b hstep
          exact ⟨a', b', ha', hb', Or.inl (Relation.TransGen.single hdir)⟩
        | @tail b c _ hstep ih =>
          obtain ⟨a', b₁, ha', hb₁, hpath⟩ := ih
          obtain ⟨b₂, c', hb₂, hc', hdir⟩ := hstep_lift b c hstep
          have hb_eq : b₁ = b₂ ∨ (b₁ = x ∧ b₂ = y) ∨ (b₁ = y ∧ b₂ = x) := by
            have hcm : contractMap x y hxy b₁ = contractMap x y hxy b₂ := hb₁.trans hb₂.symm
            dsimp only [contractMap] at hcm
            split_ifs at hcm with h1 h2 h2
            · exact Or.inl (h1.trans h2.symm)
            · exact Or.inr (Or.inr ⟨h1, (congrArg Subtype.val hcm).symm⟩)
            · exact Or.inr (Or.inl ⟨congrArg Subtype.val hcm, h2⟩)
            · exact Or.inl (congrArg Subtype.val hcm)
          refine ⟨a', c', ha', hc', ?_⟩
          rcases hb_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hpath with h1 | ⟨h1, h2⟩
            · exact Or.inl (Relation.TransGen.tail h1 hdir)
            · refine Or.inr ⟨h1, ?_⟩
              rcases h2 with h2 | h2
              · exact Or.inl (Relation.TransGen.tail h2 hdir)
              · exact Or.inr (Relation.TransGen.tail h2 hdir)
          · rcases hpath with h1 | ⟨h1, _⟩
            · exact Or.inr ⟨Or.inl h1, Or.inr (Relation.TransGen.single hdir)⟩
            · exact Or.inr ⟨h1, Or.inr (Relation.TransGen.single hdir)⟩
          · rcases hpath with h1 | ⟨h1, _⟩
            · exact Or.inr ⟨Or.inr h1, Or.inl (Relation.TransGen.single hdir)⟩
            · exact Or.inr ⟨h1, Or.inl (Relation.TransGen.single hdir)⟩
      intro v hv
      obtain ⟨a', b', ha', hb', hpath⟩ := hreach_lift hv
      have hab_eq : a' = b' ∨ (a' = x ∧ b' = y) ∨ (a' = y ∧ b' = x) := by
        have hcm : contractMap x y hxy a' = contractMap x y hxy b' := ha'.trans hb'.symm
        dsimp only [contractMap] at hcm
        split_ifs at hcm with h1 h2 h2
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inr (Or.inr ⟨h1, (congrArg Subtype.val hcm).symm⟩)
        · exact Or.inr (Or.inl ⟨congrArg Subtype.val hcm, h2⟩)
        · exact Or.inl (congrArg Subtype.val hcm)
      rcases hpath with h1 | ⟨h1, h2⟩
      · rcases hab_eq with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [heq] at h1; exact hacyc' b' h1
        · rw [ha, hb] at h1; exact hnotxy h1
        · rw [ha, hb] at h1; exact hnotyx h1
      · rcases hab_eq with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [heq] at h1
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact hacyc' x (Relation.TransGen.trans h2 h1)
          · exact hnotyx (Relation.TransGen.trans h2 h1)
          · exact hnotxy (Relation.TransGen.trans h2 h1)
          · exact hacyc' y (Relation.TransGen.trans h2 h1)
        · rw [ha] at h1
          rcases h1 with h1 | h1
          · exact hacyc' x h1
          · exact hnotxy h1
        · rw [ha] at h1
          rcases h1 with h1 | h1
          · exact hnotyx h1
          · exact hacyc' y h1
    exact ⟨O_c, hacyc_c, hlift⟩

/-- Exact deletion-contraction identity for bipolar orientations:
if `uv` and `xy` are distinct edges with `y ∉ {u, v}` and neither `x` nor `y` is isolated
in `G - xy`, then `U(G; u, v) = U(G - xy; u, v) + U(G / xy; u', v')`. -/
theorem bipolarCount_del_contr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x y : V}
    (huv : G.Adj u v) (hxy : G.Adj x y) (hyu : y ≠ u) (hyv : y ≠ v)
    (hx_deg : ∃ z : V, (deleteEdge G x y).Adj x z)
    (hy_deg : ∃ z : V, (deleteEdge G x y).Adj y z) :
    bipolarCount G u v =
      bipolarCount (deleteEdge G x y) u v +
      bipolarCount (contractEdge G x y) ⟨u, hyu.symm⟩ ⟨v, hyv.symm⟩ := by
  classical
  let u' : { w : V // w ≠ y } := ⟨u, hyu.symm⟩
  let v' : { w : V // w ≠ y } := ⟨v, hyv.symm⟩
  have hxy_ne : x ≠ y := hxy.ne
  have hdel_uv : (deleteEdge G x y).Adj u v := ⟨huv, fun h => by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, hvy⟩ | ⟨huy, _⟩
    · exact hyv hvy.symm
    · exact hyu huy.symm⟩
  have hsum_G : bipolarCount G u v =
      ∑ O' : Orientation (deleteEdge G x y),
        ((if (extendEdge hxy O').IsBipolar u v then 1 else 0) +
         (if (extendEdgeRev hxy O').IsBipolar u v then 1 else 0)) := by
    unfold bipolarCount
    rw [Fintype.card_subtype, Finset.card_filter]
    have hfib : (∑ O : Orientation G, if O.IsBipolar u v then 1 else 0) =
        ∑ O' : Orientation (deleteEdge G x y),
          ∑ O ∈ Finset.univ.filter (fun O : Orientation G => restrictEdge x y O = O'),
            if O.IsBipolar u v then 1 else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := restrictEdge x y)
        (fun _ _ => Finset.mem_univ _)]
    rw [hfib]
    apply Finset.sum_congr rfl
    intro O' _
    have hset : Finset.univ.filter (fun O : Orientation G => restrictEdge x y O = O') =
        {extendEdge hxy O', extendEdgeRev hxy O'} := by
      ext O
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        rw [← h]
        exact extendEdge_eq_or_eq hxy O
      · rintro (rfl | rfl)
        · exact restrictEdge_extendEdge hxy O'
        · exact restrictEdge_extendEdgeRev hxy O'
    rw [hset, Finset.sum_pair (extendEdge_ne_rev hxy O')]
  have hsum_del : bipolarCount (deleteEdge G x y) u v =
      ∑ O' : Orientation (deleteEdge G x y), if O'.IsBipolar u v then 1 else 0 := by
    unfold bipolarCount
    rw [Fintype.card_subtype, Finset.card_filter]
  have hsum_con : bipolarCount (contractEdge G x y) u' v' =
      ∑ O' : Orientation (deleteEdge G x y),
        if ∃ O_c : Orientation (contractEdge G x y),
            O_c.IsBipolar u' v' ∧ liftContract hxy_ne O_c = O' then 1 else 0 := by
    unfold bipolarCount
    rw [Fintype.card_subtype, Finset.card_filter]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (liftContract hxy_ne)))]
    · rw [Finset.sum_image (fun a _ b _ h => liftContract_injective hxy_ne h)]
      apply Finset.sum_congr rfl
      intro O_c _
      have hiff : (∃ O_c' : Orientation (contractEdge G x y),
          O_c'.IsBipolar u' v' ∧ liftContract hxy_ne O_c' = liftContract hxy_ne O_c) ↔
          O_c.IsBipolar u' v' := by
        constructor
        · rintro ⟨O_c', hb, heq⟩
          rwa [liftContract_injective hxy_ne heq] at hb
        · intro hb; exact ⟨O_c, hb, rfl⟩
      simp [hiff]
    · intro O' _ hnot
      have hno : ¬ ∃ O_c : Orientation (contractEdge G x y),
          O_c.IsBipolar u' v' ∧ liftContract hxy_ne O_c = O' := by
        rintro ⟨O_c, _, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨O_c, Finset.mem_univ O_c, rfl⟩)
      simp [hno]
  rw [hsum_G, hsum_del, hsum_con, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro O' _
  have hsrc_ext : ∀ z : V, (extendEdge hxy O').IsSource z ↔
      (O'.IsSource z ∧ z ≠ y) := by
    intro z
    constructor
    · intro hs
      refine ⟨fun w => ?_, fun hzy => by
        subst hzy
        have h1 := hs x
        simp [extendEdge] at h1⟩
      have h1 := hs w
      dsimp only [extendEdge] at h1
      split_ifs at h1 with hw1 hw2
      · exact O'.dir_eq_false_of_not_adj (fun hadj => hadj.2 (by rw [hw2.1, hw2.2, Sym2.eq_swap]))
      · exact h1
    · rintro ⟨hs, hzy⟩ w
      dsimp only [extendEdge]
      split_ifs with h1 h2
      · exact absurd h1.2 hzy
      · rfl
      · exact hs w
  have hsnk_ext : ∀ z : V, (extendEdge hxy O').IsSink z ↔
      (O'.IsSink z ∧ z ≠ x) := by
    intro z
    constructor
    · intro hs
      refine ⟨fun w => ?_, fun hzx => by
        subst hzx
        have h1 := hs y
        simp [extendEdge] at h1⟩
      have h1 := hs w
      dsimp only [extendEdge] at h1
      split_ifs at h1 with hw1 hw2
      · exact O'.dir_eq_false_of_not_adj (fun hadj => hadj.2 (by rw [hw2.1, hw2.2, Sym2.eq_swap]))
      · exact h1
    · rintro ⟨hs, hzx⟩ w
      dsimp only [extendEdge]
      split_ifs with h1 h2
      · exact absurd h1.1 hzx
      · rfl
      · exact hs w
  have hsrc_ext' : ∀ z : V, (extendEdgeRev hxy O').IsSource z ↔
      (O'.IsSource z ∧ z ≠ x) := by
    intro z
    constructor
    · intro hs
      refine ⟨fun w => ?_, fun hzx => by
        subst hzx
        have h1 := hs y
        simp [extendEdgeRev] at h1⟩
      have h1 := hs w
      dsimp only [extendEdgeRev] at h1
      split_ifs at h1 with hw1 hw2
      · exact O'.dir_eq_false_of_not_adj (fun hadj => hadj.2 (by rw [hw2.1, hw2.2]))
      · exact h1
    · rintro ⟨hs, hzx⟩ w
      dsimp only [extendEdgeRev]
      split_ifs with h1 h2
      · exact absurd h1.2 hzx
      · rfl
      · exact hs w
  have hsnk_ext' : ∀ z : V, (extendEdgeRev hxy O').IsSink z ↔
      (O'.IsSink z ∧ z ≠ y) := by
    intro z
    constructor
    · intro hs
      refine ⟨fun w => ?_, fun hzy => by
        subst hzy
        have h1 := hs x
        simp [extendEdgeRev] at h1⟩
      have h1 := hs w
      dsimp only [extendEdgeRev] at h1
      split_ifs at h1 with hw1 hw2
      · exact O'.dir_eq_false_of_not_adj (fun hadj => hadj.2 (by rw [hw2.1, hw2.2]))
      · exact h1
    · rintro ⟨hs, hzy⟩ w
      dsimp only [extendEdgeRev]
      split_ifs with h1 h2
      · exact absurd h1.1 hzy
      · rfl
      · exact hs w
  have hcon_src : ∀ (O_c : Orientation (contractEdge G x y)), liftContract hxy_ne O_c = O' →
      ∀ a : { w : V // w ≠ y },
        O_c.IsSource a ↔
          if a.val = x then (O'.IsSource x ∧ O'.IsSource y) else O'.IsSource a.val := by
    intro O_c rfl a
    by_cases hax : a.val = x
    · simp only [hax, ↓reduceIte]
      have ha_eq : a = ⟨x, hxy_ne⟩ := Subtype.ext hax
      rw [ha_eq]
      constructor
      · intro hs
        refine ⟨fun w => ?_, fun w => ?_⟩
        · dsimp only [liftContract]
          split_ifs with hdel
          · have h1 := hs (contractMap x y hxy_ne w)
            simpa [contractMap, hxy_ne] using h1
          · rfl
        · dsimp only [liftContract]
          split_ifs with hdel
          · have h1 := hs (contractMap x y hxy_ne w)
            simpa [contractMap] using h1
          · rfl
      · rintro ⟨hsx, hsy⟩ b
        cases hdir : O_c.dir b ⟨x, hxy_ne⟩
        · rfl
        · exfalso
          have hadj := O_c.adj_of_dir b ⟨x, hxy_ne⟩ hdir
          rcases hadj.2 with h1 | ⟨hbx, _⟩ | ⟨_, h1⟩
          · have hdel : (deleteEdge G x y).Adj b.val x := ⟨h1, fun heq => by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hxy'⟩ | ⟨hby, _⟩
              · exact hxy_ne hxy'
              · exact b.property hby⟩
            have h0 := hsx b.val
            simp only [liftContract, hdel, ↓reduceIte, contractMap, b.property, hxy_ne, ↓reduceDIte] at h0
            rw [hdir] at h0; cases h0
          · exact hadj.1 (Subtype.ext hbx)
          · have hdel : (deleteEdge G x y).Adj b.val y := ⟨h1, fun heq => by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hbx, _⟩ | ⟨_, hyx⟩
              · exact hadj.1 (Subtype.ext hbx)
              · exact hxy_ne hyx.symm⟩
            have h0 := hsy b.val
            simp only [liftContract, hdel, ↓reduceIte, contractMap, b.property, ↓reduceDIte] at h0
            rw [hdir] at h0; cases h0
    · simp only [hax, ↓reduceIte]
      constructor
      · intro hs w
        dsimp only [liftContract]
        split_ifs with hdel
        · have h1 := hs (contractMap x y hxy_ne w)
          simpa [contractMap, a.property] using h1
        · rfl
      · intro hs b
        cases hdir : O_c.dir b a
        · rfl
        · exfalso
          have hadj := O_c.adj_of_dir b a hdir
          rcases hadj.2 with h1 | ⟨hbx, h1⟩ | ⟨hax', _⟩
          · have hdel : (deleteEdge G x y).Adj b.val a.val := ⟨h1, fun heq => by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hay⟩ | ⟨hby, _⟩
              · exact a.property hay
              · exact b.property hby⟩
            have h0 := hs b.val
            simp only [liftContract, hdel, ↓reduceIte, contractMap, a.property, b.property, ↓reduceDIte] at h0
            rw [hdir] at h0; cases h0
          · have hdel : (deleteEdge G x y).Adj y a.val := ⟨h1, fun heq => by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hyx, _⟩ | ⟨_, hax'⟩
              · exact hxy_ne hyx.symm
              · exact hax hax'⟩
            have h0 := hs y
            simp only [liftContract, hdel, ↓reduceIte, contractMap, a.property, ↓reduceDIte] at h0
            have hb_eq : (⟨x, hxy_ne⟩ : { v : V // v ≠ y }) = b := Subtype.ext hbx.symm
            rw [hb_eq, hdir] at h0; cases h0
          · exact hax hax'
  have hcon_snk : ∀ (O_c : Orientation (contractEdge G x y)), liftContract hxy_ne O_c = O' →
      ∀ a : { w : V // w ≠ y },
        O_c.IsSink a ↔
          if a.val = x then (O'.IsSink x ∧ O'.IsSink y) else O'.IsSink a.val := by
    intro O_c rfl a
    by_cases hax : a.val = x
    · simp only [hax, ↓reduceIte]
      have ha_eq : a = ⟨x, hxy_ne⟩ := Subtype.ext hax
      rw [ha_eq]
      constructor
      · intro hs
        refine ⟨fun w => ?_, fun w => ?_⟩
        · dsimp only [liftContract]
          split_ifs with hdel
          · have h1 := hs (contractMap x y hxy_ne w)
            simpa [contractMap, hxy_ne] using h1
          · rfl
        · dsimp only [liftContract]
          split_ifs with hdel
          · have h1 := hs (contractMap x y hxy_ne w)
            simpa [contractMap] using h1
          · rfl
      · rintro ⟨hsx, hsy⟩ b
        cases hdir : O_c.dir ⟨x, hxy_ne⟩ b
        · rfl
        · exfalso
          have hadj := O_c.adj_of_dir ⟨x, hxy_ne⟩ b hdir
          rcases hadj.2 with h1 | ⟨_, h1⟩ | ⟨hbx, _⟩
          · have hdel : (deleteEdge G x y).Adj x b.val := ⟨h1, fun heq => by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hby⟩ | ⟨hxy', _⟩
              · exact b.property hby
              · exact hxy_ne hxy'⟩
            have h0 := hsx b.val
            simp only [liftContract, hdel, ↓reduceIte, contractMap, b.property, hxy_ne, ↓reduceDIte] at h0
            rw [hdir] at h0; cases h0
          · have hdel : (deleteEdge G x y).Adj y b.val := ⟨h1, fun heq => by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hyx, _⟩ | ⟨_, hbx⟩
              · exact hxy_ne hyx.symm
              · exact hadj.1 (Subtype.ext hbx.symm)⟩
            have h0 := hsy b.val
            simp only [liftContract, hdel, ↓reduceIte, contractMap, b.property, ↓reduceDIte] at h0
            rw [hdir] at h0; cases h0
          · exact hadj.1 (Subtype.ext hbx.symm)
    · simp only [hax, ↓reduceIte]
      constructor
      · intro hs w
        dsimp only [liftContract]
        split_ifs with hdel
        · have h1 := hs (contractMap x y hxy_ne w)
          simpa [contractMap, a.property] using h1
        · rfl
      · intro hs b
        cases hdir : O_c.dir a b
        · rfl
        · exfalso
          have hadj := O_c.adj_of_dir a b hdir
          rcases hadj.2 with h1 | ⟨hax', _⟩ | ⟨hbx, h1⟩
          · have hdel : (deleteEdge G x y).Adj a.val b.val := ⟨h1, fun heq => by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hby⟩ | ⟨hay, _⟩
              · exact b.property hby
              · exact a.property hay⟩
            have h0 := hs b.val
            simp only [liftContract, hdel, ↓reduceIte, contractMap, a.property, b.property, ↓reduceDIte] at h0
            rw [hdir] at h0; cases h0
          · exact hax hax'
          · have hdel : (deleteEdge G x y).Adj a.val y := ⟨h1, fun heq => by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hax', _⟩ | ⟨_, hyx⟩
              · exact hax hax'
              · exact hxy_ne hyx.symm⟩
            have h0 := hs y
            simp only [liftContract, hdel, ↓reduceIte, contractMap, a.property, ↓reduceDIte] at h0
            have hb_eq : (⟨x, hxy_ne⟩ : { v : V // v ≠ y }) = b := Subtype.ext hbx.symm
            rw [hb_eq, hdir] at h0; cases h0
  by_cases hacyc' : O'.IsAcyclic
  · by_cases hother : ∀ z : V, z ≠ x → z ≠ y →
        (O'.IsSource z ↔ z = u) ∧ (O'.IsSink z ↔ z = v)
    · by_cases hxy_r : O'.Reachable x y
      · have hnotyx : ¬ O'.Reachable y x := fun h => hacyc' x (Relation.TransGen.trans hxy_r h)
        have hno_con : ¬ ∃ O_c : Orientation (contractEdge G x y),
            O_c.IsBipolar u' v' ∧ liftContract hxy_ne O_c = O' := by
          rintro ⟨O_c, hb, heq⟩
          exact ((liftContract_isAcyclic_iff hxy_ne O').mp ⟨O_c, hb.1, heq⟩).2.1 hxy_r
        have hno_yx : ¬ (extendEdgeRev hxy O').IsBipolar u v := fun hb =>
          ((extendEdgeRev_isAcyclic_iff hxy O').mp hb.1).2 hxy_r
        have hx_not_snk : ¬ O'.IsSink x := by
          obtain ⟨w, hw⟩ := reachable_exists_out O' hxy_r
          exact O'.not_isSink_of_dir hw
        have hy_not_src : ¬ O'.IsSource y := by
          cases hxy_r with
          | single h => exact O'.not_isSource_of_dir h
          | tail _ h => exact O'.not_isSource_of_dir h
        have hiff_xy : (extendEdge hxy O').IsBipolar u v ↔ O'.IsBipolar u v := by
          unfold Orientation.IsBipolar
          rw [extendEdge_isAcyclic_iff hxy O']
          constructor
          · rintro ⟨⟨_, _⟩, hsrc, hsnk⟩
            refine ⟨hacyc', fun z => ?_, fun z => ?_⟩
            · by_cases hzy : z = y
              · subst hzy; exact ⟨fun h => absurd h hy_not_src, fun h => absurd h hyu⟩
              · rw [← hsrc z, hsrc_ext z]; simp [hzy]
            · by_cases hzx : z = x
              · subst z
                have hxv : x ≠ v := fun h => by
                  subst h
                  have := (hsnk x).mpr rfl
                  exact ((hsnk_ext x).mp this).2 rfl
                exact ⟨fun h => absurd h hx_not_snk, fun h => absurd h hxv⟩
              · rw [← hsnk z, hsnk_ext z]; simp [hzx]
          · rintro ⟨_, hsrc, hsnk⟩
            refine ⟨⟨hacyc', hnotyx⟩, fun z => ?_, fun z => ?_⟩
            · rw [hsrc_ext z, hsrc z]
              exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hyu.symm⟩⟩
            · rw [hsnk_ext z, hsnk z]
              refine ⟨fun h => h.1, fun h => ⟨h, fun hzx => ?_⟩⟩
              rw [hzx] at h
              exact hx_not_snk ((hsnk x).mpr h)
        simp [hno_con, hno_yx, hiff_xy]
      · by_cases hyx_r : O'.Reachable y x
        · have hno_con : ¬ ∃ O_c : Orientation (contractEdge G x y),
              O_c.IsBipolar u' v' ∧ liftContract hxy_ne O_c = O' := by
            rintro ⟨O_c, hb, heq⟩
            exact ((liftContract_isAcyclic_iff hxy_ne O').mp ⟨O_c, hb.1, heq⟩).2.2 hyx_r
          have hno_xy : ¬ (extendEdge hxy O').IsBipolar u v := fun hb =>
            ((extendEdge_isAcyclic_iff hxy O').mp hb.1).2 hyx_r
          have hy_not_snk : ¬ O'.IsSink y := by
            obtain ⟨w, hw⟩ := reachable_exists_out O' hyx_r
            exact O'.not_isSink_of_dir hw
          have hx_not_src : ¬ O'.IsSource x := by
            cases hyx_r with
            | single h => exact O'.not_isSource_of_dir h
            | tail _ h => exact O'.not_isSource_of_dir h
          have hiff_yx : (extendEdgeRev hxy O').IsBipolar u v ↔ O'.IsBipolar u v := by
            unfold Orientation.IsBipolar
            rw [extendEdgeRev_isAcyclic_iff hxy O']
            constructor
            · rintro ⟨⟨_, _⟩, hsrc, hsnk⟩
              refine ⟨hacyc', fun z => ?_, fun z => ?_⟩
              · by_cases hzx : z = x
                · subst z
                  have hxu : x ≠ u := fun h => by
                    subst h
                    have := (hsrc x).mpr rfl
                    exact ((hsrc_ext' x).mp this).2 rfl
                  exact ⟨fun h => absurd h hx_not_src, fun h => absurd h hxu⟩
                · rw [← hsrc z, hsrc_ext' z]; simp [hzx]
              · by_cases hzy : z = y
                · subst hzy; exact ⟨fun h => absurd h hy_not_snk, fun h => absurd h hyv⟩
                · rw [← hsnk z, hsnk_ext' z]; simp [hzy]
            · rintro ⟨_, hsrc, hsnk⟩
              refine ⟨⟨hacyc', hxy_r⟩, fun z => ?_, fun z => ?_⟩
              · rw [hsrc_ext' z, hsrc z]
                refine ⟨fun h => h.1, fun h => ⟨h, fun hzx => ?_⟩⟩
                rw [hzx] at h
                exact hx_not_src ((hsrc x).mpr h)
              · rw [hsnk_ext' z, hsnk z]
                exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hyv.symm⟩⟩
          simp [hno_con, hno_xy, hiff_yx]
        · obtain ⟨O_c, hacyc_c, hlift_c⟩ :=
            (liftContract_isAcyclic_iff hxy_ne O').mpr ⟨hacyc', hxy_r, hyx_r⟩
          have hcon_iff : (∃ O_c' : Orientation (contractEdge G x y),
              O_c'.IsBipolar u' v' ∧ liftContract hxy_ne O_c' = O') ↔ O_c.IsBipolar u' v' := by
            constructor
            · rintro ⟨O_c', hb, heq⟩
              rwa [liftContract_injective hxy_ne (heq.trans hlift_c.symm)] at hb
            · intro hb; exact ⟨O_c, hb, hlift_c⟩
          rw [if_congr hcon_iff rfl rfl]
          have hxy_acyc : (extendEdge hxy O').IsAcyclic :=
            (extendEdge_isAcyclic_iff hxy O').mpr ⟨hacyc', hyx_r⟩
          have hyx_acyc : (extendEdgeRev hxy O').IsAcyclic :=
            (extendEdgeRev_isAcyclic_iff hxy O').mpr ⟨hacyc', hxy_r⟩
          have hx_noniso : ¬ O'.IsSource x ∨ ¬ O'.IsSink x := by
            obtain ⟨z, hxz⟩ := hx_deg
            rcases O'.dir_or_dir_of_adj hxz with h1 | h2
            · exact Or.inr (O'.not_isSink_of_dir h1)
            · exact Or.inl (O'.not_isSource_of_dir h2)
          have hy_noniso : ¬ O'.IsSource y ∨ ¬ O'.IsSink y := by
            obtain ⟨z, hyz⟩ := hy_deg
            rcases O'.dir_or_dir_of_adj hyz with h1 | h2
            · exact Or.inr (O'.not_isSink_of_dir h1)
            · exact Or.inl (O'.not_isSource_of_dir h2)
          by_cases hxu : x = u
          · subst hxu
            have hxv : x ≠ v := huv.ne
            have hnot_del : ¬ O'.IsBipolar x v := fun hb =>
              hxy_r (Orientation.reachable_of_unique_source O' hb.1 hb.2.1 y hyu)
            have hnot_yx : ¬ (extendEdgeRev hxy O').IsBipolar x v := fun hb =>
              ((hsrc_ext' x).mp (hb.2.1 x |>.mpr rfl)).2 rfl
            have hxy_iff : (extendEdge hxy O').IsBipolar x v ↔
                (O'.IsSource x ∧ ¬ O'.IsSink x ∧ ¬ O'.IsSink y) := by
              unfold Orientation.IsBipolar
              constructor
              · rintro ⟨_, hsrc, hsnk⟩
                refine ⟨((hsrc_ext x).mp ((hsrc x).mpr rfl)).1, ?_, ?_⟩
                · intro h
                  rcases O'.dir_or_dir_of_adj hdel_uv with h1 | h2
                  · exact O'.not_isSink_of_dir h1 h
                  · exact O'.not_isSource_of_dir h2 ((hsrc_ext x).mp ((hsrc x).mpr rfl)).1
                · intro h
                  exact hyv ((hsnk y).mp ((hsnk_ext y).mpr ⟨h, hyu.symm.symm⟩))
              · rintro ⟨hsx, hnsx, hnsy⟩
                refine ⟨hxy_acyc, fun z => ?_, fun z => ?_⟩
                · rw [hsrc_ext z]
                  by_cases hzx : z = x
                  · subst hzx; simp [hsx, hyu.symm]
                  · by_cases hzy : z = y
                    · subst hzy; simp [hyu]
                    · simp [(hother z hzx hzy).1, hzx, hzy]
                · rw [hsnk_ext z]
                  by_cases hzx : z = x
                  · subst hzx; simp [hxv]
                  · by_cases hzy : z = y
                    · subst hzy; simp [hnsy, hyv]
                    · simp [(hother z hzx hzy).2, hzx]
            have hoc_iff : O_c.IsBipolar u' v' ↔ (O'.IsSource x ∧ O'.IsSource y ∧ ¬ O'.IsSink x) := by
              unfold Orientation.IsBipolar
              constructor
              · rintro ⟨_, hsrc, hsnk⟩
                have hs := (hcon_src O_c hlift_c u').mp ((hsrc u').mpr rfl)
                simp only [u', ↓reduceIte] at hs
                refine ⟨hs.1, hs.2, ?_⟩
                intro h
                rcases O'.dir_or_dir_of_adj hdel_uv with h1 | h2
                · exact O'.not_isSink_of_dir h1 h
                · exact O'.not_isSource_of_dir h2 hs.1
              · rintro ⟨hsx, hsy, hnsx⟩
                refine ⟨hacyc_c, fun a => ?_, fun a => ?_⟩
                · rw [hcon_src O_c hlift_c a]
                  by_cases hax : a.val = x
                  · simp only [hax, ↓reduceIte, hsx, hsy, and_self, true_iff]
                    exact Subtype.ext hax
                  · simp only [hax, ↓reduceIte]
                    rw [(hother a.val hax a.property).1]
                    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
                · rw [hcon_snk O_c hlift_c a]
                  by_cases hax : a.val = x
                  · simp only [hax, ↓reduceIte, hnsx, false_and, false_iff]
                    intro h; exact hxv (hax.symm.trans (congrArg Subtype.val h))
                  · simp only [hax, ↓reduceIte]
                    rw [(hother a.val hax a.property).2]
                    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
            have hnot_both : ¬ (O'.IsSource x ∧ ¬ O'.IsSource y ∧ ¬ O'.IsSink x ∧ ¬ O'.IsSink y) := by
              rintro ⟨hsx, hnsy_src, hnsx, hnsy_snk⟩
              apply hnot_del
              refine ⟨hacyc', fun z => ?_, fun z => ?_⟩
              · by_cases hzx : z = x
                · subst hzx; simp [hsx]
                · by_cases hzy : z = y
                  · subst hzy; simp [hnsy_src, hyu]
                  · exact (hother z hzx hzy).1
              · by_cases hzx : z = x
                · subst hzx; simp [hnsx, hxv]
                · by_cases hzy : z = y
                  · subst hzy; simp [hnsy_snk, hyv]
                  · exact (hother z hzx hzy).2
            simp only [hnot_del, hnot_yx, hxy_iff, hoc_iff, ↓reduceIte, add_zero, zero_add]
            by_cases hsx : O'.IsSource x <;> by_cases hnsx : O'.IsSink x <;>
            by_cases hsy : O'.IsSource y <;> by_cases hnsy : O'.IsSink y <;>
            simp_all
          · by_cases hxv : x = v
            · subst hxv
              have hnot_del : ¬ O'.IsBipolar u x := fun hb =>
                hyx_r (Orientation.reachable_of_unique_sink O' hb.1 hb.2.2 y hyv)
              have hnot_xy : ¬ (extendEdge hxy O').IsBipolar u x := fun hb =>
                ((hsnk_ext x).mp (hb.2.2 x |>.mpr rfl)).2 rfl
              have hyx_iff : (extendEdgeRev hxy O').IsBipolar u x ↔
                  (O'.IsSink x ∧ ¬ O'.IsSource x ∧ ¬ O'.IsSource y) := by
                unfold Orientation.IsBipolar
                constructor
                · rintro ⟨_, hsrc, hsnk⟩
                  refine ⟨((hsnk_ext' x).mp ((hsnk x).mpr rfl)).1, ?_, ?_⟩
                  · intro h
                    rcases O'.dir_or_dir_of_adj hdel_uv with h1 | h2
                    · exact O'.not_isSource_of_dir h1 h
                    · exact O'.not_isSink_of_dir h2 ((hsnk_ext' x).mp ((hsnk x).mpr rfl)).1
                  · intro h
                    exact hyu ((hsrc y).mp ((hsrc_ext' y).mpr ⟨h, hxy_ne.symm⟩))
                · rintro ⟨hsx, hnsx, hnsy⟩
                  refine ⟨hyx_acyc, fun z => ?_, fun z => ?_⟩
                  · rw [hsrc_ext' z]
                    by_cases hzx : z = x
                    · subst hzx; simp [hxu]
                    · by_cases hzy : z = y
                      · subst hzy; simp [hnsy, hyu]
                      · simp [(hother z hzx hzy).1, hzx]
                  · rw [hsnk_ext' z]
                    by_cases hzx : z = x
                    · subst hzx; simp [hsx, hyv.symm]
                    · by_cases hzy : z = y
                      · subst hzy; simp [hyv]
                      · simp [(hother z hzx hzy).2, hzx, hzy]
              have hoc_iff : O_c.IsBipolar u' v' ↔ (O'.IsSink x ∧ O'.IsSink y ∧ ¬ O'.IsSource x) := by
                unfold Orientation.IsBipolar
                constructor
                · rintro ⟨_, hsrc, hsnk⟩
                  have hs := (hcon_snk O_c hlift_c v').mp ((hsnk v').mpr rfl)
                  simp only [v', ↓reduceIte] at hs
                  refine ⟨hs.1, hs.2, ?_⟩
                  intro h
                  rcases O'.dir_or_dir_of_adj hdel_uv with h1 | h2
                  · exact O'.not_isSource_of_dir h1 h
                  · exact O'.not_isSink_of_dir h2 hs.1
                · rintro ⟨hsx, hsy, hnsx⟩
                  refine ⟨hacyc_c, fun a => ?_, fun a => ?_⟩
                  · rw [hcon_src O_c hlift_c a]
                    by_cases hax : a.val = x
                    · simp only [hax, ↓reduceIte, hnsx, false_and, false_iff]
                      intro h; exact hxu (hax.symm.trans (congrArg Subtype.val h))
                    · simp only [hax, ↓reduceIte]
                      rw [(hother a.val hax a.property).1]
                      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
                  · rw [hcon_snk O_c hlift_c a]
                    by_cases hax : a.val = x
                    · simp only [hax, ↓reduceIte, hsx, hsy, and_self, true_iff]
                      exact Subtype.ext hax
                    · simp only [hax, ↓reduceIte]
                      rw [(hother a.val hax a.property).2]
                      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
              have hnot_both : ¬ (O'.IsSink x ∧ ¬ O'.IsSink y ∧ ¬ O'.IsSource x ∧ ¬ O'.IsSource y) := by
                rintro ⟨hsx, hnsy_snk, hnsx, hnsy_src⟩
                apply hnot_del
                refine ⟨hacyc', fun z => ?_, fun z => ?_⟩
                · by_cases hzx : z = x
                  · subst hzx; simp [hnsx, hxu]
                  · by_cases hzy : z = y
                    · subst hzy; simp [hnsy_src, hyu]
                    · exact (hother z hzx hzy).1
                · by_cases hzx : z = x
                  · subst hzx; simp [hsx]
                  · by_cases hzy : z = y
                    · subst hzy; simp [hnsy_snk, hyv]
                    · exact (hother z hzx hzy).2
              simp only [hnot_del, hnot_xy, hyx_iff, hoc_iff, ↓reduceIte, zero_add]
              by_cases hsx : O'.IsSource x <;> by_cases hnsx : O'.IsSink x <;>
              by_cases hsy : O'.IsSource y <;> by_cases hnsy : O'.IsSink y <;>
              simp_all
            · have hxy_iff : (extendEdge hxy O').IsBipolar u v ↔ (¬ O'.IsSource x ∧ ¬ O'.IsSink y) := by
                unfold Orientation.IsBipolar
                constructor
                · rintro ⟨_, hsrc, hsnk⟩
                  refine ⟨fun hs => hxu ((hsrc x).mp ((hsrc_ext x).mpr ⟨hs, hxy_ne⟩)),
                    fun hs => hyv ((hsnk y).mp ((hsnk_ext y).mpr ⟨hs, hxy_ne.symm⟩))⟩
                · rintro ⟨hnsx, hnsy⟩
                  refine ⟨hxy_acyc, fun z => ?_, fun z => ?_⟩
                  · rw [hsrc_ext z]
                    by_cases hzx : z = x
                    · subst hzx; simp [hnsx, hxu]
                    · by_cases hzy : z = y
                      · subst hzy; simp [hyu]
                      · simp [(hother z hzx hzy).1, hzy]
                  · rw [hsnk_ext z]
                    by_cases hzx : z = x
                    · subst hzx; simp [hxv]
                    · by_cases hzy : z = y
                      · subst hzy; simp [hnsy, hyv]
                      · simp [(hother z hzx hzy).2, hzx]
              have hyx_iff : (extendEdgeRev hxy O').IsBipolar u v ↔ (¬ O'.IsSource y ∧ ¬ O'.IsSink x) := by
                unfold Orientation.IsBipolar
                constructor
                · rintro ⟨_, hsrc, hsnk⟩
                  refine ⟨fun hs => hyu ((hsrc y).mp ((hsrc_ext' y).mpr ⟨hs, hxy_ne.symm⟩)),
                    fun hs => hxv ((hsnk x).mp ((hsnk_ext' x).mpr ⟨hs, hxy_ne⟩))⟩
                · rintro ⟨hnsy, hnsx⟩
                  refine ⟨hyx_acyc, fun z => ?_, fun z => ?_⟩
                  · rw [hsrc_ext' z]
                    by_cases hzx : z = x
                    · subst hzx; simp [hxu]
                    · by_cases hzy : z = y
                      · subst hzy; simp [hnsy, hyu]
                      · simp [(hother z hzx hzy).1, hzx]
                  · rw [hsnk_ext' z]
                    by_cases hzx : z = x
                    · subst hzx; simp [hnsx, hxv]
                    · by_cases hzy : z = y
                      · subst hzy; simp [hyv]
                      · simp [(hother z hzx hzy).2, hzy]
              have hdel_iff : O'.IsBipolar u v ↔
                  (¬ O'.IsSource x ∧ ¬ O'.IsSink x ∧ ¬ O'.IsSource y ∧ ¬ O'.IsSink y) := by
                unfold Orientation.IsBipolar
                constructor
                · rintro ⟨_, hsrc, hsnk⟩
                  exact ⟨fun h => hxu ((hsrc x).mp h), fun h => hxv ((hsnk x).mp h),
                    fun h => hyu ((hsrc y).mp h), fun h => hyv ((hsnk y).mp h)⟩
                · rintro ⟨h1, h2, h3, h4⟩
                  refine ⟨hacyc', fun z => ?_, fun z => ?_⟩
                  · by_cases hzx : z = x
                    · subst hzx; simp [h1, hxu]
                    · by_cases hzy : z = y
                      · subst hzy; simp [h3, hyu]
                      · exact (hother z hzx hzy).1
                  · by_cases hzx : z = x
                    · subst hzx; simp [h2, hxv]
                    · by_cases hzy : z = y
                      · subst hzy; simp [h4, hyv]
                      · exact (hother z hzx hzy).2
              have hoc_iff : O_c.IsBipolar u' v' ↔
                  ((¬ O'.IsSource x ∨ ¬ O'.IsSource y) ∧ (¬ O'.IsSink x ∨ ¬ O'.IsSink y)) := by
                unfold Orientation.IsBipolar
                constructor
                · rintro ⟨_, hsrc, hsnk⟩
                  have hns : ¬ O_c.IsSource ⟨x, hxy_ne⟩ := fun h =>
                    hxu (congrArg Subtype.val ((hsrc ⟨x, hxy_ne⟩).mp h))
                  have hnt : ¬ O_c.IsSink ⟨x, hxy_ne⟩ := fun h =>
                    hxv (congrArg Subtype.val ((hsnk ⟨x, hxy_ne⟩).mp h))
                  rw [hcon_src O_c hlift_c ⟨x, hxy_ne⟩] at hns
                  rw [hcon_snk O_c hlift_c ⟨x, hxy_ne⟩] at hnt
                  simp only [↓reduceIte, not_and_or] at hns hnt
                  exact ⟨hns, hnt⟩
                · rintro ⟨h1, h2⟩
                  refine ⟨hacyc_c, fun a => ?_, fun a => ?_⟩
                  · rw [hcon_src O_c hlift_c a]
                    by_cases hax : a.val = x
                    · simp only [hax, ↓reduceIte]
                      exact ⟨fun ⟨hsx, hsy⟩ => absurd h1 (by simp [hsx, hsy]),
                        fun h => absurd (hax.symm.trans (congrArg Subtype.val h)) hxu⟩
                    · simp only [hax, ↓reduceIte]
                      rw [(hother a.val hax a.property).1]
                      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
                  · rw [hcon_snk O_c hlift_c a]
                    by_cases hax : a.val = x
                    · simp only [hax, ↓reduceIte]
                      exact ⟨fun ⟨hsx, hsy⟩ => absurd h2 (by simp [hsx, hsy]),
                        fun h => absurd (hax.symm.trans (congrArg Subtype.val h)) hxv⟩
                    · simp only [hax, ↓reduceIte]
                      rw [(hother a.val hax a.property).2]
                      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
              simp only [hxy_iff, hyx_iff, hdel_iff, hoc_iff]
              by_cases hsx : O'.IsSource x <;> by_cases hnsx : O'.IsSink x <;>
              by_cases hsy : O'.IsSource y <;> by_cases hnsy : O'.IsSink y <;>
              simp_all
    · rw [not_forall] at hother
      obtain ⟨z, hfail⟩ := hother
      rw [Classical.not_imp] at hfail
      obtain ⟨hzx, hfail⟩ := hfail
      rw [Classical.not_imp] at hfail
      obtain ⟨hzy, hfail⟩ := hfail
      have h1 : ¬ (extendEdge hxy O').IsBipolar u v := fun hb =>
        hfail ⟨by rw [← hb.2.1 z, hsrc_ext z]; simp [hzy],
          by rw [← hb.2.2 z, hsnk_ext z]; simp [hzx]⟩
      have h2 : ¬ (extendEdgeRev hxy O').IsBipolar u v := fun hb =>
        hfail ⟨by rw [← hb.2.1 z, hsrc_ext' z]; simp [hzx],
          by rw [← hb.2.2 z, hsnk_ext' z]; simp [hzy]⟩
      have h3 : ¬ O'.IsBipolar u v := fun hb => hfail ⟨hb.2.1 z, hb.2.2 z⟩
      have h4 : ¬ ∃ O_c : Orientation (contractEdge G x y),
          O_c.IsBipolar u' v' ∧ liftContract hxy_ne O_c = O' := by
        rintro ⟨O_c, hb, heq⟩
        apply hfail
        have hsrc_z := hcon_src O_c heq ⟨z, hzy⟩
        have hsnk_z := hcon_snk O_c heq ⟨z, hzy⟩
        simp only [hzx, ↓reduceIte] at hsrc_z hsnk_z
        rw [← hsrc_z, hb.2.1 ⟨z, hzy⟩]
        rw [← hsnk_z, hb.2.2 ⟨z, hzy⟩]
        exact ⟨⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩,
               ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩⟩
      simp [h1, h2, h3, h4]
  · have h1 : ¬ (extendEdge hxy O').IsBipolar u v := fun hb =>
      hacyc' ((extendEdge_isAcyclic_iff hxy O').mp hb.1).1
    have h2 : ¬ (extendEdgeRev hxy O').IsBipolar u v := fun hb =>
      hacyc' ((extendEdgeRev_isAcyclic_iff hxy O').mp hb.1).1
    have h3 : ¬ O'.IsBipolar u v := fun hb => hacyc' hb.1
    have h4 : ¬ ∃ O_c : Orientation (contractEdge G x y),
        O_c.IsBipolar u' v' ∧ liftContract hxy_ne O_c = O' := by
      rintro ⟨O_c, hb, heq⟩
      exact hacyc' ((liftContract_isAcyclic_iff hxy_ne O').mp ⟨O_c, hb.1, heq⟩).1
    simp [h1, h2, h3, h4]

/-! ## Section 4: Bipolar Orientation Formula and Step-4 Dominance Lemma -/

private theorem bipolarCount_two_vertices_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 2)
    {u v : V} (hadj : G.Adj u v) :
    bipolarCount G u v = 1 := by
  classical
  have hpair : ∀ w : V, w = u ∨ w = v := by
    intro w
    by_contra h
    push Not at h
    have h3 : ({u, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.symm]
      simp [h.1.symm, hadj.ne]
    have hle : ({u, v, w} : Finset V).card ≤ Fintype.card V := by
      simpa using Finset.card_le_univ ({u, v, w} : Finset V)
    omega
  unfold bipolarCount
  rw [Fintype.card_eq_one_iff]
  let O0 : Orientation G :=
    { dir := fun a b => decide (a = u ∧ b = v)
      adj_of_dir := fun a b h => by
        obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
        exact hadj
      antisymm_of_adj := fun a b hab => by
        rcases hpair a with ha | ha <;> rcases hpair b with hb | hb
        · rw [ha, hb] at hab; exact absurd hab (G.loopless.irrefl u)
        · simp [ha, hb, hadj.ne]
        · simp [ha, hb, hadj.ne.symm]
        · rw [ha, hb] at hab; exact absurd hab (G.loopless.irrefl v) }
  have hbip0 : O0.IsBipolar u v := by
    refine ⟨fun x hx => ?_, fun x => ?_, fun x => ?_⟩
    · cases hx with
      | single h =>
        obtain ⟨h1, h2⟩ := of_decide_eq_true h
        exact hadj.ne (h1.symm.trans h2)
      | @tail b _ h1 h2 =>
        obtain ⟨hbu, hxv⟩ := of_decide_eq_true h2
        cases h1 with
        | single h3 =>
          obtain ⟨_, h3b⟩ := of_decide_eq_true h3
          exact hadj.ne (hbu.symm.trans h3b)
        | tail _ h3 =>
          obtain ⟨_, h3b⟩ := of_decide_eq_true h3
          exact hadj.ne (hbu.symm.trans h3b)
    · rcases hpair x with hx | hx
      · simp [hx, Orientation.IsSource, O0, hadj.ne]
      · simp only [hx, hadj.ne.symm, iff_false]
        exact O0.not_isSource_of_dir (by simp [O0] : O0.dir u v = true)
    · rcases hpair x with hx | hx
      · simp only [hx, hadj.ne, iff_false]
        exact O0.not_isSink_of_dir (by simp [O0] : O0.dir u v = true)
      · simp [hx, Orientation.IsSink, O0, hadj.ne.symm]
  refine ⟨⟨O0, hbip0⟩, fun ⟨O, hO⟩ => ?_⟩
  apply Subtype.ext
  ext a b
  have huv_dir : O.dir u v = true := by
    rcases O.dir_or_dir_of_adj hadj with h1 | h2
    · exact h1
    · exfalso
      exact O.not_isSource_of_dir h2 ((hO.2.1 u).mpr rfl)
  rcases hpair a with ha | ha <;> rcases hpair b with hb | hb
  · simp [ha, hb, O0, hadj.ne, O.dir_self]
  · simp [ha, hb, O0, huv_dir]
  · simp [ha, hb, O0, hadj.ne.symm, O.dir_symm_eq_false huv_dir]
  · simp [ha, hb, O0, hadj.ne.symm, O.dir_self]

private theorem bipolarCount_leaf_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hconn : G.Connected)
    (hcard3 : 3 ≤ Fintype.card V) {u v w z : V}
    (huv : G.Adj u v) (hwz : G.Adj w z) (huniq : ∀ x : V, G.Adj w x → x = z) :
    bipolarCount G u v = 0 := by
  classical
  unfold bipolarCount
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨O, hacyc, hsrc, hsnk⟩ => ?_⟩
  by_cases hwu : w = u
  · subst hwu
    have hvz : v = z := huniq v huv
    subst hvz
    let rest : Finset V := Finset.univ.filter (fun x => x ≠ w ∧ x ≠ v)
    have hrest_ne : rest.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub : (Finset.univ : Finset V) ⊆ {w, v} := by
        intro x _
        by_contra hnot
        have hx : x ∈ rest := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp_all⟩
        rw [hemp] at hx; exact Finset.notMem_empty x hx
      have hle := Finset.card_le_card hsub
      have hpair : ({w, v} : Finset V).card ≤ 2 := Finset.card_le_two
      simp at hle
      omega
    obtain ⟨s, hs_mem, hs_src⟩ := Orientation.exists_source_in_finset O hacyc rest hrest_ne
    simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at hs_mem
    have hs_global : O.IsSource s := by
      intro x
      by_cases hxw : x = w
      · subst hxw
        apply O.dir_eq_false_of_not_adj
        intro hadj; exact hs_mem.2 (huniq s hadj)
      · by_cases hxv : x = v
        · subst x
          exact ((hsnk v).mpr rfl) s
        · exact hs_src x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxw, hxv⟩)
    exact hs_mem.1 ((hsrc s).mp hs_global)
  · by_cases hwv : w = v
    · subst hwv
      have huz : u = z := huniq u huv.symm
      subst huz
      let rest : Finset V := Finset.univ.filter (fun x => x ≠ u ∧ x ≠ w)
      have hrest_ne : rest.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsub : (Finset.univ : Finset V) ⊆ {u, w} := by
          intro x _
          by_contra hnot
          have hx : x ∈ rest := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp_all⟩
          rw [hemp] at hx; exact Finset.notMem_empty x hx
        have hle := Finset.card_le_card hsub
        have hpair : ({u, w} : Finset V).card ≤ 2 := Finset.card_le_two
        simp at hle
        omega
      obtain ⟨t, ht_mem, ht_snk⟩ := Orientation.exists_sink_in_finset O hacyc rest hrest_ne
      simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at ht_mem
      have ht_global : O.IsSink t := by
        intro x
        by_cases hxw : x = w
        · subst hxw
          apply O.dir_eq_false_of_not_adj
          intro hadj; exact ht_mem.1 (huniq t hadj.symm)
        · by_cases hxu : x = u
          · subst x
            exact ((hsrc u).mpr rfl) t
          · exact ht_snk x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu, hxw⟩)
      exact ht_mem.2 ((hsnk t).mp ht_global)
    · rcases O.dir_or_dir_of_adj hwz with h1 | h2
      · have hw_src : O.IsSource w := by
          intro x
          by_cases hxz : x = z
          · subst hxz; exact O.dir_symm_eq_false h1
          · exact O.dir_eq_false_of_not_adj (fun hadj => hxz (huniq x hadj.symm))
        exact hwu ((hsrc w).mp hw_src)
      · have hw_snk : O.IsSink w := by
          intro x
          by_cases hxz : x = z
          · subst hxz; exact O.dir_symm_eq_false h2
          · exact O.dir_eq_false_of_not_adj (fun hadj => hxz (huniq x hadj))
        exact hwv ((hsnk w).mp hw_snk)

private theorem bipolarCount_disconnected_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P]
    {u v : V} (hu : P u) (hcut : ∀ a b : V, P a → ¬ P b → ¬ G.Adj a b)
    (hne2 : ∃ w : V, ¬ P w) :
    bipolarCount G u v = 0 := by
  classical
  unfold bipolarCount
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨O, hacyc, hsrc, _⟩ => ?_⟩
  let S2 : Finset V := Finset.univ.filter (fun w => ¬ P w)
  obtain ⟨w0, hw0⟩ := hne2
  have hS2ne : S2.Nonempty := ⟨w0, Finset.mem_filter.mpr ⟨Finset.mem_univ w0, hw0⟩⟩
  obtain ⟨s, hs_mem, hs_src⟩ := Orientation.exists_source_in_finset O hacyc S2 hS2ne
  have hs_notP : ¬ P s := (Finset.mem_filter.mp hs_mem).2
  have hs_global : O.IsSource s := by
    intro x
    by_cases hx : P x
    · exact O.dir_eq_false_of_not_adj (hcut x s hx hs_notP)
    · exact hs_src x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  have hsu : s = u := (hsrc s).mp hs_global
  exact hs_notP (hsu ▸ hu)

private theorem contractEdge_connected {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {x y : V} (hadj : G.Adj x y) :
    (contractEdge G x y).Connected := by
  have hxy : x ≠ y := hadj.ne
  have hstep : ∀ a b : V, G.Adj a b →
      (contractEdge G x y).Reachable (contractMap x y hxy a) (contractMap x y hxy b) := by
    intro a b hab
    dsimp only [contractMap]
    split_ifs with hay hby hby
    · exact SimpleGraph.Reachable.refl _
    · by_cases hbx : b = x
      · subst hbx; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable
          ⟨fun h => hbx (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hay ▸ hab⟩)⟩
    · by_cases hax : a = x
      · subst hax; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable
          ⟨fun h => hax (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hby ▸ hab⟩)⟩
    · exact SimpleGraph.Adj.reachable
        ⟨fun h => hab.ne (congrArg Subtype.val h), Or.inl hab⟩
  have hwalk : ∀ a b : V, G.Reachable a b →
      (contractEdge G x y).Reachable (contractMap x y hxy a) (contractMap x y hxy b) := by
    intro a b h
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p q r hpq _ ih => exact (hstep p q hpq).trans ih
  have : Nonempty { v : V // v ≠ y } := ⟨⟨x, hxy⟩⟩
  refine ⟨fun a b => ?_⟩
  have h1 := hwalk a.val b.val (hconn a.val b.val)
  simpa [contractMap, a.property, b.property] using h1

private theorem edgeFinset_card_deleteEdge_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hadj : G.Adj x y) :
    (deleteEdge G x y).edgeFinset.card < G.edgeFinset.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s(x, y), G.mem_edgeFinset.mpr hadj, ?_⟩
    intro hmem
    exact ((deleteEdge G x y).mem_edgeFinset.mp hmem).2 rfl
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      exact G.mem_edgeFinset.mpr ((deleteEdge G x y).mem_edgeFinset.mp he).1

private theorem edgeFinset_card_contractEdge_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hadj : G.Adj x y) :
    (contractEdge G x y).edgeFinset.card < G.edgeFinset.card := by
  classical
  have hxy : x ≠ y := hadj.ne
  let liftE : Sym2 { v : V // v ≠ y } → Sym2 V :=
    Sym2.lift ⟨fun a b =>
      if G.Adj a.val b.val then s(a.val, b.val)
      else if a.val = x then s(y, b.val)
      else if b.val = x then s(a.val, y)
      else s(a.val, b.val),
      fun a b => by
        by_cases h1 : G.Adj a.val b.val
        · have h1' : G.Adj b.val a.val := h1.symm
          simp only [h1, h1', ↓reduceIte, Sym2.eq_swap]
        · have h1' : ¬ G.Adj b.val a.val := fun h => h1 h.symm
          simp only [h1, h1', ↓reduceIte]
          by_cases hax : a.val = x <;> by_cases hbx : b.val = x
          · simp only [hax, hbx, ↓reduceIte]
          · simp only [hax, hbx, ↓reduceIte, Sym2.eq_swap]
          · simp only [hax, hbx, ↓reduceIte, Sym2.eq_swap]
          · simp only [hax, hbx, ↓reduceIte, Sym2.eq_swap]⟩
  have hmap : ∀ e ∈ (contractEdge G x y).edgeFinset, liftE e ∈ G.edgeFinset.erase s(x, y) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj' : (contractEdge G x y).Adj a b := (contractEdge G x y).mem_edgeFinset.mp he
      rw [Finset.mem_erase, G.mem_edgeFinset]
      dsimp only [liftE]
      simp only [Sym2.lift_mk]
      split_ifs with h1 h2 h3
      · refine ⟨fun h => ?_, h1⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact b.property hb
        · exact a.property ha
      · have hyb : G.Adj y b.val := by
          rcases hadj'.2 with h' | ⟨_, h'⟩ | ⟨hb, _⟩
          · exact absurd h' h1
          · exact h'
          · exact absurd (Subtype.ext (h2.trans hb.symm)) hadj'.1
        refine ⟨fun h => ?_, hyb⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨hyx, _⟩ | ⟨_, hbx⟩
        · exact hxy hyx.symm
        · exact hadj'.1 (Subtype.ext (h2.trans hbx.symm))
      · have hay : G.Adj a.val y := by
          rcases hadj'.2 with h' | ⟨ha, _⟩ | ⟨_, h'⟩
          · exact absurd h' h1
          · exact absurd ha h2
          · exact h'
        refine ⟨fun h => ?_, hay⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨hax, _⟩ | ⟨_, hyx⟩
        · exact h2 hax
        · exact hxy hyx.symm
      · exfalso
        rcases hadj'.2 with h' | ⟨ha, _⟩ | ⟨hb, _⟩
        · exact h1 h'
        · exact h2 ha
        · exact h3 hb
  have hinj : Set.InjOn liftE ((contractEdge G x y).edgeFinset : Set (Sym2 { v : V // v ≠ y })) := by
    intro e₁ he₁ e₂ he₂ heq
    have hrec : ∀ e ∈ (contractEdge G x y).edgeFinset,
        Sym2.map (contractMap x y hxy) (liftE e) = e := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj' : (contractEdge G x y).Adj a b := (contractEdge G x y).mem_edgeFinset.mp he
        dsimp only [liftE]
        simp only [Sym2.lift_mk]
        split_ifs with h1 h2 h3
        · simp [contractMap, a.property, b.property]
        · have ha : (⟨x, hxy⟩ : { v : V // v ≠ y }) = a := Subtype.ext h2.symm
          simp [contractMap, b.property, ha]
        · have hb : (⟨x, hxy⟩ : { v : V // v ≠ y }) = b := Subtype.ext h3.symm
          simp [contractMap, a.property, hb]
        · exfalso
          rcases hadj'.2 with h' | ⟨ha, _⟩ | ⟨hb, _⟩
          · exact h1 h'
          · exact h2 ha
          · exact h3 hb
    rw [← hrec e₁ he₁, ← hrec e₂ he₂, heq]
  have hle : (contractEdge G x y).edgeFinset.card ≤ (G.edgeFinset.erase s(x, y)).card :=
    Finset.card_le_card_of_injOn liftE (fun e he => hmap e he) hinj
  have her : (G.edgeFinset.erase s(x, y)).card + 1 = G.edgeFinset.card :=
    Finset.card_erase_add_one (G.mem_edgeFinset.mpr hadj)
  omega

/-- **Bipolar orientation formula (credited to Greene and Zaslavsky via Yang 2026, `arXiv:2608.11487v2`, Theorem 3.26), proved unconditionally from scratch:**
for every finite connected simple graph `G` with `2 ≤ |V|` and every adjacent edge `G.Adj u v`,
the number of acyclic orientations of `G` with unique source `u` and unique sink `v` equals
Crapo's beta invariant `(-1)^|V| χ'_G(1)` (and is therefore independent of the edge `uv`). -/
theorem greene_zaslavsky_unique_source_sink :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      G.Connected → 2 ≤ Fintype.card V →
      ∀ {u v : V}, G.Adj u v →
        (bipolarCount G u v : ℤ) = betaInv G := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V _ _ G _ hm hconn hcard2 u v huv
    by_cases hcard_eq2 : Fintype.card V = 2
    · rw [bipolarCount_two_vertices_adj G hcard_eq2 huv,
        betaInv_two_vertices_adj G hcard_eq2 huv]
      rfl
    · have hcard3 : 3 ≤ Fintype.card V := by omega
      by_cases hleaf : ∃ w : V, (G.neighborFinset w).card ≤ 1
      · obtain ⟨w, hw_deg⟩ := hleaf
        have hw_pos : 0 < (G.neighborFinset w).card := by
          obtain ⟨w', hw'ne⟩ : ∃ w' : V, w' ≠ w := by
            by_contra h
            push Not at h
            have h1 : Fintype.card V ≤ 1 := by
              have hsub : (Finset.univ : Finset V) ⊆ {w} := fun x _ => by simp [h x]
              exact (Finset.card_le_card hsub).trans (by simp)
            omega
          obtain ⟨walk⟩ := hconn w w'
          cases walk with
          | nil => exact absurd rfl hw'ne
          | @cons _ z _ hwz _ =>
            exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset w z).mpr hwz⟩
        have hw_eq1 : (G.neighborFinset w).card = 1 := by omega
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hw_eq1
        have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (by rw [hz_eq]; simp)
        have huniq : ∀ x : V, G.Adj w x → x = z := fun x hwx => by
          have hx : x ∈ G.neighborFinset w := (G.mem_neighborFinset w x).mpr hwx
          rw [hz_eq, Finset.mem_singleton] at hx
          exact hx
        have hedge : ∃ a b : { x : V // x ≠ w }, (deleteVertex G w).Adj a b := by
          obtain ⟨x, hxw, hxz⟩ : ∃ x : V, x ≠ w ∧ x ≠ z := by
            by_contra h
            push Not at h
            have hsub : (Finset.univ : Finset V) ⊆ {w, z} := fun x _ => by
              by_cases h1 : x = w
              · simp [h1]
              · simp [h x h1]
            have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
            simp at hle; omega
          obtain ⟨walk⟩ := hconn x z
          have hex_adj : ∃ y : V, y ≠ w ∧ G.Adj x y := by
            cases walk with
            | nil => exact absurd rfl hxz
            | @cons _ y _ hxy _ =>
              by_cases hyw : y = w
              · subst hyw
                exact absurd (huniq x hxy.symm) hxz
              · exact ⟨y, hyw, hxy⟩
          obtain ⟨y, hyw, hxy⟩ := hex_adj
          exact ⟨⟨x, hxw⟩, ⟨y, hyw⟩, hxy⟩
        rw [bipolarCount_leaf_eq_zero G hconn hcard3 huv hwz huniq,
          betaInv_leaf_eq_zero G hwz huniq hedge]
        rfl
      · push Not at hleaf
        obtain ⟨x, y, hxy, hne_edge⟩ : ∃ x y : V, G.Adj x y ∧ s(x, y) ≠ s(u, v) := by
          have hge : 2 ≤ (G.neighborFinset u).card := hleaf u
          have hex : ∃ y ∈ G.neighborFinset u, y ≠ v := by
            by_contra h
            push Not at h
            have hsub : G.neighborFinset u ⊆ {v} := fun y hy => by simp [h y hy]
            have hle := Finset.card_le_card hsub
            simp only [Finset.card_singleton] at hle; omega
          obtain ⟨y, hy, hyv⟩ := hex
          have huy : G.Adj u y := (G.mem_neighborFinset u y).mp hy
          refine ⟨u, y, huy, fun heq => ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨huv', _⟩
          · exact hyv rfl
          · exact huv.ne huv'
        obtain ⟨x', y', hx'y', hy'u, hy'v⟩ :
            ∃ x' y' : V, G.Adj x' y' ∧ y' ≠ u ∧ y' ≠ v := by
          by_cases hyu : y ≠ u
          · by_cases hyv : y ≠ v
            · exact ⟨x, y, hxy, hyu, hyv⟩
            · push Not at hyv; subst hyv
              have hxu : x ≠ u := fun h => hne_edge (by rw [h])
              have hxv : x ≠ y := hxy.ne
              exact ⟨y, x, hxy.symm, hxu, hxv⟩
          · push Not at hyu; subst hyu
            have hxv : x ≠ v := fun h => hne_edge (by rw [h, Sym2.eq_swap])
            have hxu : x ≠ y := hxy.ne
            exact ⟨y, x, hxy.symm, hxu, hxv⟩
        have hx'_deg : ∃ z : V, (deleteEdge G x' y').Adj x' z := by
          have hge : 2 ≤ (G.neighborFinset x').card := hleaf x'
          have hex : ∃ z ∈ G.neighborFinset x', z ≠ y' := by
            by_contra h; push Not at h
            have hle := Finset.card_le_card (show G.neighborFinset x' ⊆ {y'} from fun z hz => by simp [h z hz])
            simp only [Finset.card_singleton] at hle; omega
          obtain ⟨z, hz, hzy⟩ := hex
          have hxz : G.Adj x' z := (G.mem_neighborFinset x' z).mp hz
          refine ⟨z, hxz, fun heq => ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨hx'y'', _⟩
          · exact hzy rfl
          · exact hx'y'.ne hx'y''
        have hy'_deg : ∃ z : V, (deleteEdge G x' y').Adj y' z := by
          have hge : 2 ≤ (G.neighborFinset y').card := hleaf y'
          have hex : ∃ z ∈ G.neighborFinset y', z ≠ x' := by
            by_contra h; push Not at h
            have hle := Finset.card_le_card (show G.neighborFinset y' ⊆ {x'} from fun z hz => by simp [h z hz])
            simp only [Finset.card_singleton] at hle; omega
          obtain ⟨z, hz, hzx⟩ := hex
          have hyz : G.Adj y' z := (G.mem_neighborFinset y' z).mp hz
          refine ⟨z, hyz, fun heq => ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hy'x', _⟩ | ⟨_, rfl⟩
          · exact hx'y'.ne hy'x'.symm
          · exact hzx rfl
        have hdel_cnt := bipolarCount_del_contr G huv hx'y' hy'u hy'v hx'_deg hy'_deg
        have hbeta_cnt := betaInv_del_contr G hx'y'
        have hcon_lt : (contractEdge G x' y').edgeFinset.card < m := by
          rw [← hm]; exact edgeFinset_card_contractEdge_lt G hx'y'
        have hdel_lt : (deleteEdge G x' y').edgeFinset.card < m := by
          rw [← hm]; exact edgeFinset_card_deleteEdge_lt G hx'y'
        have hcon_card : 2 ≤ Fintype.card { w : V // w ≠ y' } := by
          have h1 : Fintype.card { w : V // w ≠ y' } =
              Fintype.card V - Fintype.card { w : V // w = y' } :=
            Fintype.card_subtype_compl (fun w : V => w = y')
          have h2 : Fintype.card { w : V // w = y' } = 1 := Fintype.card_unique
          omega
        have hcon_adj : (contractEdge G x' y').Adj ⟨u, hy'u.symm⟩ ⟨v, hy'v.symm⟩ :=
          ⟨fun h => huv.ne (congrArg Subtype.val h), Or.inl huv⟩
        have hcon_eq : (bipolarCount (contractEdge G x' y') ⟨u, hy'u.symm⟩ ⟨v, hy'v.symm⟩ : ℤ) =
            betaInv (contractEdge G x' y') :=
          ih _ hcon_lt (contractEdge G x' y') rfl (contractEdge_connected hconn hx'y')
            hcon_card hcon_adj
        have hdel_uv : (deleteEdge G x' y').Adj u v := ⟨huv, fun heq => by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, hvy⟩ | ⟨huy, _⟩
          · exact hy'v hvy.symm
          · exact hy'u huy.symm⟩
        have hdel_eq : (bipolarCount (deleteEdge G x' y') u v : ℤ) =
            betaInv (deleteEdge G x' y') := by
          classical
          by_cases hdel_conn : (deleteEdge G x' y').Connected
          · exact ih _ hdel_lt (deleteEdge G x' y') rfl hdel_conn hcard2 hdel_uv
          · let P : V → Prop := fun w => (deleteEdge G x' y').Reachable u w
            have hcut : ∀ a b : V, P a → ¬ P b → ¬ (deleteEdge G x' y').Adj a b :=
              fun a b ha hnb hab => hnb (ha.trans (SimpleGraph.Adj.reachable hab))
            have hne2 : ∃ w : V, ¬ P w := by
              by_contra hall
              push Not at hall
              apply hdel_conn
              have : Nonempty V := ⟨u⟩
              exact ⟨fun a b => (hall a).symm.trans (hall b)⟩
            obtain ⟨w0, hw0⟩ := hne2
            have he1 : ∃ a b : V, P a ∧ P b ∧ (deleteEdge G x' y').Adj a b :=
              ⟨u, v, SimpleGraph.Reachable.refl u, SimpleGraph.Adj.reachable hdel_uv, hdel_uv⟩
            have he2 : ∃ a b : V, ¬ P a ∧ ¬ P b ∧ (deleteEdge G x' y').Adj a b := by
              have hw0_deg : ∃ z : V, (deleteEdge G x' y').Adj w0 z := by
                by_cases hwx : w0 = x'
                · subst hwx; exact hx'_deg
                · by_cases hwy : w0 = y'
                  · subst hwy; exact hy'_deg
                  · have hpos : 0 < (G.neighborFinset w0).card := by
                      have := hleaf w0; omega
                    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
                    refine ⟨z, (G.mem_neighborFinset w0 z).mp hz, fun heq => ?_⟩
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact hwx rfl
                    · exact hwy rfl
              obtain ⟨z, hwz⟩ := hw0_deg
              have hz_notP : ¬ P z := fun hz => hw0 (hz.trans (SimpleGraph.Adj.reachable hwz.symm))
              exact ⟨w0, z, hw0, hz_notP, hwz⟩
            rw [bipolarCount_disconnected_eq_zero (deleteEdge G x' y') P
                (SimpleGraph.Reachable.refl u) hcut ⟨w0, hw0⟩,
              betaInv_disconnected_of_two_edges (deleteEdge G x' y') P hcut he1 he2]
            rfl
        rw [hdel_cnt, Nat.cast_add, hdel_eq, hcon_eq, hbeta_cnt]

private def castOrient {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    (O : Orientation G₁) : Orientation G₂ where
  dir := O.dir
  adj_of_dir := fun u v hd => h ▸ O.adj_of_dir u v hd
  antisymm_of_adj := fun u v hadj => O.antisymm_of_adj u v (h.symm ▸ hadj)

private theorem castOrient_isBipolar_iff {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    (O : Orientation G₁) (u v : V) :
    (castOrient h O).IsBipolar u v ↔ O.IsBipolar u v := by
  subst h; rfl

/-- **Step 4 General Graph Lemma (`unique_source_sink_nonadj_dom`):**
If `G` is a connected finite simple graph, `d ≠ t` are non-adjacent, `d` has at least one neighbor, and every neighbor
of `d` is also a neighbor of `t`, then
`U(G; d, t) = b(G) + b(G - d)`. -/
theorem unique_source_sink_nonadj_dom {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {d t : V} (hdt : d ≠ t) (hnot : ¬ G.Adj d t)
    (hd_nbr : ∃ w : V, G.Adj d w)
    (hdom : ∀ w : V, G.Adj d w → G.Adj t w) :
    (bipolarCount G d t : ℤ) = betaInv G + betaInv (deleteVertex G d) := by
  classical
  have hadj_add : (addEdge G d t).Adj d t := Or.inr ⟨hdt, rfl⟩
  have hdel_eq : deleteEdge (addEdge G d t) d t = G := deleteEdge_addEdge_of_not_adj hnot
  have hbip_eq : bipolarCount G d t = bipolarCount (addEdge G d t) d t := by
    unfold bipolarCount
    have hto : ∀ O : Orientation G, O.IsBipolar d t →
        (extendEdge hadj_add (castOrient hdel_eq.symm O)).IsBipolar d t := by
      intro O hO
      let O' : Orientation (deleteEdge (addEdge G d t) d t) := castOrient hdel_eq.symm O
      have hO' : O'.IsBipolar d t := (castOrient_isBipolar_iff hdel_eq.symm O d t).mpr hO
      have hnot_td : ¬ O'.Reachable t d := by
        intro htd
        obtain ⟨w, hw⟩ := reachable_exists_out O' htd
        exact O'.not_isSink_of_dir hw ((hO'.2.2 t).mpr rfl)
      have hacyc : (extendEdge hadj_add O').IsAcyclic :=
        (extendEdge_isAcyclic_iff hadj_add O').mpr ⟨hO'.1, hnot_td⟩
      refine ⟨hacyc, fun z => ?_, fun z => ?_⟩
      · constructor
        · intro hs
          have hzt : z ≠ t := fun h => by
            subst h
            have h1 := hs d
            simp [extendEdge] at h1
          have hs' : O'.IsSource z := fun w => by
            have h1 := hs w
            dsimp only [extendEdge] at h1
            split_ifs at h1 with h1' h2'
            · exact O'.dir_eq_false_of_not_adj (fun h => h.2 (by rw [h2'.1, h2'.2, Sym2.eq_swap]))
            · exact h1
          exact (hO'.2.1 z).mp hs'
        · intro hzd w
          subst z
          dsimp only [extendEdge]
          split_ifs with h1 h2
          · exact absurd h1.2 hdt
          · rfl
          · exact (hO'.2.1 d).mpr rfl w
      · constructor
        · intro hs
          have hzd : z ≠ d := fun h => by
            subst h
            have h1 := hs t
            simp [extendEdge] at h1
          have hs' : O'.IsSink z := fun w => by
            have h1 := hs w
            dsimp only [extendEdge] at h1
            split_ifs at h1 with h1' h2'
            · exact O'.dir_eq_false_of_not_adj (fun h => h.2 (by rw [h2'.1, h2'.2, Sym2.eq_swap]))
            · exact h1
          exact (hO'.2.2 z).mp hs'
        · intro hzt w
          subst z
          dsimp only [extendEdge]
          split_ifs with h1 h2
          · exact absurd h1.1 hdt.symm
          · rfl
          · exact (hO'.2.2 t).mpr rfl w
    have hinv : ∀ O : Orientation (addEdge G d t), O.IsBipolar d t →
        (castOrient hdel_eq (restrictEdge d t O)).IsBipolar d t := by
      intro O hO
      rw [castOrient_isBipolar_iff]
      have hacyc : (restrictEdge d t O).IsAcyclic := fun x hx =>
        hO.1 x (Relation.TransGen.mono (fun a b h => by
          dsimp only [restrictEdge] at h
          split_ifs at h with heq
          exact h) x x hx)
      obtain ⟨w, hdw⟩ := hd_nbr
      have htw : G.Adj t w := hdom w hdw
      have hdw_dir : O.dir d w = true := by
        rcases O.dir_or_dir_of_adj (Or.inl hdw) with h1 | h2
        · exact h1
        · exact absurd h2 (by simp [(hO.2.1 d).mpr rfl w])
      have hwt_dir : O.dir w t = true := by
        rcases O.dir_or_dir_of_adj (Or.inl htw.symm) with h1 | h2
        · exact h1
        · exact absurd h2 (by simp [(hO.2.2 t).mpr rfl w])
      have hdw_ne : s(d, w) ≠ s(d, t) := fun h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, hwt⟩ | ⟨hdt', _⟩
        · exact hnot (hwt ▸ hdw)
        · exact hdt hdt'
      have hwt_ne : s(w, t) ≠ s(d, t) := fun h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨hwd, _⟩ | ⟨_, htd⟩
        · exact hnot (hwd ▸ htw.symm)
        · exact hdt htd.symm
      refine ⟨hacyc, fun z => ?_, fun z => ?_⟩
      · constructor
        · intro hs
          by_cases hzt : z = t
          · subst z
            have h1 := hs w
            simp only [restrictEdge, hwt_ne, ↓reduceIte, hwt_dir] at h1
            exact absurd h1 (by decide)
          · have hsO : O.IsSource z := fun a => by
              by_cases heq : s(a, z) = s(d, t)
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, hzt'⟩ | ⟨hat, hzd⟩
                · exact absurd hzt' hzt
                · rw [hat, hzd]; exact ((hO.2.1 d).mpr rfl) t
              · have h1 := hs a
                simp only [restrictEdge, heq, ↓reduceIte] at h1
                exact h1
            exact (hO.2.1 z).mp hsO
        · intro hzd a
          subst z
          dsimp only [restrictEdge]
          split_ifs
          · rfl
          · exact ((hO.2.1 d).mpr rfl) a
      · constructor
        · intro hs
          by_cases hzd : z = d
          · subst z
            have h1 := hs w
            simp only [restrictEdge, hdw_ne, ↓reduceIte, hdw_dir] at h1
            exact absurd h1 (by decide)
          · have hsO : O.IsSink z := fun a => by
              by_cases heq : s(z, a) = s(d, t)
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hzd', _⟩ | ⟨hzt, had⟩
                · exact absurd hzd' hzd
                · rw [hzt, had]; exact ((hO.2.2 t).mpr rfl) d
              · have h1 := hs a
                simp only [restrictEdge, heq, ↓reduceIte] at h1
                exact h1
            exact (hO.2.2 z).mp hsO
        · intro hzt a
          subst z
          dsimp only [restrictEdge]
          split_ifs
          · rfl
          · exact ((hO.2.2 t).mpr rfl) a
    refine Fintype.card_congr
      { toFun := fun ⟨O, hO⟩ => ⟨extendEdge hadj_add (castOrient hdel_eq.symm O), hto O hO⟩
        invFun := fun ⟨O, hO⟩ => ⟨castOrient hdel_eq (restrictEdge d t O), hinv O hO⟩
        left_inv := fun ⟨O, _⟩ => by
          apply Subtype.ext
          ext a b
          have h := restrictEdge_extendEdge hadj_add (castOrient hdel_eq.symm O)
          change (restrictEdge d t (extendEdge hadj_add (castOrient hdel_eq.symm O))).dir a b = O.dir a b
          rw [h]; rfl
        right_inv := fun ⟨O, hO⟩ => by
          apply Subtype.ext
          have hdt_dir : O.dir d t = true := by
            rcases O.dir_or_dir_of_adj hadj_add with h1 | h2
            · exact h1
            · exact absurd h2 (by simp [(hO.2.1 d).mpr rfl t])
          ext a b
          dsimp only [extendEdge, castOrient, restrictEdge]
          split_ifs with h1 h2 h3
          · rw [h1.1, h1.2, hdt_dir]
          · rw [h2.1, h2.2, O.dir_symm_eq_false hdt_dir]
          · exfalso; rw [Sym2.eq_iff] at h3
            rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1 ⟨rfl, rfl⟩
            · exact h2 ⟨rfl, rfl⟩
          · rfl }
  rw [hbip_eq]
  have hconn_add : (addEdge G d t).Connected := by
    have : Nonempty V := ⟨d⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hconn a b
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p q r hpq _ ih =>
      exact (SimpleGraph.Adj.reachable (Or.inl hpq)).trans ih
  have hcard2 : 2 ≤ Fintype.card V := by
    have h2 : ({d, t} : Finset V).card = 2 := Finset.card_pair hdt
    have hle : ({d, t} : Finset V).card ≤ Fintype.card V := by
      simpa using Finset.card_le_univ ({d, t} : Finset V)
    omega
  rw [greene_zaslavsky_unique_source_sink _ (addEdge G d t) rfl hconn_add hcard2 hadj_add]
  have hdel_td : deleteEdge (addEdge G d t) t d = G := by
    have hsw : deleteEdge (addEdge G d t) t d = deleteEdge (addEdge G d t) d t := by
      ext a b; simp [deleteEdge, Sym2.eq_swap]
    rw [hsw, hdel_eq]
  have hcon_eq : contractEdge (addEdge G d t) t d = deleteVertex G d :=
    contractEdge_addEdge_of_dom hdom
  rw [betaInv_del_contr (addEdge G d t) hadj_add.symm]
  have hb1 : betaInv (deleteEdge (addEdge G d t) t d) = betaInv G :=
    betaInv_congr { toEquiv := Equiv.refl V, map_rel_iff' := by rw [hdel_td]; intro a b; rfl }
  have hb2 : betaInv (contractEdge (addEdge G d t) t d) = betaInv (deleteVertex G d) :=
    betaInv_congr { toEquiv := Equiv.refl _, map_rel_iff' := by rw [hcon_eq]; intro a b; rfl }
  rw [hb1, hb2]

end EwTableauxEulerian
