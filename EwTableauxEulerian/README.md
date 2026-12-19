# `EwTableauxEulerian` — Selig–Smith–Steingrímsson Conjecture 53, Set-Valued `(A, B)` EW-Tableau Law, and Self-Contained Bipolar Orientation Formula

Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) pure-kernel formalization of EW-tableau Eulerian and set-valued joint laws:
unconditional proofs of **both** headline theorems — Conjecture 53 of Selig, Smith, and
Steingrímsson (*Electron. J. Combin.* 25(3) (2018), #P3.14) and the set-valued `(A, B)`
EW-tableau equidistribution law — together with direct from-scratch proofs of
bijectivity of the Selig–Smith–Steingrímsson peeling map `Ψ` (bypassing external cardinality counts),
Foata's cycle-cutting transformation, and the **Greene–Zaslavsky bipolar orientation formula**
(credited via A. X. Yang, `arXiv:2608.11487v2`, Theorem 3.26) relating acyclic orientations with
adjacent unique source and sink to Crapo's beta invariant.

- **Headline claim coverage:** **100% pure-kernel Lean 4 (`4 of 4` main results and `4 of 4` abstract claims in Lean 4 kernel; `14` Palomar-compared declarations in `Challenge.lean` / `comparator.json`; `0` by external certificate; `0` by written proof only; `0` external hypotheses).**
- **Verified declarations (`Verify.lean`):** `163` explicitly listed `theorem`/`lemma` declarations across the 5 proof modules (excluding `Sanity.lean`) (`allow_native_decide: false`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- **Review disclosure:** Generated and checked by AI systems. **No human mathematician has yet refereed the proof.**

---

## Module Architecture

| File | Lines | Public Thms/Lems | Mathematical Content |
|---|---:|---:|---|
| `EwTableauxEulerian.lean` | 12 | — | Root library aggregator importing all 5 proof modules. |
| `EwTableauxEulerian/Defs.lean` | 1,316 | 35 | Directed acyclic / bipolar orientations (`Orientation`, `IsAcyclic`, `IsBipolar`, `bipolarCount`), literal Definition 1 of EW-tableaux on arbitrary finite linear orders `α` (`EWTableauOn α`, `EWTableau n`), four-way label subsets (`colsWithZero`, `allOneCols`, `rowsWithOne`, `allZeroRows`), Ferrers graph `ferrersGraphOn`, and exact equivalence `ewEquivUniqueSink` with unique-sink acyclic orientations. |
| `EwTableauxEulerian/Psi.lean` | 1,631 | 38 | Literal peeling map `Ψ` (`psiStep`, `psiList`, `psiFun`), direct inverse `psiInvFun`, unconditional proof of **(F1)** bijectivity (`Psi : EWTableau n ≃ Equiv.Perm (Fin n)` and `card_ewTableau`), **(F2)** `psi_nonTopRows`, **(F3)** `psi_cell_one_iff` / `psiFun_cell_zero_iff`, and permutation-word characterizations `psi_colsWithZero_eq`, `psi_allOneCols_eq`, `psi_rowsWithOne_eq`. |
| `EwTableauxEulerian/Conjecture53.lean` | 1,995 | 41 | Excedance, deficiency, and fixed-point value sets; Foata's cycle-cutting bijection `foataCut : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n)`; composite bijection `tauBij`; three exact set equalities `tauBij_three_sets` (exposed self-containedly in `Challenge.lean` as `ew_three_sets_bijection`); symmetric joint `(rows - 1, cols_with_0)` law (`ew_joint_row_col0_eq_def_exc`, `ew_joint_row_col0_symm`); Eulerian recurrence & equinumerosity for descents, excedances, and ascents; **Conjecture 53 (`conjecture53_all_n`, `conjecture53_eq_excCount`)**; generalized set-valued `tauBijOn_three_sets` and derangement corollary `ew_derangement_count_eq_perm`. |
| `EwTableauxEulerian/GreeneZaslavsky.lean` | 2,608 | 16 | Self-contained chromatic polynomial `chromPoly` (Whitney subset expansion) and proper-coloring evaluation `chromPoly_eval_nat`; Crapo's beta invariant `betaInv`; deletion–contraction (`chromPoly_del_contr`, `betaInv_del_contr`, `bipolarCount_del_contr`); **bipolar orientation formula (`greene_zaslavsky_unique_source_sink`, credited via Yang 2026, Theorem 3.26)** for every finite connected simple graph `G` with `2 ≤ |V|` and adjacent `u, v`; and the Step 4 domination lemma `unique_source_sink_nonadj_dom`. |
| `EwTableauxEulerian/SetValuedLaw.lean` | 3,170 | 33 | Full proof of the set-valued joint law: source ordering (`ew_sources_ordered`), four-way partition (`ew_four_way_partition`), core decomposition (`ew_count_last_mem_B`, `ew_count_last_mem_D`, `ew_count_last_mem_A`), shifted Foata bijection `rhoBij` (`rhoBij_ascentTops`, `rhoBij_bigDescentBottoms`, `perm_count_last_mem_B`, `perm_count_last_mem_D`, `perm_count_last_mem_A`), connectedness of all Step 4 Ferrers graphs (`ferrersGraphOn_connected_of_last_col`), term-by-term beta-invariant reduction (`step4_term_identity`), headline theorems **`ew_set_valued_law`**, **`ew_count_law`**, and **`ew_perm_word_law`**, plus pure-kernel concrete sanity checks for `n = 1, 2, 3, 4`. |
| `EwTableauxEulerian/Sanity.lean` | 1,023 | 96 | `75` affirmative/negative definition tests (none invoking compared theorems), `6` direct-from-definitions concrete kernel checks (`EWTableau 2`, Conjecture 53 `n=2`, permutation excedances `n=3`, set-valued law `n=2`/`n=3`, `K_2`/`K_3` bipolar/betaInv, `P_3` nonadjacent dominated source), and `15` kernel-matched `∃ binders, True` declarations (`8` data-only binder-inhabitation checks + `7` hypothesis-satisfiability witnesses; none testing equation sides). |
| `EwTableauxEulerian/Verify.lean` | 189 | 163 checked | Imports `EwTableauxEulerian` and runs `#print axioms` on the `163` explicitly listed `theorem` and `lemma` declarations across the 5 proof modules (excluding `Sanity.lean`). |

---

## Claim-by-Claim Coverage & English-to-Lean Map

**Summary:** `4 of 4` main results and `4 of 4` abstract claims (`14` Palomar-compared declarations in `Challenge.lean` / `comparator.json`), broken down into `10` logical components below, proved unconditionally in the Lean 4 kernel (`0` certificate-only, `0` written-only, `0` external axioms).

| # | English Claim / Theorem | Verification | Lean Declaration | Exact Scope / Meaning |
|---|---|---|---|---|
| 1 | Ferrers-graph unique-sink equivalence | Lean 4 kernel | `EwTableauxEulerian.ewEquivUniqueSink` | `{T : EWTableauOn α // T.nonTopRows = R} ≃ {O : Orientation (ferrersGraphOn α R) // O.IsAcyclic ∧ ∀ x, O.IsSink x ↔ x = none}` |
| 2 | Direct bijectivity & cell rule of `Ψ` (bypassing external cardinality counts) | Lean 4 kernel | `EwTableauxEulerian.Psi`, `psi_nonTopRows`, `psi_cell_one_iff`, `card_ewTableau` | `Psi n : EWTableau n ≃ Equiv.Perm (Fin n)` with `T.nonTopRows = descentBottoms (Psi n T)` and `entry (some r) c = 1 ↔ (Psi n T).symm r < (Psi n T).symm c` |
| 3 | Permutation-word characterizations of `X(T), Y(T), Z(T)` | Lean 4 kernel | `EwTableauxEulerian.psi_colsWithZero_eq`, `psi_rowsWithOne_eq`, `psi_allOneCols_eq` | `T.colsWithZero = univ \ (descentBottoms (Psi n T) ∪ rtlMinima (Psi n T))` and `T.rowsWithOne = descentBottoms (Psi n T) \ rtlMaxima (Psi n T)` |
| 4 | Foata cycle-cutting bijection & exact three-set law (compared as `ew_three_sets_bijection`) | Lean 4 kernel | `EwTableauxEulerian.foataCut`, `tauBij`, `tauBij_three_sets`, `ew_three_sets_bijection` | `tauBij n : EWTableau n ≃ Equiv.Perm (Fin n)` carries `(nonTopRows, colsWithZero, allOneCols)` to `(defValues, excValues, fixedPoints)` (Theorem 2 in the companion paper binds `tauBij_three_sets`; `Challenge.lean` compares the equivalent self-contained relational form `ew_three_sets_bijection`) |
| 5 | Symmetric joint `(rows - 1, cols_with_0)` law | Lean 4 kernel | `EwTableauxEulerian.ew_joint_row_col0_eq_def_exc`, `ew_joint_row_col0_symm` | Joint distribution on `EWTableau n` equals `(def, exc)` on `S_n` and is symmetric in `(r, k)` |
| 6 | **Selig–Smith–Steingrímsson Conjecture 53 (all `n ≥ 1`)** | Lean 4 kernel | `EwTableauxEulerian.conjecture53_all_n`, `conjecture53_eq_excCount` | `∀ n ≥ 1, ∀ k, Fintype.card {T : EWTableau n // T.colsWithZero.card = k} = eulerianNumber n k` (proved equal to descent/excedance/ascent Eulerian numbers) |
| 7 | Generalized set-valued `(R1)` on arbitrary finite linear orders | Lean 4 kernel | `EwTableauxEulerian.tauBijOn_three_sets`, `ew_derangement_count_eq_perm` | On any `[Fintype α] [LinearOrder α]`, EW-tableaux with non-top rows `R` and no all-`1` column biject with derangements having `defValuesOn = R` |
| 8 | **Self-contained bipolar orientation formula & Step 4 domination lemma** | Lean 4 kernel | `EwTableauxEulerian.greene_zaslavsky_unique_source_sink`, `unique_source_sink_nonadj_dom` | For every connected finite simple graph `G` (`G.Connected`) with `2 ≤ |V|` and `G.Adj u v`, `(bipolarCount G u v : ℤ) = betaInv G` (credited to Greene and Zaslavsky via Yang 2026, Theorem 3.26); for every connected finite simple graph `G` (`G.Connected`) and vertices `d ≠ t` with `¬ G.Adj d t`, `∃ w, G.Adj d w`, and `N(d) ⊆ N(t)`, `(bipolarCount G d t : ℤ) = betaInv G + betaInv (deleteVertex G d)` |
| 9 | **Set-Valued `(A, B)` EW-Tableau Law (all `n ≥ 1`)** | Lean 4 kernel | `EwTableauxEulerian.ew_set_valued_law`, `ew_perm_word_law` | For every `n ≥ 1` and disjoint `A, B ⊆ Fin n`, `Fintype.card {T : EWTableau n // XSet T = A ∧ YSet T = B} = Fintype.card {s : Equiv.Perm (Fin n) // ascentTops s = A ∧ bigDescentBottoms s = B}` (and equivalent `S_n` word form) |
| 10 | **Count-Level Joint Distribution Law + concrete kernel checks** | Lean 4 kernel | `EwTableauxEulerian.ew_count_law`, `sanity_card_ewTableau_1_2_3_4`, `sanity_conjecture53_n3`, `sanity_conjecture53_n4`, `sanity_set_valued_law_n3_nonvacuous`, `sanity_set_valued_law_n4_nonvacuous`, `Sanity.direct_*` | For every `n ≥ 1`, `(colsWithZero.card, rowsWithOne.card)` on `EWTableau n` equals `(ascCount, bigDesCount)` on `S_n`; `n = 1..4` concrete corollaries in `SetValuedLaw.lean` plus direct-from-definitions concrete kernel checks (`EWTableau 2`, Conjecture 53 `n = 2`, permutation excedances `n = 3`, set-valued law `n = 2, 3`, `K_2`/`K_3` bipolar/`betaInv`, `P_3` nonadjacent dominated source) in `Sanity.lean` proved without invoking the compared theorems |

---

## Literature Credits & Context

- **T. Selig, J. P. Smith, and E. Steingrímsson**, *EW-tableaux, Le-tableaux, tree-like tableaux and the Abelian sandpile model*, Electron. J. Combin. 25(3) (2018), #P3.14 (`doi:10.37236/7480`, `arXiv:1711.01622v2`): Definition 1 of EW-tableaux, the map `Ψ`, Propositions 6, 11, 12, 36 & 52, Corollary 14, the pointwise rule for `m(i) = (DE(Ψ(T)))⁻¹(i)` before Algorithm 19, and Conjecture 53 (read in full). Combining their identifications (non-top row labels are excedance positions of `σ = DE(Ψ(T))` and all-1 columns are its fixed points, so the remaining zero-column labels are drop positions of `σ`) with the cited pointwise identity `F(Ψ(T)) = σ⁻¹` yields the three-set correspondence and Eulerian count of Conjecture 53 mathematically outside Lean; this package directly formalizes the Foata cycle-cut bijection `τ(T) = F(Ψ(T))`, the three-set correspondence, and Conjecture 53 in Lean 4 without formalizing `DE`.
- **S.-M. Ma, J. Ma, J. Yeh, and Y.-N. Yeh**, *Eulerian polynomials, Stirling permutations and increasing trees* (`arXiv:2106.16189v4`, 2021), Section 3, Theorem 6 (p. 6, Eq. (14)): exponential generating function and expansion for the trivariate Eulerian polynomial counting descents, big ascents, and successions over `S_n`, giving the count-level permutation antecedent under complementation for Corollary 4 (`ew_count_law`) (Section 3 read in full).
- **S.-M. Ma, H. Qi, J. Yeh, and Y.-N. Yeh**, *On the joint distributions of succession and Eulerian statistics* (`arXiv:2401.01760v2`, 2024), Theorem 9 (p. 8) and Section 3.3: set-valued and count-level permutation equidistribution between `(bAsc, Des, Suc)` and `(Exc^, Drop, Fix^)` on `S_n`, giving under complementation the intermediate cyclic-to-adjacency permutation identity of Section 3.4 (read in full).
- **U. Shankar**, *Two bijections in the spirit of Foata's transformation fondamentale* (`arXiv:2404.01788v1`, 2024), Theorem 4 and Section 4.1: bijective proof of the intermediate cyclic-to-adjacency permutation equidistribution of Section 3.4 (the cyclic `rho` identity, rather than `ew_perm_word_law` directly) via a cycle-ordering map inverse to the right-to-left-minimum cut (read in full).
- **A. X. Yang**, *Deletion–contraction properties of graphically stable spaces* (`arXiv:2608.11487v2`, 2026), Definition 3.25 and Theorem 3.26 (p. 39): gives the chromatic-derivative formula matching Crapo's beta invariant and `betaInv(G) = (-1)^|V| χ'_G(1)` for connected graphs with at least two vertices (`betaInv` gives `-1` vs Crapo `0` on `K_1`, and `-1` vs Crapo `+1` on disconnected `K_2 ⊔ K_1`), and states without proof the adjacent unique-source/unique-sink orientation formula, crediting Greene and Zaslavsky (1983), in a general-graph formulation that explicitly allows isolated vertices (counting each isolated vertex as neither a source nor a sink; read in full). Our Lean theorem `greene_zaslavsky_unique_source_sink` proves the connected-graph specialization (`|V| ≥ 2`), where both orientation conventions and `betaInv` agree.
- **C. Greene and T. Zaslavsky**, *On the interpretation of Whitney numbers through arrangements of hyperplanes, zonotopes, non-Radon partitions, and orientations of graphs*, Trans. Amer. Math. Soc. 280(1) (1983), 97–126: original 1983 article not directly consulted due to publisher access restriction (AMS HTTP 403); accessed and credited via Yang (2026, Theorem 3.26, read in full) and Selig–Smith–Steingrímsson (2018, read in full); independently proved from first principles by deletion–contraction in `greene_zaslavsky_unique_source_sink`.

---

## Verification Commands

```bash
lake build EwTableauxEulerian EwTableauxEulerian.Verify
lake env lean EwTableauxEulerian/Verify.lean
```

---

## Trust Boundary

- **100% Unconditional Pure Kernel:** Every main theorem takes zero external hypotheses and zero unproved certificate parameters. EW-tableaux, Ferrers graphs, acyclic/bipolar orientations, `Ψ`, Foata's transformation, chromatic polynomials, Crapo's beta invariant, and Eulerian numbers are formalized directly from first principles.
- **Connectedness Explicit in Bipolar Orientation Formula:** Because `(-1)^|V| χ'_G(1)` disagrees with bipolar orientation counts on graphs with isolated vertices, `greene_zaslavsky_unique_source_sink` explicitly requires `G.Connected` and `2 ≤ Fintype.card V`, and `ferrersGraphOn_connected_of_last_col` proves connectedness for every Step-4 Ferrers graph.
- **Standard 3 Axioms Only (`allow_native_decide: false`):** Every verified declaration depends at most on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Zero Forbidden Constructs in Proved Library:** Zero `sorry` in `Solution.lean` and the proved `EwTableauxEulerian` library (`Challenge.lean` intentionally holds `14` `sorry` specification stubs), zero `admit`, zero custom `axiom`, zero `native_decide`, zero `set_option`, zero `unsafe`, zero `implemented_by`, zero `@[extern]`, zero `partial`, zero `opaque`, and zero compiler warnings (`autoImplicit = false`, `relaxedAutoImplicit = false`).
- **Human Referee Status:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.
