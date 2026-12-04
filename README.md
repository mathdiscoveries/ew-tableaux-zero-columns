# Eulerian zero-columns and a set-valued law for EW-tableaux

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/ew-tableaux-zero-columns
- **Repository:** https://github.com/mathdiscoveries/ew-tableaux-zero-columns
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Thomas Selig, Jason P. Smith, and Einar Steingrímsson**, *"EW-Tableaux, Le-Tableaux, Tree-Like Tableaux and the Abelian Sandpile Model"* (`https://doi.org/10.37236/7480`) — Introduces EW-tableaux (Definition 1) and the peeling word Psi(T) (Definition 7), proves |EW_n| = n! and bijectivity of Psi (Proposition 12, independently proved without external cardinality counts in card_ewTableau and ew_three_sets_bijection)...
- **Curtis Greene and Thomas Zaslavsky**, *"On the interpretation of Whitney numbers through arrangements of hyperplanes, zonotopes, non-Radon partitions, and orientations of graphs"* (`https://doi.org/10.1090/S0002-9947-1983-0712251-1`) — Original source of Theorem 7.2 equating the number of acyclic orientations with adjacent unique source and sink to Crapo's beta invariant; independently proved via self-contained deletion-contraction in greene_zaslavsky_unique_source_sink and extended to...
- **Shi-Mei Ma, Hao Qi, Jean Yeh, and Yeong-Nan Yeh**, *"On the joint distributions of succession and Eulerian statistics"* (`https://arxiv.org/abs/2401.01760`) — Proves the set-valued permutation equidistribution between (bAsc, Des, Suc) and (Exc, Drop, Fix) on S_n (Theorem 9); this package independently proves the complemented permutation-word form in r23_2_2_perm_word_law and transfers it to EW-tableaux in...
- **Umesh Shankar**, *"Two bijections in the spirit of the transformation fondamentale"* (`https://arxiv.org/abs/2404.01788`) — Provides a bijective proof of the permutation equidistribution via a cycle-ordering map inverse to the right-to-left-minimum cycle cut (Section 4.1, Theorem 4); adapted and formalized as IsFoataCut in ew_three_sets_bijection and r23_2_2_perm_word_law.
- **Dominique Foata and Marcel-P. Schützenberger**, *"Théorie Géométrique des Polynômes Eulériens"* (`https://doi.org/10.1007/BFb0060799`) — Classical source for the excedance characterization of Eulerian numbers (formalized in card_perm_excCount_eq_eulerianNumber) and Foata's fundamental transformation adapted in IsFoataCut and ew_three_sets_bijection.
- **Henry H. Crapo**, *"A higher invariant for matroids"* (`https://doi.org/10.1016/S0021-9800(67)80051-6`) — Introduces Crapo's beta invariant beta(G) formalized via Whitney's chromatic polynomial expansion in betaInv.
- **Andy Xiaoan Yang**, *"Deletion-contraction properties of graphically stable spaces"* (`https://arxiv.org/abs/2608.11487`) — States Crapo's beta invariant formula and cites Greene-Zaslavsky's bipolar orientation theorem (Definition 3.25, Theorem 3.26) in the graphical setting referenced by the companion paper.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
