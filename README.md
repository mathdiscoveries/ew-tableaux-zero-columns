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

- **Thomas Selig, Jason P. Smith, and Einar Steingrímsson**, *"EW-Tableaux, Le-Tableaux, Tree-Like Tableaux and the Abelian Sandpile Model"* (`https://doi.org/10.37236/7480`) — Introduces EW-tableaux (Definition 1) and the peeling word Psi(T) (Definition 7), proves |EW_n| = n! and bijectivity of Psi (Proposition 12, independently proved without external cardinality counts in card_ewTableau and ew_three_sets_bijection), and poses Conjecture 53.
- **Shi-Mei Ma, Hao Qi, Jean Yeh, and Yeong-Nan Yeh**, *"On the joint distributions of succession and Eulerian statistics"* (`https://arxiv.org/abs/2401.01760`) — Proves the set-valued permutation equidistribution between (bAsc, Des, Suc) and (Exc, Drop, Fix) on S_n (Theorem 9); this package proves ew_set_valued_law directly on EW-tableaux via core decompositions, the shifted Foata bijection rhoBij, and bipolar-orientation beta-invariant identities (step4_term_identity), derives ew_count_law by summing over disjoint pairs, and obtains the complemented permutation-word law ew_perm_word_law by transporting ew_set_valued_law through the peeling bijection Psi.
- **Umesh Shankar**, *"Two bijections in the spirit of Foata's transformation fondamentale"* (`https://arxiv.org/abs/2404.01788`) — Provides a bijective proof of the permutation equidistribution via a cycle-ordering map inverse to the right-to-left-minimum cycle cut (Section 4.1, Theorem 4); the right-to-left-minimum cycle cut is formalized relationally as IsFoataCut in ew_three_sets_bijection (Conjecture53.lean), whereas ew_perm_word_law is proved separately by transporting ew_set_valued_law through Psi (SetValuedLaw.lean) rather than via IsFoataCut.
- **Andy Xiaoan Yang**, *"Deletion-contraction properties of graphically stable spaces"* (`https://arxiv.org/abs/2608.11487`) — States Crapo's beta invariant formula and cites Greene-Zaslavsky's bipolar orientation theorem (Definition 3.25, Theorem 3.26) in the graphical setting referenced by the companion paper.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline (v1 registered as `PALOMAR-2026-12-04-000024`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
