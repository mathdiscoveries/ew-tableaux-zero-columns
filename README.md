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

- **T. Selig, J. P. Smith, E. Steingrímsson**, *"EW-tableaux, Le-tableaux, tree-like tableaux and the Abelian sandpile model"* ([arXiv:1711.01622](https://arxiv.org/abs/1711.01622), [doi:10.37236/7480](https://doi.org/10.37236/7480)) — Read in full (journal edition and arXiv v2). Poses Conjecture 53 (verified there for n <= 12, journal p. 30) and supplies Definition 1 (EW-tableau and Ferrers diagram), Definition 7 (the reading word Psi), Proposition 6 (the map DE), Proposition 11 (rows are descent bottoms), Proposition 12 (Psi is a bijection, giving |EWTableau n| = n!, which card_ewTableau independently proves), Corollary 14 (cell rule), Proposition 36 (all-1 columns and fixed points), and Proposition 52.
- **S.-M. Ma, H. Qi, J. Yeh, Y.-N. Yeh**, *"On the joint distributions of succession and Eulerian statistics"* ([arXiv:2401.01760](https://arxiv.org/abs/2401.01760)) — Read in full (arXiv v2, all 21 pages). Theorem 9 (p. 8) states the set-valued permutation equidistribution between (bAsc, Des, Suc) and (Exc^, Drop, Fix^) on S_n (with Section 3.3 proving the count form). In this package, ew_set_valued_law is proved directly on EW-tableaux via core decompositions, the shifted Foata bijection rhoBij, and bipolar-orientation beta-invariant identities (step4_term_identity); ew_count_law sums ew_set_valued_law over disjoint pairs, and ew_perm_word_law follows by transporting ew_set_valued_law through the peeling bijection Psi (independently establishing the complemented permutation-side equidistribution without using it to prove ew_set_valued_law).
- **U. Shankar**, *"Two bijections in the spirit of Foata's transformation fondamentale"* ([arXiv:2404.01788](https://arxiv.org/abs/2404.01788)) — Read in full (arXiv v1). Theorem 4 gives a bijective proof of the permutation-side equidistribution matching the complemented statement of ew_perm_word_law (which this package instead obtains by transporting ew_set_valued_law through Psi in SetValuedLaw.lean), and Section 4.1 writes cycles with smallest letter last ordered by that letter (the inverse of the right-to-left-minimum cycle cut formalized relationally as IsFoataCut in ew_three_sets_bijection in Conjecture53.lean).
- **A. X. Yang**, *"Deletion-contraction properties of graphically stable spaces"* ([arXiv:2608.11487](https://arxiv.org/abs/2608.11487)) — Read in full (arXiv v2, all 53 pages). Definition 3.25 (p. 39) gives the beta-invariant normalization (-1)^|V| chi'_G(1) for connected graphs, and Theorem 3.26 (p. 39) states without proof the adjacent unique-source/unique-sink orientation formula, crediting Greene and Zaslavsky.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline (v1 registered as `PALOMAR-2026-12-04-000024`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
