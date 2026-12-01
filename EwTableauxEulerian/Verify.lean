/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EwTableauxEulerian

/-!
# Complete Axiom Audit for `EwTableauxEulerian`

Prints `#print axioms` for 100% of public `theorem` and `lemma` declarations
across `Defs.lean`, `Psi.lean`, `Conjecture53.lean`, `GreeneZaslavsky.lean`,
and `SetValuedLaw.lean`.
-/

-- Defs.lean (35 declarations)
#print axioms EwTableauxEulerian.Orientation.dir_eq_false_of_not_adj
#print axioms EwTableauxEulerian.Orientation.dir_self
#print axioms EwTableauxEulerian.Orientation.dir_symm_eq_false
#print axioms EwTableauxEulerian.Orientation.dir_or_dir_of_adj
#print axioms EwTableauxEulerian.Orientation.dir_eq_false_iff_rev_of_adj
#print axioms EwTableauxEulerian.Orientation.not_isSource_of_dir
#print axioms EwTableauxEulerian.Orientation.not_isSink_of_dir
#print axioms EwTableauxEulerian.Orientation.exists_source_in_finset
#print axioms EwTableauxEulerian.Orientation.exists_sink_in_finset
#print axioms EwTableauxEulerian.Orientation.reachable_of_unique_source
#print axioms EwTableauxEulerian.Orientation.reachable_of_unique_sink
#print axioms EwTableauxEulerian.EWTableauOn.ext
#print axioms EwTableauxEulerian.fin2_eq_zero_or_one
#print axioms EwTableauxEulerian.fin2_ne_zero_iff
#print axioms EwTableauxEulerian.fin2_ne_one_iff
#print axioms EwTableauxEulerian.EWTableauOn.mem_cols_iff
#print axioms EwTableauxEulerian.EWTableauOn.mem_colsWithZero_iff
#print axioms EwTableauxEulerian.EWTableauOn.mem_allOneCols_iff
#print axioms EwTableauxEulerian.EWTableauOn.mem_rowsWithOne_iff
#print axioms EwTableauxEulerian.EWTableauOn.mem_allZeroRows_iff
#print axioms EwTableauxEulerian.EWTableauOn.disjoint_colsWithZero_allOneCols
#print axioms EwTableauxEulerian.EWTableauOn.colsWithZero_union_allOneCols
#print axioms EwTableauxEulerian.EWTableauOn.disjoint_rowsWithOne_allZeroRows
#print axioms EwTableauxEulerian.EWTableauOn.rowsWithOne_union_allZeroRows
#print axioms EwTableauxEulerian.EWTableauOn.last_not_mem_nonTopRows
#print axioms EwTableauxEulerian.EWTableauOn.no_directed_four_cycle
#print axioms EwTableauxEulerian.EWTableauOn.mapOrderIso_nonTopRows
#print axioms EwTableauxEulerian.EWTableauOn.mapOrderIso_colsWithZero
#print axioms EwTableauxEulerian.EWTableauOn.mapOrderIso_allOneCols
#print axioms EwTableauxEulerian.ewToOrientation_dir_row_col
#print axioms EwTableauxEulerian.ewToOrientation_dir_col_row
#print axioms EwTableauxEulerian.ewToOrientation_isSink_iff
#print axioms EwTableauxEulerian.ewToOrientation_isSource_col_iff
#print axioms EwTableauxEulerian.ewToOrientation_isSource_row_iff
#print axioms EwTableauxEulerian.ewToOrientation_isAcyclic

-- Psi.lean (38 declarations)
#print axioms EwTableauxEulerian.mem_descentBottoms_iff
#print axioms EwTableauxEulerian.mem_ascentTops_iff
#print axioms EwTableauxEulerian.mem_bigDescentBottoms_iff
#print axioms EwTableauxEulerian.mem_rtlMinima_iff
#print axioms EwTableauxEulerian.mem_rtlMaxima_iff
#print axioms EwTableauxEulerian.first_not_mem_descentBottoms
#print axioms EwTableauxEulerian.succ_mem_descentBottoms_iff
#print axioms EwTableauxEulerian.succ_not_mem_descentBottoms_iff
#print axioms EwTableauxEulerian.disjoint_ascentTops_bigDescentBottoms
#print axioms EwTableauxEulerian.freeCols_subset
#print axioms EwTableauxEulerian.freeRows_subset
#print axioms EwTableauxEulerian.mem_freeCols_iff
#print axioms EwTableauxEulerian.mem_freeRows_iff
#print axioms EwTableauxEulerian.validState_univ
#print axioms EwTableauxEulerian.freeCols_nonempty_of_valid
#print axioms EwTableauxEulerian.freeRows_nonempty_of_valid
#print axioms EwTableauxEulerian.validState_sdiff_freeCols
#print axioms EwTableauxEulerian.validState_sdiff_freeRows
#print axioms EwTableauxEulerian.psiStep_empty
#print axioms EwTableauxEulerian.psiStep_mem_and_nodup
#print axioms EwTableauxEulerian.psiStep_length
#print axioms EwTableauxEulerian.psiList_mem
#print axioms EwTableauxEulerian.psiList_nodup
#print axioms EwTableauxEulerian.psiList_length
#print axioms EwTableauxEulerian.psiFun_apply
#print axioms EwTableauxEulerian.psiFun_cell_one_iff
#print axioms EwTableauxEulerian.psiFun_cell_zero_iff
#print axioms EwTableauxEulerian.psiFun_nonTopRows
#print axioms EwTableauxEulerian.psiFun_injective
#print axioms EwTableauxEulerian.psiFun_psiInvFun
#print axioms EwTableauxEulerian.psiInvFun_psiFun
#print axioms EwTableauxEulerian.card_ewTableau
#print axioms EwTableauxEulerian.psi_nonTopRows
#print axioms EwTableauxEulerian.psi_cell_one_iff
#print axioms EwTableauxEulerian.psi_col_has_zero_iff_not_rtlMin
#print axioms EwTableauxEulerian.psi_colsWithZero_eq
#print axioms EwTableauxEulerian.psi_allOneCols_eq
#print axioms EwTableauxEulerian.psi_rowsWithOne_eq

-- Conjecture53.lean (40 declarations)
#print axioms EwTableauxEulerian.mem_defValuesOn_iff
#print axioms EwTableauxEulerian.mem_excValuesOn_iff
#print axioms EwTableauxEulerian.mem_fixedPointsOn_iff
#print axioms EwTableauxEulerian.card_defValuesOn
#print axioms EwTableauxEulerian.card_excValuesOn
#print axioms EwTableauxEulerian.card_defValuesOn_symm
#print axioms EwTableauxEulerian.card_excValuesOn_symm
#print axioms EwTableauxEulerian.last_mem_rtlMinima
#print axioms EwTableauxEulerian.pieceEnd_mem_rtlMinima
#print axioms EwTableauxEulerian.le_pieceEnd
#print axioms EwTableauxEulerian.pieceEnd_le
#print axioms EwTableauxEulerian.pieceStart_le
#print axioms EwTableauxEulerian.pieceStart_is_start
#print axioms EwTableauxEulerian.pieceEnd_pieceStart
#print axioms EwTableauxEulerian.pieceStart_pieceEnd
#print axioms EwTableauxEulerian.foataPosInv_foataPosMap
#print axioms EwTableauxEulerian.foataPosMap_foataPosInv
#print axioms EwTableauxEulerian.foataCutFun_apply
#print axioms EwTableauxEulerian.foataCutFun_symm_apply
#print axioms EwTableauxEulerian.pieceEnd_le_letter
#print axioms EwTableauxEulerian.foataCutFun_defValues
#print axioms EwTableauxEulerian.foataCutFun_fixedPoints
#print axioms EwTableauxEulerian.foataCutFun_excValues
#print axioms EwTableauxEulerian.foataLe_antisymm
#print axioms EwTableauxEulerian.foataLe_trans
#print axioms EwTableauxEulerian.foataLe_total
#print axioms EwTableauxEulerian.foataCutFun_foataUncutFun
#print axioms EwTableauxEulerian.foataCutFun_bijective
#print axioms EwTableauxEulerian.foataCut_apply
#print axioms EwTableauxEulerian.tauBij_three_sets
#print axioms EwTableauxEulerian.ew_three_sets_bijection
#print axioms EwTableauxEulerian.ew_joint_row_col0_eq_def_exc
#print axioms EwTableauxEulerian.ew_joint_row_col0_symm
#print axioms EwTableauxEulerian.card_descentBottoms_eq_card_descentPos
#print axioms EwTableauxEulerian.card_perm_desCount_eq_eulerianNumber
#print axioms EwTableauxEulerian.card_perm_excCount_eq_eulerianNumber
#print axioms EwTableauxEulerian.card_perm_ascCount_eq_eulerianNumber
#print axioms EwTableauxEulerian.conjecture53_all_n
#print axioms EwTableauxEulerian.conjecture53_eq_excCount
#print axioms EwTableauxEulerian.tauBijOn_three_sets
#print axioms EwTableauxEulerian.ew_derangement_count_eq_perm

-- GreeneZaslavsky.lean (16 declarations)
#print axioms EwTableauxEulerian.chromPoly_eval_nat
#print axioms EwTableauxEulerian.poly_eq_of_eval_nat
#print axioms EwTableauxEulerian.chromPoly_congr
#print axioms EwTableauxEulerian.betaInv_congr
#print axioms EwTableauxEulerian.deleteEdge_addEdge_of_not_adj
#print axioms EwTableauxEulerian.contractEdge_addEdge_of_dom
#print axioms EwTableauxEulerian.properColoringCount_del_contr
#print axioms EwTableauxEulerian.chromPoly_del_contr
#print axioms EwTableauxEulerian.betaInv_del_contr
#print axioms EwTableauxEulerian.chromPoly_eval_one_eq_zero_of_adj
#print axioms EwTableauxEulerian.betaInv_two_vertices_adj
#print axioms EwTableauxEulerian.betaInv_leaf_eq_zero
#print axioms EwTableauxEulerian.betaInv_disconnected_of_two_edges
#print axioms EwTableauxEulerian.bipolarCount_del_contr
#print axioms EwTableauxEulerian.greene_zaslavsky_unique_source_sink
#print axioms EwTableauxEulerian.unique_source_sink_nonadj_dom

-- SetValuedLaw.lean (33 declarations)
#print axioms EwTableauxEulerian.mem_rowSub_iff
#print axioms EwTableauxEulerian.not_mem_rowSub_iff
#print axioms EwTableauxEulerian.ew_sources_ordered
#print axioms EwTableauxEulerian.ew_has_source_of_nonempty
#print axioms EwTableauxEulerian.ew_four_way_partition
#print axioms EwTableauxEulerian.ew_count_last_mem_B
#print axioms EwTableauxEulerian.ew_count_last_mem_D
#print axioms EwTableauxEulerian.ew_count_last_mem_A
#print axioms EwTableauxEulerian.rhoBij_apply
#print axioms EwTableauxEulerian.zero_mem_rtlMinima
#print axioms EwTableauxEulerian.rhoBij_last
#print axioms EwTableauxEulerian.rhoBij_symm_apply
#print axioms EwTableauxEulerian.shiftPerm_symm_val_of_pos
#print axioms EwTableauxEulerian.shiftPerm_symm_ne_last_of_pos
#print axioms EwTableauxEulerian.rhoBij_ascentTops
#print axioms EwTableauxEulerian.rhoBij_bigDescentBottoms
#print axioms EwTableauxEulerian.card_perm_exc_def_eq_derCount
#print axioms EwTableauxEulerian.perm_count_last_mem_B
#print axioms EwTableauxEulerian.perm_count_last_mem_D
#print axioms EwTableauxEulerian.perm_count_last_mem_A
#print axioms EwTableauxEulerian.ferrersGraphOn_connected_of_last_col
#print axioms EwTableauxEulerian.c2Count_eq_bipolarCount
#print axioms EwTableauxEulerian.derCount_eq_bipolarCount_last
#print axioms EwTableauxEulerian.c1Count_eq_bipolarCount
#print axioms EwTableauxEulerian.step4_term_identity
#print axioms EwTableauxEulerian.r23_2_2_set_valued_law
#print axioms EwTableauxEulerian.r23_2_2_count_law
#print axioms EwTableauxEulerian.r23_2_2_perm_word_law
#print axioms EwTableauxEulerian.sanity_card_ewTableau_1_2_3_4
#print axioms EwTableauxEulerian.sanity_conjecture53_n3
#print axioms EwTableauxEulerian.sanity_conjecture53_n4
#print axioms EwTableauxEulerian.sanity_r23_2_2_n3_nonvacuous
#print axioms EwTableauxEulerian.sanity_r23_2_2_n4_nonvacuous
