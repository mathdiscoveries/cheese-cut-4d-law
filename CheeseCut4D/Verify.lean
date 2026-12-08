/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCut4D

/-!
# Axiom Verification Audit for `CheeseCut4D`

Prints the Lean 4 kernel axioms used by `144` explicitly listed public `theorem` and `lemma`
declarations across `CheeseCut4D` (covering all `143` compared theorems in `comparator.json`
plus `F4_small_values`; public definitions/structures are tracked separately in the verification
receipt). A clean audit must show ONLY
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Defs.lean (21 listed theorems/lemmas)
#print axioms CheeseCut4D.three_dvd_F4_num_int
#print axioms CheeseCut4D.three_dvd_F4_num
#print axioms CheeseCut4D.three_mul_F4
#print axioms CheeseCut4D.F4_real_eq
#print axioms CheeseCut4D.F4_small_values
#print axioms CheeseCut4D.isNormal4_iff
#print axioms CheeseCut4D.mem_cutSet4
#print axioms CheeseCut4D.cutCount4_le_pow4
#print axioms CheeseCut4D.bddAbove_counts4
#print axioms CheeseCut4D.cutCount4_le_maxCutCount4
#print axioms CheeseCut4D.maxCutCount4_le_of_forall
#print axioms CheeseCut4D.normal4_pos_sum
#print axioms CheeseCut4D.meets4_iff_range
#print axioms CheeseCut4D.isNormal4_of_nonneg_pos_sum
#print axioms CheeseCut4D.meets4_iff_nonneg
#print axioms CheeseCut4D.cutCount4_eq_of_equiv
#print axioms CheeseCut4D.cutCount4_flip
#print axioms CheeseCut4D.cutCount4_perm
#print axioms CheeseCut4D.cutCount4_scale
#print axioms CheeseCut4D.wlog_ordered_nonneg_4
#print axioms CheeseCut4D.exists_pos_generic_ge

-- SlabAndDiag.lean (24 listed theorems/lemmas)
#print axioms CheeseCut4D.prefixSum4_zero
#print axioms CheeseCut4D.prefixSum4_last
#print axioms CheeseCut4D.prefixSum4_succ
#print axioms CheeseCut4D.prefixSum4_mono
#print axioms CheeseCut4D.not_mem_badOffsets4_iff
#print axioms CheeseCut4D.dot4_insertNth
#print axioms CheeseCut4D.sum_dropCoord
#print axioms CheeseCut4D.lemmaK_four_slabs
#print axioms CheeseCut4D.lemmaK_tail_form
#print axioms CheeseCut4D.lemmaK_alpha_add_beta
#print axioms CheeseCut4D.card_lowerBdry
#print axioms CheeseCut4D.card_upperBdry
#print axioms CheeseCut4D.minCoord_le
#print axioms CheeseCut4D.exists_eq_minCoord
#print axioms CheeseCut4D.le_maxCoord
#print axioms CheeseCut4D.exists_eq_maxCoord
#print axioms CheeseCut4D.maxCoord_lt
#print axioms CheeseCut4D.diagStart_mem_lowerBdry
#print axioms CheeseCut4D.diagEnd_mem_upperBdry
#print axioms CheeseCut4D.diagStart_diagEnd
#print axioms CheeseCut4D.diagEnd_diagStart
#print axioms CheeseCut4D.diag_line_partition_4
#print axioms CheeseCut4D.diag_line_cut_identity
#print axioms CheeseCut4D.cutCount4_le_diag_lines

-- LowerBound.lean (14 listed theorems/lemmas)
#print axioms CheeseCut4D.mem_simplexSet
#print axioms CheeseCut4D.card_simplexSet_one
#print axioms CheeseCut4D.card_simplexSet_two
#print axioms CheeseCut4D.card_sum_eq_3
#print axioms CheeseCut4D.card_sum_eq_4
#print axioms CheeseCut4D.card_boxLayer3_of_lt
#print axioms CheeseCut4D.card_box_sum_eq_4
#print axioms CheeseCut4D.lemmaA_hyperplane_count
#print axioms CheeseCut4D.lower_bound_F4_all_n
#print axioms CheeseCut4D.lower_bound_small_4_to_7
#print axioms CheeseCut4D.maxCutCount4_1
#print axioms CheeseCut4D.maxCutCount4_2
#print axioms CheeseCut4D.witness_n3_63
#print axioms CheeseCut4D.maxCutCount4_3

-- LemmaG.lean (30 listed theorems/lemmas)
#print axioms CheeseCut4D.sum_wHalf_eq_trapSum
#print axioms CheeseCut4D.hasDerivAt_quadRamp
#print axioms CheeseCut4D.lam1_eq_diff
#print axioms CheeseCut4D.lam1_nonneg
#print axioms CheeseCut4D.continuous_lam1
#print axioms CheeseCut4D.lam1_eq_intervalIntegral
#print axioms CheeseCut4D.integral_max_linear
#print axioms CheeseCut4D.Ar_closed_form
#print axioms CheeseCut4D.Ar_symm
#print axioms CheeseCut4D.Ar_compl
#print axioms CheeseCut4D.chordDown_mono
#print axioms CheeseCut4D.chordUp_mono
#print axioms CheeseCut4D.chordDown_bounds
#print axioms CheeseCut4D.chordLen_le
#print axioms CheeseCut4D.hasDerivAt_Ar
#print axioms CheeseCut4D.continuous_chordLen
#print axioms CheeseCut4D.Ar_sub_le_strip
#print axioms CheeseCut4D.ramp_unit_trap
#print axioms CheeseCut4D.ramp_trap_bounds
#print axioms CheeseCut4D.lam_trap_bound
#print axioms CheeseCut4D.ar_trap_bound
#print axioms CheeseCut4D.lemmaG_step1
#print axioms CheeseCut4D.lemmaG_ordered
#print axioms CheeseCut4D.Ar_eq_double_integral
#print axioms CheeseCut4D.vol3Box_eq_measure
#print axioms CheeseCut4D.vol3Box_perm
#print axioms CheeseCut4D.theoremD_counting_step
#print axioms CheeseCut4D.weightedCount3_perm
#print axioms CheeseCut4D.weighted_facets_le_missed
#print axioms CheeseCut4D.propositionS_4D

-- TheoremV1D.lean (33 listed theorems/lemmas)
#print axioms CheeseCut4D.isBddCompact_integrable
#print axioms CheeseCut4D.unifDensity_isSU
#print axioms CheeseCut4D.unifDensity_isBddCompact
#print axioms CheeseCut4D.integral_unifDensity
#print axioms CheeseCut4D.conv_comm
#print axioms CheeseCut4D.conv_isSU
#print axioms CheeseCut4D.conv_isBddCompact
#print axioms CheeseCut4D.conv_assoc
#print axioms CheeseCut4D.densityList_isBddCompact
#print axioms CheeseCut4D.densityList_cons_cons
#print axioms CheeseCut4D.densityList_perm
#print axioms CheeseCut4D.conv_scale
#print axioms CheeseCut4D.unifDensity_scale
#print axioms CheeseCut4D.densityList_scale
#print axioms CheeseCut4D.layerCake_real
#print axioms CheeseCut4D.superlevelRadius_nonneg
#print axioms CheeseCut4D.su_superlevel_ae
#print axioms CheeseCut4D.conv_symm_interval
#print axioms CheeseCut4D.densityList_isSU
#print axioms CheeseCut4D.densityList_le_zero
#print axioms CheeseCut4D.twoWeight_density_eq
#print axioms CheeseCut4D.integral_twoWeightDensity
#print axioms CheeseCut4D.twoWeightCdf_antitone
#print axioms CheeseCut4D.transfer_central_le
#print axioms CheeseCut4D.densityList_le_uniform
#print axioms CheeseCut4D.theoremV_val_2
#print axioms CheeseCut4D.densityList_one_one
#print axioms CheeseCut4D.theoremV_val_3
#print axioms CheeseCut4D.theoremV_val_4
#print axioms CheeseCut4D.theoremV_bound_2
#print axioms CheeseCut4D.theoremV_bound_3
#print axioms CheeseCut4D.theoremV_bound_4
#print axioms CheeseCut4D.theoremV_4D_far_field

-- TheoremV.lean (20 listed theorems/lemmas)
#print axioms CheeseCut4D.lintegral_comp_mul_left_pos
#print axioms CheeseCut4D.lintegral_unif_base
#print axioms CheeseCut4D.lintegral_unif_conv
#print axioms CheeseCut4D.volume_unit_cube_slab_le
#print axioms CheeseCut4D.volume_box_slab_le
#print axioms CheeseCut4D.measure_hyperplane3_eq_zero
#print axioms CheeseCut4D.measurableSet_lowerMissCont
#print axioms CheeseCut4D.measurableSet_upperMissCont
#print axioms CheeseCut4D.measurableSet_cutCont
#print axioms CheeseCut4D.volume_lowerMissCont
#print axioms CheeseCut4D.upper_facet_sum_eq
#print axioms CheeseCut4D.vol_cutCont_sum_eq
#print axioms CheeseCut4D.vol_Kprime_le_of_density_bound
#print axioms CheeseCut4D.theoremD_of_density_bound
#print axioms CheeseCut4D.theoremD_4D_upper_bound
#print axioms CheeseCut4D.maxCutCount4_le_theoremD
#print axioms CheeseCut4D.cutCount4_le_two_cube_of_half
#print axioms CheeseCut4D.theoremE_4D_upper_bound
#print axioms CheeseCut4D.maxCutCount4_le_theoremE
#print axioms CheeseCut4D.zo02_4D_sandwich

-- Window.lean (2 listed theorems/lemmas)
#print axioms CheeseCut4D.secondOrderRatio_bounds
#print axioms CheeseCut4D.asymptotic_window
