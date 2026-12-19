/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance

/-!
# Kernel Type and Axiom Verification Audit for `PosetBalance`

Verifies via 642 explicit `#check` commands and 642 paired explicit `#print axioms` commands
(on the same 642 named declarations across the sixteen implementation modules of `PosetBalance`,
excluding compiler-generated structure projections and recursors such as `PosetBalance.SPPoset.rec`;
`Sanity.lean` is checked separately) that these declarations compile cleanly and depend only on
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `Challenge.lean` intentionally holds
89 Palomar Comparator proof placeholders, while `Solution.lean` and the audited library use standard
axioms only.
Generated and checked by AI systems.
-/

-- 1. Core Finite Posets, Linear Extensions, Exact Pair Balance, Subset DP, & Calibration Witnesses (`Basic.lean`)
#check @PosetBalance.FinPoset
#check @PosetBalance.FinPoset.ofPartialOrder
#check @PosetBalance.FinPoset.ofPartialOrder_lt
#check @PosetBalance.instDecidableFinPosetLe
#check @PosetBalance.instDecidableFinPosetLt
#check @PosetBalance.FinPoset.le_of_lt
#check @PosetBalance.FinPoset.not_le_of_lt
#check @PosetBalance.FinPoset.lt_irrefl
#check @PosetBalance.FinPoset.ne_of_lt
#check @PosetBalance.FinPoset.lt_of_le_of_ne
#check @PosetBalance.FinPoset.le_iff_eq_or_lt
#check @PosetBalance.FinPoset.lt_trans
#check @PosetBalance.FinPoset.lt_of_le_of_lt
#check @PosetBalance.FinPoset.lt_of_lt_of_le
#check @PosetBalance.FinPoset.lt_asymm
#check @PosetBalance.FinPoset.incomp
#check @PosetBalance.instDecidableFinPosetIncomp
#check @PosetBalance.FinPoset.incomp_irrefl
#check @PosetBalance.FinPoset.incomp_symm
#check @PosetBalance.FinPoset.lt_or_gt_or_incomp_of_ne
#check @PosetBalance.FinPoset.ofStrictRel
#check @PosetBalance.FinPoset.ofStrictRel_lt
#check @PosetBalance.FinPoset.dual
#check @PosetBalance.FinPoset.dual_lt
#check @PosetBalance.FinPoset.subposet
#check @PosetBalance.FinPoset.subposet_lt
#check @PosetBalance.FinPoset.induce
#check @PosetBalance.FinPoset.deleteVertex
#check @PosetBalance.FinPoset.equivCongr
#check @PosetBalance.FinPoset.equivCongr_lt
#check @PosetBalance.FinPoset.addOrder
#check @PosetBalance.FinPoset.addOrder_lt
#check @PosetBalance.isStrictPosetBool
#check @PosetBalance.isStrictPosetBool_irrefl
#check @PosetBalance.isStrictPosetBool_trans
#check @PosetBalance.FinPoset.ofBoolLt
#check @PosetBalance.FinPoset.ofBoolLt_lt
#check @PosetBalance.compressFin
#check @PosetBalance.val_compressFin
#check @PosetBalance.compressFin_succAbove
#check @PosetBalance.succAbove_compressFin
#check @PosetBalance.compressFin_strictMono
#check @PosetBalance.restrictEquivAt
#check @PosetBalance.insertEquivAt
#check @PosetBalance.insertEquivAt_restrictEquivAt
#check @PosetBalance.restrictEquivAt_insertEquivAt
#check @PosetBalance.IsLinearExtension
#check @PosetBalance.instDecidableIsLinearExtension
#check @PosetBalance.IsLinearExtension.mono_le
#check @PosetBalance.linearExtensions
#check @PosetBalance.LinearExtension
#check @PosetBalance.mem_linearExtensions
#check @PosetBalance.extCount
#check @PosetBalance.card_linearExtension_eq_extCount
#check @PosetBalance.pairBefore
#check @PosetBalance.tripleBefore
#check @PosetBalance.card_deleteVertex_add_one
#check @PosetBalance.restrictEquivAt_isLinearExtension
#check @PosetBalance.restrictLinearExt
#check @PosetBalance.canonicalInsertSlot
#check @PosetBalance.insertCanonical_isLinearExtension
#check @PosetBalance.extendLinearExt
#check @PosetBalance.restrictLinearExt_extendLinearExt
#check @PosetBalance.extCount_deleteVertex_le
#check @PosetBalance.extCount_pos
#check @PosetBalance.extCount_ne_zero
#check @PosetBalance.extCount_equivCongr
#check @PosetBalance.extCount_subposet_le
#check @PosetBalance.extCount_dual
#check @PosetBalance.pairBefore_equivCongr
#check @PosetBalance.pairBefore_add_pairBefore_of_ne
#check @PosetBalance.pairBefore_le_extCount
#check @PosetBalance.pairBefore_eq_extCount_of_lt
#check @PosetBalance.pairBefore_eq_zero_of_gt
#check @PosetBalance.pairBefore_mono_right
#check @PosetBalance.pairBefore_mono_left
#check @PosetBalance.pairBefore_eq_extCount_addOrder
#check @PosetBalance.pairProb
#check @PosetBalance.pairBalance
#check @PosetBalance.incompBool
#check @PosetBalance.incompBool_eq_true_iff
#check @PosetBalance.incompPairs
#check @PosetBalance.mem_incompPairs_iff
#check @PosetBalance.posetBalance
#check @PosetBalance.pairBalance_symm
#check @PosetBalance.pairBalance_eq_min_div
#check @PosetBalance.pairBalance_ge_iff
#check @PosetBalance.pairBalance_ge_one_third_iff
#check @PosetBalance.pairBalance_ge_eight_twentyfirsts_iff
#check @PosetBalance.le_posetBalance_of_incomp
#check @PosetBalance.posetBalance_nonneg
#check @PosetBalance.posetBalance_le_iff
#check @PosetBalance.posetBalance_equivCongr
#check @PosetBalance.finsetMask
#check @PosetBalance.sum_two_pow_range_add_one
#check @PosetBalance.finsetMask_lt_two_pow
#check @PosetBalance.testBit_finsetMask
#check @PosetBalance.isMaxInSubsetBool
#check @PosetBalance.maxInSubset
#check @PosetBalance.mem_maxInSubset_iff
#check @PosetBalance.extCount_induce_eq_sum_maxInSubset
#check @PosetBalance.dpStepBool
#check @PosetBalance.dpLayerBool
#check @PosetBalance.dpExtCount
#check @PosetBalance.dpLayerBool_getD_finsetMask
#check @PosetBalance.dpExtCount_eq_extCount
#check @PosetBalance.addOrderBool
#check @PosetBalance.dpPairBefore_eq_pairBefore
#check @PosetBalance.checkPosetBalanceLeBool
#check @PosetBalance.posetBalance_ofBoolLt_le_of_check
#check @PosetBalance.FinPoset.ordinalSum
#check @PosetBalance.FinPoset.parallelSum
#check @PosetBalance.FinPoset.singleton
#check @PosetBalance.FinPoset.chain
#check @PosetBalance.ltBoolT
#check @PosetBalance.isStrictPosetBool_T
#check @PosetBalance.posetT
#check @PosetBalance.extCount_posetT
#check @PosetBalance.pairBefore_posetT_2_0
#check @PosetBalance.pairBefore_posetT_0_2
#check @PosetBalance.pairBefore_posetT_0_1
#check @PosetBalance.pairBefore_posetT_1_0
#check @PosetBalance.pairBalance_posetT_0_2
#check @PosetBalance.ltBoolN
#check @PosetBalance.isStrictPosetBool_N
#check @PosetBalance.posetN
#check @PosetBalance.extCount_posetN
#check @PosetBalance.pairBefore_posetN_0_1
#check @PosetBalance.pairBefore_posetN_1_0
#check @PosetBalance.pairBalance_posetN_0_1
#check @PosetBalance.pairBalance_posetN_gt_one_third
#check @PosetBalance.ltBoolF5
#check @PosetBalance.isStrictPosetBool_F5
#check @PosetBalance.posetF5
#check @PosetBalance.extCount_posetF5
#check @PosetBalance.extCount_posetF5_eq_slot_formula
#check @PosetBalance.tripleBefore_posetF5_1_3_2
#check @PosetBalance.ltBoolSP7
#check @PosetBalance.isStrictPosetBool_SP7
#check @PosetBalance.posetSP7
#check @PosetBalance.extCount_posetSP7
#check @PosetBalance.pairBefore_posetSP7_6_2
#check @PosetBalance.pairBefore_posetSP7_2_6
#check @PosetBalance.pairBalance_posetSP7_6_2
#check @PosetBalance.pairBalance_posetSP7_6_2_eight_twentyfirsts
#check @PosetBalance.posetBalance_posetT
#check @PosetBalance.posetBalance_posetSP7

-- 2. Neighborhoods, Minimal-Element Displacement, & One-Neighborhood Deletion (`OneNeighborhood.lean`)
#check @PosetBalance.incompNbhd
#check @PosetBalance.incompDeg
#check @PosetBalance.lowerSet
#check @PosetBalance.upperSet
#check @PosetBalance.minElems
#check @PosetBalance.maxElems
#check @PosetBalance.avgRank0
#check @PosetBalance.avgHeight
#check @PosetBalance.incompDeg_dual
#check @PosetBalance.incompDeg_subposet_le
#check @PosetBalance.incompDeg_deleteVertex_le_pred
#check @PosetBalance.card_before_eq_val
#check @PosetBalance.lowerSet_card_le_rank
#check @PosetBalance.rank_le_lowerSet_add_incompDeg
#check @PosetBalance.gapSlot_lt
#check @PosetBalance.gapSlot
#check @PosetBalance.singleVertexFiberMap
#check @PosetBalance.singleVertexFiberMap_injective
#check @PosetBalance.extCount_le_incompDeg_succ_mul_deleteVertex
#check @PosetBalance.extCount_le_pow_subposet_compl
#check @PosetBalance.firstSlotCount
#check @PosetBalance.firstSlotCount_eq_extCount_deleteVertex
#check @PosetBalance.extCount_le_incompDeg_succ_mul_firstSlotCount
#check @PosetBalance.sum_firstSlotCount_le_sum_rank0
#check @PosetBalance.exists_min_in_finset
#check @PosetBalance.card_minElems_ge_two_of_incompDeg_pos
#check @PosetBalance.mem_minElems_of_forall_avgRank0_le
#check @PosetBalance.min_incomparability_average
#check @PosetBalance.allowedGapPairs
#check @PosetBalance.card_allowedGapPairs
#check @PosetBalance.totalSlotBound
#check @PosetBalance.pow_pred_le_totalSlotBound
#check @PosetBalance.caseA_two_vertex_fiber_bound
#check @PosetBalance.caseB_two_vertex_fiber_bound
#check @PosetBalance.oneNbhdDeletionSet
#check @PosetBalance.card_oneNbhdDeletionSet_le
#check @PosetBalance.extCount_compl_oneNbhdDeletionSet_le_tripleBefore
#check @PosetBalance.extCount_le_totalSlotBound_mul_compl
#check @PosetBalance.one_neighborhood_deletion_bound
#check @PosetBalance.one_neighborhood_deletion_subset_incompNbhd

-- 2b. Concrete Order-Polytope Deviation, Predecessor Window, Cauchy-Schwarz Conditioning, & Haqi Duality (`OrderPolytope.lean`)
#check @PosetBalance.rankDiffVar
#check @PosetBalance.orderPolytopeVar
#check @PosetBalance.orderPolytopeDev
#check @PosetBalance.acppWindow
#check @PosetBalance.ACPPOrderPolytopeHyp
#check @PosetBalance.HaqiIdealHyp
#check @PosetBalance.rankDiffVar_nonneg
#check @PosetBalance.rankDiffVar_symm
#check @PosetBalance.rankDiffVar_le_orderPolytopeVar
#check @PosetBalance.orderPolytopeVar_nonneg
#check @PosetBalance.orderPolytopeVar_symm
#check @PosetBalance.orderPolytopeDev_symm
#check @PosetBalance.orderPolytopeVar_pos
#check @PosetBalance.orderPolytopeDev_pos
#check @PosetBalance.acppWindow_ge_one
#check @PosetBalance.cond_height_cauchy_schwarz
#check @PosetBalance.acppWindow_div_sqrt3_le_orderPolytopeDev
#check @PosetBalance.haqi_ideal_gap_bound

-- 3. Small-Range Envelope & Three-Level Tower Cuts (`BarrierConstants.lean`)
#check @PosetBalance.rOneNbhd
#check @PosetBalance.etaStar
#check @PosetBalance.etaACPP
#check @PosetBalance.cBFT
#check @PosetBalance.sqrt5Lo
#check @PosetBalance.sqrt5Hi
#check @PosetBalance.cBFTHi
#check @PosetBalance.cBFTLo
#check @PosetBalance.sqrt5_rat_bracket
#check @PosetBalance.cBFT_rat_bracket
#check @PosetBalance.totalSlotBound_seven
#check @PosetBalance.etaStar_seven
#check @PosetBalance.etaACPP_seven
#check @PosetBalance.etaStar_seven_div_etaACPP_gt
#check @PosetBalance.totalSlotBound_pos
#check @PosetBalance.totalSlotBound_mono
#check @PosetBalance.rOneNbhd_anti
#check @PosetBalance.etaStar_anti
#check @PosetBalance.etaStar_pos
#check @PosetBalance.caseDQuad
#check @PosetBalance.ExceedsCBFTPlusRat
#check @PosetBalance.exceedsCBFTPlusRat_imp_real
#check @PosetBalance.caseD_quadratic_envelope_rat
#check @PosetBalance.caseD_quadratic_envelope
#check @PosetBalance.caseD_d2_envelope_rat
#check @PosetBalance.caseD_d7_rigid_exact_root
#check @PosetBalance.Theorem11Case
#check @PosetBalance.acpp_sharpened_eta_bound
#check @PosetBalance.K_one_third
#check @PosetBalance.K_BFT
#check @PosetBalance.sqrt3Lo
#check @PosetBalance.sqrt3Hi
#check @PosetBalance.invELo
#check @PosetBalance.invEHi
#check @PosetBalance.sqrt3_rat_bracket
#check @PosetBalance.K_thresholds_exact_ceil
#check @PosetBalance.large_width_canopy_certificates
#check @PosetBalance.log_concave_variance_bound
#check @PosetBalance.discrete_variance_threshold_check
#check @PosetBalance.akKBL2
#check @PosetBalance.akS0
#check @PosetBalance.akK0
#check @PosetBalance.akD
#check @PosetBalance.akC
#check @PosetBalance.akTUpper
#check @PosetBalance.akKML
#check @PosetBalance.akRangeL
#check @PosetBalance.akRangeL_le_pow_mul
#check @PosetBalance.pow_twelve_lt_akRangeL
#check @PosetBalance.E_one_third_at
#check @PosetBalance.E_one_third
#check @PosetBalance.L_one_third
#check @PosetBalance.L_one_third_lt_pow
#check @PosetBalance.E_BFT_at
#check @PosetBalance.E_BFT
#check @PosetBalance.L_BFT
#check @PosetBalance.L_BFT_tower_bounds
#check @PosetBalance.eps_star_three_level_tower_and_refute_two_level
#check @PosetBalance.rankProb
#check @PosetBalance.rankVar
#check @PosetBalance.IsLogConcaveSeq
#check @PosetBalance.posetWidthLe
#check @PosetBalance.rankProb_nonneg
#check @PosetBalance.rankVar_nonneg
#check @PosetBalance.sum_rankProb_eq_one
#check @PosetBalance.sum_val_mul_rankProb
#check @PosetBalance.rankVar_le_sum_sq_sub
#check @PosetBalance.rankVar_le_of_logConcave_mode
#check @PosetBalance.rankVar_gt_of_max_rankProb_le
#check @PosetBalance.variance_averaging_exists_heavy_mode
#check @PosetBalance.ak_constants_quantitative_bounds
#check @PosetBalance.E_BFT_at_exact_ceil
#check @PosetBalance.exists_max_incompPair
#check @PosetBalance.ak25b_slope_growth_cap
#check @PosetBalance.AK25bQuantitativeHyp
#check @PosetBalance.ak25b_quarter_pair_range_bound
#check @PosetBalance.ak25b_quantitative_range_bridge

-- 4. Tightened Slot Bound Core: Definitions, Karamata, AM-HM, Caro-Wei (`TightenedTowerKaramata.lean`)
#check @PosetBalance.turanChainLen
#check @PosetBalance.karamataBound
#check @PosetBalance.chainTupleCount
#check @PosetBalance.chainGapBound
#check @PosetBalance.turanChainBound
#check @PosetBalance.sDagger
#check @PosetBalance.rDagger
#check @PosetBalance.etaDagger
#check @PosetBalance.Theorem11CaseDagger
#check @PosetBalance.K_one_third_dagger
#check @PosetBalance.K_BFT_dagger
#check @PosetBalance.K_BFT_dagger_1e5
#check @PosetBalance.L_BFT_dagger
#check @PosetBalance.L_BFT_dagger_1e5
#check @PosetBalance.prod_le_karamata_sum
#check @PosetBalance.prod_le_karamata
#check @PosetBalance.sq_card_le_sum_mul_sum_inv
#check @PosetBalance.exists_chain_of_caro_wei
#check @PosetBalance.extCount_le_prod_peel_subposet_compl
#check @PosetBalance.extCount_le_karamata_mul_compl
#check @PosetBalance.restrictLinearExtSub
#check @PosetBalance.restrictLinearExtSub_lt_iff
#check @PosetBalance.subGap
#check @PosetBalance.subGap_le_iff
#check @PosetBalance.extCount_le_chainGapBound_mul_compl

-- 5. Shifted Chain-Gap Evaluations & Monotonicity (`TightenedTowerChainGap.lean`)
#check @PosetBalance.chainTupleCount_le_shift_zero_top
#check @PosetBalance.chainGapBound_le_mul_pow
#check @PosetBalance.chainGapBound_mul_pow_anti
#check @PosetBalance.chainGapBound_two_le
#check @PosetBalance.chainTupleCount_three_boundary
#check @PosetBalance.chainGapBound_three
#check @PosetBalance.chainGapBound_three_lt
#check @PosetBalance.chain4Count
#check @PosetBalance.chainTupleCount_four_boundary
#check @PosetBalance.chainGapBound_four_le_of_check
#check @PosetBalance.chain4Count_le_chainGapBound_four

-- 6. Finite-Poset Turan-Karamata-Chain Slot Bound (`TightenedTowerSlotBound.lean`)
#check @PosetBalance.extCount_le_42_of_A2_ordSum_one
#check @PosetBalance.exists_strictMono_of_chain
#check @PosetBalance.two_chain_pivot_fiber_bound
#check @PosetBalance.extCount_le_sDagger_mul_compl
#check @PosetBalance.turan_karamata_chain_slot_bound

-- 7. Exact S-dagger Evaluations & Five-Branch Envelope (`TightenedTowerBounds.lean`)
#check @PosetBalance.sDagger_strict_lt_totalSlotBound
#check @PosetBalance.sDagger_strictMono
#check @PosetBalance.sDagger_pos
#check @PosetBalance.etaDagger_strictAnti
#check @PosetBalance.etaDagger_anti
#check @PosetBalance.chainGapBound_four_4
#check @PosetBalance.chainGapBound_four_5
#check @PosetBalance.chainGapBound_four_6
#check @PosetBalance.chainGapBound_four_7
#check @PosetBalance.chainGapBound_four_8
#check @PosetBalance.chainGapBound_four_9
#check @PosetBalance.chainGapBound_four_10_le
#check @PosetBalance.chainGapBound_four_10_ge
#check @PosetBalance.sDagger_three
#check @PosetBalance.sDagger_seven
#check @PosetBalance.sDagger_eight
#check @PosetBalance.sDagger_nine
#check @PosetBalance.sDagger_ten
#check @PosetBalance.etaDagger_seven_ratios
#check @PosetBalance.acpp_sharpened_eta_dagger_bound

-- 8. Weighted Telescoping, Canopy Certificates, & Tightened Three-Level Towers (`TightenedTower.lean`)
#check @PosetBalance.weighted_telescoping_antichain_sum
#check @PosetBalance.exists_adjacent_antichain_pair_bound
#check @PosetBalance.K_dagger_thresholds_exact_ceil
#check @PosetBalance.canopyConcentration
#check @PosetBalance.canopyDeficit
#check @PosetBalance.tightened_canopy_certificates
#check @PosetBalance.L_BFT_dagger_tower_bounds
#check @PosetBalance.eps_dagger_three_level_tower
#check @PosetBalance.canopyConcentrationAt
#check @PosetBalance.canopyConcentrationAt_le_canopyConcentration
#check @PosetBalance.canopyDeficit_anti
#check @PosetBalance.canopyConcentration_anti
#check @PosetBalance.tightened_canopy_uniform
#check @PosetBalance.canopy_deficit_from_antichain_telescoping
#check @PosetBalance.acppClaim25F
#check @PosetBalance.acppClaim25F_strictMono_and_antitone_R
#check @PosetBalance.acpp_claim25_imp_caseDQuad
#check @PosetBalance.adjacent_inversions_imp_rigid_structure
#check @PosetBalance.acpp_rigid_displacement_imp_M_div_six
#check @PosetBalance.acpp_rigid_claim43_displacement_bound
#check @PosetBalance.ACPPExtremalTripleHyp
#check @PosetBalance.acpp_small_range_poset_bridge
#check @PosetBalance.ak25b_range_bridge_specializations
#check @PosetBalance.acpp_canopy_cond_height_loss
#check @PosetBalance.acpp_canopy_antichain_pair_transfer
#check @PosetBalance.acpp_large_width_canopy_lower_bound
#check @PosetBalance.base_canopy_uniform

-- 9. Series-Parallel Sum Formulas & Uniform Beta-Mode Bound (`SeriesParallelGap.lean`)
#check @PosetBalance.ordinalSum_inl_val_lt
#check @PosetBalance.ordinalSum_card_le_inr_val
#check @PosetBalance.ordinalSumCombineEquiv
#check @PosetBalance.ordinalSumCombineEquiv_inl
#check @PosetBalance.ordinalSumCombineEquiv_inr
#check @PosetBalance.ordinalSumCombine_isLinearExtension
#check @PosetBalance.bijective_of_injective_of_card_eq
#check @PosetBalance.ordinalSum_inr_sub_lt
#check @PosetBalance.extCount_ordinalSum
#check @PosetBalance.pairBefore_ordinalSum_inl
#check @PosetBalance.pairBalance_ordinalSum_inl
#check @PosetBalance.card_compl_of_card_fin
#check @PosetBalance.parallelShuffleEquiv
#check @PosetBalance.parallelShuffleEquiv_inl
#check @PosetBalance.parallelShuffleEquiv_inr
#check @PosetBalance.parallelShuffle_isLinearExtension
#check @PosetBalance.parallelLeftSlots
#check @PosetBalance.parallelExtractLeft_sub_bijective
#check @PosetBalance.parallelExtractRight_mem_compl
#check @PosetBalance.parallelExtractRight_sub_bijective
#check @PosetBalance.parallelExtractLeft
#check @PosetBalance.parallelExtractRight
#check @PosetBalance.parallelExtractLeft_orderIso
#check @PosetBalance.parallelExtractRight_orderIso
#check @PosetBalance.parallelLeftSlots_shuffle
#check @PosetBalance.parallelShuffle_extract
#check @PosetBalance.parallelExtract_shuffle
#check @PosetBalance.extCount_parallelSum
#check @PosetBalance.pairBefore_parallelSum_inl
#check @PosetBalance.pairBalance_parallelSum_inl
#check @PosetBalance.posetBalance_le_parallelSum_left
#check @PosetBalance.SPPoset
#check @PosetBalance.SPPoset.size
#check @PosetBalance.SPPoset.size_pos
#check @PosetBalance.SPPoset.Carrier
#check @PosetBalance.instFintypeSPCarrier
#check @PosetBalance.instDecidableEqSPCarrier
#check @PosetBalance.SPPoset.card_carrier
#check @PosetBalance.SPPoset.toFinPoset
#check @PosetBalance.SPPoset.extCount_atom
#check @PosetBalance.SPPoset.extCount_parallelSum
#check @PosetBalance.SPPoset.extCount_ordinalSum
#check @PosetBalance.spT
#check @PosetBalance.spWitness7
#check @PosetBalance.extCount_spT
#check @PosetBalance.extCount_spWitness7
#check @PosetBalance.narayanaA
#check @PosetBalance.choose_succ_succ_mul
#check @PosetBalance.central_binom_sq_bound
#check @PosetBalance.betaMode
#check @PosetBalance.betaMode_nonneg
#check @PosetBalance.betaMode_symm
#check @PosetBalance.betaMode_even_sq_bound
#check @PosetBalance.betaMode_odd_le_even
#check @PosetBalance.betaMode_mid_sq_bound
#check @PosetBalance.bernoulli_rat
#check @PosetBalance.one_add_inv_pow_mono
#check @PosetBalance.one_add_inv_pow_succ_anti
#check @PosetBalance.one_add_inv_pow_lt_succ
#check @PosetBalance.betaMode_step_ratio
#check @PosetBalance.betaMode_telescope_le_mid
#check @PosetBalance.betaMode_window_le
#check @PosetBalance.beta_analytic_constant_4900_lt_7371
#check @PosetBalance.analytic_beta_mode_bound_ge_61
#check @PosetBalance.pascalRow
#check @PosetBalance.length_pascalRow
#check @PosetBalance.pascalRow_getD_eq_choose
#check @PosetBalance.stage1BetaCheck
#check @PosetBalance.stage1BetaCheck_true
#check @PosetBalance.stage1_beta_mode_bound_4_to_60
#check @PosetBalance.all_a_ge_4_beta_mode_bound
#check @PosetBalance.case_a1_singleton_gap_bound
#check @PosetBalance.case_a2_a3_chain_step_bounds

-- 10. Series-Parallel Transport, T-Locus Enumeration, & Shuffle Formula (`SeriesParallelTransport.lean`)
#check @PosetBalance.posetBalance_eq_of_lt_iff_same
#check @PosetBalance.extCount_eq_of_lt_iff
#check @PosetBalance.pairBefore_eq_of_lt_iff
#check @PosetBalance.pairBalance_eq_of_lt_iff
#check @PosetBalance.posetBalance_eq_of_lt_iff
#check @PosetBalance.incompDeg_eq_of_lt_iff
#check @PosetBalance.posetBalance_parallelSum_comm
#check @PosetBalance.pairBalance_parallelSum_inr
#check @PosetBalance.posetBalance_le_parallelSum_right
#check @PosetBalance.pairBefore_ordinalSum_inr
#check @PosetBalance.pairBalance_ordinalSum_inr
#check @PosetBalance.posetBalance_ordinalSum
#check @PosetBalance.posetBalance_spWitness7
#check @PosetBalance.SPPoset.IsChain
#check @PosetBalance.SPPoset.IsT
#check @PosetBalance.SPPoset.IsInTFamilyOrChain
#check @PosetBalance.SPPoset.IsInTFamily
#check @PosetBalance.SPPoset.IsChain.isInTFamilyOrChain
#check @PosetBalance.SPPoset.size_eq_one_iff
#check @PosetBalance.SPPoset.chain_size_two_eq
#check @PosetBalance.SPPoset.isChain_iff_no_incomp
#check @PosetBalance.SPPoset.posetBalance_eq_zero_of_isChain
#check @PosetBalance.posetBalance_spT
#check @PosetBalance.SPPoset.posetBalance_of_isT
#check @PosetBalance.SPPoset.posetBalance_of_isInTFamily
#check @PosetBalance.tBlockSize
#check @PosetBalance.tBlockSize_append
#check @PosetBalance.tCompositionsTriple
#check @PosetBalance.tCompositions
#check @PosetBalance.tCompositions_length_eq_narayanaA
#check @PosetBalance.mem_tCompositions_iff
#check @PosetBalance.tCompositions_nodup
#check @PosetBalance.tFamilyCompositions_count_eq_narayanaA_sub_one
#check @PosetBalance.rankCount
#check @PosetBalance.sum_rankCount
#check @PosetBalance.sum_rankCount_mul_succ
#check @PosetBalance.deltaTerm
#check @PosetBalance.shufflePrefix
#check @PosetBalance.sum_deltaTerm_eq_choose
#check @PosetBalance.pairBefore_parallelSum_cross
#check @PosetBalance.pairProb_singleton_parallelSum
#check @PosetBalance.rankCount_ordinalSum_inl
#check @PosetBalance.rankCount_ordinalSum_inr
#check @PosetBalance.HasUnitElem
#check @PosetBalance.HasTElems
#check @PosetBalance.HasBlockChain
#check @PosetBalance.exists_blockList_of_isInTFamilyOrChain
#check @PosetBalance.pascalTableAux
#check @PosetBalance.pascalTable
#check @PosetBalance.pascalTable_getD_eq_choose

-- 11. Singleton & Large-b Shuffle-Step Gap Bounds (`SeriesParallelLargeB.lean`)
#check @PosetBalance.avgHeight_of_hasUnitElem
#check @PosetBalance.pairBalance_ge_of_pairProb_bounds
#check @PosetBalance.singleton_parallelSum_gap
#check @PosetBalance.central_binom_sq_lower
#check @PosetBalance.deltaTerm_subMarkov_step
#check @PosetBalance.deltaTerm_ge_25_lt_one_seventh
#check @PosetBalance.inMidWindow0
#check @PosetBalance.stage1DeltaCheckRange
#check @PosetBalance.stage1DeltaCheck_lo_true
#check @PosetBalance.stage1DeltaCheck_hi_true
#check @PosetBalance.deltaTerm_lt_one_seventh_of_ge_20
#check @PosetBalance.large_b_parallelSum_gap

-- 12. Small-Pair O(b) Stack DP (`SeriesParallelSmallDP.lean`)
#check @PosetBalance.shufflePrefixRowGo
#check @PosetBalance.shufflePrefixRow
#check @PosetBalance.shufflePrefixRow_getD
#check @PosetBalance.pairDistNum
#check @PosetBalance.blockDists0
#check @PosetBalance.localPatterns0
#check @PosetBalance.patternHits
#check @PosetBalance.dpAvoidStack
#check @PosetBalance.checkSmallPair
#check @PosetBalance.checkSmallPairsForA
#check @PosetBalance.checkSmallPair_all
#check @PosetBalance.RealizesDist
#check @PosetBalance.blockEntries
#check @PosetBalance.small_pair_parallelSum_gap

-- 13. Complete Series-Parallel Gap Theorem & Unique Accumulation Point (`SeriesParallelComplete.lean`)
#check @PosetBalance.series_parallel_gap_theorem
#check @PosetBalance.spChainSucc
#check @PosetBalance.spChainSucc_size
#check @PosetBalance.spChainSucc_isChain
#check @PosetBalance.posetBalance_atom_parallel_chain_even
#check @PosetBalance.sp_half_is_accumulation_point
#check @PosetBalance.KahnSaksRangeBound
#check @PosetBalance.sp_ordinal_indecomposable_range_ge_half
#check @PosetBalance.sp_balance_eq_parallelSum_witness
#check @PosetBalance.series_parallel_spectrum_below_half_finite
#check @PosetBalance.series_parallel_unique_accumulation_point
#check @PosetBalance.FinPoset.Iso
#check @PosetBalance.FinPoset.Iso.refl
#check @PosetBalance.FinPoset.Iso.symm
#check @PosetBalance.FinPoset.Iso.trans
#check @PosetBalance.FinPoset.Iso.map_lt_iff
#check @PosetBalance.FinPoset.Iso.ofLtIff
#check @PosetBalance.FinPoset.Iso.ordinalSumCongr
#check @PosetBalance.FinPoset.Iso.ordinalSumAssoc
#check @PosetBalance.spBlock
#check @PosetBalance.spOfNonemptyBlocks
#check @PosetBalance.spOfNonemptyBlocks_size
#check @PosetBalance.spOfNonemptyBlocks_isInTFamilyOrChain
#check @PosetBalance.spOfNonemptyBlocks_isChain_iff
#check @PosetBalance.spOfNonemptyBlocks_isInTFamily_iff
#check @PosetBalance.spOfNonemptyBlocks_iso_iff
#check @PosetBalance.tFamily_existsUnique_canonical_iso
#check @PosetBalance.tFamilyIsoSetoid
#check @PosetBalance.tFamily_unlabeled_iso_classes_equiv_fin

-- 14. Contested-Upset Packing, Majority Cycles, & All-n Fibonacci Posets (`PackingFibonacci.lean`)
#check @PosetBalance.flipBit
#check @PosetBalance.flipBit_ne_self
#check @PosetBalance.flipBit_injective
#check @PosetBalance.hammingBall1
#check @PosetBalance.card_hammingBall1
#check @PosetBalance.hamming_one_ball_packing_bound
#check @PosetBalance.downBall1
#check @PosetBalance.upBall1
#check @PosetBalance.card_downBall1
#check @PosetBalance.card_upBall1
#check @PosetBalance.directed_upset_packing_bound
#check @PosetBalance.revFinEquiv
#check @PosetBalance.pairBefore_dual
#check @PosetBalance.isSlaveBool
#check @PosetBalance.slaveSet
#check @PosetBalance.mem_slaveSet_iff
#check @PosetBalance.slaveSet_dual
#check @PosetBalance.swap_isLinearExtension_of_no_slave_between
#check @PosetBalance.threeCycle_isLinearExtension_of_upper_slave
#check @PosetBalance.pairBefore_le_of_slaveSet_empty
#check @PosetBalance.pairBefore_le_two_mul_of_upper_slave
#check @PosetBalance.pairBefore_le_two_mul_of_slaveSet_card_le_one
#check @PosetBalance.one_slave_pair_balance_ge_one_third
#check @PosetBalance.contestedMin
#check @PosetBalance.mem_contestedMin_iff
#check @PosetBalance.contested_upset_packing_theorem
#check @PosetBalance.majFull
#check @PosetBalance.majInc
#check @PosetBalance.majFull_of_majInc
#check @PosetBalance.majFull_asymm
#check @PosetBalance.majFull_of_lt
#check @PosetBalance.majFull_iff_lt_or_majInc
#check @PosetBalance.majFull_trans_lt
#check @PosetBalance.lt_trans_majFull
#check @PosetBalance.cycNext
#check @PosetBalance.cycPrev
#check @PosetBalance.cycNext_cycPrev
#check @PosetBalance.cycNext_ne_self
#check @PosetBalance.cycPrev_ne_cycNext
#check @PosetBalance.IsDirectedCycle
#check @PosetBalance.IsChordlessCycle
#check @PosetBalance.chordlessCycle_majInc_iff_majFull
#check @PosetBalance.exists_directedCycle_majInc_iff_majFull
#check @PosetBalance.IsChainColoring
#check @PosetBalance.no_four_cycle_majInc_of_three_chain_cover
#check @PosetBalance.lucas
#check @PosetBalance.lucas_pos
#check @PosetBalance.lucas_strictMono
#check @PosetBalance.lucas_add_two_add_eq_five_fib
#check @PosetBalance.vajda_lucas_shifted
#check @PosetBalance.vajda_lucas_identity
#check @PosetBalance.fib_prod_lt_boundary
#check @PosetBalance.fib_prod_le_boundary
#check @PosetBalance.fibPoset
#check @PosetBalance.fibPoset_lt
#check @PosetBalance.fibPoset_incomp_iff
#check @PosetBalance.extCount_fibPoset_zero
#check @PosetBalance.extCount_fibPoset_one
#check @PosetBalance.pairBefore_fibPoset_succ_self
#check @PosetBalance.pairBefore_fibPoset_penult_last
#check @PosetBalance.extCount_fibPoset
#check @PosetBalance.pairBefore_fibPoset_adj
#check @PosetBalance.pairBalance_fibPoset_adj
#check @PosetBalance.posetBalance_fibPoset
#check @PosetBalance.lucasInt
#check @PosetBalance.lucasInt_ofNat
#check @PosetBalance.lucasInt_neg_nat
#check @PosetBalance.vajda_lucas_identity_signed
#check @PosetBalance.IsOrderIdeal
#check @PosetBalance.instDecidableIsOrderIdeal
#check @PosetBalance.orderIdeals
#check @PosetBalance.mem_orderIdeals_iff
#check @PosetBalance.card_orderIdeals_fibPoset
#check @PosetBalance.fibPoset_boundary_slaveSets
#check @PosetBalance.fibPoset_pairBalance_signed_and_unique_boundary

-- 15. Unique-Minimum Stripping & Complete Corollary 6 / Theorem 7 Assemblies (`GlobalAssembly.lean`)
#check @PosetBalance.strictLowerChain
#check @PosetBalance.min2Core
#check @PosetBalance.min2Core_reduction
#check @PosetBalance.strip_unique_min_reduction
#check @PosetBalance.ACPPExtremalTripleCoreHyp
#check @PosetBalance.acpp_small_range_poset_bridge_any_nonchain
#check @PosetBalance.cor6_large_width_one_third
#check @PosetBalance.cor6_large_width_bft
#check @PosetBalance.cor6_large_range_one_third
#check @PosetBalance.cor6_large_range_bft
#check @PosetBalance.thm7_antichain_pair_balance_bound
#check @PosetBalance.thm7_tightened_large_width_one_third
#check @PosetBalance.thm7_tightened_large_width_bft
#check @PosetBalance.thm7_tightened_large_width_1e5
#check @PosetBalance.thm7_tightened_large_range_bft
#check @PosetBalance.thm7_tightened_large_range_1e5
#check @PosetBalance.global_base_bft_tower_any_nonchain
#check @PosetBalance.global_bft_tower_any_nonchain
#check @PosetBalance.global_bft_tower_1e5_any_nonchain

-- 642 explicit `#print axioms` commands paired with the 642 `#check` commands listed above (on the same 642 named declarations spanning the 16 implementation modules, excluding compiler-generated structure projections and recursors such as `PosetBalance.SPPoset.rec`; Sanity checked separately)
#print axioms PosetBalance.FinPoset
#print axioms PosetBalance.FinPoset.ofPartialOrder
#print axioms PosetBalance.FinPoset.ofPartialOrder_lt
#print axioms PosetBalance.instDecidableFinPosetLe
#print axioms PosetBalance.instDecidableFinPosetLt
#print axioms PosetBalance.FinPoset.le_of_lt
#print axioms PosetBalance.FinPoset.not_le_of_lt
#print axioms PosetBalance.FinPoset.lt_irrefl
#print axioms PosetBalance.FinPoset.ne_of_lt
#print axioms PosetBalance.FinPoset.lt_of_le_of_ne
#print axioms PosetBalance.FinPoset.le_iff_eq_or_lt
#print axioms PosetBalance.FinPoset.lt_trans
#print axioms PosetBalance.FinPoset.lt_of_le_of_lt
#print axioms PosetBalance.FinPoset.lt_of_lt_of_le
#print axioms PosetBalance.FinPoset.lt_asymm
#print axioms PosetBalance.FinPoset.incomp
#print axioms PosetBalance.instDecidableFinPosetIncomp
#print axioms PosetBalance.FinPoset.incomp_irrefl
#print axioms PosetBalance.FinPoset.incomp_symm
#print axioms PosetBalance.FinPoset.lt_or_gt_or_incomp_of_ne
#print axioms PosetBalance.FinPoset.ofStrictRel
#print axioms PosetBalance.FinPoset.ofStrictRel_lt
#print axioms PosetBalance.FinPoset.dual
#print axioms PosetBalance.FinPoset.dual_lt
#print axioms PosetBalance.FinPoset.subposet
#print axioms PosetBalance.FinPoset.subposet_lt
#print axioms PosetBalance.FinPoset.induce
#print axioms PosetBalance.FinPoset.deleteVertex
#print axioms PosetBalance.FinPoset.equivCongr
#print axioms PosetBalance.FinPoset.equivCongr_lt
#print axioms PosetBalance.FinPoset.addOrder
#print axioms PosetBalance.FinPoset.addOrder_lt
#print axioms PosetBalance.isStrictPosetBool
#print axioms PosetBalance.isStrictPosetBool_irrefl
#print axioms PosetBalance.isStrictPosetBool_trans
#print axioms PosetBalance.FinPoset.ofBoolLt
#print axioms PosetBalance.FinPoset.ofBoolLt_lt
#print axioms PosetBalance.compressFin
#print axioms PosetBalance.val_compressFin
#print axioms PosetBalance.compressFin_succAbove
#print axioms PosetBalance.succAbove_compressFin
#print axioms PosetBalance.compressFin_strictMono
#print axioms PosetBalance.restrictEquivAt
#print axioms PosetBalance.insertEquivAt
#print axioms PosetBalance.insertEquivAt_restrictEquivAt
#print axioms PosetBalance.restrictEquivAt_insertEquivAt
#print axioms PosetBalance.IsLinearExtension
#print axioms PosetBalance.instDecidableIsLinearExtension
#print axioms PosetBalance.IsLinearExtension.mono_le
#print axioms PosetBalance.linearExtensions
#print axioms PosetBalance.LinearExtension
#print axioms PosetBalance.mem_linearExtensions
#print axioms PosetBalance.extCount
#print axioms PosetBalance.card_linearExtension_eq_extCount
#print axioms PosetBalance.pairBefore
#print axioms PosetBalance.tripleBefore
#print axioms PosetBalance.card_deleteVertex_add_one
#print axioms PosetBalance.restrictEquivAt_isLinearExtension
#print axioms PosetBalance.restrictLinearExt
#print axioms PosetBalance.canonicalInsertSlot
#print axioms PosetBalance.insertCanonical_isLinearExtension
#print axioms PosetBalance.extendLinearExt
#print axioms PosetBalance.restrictLinearExt_extendLinearExt
#print axioms PosetBalance.extCount_deleteVertex_le
#print axioms PosetBalance.extCount_pos
#print axioms PosetBalance.extCount_ne_zero
#print axioms PosetBalance.extCount_equivCongr
#print axioms PosetBalance.extCount_subposet_le
#print axioms PosetBalance.extCount_dual
#print axioms PosetBalance.pairBefore_equivCongr
#print axioms PosetBalance.pairBefore_add_pairBefore_of_ne
#print axioms PosetBalance.pairBefore_le_extCount
#print axioms PosetBalance.pairBefore_eq_extCount_of_lt
#print axioms PosetBalance.pairBefore_eq_zero_of_gt
#print axioms PosetBalance.pairBefore_mono_right
#print axioms PosetBalance.pairBefore_mono_left
#print axioms PosetBalance.pairBefore_eq_extCount_addOrder
#print axioms PosetBalance.pairProb
#print axioms PosetBalance.pairBalance
#print axioms PosetBalance.incompBool
#print axioms PosetBalance.incompBool_eq_true_iff
#print axioms PosetBalance.incompPairs
#print axioms PosetBalance.mem_incompPairs_iff
#print axioms PosetBalance.posetBalance
#print axioms PosetBalance.pairBalance_symm
#print axioms PosetBalance.pairBalance_eq_min_div
#print axioms PosetBalance.pairBalance_ge_iff
#print axioms PosetBalance.pairBalance_ge_one_third_iff
#print axioms PosetBalance.pairBalance_ge_eight_twentyfirsts_iff
#print axioms PosetBalance.le_posetBalance_of_incomp
#print axioms PosetBalance.posetBalance_nonneg
#print axioms PosetBalance.posetBalance_le_iff
#print axioms PosetBalance.posetBalance_equivCongr
#print axioms PosetBalance.finsetMask
#print axioms PosetBalance.sum_two_pow_range_add_one
#print axioms PosetBalance.finsetMask_lt_two_pow
#print axioms PosetBalance.testBit_finsetMask
#print axioms PosetBalance.isMaxInSubsetBool
#print axioms PosetBalance.maxInSubset
#print axioms PosetBalance.mem_maxInSubset_iff
#print axioms PosetBalance.extCount_induce_eq_sum_maxInSubset
#print axioms PosetBalance.dpStepBool
#print axioms PosetBalance.dpLayerBool
#print axioms PosetBalance.dpExtCount
#print axioms PosetBalance.dpLayerBool_getD_finsetMask
#print axioms PosetBalance.dpExtCount_eq_extCount
#print axioms PosetBalance.addOrderBool
#print axioms PosetBalance.dpPairBefore_eq_pairBefore
#print axioms PosetBalance.checkPosetBalanceLeBool
#print axioms PosetBalance.posetBalance_ofBoolLt_le_of_check
#print axioms PosetBalance.FinPoset.ordinalSum
#print axioms PosetBalance.FinPoset.parallelSum
#print axioms PosetBalance.FinPoset.singleton
#print axioms PosetBalance.FinPoset.chain
#print axioms PosetBalance.ltBoolT
#print axioms PosetBalance.isStrictPosetBool_T
#print axioms PosetBalance.posetT
#print axioms PosetBalance.extCount_posetT
#print axioms PosetBalance.pairBefore_posetT_2_0
#print axioms PosetBalance.pairBefore_posetT_0_2
#print axioms PosetBalance.pairBefore_posetT_0_1
#print axioms PosetBalance.pairBefore_posetT_1_0
#print axioms PosetBalance.pairBalance_posetT_0_2
#print axioms PosetBalance.ltBoolN
#print axioms PosetBalance.isStrictPosetBool_N
#print axioms PosetBalance.posetN
#print axioms PosetBalance.extCount_posetN
#print axioms PosetBalance.pairBefore_posetN_0_1
#print axioms PosetBalance.pairBefore_posetN_1_0
#print axioms PosetBalance.pairBalance_posetN_0_1
#print axioms PosetBalance.pairBalance_posetN_gt_one_third
#print axioms PosetBalance.ltBoolF5
#print axioms PosetBalance.isStrictPosetBool_F5
#print axioms PosetBalance.posetF5
#print axioms PosetBalance.extCount_posetF5
#print axioms PosetBalance.extCount_posetF5_eq_slot_formula
#print axioms PosetBalance.tripleBefore_posetF5_1_3_2
#print axioms PosetBalance.ltBoolSP7
#print axioms PosetBalance.isStrictPosetBool_SP7
#print axioms PosetBalance.posetSP7
#print axioms PosetBalance.extCount_posetSP7
#print axioms PosetBalance.pairBefore_posetSP7_6_2
#print axioms PosetBalance.pairBefore_posetSP7_2_6
#print axioms PosetBalance.pairBalance_posetSP7_6_2
#print axioms PosetBalance.pairBalance_posetSP7_6_2_eight_twentyfirsts
#print axioms PosetBalance.posetBalance_posetT
#print axioms PosetBalance.posetBalance_posetSP7
#print axioms PosetBalance.incompNbhd
#print axioms PosetBalance.incompDeg
#print axioms PosetBalance.lowerSet
#print axioms PosetBalance.upperSet
#print axioms PosetBalance.minElems
#print axioms PosetBalance.maxElems
#print axioms PosetBalance.avgRank0
#print axioms PosetBalance.avgHeight
#print axioms PosetBalance.incompDeg_dual
#print axioms PosetBalance.incompDeg_subposet_le
#print axioms PosetBalance.incompDeg_deleteVertex_le_pred
#print axioms PosetBalance.card_before_eq_val
#print axioms PosetBalance.lowerSet_card_le_rank
#print axioms PosetBalance.rank_le_lowerSet_add_incompDeg
#print axioms PosetBalance.gapSlot_lt
#print axioms PosetBalance.gapSlot
#print axioms PosetBalance.singleVertexFiberMap
#print axioms PosetBalance.singleVertexFiberMap_injective
#print axioms PosetBalance.extCount_le_incompDeg_succ_mul_deleteVertex
#print axioms PosetBalance.extCount_le_pow_subposet_compl
#print axioms PosetBalance.firstSlotCount
#print axioms PosetBalance.firstSlotCount_eq_extCount_deleteVertex
#print axioms PosetBalance.extCount_le_incompDeg_succ_mul_firstSlotCount
#print axioms PosetBalance.sum_firstSlotCount_le_sum_rank0
#print axioms PosetBalance.exists_min_in_finset
#print axioms PosetBalance.card_minElems_ge_two_of_incompDeg_pos
#print axioms PosetBalance.mem_minElems_of_forall_avgRank0_le
#print axioms PosetBalance.min_incomparability_average
#print axioms PosetBalance.allowedGapPairs
#print axioms PosetBalance.card_allowedGapPairs
#print axioms PosetBalance.totalSlotBound
#print axioms PosetBalance.pow_pred_le_totalSlotBound
#print axioms PosetBalance.caseA_two_vertex_fiber_bound
#print axioms PosetBalance.caseB_two_vertex_fiber_bound
#print axioms PosetBalance.oneNbhdDeletionSet
#print axioms PosetBalance.card_oneNbhdDeletionSet_le
#print axioms PosetBalance.extCount_compl_oneNbhdDeletionSet_le_tripleBefore
#print axioms PosetBalance.extCount_le_totalSlotBound_mul_compl
#print axioms PosetBalance.one_neighborhood_deletion_bound
#print axioms PosetBalance.rOneNbhd
#print axioms PosetBalance.etaStar
#print axioms PosetBalance.etaACPP
#print axioms PosetBalance.cBFT
#print axioms PosetBalance.sqrt5Lo
#print axioms PosetBalance.sqrt5Hi
#print axioms PosetBalance.cBFTHi
#print axioms PosetBalance.cBFTLo
#print axioms PosetBalance.sqrt5_rat_bracket
#print axioms PosetBalance.cBFT_rat_bracket
#print axioms PosetBalance.totalSlotBound_seven
#print axioms PosetBalance.etaStar_seven
#print axioms PosetBalance.etaACPP_seven
#print axioms PosetBalance.etaStar_seven_div_etaACPP_gt
#print axioms PosetBalance.totalSlotBound_pos
#print axioms PosetBalance.totalSlotBound_mono
#print axioms PosetBalance.rOneNbhd_anti
#print axioms PosetBalance.etaStar_anti
#print axioms PosetBalance.etaStar_pos
#print axioms PosetBalance.caseDQuad
#print axioms PosetBalance.ExceedsCBFTPlusRat
#print axioms PosetBalance.exceedsCBFTPlusRat_imp_real
#print axioms PosetBalance.caseD_quadratic_envelope_rat
#print axioms PosetBalance.caseD_quadratic_envelope
#print axioms PosetBalance.caseD_d2_envelope_rat
#print axioms PosetBalance.caseD_d7_rigid_exact_root
#print axioms PosetBalance.Theorem11Case
#print axioms PosetBalance.acpp_sharpened_eta_bound
#print axioms PosetBalance.K_one_third
#print axioms PosetBalance.K_BFT
#print axioms PosetBalance.sqrt3Lo
#print axioms PosetBalance.sqrt3Hi
#print axioms PosetBalance.invELo
#print axioms PosetBalance.invEHi
#print axioms PosetBalance.sqrt3_rat_bracket
#print axioms PosetBalance.K_thresholds_exact_ceil
#print axioms PosetBalance.large_width_canopy_certificates
#print axioms PosetBalance.log_concave_variance_bound
#print axioms PosetBalance.discrete_variance_threshold_check
#print axioms PosetBalance.akKBL2
#print axioms PosetBalance.akS0
#print axioms PosetBalance.akK0
#print axioms PosetBalance.akD
#print axioms PosetBalance.akC
#print axioms PosetBalance.akTUpper
#print axioms PosetBalance.akKML
#print axioms PosetBalance.akRangeL
#print axioms PosetBalance.akRangeL_le_pow_mul
#print axioms PosetBalance.pow_twelve_lt_akRangeL
#print axioms PosetBalance.E_one_third_at
#print axioms PosetBalance.E_one_third
#print axioms PosetBalance.L_one_third
#print axioms PosetBalance.L_one_third_lt_pow
#print axioms PosetBalance.E_BFT_at
#print axioms PosetBalance.E_BFT
#print axioms PosetBalance.L_BFT
#print axioms PosetBalance.L_BFT_tower_bounds
#print axioms PosetBalance.eps_star_three_level_tower_and_refute_two_level
#print axioms PosetBalance.turanChainLen
#print axioms PosetBalance.karamataBound
#print axioms PosetBalance.chainTupleCount
#print axioms PosetBalance.chainGapBound
#print axioms PosetBalance.turanChainBound
#print axioms PosetBalance.sDagger
#print axioms PosetBalance.rDagger
#print axioms PosetBalance.etaDagger
#print axioms PosetBalance.Theorem11CaseDagger
#print axioms PosetBalance.K_one_third_dagger
#print axioms PosetBalance.K_BFT_dagger
#print axioms PosetBalance.K_BFT_dagger_1e5
#print axioms PosetBalance.L_BFT_dagger
#print axioms PosetBalance.L_BFT_dagger_1e5
#print axioms PosetBalance.prod_le_karamata_sum
#print axioms PosetBalance.prod_le_karamata
#print axioms PosetBalance.sq_card_le_sum_mul_sum_inv
#print axioms PosetBalance.exists_chain_of_caro_wei
#print axioms PosetBalance.extCount_le_prod_peel_subposet_compl
#print axioms PosetBalance.extCount_le_karamata_mul_compl
#print axioms PosetBalance.restrictLinearExtSub
#print axioms PosetBalance.restrictLinearExtSub_lt_iff
#print axioms PosetBalance.subGap
#print axioms PosetBalance.subGap_le_iff
#print axioms PosetBalance.extCount_le_chainGapBound_mul_compl
#print axioms PosetBalance.chainTupleCount_le_shift_zero_top
#print axioms PosetBalance.chainGapBound_le_mul_pow
#print axioms PosetBalance.chainGapBound_mul_pow_anti
#print axioms PosetBalance.chainGapBound_two_le
#print axioms PosetBalance.chainTupleCount_three_boundary
#print axioms PosetBalance.chainGapBound_three
#print axioms PosetBalance.chainGapBound_three_lt
#print axioms PosetBalance.chain4Count
#print axioms PosetBalance.chainTupleCount_four_boundary
#print axioms PosetBalance.chainGapBound_four_le_of_check
#print axioms PosetBalance.chain4Count_le_chainGapBound_four
#print axioms PosetBalance.extCount_le_42_of_A2_ordSum_one
#print axioms PosetBalance.exists_strictMono_of_chain
#print axioms PosetBalance.two_chain_pivot_fiber_bound
#print axioms PosetBalance.extCount_le_sDagger_mul_compl
#print axioms PosetBalance.turan_karamata_chain_slot_bound
#print axioms PosetBalance.sDagger_strict_lt_totalSlotBound
#print axioms PosetBalance.sDagger_strictMono
#print axioms PosetBalance.sDagger_pos
#print axioms PosetBalance.etaDagger_strictAnti
#print axioms PosetBalance.etaDagger_anti
#print axioms PosetBalance.chainGapBound_four_4
#print axioms PosetBalance.chainGapBound_four_5
#print axioms PosetBalance.chainGapBound_four_6
#print axioms PosetBalance.chainGapBound_four_7
#print axioms PosetBalance.chainGapBound_four_8
#print axioms PosetBalance.chainGapBound_four_9
#print axioms PosetBalance.chainGapBound_four_10_le
#print axioms PosetBalance.chainGapBound_four_10_ge
#print axioms PosetBalance.sDagger_three
#print axioms PosetBalance.sDagger_seven
#print axioms PosetBalance.sDagger_eight
#print axioms PosetBalance.sDagger_nine
#print axioms PosetBalance.sDagger_ten
#print axioms PosetBalance.etaDagger_seven_ratios
#print axioms PosetBalance.acpp_sharpened_eta_dagger_bound
#print axioms PosetBalance.weighted_telescoping_antichain_sum
#print axioms PosetBalance.exists_adjacent_antichain_pair_bound
#print axioms PosetBalance.K_dagger_thresholds_exact_ceil
#print axioms PosetBalance.canopyConcentration
#print axioms PosetBalance.canopyDeficit
#print axioms PosetBalance.tightened_canopy_certificates
#print axioms PosetBalance.L_BFT_dagger_tower_bounds
#print axioms PosetBalance.eps_dagger_three_level_tower
#print axioms PosetBalance.ordinalSum_inl_val_lt
#print axioms PosetBalance.ordinalSum_card_le_inr_val
#print axioms PosetBalance.ordinalSumCombineEquiv
#print axioms PosetBalance.ordinalSumCombineEquiv_inl
#print axioms PosetBalance.ordinalSumCombineEquiv_inr
#print axioms PosetBalance.ordinalSumCombine_isLinearExtension
#print axioms PosetBalance.bijective_of_injective_of_card_eq
#print axioms PosetBalance.ordinalSum_inr_sub_lt
#print axioms PosetBalance.extCount_ordinalSum
#print axioms PosetBalance.pairBefore_ordinalSum_inl
#print axioms PosetBalance.pairBalance_ordinalSum_inl
#print axioms PosetBalance.card_compl_of_card_fin
#print axioms PosetBalance.parallelShuffleEquiv
#print axioms PosetBalance.parallelShuffleEquiv_inl
#print axioms PosetBalance.parallelShuffleEquiv_inr
#print axioms PosetBalance.parallelShuffle_isLinearExtension
#print axioms PosetBalance.parallelLeftSlots
#print axioms PosetBalance.parallelExtractLeft_sub_bijective
#print axioms PosetBalance.parallelExtractRight_mem_compl
#print axioms PosetBalance.parallelExtractRight_sub_bijective
#print axioms PosetBalance.parallelExtractLeft
#print axioms PosetBalance.parallelExtractRight
#print axioms PosetBalance.parallelExtractLeft_orderIso
#print axioms PosetBalance.parallelExtractRight_orderIso
#print axioms PosetBalance.parallelLeftSlots_shuffle
#print axioms PosetBalance.parallelShuffle_extract
#print axioms PosetBalance.parallelExtract_shuffle
#print axioms PosetBalance.extCount_parallelSum
#print axioms PosetBalance.pairBefore_parallelSum_inl
#print axioms PosetBalance.pairBalance_parallelSum_inl
#print axioms PosetBalance.posetBalance_le_parallelSum_left
#print axioms PosetBalance.SPPoset
#print axioms PosetBalance.SPPoset.size
#print axioms PosetBalance.SPPoset.size_pos
#print axioms PosetBalance.SPPoset.Carrier
#print axioms PosetBalance.instFintypeSPCarrier
#print axioms PosetBalance.instDecidableEqSPCarrier
#print axioms PosetBalance.SPPoset.card_carrier
#print axioms PosetBalance.SPPoset.toFinPoset
#print axioms PosetBalance.SPPoset.extCount_atom
#print axioms PosetBalance.SPPoset.extCount_parallelSum
#print axioms PosetBalance.SPPoset.extCount_ordinalSum
#print axioms PosetBalance.spT
#print axioms PosetBalance.spWitness7
#print axioms PosetBalance.extCount_spT
#print axioms PosetBalance.extCount_spWitness7
#print axioms PosetBalance.narayanaA
#print axioms PosetBalance.choose_succ_succ_mul
#print axioms PosetBalance.central_binom_sq_bound
#print axioms PosetBalance.betaMode
#print axioms PosetBalance.betaMode_nonneg
#print axioms PosetBalance.betaMode_symm
#print axioms PosetBalance.betaMode_even_sq_bound
#print axioms PosetBalance.betaMode_odd_le_even
#print axioms PosetBalance.betaMode_mid_sq_bound
#print axioms PosetBalance.bernoulli_rat
#print axioms PosetBalance.one_add_inv_pow_mono
#print axioms PosetBalance.one_add_inv_pow_succ_anti
#print axioms PosetBalance.one_add_inv_pow_lt_succ
#print axioms PosetBalance.betaMode_step_ratio
#print axioms PosetBalance.betaMode_telescope_le_mid
#print axioms PosetBalance.betaMode_window_le
#print axioms PosetBalance.beta_analytic_constant_4900_lt_7371
#print axioms PosetBalance.analytic_beta_mode_bound_ge_61
#print axioms PosetBalance.pascalRow
#print axioms PosetBalance.length_pascalRow
#print axioms PosetBalance.pascalRow_getD_eq_choose
#print axioms PosetBalance.stage1BetaCheck
#print axioms PosetBalance.stage1BetaCheck_true
#print axioms PosetBalance.stage1_beta_mode_bound_4_to_60
#print axioms PosetBalance.all_a_ge_4_beta_mode_bound
#print axioms PosetBalance.case_a1_singleton_gap_bound
#print axioms PosetBalance.case_a2_a3_chain_step_bounds
#print axioms PosetBalance.posetBalance_eq_of_lt_iff_same
#print axioms PosetBalance.extCount_eq_of_lt_iff
#print axioms PosetBalance.pairBefore_eq_of_lt_iff
#print axioms PosetBalance.pairBalance_eq_of_lt_iff
#print axioms PosetBalance.posetBalance_eq_of_lt_iff
#print axioms PosetBalance.incompDeg_eq_of_lt_iff
#print axioms PosetBalance.posetBalance_parallelSum_comm
#print axioms PosetBalance.pairBalance_parallelSum_inr
#print axioms PosetBalance.posetBalance_le_parallelSum_right
#print axioms PosetBalance.pairBefore_ordinalSum_inr
#print axioms PosetBalance.pairBalance_ordinalSum_inr
#print axioms PosetBalance.posetBalance_ordinalSum
#print axioms PosetBalance.posetBalance_spWitness7
#print axioms PosetBalance.SPPoset.IsChain
#print axioms PosetBalance.SPPoset.IsT
#print axioms PosetBalance.SPPoset.IsInTFamilyOrChain
#print axioms PosetBalance.SPPoset.IsInTFamily
#print axioms PosetBalance.SPPoset.IsChain.isInTFamilyOrChain
#print axioms PosetBalance.SPPoset.size_eq_one_iff
#print axioms PosetBalance.SPPoset.chain_size_two_eq
#print axioms PosetBalance.SPPoset.isChain_iff_no_incomp
#print axioms PosetBalance.SPPoset.posetBalance_eq_zero_of_isChain
#print axioms PosetBalance.posetBalance_spT
#print axioms PosetBalance.SPPoset.posetBalance_of_isT
#print axioms PosetBalance.SPPoset.posetBalance_of_isInTFamily
#print axioms PosetBalance.tBlockSize
#print axioms PosetBalance.tBlockSize_append
#print axioms PosetBalance.tCompositionsTriple
#print axioms PosetBalance.tCompositions
#print axioms PosetBalance.tCompositions_length_eq_narayanaA
#print axioms PosetBalance.mem_tCompositions_iff
#print axioms PosetBalance.tCompositions_nodup
#print axioms PosetBalance.tFamilyCompositions_count_eq_narayanaA_sub_one
#print axioms PosetBalance.rankCount
#print axioms PosetBalance.sum_rankCount
#print axioms PosetBalance.sum_rankCount_mul_succ
#print axioms PosetBalance.deltaTerm
#print axioms PosetBalance.shufflePrefix
#print axioms PosetBalance.sum_deltaTerm_eq_choose
#print axioms PosetBalance.pairBefore_parallelSum_cross
#print axioms PosetBalance.pairProb_singleton_parallelSum
#print axioms PosetBalance.rankCount_ordinalSum_inl
#print axioms PosetBalance.rankCount_ordinalSum_inr
#print axioms PosetBalance.HasUnitElem
#print axioms PosetBalance.HasTElems
#print axioms PosetBalance.HasBlockChain
#print axioms PosetBalance.exists_blockList_of_isInTFamilyOrChain
#print axioms PosetBalance.pascalTableAux
#print axioms PosetBalance.pascalTable
#print axioms PosetBalance.pascalTable_getD_eq_choose
#print axioms PosetBalance.avgHeight_of_hasUnitElem
#print axioms PosetBalance.pairBalance_ge_of_pairProb_bounds
#print axioms PosetBalance.singleton_parallelSum_gap
#print axioms PosetBalance.central_binom_sq_lower
#print axioms PosetBalance.deltaTerm_subMarkov_step
#print axioms PosetBalance.deltaTerm_ge_25_lt_one_seventh
#print axioms PosetBalance.inMidWindow0
#print axioms PosetBalance.stage1DeltaCheckRange
#print axioms PosetBalance.stage1DeltaCheck_lo_true
#print axioms PosetBalance.stage1DeltaCheck_hi_true
#print axioms PosetBalance.deltaTerm_lt_one_seventh_of_ge_20
#print axioms PosetBalance.large_b_parallelSum_gap
#print axioms PosetBalance.shufflePrefixRowGo
#print axioms PosetBalance.shufflePrefixRow
#print axioms PosetBalance.shufflePrefixRow_getD
#print axioms PosetBalance.pairDistNum
#print axioms PosetBalance.blockDists0
#print axioms PosetBalance.localPatterns0
#print axioms PosetBalance.patternHits
#print axioms PosetBalance.dpAvoidStack
#print axioms PosetBalance.checkSmallPair
#print axioms PosetBalance.checkSmallPairsForA
#print axioms PosetBalance.checkSmallPair_all
#print axioms PosetBalance.RealizesDist
#print axioms PosetBalance.blockEntries
#print axioms PosetBalance.small_pair_parallelSum_gap
#print axioms PosetBalance.series_parallel_gap_theorem
#print axioms PosetBalance.spChainSucc
#print axioms PosetBalance.spChainSucc_size
#print axioms PosetBalance.spChainSucc_isChain
#print axioms PosetBalance.posetBalance_atom_parallel_chain_even
#print axioms PosetBalance.sp_half_is_accumulation_point
#print axioms PosetBalance.KahnSaksRangeBound
#print axioms PosetBalance.sp_ordinal_indecomposable_range_ge_half
#print axioms PosetBalance.sp_balance_eq_parallelSum_witness
#print axioms PosetBalance.series_parallel_spectrum_below_half_finite
#print axioms PosetBalance.series_parallel_unique_accumulation_point
#print axioms PosetBalance.flipBit
#print axioms PosetBalance.flipBit_ne_self
#print axioms PosetBalance.flipBit_injective
#print axioms PosetBalance.hammingBall1
#print axioms PosetBalance.card_hammingBall1
#print axioms PosetBalance.hamming_one_ball_packing_bound
#print axioms PosetBalance.downBall1
#print axioms PosetBalance.upBall1
#print axioms PosetBalance.card_downBall1
#print axioms PosetBalance.card_upBall1
#print axioms PosetBalance.directed_upset_packing_bound
#print axioms PosetBalance.revFinEquiv
#print axioms PosetBalance.pairBefore_dual
#print axioms PosetBalance.isSlaveBool
#print axioms PosetBalance.slaveSet
#print axioms PosetBalance.mem_slaveSet_iff
#print axioms PosetBalance.slaveSet_dual
#print axioms PosetBalance.swap_isLinearExtension_of_no_slave_between
#print axioms PosetBalance.threeCycle_isLinearExtension_of_upper_slave
#print axioms PosetBalance.pairBefore_le_of_slaveSet_empty
#print axioms PosetBalance.pairBefore_le_two_mul_of_upper_slave
#print axioms PosetBalance.pairBefore_le_two_mul_of_slaveSet_card_le_one
#print axioms PosetBalance.one_slave_pair_balance_ge_one_third
#print axioms PosetBalance.contestedMin
#print axioms PosetBalance.mem_contestedMin_iff
#print axioms PosetBalance.contested_upset_packing_theorem
#print axioms PosetBalance.majFull
#print axioms PosetBalance.majInc
#print axioms PosetBalance.majFull_of_majInc
#print axioms PosetBalance.majFull_asymm
#print axioms PosetBalance.majFull_of_lt
#print axioms PosetBalance.majFull_iff_lt_or_majInc
#print axioms PosetBalance.majFull_trans_lt
#print axioms PosetBalance.lt_trans_majFull
#print axioms PosetBalance.cycNext
#print axioms PosetBalance.cycPrev
#print axioms PosetBalance.cycNext_cycPrev
#print axioms PosetBalance.cycNext_ne_self
#print axioms PosetBalance.cycPrev_ne_cycNext
#print axioms PosetBalance.IsDirectedCycle
#print axioms PosetBalance.IsChordlessCycle
#print axioms PosetBalance.chordlessCycle_majInc_iff_majFull
#print axioms PosetBalance.exists_directedCycle_majInc_iff_majFull
#print axioms PosetBalance.IsChainColoring
#print axioms PosetBalance.no_four_cycle_majInc_of_three_chain_cover
#print axioms PosetBalance.lucas
#print axioms PosetBalance.lucas_pos
#print axioms PosetBalance.lucas_strictMono
#print axioms PosetBalance.lucas_add_two_add_eq_five_fib
#print axioms PosetBalance.vajda_lucas_shifted
#print axioms PosetBalance.vajda_lucas_identity
#print axioms PosetBalance.fib_prod_lt_boundary
#print axioms PosetBalance.fib_prod_le_boundary
#print axioms PosetBalance.fibPoset
#print axioms PosetBalance.fibPoset_lt
#print axioms PosetBalance.fibPoset_incomp_iff
#print axioms PosetBalance.extCount_fibPoset_zero
#print axioms PosetBalance.extCount_fibPoset_one
#print axioms PosetBalance.pairBefore_fibPoset_succ_self
#print axioms PosetBalance.pairBefore_fibPoset_penult_last
#print axioms PosetBalance.extCount_fibPoset
#print axioms PosetBalance.pairBefore_fibPoset_adj
#print axioms PosetBalance.pairBalance_fibPoset_adj
#print axioms PosetBalance.posetBalance_fibPoset
#print axioms PosetBalance.rankProb
#print axioms PosetBalance.rankVar
#print axioms PosetBalance.IsLogConcaveSeq
#print axioms PosetBalance.posetWidthLe
#print axioms PosetBalance.rankProb_nonneg
#print axioms PosetBalance.rankVar_nonneg
#print axioms PosetBalance.sum_rankProb_eq_one
#print axioms PosetBalance.sum_val_mul_rankProb
#print axioms PosetBalance.rankVar_le_sum_sq_sub
#print axioms PosetBalance.rankVar_le_of_logConcave_mode
#print axioms PosetBalance.rankVar_gt_of_max_rankProb_le
#print axioms PosetBalance.variance_averaging_exists_heavy_mode
#print axioms PosetBalance.ak_constants_quantitative_bounds
#print axioms PosetBalance.E_BFT_at_exact_ceil
#print axioms PosetBalance.exists_max_incompPair
#print axioms PosetBalance.ak25b_slope_growth_cap
#print axioms PosetBalance.AK25bQuantitativeHyp
#print axioms PosetBalance.ak25b_quarter_pair_range_bound
#print axioms PosetBalance.ak25b_quantitative_range_bridge
#print axioms PosetBalance.canopyConcentrationAt
#print axioms PosetBalance.canopyConcentrationAt_le_canopyConcentration
#print axioms PosetBalance.canopyDeficit_anti
#print axioms PosetBalance.canopyConcentration_anti
#print axioms PosetBalance.tightened_canopy_uniform
#print axioms PosetBalance.canopy_deficit_from_antichain_telescoping
#print axioms PosetBalance.acppClaim25F
#print axioms PosetBalance.acppClaim25F_strictMono_and_antitone_R
#print axioms PosetBalance.acpp_claim25_imp_caseDQuad
#print axioms PosetBalance.adjacent_inversions_imp_rigid_structure
#print axioms PosetBalance.acpp_rigid_displacement_imp_M_div_six
#print axioms PosetBalance.acpp_rigid_claim43_displacement_bound
#print axioms PosetBalance.ACPPExtremalTripleHyp
#print axioms PosetBalance.acpp_small_range_poset_bridge
#print axioms PosetBalance.ak25b_range_bridge_specializations
#print axioms PosetBalance.rankDiffVar
#print axioms PosetBalance.orderPolytopeVar
#print axioms PosetBalance.orderPolytopeDev
#print axioms PosetBalance.acppWindow
#print axioms PosetBalance.ACPPOrderPolytopeHyp
#print axioms PosetBalance.HaqiIdealHyp
#print axioms PosetBalance.rankDiffVar_nonneg
#print axioms PosetBalance.rankDiffVar_symm
#print axioms PosetBalance.rankDiffVar_le_orderPolytopeVar
#print axioms PosetBalance.orderPolytopeVar_nonneg
#print axioms PosetBalance.orderPolytopeVar_symm
#print axioms PosetBalance.orderPolytopeDev_symm
#print axioms PosetBalance.orderPolytopeVar_pos
#print axioms PosetBalance.orderPolytopeDev_pos
#print axioms PosetBalance.acppWindow_ge_one
#print axioms PosetBalance.cond_height_cauchy_schwarz
#print axioms PosetBalance.acppWindow_div_sqrt3_le_orderPolytopeDev
#print axioms PosetBalance.haqi_ideal_gap_bound
#print axioms PosetBalance.acpp_canopy_cond_height_loss
#print axioms PosetBalance.acpp_canopy_antichain_pair_transfer
#print axioms PosetBalance.acpp_large_width_canopy_lower_bound
#print axioms PosetBalance.base_canopy_uniform
#print axioms PosetBalance.FinPoset.Iso
#print axioms PosetBalance.FinPoset.Iso.refl
#print axioms PosetBalance.FinPoset.Iso.symm
#print axioms PosetBalance.FinPoset.Iso.trans
#print axioms PosetBalance.FinPoset.Iso.map_lt_iff
#print axioms PosetBalance.FinPoset.Iso.ofLtIff
#print axioms PosetBalance.FinPoset.Iso.ordinalSumCongr
#print axioms PosetBalance.FinPoset.Iso.ordinalSumAssoc
#print axioms PosetBalance.spBlock
#print axioms PosetBalance.spOfNonemptyBlocks
#print axioms PosetBalance.spOfNonemptyBlocks_size
#print axioms PosetBalance.spOfNonemptyBlocks_isInTFamilyOrChain
#print axioms PosetBalance.spOfNonemptyBlocks_isChain_iff
#print axioms PosetBalance.spOfNonemptyBlocks_isInTFamily_iff
#print axioms PosetBalance.spOfNonemptyBlocks_iso_iff
#print axioms PosetBalance.tFamily_existsUnique_canonical_iso
#print axioms PosetBalance.tFamilyIsoSetoid
#print axioms PosetBalance.tFamily_unlabeled_iso_classes_equiv_fin
#print axioms PosetBalance.lucasInt
#print axioms PosetBalance.lucasInt_ofNat
#print axioms PosetBalance.lucasInt_neg_nat
#print axioms PosetBalance.vajda_lucas_identity_signed
#print axioms PosetBalance.IsOrderIdeal
#print axioms PosetBalance.instDecidableIsOrderIdeal
#print axioms PosetBalance.orderIdeals
#print axioms PosetBalance.mem_orderIdeals_iff
#print axioms PosetBalance.card_orderIdeals_fibPoset
#print axioms PosetBalance.fibPoset_boundary_slaveSets
#print axioms PosetBalance.fibPoset_pairBalance_signed_and_unique_boundary
#print axioms PosetBalance.one_neighborhood_deletion_subset_incompNbhd
#print axioms PosetBalance.strictLowerChain
#print axioms PosetBalance.min2Core
#print axioms PosetBalance.min2Core_reduction
#print axioms PosetBalance.strip_unique_min_reduction
#print axioms PosetBalance.ACPPExtremalTripleCoreHyp
#print axioms PosetBalance.acpp_small_range_poset_bridge_any_nonchain
#print axioms PosetBalance.cor6_large_width_one_third
#print axioms PosetBalance.cor6_large_width_bft
#print axioms PosetBalance.cor6_large_range_one_third
#print axioms PosetBalance.cor6_large_range_bft
#print axioms PosetBalance.thm7_antichain_pair_balance_bound
#print axioms PosetBalance.thm7_tightened_large_width_one_third
#print axioms PosetBalance.thm7_tightened_large_width_bft
#print axioms PosetBalance.thm7_tightened_large_width_1e5
#print axioms PosetBalance.thm7_tightened_large_range_bft
#print axioms PosetBalance.thm7_tightened_large_range_1e5
#print axioms PosetBalance.global_base_bft_tower_any_nonchain
#print axioms PosetBalance.global_bft_tower_any_nonchain
#print axioms PosetBalance.global_bft_tower_1e5_any_nonchain
