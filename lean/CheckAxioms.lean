import CRNTNonMass

-- Shared infrastructure
#print axioms CRNTNonMass.QIv.mem_expNeg
#print axioms CRNTNonMass.routh_hurwitz_stable_2x2
#print axioms CRNTNonMass.unstable_2x2_of_det_neg
#print axioms CRNTNonMass.unstable_2x2_of_tr_pos_det_pos
#print axioms CRNTNonMass.routh_hurwitz_stable_3x3
#print axioms CRNTNonMass.unstable_3x3_of_det_pos
#print axioms CRNTNonMass.routh_hurwitz_stable_4x4
#print axioms CRNTNonMass.unstable_4x4_of_det_neg
#print axioms CRNTNonMass.krawczyk_2d_exists

-- Pillar 1: Exact Arrhenius Non-Isothermal CSTRs
#print axioms CRNTNonMass.Arrhenius.arrhenius_1rxn_at_most_3
#print axioms CRNTNonMass.Arrhenius.arrhenius_1rxn_monostable_threshold
#print axioms CRNTNonMass.Arrhenius.arrhenius_1rxn_exact_cusp
#print axioms CRNTNonMass.Arrhenius.arrhenius_1rxn_bistable_3_and_folds
#print axioms CRNTNonMass.Arrhenius.fderivMatrix_arrh3D_eq
#print axioms CRNTNonMass.Arrhenius.arrhenius_2rxn_tristable_5_and_folds
#print axioms CRNTNonMass.Arrhenius.fderivMatrix_arrh4D_eq
#print axioms CRNTNonMass.Arrhenius.arrhenius_3rxn_tetrastable_7_and_folds

-- Pillar 2: Sharp All-Exponent Dichotomy for 2-Gene Hill MISA
#print axioms CRNTNonMass.HillMISA.misa_unique_for_h_le_1
#print axioms CRNTNonMass.HillMISA.misa_cusp_window_all_h_gt_1
#print axioms CRNTNonMass.HillMISA.misa_multistationary_all_h_gt_1
#print axioms CRNTNonMass.HillMISA.misa_sharp_dichotomy_h_eq_1
#print axioms CRNTNonMass.HillMISA.fderivMatrix_misa_eq
#print axioms CRNTNonMass.HillMISA.misa_multistable_all_h_gt_1
#print axioms CRNTNonMass.HillMISA.misa_sharp_multistability_dichotomy_h_eq_1
#print axioms CRNTNonMass.HillMISA.fderivMatrix_misa32_eq
#print axioms CRNTNonMass.HillMISA.misa_h32_quadrastable_9
#print axioms CRNTNonMass.HillMISA.misa_h32_certified_folds

-- Pillar 3: Sharp Channel-Count Hierarchy for Pure Michaelis-Menten (h = 1)
#print axioms CRNTNonMass.MichaelisMenten.mm_1species_m1_at_most_1
#print axioms CRNTNonMass.MichaelisMenten.mm_1species_m_le_3_at_most_3
#print axioms CRNTNonMass.MichaelisMenten.mm_1species_sharp_upper_bound
#print axioms CRNTNonMass.MichaelisMenten.mm_1species_m_le_5_at_most_5
#print axioms CRNTNonMass.MichaelisMenten.mm_1species_general_2k_plus_1
#print axioms CRNTNonMass.MichaelisMenten.mm_1species_general_2k_plus_1_odd
#print axioms CRNTNonMass.MichaelisMenten.mm_1species_exact_all_m
#print axioms CRNTNonMass.MichaelisMenten.mm_1species_m4_tristable_5_and_folds
#print axioms CRNTNonMass.MichaelisMenten.mm_1species_m6_tetrastable_7
