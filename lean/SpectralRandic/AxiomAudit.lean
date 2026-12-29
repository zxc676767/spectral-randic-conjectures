module

public import SpectralRandic.RadialPhaseTransitions

@[expose] public section

/-!
# Machine-Checked Axiom Audit for All Numbered Theorems, Propositions, Corollaries, and Lemmas

This module verifies via `#guard_msgs in #print axioms` that every numbered theorem, proposition,
corollary, and lemma in the manuscript (as well as every Table 1 conjecture resolution, equality
characterization, exact eigenvalue witness, and uniform asymptotic divergence theorem in
`SpectralRandic`) depends exclusively on Lean's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorry`, **zero** custom axioms,
and **zero** unproved external hypotheses.
-/

namespace SpectralRandic

-- Section 2: Preliminaries, Variational Principles, and Adjacency Rank (Lemmas 2.1–2.4)

/-- info: 'SpectralRandic.le_lambda2_of_orth_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms le_lambda2_of_orth_pair

/-- info: 'SpectralRandic.lambda2_le_of_orth_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lambda2_le_of_orth_single

/-- info: 'SpectralRandic.exists_pos_eigenvector_lambda1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_pos_eigenvector_lambda1

/-- info: 'SpectralRandic.one_le_lambda1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_le_lambda1

/-- info: 'SpectralRandic.lambda1_le_maxDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lambda1_le_maxDeg

/-- info: 'SpectralRandic.lambda1_le_of_mulVec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lambda1_le_of_mulVec_le

/-- info: 'SpectralRandic.lambda1_eq_of_mulVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lambda1_eq_of_mulVec_eq

/-- info: 'SpectralRandic.card_edges_le_lambda1_mul_randic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_edges_le_lambda1_mul_randic

/-- info: 'SpectralRandic.randic_le_half_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms randic_le_half_n

/-- info: 'SpectralRandic.rkLap_eq_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rkLap_eq_sub_one

/-- info: 'SpectralRandic.triangular_walk_le_rkA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms triangular_walk_le_rkA

/-- info: 'SpectralRandic.dia_le_rkA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dia_le_rkA

/-- info: 'SpectralRandic.two_le_rkA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_le_rkA

-- Section 3: Doubly Nonnegative Edge-Root Induction & Square-Energy Bounds (Theorem 3.1, Corollary 3.2)

/-- info: 'SpectralRandic.doublyNonnegative_edgeRoot_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms doublyNonnegative_edgeRoot_sq_le

/-- info: 'SpectralRandic.n_sub_one_le_posSqEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms n_sub_one_le_posSqEnergy

/-- info: 'SpectralRandic.n_sub_one_le_negSqEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms n_sub_one_le_negSqEnergy

/-- info: 'SpectralRandic.n_sub_one_le_min_sqEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms n_sub_one_le_min_sqEnergy

-- Section 4: Nodal Sign-Count, Theorem B, and Unified Corollaries #6–#9, #29, #37 (Lemma 4.1, Theorem 1.3, Corollary 1.4)

/-- info: 'SpectralRandic.three_le_of_connected_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms three_le_of_connected_ne_top

/-- info: 'SpectralRandic.lambda2_nonneg_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lambda2_nonneg_of_ne_top

/-- info: 'SpectralRandic.two_mul_lambda2_add_two_lt_n_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_mul_lambda2_add_two_lt_n_of_ne_top

/--
info: 'SpectralRandic.lambda1_sq_add_lambda2_add_one_sq_lt_two_edges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lambda1_sq_add_lambda2_add_one_sq_lt_two_edges

/-- info: 'SpectralRandic.lambda2_add_one_lt_randic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lambda2_add_one_lt_randic

/-- info: 'SpectralRandic.randic_sub_lambda2_ge_div_lambda1_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms randic_sub_lambda2_ge_div_lambda1_of_ne_top

/-- info: 'SpectralRandic.randic_sub_lambda2_ge_div_maxDeg_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms randic_sub_lambda2_ge_div_maxDeg_of_ne_top

/-- info: 'SpectralRandic.table1_conj6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj6

/-- info: 'SpectralRandic.table1_conj6_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj6_eq_iff

/-- info: 'SpectralRandic.table1_conj7_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj7_strict

/-- info: 'SpectralRandic.table1_conj7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj7

/-- info: 'SpectralRandic.table1_conj8_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj8_strict

/-- info: 'SpectralRandic.table1_conj8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj8

/-- info: 'SpectralRandic.table1_conj9_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj9_strict

/-- info: 'SpectralRandic.table1_conj9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj9

/-- info: 'SpectralRandic.table1_conj29_of_degree_eq_maxDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj29_of_degree_eq_maxDeg

/-- info: 'SpectralRandic.table1_conj29_exists_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj29_exists_vertex

/-- info: 'SpectralRandic.table1_conj29_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj29_strict

/-- info: 'SpectralRandic.table1_conj29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj29

/-- info: 'SpectralRandic.table1_conj37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj37

/-- info: 'SpectralRandic.table1_conj37_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj37_eq_iff

-- Section 5: Erdős–Saks–Sós, Rank-4 Exclusion, Theorem A & Sharpness, and Conjecture #4 (Theorem 5.1, Prop. 5.2, Theorem 1.1, Lemma 5.3, Theorem 1.2)

/-- info: 'SpectralRandic.erdos_saks_sos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_saks_sos

/-- info: 'SpectralRandic.two_mul_rad_sub_one_le_rkA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_mul_rad_sub_one_le_rkA

/-- info: 'SpectralRandic.five_le_rkA_of_three_le_rad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms five_le_rkA_of_three_le_rad

/-- info: 'SpectralRandic.sharp_lambda2_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sharp_lambda2_radius_bound

/-- info: 'SpectralRandic.oddPath_rad_and_lambda2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oddPath_rad_and_lambda2

/-- info: 'SpectralRandic.sharp_lambda2_radius_attained_evenCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sharp_lambda2_radius_attained_evenCycle

/-- info: 'SpectralRandic.r_sub_one_lt_two_r_sub_two_rpow_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms r_sub_one_lt_two_r_sub_two_rpow_cos

/-- info: 'SpectralRandic.table1_conj4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj4

/-- info: 'SpectralRandic.table1_conj4_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj4_eq_iff

-- Section 6: Sharp Radial Phase Transitions & Refutations of Conjectures #38 and #39 (Lemmas 6.1, 6.3, 6.4, Prop. 6.2, Theorems 1.5, 1.6)

/-- info: 'SpectralRandic.degree_le_lambda1_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms degree_le_lambda1_sq

/-- info: 'SpectralRandic.maxDeg_le_lambda1_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maxDeg_le_lambda1_sq

/-- info: 'SpectralRandic.degree_lt_lambda1_sq_of_neighbor_deg_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms degree_lt_lambda1_sq_of_neighbor_deg_ge_two

/-- info: 'SpectralRandic.table1_conj38_of_rad_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_of_rad_le_two

/-- info: 'SpectralRandic.table1_conj38_rad_le_two_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_rad_le_two_eq_iff

/-- info: 'SpectralRandic.table1_conj39_of_rad_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_of_rad_eq_one

/-- info: 'SpectralRandic.table1_conj39_rad_eq_one_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_rad_eq_one_eq_iff

/-- info: 'SpectralRandic.table1_conj39_of_tree_rad_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_of_tree_rad_two

/-- info: 'SpectralRandic.isTree_radialTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isTree_radialTree

/-- info: 'SpectralRandic.pow_add_one_le_radialTreeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pow_add_one_le_radialTreeOrder

/-- info: 'SpectralRandic.rad_radialTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rad_radialTree

/-- info: 'SpectralRandic.degree_radialTree_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms degree_radialTree_root

/-- info: 'SpectralRandic.degree_radialTree_internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms degree_radialTree_internal

/-- info: 'SpectralRandic.degree_radialTree_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms degree_radialTree_leaf

/-- info: 'SpectralRandic.lambda1_radialTree_le_two_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lambda1_radialTree_le_two_sqrt

/-- info: 'SpectralRandic.randic_radialTree_ge_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms randic_radialTree_ge_leaves

/-- info: 'SpectralRandic.lambda1_radialTree_4_26_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lambda1_radialTree_4_26_eq

/-- info: 'SpectralRandic.table1_conj38_counterexample_rad4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_counterexample_rad4

/-- info: 'SpectralRandic.table1_conj38_tree_counterexample_rad3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_tree_counterexample_rad3

/-- info: 'SpectralRandic.table1_conj38_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_refuted

/--
info: 'SpectralRandic.table1_conj38_tendsto_atTop_for_all_rad_ge_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms table1_conj38_tendsto_atTop_for_all_rad_ge_three

/-- info: 'SpectralRandic.table1_conj38_unbounded_for_all_rad_ge_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_unbounded_for_all_rad_ge_three

/-- info: 'SpectralRandic.table1_conj39_tree_counterexample_rad3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_tree_counterexample_rad3

/--
info: 'SpectralRandic.table1_conj39_trees_tendsto_atTop_for_all_rad_ge_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms table1_conj39_trees_tendsto_atTop_for_all_rad_ge_three

/--
info: 'SpectralRandic.table1_conj39_trees_unbounded_for_all_rad_ge_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms table1_conj39_trees_unbounded_for_all_rad_ge_three

/-- info: 'SpectralRandic.connected_siblingMatchedRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms connected_siblingMatchedRadial

/-- info: 'SpectralRandic.rad_siblingMatchedRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rad_siblingMatchedRadial

/-- info: 'SpectralRandic.degree_siblingMatchedRadial_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms degree_siblingMatchedRadial_root

/-- info: 'SpectralRandic.degree_siblingMatchedRadial_layer1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms degree_siblingMatchedRadial_layer1

/-- info: 'SpectralRandic.degree_siblingMatchedRadial_layer2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms degree_siblingMatchedRadial_layer2

/-- info: 'SpectralRandic.randic_siblingMatchedRadial_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms randic_siblingMatchedRadial_ge

/-- info: 'SpectralRandic.lambda1_siblingMatchedRadial_le_of_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lambda1_siblingMatchedRadial_le_of_quotient

/-- info: 'SpectralRandic.table1_conj39_counterexample_rad2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_counterexample_rad2

/-- info: 'SpectralRandic.table1_conj39_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_refuted

/-- info: 'SpectralRandic.table1_conj39_tendsto_atTop_rad_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_tendsto_atTop_rad_two

/-- info: 'SpectralRandic.table1_conj39_unbounded_rad_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_unbounded_rad_two

end SpectralRandic
