module

public import SpectralRandic.RadialPhaseTransitions

@[expose] public section

/-!
# Machine-Checked Axiom Audit for All Main Theorems and Conjecture Resolutions

This module verifies via `#guard_msgs in #print axioms` that every main theorem, general bound,
equality characterization, and counterexample resolution in `SpectralRandic` depends exclusively on
Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero**
`sorry`, **zero** custom axioms, and **zero** unproved external hypotheses.
-/

namespace SpectralRandic

-- 1. Unconditional Doubly Nonnegative Edge-Root & Square-Energy Theorems

/-- info: 'SpectralRandic.doublyNonnegative_edgeRoot_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms doublyNonnegative_edgeRoot_sq_le

/-- info: 'SpectralRandic.n_sub_one_le_posSqEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms n_sub_one_le_posSqEnergy

/-- info: 'SpectralRandic.n_sub_one_le_negSqEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms n_sub_one_le_negSqEnergy

/-- info: 'SpectralRandic.n_sub_one_le_min_sqEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms n_sub_one_le_min_sqEnergy

-- 2. Erdős–Saks–Sós Induced-Path Theorem, Rank Bounds, and Theorem A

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

-- 3. Unconditional Conjecture S, AutoGraphiX #643, and Theorem B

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

-- 4. Resolutions & Equality Characterizations of Table 1 Conjectures #4, #6, #7, #8, #9, #29, #37

/-- info: 'SpectralRandic.table1_conj4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj4

/-- info: 'SpectralRandic.table1_conj4_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj4_eq_iff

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

/-- info: 'SpectralRandic.table1_conj29_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj29_strict

/-- info: 'SpectralRandic.table1_conj29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj29

/-- info: 'SpectralRandic.table1_conj37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj37

/-- info: 'SpectralRandic.table1_conj37_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj37_eq_iff

-- 5. Sharp Phase-Transition Positive Regimes & Refutations of Table 1 Conjectures #38 and #39

/-- info: 'SpectralRandic.table1_conj38_of_rad_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_of_rad_le_two

/-- info: 'SpectralRandic.table1_conj38_rad_le_two_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_rad_le_two_eq_iff

/-- info: 'SpectralRandic.table1_conj38_counterexample_rad4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_counterexample_rad4

/-- info: 'SpectralRandic.table1_conj38_tree_counterexample_rad3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_tree_counterexample_rad3

/-- info: 'SpectralRandic.table1_conj38_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_refuted

/-- info: 'SpectralRandic.table1_conj38_unbounded_for_all_rad_ge_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj38_unbounded_for_all_rad_ge_three

/-- info: 'SpectralRandic.table1_conj39_of_rad_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_of_rad_eq_one

/-- info: 'SpectralRandic.table1_conj39_of_tree_rad_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_of_tree_rad_two

/-- info: 'SpectralRandic.table1_conj39_counterexample_rad2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_counterexample_rad2

/-- info: 'SpectralRandic.table1_conj39_tree_counterexample_rad3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_tree_counterexample_rad3

/-- info: 'SpectralRandic.table1_conj39_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_refuted

/-- info: 'SpectralRandic.table1_conj39_unbounded_rad_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table1_conj39_unbounded_rad_two

/--
info: 'SpectralRandic.table1_conj39_trees_unbounded_for_all_rad_ge_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms table1_conj39_trees_unbounded_for_all_rad_ge_three

end SpectralRandic
