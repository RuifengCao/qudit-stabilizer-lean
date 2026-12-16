module

public import M1Lean

/-!
# Axiom Audit for `M1Lean`

Run `lake env lean M1Lean/Axioms.lean` to inspect the exact kernel axiom dependencies of all
headline theorems in the `M1Lean` formalization. Every theorem must depend solely on subsets of
the three standard Lean 4 / Mathlib axioms `{propext, Classical.choice, Quot.sound}` (with zero
`sorryAx`, zero custom axioms, and zero `Lean.ofReduceBool` / `Lean.trustCompiler`).
-/

-- Foundation & Core Polymatroid / Separation Theorems
#print axioms M1Lean.cor2_divisibility
#print axioms M1Lean.subgroup_has_common_information
#print axioms M1Lean.prop3_nine_inequalities_blind
#print axioms M1Lean.thm5_five_party_strict_separation
#print axioms M1Lean.lemma1_LB2_odd
#print axioms M1Lean.lemma1_LA2_two_torsion
#print axioms M1Lean.lemma5_1_transfer
#print axioms M1Lean.f9_nonneg_of_odd
#print axioms M1Lean.thm2_six_party_odd_excludes_fano
#print axioms M1Lean.prop4_f12_qubit_valid_and_separates_nonFano
#print axioms M1Lean.lemma10_1_fano_odd_qss
#print axioms M1Lean.lemma10_4_ag32_two_torsion
#print axioms M1Lean.lemma10_4_r8_odd_card

-- Stabilizer / CSS / Subgroup Dictionary (Supplementary Note 1, Proposition 2, Corollary 3)
#print axioms M1Lean.lemma1_3_proj_vs_sum
#print axioms M1Lean.lemma1_4_stab_lift
#print axioms M1Lean.lemma1_5_css_entropy
#print axioms M1Lean.lemma1_6_subgroup_realize_code
#print axioms M1Lean.prop2_dictionary_reduction
#print axioms M1Lean.cor_doubling_css
#print axioms M1Lean.lemma1_7_dual_preserves_rank
#print axioms M1Lean.cor3_balanced_inequalities

-- General t >= 2 Lemma 1, Exponent-t^a Lemma 6.6, and J - I Evaluation (Supplementary Note 3)
#print axioms M1Lean.lemma1_LB_general
#print axioms M1Lean.lemma6_6_LA_exp
#print axioms M1Lean.lemma1_LA_general
#print axioms M1Lean.lemmaC2_LB_star
#print axioms M1Lean.lemmaC2_LA_star
#print axioms M1Lean.jiConfig_eval

-- Powers of Two Chain & Seven-Point Reverse Separation (Theorems 3 & 6)
#print axioms M1Lean.thm6_f_a_valid
#print axioms M1Lean.thm3_seven_point_reverse
#print axioms M1Lean.thm6_twopower_chain

-- Divisibility Poset, Sandwich, Generalized Cube Codes & Galois Qudits (Theorems 4 & 7, Prop. 5)
#print axioms M1Lean.cor_divisibility_stab
#print axioms M1Lean.lemma4_1_doubled_code
#print axioms M1Lean.prop5_sandwich
#print axioms M1Lean.lemma4_2_cube_selfdual
#print axioms M1Lean.prop4_4_cube_onecut
#print axioms M1Lean.prop4_5_galois_qudits
#print axioms M1Lean.thm7_primes_incomparable
#print axioms M1Lean.thm4_divisibility_poset

-- Four-Party Stabilizer Cone Collapse (Proposition 6)
#print axioms M1Lean.subgroup_cond_ingleton
#print axioms M1Lean.prop6_four_party_collapse

-- 1,020 Forcing Certificates & Ideal Stabilizer QSS Dichotomy (Lemma 10.3 & Proposition 1(iv))
#print axioms M1Lean.lemma10_3_forcing_ag32
#print axioms M1Lean.lemma10_3_forcing_r8
#print axioms M1Lean.prop1_iv_ideal_stabilizer_qss

-- Layer-3 Algebraic & Clifford Core (Supplementary Lemmas 10.6 & 10.7, Steane Clifford Uniqueness)
#print axioms M1Lean.Layer3.step6_ag32_closure
#print axioms M1Lean.Layer3.step6_r8_closure
#print axioms M1Lean.Layer3.lemma10_6_nice_error_basis
#print axioms M1Lean.Layer3.lemma10_7_symplectic_basis
#print axioms M1Lean.Layer3.pauliW2_isNiceErrorBasis
#print axioms M1Lean.Layer3.steane_gl2_symplectic_clifford_uniqueness

-- Operator Rigidity: Von Neumann SSA Equality, GHZ Rigidity, General Weyl Basis, Theorem 1 & Corollary 1
#print axioms M1Lean.Quantum.vnEntropy_ssa
#print axioms M1Lean.Quantum.ssa_eq_of_flat_middle
#print axioms M1Lean.Quantum.vnEntropy_marginal_submod
#print axioms M1Lean.Quantum.vnEntropy_marginal_araki_lieb
#print axioms M1Lean.Quantum.simul_diag_commuting_hermitian
#print axioms M1Lean.Quantum.simul_diag_commuting_unitaries
#print axioms M1Lean.Quantum.lemma10_5_ghz_rigidity
#print axioms M1Lean.OperatorRigidity.lemma10_6_commuting_unitary_basis
#print axioms M1Lean.OperatorRigidity.lemma10_7_general_symplectic_basis
#print axioms M1Lean.OperatorRigidity.step5_weyl_local_unitary
#print axioms M1Lean.thm1_entropic_rigidity
#print axioms M1Lean.thm1_ideal_qss_rigidity
#print axioms M1Lean.thm1_erasure_code_rigidity
#print axioms M1Lean.cor1_steane_code_uniqueness
