# qudit-stabilizer-lean (`M1Lean`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25266178.svg)](https://doi.org/10.5281/zenodo.25266178)

Machine-checked, pure-kernel Lean 4 formalization accompanying the paper:

> **Arithmetic of qudit dimensions governs erasure correction on the Fano plane and stabilizer-state entanglement**  
> Xidan Song and Ruifeng Cao  
> Preprint: [arXiv:2610.18905](https://arxiv.org/abs/2610.18905) (`v2`, DOI: [10.48550/arXiv.2610.18905](https://doi.org/10.48550/arXiv.2610.18905))  
> Companion data & exact certificate archive: [RuifengCao/quantum-linear-rank-cone](https://github.com/RuifengCao/quantum-linear-rank-cone) (Release `R48`, Zenodo DOI: [10.5281/zenodo.23841282](https://doi.org/10.5281/zenodo.23841282))  
> Zenodo archival deposit (this formalization, Release `v1.0.0`): [10.5281/zenodo.25266178](https://doi.org/10.5281/zenodo.25266178) (all-versions concept DOI: [10.5281/zenodo.25266177](https://doi.org/10.5281/zenodo.25266177))

## Verification Guarantees

- **Toolchain & Dependencies**: Pure `Lean 4` (`v4.36.0`) + standard `Mathlib` (`v4.36.0`), with **zero third-party Lean packages**.
- **Scale & Completeness**: `31` Lean files (`29` library modules under `M1Lean/`, plus root `M1Lean.lean` and axiom audit `M1Lean/Axioms.lean`), `54,605` total lines of Lean 4 code.
- **Zero Proof Escapes**: `0 sorry`, `0 admit`, `0` custom `axiom`, `0 native_decide`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, and `0 unsafe`.
- **Kernel Axiom Audit**: Every one of the `63` headline theorems listed in [M1Lean/Axioms.lean](M1Lean/Axioms.lean) depends solely on subsets of Lean's three foundational axioms `{propext, Classical.choice, Quot.sound}`.

## Paper-to-Lean Theorem Map (`63` Audited Headline Theorems)

`M1Lean` provides end-to-end formal proofs of all main theorems, corollaries, propositions, and supplementary theory of [arXiv:2610.18905v2](https://arxiv.org/abs/2610.18905):
- **Main Theorems & Corollaries**: Theorems 1, 2, 3, 4, 5, 6, 7 and Corollaries 1, 2, 3 (including both forward operator rigidity and converse CSS / erasure-recovery constructions for Theorem 1, and local-unitary uniqueness of Steane's `[[7, 1, 3]]` code for Corollary 1).
- **Main Propositions**: Proposition 1(iv) and Propositions 2, 3, 4, 5, 6.
- **Supplementary Theory & Certificates**: Supplementary Lemmas 1.1–1.7, 4.1–4.3, Propositions 4.4–4.5, Lemma 5.1, Lemmas 6.1–6.6, Lemma 10.1, Lemma 10.3 (all `1,020` exact rational forcing certificates), Lemma 10.4, Lemma 10.5 (four-party GHZ entropic rigidity), Lemma 10.6, and Lemma 10.7, together with finite-dimensional von Neumann strong subadditivity and flat-middle equality factorization.

| Module(s) | Audited Headline Theorem(s) | Reference in `arXiv:2610.18905v2` |
|---|---|---|
| [M1Lean/Polymatroid.lean](M1Lean/Polymatroid.lean) | `subgroup_has_common_information`, `cor2_divisibility` | Polymatroid lifts, self-duality, exact modular law, Corollary 2 |
| [M1Lean/DictionaryCSS.lean](M1Lean/DictionaryCSS.lean) | `lemma1_3_proj_vs_sum`, `lemma1_4_stab_lift`, `lemma1_5_css_entropy`, `lemma1_6_subgroup_realize_code`, `prop2_dictionary_reduction`, `cor_doubling_css`, `lemma1_7_dual_preserves_rank`, `cor3_balanced_inequalities` | Supplementary Note 1 (Lemmas 1.1–1.7), Proposition 2, Doubling Corollary, Corollary 3 |
| [M1Lean/Blindness.lean](M1Lean/Blindness.lean) | `prop3_nine_inequalities_blind` | Proposition 3 & Supplementary Note 4 (all 9 classical inequalities across all 5,040 relabelings) |
| [M1Lean/FivePartyGap.lean](M1Lean/FivePartyGap.lean) | `thm5_five_party_strict_separation` | Theorem 5 (`Stab_5 ⊂≠ QLR_5`: `witnessR ∈ QLR_5`, 30×30 extreme-ray certificate, 26-term Shannon CI exclusion `(★)`) |
| [M1Lean/AbelianJI.lean](M1Lean/AbelianJI.lean) | `lemma1_LB2_odd`, `lemma1_LA2_two_torsion` | Lemma 1 at `t = 2, M = 3` (`LB_2` for odd-order groups, `LA_2` for 2-torsion groups) |
| [M1Lean/GeneralLemma1.lean](M1Lean/GeneralLemma1.lean) | `lemma1_LB_general`, `lemma6_6_LA_exp`, `lemma1_LA_general`, `lemmaC2_LB_star`, `lemmaC2_LA_star`, `jiConfig_eval` | Supplementary Note 3 (arbitrary `t ≥ 2` Lemma 1, Lemma C.2, `J - I` evaluation) & Lemma 6.6 |
| [M1Lean/TransferF9.lean](M1Lean/TransferF9.lean) | `lemma5_1_transfer`, `f9_nonneg_of_odd`, `thm2_six_party_odd_excludes_fano` | Supplementary Lemma 5.1, exact 67-term inequality `f_9`, Theorem 2 (`Stab_6(Z_2) ⊄ Stab_6(Z_d)` for odd `d`) |
| [M1Lean/SymplecticF12.lean](M1Lean/SymplecticF12.lean) | `prop4_f12_qubit_valid_and_separates_nonFano` | Proposition 4 & Theorem 3 core (Lemmas 6.1–6.5 over `GF(2)`, exact 31-term `f_12`, `f_12(S_NF) = -1`) |
| [M1Lean/TwoPowerChain.lean](M1Lean/TwoPowerChain.lean) | `thm6_f_a_valid`, `thm3_seven_point_reverse`, `thm6_twopower_chain` | Theorems 3 (`Stab_n(Z_d) ⊄ Stab_n(Z_2)`, `d ≥ 3, n ≥ 6`) & 6 (`Stab_n(Z_d) ⊆ Stab_n(Z_{2^a}) ↔ d ∣ 2^a`) |
| [M1Lean/DivisibilityPoset.lean](M1Lean/DivisibilityPoset.lean) | `cor_divisibility_stab`, `lemma4_1_doubled_code`, `prop5_sandwich`, `lemma4_2_cube_selfdual`, `prop4_4_cube_onecut`, `prop4_5_galois_qudits`, `thm7_primes_incomparable`, `thm4_divisibility_poset` | Theorems 4 & 7, Proposition 5, Supplementary Note 4 (Lemmas 4.1–4.3, Propositions 4.4–4.5) |
| [M1Lean/FourPartyConeData.lean](M1Lean/FourPartyConeData.lean), [FourPartyDD01.lean](M1Lean/FourPartyDD01.lean), [FourPartyDD02.lean](M1Lean/FourPartyDD02.lean), [FourPartyDD03.lean](M1Lean/FourPartyDD03.lean), [FourPartyCone.lean](M1Lean/FourPartyCone.lean) | `subgroup_cond_ingleton`, `prop6_four_party_collapse` | Proposition 6 (`Stab_4(Z_d) = C_4` for every `d ≥ 2`: 70 facets, 55-step double description, 46 unimodular Smith-certified graph states) |
| [M1Lean/AbelianPhaseSpace.lean](M1Lean/AbelianPhaseSpace.lean) | `lemma10_1_fano_odd_qss`, `lemma10_4_ag32_two_torsion`, `lemma10_4_r8_odd_card` | Supplementary Lemmas 10.1 (`fano-odd` 4/3 bound) & 10.4 (`AG(3,2)` 2-torsion vs `R_8` odd-order dichotomy) |
| [M1Lean/ForcingCore.lean](M1Lean/ForcingCore.lean), [ForcingBatch01.lean](M1Lean/ForcingBatch01.lean)–[04.lean](M1Lean/ForcingBatch04.lean), [CubeSmith255.lean](M1Lean/CubeSmith255.lean), [ForcingCerts1020.lean](M1Lean/ForcingCerts1020.lean) | `lemma10_3_forcing_ag32`, `lemma10_3_forcing_r8`, `prop1_iv_ideal_stabilizer_qss` | Supplementary Lemma 10.3 (all 1,020 forcing certificates), 255-subset cube Smith certificates, Proposition 1(iv) (ideal `Z_d`-stabilizer QSS dichotomy for `Γ_F` and `Γ_NF`) |
| [M1Lean/Layer3Spec.lean](M1Lean/Layer3Spec.lean), [M1Lean/Layer3NiceBasis.lean](M1Lean/Layer3NiceBasis.lean) | `step6_ag32_closure`, `step6_r8_closure`, `lemma10_6_nice_error_basis`, `lemma10_7_symplectic_basis`, `pauliW2_isNiceErrorBasis`, `steane_gl2_symplectic_clifford_uniqueness` | Supplementary Lemmas 10.6–10.7 algebraic/Clifford core (Knill nice error basis bicharacter, symplectic basis, `GL(2, GF(2))` single-qubit Clifford uniqueness, Step-6 closure) |
| [M1Lean/QuantumEntropySSA.lean](M1Lean/QuantumEntropySSA.lean) | `vnEntropy_ssa`, `ssa_eq_of_flat_middle`, `vnEntropy_marginal_submod`, `vnEntropy_marginal_araki_lieb`, `simul_diag_commuting_hermitian`, `simul_diag_commuting_unitaries` | Finite-dimensional von Neumann strong subadditivity (Lieb–Ruskai), flat-middle SSA equality factorization, marginal submodularity & Araki–Lieb, simultaneous unitary diagonalization |
| [M1Lean/Lemma10_5_GHZ.lean](M1Lean/Lemma10_5_GHZ.lean) | `lemma10_5_ghz_rigidity` | Supplementary Lemma 10.5 (four-party GHZ entropic rigidity, local-unitary GHZ equivalence, and stabilizer projection) |
| [M1Lean/OperatorWeylSymp.lean](M1Lean/OperatorWeylSymp.lean) | `lemma10_6_commuting_unitary_basis`, `lemma10_7_general_symplectic_basis`, `step5_weyl_local_unitary` | Supplementary Lemmas 10.6(a)–(b), Lemma 10.7 general prime-power symplectic decomposition, and Step 5 local multi-qudit Weyl unitary normal form |
| [M1Lean/Theorem1Rigidity.lean](M1Lean/Theorem1Rigidity.lean) | `thm1_entropic_rigidity`, `thm1_ideal_qss_rigidity`, `thm1_erasure_code_rigidity`, `cor1_steane_code_uniqueness` | Theorem 1 (entropic, ideal QSS, and 7-qudit erasure-code rigidity for `Γ_F` and `Γ_NF`, forward + converse) & Corollary 1 (local-unitary uniqueness of Steane's `[[7, 1, 3]]` code at `D = 2`) |

## Building and Auditing

Install [elan](https://github.com/leanprover/elan) (which automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`), then run:

```bash
# Optional: fetch prebuilt Mathlib oleans for faster compilation
lake exe cache get

# 1. Build all 29 library modules inside the pure Lean 4 kernel
lake build

# 2. Audit exact axiom dependencies of all 63 headline theorems
lake env lean M1Lean/Axioms.lean

# 3. Verify zero proof escapes (sorry / admit / axiom / native_decide / unsafe)
python3 scripts/check_no_sorry.py
```

Expected verification criteria:
1. `lake build` exits with code `0`, `0` errors, and `0` warnings.
2. `lake env lean M1Lean/Axioms.lean` reports only subsets of `{propext, Classical.choice, Quot.sound}` for all `63` headline theorems.
3. `python3 scripts/check_no_sorry.py` prints `check_no_sorry PASSED`.

## Citation

If you use this formalization, please cite both the paper and this repository (see [CITATION.cff](CITATION.cff)):

```bibtex
@misc{SongCao2026FanoErasure,
  author        = {Xidan Song and Ruifeng Cao},
  title         = {Arithmetic of qudit dimensions governs erasure correction on the Fano plane and stabilizer-state entanglement},
  year          = {2026},
  eprint        = {2610.18905},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph},
  doi           = {10.48550/arXiv.2610.18905}
}

@software{CaoSong2026M1Lean,
  author    = {Ruifeng Cao and Xidan Song},
  title     = {qudit-stabilizer-lean: Pure-kernel Lean 4 formalization of qudit stabilizer entropy cones and Fano-plane erasure-code rigidity},
  version   = {v1.0.0},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25266178},
  url       = {https://github.com/RuifengCao/qudit-stabilizer-lean}
}
```

## License

MIT License (see [LICENSE](LICENSE)).
