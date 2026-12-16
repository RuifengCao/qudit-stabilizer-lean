module

public import M1Lean.Lemma10_5_GHZ
public import M1Lean.Layer3NiceBasis
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.GroupTheory.Sylow

/-!
# Operator Nice Bases, General Symplectic Decomposition, and Multi-Qudit Weyl Operators

This module formalizes Supplementary Lemmas 10.6(a)-(b), Supplementary Lemma 10.7 (general finite
abelian prime-power symplectic decomposition), primary factor uniqueness, and the Step 5 local
Weyl unitary theorem of M1 Theorem 1 (`appK_qss.tex` lines 225-268):

1. `lemma10_6_part_a` and `lemma10_6_commuting_unitary_basis`: any `D^2` pairwise Hilbert-Schmidt
   orthogonal unitaries on `ℂ^D` (`D ≥ 2`) that commute up to scalars span `M_D(ℂ)`, satisfy
   uniqueness of common conjugation eigenvectors, and induce an abelian group structure making the
   normalized family a Knill nice error basis with a nondegenerate alternating commutator form `β`.
2. `lemma10_7_general_symplectic_basis`: every finite abelian group `G` equipped with a
   nondegenerate alternating bicharacter `β` decomposes symplectically as
   `G ≃+ ⨁_{i : Fin J} (ZMod (q i) × ZMod (q i))` with prime powers `q i` (`2 ≤ q i`) and
   primitive `(q i)`-th roots of unity `ζ i`, and `|G| = (∏ i, q i)^2`.
3. `prime_pow_sq_factors_unique`: the prime-power local dimensions `q i` are uniquely determined
   by the abstract group `G` up to permutation.
4. `multiWeyl` and `step5_weyl_local_unitary`: direct Artin-Wedderburn-free construction (via
   `Quantum.simul_diag_commuting_unitaries`) of the local unitary `T` conjugating any Heisenberg-Weyl
   generator family `{u i, w i}` onto standard multi-qudit Weyl operators `multiWeyl q ζ`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace M1Lean.OperatorRigidity

/-! ## 1. Supplementary Lemma 10.6(a)-(b): Commuting Unitary Bases -/

section Lemma10_6

private lemma unitary_mul_conj_eq_one {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) : U * Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conj_mul_eq_one {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) : Uᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hU

/-- Any `D^2` Hilbert-Schmidt orthogonal unitaries on `ℂ^D` form an orthonormal basis of `M_D(ℂ)`:
every `X : Matrix (Fin D) (Fin D) ℂ` expands as `∑ j, ((D : ℂ)⁻¹ * Tr((U j)ᴴ * X)) • U j`. -/
theorem hs_orth_unitary_basis_expand {D : ℕ} (hD : 0 < D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = D ^ 2)
    (U : ι → Matrix (Fin D) (Fin D) ℂ)
    (hU_orth : ∀ j k : ι, Matrix.trace ((U j)ᴴ * U k) = if j = k then (D : ℂ) else 0)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    X = ∑ j : ι, (((D : ℂ)⁻¹ * Matrix.trace ((U j)ᴴ * X))) • U j := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hcard_prod : Fintype.card (Fin D × Fin D) = Fintype.card ι := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard, sq]
  let eI : (Fin D × Fin D) ≃ ι := Fintype.equivOfCardEq hcard_prod
  let s : ℂ := (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ)
  have hs_sq : star s * s = (D : ℂ)⁻¹ := by
    dsimp only [s]
    rw [Complex.star_def, Complex.conj_ofReal]
    have h1 : (Real.sqrt (D : ℝ))⁻¹ * (Real.sqrt (D : ℝ))⁻¹ = (D : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hD_pos.le]
    have h2 : (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) = (((D : ℝ)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast h1
    simpa using h2
  let W : Matrix ι ι ℂ := Matrix.of fun p j => s * U j (eI.symm p).1 (eI.symm p).2
  have hWL : Wᴴ * W = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, W, Matrix.of_apply,
      star_mul']
    have hsum : (∑ p : ι, star s * star (U j (eI.symm p).1 (eI.symm p).2) * (s * U k (eI.symm p).1 (eI.symm p).2)) =
        (star s * s) * Matrix.trace ((U j)ᴴ * U k) := by
      rw [← Equiv.sum_comp eI (fun p => star s * star (U j (eI.symm p).1 (eI.symm p).2) *
        (s * U k (eI.symm p).1 (eI.symm p).2))]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, hs_sq, hU_orth j k]
    by_cases hjk : j = k
    · simp [hjk, inv_mul_cancel₀ hD_ne]
    · simp [hjk]
  have hWR : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hWL)
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hcomp : ∀ r' c' : Fin D,
      (∑ j : ι, (D : ℂ)⁻¹ * (U j r c * star (U j r' c'))) = if r = r' ∧ c = c' then 1 else 0 := by
    intro r' c'
    have h := congrFun (congrFun hWR (eI (r, c))) (eI (r', c'))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, W, Matrix.of_apply,
      Equiv.symm_apply_apply, star_mul'] at h
    have heq_iff : (eI (r, c) = eI (r', c')) ↔ (r = r' ∧ c = c') := by
      rw [eI.injective.eq_iff, Prod.mk.injEq]
    simp only [heq_iff] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc (D : ℂ)⁻¹ * (U j r c * star (U j r' c'))
        = (star s * s) * (U j r c * star (U j r' c')) := by rw [hs_sq]
      _ = s * U j r c * (star s * star (U j r' c')) := by ring
  calc X r c
      = ∑ r' : Fin D, ∑ c' : Fin D, (if r = r' ∧ c = c' then (1 : ℂ) else 0) * X r' c' := by
        symm
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro c' _ hc'; simp [Ne.symm hc']
          · intro hm; exact absurd (Finset.mem_univ c) hm
        · intro r' _ hr'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
        · intro hm; exact absurd (Finset.mem_univ r) hm
    _ = ∑ r' : Fin D, ∑ c' : Fin D, (∑ j : ι, (D : ℂ)⁻¹ * (U j r c * star (U j r' c'))) * X r' c' := by
        refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun c' _ => by rw [hcomp r' c']
    _ = ∑ j : ι, (D : ℂ)⁻¹ * Matrix.trace ((U j)ᴴ * X) * U j r c := by
        simp_rw [Finset.sum_mul]
        calc ∑ r', ∑ c', ∑ j, (D : ℂ)⁻¹ * (U j r c * star (U j r' c')) * X r' c'
            = ∑ r', ∑ j, ∑ c', (D : ℂ)⁻¹ * (U j r c * star (U j r' c')) * X r' c' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ r', ∑ c', (D : ℂ)⁻¹ * (U j r c * star (U j r' c')) * X r' c' := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun c' _ => by ring

/-- Any matrix commuting with every member of an HS-orthogonal unitary basis of size `D^2` is a
scalar multiple of the identity. -/
theorem commutes_all_unitary_basis_eq_smul_one {D : ℕ} (hD : 0 < D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = D ^ 2)
    (U : ι → Matrix (Fin D) (Fin D) ℂ)
    (hU_orth : ∀ j k : ι, Matrix.trace ((U j)ᴴ * U k) = if j = k then (D : ℂ) else 0)
    {Z : Matrix (Fin D) (Fin D) ℂ} (hcomm : ∀ j : ι, U j * Z = Z * U j) :
    ∃ α : ℂ, Z = α • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  have hall : ∀ X : Matrix (Fin D) (Fin D) ℂ, X * Z = Z * X := by
    intro X
    rw [hs_orth_unitary_basis_expand hD hcard U hU_orth X]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [hcomm j]
  let i0 : Fin D := ⟨0, hD⟩
  refine ⟨Z i0 i0, ?_⟩
  ext r c
  let E : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun a b => if a = i0 ∧ b = r then 1 else 0
  have hEZ := congrFun (congrFun (hall E) i0) c
  simp only [Matrix.mul_apply, E, Matrix.of_apply, true_and] at hEZ
  have hL : (∑ k : Fin D, (if k = r then (1 : ℂ) else 0) * Z k c) = Z r c := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  have hR : (∑ k : Fin D, Z i0 k * (if k = i0 ∧ c = r then (1 : ℂ) else 0)) =
      if r = c then Z i0 i0 else 0 := by
    rw [Finset.sum_eq_single i0]
    · by_cases hrc : r = c <;> simp [hrc, Ne.symm]
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ i0) hm
  rw [hL, hR] at hEZ
  by_cases hrc : r = c
  · subst hrc; simpa using hEZ
  · simp [hEZ, hrc]

/-- **M1 Supplementary Lemma 10.6(a) (`lemma10_6_part_a`)**:
If `{U j | j : ι}` (`|ι| = D^2`) are HS-orthogonal unitaries with `U k * U l * (U k)ᴴ = β k l • U l`,
then any nonzero `Y` satisfying `U k * Y * (U k)ᴴ = lam k • Y` for all `k` is a nonzero scalar
multiple of a unique `U l`, with `β k l = lam k` for all `k`. -/
theorem lemma10_6_part_a {D : ℕ} (hD : 0 < D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = D ^ 2)
    (U : ι → Matrix (Fin D) (Fin D) ℂ)
    (hU_unit : ∀ j : ι, U j ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hU_orth : ∀ j k : ι, Matrix.trace ((U j)ᴴ * U k) = if j = k then (D : ℂ) else 0)
    (β : ι → ι → ℂ)
    (hβ_comm : ∀ k l : ι, U k * U l * (U k)ᴴ = β k l • U l)
    {Y : Matrix (Fin D) (Fin D) ℂ} (hY_ne : Y ≠ 0)
    {lam : ι → ℂ} (hY_eig : ∀ k : ι, U k * Y * (U k)ᴴ = lam k • Y) :
    ∃! l : ι, ∃ c : ℂ, c ≠ 0 ∧ Y = c • U l ∧ ∀ k : ι, β k l = lam k := by
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  let coeff : ι → ℂ := fun l => (D : ℂ)⁻¹ * Matrix.trace ((U l)ᴴ * Y)
  have hY_exp : Y = ∑ l : ι, coeff l • U l := hs_orth_unitary_basis_expand hD hcard U hU_orth Y
  have hβ_unit : ∀ k l : ι, star (β k l) * β k l = 1 := by
    intro k l
    have h1 : (U k * U l * (U k)ᴴ)ᴴ * (U k * U l * (U k)ᴴ) = 1 := by
      have hm : U k * U l * (U k)ᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ :=
        Submonoid.mul_mem _ (Submonoid.mul_mem _ (hU_unit k) (hU_unit l))
          (Unitary.star_mem (hU_unit k))
      exact unitary_conj_mul_eq_one hm
    rw [hβ_comm k l, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        unitary_conj_mul_eq_one (hU_unit l)] at h1
    have h00 := congrFun (congrFun h1 ⟨0, hD⟩) ⟨0, hD⟩
    simpa using h00
  have hβ_ne : ∀ k l : ι, β k l ≠ 0 := fun k l h0 => by have := hβ_unit k l; simp [h0] at this
  have heig_coeff : ∀ k l : ι, β k l * coeff l = lam k * coeff l := by
    intro k l
    have h1 : Matrix.trace ((U l)ᴴ * (U k * Y * (U k)ᴴ)) = lam k * Matrix.trace ((U l)ᴴ * Y) := by
      rw [hY_eig k, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have h2 : Matrix.trace ((U l)ᴴ * (U k * Y * (U k)ᴴ)) = β k l * Matrix.trace ((U l)ᴴ * Y) := by
      conv_lhs => rw [hY_exp]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      have hterm : ∀ m : ι, Matrix.trace ((U l)ᴴ * (U k * U m * (U k)ᴴ)) =
          if l = m then β k l * (D : ℂ) else 0 := by
        intro m
        rw [hβ_comm k m, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hU_orth l m]
        by_cases hlm : l = m <;> simp [hlm]
      have hsum : (∑ m : ι, coeff m * Matrix.trace ((U l)ᴴ * (U k * U m * (U k)ᴴ))) =
          coeff l * (β k l * (D : ℂ)) := by
        rw [Finset.sum_eq_single l]
        · rw [hterm l]; simp
        · intro m _ hml; rw [hterm m]; simp [Ne.symm hml]
        · intro hm; exact absurd (Finset.mem_univ l) hm
      rw [hsum]
      dsimp only [coeff]
      field_simp [hD_ne]
    have h3 : β k l * Matrix.trace ((U l)ᴴ * Y) = lam k * Matrix.trace ((U l)ᴴ * Y) := h2.symm.trans h1
    dsimp only [coeff]
    calc β k l * ((D : ℂ)⁻¹ * Matrix.trace ((U l)ᴴ * Y))
        = (D : ℂ)⁻¹ * (β k l * Matrix.trace ((U l)ᴴ * Y)) := by ring
      _ = (D : ℂ)⁻¹ * (lam k * Matrix.trace ((U l)ᴴ * Y)) := by rw [h3]
      _ = lam k * ((D : ℂ)⁻¹ * Matrix.trace ((U l)ᴴ * Y)) := by ring
  have hex_l0 : ∃ l0 : ι, coeff l0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hY_ne
    rw [hY_exp]
    exact Finset.sum_eq_zero fun l _ => by simp [hall l]
  rcases hex_l0 with ⟨l0, hl0⟩
  have hlam_eq : ∀ k : ι, β k l0 = lam k := fun k => mul_right_cancel₀ hl0 (heig_coeff k l0)
  have hcoeff_zero : ∀ l : ι, l ≠ l0 → coeff l = 0 := by
    intro l hne
    by_contra hcl
    have hβ_eq : ∀ k : ι, β k l = β k l0 := fun k => (mul_right_cancel₀ hcl (heig_coeff k l)).trans (hlam_eq k).symm
    have hcomm_Z : ∀ k : ι, U k * (U l * (U l0)ᴴ) = (U l * (U l0)ᴴ) * U k := by
      intro k
      have h1 : U k * U l = β k l • (U l * U k) := by
        calc U k * U l = (U k * U l * (U k)ᴴ) * U k := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, unitary_conj_mul_eq_one (hU_unit k), Matrix.mul_one]
          _ = (β k l • U l) * U k := by rw [hβ_comm k l]
          _ = β k l • (U l * U k) := Matrix.smul_mul _ _ _
      have h2 : U k * (U l0)ᴴ = (β k l0)⁻¹ • ((U l0)ᴴ * U k) := by
        have h2a : U k * U l0 = β k l0 • (U l0 * U k) := by
          calc U k * U l0 = (U k * U l0 * (U k)ᴴ) * U k := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, unitary_conj_mul_eq_one (hU_unit k), Matrix.mul_one]
            _ = (β k l0 • U l0) * U k := by rw [hβ_comm k l0]
            _ = β k l0 • (U l0 * U k) := Matrix.smul_mul _ _ _
        calc U k * (U l0)ᴴ
            = (β k l0)⁻¹ • ((U l0)ᴴ * (β k l0 • (U l0 * U k)) * (U l0)ᴴ) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (hβ_ne k l0), one_smul]
              simp only [← Matrix.mul_assoc, unitary_conj_mul_eq_one (hU_unit l0), Matrix.one_mul]
          _ = (β k l0)⁻¹ • ((U l0)ᴴ * (U k * U l0) * (U l0)ᴴ) := by rw [← h2a]
          _ = (β k l0)⁻¹ • ((U l0)ᴴ * U k) := by
              simp only [Matrix.mul_assoc, unitary_mul_conj_eq_one (hU_unit l0), Matrix.mul_one]
      calc U k * (U l * (U l0)ᴴ)
          = (U k * U l) * (U l0)ᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = β k l • (U l * (U k * (U l0)ᴴ)) := by rw [h1, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (β k l * (β k l0)⁻¹) • (U l * (U l0)ᴴ * U k) := by
            rw [h2, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = U l * (U l0)ᴴ * U k := by rw [hβ_eq k, mul_inv_cancel₀ (hβ_ne k l0), one_smul]
    rcases commutes_all_unitary_basis_eq_smul_one hD hcard U hU_orth hcomm_Z with ⟨α, hα⟩
    have hUl : U l = α • U l0 := by
      calc U l = (U l * (U l0)ᴴ) * U l0 := by
            rw [Matrix.mul_assoc, unitary_conj_mul_eq_one (hU_unit l0), Matrix.mul_one]
        _ = (α • 1) * U l0 := by rw [hα]
        _ = α • U l0 := by rw [Matrix.smul_mul, Matrix.one_mul]
    have htr := hU_orth l0 l
    simp only [Ne.symm hne, ↓reduceIte] at htr
    rw [hUl, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, unitary_conj_mul_eq_one (hU_unit l0),
        Matrix.trace_one, Fintype.card_fin] at htr
    have hα0 : α = 0 := (mul_eq_zero.mp htr).resolve_right hD_ne
    rw [hα0, zero_smul] at hUl
    have htr_l := hU_orth l l
    simp only [↓reduceIte, hUl, Matrix.mul_zero, Matrix.trace_zero] at htr_l
    exact hD_ne htr_l.symm
  have hY_eq : Y = coeff l0 • U l0 := by
    rw [hY_exp, Finset.sum_eq_single l0]
    · intro l _ hne; simp [hcoeff_zero l hne]
    · intro hm; exact absurd (Finset.mem_univ l0) hm
  refine ⟨l0, ⟨coeff l0, hl0, hY_eq, hlam_eq⟩, ?_⟩
  rintro l1 ⟨c1, hc1, hY1, _⟩
  by_contra hne
  have htr : Matrix.trace ((U l0)ᴴ * Y) = 0 := by
    rw [hY1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hU_orth l0 l1]
    simp [Ne.symm hne]
  have htr2 : Matrix.trace ((U l0)ᴴ * Y) = coeff l0 * (D : ℂ) := by
    rw [hY_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hU_orth l0 l0]
    simp
  rw [htr2] at htr
  exact mul_ne_zero hl0 hD_ne htr

/-- **M1 Supplementary Lemma 10.6(b) (`lemma10_6_commuting_unitary_basis`)**:
Given `D^2` HS-orthogonal unitaries `{U j | j : ι}` (`D ≥ 2`) satisfying
`U k * U l * (U k)ᴴ = β k l • U l`, there exists an `AddCommGroup` structure on `ι` and a
phase-normalized family `U' : ι → U(D)` (`U' 0 = 1`, each `U' j` a unit-modulus scalar multiple of
`U j`) forming a `Layer3.IsNiceErrorBasis` with nondegenerate alternating bicharacter `β`. -/
theorem lemma10_6_commuting_unitary_basis {D : ℕ} (hD : 2 ≤ D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = D ^ 2)
    (U : ι → Matrix (Fin D) (Fin D) ℂ)
    (hU_unit : ∀ j : ι, U j ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hU_orth : ∀ j k : ι, Matrix.trace ((U j)ᴴ * U k) = if j = k then (D : ℂ) else 0)
    (β : ι → ι → ℂ)
    (hβ_comm : ∀ k l : ι, U k * U l * (U k)ᴴ = β k l • U l) :
    ∃ (instG : AddCommGroup ι) (U' : ι → Matrix (Fin D) (Fin D) ℂ),
      (U' (@Zero.zero ι instG.toZero) = 1) ∧
      (∀ j : ι, ∃ c : ℂ, star c * c = 1 ∧ U' j = c • U j) ∧
      (∀ g h : ι, U' g * U' h = β g h • (U' h * U' g)) ∧
      @Layer3.IsNiceErrorBasis D (Multiplicative ι) (@Multiplicative.group ι instG.toAddGroup) _ _
        (fun g => U' (Multiplicative.toAdd g)) ∧
      @Layer3.IsAltBicharacter ι instG _ β := by
  have hD0 : 0 < D := by omega
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD0.ne'
  have hunit_ne0 : ∀ {M : Matrix (Fin D) (Fin D) ℂ}, M ∈ Matrix.unitaryGroup (Fin D) ℂ → M ≠ 0 := by
    intro M hM h0
    have h1 := congrFun (congrFun (unitary_conj_mul_eq_one hM) ⟨0, hD0⟩) ⟨0, hD0⟩
    simp [h0] at h1
  have hβ_unit : ∀ k l : ι, star (β k l) * β k l = 1 := by
    intro k l
    have h1 := unitary_conj_mul_eq_one
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ (hU_unit k) (hU_unit l)) (Unitary.star_mem (hU_unit k)))
    change (U k * U l * (U k)ᴴ)ᴴ * (U k * U l * (U k)ᴴ) = 1 at h1
    rw [hβ_comm k l, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        unitary_conj_mul_eq_one (hU_unit l)] at h1
    simpa using congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
  have hβ_ne : ∀ k l : ι, β k l ≠ 0 := fun k l h0 => by have := hβ_unit k l; simp [h0] at this
  have hsmul_eq : ∀ {M : Matrix (Fin D) (Fin D) ℂ}, M ∈ Matrix.unitaryGroup (Fin D) ℂ →
      ∀ {c1 c2 : ℂ}, c1 • M = c2 • M → c1 = c2 := by
    intro M hM c1 c2 h
    have h1 := congrArg (Mᴴ * ·) h
    rw [Matrix.mul_smul, Matrix.mul_smul, unitary_conj_mul_eq_one hM] at h1
    simpa using congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
  -- 1. Identity element `e0 : ι` via `1 = c0 • U e0`:
  have h1_eig : ∀ k : ι, U k * (1 : Matrix (Fin D) (Fin D) ℂ) * (U k)ᴴ = (1 : ℂ) • 1 := fun k => by
    rw [Matrix.mul_one, unitary_mul_conj_eq_one (hU_unit k), one_smul]
  have hex0 := lemma10_6_part_a hD0 hcard U hU_unit hU_orth β hβ_comm
    (hunit_ne0 (Submonoid.one_mem _)) h1_eig
  let e0 : ι := Classical.choose hex0
  have he0_spec := (Classical.choose_spec hex0).1
  let c0 : ℂ := Classical.choose he0_spec
  have hc0_spec := Classical.choose_spec he0_spec
  -- 2. Addition `addOp : ι → ι → ι` via `U a * U b = μ a b • U (addOp a b)`:
  have hex_add : ∀ a b : ι, ∃! l : ι, ∃ c : ℂ, c ≠ 0 ∧ U a * U b = c • U l ∧
      ∀ k : ι, β k l = β k a * β k b := by
    intro a b
    refine lemma10_6_part_a hD0 hcard U hU_unit hU_orth β hβ_comm
      (hunit_ne0 (Submonoid.mul_mem _ (hU_unit a) (hU_unit b))) (fun k => ?_)
    calc U k * (U a * U b) * (U k)ᴴ
        = (U k * U a * (U k)ᴴ) * (U k * U b * (U k)ᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (U k)ᴴ (U k), unitary_conj_mul_eq_one (hU_unit k), Matrix.one_mul]
      _ = (β k a • U a) * (β k b • U b) := by rw [hβ_comm k a, hβ_comm k b]
      _ = (β k a * β k b) • (U a * U b) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  let addOp : ι → ι → ι := fun a b => Classical.choose (hex_add a b)
  let μ : ι → ι → ℂ := fun a b => Classical.choose (Classical.choose_spec (hex_add a b)).1
  have hμ_ne : ∀ a b : ι, μ a b ≠ 0 := fun a b =>
    (Classical.choose_spec (Classical.choose_spec (hex_add a b)).1).1
  have hμ_mul : ∀ a b : ι, U a * U b = μ a b • U (addOp a b) := fun a b =>
    (Classical.choose_spec (Classical.choose_spec (hex_add a b)).1).2.1
  -- 3. Negation `negOp : ι → ι` via `(U a)ᴴ = ν a • U (negOp a)`:
  have hex_neg : ∀ a : ι, ∃! l : ι, ∃ c : ℂ, c ≠ 0 ∧ (U a)ᴴ = c • U l ∧
      ∀ k : ι, β k l = (β k a)⁻¹ := by
    intro a
    refine lemma10_6_part_a hD0 hcard U hU_unit hU_orth β hβ_comm
      (hunit_ne0 (Unitary.star_mem (hU_unit a))) (fun k => ?_)
    have h1 := congrArg Matrix.conjTranspose (hβ_comm k a)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.mul_assoc] at h1
    have hstar : star (β k a) = (β k a)⁻¹ := by
      have h := hβ_unit k a
      exact eq_inv_of_mul_eq_one_left h
    rw [hstar] at h1
    simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h1
  let negOp : ι → ι := fun a => Classical.choose (hex_neg a)
  let ν : ι → ℂ := fun a => Classical.choose (Classical.choose_spec (hex_neg a)).1
  have hν_ne : ∀ a : ι, ν a ≠ 0 := fun a =>
    (Classical.choose_spec (Classical.choose_spec (hex_neg a)).1).1
  have hν_conj : ∀ a : ι, (U a)ᴴ = ν a • U (negOp a) := fun a =>
    (Classical.choose_spec (Classical.choose_spec (hex_neg a)).1).2.1
  -- Helper: if `c1 • U i = c2 • U j` with `c1 ≠ 0`, then `i = j`:
  have hidx_eq : ∀ {i j : ι} {c1 c2 : ℂ}, c1 ≠ 0 → c1 • U i = c2 • U j → i = j := by
    intro i j c1 c2 hc1 h
    by_contra hne
    have htr := congrArg (fun M => Matrix.trace ((U i)ᴴ * M)) h
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hU_orth i i, hU_orth i j,
      ↓reduceIte, hne, mul_zero] at htr
    exact mul_ne_zero hc1 hD_ne htr
  -- Verify `AddCommGroup` axioms for `(ι, addOp, e0, negOp)`:
  have hadd_assoc : ∀ a b c : ι, addOp (addOp a b) c = addOp a (addOp b c) := by
    intro a b c
    have h1 : (μ a b * μ (addOp a b) c) • U (addOp (addOp a b) c) =
        (μ b c * μ a (addOp b c)) • U (addOp a (addOp b c)) := by
      calc _ = μ a b • (U (addOp a b) * U c) := by rw [hμ_mul (addOp a b) c, smul_smul]
        _ = (U a * U b) * U c := by rw [← Matrix.smul_mul, ← hμ_mul a b]
        _ = U a * (U b * U c) := Matrix.mul_assoc _ _ _
        _ = U a * (μ b c • U (addOp b c)) := by rw [hμ_mul b c]
        _ = (μ b c * μ a (addOp b c)) • U (addOp a (addOp b c)) := by
            rw [Matrix.mul_smul, hμ_mul a (addOp b c), smul_smul]
    exact hidx_eq (mul_ne_zero (hμ_ne a b) (hμ_ne (addOp a b) c)) h1
  have hzero_add : ∀ a : ι, addOp e0 a = a := by
    intro a
    have h1 : (c0 * μ e0 a) • U (addOp e0 a) = (1 : ℂ) • U a := by
      calc _ = (c0 • U e0) * U a := by rw [Matrix.smul_mul, hμ_mul e0 a, smul_smul]
        _ = 1 * U a := by rw [← hc0_spec.2.1]
        _ = (1 : ℂ) • U a := by rw [Matrix.one_mul, one_smul]
    exact hidx_eq (mul_ne_zero hc0_spec.1 (hμ_ne e0 a)) h1
  have hadd_comm : ∀ a b : ι, addOp a b = addOp b a := by
    intro a b
    have hba : U a * U b = β a b • (U b * U a) := by
      calc U a * U b = (U a * U b * (U a)ᴴ) * U a := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, unitary_conj_mul_eq_one (hU_unit a), Matrix.mul_one]
        _ = (β a b • U b) * U a := by rw [hβ_comm a b]
        _ = β a b • (U b * U a) := Matrix.smul_mul _ _ _
    have h1 : μ a b • U (addOp a b) = (β a b * μ b a) • U (addOp b a) := by
      rw [← hμ_mul a b, hba, hμ_mul b a, smul_smul]
    exact hidx_eq (hμ_ne a b) h1
  have hadd_zero : ∀ a : ι, addOp a e0 = a := fun a => (hadd_comm a e0).trans (hzero_add a)
  have hneg_add : ∀ a : ι, addOp (negOp a) a = e0 := by
    intro a
    have h1 : (ν a * μ (negOp a) a) • U (addOp (negOp a) a) = c0 • U e0 := by
      calc _ = (ν a • U (negOp a)) * U a := by rw [Matrix.smul_mul, hμ_mul (negOp a) a, smul_smul]
        _ = (U a)ᴴ * U a := by rw [← hν_conj a]
        _ = 1 := unitary_conj_mul_eq_one (hU_unit a)
        _ = c0 • U e0 := hc0_spec.2.1
    exact hidx_eq (mul_ne_zero (hν_ne a) (hμ_ne (negOp a) a)) h1
  let instG : AddCommGroup ι :=
    { add := addOp
      add_assoc := hadd_assoc
      zero := e0
      zero_add := hzero_add
      add_zero := hadd_zero
      nsmul := @nsmulRec ι ⟨e0⟩ ⟨addOp⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      neg := negOp
      sub := fun a b => addOp a (negOp b)
      sub_eq_add_neg := fun _ _ => rfl
      zsmul := @zsmulRec ι ⟨e0⟩ ⟨addOp⟩ ⟨negOp⟩ (@nsmulRec ι ⟨e0⟩ ⟨addOp⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      neg_add_cancel := hneg_add
      add_comm := hadd_comm }
  -- Define normalized family `U' j := if j = e0 then 1 else U j`:
  let U' : ι → Matrix (Fin D) (Fin D) ℂ := fun j => if j = e0 then 1 else U j
  have hc0_unit : star c0 * c0 = 1 := by
    have h1 : (1 : Matrix (Fin D) (Fin D) ℂ)ᴴ * 1 = (c0 • U e0)ᴴ * (c0 • U e0) := by
      rw [← hc0_spec.2.1]
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, unitary_conj_mul_eq_one (hU_unit e0)] at h1
    simpa using (congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩).symm
  have hU'_scale : ∀ j : ι, ∃ c : ℂ, star c * c = 1 ∧ U' j = c • U j := by
    intro j
    by_cases hj : j = e0
    · subst hj
      refine ⟨c0, hc0_unit, ?_⟩
      simp only [U', ↓reduceIte]
      exact hc0_spec.2.1
    · exact ⟨1, by simp, by simp [U', hj]⟩
  have hU'_unit : ∀ j : ι, U' j ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    intro j
    by_cases hj : j = e0
    · subst hj; simp [U']
    · simpa [U', hj] using hU_unit j
  have hU'_orth : ∀ g h : ι, Matrix.trace ((U' g)ᴴ * U' h) = if g = h then (D : ℂ) else 0 := by
    intro g h
    by_cases hgh : g = h
    · subst hgh
      rcases hU'_scale g with ⟨cg, hcg, hUg⟩
      rw [hUg, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul, hU_orth g g]
      simp only [↓reduceIte]
      rw [hcg, one_mul]
    · rcases hU'_scale g with ⟨cg, _, hUg⟩
      rcases hU'_scale h with ⟨ch, _, hUh⟩
      rw [hUg, hUh, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul, hU_orth g h]
      simp [hgh]
  have hU'_mul : ∀ g h : ι, ∃ c : ℂ, U' g * U' h = c • U' (addOp g h) := by
    intro g h
    rcases hU'_scale g with ⟨cg, _, hUg⟩
    rcases hU'_scale h with ⟨ch, _, hUh⟩
    rcases hU'_scale (addOp g h) with ⟨cgh, hcgh, hUgh⟩
    refine ⟨cg * ch * μ g h * star cgh, ?_⟩
    rw [hUg, hUh, hUgh, Matrix.smul_mul, Matrix.mul_smul, hμ_mul g h, smul_smul, smul_smul, smul_smul]
    congr 1
    calc cg * ch * μ g h = (cg * ch * μ g h) * 1 := by ring
      _ = (cg * ch * μ g h) * (star cgh * cgh) := by rw [hcgh]
      _ = cg * ch * μ g h * star cgh * cgh := by ring
  have hU'_comm : ∀ g h : ι, U' g * U' h = β g h • (U' h * U' g) := by
    intro g h
    rcases hU'_scale g with ⟨cg, _, hUg⟩
    rcases hU'_scale h with ⟨ch, _, hUh⟩
    have hgh : U g * U h = β g h • (U h * U g) := by
      calc U g * U h = (U g * U h * (U g)ᴴ) * U g := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, unitary_conj_mul_eq_one (hU_unit g), Matrix.mul_one]
        _ = (β g h • U h) * U g := by rw [hβ_comm g h]
        _ = β g h • (U h * U g) := Matrix.smul_mul _ _ _
    rw [hUg, hUh, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul, smul_smul, hgh, smul_smul]
    congr 1; ring
  let _ : AddCommGroup ι := instG
  have hNice : Layer3.IsNiceErrorBasis D (Multiplicative ι) (fun g => U' (Multiplicative.toAdd g)) :=
    { card_G := by simpa [Fintype.card_congr Multiplicative.toAdd] using hcard
      unitary_mem := fun g => hU'_unit (Multiplicative.toAdd g)
      hs_orth := fun g h => by
        by_cases hgh : g = h
        · subst hgh
          simpa using hU'_orth (Multiplicative.toAdd g) (Multiplicative.toAdd g)
        · have hne : Multiplicative.toAdd g ≠ Multiplicative.toAdd h :=
            fun he => hgh (Multiplicative.toAdd.injective he)
          simpa [hgh, hne] using hU'_orth (Multiplicative.toAdd g) (Multiplicative.toAdd h)
      mul_up_to_scalar := fun g h => hU'_mul (Multiplicative.toAdd g) (Multiplicative.toAdd h) }
  rcases Layer3.lemma10_6_nice_error_basis hD U' hNice with ⟨_, ω, _, _, hω_comm, hω_alt⟩
  have hβ_eq_ω : β = ω := by
    funext g h
    have h1 := hU'_comm g h
    have h2 := hω_comm g h
    exact hsmul_eq (Submonoid.mul_mem _ (hU'_unit h) (hU'_unit g)) (h1.symm.trans h2)
  refine ⟨instG, U', ?_, hU'_scale, hU'_comm, hNice, ?_⟩
  · change (if e0 = e0 then 1 else U e0) = 1; simp
  · rw [hβ_eq_ω]
    exact hω_alt

end Lemma10_6

/-! ## 2. Supplementary Lemma 10.7: General Prime-Power Symplectic Basis -/

section Lemma10_7

private lemma altBichar_zero_left {G : Type*} [AddCommGroup G] [Fintype G]
    {β : G → G → ℂ} (hβ : Layer3.IsAltBicharacter G β) (y : G) : β 0 y = 1 := by
  have h := hβ.map_add_left 0 0 y
  rw [zero_add] at h
  have hne : β 0 y ≠ 0 := by
    intro h0
    have h1 : β 0 y * β y 0 = 1 := by
      have h2 := hβ.alt (0 + y)
      rw [hβ.map_add_left, hβ.map_add_right, hβ.map_add_right, hβ.alt, hβ.alt, one_mul, mul_one] at h2
      exact h2
    simp [h0] at h1
  exact mul_left_cancel₀ hne (by rw [mul_one]; exact h.symm)

private lemma altBichar_zero_right {G : Type*} [AddCommGroup G] [Fintype G]
    {β : G → G → ℂ} (hβ : Layer3.IsAltBicharacter G β) (x : G) : β x 0 = 1 := by
  have h := hβ.map_add_right x 0 0
  rw [zero_add] at h
  have hne : β x 0 ≠ 0 := by
    intro h0
    have h2 := hβ.alt (x + 0)
    rw [hβ.map_add_left, hβ.map_add_right, hβ.map_add_right, hβ.alt, hβ.alt, one_mul, mul_one] at h2
    simp [h0] at h2
  exact mul_left_cancel₀ hne (by rw [mul_one]; exact h.symm)

private lemma altBichar_skew {G : Type*} [AddCommGroup G] [Fintype G]
    {β : G → G → ℂ} (hβ : Layer3.IsAltBicharacter G β) (x y : G) :
    β x y * β y x = 1 := by
  have h := hβ.alt (x + y)
  rw [hβ.map_add_left, hβ.map_add_right, hβ.map_add_right, hβ.alt, hβ.alt, one_mul, mul_one] at h
  exact h

private lemma altBichar_neg_left {G : Type*} [AddCommGroup G] [Fintype G]
    {β : G → G → ℂ} (hβ : Layer3.IsAltBicharacter G β) (x y : G) :
    β (-x) y = (β x y)⁻¹ := by
  have h : β (-x) y * β x y = 1 := by
    rw [← hβ.map_add_left, neg_add_cancel, altBichar_zero_left hβ]
  exact eq_inv_of_mul_eq_one_left h

private lemma altBichar_neg_right {G : Type*} [AddCommGroup G] [Fintype G]
    {β : G → G → ℂ} (hβ : Layer3.IsAltBicharacter G β) (x y : G) :
    β x (-y) = (β x y)⁻¹ := by
  have h : β x (-y) * β x y = 1 := by
    rw [← hβ.map_add_right, neg_add_cancel, altBichar_zero_right hβ]
  exact eq_inv_of_mul_eq_one_left h

private lemma altBichar_nsmul_left {G : Type*} [AddCommGroup G] [Fintype G]
    {β : G → G → ℂ} (hβ : Layer3.IsAltBicharacter G β) (n : ℕ) (x y : G) :
    β (n • x) y = (β x y) ^ n := by
  induction n with
  | zero => simp [altBichar_zero_left hβ]
  | succ n ih => rw [succ_nsmul, hβ.map_add_left, ih, pow_succ]

private lemma altBichar_nsmul_right {G : Type*} [AddCommGroup G] [Fintype G]
    {β : G → G → ℂ} (hβ : Layer3.IsAltBicharacter G β) (n : ℕ) (x y : G) :
    β x (n • y) = (β x y) ^ n := by
  induction n with
  | zero => simp [altBichar_zero_right hβ]
  | succ n ih => rw [succ_nsmul, hβ.map_add_right, ih, pow_succ]

/-- Helper: factor any positive natural `n` as `p ^ s * m` with `¬ p ∣ m` (for prime `p`). -/
private lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : Nat.Prime p) :
    ∀ n : ℕ, 0 < n → ∃ s m : ℕ, p ^ s * m = n ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hpd : p ∣ n
    · rcases hpd with ⟨k, rfl⟩
      have hk_pos : 0 < k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hn; omega
      have hk_lt : k < p * k := by nlinarith [hp.two_le]
      rcases ih k hk_lt hk_pos with ⟨s, m, hsm, hnd⟩
      refine ⟨s + 1, m, ?_, hnd⟩
      rw [pow_succ, mul_assoc, mul_comm p m, ← mul_assoc, hsm, mul_comm]
    · exact ⟨0, n, by simp, hpd⟩

/-- Splitting off a maximal prime-power hyperbolic pair `ZMod q × ZMod q` from any nontrivial
finite abelian group `(G, β)` carrying a nondegenerate alternating bicharacter. -/
private lemma split_prime_pow_hyperbolic {G : Type*} [AddCommGroup G] [Fintype G]
    {β : G → G → ℂ} (hβ : Layer3.IsAltBicharacter G β) (hcard_gt : 1 < Fintype.card G) :
    ∃ (q : ℕ) (ζ : ℂ) (Hperp : AddSubgroup G) (instF : Fintype ↥Hperp)
      (e : (ZMod q × ZMod q) × ↥Hperp ≃+ G),
      IsPrimePow q ∧ 2 ≤ q ∧ IsPrimitiveRoot ζ q ∧
      @Layer3.IsAltBicharacter ↥Hperp _ instF (fun a b => β a.1 b.1) ∧
      @Fintype.card ↥Hperp instF < Fintype.card G ∧
      Fintype.card G = q ^ 2 * @Fintype.card ↥Hperp instF ∧
      (∀ (a1 b1 a2 b2 : ZMod q) (y1 y2 : ↥Hperp),
        β (e ((a1, b1), y1)) (e ((a2, b2), y2)) =
          ζ ^ ((a1 * b2 - b1 * a2 : ZMod q).val) * β y1.1 y2.1) := by
  classical
  rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hcard_gt) with ⟨p, hp_prime, hp_dvd⟩
  have _ : Fact (Nat.Prime p) := ⟨hp_prime⟩
  -- Pick a `p`-element `g` of maximum additive order `q = p ^ r` (`r ≥ 1`):
  let Pset : Finset G := Finset.univ.filter fun x : G => ∃ k : ℕ, (p ^ k) • x = 0
  have hPset_ne : Pset.Nonempty := by
    rcases exists_prime_addOrderOf_dvd_card p hp_dvd with ⟨x0, hx0⟩
    refine ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ x0, ⟨1, ?_⟩⟩⟩
    rw [pow_one, ← hx0]; exact addOrderOf_nsmul_eq_zero x0
  rcases Finset.exists_max_image Pset addOrderOf hPset_ne with ⟨g, hg_mem, hg_max⟩
  let q : ℕ := addOrderOf g
  have hq_pow : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r := by
    rcases (Finset.mem_filter.mp hg_mem).2 with ⟨k, hk⟩
    have hdvd : q ∣ p ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
    rcases (Nat.dvd_prime_pow hp_prime).mp hdvd with ⟨r, _, hr⟩
    have hr1 : 1 ≤ r := by
      rcases exists_prime_addOrderOf_dvd_card p hp_dvd with ⟨x0, hx0⟩
      have hx0_mem : x0 ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ x0, ⟨1, by
        rw [pow_one, ← hx0]; exact addOrderOf_nsmul_eq_zero x0⟩⟩
      have hle : p ≤ q := by rw [← hx0]; exact hg_max x0 hx0_mem
      have h2le : 2 ≤ p ^ r := by rw [← hr]; exact le_trans hp_prime.two_le hle
      by_contra h0; push Not at h0
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at h2le; omega
    exact ⟨r, hr1, hr⟩
  rcases hq_pow with ⟨r, hr1, hq_eq⟩
  have hq_ge2 : 2 ≤ q := by
    rw [hq_eq]
    exact le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
  have hq_pos : 0 < q := by omega
  have _ : NeZero q := ⟨by omega⟩
  have hq_primePow : IsPrimePow q := by
    rw [hq_eq, isPrimePow_def]
    exact ⟨p, r, Nat.prime_iff.mp hp_prime, by omega, rfl⟩
  have hqg : q • g = 0 := addOrderOf_nsmul_eq_zero g
  -- Every `x ∈ Pset` has `q • x = 0` since `addOrderOf x = p ^ s ≤ p ^ r = q`:
  have hPset_kill : ∀ x ∈ Pset, q • x = 0 := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨k, hk⟩
    have hdvd : addOrderOf x ∣ p ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
    rcases (Nat.dvd_prime_pow hp_prime).mp hdvd with ⟨s, _, hs⟩
    have hle : p ^ s ≤ p ^ r := by rw [← hs, ← hq_eq]; exact hg_max x hx
    have hsle : s ≤ r := (Nat.pow_le_pow_iff_right hp_prime.one_lt).mp hle
    have hdiv : addOrderOf x ∣ q := by rw [hs, hq_eq]; exact Nat.pow_dvd_pow p hsle
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv
  -- Find `y0 : G` with `β ((p ^ (r - 1)) • g) y0 ≠ 1`:
  have hg_prev_ne : (p ^ (r - 1)) • g ≠ 0 := by
    intro h0
    have hdvd : p ^ r ∣ p ^ (r - 1) := by
      rw [← hq_eq]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (pow_pos hp_prime.pos _) hdvd
    have hlt : p ^ (r - 1) < p ^ r := Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
    omega
  have hex_y0 : ∃ y0 : G, β ((p ^ (r - 1)) • g) y0 ≠ 1 := by
    by_contra hall; push Not at hall
    exact hg_prev_ne (hβ.nondeg _ hall)
  rcases hex_y0 with ⟨y0, hy0⟩
  -- Factor `addOrderOf y0 = p ^ s * m` with `Nat.Coprime p m` and set `h := m • y0`:
  have hy0_ord_pos : 0 < addOrderOf y0 := (isOfFinAddOrder_of_finite y0).addOrderOf_pos
  rcases exists_prime_pow_mul_not_dvd hp_prime (addOrderOf y0) hy0_ord_pos with ⟨s, m, hy0_fac, hp_ndvd_m⟩
  have hcop : Nat.Coprime m q := by
    rw [hq_eq]
    exact ((hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_m).symm).pow_right r
  let h : G := m • y0
  have hh_mem : h ∈ Pset := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ⟨s, ?_⟩⟩
    rw [smul_smul, hy0_fac]
    exact addOrderOf_nsmul_eq_zero y0
  have hqh : q • h = 0 := hPset_kill h hh_mem
  let ζ : ℂ := β g h
  have hζ_pow : ζ ^ q = 1 := by
    dsimp only [ζ]; rw [← altBichar_nsmul_left hβ, hqg, altBichar_zero_left hβ]
  have hζ_prev_ne : ζ ^ (p ^ (r - 1)) ≠ 1 := by
    intro h1
    have hpow_y0 : (β g y0) ^ q = 1 := by
      rw [← altBichar_nsmul_left hβ, hqg, altBichar_zero_left hβ]
    -- Since `Nat.Coprime m q`, find `u : ℕ` with `m * u ≡ 1 [MOD q]`:
    have hu_ex : ∃ u : ℕ, (m * u) % q = 1 % q := by
      let z : ZMod q := (m : ZMod q)
      have hz_unit : IsUnit z := (ZMod.isUnit_iff_coprime m q).mpr hcop
      rcases hz_unit with ⟨u_unit, hu_unit⟩
      refine ⟨(u_unit⁻¹ : (ZMod q)ˣ).val.val, ?_⟩
      have hmul : (m : ZMod q) * ((u_unit⁻¹ : (ZMod q)ˣ).val.val : ZMod q) = 1 := by
        have h1' : ((u_unit⁻¹ : (ZMod q)ˣ).val.val : ZMod q) = (u_unit⁻¹ : (ZMod q)ˣ).val :=
          ZMod.natCast_zmod_val _
        rw [h1']
        change z * (u_unit⁻¹ : (ZMod q)ˣ).val = 1
        rw [← hu_unit]
        exact_mod_cast Units.mul_inv u_unit
      have hcast : ((m * (u_unit⁻¹ : (ZMod q)ˣ).val.val : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
        simpa [Nat.cast_mul] using hmul
      exact (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
    rcases hu_ex with ⟨u, hu⟩
    have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1q] at hu
    have hdiv_mod : m * u = q * ((m * u) / q) + 1 := by
      have := Nat.div_add_mod (m * u) q; omega
    have hβ_rec : β g y0 = ζ ^ u := by
      have hzh : ζ = (β g y0) ^ m := by dsimp only [ζ, h]; rw [altBichar_nsmul_right hβ]
      rw [hzh, ← pow_mul, hdiv_mod, pow_add, pow_mul, hpow_y0, one_pow, one_mul, pow_one]
    apply hy0
    rw [altBichar_nsmul_left hβ, hβ_rec, ← pow_mul, mul_comm u, pow_mul, h1, one_pow]
  have hζ_prim : IsPrimitiveRoot ζ q := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hζ_pow, fun l hl => ?_⟩
    have hord_dvd : orderOf ζ ∣ q := orderOf_dvd_of_pow_eq_one hζ_pow
    rw [hq_eq] at hord_dvd
    rcases (Nat.dvd_prime_pow hp_prime).mp hord_dvd with ⟨j, hjle, hj_eq⟩
    have hjeq : j = r := by
      by_contra hjne
      have hjlt : j ≤ r - 1 := by omega
      have hdvd_prev : orderOf ζ ∣ p ^ (r - 1) := by rw [hj_eq]; exact Nat.pow_dvd_pow p hjlt
      exact hζ_prev_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd_prev)
    rw [hq_eq, ← hjeq, ← hj_eq]
    exact orderOf_dvd_of_pow_eq_one hl
  -- Construct `φ : ZMod q × ZMod q →+ G` and retraction `π : G →+ ZMod q × ZMod q`:
  have hnsmul_zmod : ∀ (x : G), q • x = 0 → ∀ (a b : ZMod q),
      (a + b).val • x = a.val • x + b.val • x := by
    intro x hqx a b
    have hmod : (a + b).val = (a.val + b.val) % q := ZMod.val_add a b
    have hdiv : a.val + b.val = q * ((a.val + b.val) / q) + (a.val + b.val) % q :=
      (Nat.div_add_mod (a.val + b.val) q).symm
    calc (a + b).val • x = ((a.val + b.val) % q) • x := by rw [hmod]
      _ = (q * ((a.val + b.val) / q)) • x + ((a.val + b.val) % q) • x := by
          rw [mul_comm, mul_nsmul', hqx, smul_zero, zero_add]
      _ = (q * ((a.val + b.val) / q) + (a.val + b.val) % q) • x := (add_nsmul _ _ _).symm
      _ = (a.val + b.val) • x := by rw [← hdiv]
      _ = a.val • x + b.val • x := add_nsmul _ _ _
  let φ : (ZMod q × ZMod q) →+ G :=
    { toFun := fun p => p.1.val • g + p.2.val • h
      map_zero' := by simp
      map_add' := fun p1 p2 => by
        change (p1.1 + p2.1).val • g + (p1.2 + p2.2).val • h =
          (p1.1.val • g + p1.2.val • h) + (p2.1.val • g + p2.2.val • h)
        rw [hnsmul_zmod g hqg, hnsmul_zmod h hqh]; abel }
  have hex_log : ∀ z : ℂ, z ^ q = 1 → ∃! a : ZMod q, ζ ^ a.val = z := by
    intro z hz
    rcases hζ_prim.eq_pow_of_pow_eq_one hz with ⟨i, hi, rfl⟩
    refine ⟨(i : ZMod q), ?_, ?_⟩
    · dsimp only; rw [ZMod.val_natCast_of_lt hi]
    · intro a ha
      have hmod : a.val ≡ i [MOD q] := (hζ_prim.pow_inj a.val_lt hi ha) ▸ rfl
      have hcast : (a.val : ZMod q) = (i : ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      simpa [ZMod.natCast_zmod_val] using hcast
  have hβxh_pow : ∀ x : G, (β x h) ^ q = 1 := fun x => by
    rw [← altBichar_nsmul_right hβ, hqh, altBichar_zero_right hβ]
  have hβgx_pow : ∀ x : G, (β g x) ^ q = 1 := fun x => by
    rw [← altBichar_nsmul_left hβ, hqg, altBichar_zero_left hβ]
  let π1_fn : G → ZMod q := fun x => Classical.choose (hex_log (β x h) (hβxh_pow x))
  have hπ1_spec : ∀ x : G, ζ ^ (π1_fn x).val = β x h := fun x =>
    (Classical.choose_spec (hex_log (β x h) (hβxh_pow x))).1
  let π2_fn : G → ZMod q := fun x => Classical.choose (hex_log (β g x) (hβgx_pow x))
  have hπ2_spec : ∀ x : G, ζ ^ (π2_fn x).val = β g x := fun x =>
    (Classical.choose_spec (hex_log (β g x) (hβgx_pow x))).1
  have hζ_pow_zmod_add : ∀ a b : ZMod q, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    intro a b
    have hmod : (a + b).val = (a.val + b.val) % q := ZMod.val_add a b
    have hdiv : a.val + b.val = q * ((a.val + b.val) / q) + (a.val + b.val) % q :=
      (Nat.div_add_mod (a.val + b.val) q).symm
    calc ζ ^ (a + b).val = ζ ^ ((a.val + b.val) % q) := by rw [hmod]
      _ = (ζ ^ q) ^ ((a.val + b.val) / q) * ζ ^ ((a.val + b.val) % q) := by rw [hζ_pow, one_pow, one_mul]
      _ = ζ ^ (q * ((a.val + b.val) / q) + (a.val + b.val) % q) := by rw [← pow_mul, ← pow_add]
      _ = ζ ^ (a.val + b.val) := by rw [← hdiv]
      _ = ζ ^ a.val * ζ ^ b.val := pow_add _ _ _
  let π : G →+ (ZMod q × ZMod q) :=
    { toFun := fun x => (π1_fn x, π2_fn x)
      map_zero' := by
        apply Prod.ext
        · exact ((Classical.choose_spec (hex_log (β 0 h) (hβxh_pow 0))).2 0 (by simp [altBichar_zero_left hβ])).symm
        · exact ((Classical.choose_spec (hex_log (β g 0) (hβgx_pow 0))).2 0 (by simp [altBichar_zero_right hβ])).symm
      map_add' := fun x y => by
        apply Prod.ext
        · exact ((Classical.choose_spec (hex_log (β (x + y) h) (hβxh_pow (x + y)))).2 (π1_fn x + π1_fn y) (by
            dsimp only
            rw [hζ_pow_zmod_add, hπ1_spec, hπ1_spec, hβ.map_add_left])).symm
        · exact ((Classical.choose_spec (hex_log (β g (x + y)) (hβgx_pow (x + y)))).2 (π2_fn x + π2_fn y) (by
            dsimp only
            rw [hζ_pow_zmod_add, hπ2_spec, hπ2_spec, hβ.map_add_right])).symm }
  have hπ_φ : ∀ p : ZMod q × ZMod q, π (φ p) = p := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · exact ((Classical.choose_spec (hex_log (β (φ (a, b)) h) (hβxh_pow (φ (a, b))))).2 a (by
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [hβ.map_add_left, altBichar_nsmul_left hβ, altBichar_nsmul_left hβ, hβ.alt, one_pow, mul_one])).symm
    · exact ((Classical.choose_spec (hex_log (β g (φ (a, b))) (hβgx_pow (φ (a, b))))).2 b (by
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [hβ.map_add_right, altBichar_nsmul_right hβ, altBichar_nsmul_right hβ, hβ.alt, one_pow, one_mul])).symm
  let Hperp : AddSubgroup G := π.ker
  let e : (ZMod q × ZMod q) × ↥Hperp ≃+ G :=
    { toFun := fun p => φ p.1 + p.2.1
      invFun := fun x => (π x, ⟨x - φ (π x), by
        change π (x - φ (π x)) = 0
        rw [map_sub, hπ_φ, sub_self]⟩)
      left_inv := fun ⟨ab, ⟨y, hy⟩⟩ => by
        have hπ_sum : π (φ ab + y) = ab := by
          rw [map_add, hπ_φ, show π y = 0 from hy, add_zero]
        apply Prod.ext
        · exact hπ_sum
        · apply Subtype.ext; dsimp only; rw [hπ_sum]; abel
      right_inv := fun x => by dsimp only; abel
      map_add' := fun p1 p2 => by
        change φ (p1.1 + p2.1) + (p1.2.1 + p2.2.1) = (φ p1.1 + p1.2.1) + (φ p2.1 + p2.2.1)
        rw [map_add]; abel }
  have hHperp_orth : ∀ y : ↥Hperp, β y.1 h = 1 ∧ β g y.1 = 1 := by
    intro y
    have hy0 : π y.1 = 0 := y.2
    have h1 : π1_fn y.1 = 0 := congrArg Prod.fst hy0
    have h2 : π2_fn y.1 = 0 := congrArg Prod.snd hy0
    exact ⟨by rw [← hπ1_spec y.1, h1]; simp, by rw [← hπ2_spec y.1, h2]; simp⟩
  have hHperp_orth' : ∀ (ab : ZMod q × ZMod q) (y : ↥Hperp), β (φ ab) y.1 = 1 ∧ β y.1 (φ ab) = 1 := by
    rintro ⟨a, b⟩ y
    have hy := hHperp_orth y
    have hhy : β h y.1 = 1 := by
      have hsk := altBichar_skew hβ y.1 h
      rw [hy.1, one_mul] at hsk; exact hsk
    have h1 : β (φ (a, b)) y.1 = 1 := by
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hβ.map_add_left, altBichar_nsmul_left hβ, altBichar_nsmul_left hβ, hy.2, hhy, one_pow, one_pow, mul_one]
    have h2 : β y.1 (φ (a, b)) = 1 := by
      have hsk := altBichar_skew hβ (φ (a, b)) y.1
      rw [h1, one_mul] at hsk; exact hsk
    exact ⟨h1, h2⟩
  have hβ_perp : Layer3.IsAltBicharacter ↥Hperp (fun a b => β a.1 b.1) :=
    { map_add_left := fun a b c => hβ.map_add_left a.1 b.1 c.1
      map_add_right := fun a b c => hβ.map_add_right a.1 b.1 c.1
      alt := fun a => hβ.alt a.1
      nondeg := fun a ha => by
        apply Subtype.ext
        refine hβ.nondeg a.1 fun x => ?_
        have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
        rw [hx]
        change β a.1 (φ (e.symm x).1 + (e.symm x).2.1) = 1
        rw [hβ.map_add_right, (hHperp_orth' _ a).2, one_mul]
        exact ha (e.symm x).2 }
  have hcard_eq : Fintype.card G = q ^ 2 * Fintype.card ↥Hperp := by
    rw [← Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_prod, ZMod.card, sq]
  have hcard_lt : Fintype.card ↥Hperp < Fintype.card G := by
    have hpos : 0 < Fintype.card ↥Hperp := Fintype.card_pos_iff.mpr ⟨0⟩
    have hq2 : 1 < q ^ 2 := by nlinarith
    rw [hcard_eq]
    nlinarith
  have hform : ∀ (a1 b1 a2 b2 : ZMod q) (y1 y2 : ↥Hperp),
      β (e ((a1, b1), y1)) (e ((a2, b2), y2)) =
        ζ ^ ((a1 * b2 - b1 * a2 : ZMod q).val) * β y1.1 y2.1 := by
    intro a1 b1 a2 b2 y1 y2
    change β (φ (a1, b1) + y1.1) (φ (a2, b2) + y2.1) = _
    rw [hβ.map_add_left, hβ.map_add_right, hβ.map_add_right,
        (hHperp_orth' (a1, b1) y2).1, (hHperp_orth' (a2, b2) y1).2, mul_one, one_mul]
    congr 1
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hhg : β h g = ζ⁻¹ := eq_inv_of_mul_eq_one_right (altBichar_skew hβ g h)
    have hgg : β (a1.val • g) (a2.val • g) = 1 := by
      rw [altBichar_nsmul_left hβ, altBichar_nsmul_right hβ, hβ.alt, one_pow, one_pow]
    have hhh : β (b1.val • h) (b2.val • h) = 1 := by
      rw [altBichar_nsmul_left hβ, altBichar_nsmul_right hβ, hβ.alt, one_pow, one_pow]
    have hgh : β (a1.val • g) (b2.val • h) = (ζ ^ a1.val) ^ b2.val := by
      rw [altBichar_nsmul_right hβ, altBichar_nsmul_left hβ]
    have hhg' : β (b1.val • h) (a2.val • g) = ((ζ⁻¹) ^ b1.val) ^ a2.val := by
      rw [altBichar_nsmul_right hβ, altBichar_nsmul_left hβ, hhg]
    rw [hβ.map_add_left, hβ.map_add_right, hβ.map_add_right, hgg, hhh, hgh, hhg', one_mul, mul_one]
    have hpow_zmod : ∀ (x y : ZMod q), ζ ^ (x * y).val = (ζ ^ x.val) ^ y.val := by
      intro x y
      have hmod : (x * y).val = (x.val * y.val) % q := ZMod.val_mul x y
      have hdiv : x.val * y.val = q * ((x.val * y.val) / q) + (x.val * y.val) % q :=
        (Nat.div_add_mod (x.val * y.val) q).symm
      rw [← pow_mul, hmod]
      calc ζ ^ ((x.val * y.val) % q)
          = (ζ ^ q) ^ ((x.val * y.val) / q) * ζ ^ ((x.val * y.val) % q) := by rw [hζ_pow, one_pow, one_mul]
        _ = ζ ^ (q * ((x.val * y.val) / q) + (x.val * y.val) % q) := by rw [← pow_mul, ← pow_add]
        _ = ζ ^ (x.val * y.val) := by rw [← hdiv]
    have hneg_zmod : ∀ (x : ZMod q), ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
      intro x
      have h1 : ζ ^ (-x).val * ζ ^ x.val = 1 := by
        rw [← hζ_pow_zmod_add, neg_add_cancel]; simp
      exact eq_inv_of_mul_eq_one_left h1
    rw [sub_eq_add_neg, hζ_pow_zmod_add, hneg_zmod, hpow_zmod a1 b2, hpow_zmod b1 a2]
    have hinv_pow : ((ζ⁻¹) ^ b1.val) ^ a2.val = ((ζ ^ b1.val) ^ a2.val)⁻¹ := by
      rw [inv_pow, inv_pow]
    rw [hinv_pow]
  exact ⟨q, ζ, Hperp, inferInstance, e, hq_primePow, hq_ge2, hζ_prim, hβ_perp, hcard_lt, hcard_eq, hform⟩

private lemma lemma10_7_general_symplectic_aux.{u} :
    ∀ n : ℕ, ∀ {G : Type u} [AddCommGroup G] [Fintype G], Fintype.card G = n →
      ∀ {β : G → G → ℂ}, Layer3.IsAltBicharacter G β →
      ∃ (J : ℕ) (q : Fin J → ℕ) (ζ : Fin J → ℂ)
        (e : (∀ i : Fin J, ZMod (q i) × ZMod (q i)) ≃+ G),
        (∀ i : Fin J, IsPrimePow (q i)) ∧
        (∀ i : Fin J, 2 ≤ q i) ∧
        (∀ i : Fin J, IsPrimitiveRoot (ζ i) (q i)) ∧
        Fintype.card G = (∏ i : Fin J, q i) ^ 2 ∧
        (∀ x y : (∀ i : Fin J, ZMod (q i) × ZMod (q i)),
          β (e x) (e y) = ∏ i : Fin J, (ζ i) ^ (((x i).1 * (y i).2 - (x i).2 * (y i).1 : ZMod (q i)).val)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard β hβ
    have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
    by_cases h1 : Fintype.card G = 1
    · have _ : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨0, Fin.elim0, Fin.elim0, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, by simp [h1], fun x y => ?_⟩
      · exact
          { toFun := fun _ => 0
            invFun := fun _ i => Fin.elim0 i
            left_inv := fun x => funext fun i => Fin.elim0 i
            right_inv := fun g => Subsingleton.elim 0 g
            map_add' := fun _ _ => (add_zero 0).symm }
      · simp [altBichar_zero_left hβ]
    · have hgt : 1 < Fintype.card G := by omega
      rcases split_prime_pow_hyperbolic hβ hgt with
        ⟨q0, ζ0, Hperp, instF, esplit, hq0_pp, hq0_ge2, hζ0_prim, hβ_perp, hlt, hcard_eq, hform⟩
      have hlt_n : @Fintype.card ↥Hperp instF < n := by omega
      rcases ih (@Fintype.card ↥Hperp instF) hlt_n rfl hβ_perp with
        ⟨J', q', ζ', e', hq'_pp, hq'_ge2, hζ'_prim, hcard', hform'⟩
      let q : Fin (J' + 1) → ℕ := Fin.cons q0 q'
      let ζ : Fin (J' + 1) → ℂ := Fin.cons ζ0 ζ'
      let eCons : (∀ i : Fin (J' + 1), ZMod (q i) × ZMod (q i)) ≃+
          (ZMod q0 × ZMod q0) × (∀ i : Fin J', ZMod (q' i) × ZMod (q' i)) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons (α := fun i => ZMod (q i) × ZMod (q i)) p.1 p.2
          left_inv := fun f => by
            funext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨a, f⟩ => by
            apply Prod.ext
            · rfl
            · funext i; rfl
          map_add' := fun _ _ => rfl }
      let eProd : (ZMod q0 × ZMod q0) × (∀ i : Fin J', ZMod (q' i) × ZMod (q' i)) ≃+
          (ZMod q0 × ZMod q0) × ↥Hperp :=
        AddEquiv.prodCongr (AddEquiv.refl _) e'
      let e : (∀ i : Fin (J' + 1), ZMod (q i) × ZMod (q i)) ≃+ G :=
        (eCons.trans eProd).trans esplit
      refine ⟨J' + 1, q, ζ, e, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hq0_pp hq'_pp i
      · intro i; refine Fin.cases hq0_ge2 hq'_ge2 i
      · intro i; refine Fin.cases hζ0_prim hζ'_prim i
      · rw [hcard_eq, hcard', Fin.prod_univ_succ, mul_pow]; rfl
      · intro x y
        rw [Fin.prod_univ_succ]
        have hx0 : e x = esplit (((eCons x).1.1, (eCons x).1.2), e' (eCons x).2) := rfl
        have hy0 : e y = esplit (((eCons y).1.1, (eCons y).1.2), e' (eCons y).2) := rfl
        rw [hx0, hy0, hform, hform']
        rfl

/-- **M1 Supplementary Lemma 10.7 (`lemma10_7_general_symplectic_basis`)**:
Every finite abelian group `G` carrying a nondegenerate alternating bicharacter `β` admits a
prime-power symplectic basis `G ≃+ ⨁_{i : Fin J} (ZMod (q i) × ZMod (q i))` with `IsPrimePow (q i)`,
`2 ≤ q i`, primitive `(q i)`-th roots `ζ i`, and `|G| = (∏ i, q i)^2`. -/
theorem lemma10_7_general_symplectic_basis {G : Type*} [AddCommGroup G] [Fintype G]
    {β : G → G → ℂ} (hβ : Layer3.IsAltBicharacter G β) :
    ∃ (J : ℕ) (q : Fin J → ℕ) (ζ : Fin J → ℂ)
      (e : (∀ i : Fin J, ZMod (q i) × ZMod (q i)) ≃+ G),
      (∀ i : Fin J, IsPrimePow (q i)) ∧
      (∀ i : Fin J, 2 ≤ q i) ∧
      (∀ i : Fin J, IsPrimitiveRoot (ζ i) (q i)) ∧
      Fintype.card G = (∏ i : Fin J, q i) ^ 2 ∧
      (∀ x y : (∀ i : Fin J, ZMod (q i) × ZMod (q i)),
        β (e x) (e y) = ∏ i : Fin J, (ζ i) ^ (((x i).1 * (y i).2 - (x i).2 * (y i).1 : ZMod (q i)).val)) :=
  lemma10_7_general_symplectic_aux (Fintype.card G) rfl hβ

theorem symplectic_prod_eq_dim {G : Type*} [AddCommGroup G] [Fintype G] {D J : ℕ}
    {q : Fin J → ℕ} (hcard : Fintype.card G = D ^ 2) (hprod : Fintype.card G = (∏ i : Fin J, q i) ^ 2) :
    ∏ i : Fin J, q i = D := by
  have hsq : (∏ i : Fin J, q i) ^ 2 = D ^ 2 := hprod.symm.trans hcard
  exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq

theorem symplectic_all_two_of_two_torsion {G : Type*} [AddCommGroup G] [Fintype G] {J : ℕ}
    {q : Fin J → ℕ} (hq : ∀ i : Fin J, 2 ≤ q i)
    (e : (∀ i : Fin J, ZMod (q i) × ZMod (q i)) ≃+ G)
    (h2 : ∀ x : G, (2 : ℕ) • x = 0) :
    ∀ i : Fin J, q i = 2 := by
  intro i
  classical
  let x0 : ∀ k : Fin J, ZMod (q k) × ZMod (q k) := Function.update 0 i (1, 0)
  have hx0 : (2 : ℕ) • x0 = 0 := e.injective (by rw [map_nsmul, map_zero]; exact h2 (e x0))
  have hi := congrArg Prod.fst (congrFun hx0 i)
  simp only [Pi.smul_apply, Pi.zero_apply, x0, Function.update_self, Prod.fst_zero,
    nsmul_eq_mul] at hi
  have hdvd : q i ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (q i)).mp (by simpa using hi)
  have hle : q i ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge := hq i
  omega

theorem symplectic_all_odd_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G] {J : ℕ}
    {q : Fin J → ℕ} (hprod : Fintype.card G = (∏ i : Fin J, q i) ^ 2)
    (hodd : Odd (Fintype.card G)) :
    ∀ i : Fin J, Odd (q i) := by
  intro i
  by_contra hnot
  have heven : Even (q i) := Nat.not_odd_iff_even.mp hnot
  have hdvd2 : 2 ∣ q i := even_iff_two_dvd.mp heven
  have hdvd_prod : 2 ∣ ∏ k : Fin J, q k :=
    dvd_trans hdvd2 (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
  have hdvd_G : 2 ∣ Fintype.card G := by
    rw [hprod, sq]; exact dvd_mul_of_dvd_left hdvd_prod _
  exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd_G)

/-- Counting `p^k`-torsion in `ZMod (p^r)` equals `p^(min k r)`. -/
private lemma card_torsion_zmod_prime_pow (p k q : ℕ) [NeZero q] (hp : Nat.Prime p) (hq : IsPrimePow q) :
    Fintype.card {x : ZMod q // (p ^ k) • x = 0} =
      if p ∣ q then Nat.gcd (p ^ k) q else 1 := by
  have hcard_gcd : Fintype.card {x : ZMod q // (p ^ k) • x = 0} = Nat.gcd (p ^ k) q := by
    let d := Nat.gcd (p ^ k) q
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hq.ne_zero)
    have hd_dvd : d ∣ q := Nat.gcd_dvd_right _ _
    let m := q / d
    have hdm : d * m = q := Nat.mul_div_cancel' hd_dvd
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, mul_zero] at hdm; exact hq.ne_zero hdm.symm
    have hcop : Nat.Coprime (p ^ k / d) m := by
      have h := Nat.coprime_div_gcd_div_gcd hd_pos
      simpa [d, m] using h
    have hiff : ∀ x : ZMod q, (p ^ k) • x = 0 ↔ m ∣ x.val := by
      intro x
      have hx_eq : ((p ^ k * x.val : ℕ) : ZMod q) = (p ^ k) • x := by
        rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [← hx_eq, ZMod.natCast_eq_zero_iff]
      constructor
      · intro hdiv
        have h1 : d * m ∣ d * ((p ^ k / d) * x.val) := by
          rw [hdm, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
          exact hdiv
        have h2 : m ∣ (p ^ k / d) * x.val := (mul_dvd_mul_iff_left hd_pos.ne').mp h1
        exact hcop.symm.dvd_of_dvd_mul_left h2
      · rintro ⟨t, ht⟩
        refine ⟨(p ^ k / d) * t, ?_⟩
        calc p ^ k * x.val = (d * (p ^ k / d)) * (m * t) := by
              rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ht]
          _ = (d * m) * ((p ^ k / d) * t) := by ring
          _ = q * ((p ^ k / d) * t) := by rw [hdm]
    let eT : Fin d ≃ {x : ZMod q // (p ^ k) • x = 0} :=
      { toFun := fun i => ⟨((i.val * m : ℕ) : ZMod q), by
          rw [hiff]
          have hlt : i.val * m < q := by
            rw [← hdm]; exact Nat.mul_lt_mul_of_pos_right i.2 hm_pos
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_left m i.val⟩
        invFun := fun x => ⟨x.1.val / m, by
          have hlt : x.1.val < d * m := by rw [hdm]; exact x.1.val_lt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        left_inv := fun i => by
          apply Fin.ext
          have hlt : i.val * m < q := by rw [← hdm]; exact Nat.mul_lt_mul_of_pos_right i.2 hm_pos
          dsimp only
          rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel i.val hm_pos]
        right_inv := fun x => by
          apply Subtype.ext
          have hdiv : m ∣ x.1.val := (hiff x.1).mp x.2
          have hmul : x.1.val / m * m = x.1.val := Nat.div_mul_cancel hdiv
          dsimp only
          rw [hmul, ZMod.natCast_zmod_val] }
    rw [← Fintype.card_congr eT, Fintype.card_fin]
  rw [hcard_gcd]
  by_cases hpd : p ∣ q
  · simp [hpd]
  · simp only [hpd, ↓reduceIte]
    exact (hp.coprime_iff_not_dvd.mpr hpd).pow_left k

/-- **Primary Factor Uniqueness (`prime_pow_sq_factors_unique`)**:
If the same finite abelian group `G` decomposes into two products of prime-power squares
`⨁_{i : Fin J₁} (ZMod (q₁ i))^2` and `⨁_{j : Fin J₂} (ZMod (q₂ j))^2`, then the multisets of
prime powers `{q₁ i}` and `{q₂ j}` coincide, giving a bijection `σ : Fin J₁ ≃ Fin J₂` with
`∀ i, q₂ (σ i) = q₁ i`. -/
theorem prime_pow_sq_factors_unique {G : Type*} [AddCommGroup G] [Fintype G]
    {J1 J2 : ℕ} {q1 : Fin J1 → ℕ} {q2 : Fin J2 → ℕ}
    (hq1 : ∀ i, IsPrimePow (q1 i)) (hq2 : ∀ j, IsPrimePow (q2 j))
    (e1 : (∀ i : Fin J1, ZMod (q1 i) × ZMod (q1 i)) ≃+ G)
    (e2 : (∀ j : Fin J2, ZMod (q2 j) × ZMod (q2 j)) ≃+ G) :
    ∃ σ : Fin J1 ≃ Fin J2, ∀ i : Fin J1, q2 (σ i) = q1 i := by
  classical
  -- Count `p^k`-torsion in `G` via both decompositions:
  have htors_eq : ∀ (p k : ℕ), Nat.Prime p →
      (∏ i : Fin J1, if p ∣ q1 i then Nat.gcd (p ^ k) (q1 i) else 1) =
      (∏ j : Fin J2, if p ∣ q2 j then Nat.gcd (p ^ k) (q2 j) else 1) := by
    intro p k hp
    have hcard_prod : ∀ {J : ℕ} (q : Fin J → ℕ) (hq : ∀ i, IsPrimePow (q i))
        (e : (∀ i : Fin J, ZMod (q i) × ZMod (q i)) ≃+ G),
        Fintype.card {x : G // (p ^ k) • x = 0} =
          (∏ i : Fin J, if p ∣ q i then Nat.gcd (p ^ k) (q i) else 1) ^ 2 := by
      intro J q hq e
      have _ : ∀ i : Fin J, NeZero (q i) := fun i => ⟨(hq i).ne_zero⟩
      let eSub : (∀ i : Fin J, {a : ZMod (q i) // (p ^ k) • a = 0} × {b : ZMod (q i) // (p ^ k) • b = 0}) ≃
          {x : G // (p ^ k) • x = 0} :=
        { toFun := fun f => ⟨e (fun i => ((f i).1.1, (f i).2.1)), by
            rw [← map_nsmul]
            have hz : (p ^ k) • (fun i => ((f i).1.1, (f i).2.1)) = 0 := by
              funext i
              exact Prod.ext (f i).1.2 (f i).2.2
            rw [hz, map_zero]⟩
          invFun := fun x => fun i =>
            (⟨(e.symm x.1 i).1, by
              have h0 : (p ^ k) • e.symm x.1 = 0 := by rw [← map_nsmul, x.2, map_zero]
              exact congrArg Prod.fst (congrFun h0 i)⟩,
             ⟨(e.symm x.1 i).2, by
              have h0 : (p ^ k) • e.symm x.1 = 0 := by rw [← map_nsmul, x.2, map_zero]
              exact congrArg Prod.snd (congrFun h0 i)⟩)
          left_inv := fun f => by
            funext i; apply Prod.ext <;> apply Subtype.ext <;> simp
          right_inv := fun x => by apply Subtype.ext; simp }
      rw [← Fintype.card_congr eSub, Fintype.card_pi]
      have hsq_term : ∀ i : Fin J,
          Fintype.card ({a : ZMod (q i) // (p ^ k) • a = 0} × {b : ZMod (q i) // (p ^ k) • b = 0}) =
          (if p ∣ q i then Nat.gcd (p ^ k) (q i) else 1) ^ 2 := by
        intro i
        rw [Fintype.card_prod, card_torsion_zmod_prime_pow p k (q i) hp (hq i), sq]
      simp_rw [hsq_term, Finset.prod_pow]
    have hsq : (∏ i : Fin J1, if p ∣ q1 i then Nat.gcd (p ^ k) (q1 i) else 1) ^ 2 =
        (∏ j : Fin J2, if p ∣ q2 j then Nat.gcd (p ^ k) (q2 j) else 1) ^ 2 :=
      (hcard_prod q1 hq1 e1).symm.trans (hcard_prod q2 hq2 e2)
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  -- Extract the exact count of factors equal to any `m : ℕ` via `padicValNat p`:
  have hcount_eq : ∀ m : ℕ,
      (Finset.univ.filter fun i : Fin J1 => q1 i = m).card =
      (Finset.univ.filter fun j : Fin J2 => q2 j = m).card := by
    intro m
    by_cases hm_pp : IsPrimePow m
    · rw [isPrimePow_def] at hm_pp
      rcases hm_pp with ⟨p, r, hp', hr_pos, rfl⟩
      have hp : Nat.Prime p := Nat.prime_iff.mpr hp'
      have _ : Fact (Nat.Prime p) := ⟨hp⟩
      have hpow_prod : ∀ {J : ℕ} (q : Fin J → ℕ) (hq : ∀ i, IsPrimePow (q i)) (k : ℕ),
          (∏ i : Fin J, if p ∣ q i then Nat.gcd (p ^ k) (q i) else 1) =
          p ^ (∑ i : Fin J, if p ∣ q i then min k ((q i).factorization p) else 0) := by
        intro J q hq k
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hpd : p ∣ q i
        · simp only [hpd, ↓reduceIte]
          have hqi_pp := hq i
          rw [isPrimePow_def] at hqi_pp
          rcases hqi_pp with ⟨p', s, hp'0, hs_pos, hqi_eq⟩
          have hp' : Nat.Prime p' := Nat.prime_iff.mpr hp'0
          have hp_eq : p = p' := by
            rw [← hqi_eq] at hpd
            exact (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hpd)
          subst hp_eq
          rw [← hqi_eq, hp.factorization_pow, Finsupp.single_eq_same]
          by_cases hks : k ≤ s
          · rw [Nat.gcd_eq_left (Nat.pow_dvd_pow p hks), min_eq_left hks]
          · have hsk : s ≤ k := by omega
            rw [Nat.gcd_eq_right (Nat.pow_dvd_pow p hsk), min_eq_right hsk]
        · simp [hpd]
      have hsum_k : ∀ k : ℕ,
          (∑ i : Fin J1, if p ∣ q1 i then min k ((q1 i).factorization p) else 0) =
          (∑ j : Fin J2, if p ∣ q2 j then min k ((q2 j).factorization p) else 0) := by
        intro k
        have hpeq : p ^ (∑ i : Fin J1, if p ∣ q1 i then min k ((q1 i).factorization p) else 0) =
            p ^ (∑ j : Fin J2, if p ∣ q2 j then min k ((q2 j).factorization p) else 0) := by
          rw [← hpow_prod q1 hq1 k, ← hpow_prod q2 hq2 k, htors_eq p k hp]
        exact (Nat.pow_right_inj hp.one_lt).mp hpeq
      -- First differences `f(k + 1) - f(k) = #{i | p ∣ q i ∧ (q i).factorization p ≥ k + 1}`:
      have hge_eq : ∀ k : ℕ, 1 ≤ k →
          (Finset.univ.filter fun i : Fin J1 => p ∣ q1 i ∧ k ≤ (q1 i).factorization p).card =
          (Finset.univ.filter fun j : Fin J2 => p ∣ q2 j ∧ k ≤ (q2 j).factorization p).card := by
        intro k hk1
        have hstep : ∀ {J : ℕ} (q : Fin J → ℕ),
            (∑ i : Fin J, if p ∣ q i then min k ((q i).factorization p) else 0) =
            (∑ i : Fin J, if p ∣ q i then min (k - 1) ((q i).factorization p) else 0) +
            (Finset.univ.filter fun i : Fin J => p ∣ q i ∧ k ≤ (q i).factorization p).card := by
          intro J q
          rw [Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hpd : p ∣ q i
          · by_cases hle : k ≤ (q i).factorization p
            · simp only [hpd, hle, and_self, ↓reduceIte]; omega
            · simp only [hpd, hle, and_false, ↓reduceIte]; omega
          · simp [hpd]
        have h1 := hstep q1
        have h2 := hstep q2
        have hsk := hsum_k k
        have hsk1 := hsum_k (k - 1)
        omega
      -- Second difference `#{≥ r} - #{≥ r + 1} = #{= r} = #{q i = p ^ r}`:
      have hfilt_eq : ∀ {J : ℕ} (q : Fin J → ℕ) (hq : ∀ i, IsPrimePow (q i)),
          (Finset.univ.filter fun i : Fin J => p ∣ q i ∧ r ≤ (q i).factorization p).card =
          (Finset.univ.filter fun i : Fin J => p ∣ q i ∧ r + 1 ≤ (q i).factorization p).card +
          (Finset.univ.filter fun i : Fin J => q i = p ^ r).card := by
        intro J q hq
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hqi_pp := hq i
        rw [isPrimePow_def] at hqi_pp
        rcases hqi_pp with ⟨p', s, hp'0, hs_pos, hqi_eq⟩
        have hp' : Nat.Prime p' := Nat.prime_iff.mpr hp'0
        by_cases hp_eq : p = p'
        · subst hp_eq
          have hpd : p ∣ q i := by rw [← hqi_eq]; exact dvd_pow_self p (by omega)
          have hval : (q i).factorization p = s := by
            rw [← hqi_eq, hp.factorization_pow, Finsupp.single_eq_same]
          have hpow_eq : (q i = p ^ r) ↔ s = r := by
            rw [← hqi_eq]; exact Nat.pow_right_inj hp.one_lt
          simp only [hpd, hval, hpow_eq, true_and]
          by_cases hsr : s = r
          · subst hsr; simp
          · by_cases hle : r ≤ s
            · have hle1 : r + 1 ≤ s := by omega
              simp [hle, hle1, hsr]
            · have hle1 : ¬ (r + 1 ≤ s) := by omega
              simp [hle, hle1, hsr]
        · have hpd : ¬ p ∣ q i := by
            rw [← hqi_eq]; intro hdiv
            exact hp_eq ((Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hdiv))
          have hne : q i ≠ p ^ r := by
            intro heq; apply hpd; rw [heq]; exact dvd_pow_self p (by omega)
          simp [hpd, hne]
      have h1 := hfilt_eq q1 hq1
      have h2 := hfilt_eq q2 hq2
      have hr := hge_eq r hr_pos
      have hr1 := hge_eq (r + 1) (by omega)
      omega
    · have h1 : (Finset.univ.filter fun i : Fin J1 => q1 i = m) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ h => hm_pp (h ▸ hq1 i)
      have h2 : (Finset.univ.filter fun j : Fin J2 => q2 j = m) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ h => hm_pp (h ▸ hq2 j)
      rw [h1, h2]
      rfl
  -- Build `σ : Fin J1 ≃ Fin J2` fiberwise over `m : ℕ`:
  let fiberEquiv : ∀ m : ℕ, {i : Fin J1 // q1 i = m} ≃ {j : Fin J2 // q2 j = m} := fun m =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hcount_eq m)
  let σ : Fin J1 ≃ Fin J2 :=
    { toFun := fun i => (fiberEquiv (q1 i) ⟨i, rfl⟩).1
      invFun := fun j => ((fiberEquiv (q2 j)).symm ⟨j, rfl⟩).1
      left_inv := fun i => by
        have hq : q2 (fiberEquiv (q1 i) ⟨i, rfl⟩).1 = q1 i := (fiberEquiv (q1 i) ⟨i, rfl⟩).2
        have hcast : ∀ (m1 m2 : ℕ) (hm : m1 = m2) (x : {j : Fin J2 // q2 j = m1}),
            ((fiberEquiv m1).symm x).1 = ((fiberEquiv m2).symm ⟨x.1, hm ▸ x.2⟩).1 := by
          rintro m1 _ rfl x; rfl
        have hstep := hcast (q2 (fiberEquiv (q1 i) ⟨i, rfl⟩).1) (q1 i) hq ⟨(fiberEquiv (q1 i) ⟨i, rfl⟩).1, rfl⟩
        dsimp only
        rw [hstep]
        simp
      right_inv := fun j => by
        have hq : q1 ((fiberEquiv (q2 j)).symm ⟨j, rfl⟩).1 = q2 j := ((fiberEquiv (q2 j)).symm ⟨j, rfl⟩).2
        have hcast : ∀ (m1 m2 : ℕ) (hm : m1 = m2) (x : {i : Fin J1 // q1 i = m1}),
            (fiberEquiv m1 x).1 = (fiberEquiv m2 ⟨x.1, hm ▸ x.2⟩).1 := by
          rintro m1 _ rfl x; rfl
        have hstep := hcast (q1 ((fiberEquiv (q2 j)).symm ⟨j, rfl⟩).1) (q2 j) hq
          ⟨((fiberEquiv (q2 j)).symm ⟨j, rfl⟩).1, rfl⟩
        dsimp only
        rw [hstep]
        simp }
  exact ⟨σ, fun i => (fiberEquiv (q1 i) ⟨i, rfl⟩).2⟩

end Lemma10_7

/-! ## 3. Multi-Qudit Weyl Operators and Step 5 Local Unitary -/

section MultiWeyl

/-- Multi-qudit computational basis index type `⨁_i ZMod (q i)`. -/
abbrev MultiIdx {J : ℕ} (q : Fin J → ℕ) : Type := ∀ i : Fin J, ZMod (q i)

/-- Multi-qudit phase-space label type `⨁_i (ZMod (q i) × ZMod (q i))`. -/
abbrev MultiPhase {J : ℕ} (q : Fin J → ℕ) : Type := ∀ i : Fin J, ZMod (q i) × ZMod (q i)

/-- Single-qudit Weyl shift operator `X_q |x⟩ = |x - 1⟩` on `ZMod q`. -/
def weylX (q : ℕ) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun y x => if y = x - 1 then 1 else 0

/-- Single-qudit Weyl clock operator `Z_q |x⟩ = ζ^x |x⟩` on `ZMod q`. -/
def weylZ (q : ℕ) (ζ : ℂ) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun y x => if y = x then ζ ^ x.val else 0

/-- Single-qudit Weyl operator `W(a, b) = X_q^a Z_q^b` on `ZMod q`. -/
def weylOp (q : ℕ) (ζ : ℂ) (p : ZMod q × ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun y x => if y = x - p.1 then (ζ ^ p.2.val) ^ x.val else 0

/-- Multi-qudit tensor product of single-qudit Weyl operators on `MultiIdx q`. -/
def multiWeyl {J : ℕ} (q : Fin J → ℕ) (ζ : Fin J → ℂ) (p : MultiPhase q) :
    Matrix (MultiIdx q) (MultiIdx q) ℂ :=
  Matrix.of fun y x => ∏ i : Fin J, weylOp (q i) (ζ i) (p i) (y i) (x i)

theorem weylOp_apply {q : ℕ} (ζ : ℂ) (p : ZMod q × ZMod q) (y x : ZMod q) :
    weylOp q ζ p y x = if y = x - p.1 then (ζ ^ p.2.val) ^ x.val else 0 := rfl

theorem weylOp_zero (q : ℕ) [NeZero q] (ζ : ℂ) : weylOp q ζ (0, 0) = 1 := by
  ext y x; by_cases h : y = x <;> simp [weylOp, h, Matrix.one_apply]

theorem weylOp_one_zero (q : ℕ) [NeZero q] (ζ : ℂ) : weylOp q ζ (1, 0) = weylX q := by
  ext y x; simp [weylOp, weylX]

theorem weylOp_zero_one (q : ℕ) [NeZero q] (hq : 2 ≤ q) (ζ : ℂ) : weylOp q ζ (0, 1) = weylZ q ζ := by
  ext y x
  have h1 : (1 : ZMod q).val = 1 := ZMod.val_one'' (by omega)
  simp [weylOp, weylZ, h1]

theorem weylOp_mem_unitary {q : ℕ} [NeZero q] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    (p : ZMod q × ZMod q) :
    weylOp q ζ p ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
  have hζ_norm : star ζ * ζ = 1 := by
    have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one (NeZero.ne q)
    have hns : Complex.normSq ζ = 1 := by
      rw [Complex.normSq_eq_norm_sq, hn, one_pow]
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hns, Complex.ofReal_one]
  have hpow_norm : ∀ k : ℕ, star (ζ ^ k) * ζ ^ k = 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, star_mul']
      calc star (ζ ^ k) * star ζ * (ζ ^ k * ζ)
          = (star ζ * ζ) * (star (ζ ^ k) * ζ ^ k) := by ring
        _ = 1 := by rw [hζ_norm, ih, mul_one]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x1 x2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, weylOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (x1 - p.1)]
  · simp only [↓reduceIte]
    by_cases h12 : x1 = x2
    · subst h12
      simp only [↓reduceIte, ← pow_mul]
      exact hpow_norm _
    · have hne : x1 - p.1 ≠ x2 - p.1 := fun h => h12 (sub_left_inj.mp h)
      simp [h12, hne]
  · intro y _ hy; simp [hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem weylOp_mul {q : ℕ} [NeZero q] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    (p1 p2 : ZMod q × ZMod q) :
    weylOp q ζ p1 * weylOp q ζ p2 =
      ((ζ ^ p1.2.val) ^ (-p2.1).val) • weylOp q ζ (p1 + p2) := by
  have hζq : ζ ^ q = 1 := hζ.pow_eq_one
  have hpow_add_zmod : ∀ (c : ℕ) (a b : ZMod q),
      (ζ ^ c) ^ (a + b).val = (ζ ^ c) ^ a.val * (ζ ^ c) ^ b.val := by
    intro c a b
    have hmod : (a + b).val = (a.val + b.val) % q := ZMod.val_add a b
    have hdiv : a.val + b.val = q * ((a.val + b.val) / q) + (a.val + b.val) % q :=
      (Nat.div_add_mod (a.val + b.val) q).symm
    calc (ζ ^ c) ^ (a + b).val = (ζ ^ c) ^ ((a.val + b.val) % q) := by rw [hmod]
      _ = ((ζ ^ q) ^ c) ^ ((a.val + b.val) / q) * (ζ ^ c) ^ ((a.val + b.val) % q) := by
          rw [hζq, one_pow, one_pow, one_mul]
      _ = ζ ^ (q * (c * ((a.val + b.val) / q)) + c * ((a.val + b.val) % q)) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      _ = ζ ^ (c * (q * ((a.val + b.val) / q) + (a.val + b.val) % q)) := by
          congr 1; ring
      _ = (ζ ^ c) ^ (q * ((a.val + b.val) / q) + (a.val + b.val) % q) := by
          rw [pow_mul]
      _ = (ζ ^ c) ^ (a.val + b.val) := by rw [← hdiv]
      _ = (ζ ^ c) ^ a.val * (ζ ^ c) ^ b.val := pow_add _ _ _
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, weylOp, Matrix.of_apply,
    Prod.fst_add, Prod.snd_add]
  rw [Finset.sum_eq_single (x - p2.1)]
  · simp only [↓reduceIte]
    have hsub : x - p2.1 - p1.1 = x - (p1.1 + p2.1) := by abel
    rw [hsub]
    by_cases hy : y = x - (p1.1 + p2.1)
    · simp only [hy, ↓reduceIte]
      have hx_eq : x - p2.1 = x + (-p2.1) := sub_eq_add_neg x p2.1
      rw [hx_eq, hpow_add_zmod p1.2.val x (-p2.1)]
      have h12 : (ζ ^ (p1.2 + p2.2).val) ^ x.val = (ζ ^ p1.2.val) ^ x.val * (ζ ^ p2.2.val) ^ x.val := by
        have := hpow_add_zmod 1 p1.2 p2.2
        simp only [pow_one] at this
        rw [this, mul_pow]
      rw [h12]; ring
    · simp [hy]
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem weylOp_trace {q : ℕ} [NeZero q] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) (p : ZMod q × ZMod q) :
    Matrix.trace (weylOp q ζ p) = if p = (0, 0) then (q : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, weylOp, Matrix.of_apply]
  by_cases hp1 : p.1 = 0
  · simp only [hp1, sub_zero, ↓reduceIte]
    by_cases hp2 : p.2 = 0
    · have hp : p = (0, 0) := Prod.ext hp1 hp2
      simp [hp, ZMod.card]
    · have hp : p ≠ (0, 0) := fun h => hp2 (congrArg Prod.snd h)
      simp only [hp, ↓reduceIte]
      let w : ℂ := ζ ^ p.2.val
      have hw_ne1 : w ≠ 1 := by
        intro h1
        have hdvd : q ∣ p.2.val := (hζ.pow_eq_one_iff_dvd _).mp h1
        have hlt : p.2.val < q := p.2.val_lt
        have hv0 : p.2.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact hp2 (by rw [← ZMod.natCast_zmod_val p.2, hv0, Nat.cast_zero])
      have hwq : w ^ q = 1 := by dsimp only [w]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have hgeom : (w - 1) * ∑ x : ZMod q, w ^ x.val = 0 := by
        have hbij : (∑ x : ZMod q, w ^ x.val) = ∑ i ∈ Finset.range q, w ^ i := by
          let eR : Fin q ≃ ZMod q :=
            { toFun := fun i => (i.val : ZMod q)
              invFun := fun x => ⟨x.val, x.val_lt⟩
              left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.2)
              right_inv := fun x => ZMod.natCast_zmod_val x }
          rw [← Equiv.sum_comp eR, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [eR, Equiv.coe_fn_mk]
          rw [ZMod.val_natCast_of_lt i.2]
        rw [hbij, mul_comm, geom_sum_mul, hwq, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne1)
  · have hp : p ≠ (0, 0) := fun h => hp1 (congrArg Prod.fst h)
    simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : x ≠ x - p.1 := fun h => hp1 (by
      have h1 := congrArg (fun z => x - z) h
      simp at h1; exact h1.symm)
    simp [hne]

theorem multiWeyl_zero {J : ℕ} (q : Fin J → ℕ) [∀ i, NeZero (q i)] (ζ : Fin J → ℂ) :
    multiWeyl q ζ 0 = 1 := by
  ext y x
  simp only [multiWeyl, Matrix.of_apply, Pi.zero_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    exact Finset.prod_eq_one fun i _ => by
      change weylOp (q i) (ζ i) (0, 0) (y i) (y i) = 1
      rw [weylOp_zero]; simp
  · simp only [hyx, ↓reduceIte]
    have hex : ∃ i : Fin J, y i ≠ x i := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change weylOp (q i) (ζ i) (0, 0) (y i) (x i) = 0
    rw [weylOp_zero]; simp [hi]

theorem multiWeyl_mem_unitary {J : ℕ} (q : Fin J → ℕ) [∀ i, NeZero (q i)]
    {ζ : Fin J → ℂ} (hζ : ∀ i, IsPrimitiveRoot (ζ i) (q i)) (p : MultiPhase q) :
    multiWeyl q ζ p ∈ Matrix.unitaryGroup (MultiIdx q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x1 x2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, multiWeyl,
    Matrix.of_apply, star_prod]
  have hprod : (∑ y : MultiIdx q,
      (∏ i : Fin J, star (weylOp (q i) (ζ i) (p i) (y i) (x1 i))) *
      (∏ i : Fin J, weylOp (q i) (ζ i) (p i) (y i) (x2 i))) =
      ∏ i : Fin J, ∑ yi : ZMod (q i),
        star (weylOp (q i) (ζ i) (p i) yi (x1 i)) * weylOp (q i) (ζ i) (p i) yi (x2 i) := by
    trans ∑ y : MultiIdx q, ∏ i : Fin J,
        star (weylOp (q i) (ζ i) (p i) (y i) (x1 i)) * weylOp (q i) (ζ i) (p i) (y i) (x2 i)
    · exact Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
    · exact (Fintype.prod_sum (fun i yi =>
        star (weylOp (q i) (ζ i) (p i) yi (x1 i)) * weylOp (q i) (ζ i) (p i) yi (x2 i))).symm
  rw [hprod]
  have hu : ∀ i : Fin J,
      (∑ yi : ZMod (q i), star (weylOp (q i) (ζ i) (p i) yi (x1 i)) * weylOp (q i) (ζ i) (p i) yi (x2 i)) =
      if x1 i = x2 i then 1 else 0 := by
    intro i
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (weylOp_mem_unitary (hζ i) (p i))) (x1 i)) (x2 i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [hu]
  by_cases h12 : x1 = x2
  · subst h12; simp
  · simp only [h12, ↓reduceIte]
    have hex : ∃ i : Fin J, x1 i ≠ x2 i := by
      by_contra hall; push Not at hall; exact h12 (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem multiWeyl_mul {J : ℕ} (q : Fin J → ℕ) [∀ i, NeZero (q i)]
    {ζ : Fin J → ℂ} (hζ : ∀ i, IsPrimitiveRoot (ζ i) (q i)) (p1 p2 : MultiPhase q) :
    multiWeyl q ζ p1 * multiWeyl q ζ p2 =
      (∏ i : Fin J, ((ζ i) ^ (p1 i).2.val) ^ (-(p2 i).1).val) • multiWeyl q ζ (p1 + p2) := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, multiWeyl, Matrix.of_apply, Pi.add_apply]
  have hprod : (∑ z : MultiIdx q,
      (∏ i : Fin J, weylOp (q i) (ζ i) (p1 i) (y i) (z i)) *
      (∏ i : Fin J, weylOp (q i) (ζ i) (p2 i) (z i) (x i))) =
      ∏ i : Fin J, (weylOp (q i) (ζ i) (p1 i) * weylOp (q i) (ζ i) (p2 i)) (y i) (x i) := by
    trans ∑ z : MultiIdx q, ∏ i : Fin J,
        weylOp (q i) (ζ i) (p1 i) (y i) (z i) * weylOp (q i) (ζ i) (p2 i) (z i) (x i)
    · exact Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
    · exact (Fintype.prod_sum (fun i zi =>
        weylOp (q i) (ζ i) (p1 i) (y i) zi * weylOp (q i) (ζ i) (p2 i) zi (x i))).symm
  rw [hprod]
  simp_rw [weylOp_mul (hζ _), Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem multiWeyl_trace {J : ℕ} (q : Fin J → ℕ) [∀ i, NeZero (q i)]
    {ζ : Fin J → ℂ} (hζ : ∀ i, IsPrimitiveRoot (ζ i) (q i)) (p : MultiPhase q) :
    Matrix.trace (multiWeyl q ζ p) = if p = 0 then (∏ i : Fin J, (q i : ℂ)) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, multiWeyl, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun i xi => weylOp (q i) (ζ i) (p i) xi xi)]
  have htr : ∀ i : Fin J, (∑ xi : ZMod (q i), weylOp (q i) (ζ i) (p i) xi xi) =
      if p i = (0, 0) then (q i : ℂ) else 0 := fun i => weylOp_trace (hζ i) (p i)
  simp_rw [htr]
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h0 : (0 : ZMod (q i) × ZMod (q i)) = (0, 0) := rfl
    simp only [Pi.zero_apply, h0, ↓reduceIte]
  · simp only [hp, ↓reduceIte]
    have hex : ∃ i : Fin J, p i ≠ (0, 0) := by
      by_contra hall; push Not at hall; exact hp (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem multiWeyl_hs_orth {J : ℕ} (q : Fin J → ℕ) [∀ i, NeZero (q i)]
    {ζ : Fin J → ℂ} (hζ : ∀ i, IsPrimitiveRoot (ζ i) (q i)) (p1 p2 : MultiPhase q) :
    Matrix.trace ((multiWeyl q ζ p1)ᴴ * multiWeyl q ζ p2) =
      if p1 = p2 then (∏ i : Fin J, (q i : ℂ)) else 0 := by
  by_cases h12 : p1 = p2
  · subst h12
    have hU := Matrix.mem_unitaryGroup_iff'.mp (multiWeyl_mem_unitary q hζ p1)
    rw [Matrix.star_eq_conjTranspose] at hU
    rw [hU, Matrix.trace_one, Fintype.card_pi]
    simp [ZMod.card]
  · simp only [h12, ↓reduceIte]
    have hmul := multiWeyl_mul q hζ (-p1) p2
    have hneg_mul := multiWeyl_mul q hζ (-p1) p1
    rw [neg_add_cancel, multiWeyl_zero] at hneg_mul
    have hconj : (multiWeyl q ζ p1)ᴴ =
        (∏ i : Fin J, ((ζ i) ^ ((-p1 i)).2.val) ^ (-(p1 i).1).val)⁻¹ • multiWeyl q ζ (-p1) := by
      have hne : (∏ i : Fin J, ((ζ i) ^ ((-p1 i)).2.val) ^ (-(p1 i).1).val) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (pow_ne_zero _ ((hζ i).ne_zero (NeZero.ne (q i))))
      have hUR := Matrix.mem_unitaryGroup_iff.mp (multiWeyl_mem_unitary q hζ p1)
      rw [Matrix.star_eq_conjTranspose] at hUR
      have h1 := congrArg (· * (multiWeyl q ζ p1)ᴴ) hneg_mul
      rw [Matrix.mul_assoc, hUR, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at h1
      simp only [Pi.neg_apply] at h1
      calc (multiWeyl q ζ p1)ᴴ
          = (∏ i : Fin J, ((ζ i) ^ ((-p1 i)).2.val) ^ (-(p1 i).1).val)⁻¹ •
              ((∏ i : Fin J, ((ζ i) ^ ((-p1 i)).2.val) ^ (-(p1 i).1).val) • (multiWeyl q ζ p1)ᴴ) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (∏ i : Fin J, ((ζ i) ^ ((-p1 i)).2.val) ^ (-(p1 i).1).val)⁻¹ • multiWeyl q ζ (-p1) := by
            rw [← h1]
    rw [hconj, Matrix.smul_mul, hmul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        multiWeyl_trace q hζ (-p1 + p2)]
    have hne0 : -p1 + p2 ≠ 0 := by
      intro h0; exact h12 (neg_add_eq_zero.mp h0)
    simp [hne0]

/-- Rescaling a unitary `U ∈ U(D)` satisfying `U ^ n = c • 1` (`D > 0, n > 0`) to a unit-modulus
scalar multiple `U' = α • U` with `U' ^ n = 1`. -/
theorem rescale_unitary_scalar_pow {D n : ℕ} (hD : 0 < D) (hn : 0 < n)
    {U : Matrix (Fin D) (Fin D) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    {c : ℂ} (hpow : U ^ n = c • (1 : Matrix (Fin D) (Fin D) ℂ)) :
    ∃ α : ℂ, star α * α = 1 ∧ (α • U) ∈ Matrix.unitaryGroup (Fin D) ℂ ∧ (α • U) ^ n = 1 := by
  have hc_unit : star c * c = 1 := by
    have hUn : U ^ n ∈ Matrix.unitaryGroup (Fin D) ℂ := Submonoid.pow_mem _ hU n
    have h1 := unitary_conj_mul_eq_one hUn
    rw [hpow, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_one, Matrix.one_mul] at h1
    simpa using congrFun (congrFun h1 ⟨0, hD⟩) ⟨0, hD⟩
  have hc_ne : c ≠ 0 := fun h0 => by simp [h0] at hc_unit
  have hc_norm : ‖c‖ = 1 := by
    have hns : Complex.normSq c = 1 := by
      have h1 : (Complex.normSq c : ℂ) = 1 := by
        rw [← Complex.mul_conj, mul_comm, ← Complex.star_def, hc_unit]
      exact Complex.ofReal_injective h1
    have hsq : ‖c‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
    nlinarith [norm_nonneg c]
  have hlog_re : (Complex.log c).re = 0 := by rw [Complex.log_re, hc_norm, Real.log_one]
  let α : ℂ := Complex.exp (-(Complex.log c) / (n : ℂ))
  have hα_pow : α ^ n = c⁻¹ := by
    dsimp only [α]
    rw [← Complex.exp_nat_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsimp : (n : ℂ) * (-(Complex.log c) / (n : ℂ)) = -(Complex.log c) := by field_simp [hnC]
    rw [hsimp, Complex.exp_neg, Complex.exp_log hc_ne]
  have hα_unit : star α * α = 1 := by
    dsimp only [α]
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-(Complex.log c) / (n : ℂ)) = (Complex.log c) / (n : ℂ) := by
      rw [map_div₀, map_neg, map_natCast]
      have hlc : starRingEnd ℂ (Complex.log c) = -(Complex.log c) := by
        apply Complex.ext
        · simp [hlog_re]
        · simp
      rw [hlc, neg_neg]
    rw [hconj, ← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
  have hαU_unit : α • U ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα_unit, one_smul, unitary_conj_mul_eq_one hU]
  have hαU_pow : (α • U) ^ n = 1 := by
    rw [smul_pow, hα_pow, hpow, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  exact ⟨α, hα_unit, hαU_unit, hαU_pow⟩

/-- Ordered product of commuting unitaries `∏_i (u i)^(x i).val`. -/
private def uProd {D J : ℕ} {q : Fin J → ℕ}
    (u : Fin J → Matrix (Fin D) (Fin D) ℂ) (x : MultiIdx q) : Matrix (Fin D) (Fin D) ℂ :=
  (List.finRange J).foldr (fun i acc => (u i) ^ (x i).val * acc) 1

private lemma uProd_mem_unitary {D J : ℕ} {q : Fin J → ℕ}
    (u : Fin J → Matrix (Fin D) (Fin D) ℂ) (hu : ∀ i, u i ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (x : MultiIdx q) : uProd u x ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  unfold uProd
  induction (List.finRange J) with
  | nil => exact Submonoid.one_mem _
  | cons i l ih =>
    exact Submonoid.mul_mem _ (Submonoid.pow_mem _ (hu i) _) ih

private lemma uProd_mul_comm_single {D J : ℕ} {q : Fin J → ℕ}
    (u : Fin J → Matrix (Fin D) (Fin D) ℂ)
    (l : List (Fin J)) (M : Matrix (Fin D) (Fin D) ℂ)
    (hM : ∀ i ∈ l, M * u i = u i * M) (x : MultiIdx q) :
    M * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1 =
      l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1 * M := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons]
    have hMi : M * (u i) ^ (x i).val = (u i) ^ (x i).val * M :=
      Commute.pow_right (hM i (List.mem_cons_self ..)) _
    calc M * ((u i) ^ (x i).val * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1)
        = (M * (u i) ^ (x i).val) * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1 := (Matrix.mul_assoc _ _ _).symm
      _ = (u i) ^ (x i).val * (M * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1) := by
          rw [hMi, Matrix.mul_assoc]
      _ = (u i) ^ (x i).val * (l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1 * M) := by
          rw [ih (fun j hj => hM j (List.mem_cons_of_mem i hj))]
      _ = _ := (Matrix.mul_assoc _ _ _).symm

private lemma uProd_add {D J : ℕ} {q : Fin J → ℕ} [∀ i, NeZero (q i)]
    (u : Fin J → Matrix (Fin D) (Fin D) ℂ)
    (hpow : ∀ i, (u i) ^ (q i) = 1)
    (hcomm : ∀ i j, u i * u j = u j * u i)
    (x y : MultiIdx q) :
    uProd u (x + y) = uProd u x * uProd u y := by
  have hupow : ∀ (i : Fin J) (a b : ZMod (q i)),
      (u i) ^ (a + b).val = (u i) ^ a.val * (u i) ^ b.val := by
    intro i a b
    have hmod : (a + b).val = (a.val + b.val) % (q i) := ZMod.val_add a b
    have hdiv : a.val + b.val = (q i) * ((a.val + b.val) / (q i)) + (a.val + b.val) % (q i) :=
      (Nat.div_add_mod (a.val + b.val) (q i)).symm
    calc (u i) ^ (a + b).val = (u i) ^ ((a.val + b.val) % (q i)) := by rw [hmod]
      _ = ((u i) ^ (q i)) ^ ((a.val + b.val) / (q i)) * (u i) ^ ((a.val + b.val) % (q i)) := by
          rw [hpow i, one_pow, Matrix.one_mul]
      _ = (u i) ^ ((q i) * ((a.val + b.val) / (q i)) + (a.val + b.val) % (q i)) := by
          rw [← pow_mul, ← pow_add]
      _ = (u i) ^ (a.val + b.val) := by rw [← hdiv]
      _ = (u i) ^ a.val * (u i) ^ b.val := pow_add _ _ _
  unfold uProd
  suffices ∀ l : List (Fin J),
      l.foldr (fun i acc => (u i) ^ ((x + y) i).val * acc) 1 =
      l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1 *
      l.foldr (fun i acc => (u i) ^ (y i).val * acc) 1 from this (List.finRange J)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    simp only [Pi.add_apply, hupow i (x i) (y i)]
    have hcm : (u i) ^ (y i).val * l.foldr (fun j acc => (u j) ^ (x j).val * acc) 1 =
        l.foldr (fun j acc => (u j) ^ (x j).val * acc) 1 * (u i) ^ (y i).val :=
      uProd_mul_comm_single u l ((u i) ^ (y i).val)
        (fun j _ => Commute.pow_left (hcomm i j) _) x
    calc (u i) ^ (x i).val * (u i) ^ (y i).val *
          (l.foldr (fun j acc => (u j) ^ (x j).val * acc) 1 *
           l.foldr (fun j acc => (u j) ^ (y j).val * acc) 1)
        = (u i) ^ (x i).val *
          (((u i) ^ (y i).val * l.foldr (fun j acc => (u j) ^ (x j).val * acc) 1) *
           l.foldr (fun j acc => (u j) ^ (y j).val * acc) 1) := by simp only [Matrix.mul_assoc]
      _ = (u i) ^ (x i).val *
          ((l.foldr (fun j acc => (u j) ^ (x j).val * acc) 1 * (u i) ^ (y i).val) *
           l.foldr (fun j acc => (u j) ^ (y j).val * acc) 1) := by rw [hcm]
      _ = _ := by simp only [Matrix.mul_assoc]

private lemma uProd_single {D J : ℕ} {q : Fin J → ℕ} [∀ i, NeZero (q i)]
    (u : Fin J → Matrix (Fin D) (Fin D) ℂ) (i0 : Fin J) (a : ZMod (q i0)) :
    uProd u (Pi.single i0 a) = (u i0) ^ a.val := by
  unfold uProd
  have hfold : ∀ l : List (Fin J), l.Nodup →
      l.foldr (fun i acc => (u i) ^ (Pi.single (M := fun k => ZMod (q k)) i0 a i).val * acc) 1 =
      if i0 ∈ l then (u i0) ^ a.val else 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, ih hl.2, List.mem_cons]
      by_cases hj : j = i0
      · subst hj
        simp only [Pi.single_eq_same, true_or, ↓reduceIte, hl.1, Matrix.mul_one]
      · simp only [Pi.single_eq_of_ne hj, ZMod.val_zero, pow_zero, Matrix.one_mul, Ne.symm hj, false_or]
  rw [hfold (List.finRange J) (List.nodup_finRange J)]
  simp [List.mem_finRange]

private lemma w_mul_uProd {D J : ℕ} {q : Fin J → ℕ} [∀ i, NeZero (q i)]
    {ζ : Fin J → ℂ} (hζ : ∀ i, IsPrimitiveRoot (ζ i) (q i))
    (u w : Fin J → Matrix (Fin D) (Fin D) ℂ)
    (huw : ∀ i, u i * w i = (ζ i) • (w i * u i))
    (huw_off : ∀ i j, i ≠ j → u i * w j = w j * u i)
    (k : Fin J) (x : MultiIdx q) :
    w k * uProd u x = ((ζ k)⁻¹ ^ (x k).val) • (uProd u x * w k) := by
  have hwu : w k * u k = (ζ k)⁻¹ • (u k * w k) := by
    have hne : ζ k ≠ 0 := (hζ k).ne_zero (NeZero.ne (q k))
    calc w k * u k = (ζ k)⁻¹ • ((ζ k) • (w k * u k)) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (ζ k)⁻¹ • (u k * w k) := by rw [← huw k]
  have hwu_pow : ∀ m : ℕ, w k * (u k) ^ m = ((ζ k)⁻¹ ^ m) • ((u k) ^ m * w k) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mul_assoc, hwu, Matrix.smul_mul, Matrix.mul_assoc, ih,
          Matrix.mul_smul, smul_smul, pow_succ', Matrix.mul_assoc]
  unfold uProd
  have hfold : ∀ l : List (Fin J), l.Nodup →
      w k * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1 =
      (if k ∈ l then (ζ k)⁻¹ ^ (x k).val else 1) •
        (l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1 * w k) := by
    intro l hl
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, List.mem_cons]
      by_cases hjk : j = k
      · subst hjk
        have hnot : j ∉ l := hl.1
        have ihl := ih hl.2
        simp only [hnot, ↓reduceIte, one_smul] at ihl
        simp only [true_or, ↓reduceIte]
        calc w j * ((u j) ^ (x j).val * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1)
            = (w j * (u j) ^ (x j).val) * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1 :=
              (Matrix.mul_assoc _ _ _).symm
          _ = ((ζ j)⁻¹ ^ (x j).val) • ((u j) ^ (x j).val *
                (w j * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1)) := by
              rw [hwu_pow, Matrix.smul_mul, Matrix.mul_assoc]
          _ = ((ζ j)⁻¹ ^ (x j).val) • (((u j) ^ (x j).val *
                l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1) * w j) := by
              rw [ihl, Matrix.mul_assoc]
      · have hcm : w k * (u j) ^ (x j).val = (u j) ^ (x j).val * w k :=
          (Commute.pow_left (huw_off j k hjk) _).symm
        simp only [Ne.symm hjk, false_or]
        calc w k * ((u j) ^ (x j).val * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1)
            = (w k * (u j) ^ (x j).val) * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1 :=
              (Matrix.mul_assoc _ _ _).symm
          _ = (u j) ^ (x j).val * (w k * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1) := by
              rw [hcm, Matrix.mul_assoc]
          _ = (if k ∈ l then (ζ k)⁻¹ ^ (x k).val else 1) •
                (((u j) ^ (x j).val * l.foldr (fun i acc => (u i) ^ (x i).val * acc) 1) * w k) := by
              rw [ih hl.2, Matrix.mul_smul, Matrix.mul_assoc]
  rw [hfold (List.finRange J) (List.nodup_finRange J)]
  simp [List.mem_finRange]

/-- **M1 Theorem 1 Step 5 Local Weyl Unitary (`step5_weyl_local_unitary`, `appK_qss.tex` L268)**:
Given commuting Weyl generator pairs `(u i, w i)` on `ℂ^D` (`∏ i, q i = D`, `2 ≤ q i`,
`(u i)^(q i) = (w i)^(q i) = 1`, `u i * w i = ζ i • (w i * u i)`, and commuting across `i ≠ j`),
there exists a unitary isomorphism `T : Matrix (Fin D) (MultiIdx q) ℂ` (`Tᴴ * T = 1`, `T * Tᴴ = 1`)
conjugating every `u i` to `multiWeyl q ζ (Pi.single i (1, 0))` and every `w i` to
`multiWeyl q ζ (Pi.single i (0, 1))` (and hence every product `∏ i, u_i^{a_i} w_i^{b_i}` onto
`multiWeyl q ζ (fun i => (a i, b i))`). -/
theorem step5_weyl_local_unitary {D J : ℕ} (hD : 0 < D)
    (q : Fin J → ℕ) [∀ i, NeZero (q i)] (hq : ∀ i, 2 ≤ q i)
    (hprod : ∏ i : Fin J, q i = D)
    (ζ : Fin J → ℂ) (hζ : ∀ i, IsPrimitiveRoot (ζ i) (q i))
    (u w : Fin J → Matrix (Fin D) (Fin D) ℂ)
    (hu_unit : ∀ i, u i ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hw_unit : ∀ i, w i ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hu_pow : ∀ i, (u i) ^ (q i) = 1)
    (hw_pow : ∀ i, (w i) ^ (q i) = 1)
    (huw : ∀ i, u i * w i = (ζ i) • (w i * u i))
    (hu_comm : ∀ i j, u i * u j = u j * u i)
    (hw_comm : ∀ i j, w i * w j = w j * w i)
    (huw_off : ∀ i j, i ≠ j → u i * w j = w j * u i) :
    ∃ T : Matrix (Fin D) (MultiIdx q) ℂ,
      Tᴴ * T = 1 ∧ T * Tᴴ = 1 ∧
      (∀ i : Fin J, Tᴴ * u i * T = multiWeyl q ζ (Pi.single i (1, 0))) ∧
      (∀ i : Fin J, Tᴴ * w i * T = multiWeyl q ζ (Pi.single i (0, 1))) := by
  classical
  -- 1. Simultaneously diagonalize `{w i}` to find a joint unit eigenvector `η`:
  rcases Quantum.simul_diag_commuting_unitaries (fun i => ⟨w i, hw_unit i⟩) hw_comm with ⟨V, hV⟩
  let idx0 : Fin D := ⟨0, hD⟩
  let η : Fin D → ℂ := fun r => (V : Matrix (Fin D) (Fin D) ℂ) r idx0
  have hη_unit : ∑ r : Fin D, star (η r) * η r = 1 := by
    have h := congrFun (congrFun (unitary_conj_mul_eq_one V.2) idx0) idx0
    simpa [η, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hη_eig : ∀ i : Fin J, ∃ lam : ℂ, lam ^ (q i) = 1 ∧ w i *ᵥ η = lam • η := by
    intro i
    rcases hV i with ⟨d, _, hd⟩
    change w i = (V : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal d * (V : Matrix (Fin D) (Fin D) ℂ)ᴴ at hd
    refine ⟨d idx0, ?_, ?_⟩
    · have hpow_d : (Matrix.diagonal d) ^ (q i) = 1 := by
        have h1 : (V : Matrix (Fin D) (Fin D) ℂ)ᴴ * (w i) ^ (q i) * (V : Matrix (Fin D) (Fin D) ℂ) =
            (Matrix.diagonal d) ^ (q i) := by
          have hconj_pow : ∀ m : ℕ,
              ((V : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal d * (V : Matrix (Fin D) (Fin D) ℂ)ᴴ) ^ m =
              (V : Matrix (Fin D) (Fin D) ℂ) * (Matrix.diagonal d) ^ m * (V : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
            intro m; induction m with
            | zero => simp [unitary_mul_conj_eq_one V.2]
            | succ m ih =>
              rw [pow_succ, ih, pow_succ]
              calc (V : Matrix (Fin D) (Fin D) ℂ) * (Matrix.diagonal d) ^ m * (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
                    ((V : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal d * (V : Matrix (Fin D) (Fin D) ℂ)ᴴ)
                  = (V : Matrix (Fin D) (Fin D) ℂ) * (Matrix.diagonal d) ^ m *
                      ((V : Matrix (Fin D) (Fin D) ℂ)ᴴ * (V : Matrix (Fin D) (Fin D) ℂ)) *
                      Matrix.diagonal d * (V : Matrix (Fin D) (Fin D) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
                _ = _ := by rw [unitary_conj_mul_eq_one V.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [hd, hconj_pow]
          simp only [← Matrix.mul_assoc, unitary_conj_mul_eq_one V.2, Matrix.one_mul]
          rw [Matrix.mul_assoc, unitary_conj_mul_eq_one V.2, Matrix.mul_one]
        rw [hw_pow i, Matrix.mul_one, unitary_conj_mul_eq_one V.2] at h1
        exact h1.symm
      have h00 := congrFun (congrFun hpow_d idx0) idx0
      simpa [Matrix.diagonal_pow] using h00
    · ext r
      rw [hd]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, Pi.smul_apply, smul_eq_mul, η, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc ∑ c : Fin D, (∑ k : Fin D, (V : Matrix (Fin D) (Fin D) ℂ) r k * d k *
              star ((V : Matrix (Fin D) (Fin D) ℂ) c k)) * (V : Matrix (Fin D) (Fin D) ℂ) c idx0
          = ∑ k : Fin D, (V : Matrix (Fin D) (Fin D) ℂ) r k * d k *
              ∑ c : Fin D, star ((V : Matrix (Fin D) (Fin D) ℂ) c k) * (V : Matrix (Fin D) (Fin D) ℂ) c idx0 := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        _ = d idx0 * (V : Matrix (Fin D) (Fin D) ℂ) r idx0 := by
            rw [Finset.sum_eq_single idx0]
            · rw [hη_unit, mul_one, mul_comm]
            · intro k _ hk
              have h0 := congrFun (congrFun (unitary_conj_mul_eq_one V.2) k) idx0
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hk, ↓reduceIte] at h0
              rw [h0, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ idx0) hm
  -- 2. Shift `η` to `η0 := uProd u s *ᵥ η` with `w i *ᵥ η0 = η0`:
  have hex_s : ∀ i : Fin J, ∃ si : ZMod (q i), w i *ᵥ η = ((ζ i) ^ si.val) • η := by
    intro i
    rcases hη_eig i with ⟨lam, hlam_pow, hlam⟩
    rcases (hζ i).eq_pow_of_pow_eq_one hlam_pow with ⟨m, hm, rfl⟩
    refine ⟨(m : ZMod (q i)), ?_⟩
    rwa [ZMod.val_natCast_of_lt hm]
  choose s hs using hex_s
  let η0 : Fin D → ℂ := uProd u s *ᵥ η
  have hη0_unit : ∑ r : Fin D, star (η0 r) * η0 r = 1 := by
    have hU := unitary_conj_mul_eq_one (uProd_mem_unitary u hu_unit s)
    have h1 : star η0 ⬝ᵥ η0 = star η ⬝ᵥ η := by
      dsimp only [η0]
      have hst : star (uProd u s *ᵥ η) = star η ᵥ* (uProd u s)ᴴ := by
        ext r; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, star_sum, mul_comm]
      rw [hst, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
    simpa [dotProduct, Pi.star_apply] using h1.trans hη_unit
  have hη0_fix : ∀ i : Fin J, w i *ᵥ η0 = η0 := by
    intro i
    dsimp only [η0]
    rw [Matrix.mulVec_mulVec, w_mul_uProd hζ u w huw huw_off i s, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, hs i, Matrix.mulVec_smul, smul_smul, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ ((hζ i).ne_zero (NeZero.ne (q i)))), one_smul]
  -- 3. Define orthonormal basis `b x := uProd u (-x) *ᵥ η0` and unitary `T r x := b x r`:
  let b : MultiIdx q → (Fin D → ℂ) := fun x => uProd u (-x) *ᵥ η0
  have hb_w_eig : ∀ (i : Fin J) (x : MultiIdx q),
      w i *ᵥ b x = ((ζ i) ^ (x i).val) • b x := by
    intro i x
    dsimp only [b]
    rw [Matrix.mulVec_mulVec, w_mul_uProd hζ u w huw huw_off i (-x), Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, hη0_fix i]
    congr 1
    -- `((ζ i)⁻¹) ^ (-x i).val = (ζ i) ^ (x i).val`:
    have hneg_val : ((ζ i) ^ (-x i).val) * ((ζ i) ^ (x i).val) = 1 := by
      have hmod : ((-x i) + x i).val = ((-x i).val + (x i).val) % (q i) := ZMod.val_add (-x i) (x i)
      rw [neg_add_cancel, ZMod.val_zero] at hmod
      have hdiv : (q i) ∣ (-x i).val + (x i).val := Nat.dvd_of_mod_eq_zero hmod.symm
      rw [← pow_add]
      exact ((hζ i).pow_eq_one_iff_dvd _).mpr hdiv
    rw [inv_pow]
    exact mul_left_cancel₀ (pow_ne_zero _ ((hζ i).ne_zero (NeZero.ne (q i)))) (by
      rw [mul_inv_cancel₀ (pow_ne_zero _ ((hζ i).ne_zero (NeZero.ne (q i))))]
      simp only [Pi.neg_apply]
      exact hneg_val.symm)
  have hb_u_act : ∀ (i : Fin J) (x : MultiIdx q), u i *ᵥ b x = b (x - Pi.single i 1) := by
    intro i x
    dsimp only [b]
    have h1 : (1 : ZMod (q i)).val = 1 := ZMod.val_one'' (by have := hq i; omega)
    have hsingle : u i = uProd (q := q) u (Pi.single (M := fun j => ZMod (q j)) i 1) := by
      rw [uProd_single u i 1, h1, pow_one]
    rw [Matrix.mulVec_mulVec, hsingle, ← uProd_add u hu_pow hu_comm]
    congr 2; abel
  have hb_orth : ∀ y x : MultiIdx q, ∑ r : Fin D, star (b y r) * b x r = if y = x then 1 else 0 := by
    intro y x
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, b]
      have hU := unitary_conj_mul_eq_one (uProd_mem_unitary u hu_unit (-y))
      have h1 : star (uProd u (-y) *ᵥ η0) ⬝ᵥ (uProd u (-y) *ᵥ η0) = star η0 ⬝ᵥ η0 := by
        have hst : star (uProd u (-y) *ᵥ η0) = star η0 ᵥ* (uProd u (-y))ᴴ := by
          ext r; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, star_sum, mul_comm]
        rw [hst, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
      simpa [dotProduct, Pi.star_apply] using h1.trans hη0_unit
    · simp only [hyx, ↓reduceIte]
      have hex : ∃ i : Fin J, y i ≠ x i := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      rcases hex with ⟨i, hi⟩
      have hwi_eq : star (w i *ᵥ b y) ⬝ᵥ (w i *ᵥ b x) = star (b y) ⬝ᵥ b x := by
        have hst : star (w i *ᵥ b y) = star (b y) ᵥ* (w i)ᴴ := by
          ext r; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, star_sum, mul_comm]
        rw [hst, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, unitary_conj_mul_eq_one (hw_unit i),
            Matrix.vecMul_one]
      rw [hb_w_eig i y, hb_w_eig i x] at hwi_eq
      have hscal : (star ((ζ i) ^ (y i).val) * (ζ i) ^ (x i).val) * (star (b y) ⬝ᵥ b x) = star (b y) ⬝ᵥ b x := by
        simpa [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm] using hwi_eq
      have hne1 : star ((ζ i) ^ (y i).val) * (ζ i) ^ (x i).val ≠ 1 := by
        intro h1
        have hζ_norm : star (ζ i) * ζ i = 1 := by
          have hn : ‖ζ i‖ = 1 := (hζ i).norm'_eq_one (NeZero.ne (q i))
          have hns : Complex.normSq (ζ i) = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
          rw [Complex.star_def, mul_comm, Complex.mul_conj, hns, Complex.ofReal_one]
        have hpow_norm : star ((ζ i) ^ (y i).val) * (ζ i) ^ (y i).val = 1 := by
          rw [star_pow, ← mul_pow, hζ_norm, one_pow]
        have heq_pow : (ζ i) ^ (y i).val = (ζ i) ^ (x i).val := by
          calc (ζ i) ^ (y i).val = (ζ i) ^ (y i).val * (star ((ζ i) ^ (y i).val) * (ζ i) ^ (x i).val) := by
                rw [h1, mul_one]
            _ = (star ((ζ i) ^ (y i).val) * (ζ i) ^ (y i).val) * (ζ i) ^ (x i).val := by ring
            _ = (ζ i) ^ (x i).val := by rw [hpow_norm, one_mul]
        have hval_eq : (y i).val = (x i).val := (hζ i).pow_inj (y i).val_lt (x i).val_lt heq_pow
        exact hi (ZMod.val_injective (q i) hval_eq)
      have h0 : (star ((ζ i) ^ (y i).val) * (ζ i) ^ (x i).val - 1) * (star (b y) ⬝ᵥ b x) = 0 := by
        linear_combination hscal
      have hdot0 : star (b y) ⬝ᵥ b x = 0 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)
      simpa [dotProduct, Pi.star_apply] using hdot0
  let T : Matrix (Fin D) (MultiIdx q) ℂ := Matrix.of fun r x => b x r
  have hTL : Tᴴ * T = 1 := by
    ext y x
    simpa [T, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hb_orth y x
  have hcard_idx : Fintype.card (Fin D) = Fintype.card (MultiIdx q) := by
    rw [Fintype.card_fin, Fintype.card_pi]
    simp [ZMod.card, hprod]
  let eIdx : Fin D ≃ MultiIdx q := Fintype.equivOfCardEq hcard_idx
  have hTR : T * Tᴴ = 1 := by
    let Tsq : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun r c => T r (eIdx c)
    have hTsqL : Tsqᴴ * Tsq = 1 := by
      ext c1 c2
      have h := congrFun (congrFun hTL (eIdx c1)) (eIdx c2)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Tsq, Matrix.of_apply,
        eIdx.injective.eq_iff] at h ⊢
      exact h
    have hTsqR : Tsq * Tsqᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hTsqL)
    ext r1 r2
    have h := congrFun (congrFun hTsqR r1) r2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Tsq, Matrix.of_apply] at h ⊢
    rw [← Equiv.sum_comp eIdx (fun x => T r1 x * star (T r2 x))]
    exact h
  refine ⟨T, hTL, hTR, ?_, ?_⟩
  · intro i
    ext y x
    have h1 : (Tᴴ * u i * T) y x = ∑ r : Fin D, star (b y r) * (u i *ᵥ b x) r := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, T, Matrix.of_apply]
      calc ∑ k : Fin D, (∑ r : Fin D, star (b y r) * u i r k) * b x k
          = ∑ r : Fin D, ∑ k : Fin D, star (b y r) * (u i r k * b x k) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
        _ = _ := Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [h1, hb_u_act i x, hb_orth y (x - Pi.single i 1)]
    simp only [multiWeyl, Matrix.of_apply, weylOp]
    by_cases hy : y = x - Pi.single i 1
    · subst hy
      simp only [↓reduceIte]
      symm
      refine Finset.prod_eq_one fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    · simp only [hy, ↓reduceIte]
      have hex : ∃ k : Fin J, y k ≠ (x - Pi.single (M := fun j => ZMod (q j)) i 1) k := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      rcases hex with ⟨k, hk⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      by_cases hki : k = i
      · subst hki; simp only [Pi.sub_apply, Pi.single_eq_same] at hk; simp [hk]
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hki, sub_zero] at hk
        simp [Pi.single_eq_of_ne hki, hk]
  · intro i
    ext y x
    have h1 : (Tᴴ * w i * T) y x = ∑ r : Fin D, star (b y r) * (w i *ᵥ b x) r := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, T, Matrix.of_apply]
      calc ∑ k : Fin D, (∑ r : Fin D, star (b y r) * w i r k) * b x k
          = ∑ r : Fin D, ∑ k : Fin D, star (b y r) * (w i r k * b x k) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
        _ = _ := Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [h1, hb_w_eig i x]
    have hsm : (∑ r : Fin D, star (b y r) * (((ζ i) ^ (x i).val) • b x) r) =
        ((ζ i) ^ (x i).val) * ∑ r : Fin D, star (b y r) * b x r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsm, hb_orth y x]
    simp only [multiWeyl, Matrix.of_apply, weylOp]
    have h1val : (1 : ZMod (q i)).val = 1 := ZMod.val_one'' (by have := hq i; omega)
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, mul_one]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : (∏ k ∈ Finset.univ.erase i,
          if y k = y k - (Pi.single (M := fun j => ZMod (q j) × ZMod (q j)) i (0, 1) k).1 then
            ((ζ k) ^ (Pi.single (M := fun j => ZMod (q j) × ZMod (q j)) i (0, 1) k).2.val) ^ (y k).val else 0) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [Pi.single_eq_of_ne hki]
      rw [hrest, mul_one]
      simp [h1val]
    · simp only [hyx, ↓reduceIte, mul_zero]
      have hex : ∃ k : Fin J, y k ≠ x k := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      rcases hex with ⟨k, hk⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      by_cases hki : k = i
      · subst hki; simp [hk]
      · simp [Pi.single_eq_of_ne hki, hk]

/-- Explicit equivalence `ZMod 2 ≃ Fin 2` sending `0 ↦ 0` and `1 ↦ 1`. -/
def zmod2EquivFin2 : ZMod 2 ≃ Fin 2 where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.val : ZMod 2)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)

/-- For `q = 2` and `ζ = -1`, `weylOp 2 (-1) p` matches `Layer3.pauliW2 p` on `zmod2EquivFin2`. -/
theorem weylOp_two_eq_pauliW2 (p : ZMod 2 × ZMod 2) :
    Matrix.reindex zmod2EquivFin2 zmod2EquivFin2 (weylOp 2 (-1) p) = Layer3.pauliW2 p := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hs01 : (0 : ZMod 2) - 1 = 1 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  rcases p with ⟨a, b⟩
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [weylOp, Layer3.pauliW2, Matrix.reindex_apply, Matrix.submatrix_apply, zmod2EquivFin2,
      hs01, h01, h10, hv0, hv1]

end MultiWeyl

end M1Lean.OperatorRigidity
