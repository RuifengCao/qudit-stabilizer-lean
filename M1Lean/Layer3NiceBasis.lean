module

public import M1Lean.Layer3Spec
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Analysis.Real.Sqrt

/-!
# Nice Error Bases, Symplectic Bases, and Steane Clifford Uniqueness
(M1 Supplementary Lemmas 10.6 & 10.7, `appK_qss.tex` lines 205-248)

Formalizes the finite-dimensional linear-algebraic and Clifford core of M1 Theorem 1 & Corollary 1:
1. **`lemma10_6_nice_error_basis`**: every Knill nice error basis `U : G → U(D)` indexed by a
   finite abelian group `G` (`|G| = D^2`, `D ≥ 2`) determines a projective multiplier `μ` of unit
   modulus and a nondegenerate alternating bicharacter `ω(g, h) = μ(g, h) / μ(h, g)` satisfying
   `U g * U h = ω g h • (U h * U g)`.
2. **`lemma10_7_symplectic_basis`**: every 4-element 2-torsion abelian group `G` carrying a
   nondegenerate alternating bicharacter `ω` admits a symplectic isomorphism
   `e : (ZMod 2 × ZMod 2) ≃+ G` with `ω (e (a, b)) (e (a', b')) = (-1)^(a*b' - b*a')`.
3. **`pauliW2_isNiceErrorBasis` & `steane_gl2_symplectic_clifford_uniqueness`**: the single-qubit
   Weyl operators `pauliW2` form a nice error basis, and every `M : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2)`
   preserves the symplectic form and is implemented up to 4th-root phases on `pauliW2` by an
   explicit single-qubit Clifford unitary in `{1, H, S, H*S, S*H, H*S*H}`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace M1Lean.Layer3

/-! ## 1. Supplementary Lemma 10.6: Nice Error Basis Commutator Bicharacter -/

section NiceErrorBasis

private theorem mul_star_self_of_unitary {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin D) ℂ) : Aᴴ * A = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp hA)

private theorem smul_eq_of_unitary {D : ℕ} (hD : 0 < D) {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin D) ℂ) {c1 c2 : ℂ} (h : c1 • A = c2 • A) : c1 = c2 := by
  have h1 : Aᴴ * (c1 • A) = Aᴴ * (c2 • A) := congrArg (Aᴴ * ·) h
  rw [Matrix.mul_smul, Matrix.mul_smul, mul_star_self_of_unitary hA] at h1
  have h00 := congrFun (congrFun h1 ⟨0, hD⟩) ⟨0, hD⟩
  simpa using h00

private theorem unitary_mul_mem {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin D) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    A * B ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  Submonoid.mul_mem _ hA hB

/-- **M1 Supplementary Lemma 10.6 (`lemma10_6_nice_error_basis`)**:
Given a nice error basis `U : G → U(D)` (`D ≥ 2`) indexed by a finite abelian group `G` of order
`D^2`, there exist a unit-modulus projective multiplier `μ : G → G → ℂ` and a nondegenerate
alternating bicharacter `ω : G → G → ℂ` such that `U g * U h = μ g h • U (g + h)` and
`U g * U h = ω g h • (U h * U g)` for all `g, h : G`. -/
theorem lemma10_6_nice_error_basis
    {D : ℕ} (hD : 2 ≤ D)
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U : G → Matrix (Fin D) (Fin D) ℂ)
    (hU : IsNiceErrorBasis D (Multiplicative G) (fun g => U (Multiplicative.toAdd g))) :
    ∃ (μ ω : G → G → ℂ),
      (∀ g h : G, U g * U h = μ g h • U (g + h)) ∧
      (∀ g h : G, star (μ g h) * μ g h = 1) ∧
      (∀ g h : G, U g * U h = ω g h • (U h * U g)) ∧
      IsAltBicharacter G ω := by
  have hD0 : 0 < D := by omega
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU_unit : ∀ g : G, U g ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    fun g => hU.unitary_mem (Multiplicative.ofAdd g)
  have hU_orth : ∀ g h : G, Matrix.trace ((U g)ᴴ * U h) = if g = h then (D : ℂ) else 0 := by
    intro g h
    have ho := hU.hs_orth (Multiplicative.ofAdd g) (Multiplicative.ofAdd h)
    have hiff : (Multiplicative.ofAdd g = Multiplicative.ofAdd h) ↔ (g = h) :=
      Multiplicative.ofAdd.injective.eq_iff
    simpa [hiff] using ho
  have hU_mul : ∀ g h : G, ∃ c : ℂ, U g * U h = c • U (g + h) := fun g h => by
    simpa [ofAdd_add] using hU.mul_up_to_scalar (Multiplicative.ofAdd g) (Multiplicative.ofAdd h)
  let μ : G → G → ℂ := fun g h => Classical.choose (hU_mul g h)
  have hμ : ∀ g h : G, U g * U h = μ g h • U (g + h) :=
    fun g h => Classical.choose_spec (hU_mul g h)
  have hμ_norm : ∀ g h : G, star (μ g h) * μ g h = 1 := by
    intro g h
    have h1 : (U g * U h)ᴴ * (U g * U h) = 1 :=
      mul_star_self_of_unitary (unitary_mul_mem (hU_unit g) (hU_unit h))
    rw [hμ g h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_star_self_of_unitary (hU_unit (g + h))] at h1
    have h00 := congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
    simpa using h00
  have hμ_ne : ∀ g h : G, μ g h ≠ 0 := by
    intro g h h0
    have hn := hμ_norm g h
    simp [h0] at hn
  let ω : G → G → ℂ := fun g h => μ g h / μ h g
  have hcomm : ∀ g h : G, U g * U h = ω g h • (U h * U g) := by
    intro g h
    rw [hμ g h, hμ h g, smul_smul, add_comm h g]
    have hdiv : ω g h * μ h g = μ g h := div_mul_cancel₀ (μ g h) (hμ_ne h g)
    rw [hdiv]
  have hω_inv : ∀ g h : G, ω g h * ω h g = 1 := by
    intro g h
    dsimp only [ω]
    have h1 := hμ_ne g h
    have h2 := hμ_ne h g
    field_simp [h1, h2]
  have hω_alt : ∀ g : G, ω g g = 1 := fun g => div_self (hμ_ne g g)
  have hω_left : ∀ g1 g2 h : G, ω (g1 + g2) h = ω g1 h * ω g2 h := by
    intro g1 g2 h
    have hA : (U g1 * U g2) * U h = ω (g1 + g2) h • (U h * (U g1 * U g2)) := by
      rw [hμ g1 g2, Matrix.smul_mul, hcomm (g1 + g2) h, smul_smul, mul_comm (μ g1 g2),
          ← smul_smul, ← Matrix.mul_smul]
    have hB : (U g1 * U g2) * U h = (ω g1 h * ω g2 h) • (U h * (U g1 * U g2)) := by
      rw [Matrix.mul_assoc, hcomm g2 h, Matrix.mul_smul, ← Matrix.mul_assoc, hcomm g1 h,
          Matrix.smul_mul, smul_smul, mul_comm (ω g2 h), Matrix.mul_assoc]
    exact smul_eq_of_unitary hD0
      (unitary_mul_mem (hU_unit h) (unitary_mul_mem (hU_unit g1) (hU_unit g2)))
      (hA.symm.trans hB)
  have hω_right : ∀ g x1 x2 : G, ω g (x1 + x2) = ω g x1 * ω g x2 := by
    intro g x1 x2
    have hne2 : ω x1 g ≠ 0 := fun h0 => by have := hω_inv g x1; simp [h0] at this
    have hne3 : ω x2 g ≠ 0 := fun h0 => by have := hω_inv g x2; simp [h0] at this
    have h1 : ω g (x1 + x2) * ω (x1 + x2) g = 1 := hω_inv g (x1 + x2)
    have h2 : (ω g x1 * ω g x2) * (ω x1 g * ω x2 g) = 1 := by
      calc (ω g x1 * ω g x2) * (ω x1 g * ω x2 g)
          = (ω g x1 * ω x1 g) * (ω g x2 * ω x2 g) := by ring
        _ = 1 * 1 := by rw [hω_inv g x1, hω_inv g x2]
        _ = 1 := one_mul 1
    rw [hω_left x1 x2 g] at h1
    have hprod : ω g (x1 + x2) * (ω x1 g * ω x2 g) = (ω g x1 * ω g x2) * (ω x1 g * ω x2 g) :=
      h1.trans h2.symm
    exact mul_right_cancel₀ (mul_ne_zero hne2 hne3) hprod
  have hω_nondeg : ∀ g : G, (∀ h : G, ω g h = 1) → g = 0 := by
    intro g htriv
    have hcomm_all : ∀ h : G, U g * U h = U h * U g := by
      intro h; rw [hcomm g h, htriv h, one_smul]
    -- Show `Φ : (G → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ` is surjective by injectivity + equal finrank.
    let Φ : (G → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
      { toFun := fun α => ∑ h : G, α h • U h
        map_add' := fun α β => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c α => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro α hα
      funext k
      have htr : Matrix.trace ((U k)ᴴ * Φ α) = 0 := by rw [hα, Matrix.mul_zero, Matrix.trace_zero]
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at htr
      rw [Matrix.mul_sum, Matrix.trace_sum] at htr
      have hterm : ∀ h : G, Matrix.trace ((U k)ᴴ * (α h • U h)) = if h = k then α k * (D : ℂ) else 0 := by
        intro h
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hU_orth k h]
        by_cases hhk : h = k
        · subst hhk; simp
        · have hkh : k ≠ h := Ne.symm hhk
          simp [hhk, hkh]
      simp_rw [hterm, Finset.sum_ite_eq'] at htr
      simp only [Finset.mem_univ, ↓reduceIte] at htr
      exact (mul_eq_zero.mp htr).resolve_right hD_ne
    have hcard_G : Fintype.card G = D ^ 2 := by
      simpa using hU.card_G
    have hfr_dom : Module.finrank ℂ (G → ℂ) = D ^ 2 := by
      rw [Module.finrank_pi, hcard_G]
    let eMat : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] (Fin D × Fin D → ℂ) :=
      { toFun := fun M p => M p.1 p.2
        invFun := fun f => Matrix.of fun i j => f (i, j)
        left_inv := fun M => by ext i j; rfl
        right_inv := fun f => by ext ⟨i, j⟩; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfr_cod : Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) = D ^ 2 := by
      rw [eMat.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]
    have hrange_top : LinearMap.range Φ = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hΦ_inj, hfr_dom, hfr_cod]
    have hΦ_surj : Function.Surjective Φ := LinearMap.range_eq_top.mp hrange_top
    have hcomm_mat : ∀ M : Matrix (Fin D) (Fin D) ℂ, U g * M = M * U g := by
      intro M
      rcases hΦ_surj M with ⟨α, rfl⟩
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, hcomm_all h]
    -- Commuting with every elementary matrix `E i j` forces `U g = c • 1`.
    let E : Fin D → Fin D → Matrix (Fin D) (Fin D) ℂ :=
      fun i j => Matrix.of fun r c => if r = i ∧ c = j then 1 else 0
    have hmul_E : ∀ (A : Matrix (Fin D) (Fin D) ℂ) (i j r c : Fin D),
        (A * E i j) r c = if c = j then A r i else 0 := by
      intro A i j r c
      simp only [Matrix.mul_apply, E, Matrix.of_apply]
      by_cases hcj : c = j
      · subst hcj
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp [hcj]
    have hE_mul : ∀ (A : Matrix (Fin D) (Fin D) ℂ) (i j r c : Fin D),
        (E i j * A) r c = if r = i then A j c else 0 := by
      intro A i j r c
      simp only [Matrix.mul_apply, E, Matrix.of_apply]
      by_cases hri : r = i
      · subst hri
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · simp [hri]
    let cG : ℂ := U g ⟨0, hD0⟩ ⟨0, hD0⟩
    have hUg_scalar : U g = cG • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      ext r c
      by_cases hrc : r = c
      · subst hrc
        have hEq := congrFun (congrFun (hcomm_mat (E r ⟨0, hD0⟩)) r) ⟨0, hD0⟩
        rw [hmul_E, hE_mul] at hEq
        simp only [↓reduceIte] at hEq
        simp [cG, hEq]
      · have hEq := congrFun (congrFun (hcomm_mat (E c c)) r) c
        rw [hmul_E, hE_mul] at hEq
        simp only [↓reduceIte, hrc] at hEq
        simp [hrc, hEq]
    have hcG_ne : cG ≠ 0 := by
      intro h0
      have hu := mul_star_self_of_unitary (hU_unit g)
      rw [hUg_scalar, h0, zero_smul, Matrix.conjTranspose_zero, Matrix.zero_mul] at hu
      have h00 := congrFun (congrFun hu ⟨0, hD0⟩) ⟨0, hD0⟩
      simp at h00
    -- Also `U 0 * U 0 = μ 0 0 • U 0` with `U 0` unitary gives `U 0 = μ 0 0 • 1`.
    have hU0_scalar : U 0 = μ 0 0 • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      have h00 := hμ 0 0
      rw [add_zero] at h00
      have h1 : (U 0)ᴴ * (U 0 * U 0) = (U 0)ᴴ * (μ 0 0 • U 0) := congrArg ((U 0)ᴴ * ·) h00
      rw [← Matrix.mul_assoc, Matrix.mul_smul, mul_star_self_of_unitary (hU_unit 0), Matrix.one_mul] at h1
      exact h1
    have htr0g : Matrix.trace ((U 0)ᴴ * U g) = (star (μ 0 0) * cG) * (D : ℂ) := by
      rw [hU0_scalar, hUg_scalar, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_smul,
          Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have htr_ne : Matrix.trace ((U 0)ᴴ * U g) ≠ 0 := by
      rw [htr0g]
      have hst_ne : star (μ 0 0) ≠ 0 := star_ne_zero.mpr (hμ_ne 0 0)
      exact mul_ne_zero (mul_ne_zero hst_ne hcG_ne) hD_ne
    have horth0g := hU_orth 0 g
    by_contra hg0
    have h0ne : (0 : G) ≠ g := Ne.symm hg0
    simp only [h0ne, ↓reduceIte] at horth0g
    exact htr_ne horth0g
  exact ⟨μ, ω, hμ, hμ_norm, hcomm, ⟨hω_left, hω_right, hω_alt, hω_nondeg⟩⟩

end NiceErrorBasis

/-! ## 2. Supplementary Lemma 10.7: Symplectic Basis for 2-Torsion Order-4 Groups -/

section SymplecticBasis

/-- Standard alternating bicharacter on `ZMod 2 × ZMod 2`: `(-1)^(a * b' - b * a')`. -/
def stdSympForm2 (p q : ZMod 2 × ZMod 2) : ℂ :=
  (-1 : ℂ) ^ ((p.1 * q.2 - p.2 * q.1).val)

private theorem zmod2_val_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
  decide

/-- **M1 Supplementary Lemma 10.7 (`lemma10_7_symplectic_basis`)**:
Every finite abelian group `G` of order `4` with `2 • g = 0` carrying a nondegenerate alternating
bicharacter `ω` admits an additive isomorphism `e : (ZMod 2 × ZMod 2) ≃+ G` pulling `ω` back to
the standard symplectic form `(-1)^(a * b' - b * a')`. -/
theorem lemma10_7_symplectic_basis
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4)
    (h2 : ∀ g : G, (2 : ℕ) • g = 0)
    {ω : G → G → ℂ} (hω : IsAltBicharacter G ω) :
    ∃ e : (ZMod 2 × ZMod 2) ≃+ G,
      ∀ p q : ZMod 2 × ZMod 2, ω (e p) (e q) = stdSympForm2 p q := by
  have hω_zero_right : ∀ x : G, ω x 0 = 1 := by
    intro x
    have h1 := hω.map_add_right x 0 0
    rw [add_zero] at h1
    have hne : ω x 0 ≠ 0 := by
      intro h0
      have h2' := hω.map_add_right x 0 x
      rw [zero_add, h0, zero_mul, hω.alt x] at h2'
      norm_num at h2'
    exact mul_left_cancel₀ hne (by simpa using h1.symm)
  have hω_zero_left : ∀ y : G, ω 0 y = 1 := by
    intro y
    have h1 := hω.map_add_left 0 0 y
    rw [add_zero] at h1
    have hne : ω 0 y ≠ 0 := by
      intro h0
      have h2' := hω.map_add_left 0 y y
      rw [zero_add, h0, zero_mul, hω.alt y] at h2'
      norm_num at h2'
    exact mul_left_cancel₀ hne (by simpa using h1.symm)
  have hω_sq : ∀ x y : G, (ω x y) ^ 2 = 1 := by
    intro x y
    rw [sq, ← hω.map_add_right x y y, ← two_nsmul, h2 y, hω_zero_right]
  have hω_sym : ∀ x y : G, ω y x = ω x y := by
    intro x y
    have h1 := hω.alt (x + y)
    rw [hω.map_add_left, hω.map_add_right, hω.map_add_right, hω.alt x, hω.alt y,
        one_mul, mul_one] at h1
    have hsq := hω_sq x y
    calc ω y x = ω y x * 1 := (mul_one _).symm
      _ = ω y x * (ω x y * ω x y) := by rw [← sq, hsq]
      _ = (ω x y * ω y x) * ω x y := by ring
      _ = 1 * ω x y := by rw [h1]
      _ = ω x y := one_mul _
  -- Pick `e1 ≠ 0` (possible since `|G| = 4 > 1`).
  have hex1 : ∃ e1 : G, e1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton G := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have hle : Fintype.card G ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  rcases hex1 with ⟨e1, he1_ne⟩
  -- By nondegeneracy, pick `e2` with `ω e1 e2 ≠ 1`, hence `ω e1 e2 = -1`.
  have hex2 : ∃ e2 : G, ω e1 e2 ≠ 1 := by
    by_contra hall
    push Not at hall
    exact he1_ne (hω.nondeg e1 hall)
  rcases hex2 with ⟨e2, he2_ne1⟩
  have hω12 : ω e1 e2 = -1 := by
    have hsq : (ω e1 e2) ^ 2 = 1 := hω_sq e1 e2
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd h1 he2_ne1
    · exact hm1
  have hω21 : ω e2 e1 = -1 := (hω_sym e1 e2).trans hω12
  have hnsmul_zmod2 : ∀ (x y : ZMod 2) (g : G),
      (x + y).val • g = x.val • g + y.val • g := by
    intro x y g
    rcases zmod2_val_cases x with rfl | rfl <;> rcases zmod2_val_cases y with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
      rw [h11, ZMod.val_zero, zero_smul, ZMod.val_one, one_smul, ← two_nsmul, h2 g]
  let φ : (ZMod 2 × ZMod 2) →+ G :=
    { toFun := fun p => p.1.val • e1 + p.2.val • e2
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, hnsmul_zmod2]
        abel }
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hω_eval1 : ∀ p : ZMod 2 × ZMod 2, ω e1 (φ p) = (-1 : ℂ) ^ p.2.val := by
    rintro ⟨a, b⟩
    dsimp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hω.map_add_right]
    rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl
    · simp [hval0, hω_zero_right]
    · simp [hval0, hval1, hω_zero_right, hω12]
    · simp [hval0, hval1, hω_zero_right, hω.alt]
    · simp [hval1, hω.alt, hω12]
  have hω_eval2 : ∀ p : ZMod 2 × ZMod 2, ω e2 (φ p) = (-1 : ℂ) ^ p.1.val := by
    rintro ⟨a, b⟩
    dsimp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hω.map_add_right]
    rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl
    · simp [hval0, hω_zero_right]
    · simp [hval0, hval1, hω_zero_right, hω.alt]
    · simp [hval0, hval1, hω_zero_right, hω21]
    · simp [hval1, hω.alt, hω21]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have h1 := hω_eval1 (a, b)
    have h2' := hω_eval2 (a, b)
    rw [hab, hω_zero_right] at h1 h2'
    rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl
    · rfl
    · simp only [hval1, pow_one] at h1; norm_num at h1
    · simp only [hval1, pow_one] at h2'; norm_num at h2'
    · simp only [hval1, pow_one] at h1; norm_num at h1
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
    rw [hcard]; decide
  refine ⟨AddEquiv.ofBijective φ hφ_bij, fun p q => ?_⟩
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  change ω (φ (a, b)) (φ (a', b')) = stdSympForm2 (a, b) (a', b')
  have hsub1 : (0 : ZMod 2) - 1 = 1 := by decide
  rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl <;>
    rcases zmod2_val_cases a' with rfl | rfl <;> rcases zmod2_val_cases b' with rfl | rfl <;>
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, stdSympForm2, hval0, hval1,
      zero_smul, one_smul, zero_add, add_zero, mul_zero, one_mul, mul_one,
      sub_zero, sub_self, hsub1, pow_zero, pow_one, neg_mul, neg_neg,
      hω.map_add_left, hω.map_add_right, hω_zero_left, hω_zero_right, hω.alt, hω12, hω21]

end SymplecticBasis

/-! ## 3. Single-Qubit Weyl Operators and `GL(2, GF(2))` Clifford Uniqueness -/

section SteaneCliffordCore

/-- Standard single-qubit Weyl operators `W(a, b) = X^a Z^b` on `ℂ^2`:
`W(0,0) = I`, `W(1,0) = X`, `W(0,1) = Z`, `W(1,1) = X * Z`. -/
def pauliW2 : ZMod 2 × ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ
  | (0, 0) => !![1, 0; 0, 1]
  | (1, 0) => !![0, 1; 1, 0]
  | (0, 1) => !![1, 0; 0, -1]
  | (1, 1) => !![0, -1; 1, 0]

private theorem mat2_mul_eq (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat2_conjTranspose (a b c d : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![star a, star c; star b, star d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem mat2_trace (a b c d : ℂ) :
    Matrix.trace (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = a + d := by
  simp [Matrix.trace, Fin.sum_univ_two]

private theorem mat2_one : (1 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem mat2_smul (k a b c d : ℂ) :
    k • (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![k * a, k * b; k * c, k * d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `pauliW2` is a Knill nice error basis for `D = 2` indexed by `ZMod 2 × ZMod 2`. -/
theorem pauliW2_isNiceErrorBasis :
    IsNiceErrorBasis 2 (Multiplicative (ZMod 2 × ZMod 2)) (fun g => pauliW2 (Multiplicative.toAdd g)) where
  card_G := by decide
  unitary_mem := fun g => by
    rcases Multiplicative.toAdd g with ⟨a, b⟩
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl <;>
      (simp only [pauliW2, mat2_conjTranspose, mat2_mul_eq, mat2_one]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  hs_orth := fun g h => by
    by_cases hgh : g = h
    · subst hgh
      simp only [↓reduceIte]
      rcases Multiplicative.toAdd g with ⟨a, b⟩
      rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl <;>
        (simp only [pauliW2, mat2_conjTranspose, mat2_mul_eq, mat2_trace]; norm_num)
    · have hne : Multiplicative.toAdd g ≠ Multiplicative.toAdd h :=
        fun h' => hgh (Multiplicative.toAdd.injective h')
      simp only [hgh, ↓reduceIte]
      rcases hg : Multiplicative.toAdd g with ⟨a, b⟩
      rcases hh : Multiplicative.toAdd h with ⟨a', b'⟩
      rw [hg, hh] at hne
      rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl <;>
        rcases zmod2_val_cases a' with rfl | rfl <;> rcases zmod2_val_cases b' with rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (simp only [pauliW2, mat2_conjTranspose, mat2_mul_eq, mat2_trace]; norm_num)
  mul_up_to_scalar := fun g h => by
    change ∃ c : ℂ, pauliW2 (Multiplicative.toAdd g) * pauliW2 (Multiplicative.toAdd h) =
      c • pauliW2 (Multiplicative.toAdd g + Multiplicative.toAdd h)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases Multiplicative.toAdd g with ⟨a, b⟩
    rcases Multiplicative.toAdd h with ⟨a', b'⟩
    refine ⟨if b = 1 ∧ a' = 1 then -1 else 1, ?_⟩
    ext i j
    rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl <;>
      rcases zmod2_val_cases a' with rfl | rfl <;> rcases zmod2_val_cases b' with rfl | rfl <;>
      fin_cases i <;> fin_cases j <;>
      simp [pauliW2, Matrix.mul_apply, Fin.sum_univ_two, h11]

/-- Hadamard matrix `H = (1 / √2) * !![1, 1; 1, -1]`. -/
noncomputable def cliffordH : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • !![1, 1; 1, -1]

/-- Phase matrix `S = !![1, 0; 0, I]`. -/
def cliffordS : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.I]

private theorem sqrt2_sq_complex : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem cliffordH_mem : cliffordH ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold cliffordH
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mat2_conjTranspose, mat2_mul_eq, mat2_smul, mat2_one]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]; exact sqrt2_sq_complex
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> (field_simp [hsq]; rw [h2]; norm_num)

private theorem cliffordS_mem : cliffordS ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold cliffordS
  rw [mat2_conjTranspose, mat2_mul_eq, mat2_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem conj_H_pauliW2 (p : ZMod 2 × ZMod 2) :
    cliffordH * pauliW2 p * cliffordHᴴ =
      (if p = (1, 1) then (-1 : ℂ) else 1) • pauliW2 (p.2, p.1) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := sqrt2_sq_complex
  rcases p with ⟨a, b⟩
  unfold cliffordH
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mat2_conjTranspose]
  rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl <;>
    (simp only [pauliW2, mat2_mul_eq, mat2_smul]; ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> ring_nf <;>
      simp [show (Real.sqrt 2 : ℂ) ^ 2 = 2 by rw [sq]; exact h2])

private theorem conj_S_pauliW2 (p : ZMod 2 × ZMod 2) :
    cliffordS * pauliW2 p * cliffordSᴴ =
      (if p.1 = 1 then Complex.I else 1) • pauliW2 (p.1, p.1 + p.2) := by
  rcases p with ⟨a, b⟩
  unfold cliffordS
  rw [mat2_conjTranspose]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl <;>
    (simp only [zero_add, add_zero, h11, pauliW2, mat2_mul_eq, mat2_smul]; ext i j; fin_cases i <;> fin_cases j <;>
      simp)

private theorem conj_comp {C1 C2 : Matrix (Fin 2) (Fin 2) ℂ}
    {f1 f2 : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2}
    {η1 η2 : ZMod 2 × ZMod 2 → ℂ}
    (h1 : ∀ p, C1 * pauliW2 p * C1ᴴ = η1 p • pauliW2 (f1 p))
    (h2 : ∀ p, C2 * pauliW2 p * C2ᴴ = η2 p • pauliW2 (f2 p))
    (p : ZMod 2 × ZMod 2) :
    (C1 * C2) * pauliW2 p * (C1 * C2)ᴴ = (η2 p * η1 (f2 p)) • pauliW2 (f1 (f2 p)) := by
  calc (C1 * C2) * pauliW2 p * (C1 * C2)ᴴ
      = C1 * (C2 * pauliW2 p * C2ᴴ) * C1ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = C1 * (η2 p • pauliW2 (f2 p)) * C1ᴴ := by rw [h2 p]
    _ = (η2 p * η1 (f2 p)) • pauliW2 (f1 (f2 p)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, h1 (f2 p), smul_smul]

private theorem fourth_pow_unit (x : ℂ) (hx : x = 1 ∨ x = -1 ∨ x = Complex.I ∨ x = -Complex.I) :
    x ^ 4 = 1 := by
  rcases hx with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  · calc (-Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num

private theorem zmod2_pair_decomp (p : ZMod 2 × ZMod 2) :
    p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by
  rcases p with ⟨a, b⟩
  rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl <;> simp

private theorem map_eq_of_basis (M : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2))
    (f : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2)
    (hf0 : f (0, 0) = (0, 0))
    (hf10 : f (1, 0) = M (1, 0))
    (hf01 : f (0, 1) = M (0, 1))
    (hf11 : f (1, 1) = M (1, 0) + M (0, 1)) :
    ∀ p : ZMod 2 × ZMod 2, f p = M p := by
  intro p
  rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl
  · exact hf0.trans (map_zero M).symm
  · exact hf10
  · exact hf01
  · rw [hf11, ← map_add M]; rfl

/-- **Steane `GL(2, GF(2))` Symplectic & Clifford Uniqueness (`steane_gl2_symplectic_clifford_uniqueness`)**:
Every additive automorphism `M : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2)` automatically preserves
the standard symplectic form `stdSympForm2` and is implemented on `pauliW2` up to 4th-root phases
by an explicit single-qubit Clifford unitary `C ∈ Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem steane_gl2_symplectic_clifford_uniqueness
    (M : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2)) :
    (∀ p q : ZMod 2 × ZMod 2, stdSympForm2 (M p) (M q) = stdSympForm2 p q) ∧
    ∃ (C : Matrix.unitaryGroup (Fin 2) ℂ) (η : ZMod 2 × ZMod 2 → ℂ),
      (∀ p, (η p) ^ 4 = 1) ∧
      ∀ p : ZMod 2 × ZMod 2,
        (C : Matrix (Fin 2) (Fin 2) ℂ) * pauliW2 p * (C : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
          η p • pauliW2 (M p) := by
  have h10_ne0 : M (1, 0) ≠ (0, 0) := fun h => by
    have := M.injective (h.trans (map_zero M).symm); simp at this
  have h01_ne0 : M (0, 1) ≠ (0, 0) := fun h => by
    have := M.injective (h.trans (map_zero M).symm); simp at this
  have hne : M (1, 0) ≠ M (0, 1) := fun h => by
    have := M.injective h; simp at this
  have hsymp : ∀ p q : ZMod 2 × ZMod 2, stdSympForm2 (M p) (M q) = stdSympForm2 p q := by
    have hM_form : ∀ u v : ZMod 2 × ZMod 2,
        u ≠ (0, 0) → v ≠ (0, 0) → u ≠ v →
        ∀ p q : ZMod 2 × ZMod 2,
          stdSympForm2 (p.1 • u + p.2 • v) (q.1 • u + q.2 • v) = stdSympForm2 p q := by
      intro u v hu hv huv p q
      rcases zmod2_pair_decomp u with rfl | rfl | rfl | rfl
      · exact absurd rfl hu
      · rcases zmod2_pair_decomp v with rfl | rfl | rfl | rfl
        · exact absurd rfl hv
        · exact absurd rfl huv
        · rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl <;>
            rcases zmod2_pair_decomp q with rfl | rfl | rfl | rfl <;>
            simp [stdSympForm2]
        · rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl <;>
            rcases zmod2_pair_decomp q with rfl | rfl | rfl | rfl <;>
            simp [stdSympForm2]
      · rcases zmod2_pair_decomp v with rfl | rfl | rfl | rfl
        · exact absurd rfl hv
        · rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl <;>
            rcases zmod2_pair_decomp q with rfl | rfl | rfl | rfl <;>
            simp [stdSympForm2]
        · exact absurd rfl huv
        · rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl <;>
            rcases zmod2_pair_decomp q with rfl | rfl | rfl | rfl <;>
            simp [stdSympForm2]
      · rcases zmod2_pair_decomp v with rfl | rfl | rfl | rfl
        · exact absurd rfl hv
        · rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl <;>
            rcases zmod2_pair_decomp q with rfl | rfl | rfl | rfl <;>
            simp [stdSympForm2]
        · rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl <;>
            rcases zmod2_pair_decomp q with rfl | rfl | rfl | rfl <;>
            simp [stdSympForm2]
        · exact absurd rfl huv
    have hM_lin : ∀ p : ZMod 2 × ZMod 2, M p = p.1 • M (1, 0) + p.2 • M (0, 1) := by
      intro p
      rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp [← map_add M]
    intro p q
    rw [hM_lin p, hM_lin q]
    exact hM_form (M (1, 0)) (M (0, 1)) h10_ne0 h01_ne0 hne p q
  refine ⟨hsymp, ?_⟩
  -- Case split over the 6 elements of `GL(2, GF(2))`: `{1, H, S, H*S, S*H, H*S*H}`.
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.one_mem _
  have hHS_mem := unitary_mul_mem cliffordH_mem cliffordS_mem
  have hSH_mem := unitary_mul_mem cliffordS_mem cliffordH_mem
  have hHSH_mem := unitary_mul_mem hHS_mem cliffordH_mem
  rcases zmod2_pair_decomp (M (1, 0)) with h10 | h10 | h10 | h10
  · exact absurd h10 h10_ne0
  · -- `M (1, 0) = (1, 0)`: `M (0, 1) ∈ {(0, 1), (1, 1)}` -> `C = 1` or `C = H*S*H`.
    rcases zmod2_pair_decomp (M (0, 1)) with h01 | h01 | h01 | h01
    · exact absurd h01 h01_ne0
    · exact absurd (h10.trans h01.symm) hne
    · -- `C = 1`
      have hM : ∀ p, id p = M p :=
        map_eq_of_basis M id rfl h10.symm h01.symm (by rw [h10, h01]; decide)
      refine ⟨⟨1, h1_mem⟩, fun _ => 1, fun _ => by norm_num, fun p => ?_⟩
      rw [← hM p]; simp
    · -- `C = H * S * H`: `(1,0) ↦ (1,0), (0,1) ↦ (1,1)`
      let fH : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => (p.2, p.1)
      let fS : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => (p.1, p.1 + p.2)
      let fHSH : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => fH (fS (fH p))
      have hM : ∀ p, fHSH p = M p :=
        map_eq_of_basis M fHSH rfl (by rw [h10]; decide) (by rw [h01]; decide) (by rw [h10, h01]; decide)
      have hHS := conj_comp conj_H_pauliW2 conj_S_pauliW2
      have hHSH := conj_comp hHS conj_H_pauliW2
      refine ⟨⟨(cliffordH * cliffordS) * cliffordH, hHSH_mem⟩,
        fun p => (if p = (1, 1) then (-1 : ℂ) else 1) *
          ((if (fH p).1 = 1 then Complex.I else 1) * (if fS (fH p) = (1, 1) then (-1 : ℂ) else 1)),
        fun p => ?_, fun p => ?_⟩
      · rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl <;>
          simp [fH, fS, show (1 : ZMod 2) + 1 = 0 by decide] <;>
          exact fourth_pow_unit _ (by simp)
      · rw [← hM p]; exact hHSH p
  · -- `M (1, 0) = (0, 1)`: `M (0, 1) ∈ {(1, 0), (1, 1)}` -> `C = H` or `C = S*H`.
    rcases zmod2_pair_decomp (M (0, 1)) with h01 | h01 | h01 | h01
    · exact absurd h01 h01_ne0
    · -- `C = H`: `(1,0) ↦ (0,1), (0,1) ↦ (1,0)`
      let fH : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => (p.2, p.1)
      have hM : ∀ p, fH p = M p :=
        map_eq_of_basis M fH rfl h10.symm h01.symm (by rw [h10, h01]; decide)
      refine ⟨⟨cliffordH, cliffordH_mem⟩, fun p => if p = (1, 1) then -1 else 1, fun p => ?_, fun p => ?_⟩
      · (by_cases hp : p = (1, 1) <;> simp [hp]); norm_num
      · rw [← hM p]; exact conj_H_pauliW2 p
    · exact absurd (h10.trans h01.symm) hne
    · -- `C = S * H`: `(1,0) ↦ (0,1), (0,1) ↦ (1,1)`
      let fH : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => (p.2, p.1)
      let fS : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => (p.1, p.1 + p.2)
      let fSH : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => fS (fH p)
      have hM : ∀ p, fSH p = M p :=
        map_eq_of_basis M fSH rfl (by rw [h10]; decide) (by rw [h01]; decide) (by rw [h10, h01]; decide)
      have hSH := conj_comp conj_S_pauliW2 conj_H_pauliW2
      refine ⟨⟨cliffordS * cliffordH, hSH_mem⟩,
        fun p => (if p = (1, 1) then (-1 : ℂ) else 1) * (if (fH p).1 = 1 then Complex.I else 1),
        fun p => ?_, fun p => ?_⟩
      · (rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl <;>
          simp [fH]); exact fourth_pow_unit _ (by simp)
      · rw [← hM p]; exact hSH p
  · -- `M (1, 0) = (1, 1)`: `M (0, 1) ∈ {(1, 0), (0, 1)}` -> `C = H*S` or `C = S`.
    rcases zmod2_pair_decomp (M (0, 1)) with h01 | h01 | h01 | h01
    · exact absurd h01 h01_ne0
    · -- `C = H * S`: `(1,0) ↦ (1,1), (0,1) ↦ (1,0)`
      let fH : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => (p.2, p.1)
      let fS : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => (p.1, p.1 + p.2)
      let fHS : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => fH (fS p)
      have hM : ∀ p, fHS p = M p :=
        map_eq_of_basis M fHS rfl (by rw [h10]; decide) (by rw [h01]; decide) (by rw [h10, h01]; decide)
      have hHS := conj_comp conj_H_pauliW2 conj_S_pauliW2
      refine ⟨⟨cliffordH * cliffordS, hHS_mem⟩,
        fun p => (if p.1 = 1 then Complex.I else 1) * (if fS p = (1, 1) then (-1 : ℂ) else 1),
        fun p => ?_, fun p => ?_⟩
      · (rcases zmod2_pair_decomp p with rfl | rfl | rfl | rfl <;>
          simp [fS, show (1 : ZMod 2) + 1 = 0 by decide]);
          exact fourth_pow_unit _ (by simp)
      · rw [← hM p]; exact hHS p
    · -- `C = S`: `(1,0) ↦ (1,1), (0,1) ↦ (0,1)`
      let fS : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p => (p.1, p.1 + p.2)
      have hM : ∀ p, fS p = M p :=
        map_eq_of_basis M fS rfl (by rw [h10]; decide) (by rw [h01]; decide) (by rw [h10, h01]; decide)
      refine ⟨⟨cliffordS, cliffordS_mem⟩, fun p => if p.1 = 1 then Complex.I else 1,
        fun p => ?_, fun p => ?_⟩
      · by_cases hp : p.1 = 1 <;> simp [hp]
      · rw [← hM p]; exact conj_S_pauliW2 p
    · exact absurd (h10.trans h01.symm) hne

end SteaneCliffordCore

end M1Lean.Layer3
