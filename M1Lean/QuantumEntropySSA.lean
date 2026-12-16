module

public import M1Lean.Polymatroid
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Dimensional Quantum Entropy, Strong Subadditivity, Araki-Lieb, and Flat-Middle Equality

This module formalizes finite-dimensional density matrices, multi-register partial traces,
von Neumann entropy (in natural-log units), and quantum relative entropy in pure Mathlib:
1. Basic properties of `vnEntropy`: unitary and bijection invariance, nonnegativity,
   `vnEntropy ρ ≤ log |α|` with equality iff `ρ = (1 / |α|) • 1`, flat-projector entropy
   `ρ * ρ = c • ρ → vnEntropy ρ = -log c`, zero entropy iff rank-1 pure state, and
   complement entropy symmetry for pure states via `Matrix.charpoly_mul_comm'`.
2. Compact-`[0, 1]` resolvent integral representation of quantum relative entropy
   `D(A ‖ B) = ∫ t in 0..1, (1 - t) * ⟨A - B, ((1 - t) R_B + t L_A)⁻¹ (A - B)⟩_HS`
   and exact Pythagorean monotonicity under partial trace (`relEntropy_ptraceRight_le`).
3. General **Strong Subadditivity** (`vnEntropy_ssa`, `vnEntropy_marginal_submod`) and
   **Araki-Lieb** (`vnEntropy_marginal_araki_lieb`, via spectral purification), yielding
   `quantumLiftPolymatroid : Polymatroid n`.
4. **Flat-conditioning SSA equality** (`ssa_eq_of_flat_middle`): when `I(A; C | B) = 0` and
   `ρ_B = (1 / |β|) • 1`, the uniform `[0, 1/2]` deficit bound yields
   `ρ_ABC = |β| • (embedAB ρ_AB * embedBC ρ_BC)` and commutation of the two lifted marginals.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Topology
open MeasureTheory Filter

namespace M1Lean.Quantum

/-! ## 0. Small Reusable Matrix & Integral Helpers -/

section Helpers

lemma trace_reindex_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℂ) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun a => M a a)

lemma isHermitian_reindex {α β : Type*} (e : α ≃ β) {M : Matrix α α ℂ}
    (hM : M.IsHermitian) : (Matrix.reindex e e M).IsHermitian := by
  ext i j
  have hij := congrFun (congrFun hM.eq (e.symm i)) (e.symm j)
  simpa [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using hij

lemma posSemidef_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {M : Matrix α α ℂ} (hM : M.PosSemidef) :
    (Matrix.reindex e e M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨isHermitian_reindex e hM.1, fun x => ?_⟩
  have h1 : star x ⬝ᵥ ((Matrix.reindex e e M) *ᵥ x) =
      star (x ∘ e) ⬝ᵥ (M *ᵥ (x ∘ e)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      Pi.star_apply, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun q _ => by simp
  rw [h1]
  exact hM.2 (x ∘ e)

lemma posDef_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {M : Matrix α α ℂ} (hM : M.PosDef) :
    (Matrix.reindex e e M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨isHermitian_reindex e hM.1, fun x hx => ?_⟩
  have h1 : star x ⬝ᵥ ((Matrix.reindex e e M) *ᵥ x) =
      star (x ∘ e) ⬝ᵥ (M *ᵥ (x ∘ e)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      Pi.star_apply, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun q _ => by simp
  rw [h1]
  exact @hM.2 (x ∘ e) fun h0 => hx (funext fun b => by simpa using congrFun h0 (e.symm b))

private lemma diagonal_const_eq_smul_one {α : Type*} [DecidableEq α] (c : ℂ) :
    Matrix.diagonal (fun _ : α => c) = c • (1 : Matrix α α ℂ) := by
  ext i j; by_cases h : i = j <;> simp [h]

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sum_prod_curried {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (g : α → β → M) :
    (∑ a : α, ∑ b : β, g a b) = ∑ p : α × β, g p.1 p.2 :=
  (Fintype.sum_prod_type (fun p : α × β => g p.1 p.2)).symm

private lemma integral_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hfx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    have hfs : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b :=
      intervalIntegrable_finset_sum_aux s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add hfx hfs,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma tendsto_finset_sum_aux {ι : Type*} [DecidableEq ι] {l : Filter ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (L : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_slice {f : ℝ × ℝ → ℝ} {S T : Set ℝ}
    (hf : ContinuousOn f (S ×ˢ T)) {a : ℝ} (ha : a ∈ S) :
    ContinuousOn (fun t : ℝ => f (a, t)) T :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨ha, ht⟩

private lemma continuousOn_finset_sum_aux {ι X : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℝ) {S : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_complex {ι X : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℂ) {S : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Any unitary diagonalization `B = V * diag μ * Vᴴ` of a Hermitian matrix computes `hB.cfc f`. -/
lemma isHermitian_cfc_eq_of_unitary_diag {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℂ} (hB : B.IsHermitian) (V : Matrix.unitaryGroup α ℂ)
    (μ : α → ℝ)
    (hdiag : B = (V : Matrix α α ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix α α ℂ)ᴴ)
    (f : ℝ → ℝ) :
    hB.cfc f = (V : Matrix α α ℂ) * Matrix.diagonal (fun j => (f (μ j) : ℂ)) * (V : Matrix α α ℂ)ᴴ := by
  let U : Matrix α α ℂ := hB.eigenvectorUnitary
  let Vm : Matrix α α ℂ := V
  have hU_L : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  have hU_R : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
  have hV_L : Vmᴴ * Vm = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
  have hV_R : Vm * Vmᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
  have hB_U : B = U * Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hB.spectral_theorem
  let W : Matrix α α ℂ := Uᴴ * Vm
  have hcomm : Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * W =
      W * Matrix.diagonal (fun j => (μ j : ℂ)) := by
    have h1 : Uᴴ * B * Vm = Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * W := by
      conv_lhs => rw [hB_U]
      calc Uᴴ * (U * Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * Uᴴ) * Vm
          = (Uᴴ * U) * Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * (Uᴴ * Vm) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * W := by rw [hU_L, Matrix.one_mul]
    have h2 : Uᴴ * B * Vm = W * Matrix.diagonal (fun j => (μ j : ℂ)) := by
      conv_lhs => rw [hdiag]
      calc Uᴴ * (Vm * Matrix.diagonal (fun j => (μ j : ℂ)) * Vmᴴ) * Vm
          = (Uᴴ * Vm) * Matrix.diagonal (fun j => (μ j : ℂ)) * (Vmᴴ * Vm) := by
            simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun j => (μ j : ℂ)) := by rw [hV_L, Matrix.mul_one]
    exact h1.symm.trans h2
  have hcomm_f : Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ)) * W =
      W * Matrix.diagonal (fun j => (f (μ j) : ℂ)) := by
    ext i j
    have hij := congrFun (congrFun hcomm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hW : W i j = 0
    · simp [hW]
    · have hsub : ((hB.eigenvalues i : ℂ) - (μ j : ℂ)) * W i j = 0 := by
        calc ((hB.eigenvalues i : ℂ) - (μ j : ℂ)) * W i j
            = (hB.eigenvalues i : ℂ) * W i j - W i j * (μ j : ℂ) := by ring
          _ = 0 := sub_eq_zero.mpr hij
      have heqC : (hB.eigenvalues i : ℂ) = (μ j : ℂ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hW)
      have heqR : hB.eigenvalues i = μ j := Complex.ofReal_injective heqC
      rw [heqR, mul_comm]
  unfold Matrix.IsHermitian.cfc
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
  change U * Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ)) * Uᴴ =
    Vm * Matrix.diagonal (fun j => (f (μ j) : ℂ)) * Vmᴴ
  calc U * Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ)) * Uᴴ
      = U * Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ)) * (Uᴴ * (Vm * Vmᴴ)) := by
        rw [hV_R, Matrix.mul_one]
    _ = U * (Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ)) * W) * Vmᴴ := by
        simp only [W, Matrix.mul_assoc]
    _ = U * (W * Matrix.diagonal (fun j => (f (μ j) : ℂ))) * Vmᴴ := by rw [hcomm_f]
    _ = (U * Uᴴ) * Vm * Matrix.diagonal (fun j => (f (μ j) : ℂ)) * Vmᴴ := by
        simp only [W, Matrix.mul_assoc]
    _ = Vm * Matrix.diagonal (fun j => (f (μ j) : ℂ)) * Vmᴴ := by rw [hU_R, Matrix.one_mul]

end Helpers

/-! ## 1. Density Matrices, Pure States, and von Neumann Entropy -/

section BasicEntropy

/-- A finite-dimensional density matrix: positive semidefinite with unit trace. -/
def IsDensityMatrix {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Pure-state density matrix `|ψ⟩⟨ψ|` of a vector `ψ : α → ℂ`. -/
def pureDensity {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Unit norm condition `∑ i, star (ψ i) * ψ i = 1` for a state vector `ψ : α → ℂ`. -/
def IsUnitVec {α : Type*} [Fintype α] (ψ : α → ℂ) : Prop :=
  ∑ i : α, star (ψ i) * ψ i = 1

/-- Von Neumann entropy `S(ρ) = ∑ i, -λ_i log λ_i` in natural-log units. -/
noncomputable def vnEntropy {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ) : ℝ :=
  if h : ρ.IsHermitian then ∑ i : α, Real.negMulLog (h.eigenvalues i) else 0

lemma vnEntropy_eq {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (h : ρ.IsHermitian) :
    vnEntropy ρ = ∑ i : α, Real.negMulLog (h.eigenvalues i) := by
  simp only [vnEntropy, h, ↓reduceDIte]

lemma pureDensity_isHermitian {α : Type*} (ψ : α → ℂ) :
    (pureDensity ψ).IsHermitian := by
  ext i j
  simp [pureDensity, Matrix.conjTranspose_apply, mul_comm]

lemma pureDensity_posSemidef {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureDensity ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨pureDensity_isHermitian ψ, fun x => ?_⟩
  have hval : star x ⬝ᵥ (pureDensity ψ *ᵥ x) =
      (∑ i : α, star (x i) * ψ i) * (∑ j : α, star (ψ j) * x j) := by
    conv_rhs => rw [Finset.sum_mul]
    simp only [dotProduct, Matrix.mulVec, pureDensity, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hstar : star (∑ j : α, star (ψ j) * x j) = ∑ i : α, star (x i) * ψ i := by
    simp only [star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hval, ← hstar, mul_comm]
  exact mul_star_self_nonneg _

lemma pureDensity_trace {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureDensity ψ).trace = ∑ i : α, star (ψ i) * ψ i := by
  simp only [Matrix.trace, Matrix.diag_apply, pureDensity, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma pureDensity_isDensityMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {ψ : α → ℂ} (hψ : IsUnitVec ψ) :
    IsDensityMatrix (pureDensity ψ) :=
  ⟨pureDensity_posSemidef ψ, (pureDensity_trace ψ).trans hψ⟩

lemma sum_eigenvalues_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ i : α, hρ.1.isHermitian.eigenvalues i = 1 := by
  have htr : (1 : ℂ) = ∑ i : α, (hρ.1.isHermitian.eigenvalues i : ℂ) :=
    hρ.2.symm.trans hρ.1.isHermitian.trace_eq_sum_eigenvalues
  have hre := congrArg Complex.re htr
  simpa using hre.symm

lemma eigenvalues_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) (i : α) :
    hρ.1.isHermitian.eigenvalues i ≤ 1 := by
  have hle : hρ.1.isHermitian.eigenvalues i ≤ ∑ j : α, hρ.1.isHermitian.eigenvalues j :=
    Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  linarith [sum_eigenvalues_eq_one hρ]

lemma vnEntropy_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ vnEntropy ρ := by
  rw [vnEntropy_eq hρ.1.isHermitian]
  refine Finset.sum_nonneg fun i _ => ?_
  exact Real.negMulLog_nonneg (hρ.1.eigenvalues_nonneg i) (eigenvalues_le_one hρ i)

lemma vnEntropy_eq_of_charpoly_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcp : Polynomial.X ^ Fintype.card β * A.charpoly =
      Polynomial.X ^ Fintype.card α * B.charpoly) :
    vnEntropy A = vnEntropy B := by
  rw [vnEntropy_eq hA, vnEntropy_eq hB]
  have hneA : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have hneB : B.charpoly ≠ 0 := B.charpoly_monic.ne_zero
  have hneX : ∀ k : ℕ, (Polynomial.X : Polynomial ℂ) ^ k ≠ 0 := fun k => pow_ne_zero k Polynomial.X_ne_zero
  have hroots := congrArg Polynomial.roots hcp
  rw [Polynomial.roots_mul (mul_ne_zero (hneX _) hneA),
      Polynomial.roots_mul (mul_ne_zero (hneX _) hneB),
      Polynomial.roots_X_pow, Polynomial.roots_X_pow,
      hA.roots_charpoly_eq_eigenvalues, hB.roots_charpoly_eq_eigenvalues] at hroots
  have hsum := congrArg (fun m : Multiset ℂ => (m.map (fun z => Real.negMulLog z.re)).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.zero_re, Real.negMulLog_zero,
    smul_zero, zero_add, Multiset.map_map, Function.comp_def] at hsum
  exact hsum

lemma vnEntropy_conj_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (U : Matrix.unitaryGroup α ℂ) :
    vnEntropy ((U : Matrix α α ℂ) * ρ * (U : Matrix α α ℂ)ᴴ) = vnEntropy ρ := by
  by_cases hρ : ρ.IsHermitian
  · have hUρ : ((U : Matrix α α ℂ) * ρ * (U : Matrix α α ℂ)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]
    apply vnEntropy_eq_of_charpoly_eq hUρ hρ
    congr 1
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
        Unitary.coe_star_mul_self, Matrix.one_mul]
  · have hUρ : ¬ ((U : Matrix α α ℂ) * ρ * (U : Matrix α α ℂ)ᴴ).IsHermitian := by
      intro h
      apply hρ
      have h1 : (U : Matrix α α ℂ)ᴴ * (((U : Matrix α α ℂ) * ρ * (U : Matrix α α ℂ)ᴴ)ᴴ) * (U : Matrix α α ℂ) =
          (U : Matrix α α ℂ)ᴴ * ((U : Matrix α α ℂ) * ρ * (U : Matrix α α ℂ)ᴴ) * (U : Matrix α α ℂ) := by
        rw [h.eq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
      have hL : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      have h2 : ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) * ρᴴ * ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) =
          ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) * ρ * ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) := by
        simpa [Matrix.mul_assoc] using h1
      rw [hL, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at h2
      exact h2
    simp [vnEntropy, hρ, hUρ]

lemma vnEntropy_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (ρ : Matrix α α ℂ) :
    vnEntropy (Matrix.reindex e e ρ) = vnEntropy ρ := by
  by_cases hρ : ρ.IsHermitian
  · have hre := isHermitian_reindex e hρ
    apply vnEntropy_eq_of_charpoly_eq hre hρ
    rw [Fintype.card_congr e, Matrix.charpoly_reindex]
  · have hre : ¬ (Matrix.reindex e e ρ).IsHermitian := fun h =>
      hρ (by
        have h1 := isHermitian_reindex e.symm h
        simpa [Matrix.reindex_apply] using h1)
    simp [vnEntropy, hρ]

lemma vnEntropy_transpose {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) :
    vnEntropy ρᵀ = vnEntropy ρ := by
  have ht : ρᵀ.IsHermitian := by
    ext i j
    have hij := congrFun (congrFun hρ.eq j) i
    simpa [Matrix.conjTranspose_apply] using hij
  apply vnEntropy_eq_of_charpoly_eq ht hρ
  rw [Matrix.charpoly_transpose]

/-- Rectangular Gram entropy symmetry: `F * Fᴴ` and `Fᴴ * F` have equal entropy. -/
lemma vnEntropy_mul_conjTranspose_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : Matrix α β ℂ) :
    vnEntropy (F * Fᴴ) = vnEntropy (Fᴴ * F) :=
  vnEntropy_eq_of_charpoly_eq
    (Matrix.isHermitian_mul_conjTranspose_self F)
    (Matrix.isHermitian_conjTranspose_mul_self F)
    (Matrix.charpoly_mul_comm' F Fᴴ)

lemma vnEntropy_le_log_card {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    vnEntropy ρ ≤ Real.log (Fintype.card α) := by
  rw [vnEntropy_eq hρ.1.isHermitian]
  set N : ℝ := (Fintype.card α : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ x : ℝ, 0 ≤ x → Real.negMulLog x ≤ x * Real.log N + N⁻¹ - x := by
    intro x hx
    unfold Real.negMulLog
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp only [zero_mul, neg_zero, zero_add, sub_zero, inv_nonneg]
      exact hN.le
    · have hu : 0 < (N * x)⁻¹ := inv_pos.mpr (mul_pos hN hpos)
      have hlog := Real.log_le_sub_one_of_pos hu
      rw [Real.log_inv, Real.log_mul hN.ne' hpos.ne'] at hlog
      have hmul : x * (-(Real.log N + Real.log x)) ≤ x * ((N * x)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hlog hpos.le
      have hcancel : x * (N * x)⁻¹ = N⁻¹ := by field_simp [hN.ne', hpos.ne']
      linarith
  calc ∑ i : α, Real.negMulLog (hρ.1.isHermitian.eigenvalues i)
      ≤ ∑ i : α, (hρ.1.isHermitian.eigenvalues i * Real.log N + N⁻¹ - hρ.1.isHermitian.eigenvalues i) :=
        Finset.sum_le_sum fun i _ => hpt _ (hρ.1.eigenvalues_nonneg i)
    _ = (∑ i : α, hρ.1.isHermitian.eigenvalues i) * Real.log N + N * N⁻¹ -
          (∑ i : α, hρ.1.isHermitian.eigenvalues i) := by
        simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, N]
    _ = Real.log N := by
        rw [sum_eigenvalues_eq_one hρ, mul_inv_cancel₀ hN.ne']
        ring

lemma eq_smul_one_of_vnEntropy_eq_log {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ)
    (heq : vnEntropy ρ = Real.log (Fintype.card α)) :
    ρ = (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
  set N : ℝ := (Fintype.card α : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x * Real.log N + N⁻¹ - x) - Real.negMulLog x := by
    intro x hx
    unfold Real.negMulLog
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp only [zero_mul, neg_zero, zero_add, sub_zero, inv_nonneg]; exact hN.le
    · have hu : 0 < (N * x)⁻¹ := inv_pos.mpr (mul_pos hN hpos)
      have hlog := Real.log_le_sub_one_of_pos hu
      rw [Real.log_inv, Real.log_mul hN.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hcancel : x * (N * x)⁻¹ = N⁻¹ := by field_simp [hN.ne', hpos.ne']
      linarith
  have hsum_zero : ∑ i : α, ((hρ.1.isHermitian.eigenvalues i * Real.log N + N⁻¹ -
      hρ.1.isHermitian.eigenvalues i) - Real.negMulLog (hρ.1.isHermitian.eigenvalues i)) = 0 := by
    rw [Finset.sum_sub_distrib, ← vnEntropy_eq hρ.1.isHermitian, heq]
    have h1 : ∑ i : α, (hρ.1.isHermitian.eigenvalues i * Real.log N + N⁻¹ -
        hρ.1.isHermitian.eigenvalues i) = Real.log N := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_eigenvalues_eq_one hρ]
      change 1 * Real.log N + N * N⁻¹ - 1 = Real.log N
      rw [mul_inv_cancel₀ hN.ne']
      ring
    linarith
  have heig : ∀ i : α, hρ.1.isHermitian.eigenvalues i = N⁻¹ := by
    intro i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpt _ (hρ.1.eigenvalues_nonneg j))).mp
      hsum_zero i (Finset.mem_univ i)
    set x := hρ.1.isHermitian.eigenvalues i
    have hx0 : 0 ≤ x := hρ.1.eigenvalues_nonneg i
    rcases eq_or_lt_of_le hx0 with hx_eq | hpos
    · rw [← hx_eq] at hi0
      simp [Real.negMulLog] at hi0
      exact absurd hi0 hN.ne'
    · by_contra hne
      have hu_pos : 0 < (N * x)⁻¹ := inv_pos.mpr (mul_pos hN hpos)
      have hu_ne : (N * x)⁻¹ ≠ 1 := by
        intro h1
        have : N * x = 1 := inv_eq_one.mp h1
        apply hne
        field_simp [hN.ne'] at this ⊢
        linarith
      have hlt := Real.log_lt_sub_one_of_pos hu_pos hu_ne
      rw [Real.log_inv, Real.log_mul hN.ne' hpos.ne'] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hpos
      have hcancel : x * (N * x)⁻¹ = N⁻¹ := by field_simp [hN.ne', hpos.ne']
      unfold Real.negMulLog at hi0
      linarith
  have hspec := hρ.1.isHermitian.spectral_theorem
  rw [hspec]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hρ.1.isHermitian.eigenvalues) =
      (((N⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [heig i]
    · simp [hij]
  rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self]

/-- Flat-projector entropy: if `ρ * ρ = c • ρ` with `c > 0`, then `vnEntropy ρ = -Real.log c`. -/
lemma vnEntropy_of_sq_eq {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) {c : ℝ} (_hc : 0 < c)
    (hsq : ρ * ρ = (c : ℂ) • ρ) :
    vnEntropy ρ = -Real.log c := by
  have heig : ∀ i : α, hρ.1.isHermitian.eigenvalues i = 0 ∨ hρ.1.isHermitian.eigenvalues i = c := by
    intro i
    let v : α → ℂ := ⇑(hρ.1.isHermitian.eigenvectorBasis i)
    have hv : ρ *ᵥ v = (hρ.1.isHermitian.eigenvalues i : ℂ) • v := by
      simpa [RCLike.real_smul_eq_coe_smul] using hρ.1.isHermitian.mulVec_eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      intro h0
      have hn := hρ.1.isHermitian.eigenvectorBasis.orthonormal.1 i
      have hveq : hρ.1.isHermitian.eigenvectorBasis i = 0 := by
        ext k; exact congrFun h0 k
      rw [hveq, norm_zero] at hn
      norm_num at hn
    have h1 : (ρ * ρ) *ᵥ v = ((hρ.1.isHermitian.eigenvalues i : ℂ) ^ 2) • v := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
    have h2 : (ρ * ρ) *ᵥ v = ((c : ℂ) * (hρ.1.isHermitian.eigenvalues i : ℂ)) • v := by
      rw [hsq, Matrix.smul_mulVec, hv, smul_smul]
    have hsub : ((hρ.1.isHermitian.eigenvalues i : ℂ) ^ 2 -
        (c : ℂ) * (hρ.1.isHermitian.eigenvalues i : ℂ)) • v = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    have hcoef : (hρ.1.isHermitian.eigenvalues i : ℂ) ^ 2 -
        (c : ℂ) * (hρ.1.isHermitian.eigenvalues i : ℂ) = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hv_ne
    have hreal : hρ.1.isHermitian.eigenvalues i * (hρ.1.isHermitian.eigenvalues i - c) = 0 := by
      have hre := congrArg Complex.re hcoef
      simp only [Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.zero_re] at hre
      linarith
    rcases mul_eq_zero.mp hreal with h0 | hdiff
    · left; exact h0
    · right; linarith
  rw [vnEntropy_eq hρ.1.isHermitian]
  have hterm : ∀ i : α, Real.negMulLog (hρ.1.isHermitian.eigenvalues i) =
      -(hρ.1.isHermitian.eigenvalues i * Real.log c) := by
    intro i
    rcases heig i with h0 | hce
    · simp [h0, Real.negMulLog]
    · simp [hce, Real.negMulLog]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, sum_eigenvalues_eq_one hρ, one_mul]

/-- Zero von Neumann entropy forces a rank-1 pure density matrix. -/
lemma exists_pureDensity_of_vnEntropy_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) (h0 : vnEntropy ρ = 0) :
    ∃ ψ : α → ℂ, IsUnitVec ψ ∧ ρ = pureDensity ψ := by
  rw [vnEntropy_eq hρ.1.isHermitian] at h0
  have heig01 : ∀ i : α, hρ.1.isHermitian.eigenvalues i = 0 ∨ hρ.1.isHermitian.eigenvalues i = 1 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Real.negMulLog_nonneg (hρ.1.eigenvalues_nonneg j) (eigenvalues_le_one hρ j))).mp
      h0 i (Finset.mem_univ i)
    have hnn := hρ.1.eigenvalues_nonneg i
    have hle := eigenvalues_le_one hρ i
    rcases eq_or_lt_of_le hnn with hzero | hpos
    · left; exact hzero.symm
    · rcases eq_or_lt_of_le hle with hone | hlt
      · right; exact hone
      · exfalso
        have hlog : Real.log (hρ.1.isHermitian.eigenvalues i) < 0 := Real.log_neg hpos hlt
        unfold Real.negMulLog at hi
        nlinarith
  have hex : ∃ i0 : α, hρ.1.isHermitian.eigenvalues i0 = 1 := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ i : α, hρ.1.isHermitian.eigenvalues i = 0 := fun i =>
      (heig01 i).resolve_right (hall i)
    have hs := sum_eigenvalues_eq_one hρ
    simp [hall0] at hs
  rcases hex with ⟨i0, hi0⟩
  have hother : ∀ i : α, i ≠ i0 → hρ.1.isHermitian.eigenvalues i = 0 := by
    intro i hne
    rcases heig01 i with h0' | h1'
    · exact h0'
    · exfalso
      have hpair : hρ.1.isHermitian.eigenvalues i + hρ.1.isHermitian.eigenvalues i0 ≤
          ∑ j : α, hρ.1.isHermitian.eigenvalues j := by
        have hsub : ({i, i0} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hρ.1.eigenvalues_nonneg j)
        rw [Finset.sum_pair hne] at hs
        exact hs
      linarith [sum_eigenvalues_eq_one hρ]
  let ψ : α → ℂ := ⇑(hρ.1.isHermitian.eigenvectorBasis i0)
  have hψ_unit : IsUnitVec ψ := by
    have hU := Matrix.mem_unitaryGroup_iff'.mp hρ.1.isHermitian.eigenvectorUnitary.2
    have hii := congrFun (congrFun hU i0) i0
    simp only [Matrix.mul_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.one_apply_eq] at hii
    exact hii
  refine ⟨ψ, hψ_unit, ?_⟩
  rw [hρ.1.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext r c
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, pureDensity,
    Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single i0]
    · simp [hi0, ψ]
    · intro k _ hki0; simp [hki0]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · intro j _ hji0
    rw [Finset.sum_eq_single j]
    · simp [hother j hji0]
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro h; exact absurd (Finset.mem_univ i0) h

end BasicEntropy

/-! ## 2. Bipartite Partial Trace & Compact-`[0, 1]` Relative Entropy Integral -/

section RelativeEntropyDPI

/-- Right partial trace `Tr_β : M_{α × β}(ℂ) → M_α(ℂ)`. -/
def ptraceRight {α β : Type*} [Fintype β] (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun a1 a2 => ∑ b : β, M (a1, b) (a2, b)

/-- Left partial trace `Tr_α : M_{α × β}(ℂ) → M_β(ℂ)`. -/
def ptraceLeft {α β : Type*} [Fintype α] (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b1 b2 => ∑ a : α, M (a, b1) (a, b2)

/-- Left embedding `Y ↦ Y ⊗ I_β` (Hilbert-Schmidt adjoint of `ptraceRight`). -/
def embedLeft {α β : Type*} [DecidableEq β] (Y : Matrix α α ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p1 p2 => if p1.2 = p2.2 then Y p1.1 p2.1 else 0

/-- Right embedding `Y ↦ I_α ⊗ Y` (Hilbert-Schmidt adjoint of `ptraceLeft`). -/
def embedRight {α β : Type*} [DecidableEq α] (Y : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p1 p2 => if p1.1 = p2.1 then Y p1.2 p2.2 else 0

lemma ptraceRight_isHermitian {α β : Type*} [Fintype β] {M : Matrix (α × β) (α × β) ℂ}
    (hM : M.IsHermitian) : (ptraceRight M).IsHermitian := by
  ext a1 a2
  simp only [ptraceRight, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := congrFun (congrFun hM.eq (a1, b)) (a2, b)
  simpa [Matrix.conjTranspose_apply] using h

private lemma ptraceRight_quad_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (x : α → ℂ) :
    star x ⬝ᵥ (ptraceRight M *ᵥ x) =
      ∑ b : β, star (fun p : α × β => if p.2 = b then x p.1 else 0) ⬝ᵥ
        (M *ᵥ (fun p : α × β => if p.2 = b then x p.1 else 0)) := by
  have hinner : ∀ b : β,
      star (fun p : α × β => if p.2 = b then x p.1 else 0) ⬝ᵥ
        (M *ᵥ (fun p : α × β => if p.2 = b then x p.1 else 0)) =
      ∑ a1 : α, ∑ a2 : α, star (x a1) * M (a1, b) (a2, b) * x a2 := by
    intro b
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [mul_assoc]
      · intro b2 _ hb2; simp [hb2]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro b1 _ hb1; simp [hb1]
    · intro h; exact absurd (Finset.mem_univ b) h
  simp_rw [hinner]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, ptraceRight, Matrix.of_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma ptraceRight_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {M : Matrix (α × β) (α × β) ℂ} (hM : M.PosSemidef) : (ptraceRight M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨ptraceRight_isHermitian hM.1, fun x => ?_⟩
  rw [ptraceRight_quad_eq]
  exact Finset.sum_nonneg fun b _ => hM.2 _

lemma ptraceRight_posDef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty β]
    {M : Matrix (α × β) (α × β) ℂ} (hM : M.PosDef) : (ptraceRight M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨ptraceRight_isHermitian hM.1, fun x hx => ?_⟩
  rw [ptraceRight_quad_eq]
  refine Finset.sum_pos (fun b _ => @hM.2 (fun p : α × β => if p.2 = b then x p.1 else 0) ?_) Finset.univ_nonempty
  intro h0
  apply hx
  funext a
  have := congrFun h0 (a, b)
  simpa using this

lemma ptraceRight_trace {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) :
    (ptraceRight M).trace = M.trace := by
  simp [Matrix.trace, ptraceRight, Fintype.sum_prod_type]

lemma ptraceRight_add {α β : Type*} [Fintype β] (A B : Matrix (α × β) (α × β) ℂ) :
    ptraceRight (A + B) = ptraceRight A + ptraceRight B := by
  ext a1 a2; simp [ptraceRight, Finset.sum_add_distrib]

lemma ptraceRight_sub {α β : Type*} [Fintype β] (A B : Matrix (α × β) (α × β) ℂ) :
    ptraceRight (A - B) = ptraceRight A - ptraceRight B := by
  ext a1 a2; simp [ptraceRight, Finset.sum_sub_distrib]

lemma ptraceRight_smul {α β : Type*} [Fintype β] (c : ℂ) (A : Matrix (α × β) (α × β) ℂ) :
    ptraceRight (c • A) = c • ptraceRight A := by
  ext a1 a2; simp [ptraceRight, Finset.mul_sum]

lemma ptraceRight_one {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β] :
    ptraceRight (1 : Matrix (α × β) (α × β) ℂ) = (Fintype.card β : ℂ) • (1 : Matrix α α ℂ) := by
  ext a1 a2
  by_cases h : a1 = a2
  · subst h; simp [ptraceRight, Matrix.one_apply]
  · simp [ptraceRight, Matrix.one_apply, h]

lemma ptraceRight_mul_embedLeft {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix (α × β) (α × β) ℂ) (Y : Matrix α α ℂ) :
    ptraceRight (A * embedLeft Y) = ptraceRight A * Y := by
  ext a1 a2
  simp only [ptraceRight, Matrix.of_apply, Matrix.mul_apply, embedLeft, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb']
  · intro h; exact absurd (Finset.mem_univ b) h

lemma ptraceRight_embedLeft_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Y : Matrix α α ℂ) (B : Matrix (α × β) (α × β) ℂ) :
    ptraceRight (embedLeft Y * B) = Y * ptraceRight B := by
  ext a1 a2
  simp only [ptraceRight, Matrix.of_apply, Matrix.mul_apply, embedLeft, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [Ne.symm hb']
  · intro h; exact absurd (Finset.mem_univ b) h

lemma embedLeft_conjTranspose {α β : Type*} [DecidableEq β] (Y : Matrix α α ℂ) :
    (embedLeft (β := β) Y)ᴴ = embedLeft Yᴴ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases h : b1 = b2
  · subst h; simp [embedLeft, Matrix.conjTranspose_apply]
  · simp [embedLeft, Matrix.conjTranspose_apply, h, Ne.symm h]

lemma trace_embedLeft_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Y : Matrix α α ℂ) (M : Matrix (α × β) (α × β) ℂ) :
    (embedLeft Y * M).trace = (Y * ptraceRight M).trace := by
  rw [← ptraceRight_trace (embedLeft Y * M), ptraceRight_embedLeft_mul]

lemma embedRight_posDef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {B : Matrix β β ℂ} (hB : B.PosDef) : (embedRight (α := α) B).PosDef := by
  have hB_psd := hB.posSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hB_psd
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hB ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases h : a1 = a2
    · subst h
      have hb := congrFun (congrFun hB.1.eq b1) b2
      simpa [embedRight, Matrix.conjTranspose_apply] using hb
    · simp [embedRight, Matrix.conjTranspose_apply, h, Ne.symm h]
  · have hsum : star x ⬝ᵥ (embedRight B *ᵥ x) =
        ∑ a : α, star (fun b => x (a, b)) ⬝ᵥ (B *ᵥ (fun b => x (a, b))) := by
      simp only [dotProduct, Matrix.mulVec, embedRight, Matrix.of_apply, Pi.star_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
      congr 1
      rw [Finset.sum_eq_single a1]
      · simp
      · intro a2 _ ha2; simp [Ne.symm ha2]
      · intro h; exact absurd (Finset.mem_univ a1) h
    rw [hsum]
    have hex : ∃ a0 : α, (fun b => x (a0, b)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx; funext ⟨a, b⟩; exact congrFun (hall a) b
    rcases hex with ⟨a0, ha0⟩
    have hpos0 := @hB.2 (fun b => x (a0, b)) ha0
    exact lt_of_lt_of_le hpos0
      (Finset.single_le_sum (fun a _ => hB_psd.2 (fun b => x (a, b))) (Finset.mem_univ a0))

lemma embedRight_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (B1 B2 : Matrix β β ℂ) :
    embedRight (α := α) B1 * embedRight B2 = embedRight (B1 * B2) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.mul_apply, embedRight, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : a1 = a2
  · subst h
    rw [Finset.sum_eq_single a1]
    · simp
    · intro a' _ ha'; simp [Ne.symm ha']
    · intro hm; exact absurd (Finset.mem_univ a1) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun a' _ => ?_
    by_cases ha : a1 = a'
    · subst ha; simp [h]
    · simp [ha]

lemma embedRight_conjTranspose {α β : Type*} [DecidableEq α] (B : Matrix β β ℂ) :
    (embedRight (α := α) B)ᴴ = embedRight Bᴴ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases h : a1 = a2
  · subst h; simp [embedRight, Matrix.conjTranspose_apply]
  · simp [embedRight, Matrix.conjTranspose_apply, h, Ne.symm h]

lemma embedRight_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    embedRight (α := α) (1 : Matrix β β ℂ) = (1 : Matrix (α × β) (α × β) ℂ) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [embedRight, Matrix.one_apply, ha, hb]

lemma embedRight_add {α β : Type*} [DecidableEq α] (B1 B2 : Matrix β β ℂ) :
    embedRight (α := α) (B1 + B2) = embedRight B1 + embedRight B2 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases ha : a1 = a2 <;> simp [embedRight, ha]

lemma embedRight_smul {α β : Type*} [DecidableEq α] (c : ℂ) (B : Matrix β β ℂ) :
    embedRight (α := α) (c • B) = c • embedRight B := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases ha : a1 = a2 <;> simp [embedRight, ha]

lemma trace_mul_embedRight {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (M : Matrix (α × β) (α × β) ℂ) (B : Matrix β β ℂ) :
    (M * embedRight B).trace = (ptraceLeft M * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, embedRight, ptraceLeft,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  have hL : (∑ a1 : α, ∑ a2 : α, ∑ b2 : β, M (a1, b1) (a2, b2) * if a2 = a1 then B b2 b1 else 0) =
      ∑ a1 : α, ∑ b2 : β, M (a1, b1) (a1, b2) * B b2 b1 := by
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_eq_single a1]
    · simp
    · intro a2 _ ha2; simp [ha2]
    · intro h; exact absurd (Finset.mem_univ a1) h
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b2 _ => by rw [Finset.sum_mul]

/-- Real Hilbert-Schmidt inner product `Re Tr(Xᴴ * Y)`. -/
def hsInner {α : Type*} [Fintype α] (X Y : Matrix α α ℂ) : ℝ :=
  Complex.re (Xᴴ * Y).trace

/-- Squared Hilbert-Schmidt norm `Re Tr(Xᴴ * X)`. -/
def hsNormSq {α : Type*} [Fintype α] (X : Matrix α α ℂ) : ℝ :=
  hsInner X X

lemma hsInner_comm {α : Type*} [Fintype α] (X Y : Matrix α α ℂ) :
    hsInner X Y = hsInner Y X := by
  unfold hsInner
  have h1 : (Yᴴ * X).trace = star ((Xᴴ * Y).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h1]
  simp

lemma hsInner_add_left {α : Type*} [Fintype α] (X1 X2 Y : Matrix α α ℂ) :
    hsInner (X1 + X2) Y = hsInner X1 Y + hsInner X2 Y := by
  simp [hsInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

lemma hsInner_sub_left {α : Type*} [Fintype α] (X1 X2 Y : Matrix α α ℂ) :
    hsInner (X1 - X2) Y = hsInner X1 Y - hsInner X2 Y := by
  simp [hsInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

lemma hsInner_sub_right {α : Type*} [Fintype α] (X Y1 Y2 : Matrix α α ℂ) :
    hsInner X (Y1 - Y2) = hsInner X Y1 - hsInner X Y2 := by
  simp [hsInner, Matrix.mul_sub, Matrix.trace_sub]

lemma hsInner_embedLeft {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Y : Matrix α α ℂ) (M : Matrix (α × β) (α × β) ℂ) :
    hsInner (embedLeft Y) M = hsInner Y (ptraceRight M) := by
  unfold hsInner
  rw [embedLeft_conjTranspose, trace_embedLeft_mul]

lemma hsNormSq_eq_sum {α : Type*} [Fintype α] (X : Matrix α α ℂ) :
    hsNormSq X = ∑ i : α, ∑ j : α, Complex.normSq (X i j) := by
  unfold hsNormSq hsInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (star (X i j) * X i j).re = Complex.normSq (X i j) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact h

lemma hsNormSq_nonneg {α : Type*} [Fintype α] (X : Matrix α α ℂ) : 0 ≤ hsNormSq X := by
  rw [hsNormSq_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

lemma hsNormSq_eq_zero_iff {α : Type*} [Fintype α] (X : Matrix α α ℂ) :
    hsNormSq X = 0 ↔ X = 0 := by
  rw [hsNormSq_eq_sum]
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
      Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _)).mp h i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Complex.normSq_nonneg _)).mp
      hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · rintro rfl; simp

/-- Matrix logarithm of a positive-definite matrix via Hermitian functional calculus. -/
noncomputable def posDefLog {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) : Matrix α α ℂ :=
  hA.isHermitian.cfc Real.log

/-- Quantum relative entropy `D(A ‖ B) = Re Tr(A (log A - log B) - A + B)` for `A, B > 0`. -/
noncomputable def relEntropy {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) : ℝ :=
  Complex.re (A * (posDefLog hA - posDefLog hB) - A + B).trace

/-- Interpolation operator `M_t(A, B)(Y) = (1 - t) Y B + t A Y`. -/
def mtOp {α : Type*} [Fintype α] (A B : Matrix α α ℂ) (t : ℝ) (Y : Matrix α α ℂ) :
    Matrix α α ℂ :=
  ((1 - t : ℝ) : ℂ) • (Y * B) + ((t : ℝ) : ℂ) • (A * Y)

/-- Explicit inverse of `M_t(A, B)` in the eigenbases of `A > 0` and `B > 0`. -/
noncomputable def invMt {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) (X : Matrix α α ℂ) :
    Matrix α α ℂ :=
  let UA : Matrix α α ℂ := hA.isHermitian.eigenvectorUnitary
  let UB : Matrix α α ℂ := hB.isHermitian.eigenvectorUnitary
  let Xtilde := UAᴴ * X * UB
  UA * Matrix.of (fun i j =>
    Xtilde i j / (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * UBᴴ

lemma convex_eig_pos {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : α) :
    0 < (1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i := by
  have ha := hA.eigenvalues_pos i
  have hb := hB.eigenvalues_pos j
  have h1 : 0 ≤ t := ht.1
  have h2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rcases eq_or_lt_of_le h1 with rfl | ht_pos
  · simp [hb]
  · nlinarith

lemma mtOp_invMt {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Matrix α α ℂ) :
    mtOp A B t (invMt hA hB t X) = X := by
  let UA : Matrix α α ℂ := hA.isHermitian.eigenvectorUnitary
  let UB : Matrix α α ℂ := hB.isHermitian.eigenvectorUnitary
  have hUA_L : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hUA_R : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
  have hUB_L : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.isHermitian.eigenvectorUnitary.2
  have hUB_R : UB * UBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB.isHermitian.eigenvectorUnitary.2
  let dA := Matrix.diagonal (fun i : α => (hA.isHermitian.eigenvalues i : ℂ))
  let dB := Matrix.diagonal (fun j : α => (hB.isHermitian.eigenvalues j : ℂ))
  have hAspec : A = UA * dA * UAᴴ := by
    simpa [UA, dA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  have hBspec : B = UB * dB * UBᴴ := by
    simpa [UB, dB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hB.isHermitian.spectral_theorem
  let D : Matrix α α ℂ := Matrix.of fun i j =>
    (UAᴴ * X * UB) i j /
      (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ)
  have hInv : invMt hA hB t X = UA * D * UBᴴ := rfl
  have h1 : (UA * D * UBᴴ) * B = UA * (D * dB) * UBᴴ := by
    rw [hBspec]
    calc (UA * D * UBᴴ) * (UB * dB * UBᴴ)
        = UA * D * (UBᴴ * UB) * dB * UBᴴ := by simp only [Matrix.mul_assoc]
      _ = UA * D * dB * UBᴴ := by rw [hUB_L, Matrix.mul_one]
      _ = UA * (D * dB) * UBᴴ := by simp only [Matrix.mul_assoc]
  have h2 : A * (UA * D * UBᴴ) = UA * (dA * D) * UBᴴ := by
    rw [hAspec]
    calc (UA * dA * UAᴴ) * (UA * D * UBᴴ)
        = UA * dA * (UAᴴ * UA) * D * UBᴴ := by simp only [Matrix.mul_assoc]
      _ = UA * dA * D * UBᴴ := by rw [hUA_L, Matrix.mul_one]
      _ = UA * (dA * D) * UBᴴ := by simp only [Matrix.mul_assoc]
  have hmid :
      ((1 - t : ℝ) : ℂ) • (D * dB) + ((t : ℝ) : ℂ) • (dA * D) = UAᴴ * X * UB := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dA, dB, Matrix.mul_diagonal,
      Matrix.diagonal_mul, D, Matrix.of_apply]
    have hpos := convex_eig_pos hA hB ht i j
    have hne : (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    have hsum : ((1 - t : ℝ) : ℂ) * (hB.isHermitian.eigenvalues j : ℂ) +
        ((t : ℝ) : ℂ) * (hA.isHermitian.eigenvalues i : ℂ) =
        (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      push_cast; ring
    have halg : ((1 - t : ℝ) : ℂ) * ((UAᴴ * X * UB) i j /
          (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ) *
            (hB.isHermitian.eigenvalues j : ℂ)) +
          ((t : ℝ) : ℂ) * ((hA.isHermitian.eigenvalues i : ℂ) * ((UAᴴ * X * UB) i j /
          (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ))) =
        (UAᴴ * X * UB) i j * (((1 - t : ℝ) : ℂ) * (hB.isHermitian.eigenvalues j : ℂ) +
            ((t : ℝ) : ℂ) * (hA.isHermitian.eigenvalues i : ℂ)) /
          (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by ring
    rw [halg, hsum, mul_div_cancel_right₀ _ hne]
  unfold mtOp
  rw [hInv, h1, h2]
  calc ((1 - t : ℝ) : ℂ) • (UA * (D * dB) * UBᴴ) + ((t : ℝ) : ℂ) • (UA * (dA * D) * UBᴴ)
      = UA * (((1 - t : ℝ) : ℂ) • (D * dB) + ((t : ℝ) : ℂ) • (dA * D)) * UBᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = UA * (UAᴴ * X * UB) * UBᴴ := by rw [hmid]
    _ = (UA * UAᴴ) * X * (UB * UBᴴ) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hUA_R, hUB_R, Matrix.one_mul, Matrix.mul_one]

lemma invMt_mtOp {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (Y : Matrix α α ℂ) :
    invMt hA hB t (mtOp A B t Y) = Y := by
  let UA : Matrix α α ℂ := hA.isHermitian.eigenvectorUnitary
  let UB : Matrix α α ℂ := hB.isHermitian.eigenvectorUnitary
  have hUA_R : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
  have hUB_R : UB * UBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB.isHermitian.eigenvectorUnitary.2
  let dA := Matrix.diagonal (fun i : α => (hA.isHermitian.eigenvalues i : ℂ))
  let dB := Matrix.diagonal (fun j : α => (hB.isHermitian.eigenvalues j : ℂ))
  have hAspec : UAᴴ * A * UA = dA := by
    simpa [UA, dA, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hBspec : UBᴴ * B * UB = dB := by
    simpa [UB, dB, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hconj : UAᴴ * mtOp A B t Y * UB =
      ((1 - t : ℝ) : ℂ) • ((UAᴴ * Y * UB) * dB) + ((t : ℝ) : ℂ) • (dA * (UAᴴ * Y * UB)) := by
    unfold mtOp
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · congr 1
      calc UAᴴ * (Y * B) * UB = UAᴴ * (Y * 1 * B) * UB := by rw [Matrix.mul_one]
        _ = UAᴴ * (Y * (UB * UBᴴ) * B) * UB := by rw [hUB_R]
        _ = (UAᴴ * Y * UB) * (UBᴴ * B * UB) := by simp only [Matrix.mul_assoc]
        _ = (UAᴴ * Y * UB) * dB := by rw [hBspec]
    · congr 1
      calc UAᴴ * (A * Y) * UB = UAᴴ * (A * 1 * Y) * UB := by rw [Matrix.mul_one]
        _ = UAᴴ * (A * (UA * UAᴴ) * Y) * UB := by rw [hUA_R]
        _ = (UAᴴ * A * UA) * (UAᴴ * Y * UB) := by simp only [Matrix.mul_assoc]
        _ = dA * (UAᴴ * Y * UB) := by rw [hAspec]
  unfold invMt
  change UA * Matrix.of (fun i j => (UAᴴ * mtOp A B t Y * UB) i j / _) * UBᴴ = Y
  have hmat : Matrix.of (fun i j => (UAᴴ * mtOp A B t Y * UB) i j /
      (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) =
      UAᴴ * Y * UB := by
    ext i j
    rw [Matrix.of_apply, hconj]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dA, dB, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hpos := convex_eig_pos hA hB ht i j
    have hne : (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    have hsum : ((1 - t : ℝ) : ℂ) * (hB.isHermitian.eigenvalues j : ℂ) +
        ((t : ℝ) : ℂ) * (hA.isHermitian.eigenvalues i : ℂ) =
        (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      push_cast; ring
    have halg : (((1 - t : ℝ) : ℂ) * ((UAᴴ * Y * UB) i j * (hB.isHermitian.eigenvalues j : ℂ)) +
          ((t : ℝ) : ℂ) * ((hA.isHermitian.eigenvalues i : ℂ) * (UAᴴ * Y * UB) i j)) /
          (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ) =
        (UAᴴ * Y * UB) i j * (((1 - t : ℝ) : ℂ) * (hB.isHermitian.eigenvalues j : ℂ) +
            ((t : ℝ) : ℂ) * (hA.isHermitian.eigenvalues i : ℂ)) /
          (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by ring
    rw [halg, hsum, mul_div_cancel_right₀ _ hne]
  rw [hmat]
  calc UA * (UAᴴ * Y * UB) * UBᴴ = (UA * UAᴴ) * Y * (UB * UBᴴ) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [hUA_R, hUB_R, Matrix.one_mul, Matrix.mul_one]

lemma hsInner_invMt_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) (X : Matrix α α ℂ) :
    hsInner X (invMt hA hB t X) =
      ∑ i : α, ∑ j : α,
        Complex.normSq (((hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ * X *
          (hB.isHermitian.eigenvectorUnitary : Matrix α α ℂ)) i j) /
          ((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i) := by
  let UA : Matrix α α ℂ := hA.isHermitian.eigenvectorUnitary
  let UB : Matrix α α ℂ := hB.isHermitian.eigenvectorUnitary
  let Xt := UAᴴ * X * UB
  let D : Matrix α α ℂ := Matrix.of fun i j =>
    Xt i j / (((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ)
  have htr : (Xᴴ * invMt hA hB t X).trace = (Xtᴴ * D).trace := by
    change (Xᴴ * (UA * D * UBᴴ)).trace = ((UAᴴ * X * UB)ᴴ * D).trace
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h1 : Xᴴ * (UA * D * UBᴴ) = (Xᴴ * UA * D) * UBᴴ := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  unfold hsInner
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, D, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  set r : ℝ := (1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i
  have h1 : star (Xt i j) * (Xt i j / (r : ℂ)) = ((Complex.normSq (Xt i j) / r : ℝ) : ℂ) := by
    rw [mul_div_assoc', Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj]
    push_cast; rfl
  rw [h1, Complex.ofReal_re]
  simp only [Xt, UA, UB, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma hsInner_invMt_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Matrix α α ℂ) :
    0 ≤ hsInner X (invMt hA hB t X) := by
  rw [hsInner_invMt_eq_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (Complex.normSq_nonneg _) (convex_eig_pos hA hB ht i j).le

lemma hsInner_invMt_ge_of_eig_le {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {M : ℝ} (hM : 0 < M)
    (hAle : ∀ i, hA.isHermitian.eigenvalues i ≤ M)
    (hBle : ∀ j, hB.isHermitian.eigenvalues j ≤ M) (X : Matrix α α ℂ) :
    M⁻¹ * hsNormSq X ≤ hsInner X (invMt hA hB t X) := by
  let UA : Matrix α α ℂ := hA.isHermitian.eigenvectorUnitary
  let UB : Matrix α α ℂ := hB.isHermitian.eigenvectorUnitary
  have hnorm_eq : hsNormSq X = hsNormSq (UAᴴ * X * UB) := by
    unfold hsNormSq hsInner
    have hUA_R : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
    have hUB_R : UB * UBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB.isHermitian.eigenvectorUnitary.2
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hstep1 : Xᴴ * X = (Xᴴ * (UA * UAᴴ) * X * UB) * UBᴴ := by
      calc Xᴴ * X = Xᴴ * (1 * X) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = Xᴴ * ((UA * UAᴴ) * X) * (UB * UBᴴ) := by rw [hUA_R, hUB_R]
        _ = (Xᴴ * (UA * UAᴴ) * X * UB) * UBᴴ := by simp only [Matrix.mul_assoc]
    rw [hstep1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hnorm_eq, hsNormSq_eq_sum, hsInner_invMt_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hpos := convex_eig_pos hA hB ht i j
  have hden_le : (1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i ≤ M := by
    have h1 : 0 ≤ t := ht.1
    have h2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    nlinarith [hAle i, hBle j]
  rw [div_eq_mul_inv, mul_comm (M⁻¹)]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hM hpos).mpr hden_le) (Complex.normSq_nonneg _)

/-- Exact 1D scalar FTC identity on `[0, 1]`. -/
lemma scalar_relEntropy_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, (1 - t) * (a - b) ^ 2 / ((1 - t) * b + t * a) =
      a * (Real.log a - Real.log b) - a + b := by
  let g : ℝ → ℝ := fun t => (1 - t) * b + t * a
  let G : ℝ → ℝ := fun t => a * Real.log (g t) - (a - b) * t
  have hg_pos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < g t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    dsimp only [g]
    have h1 : 0 ≤ t := ht.1
    have h2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rcases eq_or_lt_of_le h1 with rfl | ht_pos
    · simp [hb]
    · nlinarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((1 - t) * (a - b) ^ 2 / g t) t := by
    intro t ht
    have hgt : g t ≠ 0 := (hg_pos t ht).ne'
    have hg_d : HasDerivAt g (a - b) t := by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) * b) ((0 - 1) * b) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const b
      have h2 : HasDerivAt (fun s : ℝ => s * a) (1 * a) t :=
        (hasDerivAt_id t).mul_const a
      exact (h1.add h2).congr_deriv (by ring)
    have hG_d : HasDerivAt G (a * ((a - b) / g t) - (a - b)) t := by
      have h1 : HasDerivAt (fun s => a * Real.log (g s)) (a * ((a - b) / g t)) t :=
        (hg_d.log hgt).const_mul a
      have h2 : HasDerivAt (fun s => (a - b) * s) ((a - b) * 1) t :=
        (hasDerivAt_id t).const_mul (a - b)
      exact (h1.sub h2).congr_deriv (by ring)
    have heq : a * ((a - b) / g t) - (a - b) = (1 - t) * (a - b) ^ 2 / g t := by
      field_simp [hgt]
      dsimp only [g]
      ring
    rwa [heq] at hG_d
  have hcont : ContinuousOn (fun t => (1 - t) * (a - b) ^ 2 / g t) (Set.uIcc 0 1) := by
    refine ContinuousOn.div ?_ ?_ (fun t ht => (hg_pos t ht).ne')
    · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
    · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (continuousOn_id.mul continuousOn_const)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hint]
  dsimp only [G, g]
  simp only [sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, mul_one, mul_zero]
  ring

/-- Compact-`[0, 1]` resolvent integral representation of quantum relative entropy. -/
theorem relEntropy_eq_integral {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    relEntropy hA hB =
      ∫ t in (0 : ℝ)..1, (1 - t) * hsInner (A - B) (invMt hA hB t (A - B)) := by
  let UA : Matrix α α ℂ := hA.isHermitian.eigenvectorUnitary
  let UB : Matrix α α ℂ := hB.isHermitian.eigenvectorUnitary
  have hUA_L : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hUA_R : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
  have hUB_L : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.isHermitian.eigenvectorUnitary.2
  have hUB_R : UB * UBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB.isHermitian.eigenvectorUnitary.2
  let M : Matrix α α ℂ := UAᴴ * UB
  have hM_unit : M * Mᴴ = 1 := by
    dsimp only [M]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc UAᴴ * UB * (UBᴴ * UA) = UAᴴ * (UB * UBᴴ) * UA := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUB_R, Matrix.mul_one, hUA_L]
  have hM_unit' : Mᴴ * M = 1 := by
    dsimp only [M]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc UBᴴ * UA * (UAᴴ * UB) = UBᴴ * (UA * UAᴴ) * UB := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUA_R, Matrix.mul_one, hUB_L]
  have hrow : ∀ i : α, ∑ j : α, Complex.normSq (M i j) = 1 := by
    intro i
    have hii := congrFun (congrFun hM_unit i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
    have hre := congrArg Complex.re hii
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hcol : ∀ j : α, ∑ i : α, Complex.normSq (M i j) = 1 := by
    intro j
    have hjj := congrFun (congrFun hM_unit' j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
    have hre := congrArg Complex.re hjj
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hΔ : ∀ i j : α,
      (UAᴴ * (A - B) * UB) i j =
        ((hA.isHermitian.eigenvalues i - hB.isHermitian.eigenvalues j : ℝ) : ℂ) * M i j := by
    intro i j
    have hAspec : UAᴴ * A * UA = Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) := by
      simpa [UA, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hBspec : UBᴴ * B * UB = Matrix.diagonal (fun k => (hB.isHermitian.eigenvalues k : ℂ)) := by
      simpa [UB, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hAterm : UAᴴ * A * UB = Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) * M := by
      calc UAᴴ * A * UB = UAᴴ * (A * (UA * UAᴴ)) * UB := by rw [hUA_R, Matrix.mul_one]
        _ = (UAᴴ * A * UA) * (UAᴴ * UB) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) * M := by rw [hAspec]
    have hBterm : UAᴴ * B * UB = M * Matrix.diagonal (fun k => (hB.isHermitian.eigenvalues k : ℂ)) := by
      calc UAᴴ * B * UB = UAᴴ * (UB * UBᴴ * B) * UB := by rw [hUB_R, Matrix.one_mul]
        _ = (UAᴴ * UB) * (UBᴴ * B * UB) := by simp only [Matrix.mul_assoc]
        _ = M * Matrix.diagonal (fun k => (hB.isHermitian.eigenvalues k : ℂ)) := by rw [hBspec]
    rw [Matrix.mul_sub, Matrix.sub_mul, hAterm, hBterm]
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast; ring
  have hRHS :
      (∫ t in (0 : ℝ)..1, (1 - t) * hsInner (A - B) (invMt hA hB t (A - B))) =
      ∑ i : α, ∑ j : α,
        Complex.normSq (M i j) *
          (hA.isHermitian.eigenvalues i * (Real.log (hA.isHermitian.eigenvalues i) -
            Real.log (hB.isHermitian.eigenvalues j)) -
            hA.isHermitian.eigenvalues i + hB.isHermitian.eigenvalues j) := by
    have hfun : ∀ t : ℝ,
        (1 - t) * hsInner (A - B) (invMt hA hB t (A - B)) =
        ∑ i : α, ∑ j : α,
          Complex.normSq (M i j) *
            ((1 - t) * (hA.isHermitian.eigenvalues i - hB.isHermitian.eigenvalues j) ^ 2 /
              ((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i)) := by
      intro t
      rw [hsInner_invMt_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (1 - t) * (Complex.normSq ((UAᴴ * (A - B) * UB) i j) / _) = _
      rw [hΔ i j, Complex.normSq_mul, Complex.normSq_ofReal]
      ring
    simp_rw [hfun]
    have hint_ij : ∀ i j : α, IntervalIntegrable
        (fun t => Complex.normSq (M i j) *
          ((1 - t) * (hA.isHermitian.eigenvalues i - hB.isHermitian.eigenvalues j) ^ 2 /
            ((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i)))
        volume 0 1 := by
      intro i j
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun t ht => ?_)
      · exact (continuousOn_const.sub continuousOn_id).mul continuousOn_const
      · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const)
      · rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact (convex_eig_pos hA hB ht i j).ne'
    have hint_i : ∀ i : α, IntervalIntegrable
        (fun t => ∑ j : α, Complex.normSq (M i j) *
          ((1 - t) * (hA.isHermitian.eigenvalues i - hB.isHermitian.eigenvalues j) ^ 2 /
            ((1 - t) * hB.isHermitian.eigenvalues j + t * hA.isHermitian.eigenvalues i)))
        volume 0 1 := fun i =>
      intervalIntegrable_finset_sum_aux Finset.univ _ fun j _ => hint_ij i j
    rw [integral_finset_sum_aux Finset.univ _ fun i _ => hint_i i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum_aux Finset.univ _ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul,
        scalar_relEntropy_integral (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)]
  have hLHS :
      relEntropy hA hB =
      ∑ i : α, ∑ j : α,
        Complex.normSq (M i j) *
          (hA.isHermitian.eigenvalues i * (Real.log (hA.isHermitian.eigenvalues i) -
            Real.log (hB.isHermitian.eigenvalues j)) -
            hA.isHermitian.eigenvalues i + hB.isHermitian.eigenvalues j) := by
    have htrA : Complex.re A.trace = ∑ i : α, hA.isHermitian.eigenvalues i := by
      rw [hA.isHermitian.trace_eq_sum_eigenvalues]; simp
    have htrB : Complex.re B.trace = ∑ j : α, hB.isHermitian.eigenvalues j := by
      rw [hB.isHermitian.trace_eq_sum_eigenvalues]; simp
    have hAspec : A = UA * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * UAᴴ := by
      simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hA.isHermitian.spectral_theorem
    have hlogA : posDefLog hA =
        UA * Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) * UAᴴ := by
      simp [posDefLog, Matrix.IsHermitian.cfc, UA, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose, Function.comp_def]
    have hlogB : posDefLog hB =
        UB * Matrix.diagonal (fun j => (Real.log (hB.isHermitian.eigenvalues j) : ℂ)) * UBᴴ := by
      simp [posDefLog, Matrix.IsHermitian.cfc, UB, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose, Function.comp_def]
    have hAlogA : Complex.re (A * posDefLog hA).trace =
        ∑ i : α, hA.isHermitian.eigenvalues i * Real.log (hA.isHermitian.eigenvalues i) := by
      have h1 : A * posDefLog hA =
          UA * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i *
            Real.log (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * UAᴴ := by
        rw [hlogA]; nth_rw 1 [hAspec]
        calc (UA * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * UAᴴ) *
              (UA * Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) * UAᴴ)
            = UA * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * (UAᴴ * UA) *
                Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) * UAᴴ := by
              simp only [Matrix.mul_assoc]
          _ = UA * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
                Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) * UAᴴ := by
              rw [hUA_L, Matrix.mul_one]
          _ = UA * (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
                Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ))) * UAᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
              congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUA_L, Matrix.one_mul, Matrix.trace_diagonal]
      simp
    have hAlogB : Complex.re (A * posDefLog hB).trace =
        ∑ i : α, ∑ j : α,
          Complex.normSq (M i j) *
            (hA.isHermitian.eigenvalues i * Real.log (hB.isHermitian.eigenvalues j)) := by
      have h1 : (A * posDefLog hB).trace =
          (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * M *
            Matrix.diagonal (fun j => (Real.log (hB.isHermitian.eigenvalues j) : ℂ)) * Mᴴ).trace := by
        rw [hlogB]; nth_rw 1 [hAspec]
        simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have hstep : (UA * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * UAᴴ) *
              (UB * Matrix.diagonal (fun j => (Real.log (hB.isHermitian.eigenvalues j) : ℂ)) * UBᴴ) =
            UA * (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * (UAᴴ * UB) *
              Matrix.diagonal (fun j => (Real.log (hB.isHermitian.eigenvalues j) : ℂ)) * UBᴴ) := by
          simp only [Matrix.mul_assoc]
        rw [hstep, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag_apply]
      have hentry : ∀ i : α,
          (Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) * M *
            Matrix.diagonal (fun j => (Real.log (hB.isHermitian.eigenvalues j) : ℂ)) * Mᴴ) i i =
          ∑ j : α, (hA.isHermitian.eigenvalues i : ℂ) * M i j *
            (Real.log (hB.isHermitian.eigenvalues j) : ℂ) * star (M i j) := by
        intro i
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
      simp_rw [hentry, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hc : (hA.isHermitian.eigenvalues i : ℂ) * M i j *
          (Real.log (hB.isHermitian.eigenvalues j) : ℂ) * star (M i j) =
          ((Complex.normSq (M i j) * (hA.isHermitian.eigenvalues i *
            Real.log (hB.isHermitian.eigenvalues j)) : ℝ) : ℂ) := by
        have hnm : M i j * star (M i j) = (Complex.normSq (M i j) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        calc (hA.isHermitian.eigenvalues i : ℂ) * M i j *
              (Real.log (hB.isHermitian.eigenvalues j) : ℂ) * star (M i j)
            = (M i j * star (M i j)) *
                ((hA.isHermitian.eigenvalues i : ℂ) * (Real.log (hB.isHermitian.eigenvalues j) : ℂ)) := by ring
          _ = _ := by rw [hnm]; push_cast; ring
      rw [hc, Complex.ofReal_re]
    unfold relEntropy
    rw [Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Complex.add_re, Complex.sub_re, Complex.sub_re, hAlogA, hAlogB, htrA, htrB]
    have hS1 : ∑ i : α, ∑ j : α, Complex.normSq (M i j) *
        (hA.isHermitian.eigenvalues i * Real.log (hA.isHermitian.eigenvalues i)) =
        ∑ i : α, hA.isHermitian.eigenvalues i * Real.log (hA.isHermitian.eigenvalues i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hrow i, one_mul]
    have hS2 : ∑ i : α, ∑ j : α, Complex.normSq (M i j) * hA.isHermitian.eigenvalues i =
        ∑ i : α, hA.isHermitian.eigenvalues i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hrow i, one_mul]
    have hS3 : ∑ i : α, ∑ j : α, Complex.normSq (M i j) * hB.isHermitian.eigenvalues j =
        ∑ j : α, hB.isHermitian.eigenvalues j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hcol j, one_mul]
    have hexp : ∑ i : α, ∑ j : α,
        Complex.normSq (M i j) *
          (hA.isHermitian.eigenvalues i * (Real.log (hA.isHermitian.eigenvalues i) -
            Real.log (hB.isHermitian.eigenvalues j)) -
            hA.isHermitian.eigenvalues i + hB.isHermitian.eigenvalues j) =
        (∑ i : α, ∑ j : α, Complex.normSq (M i j) *
          (hA.isHermitian.eigenvalues i * Real.log (hA.isHermitian.eigenvalues i))) -
        (∑ i : α, ∑ j : α, Complex.normSq (M i j) *
          (hA.isHermitian.eigenvalues i * Real.log (hB.isHermitian.eigenvalues j))) -
        (∑ i : α, ∑ j : α, Complex.normSq (M i j) * hA.isHermitian.eigenvalues i) +
        (∑ i : α, ∑ j : α, Complex.normSq (M i j) * hB.isHermitian.eigenvalues j) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hS1, hS2, hS3]
  exact hLHS.trans hRHS.symm

lemma ptraceRight_mtOp_embedLeft {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix (α × β) (α × β) ℂ) (t : ℝ) (Y : Matrix α α ℂ) :
    ptraceRight (mtOp A B t (embedLeft Y)) = mtOp (ptraceRight A) (ptraceRight B) t Y := by
  unfold mtOp
  rw [ptraceRight_add, ptraceRight_smul, ptraceRight_smul,
      ptraceRight_embedLeft_mul, ptraceRight_mul_embedLeft]

lemma hsInner_mtOp_symm {α : Type*} [Fintype α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) (X Y : Matrix α α ℂ) :
    hsInner X (mtOp A B t Y) = hsInner (mtOp A B t X) Y := by
  unfold hsInner mtOp
  have h1 : (Xᴴ * (((1 - t : ℝ) : ℂ) • (Y * B) + ((t : ℝ) : ℂ) • (A * Y))).trace =
      ((((1 - t : ℝ) : ℂ) • (X * B) + ((t : ℝ) : ℂ) • (A * X))ᴴ * Y).trace := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
    congr 1
    · rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
          Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul, hB.eq]
      congr 1
      calc (Xᴴ * (Y * B)).trace = ((Xᴴ * Y) * B).trace := by rw [Matrix.mul_assoc]
        _ = (B * (Xᴴ * Y)).trace := Matrix.trace_mul_comm (Xᴴ * Y) B
        _ = (B * Xᴴ * Y).trace := by rw [Matrix.mul_assoc]
    · rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
          Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul, hA.eq]
      congr 1
      rw [Matrix.mul_assoc]
  rw [h1]

/-- Exact Pythagorean deficit identity at every `t ∈ [0, 1]`. -/
lemma dpi_integrand_pythagoras {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β]
    {A B : Matrix (α × β) (α × β) ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let hA1 := ptraceRight_posDef hA
    let hB1 := ptraceRight_posDef hB
    let Δ := A - B
    let Δ1 := ptraceRight A - ptraceRight B
    let W := Δ - mtOp A B t (embedLeft (invMt hA1 hB1 t Δ1))
    hsInner Δ (invMt hA hB t Δ) - hsInner Δ1 (invMt hA1 hB1 t Δ1) =
      hsInner W (invMt hA hB t W) := by
  intro hA1 hB1 Δ Δ1 W
  let U := invMt hA hB t Δ
  let V := embedLeft (β := β) (invMt hA1 hB1 t Δ1)
  have hW_eq : invMt hA hB t W = U - V := by
    have hlin : ∀ X1 X2 : Matrix (α × β) (α × β) ℂ,
        invMt hA hB t (X1 - X2) = invMt hA hB t X1 - invMt hA hB t X2 := by
      intro X1 X2
      dsimp only [invMt]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul, sub_div]
    rw [hlin Δ (mtOp A B t V), invMt_mtOp hA hB ht V]
  have hΔ_eq : Δ = mtOp A B t U := (mtOp_invMt hA hB ht Δ).symm
  have h1 : hsInner Δ V = hsInner Δ1 (invMt hA1 hB1 t Δ1) := by
    rw [hsInner_comm, hsInner_embedLeft, ptraceRight_sub, hsInner_comm]
  have h2 : hsInner (mtOp A B t V) U = hsInner Δ1 (invMt hA1 hB1 t Δ1) := by
    rw [← hsInner_mtOp_symm hA.isHermitian hB.isHermitian t V U, ← hΔ_eq, hsInner_comm, h1]
  have h3 : hsInner (mtOp A B t V) V = hsInner Δ1 (invMt hA1 hB1 t Δ1) := by
    rw [hsInner_comm, hsInner_embedLeft, ptraceRight_mtOp_embedLeft,
        mtOp_invMt hA1 hB1 ht Δ1, hsInner_comm]
  rw [hW_eq]
  change hsInner Δ U - hsInner Δ1 (invMt hA1 hB1 t Δ1) = hsInner (Δ - mtOp A B t V) (U - V)
  rw [hsInner_sub_right (Δ - mtOp A B t V) U V,
      hsInner_sub_left Δ (mtOp A B t V) U,
      hsInner_sub_left Δ (mtOp A B t V) V, h1, h2, h3]
  ring

private lemma dpi_term_continuousOn {γ : Type*} [Fintype γ] [DecidableEq γ]
    {P Q : Matrix γ γ ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    ContinuousOn (fun t => (1 - t) * hsInner (P - Q) (invMt hP hQ t (P - Q))) (Set.Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun t => (1 - t) * ∑ i : γ, ∑ j : γ,
      Complex.normSq (((hP.isHermitian.eigenvectorUnitary : Matrix γ γ ℂ)ᴴ * (P - Q) *
        (hQ.isHermitian.eigenvectorUnitary : Matrix γ γ ℂ)) i j) /
        ((1 - t) * hQ.isHermitian.eigenvalues j + t * hP.isHermitian.eigenvalues i))
      (Set.Icc (0 : ℝ) 1) := by
    refine (continuousOn_const.sub continuousOn_id).mul ?_
    refine continuousOn_finset_sum_aux Finset.univ _ fun i _ =>
      continuousOn_finset_sum_aux Finset.univ _ fun j _ => ?_
    refine continuousOn_const.div ?_ fun t ht => (convex_eig_pos hP hQ ht i j).ne'
    exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
      (continuousOn_id.mul continuousOn_const)
  simpa [hsInner_invMt_eq_sum] using hcont

private lemma dpi_term_intervalIntegrable {γ : Type*} [Fintype γ] [DecidableEq γ]
    {P Q : Matrix γ γ ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    IntervalIntegrable (fun t => (1 - t) * hsInner (P - Q) (invMt hP hQ t (P - Q))) volume 0 1 :=
  ((dpi_term_continuousOn hP hQ).mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable

/-- Exact integral deficit identity for partial-trace monotonicity of relative entropy. -/
theorem relEntropy_sub_ptraceRight_eq_integral {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β]
    {A B : Matrix (α × β) (α × β) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    let hA1 := ptraceRight_posDef hA
    let hB1 := ptraceRight_posDef hB
    let W : ℝ → Matrix (α × β) (α × β) ℂ := fun t =>
      (A - B) - mtOp A B t (embedLeft (invMt hA1 hB1 t (ptraceRight A - ptraceRight B)))
    relEntropy hA hB - relEntropy hA1 hB1 =
      ∫ t in (0 : ℝ)..1, (1 - t) * hsInner (W t) (invMt hA hB t (W t)) := by
  intro hA1 hB1 W
  rw [relEntropy_eq_integral hA hB, relEntropy_eq_integral hA1 hB1]
  rw [← intervalIntegral.integral_sub (dpi_term_intervalIntegrable hA hB)
      (dpi_term_intervalIntegrable hA1 hB1)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hp := dpi_integrand_pythagoras hA hB ht
  dsimp only [W] at hp ⊢
  rw [← mul_sub, hp]

/-- Data-processing inequality for quantum relative entropy under right partial trace. -/
theorem relEntropy_ptraceRight_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β]
    {A B : Matrix (α × β) (α × β) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    relEntropy (ptraceRight_posDef hA) (ptraceRight_posDef hB) ≤ relEntropy hA hB := by
  have hdiff := relEntropy_sub_ptraceRight_eq_integral hA hB
  dsimp only at hdiff
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1,
      (1 - t) * hsInner ((A - B) - mtOp A B t (embedLeft (invMt (ptraceRight_posDef hA)
        (ptraceRight_posDef hB) t (ptraceRight A - ptraceRight B))))
        (invMt hA hB t ((A - B) - mtOp A B t (embedLeft (invMt (ptraceRight_posDef hA)
          (ptraceRight_posDef hB) t (ptraceRight A - ptraceRight B))))) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
    exact mul_nonneg (sub_nonneg.mpr ht.2) (hsInner_invMt_nonneg hA hB ht _)
  linarith

end RelativeEntropyDPI

/-! ## 3. Tripartite Strong Subadditivity and Flat-Middle Equality via `ε → 0⁺` -/

section TripartiteSSA

lemma posDef_add_eps_one {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (ρ + (ε : ℂ) • (1 : Matrix α α ℂ)).PosDef := by
  have h1 : ((ε : ℂ) • (1 : Matrix α α ℂ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    · have hdot : star x ⬝ᵥ (((ε : ℂ) • (1 : Matrix α α ℂ)) *ᵥ x) =
          (ε : ℂ) * ∑ i : α, (Complex.normSq (x i) : ℂ) := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul,
          dotProduct, Pi.star_apply, Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnm : x i * starRingEnd ℂ (x i) = (Complex.normSq (x i) : ℂ) := Complex.mul_conj _
        rw [Complex.star_def, ← hnm]; ring
      rw [hdot, Complex.pos_iff]
      have hne : ∃ i, x i ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      rcases hne with ⟨i0, hi0⟩
      have hsum_pos : 0 < ∑ i : α, Complex.normSq (x i) :=
        lt_of_lt_of_le (Complex.normSq_pos.mpr hi0)
          (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i0))
      have hcast : ((ε : ℂ) * ∑ i : α, (Complex.normSq (x i) : ℂ)) =
          ((ε * ∑ i : α, Complex.normSq (x i) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_pos hε hsum_pos, rfl⟩
  exact h1.posSemidef_add hρ

lemma posDefLog_add_eps_eq_diag {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    posDefLog (posDef_add_eps_one hρ hε) =
      (hρ.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun i => (Real.log (hρ.isHermitian.eigenvalues i + ε) : ℂ)) *
        (hρ.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  let U : Matrix α α ℂ := hρ.isHermitian.eigenvectorUnitary
  have hU_R : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ.isHermitian.eigenvectorUnitary.2
  have hdiagA : ρ + (ε : ℂ) • 1 =
      U * Matrix.diagonal (fun i => ((hρ.isHermitian.eigenvalues i + ε : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (ε : ℂ) • (1 : Matrix α α ℂ) = U * Matrix.diagonal (fun _ : α => (ε : ℂ)) * Uᴴ := by
      rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_R]
    have hsp : ρ = U * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hρ.isHermitian.spectral_theorem
    conv_lhs => rw [hsp, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  exact isHermitian_cfc_eq_of_unitary_diag (posDef_add_eps_one hρ hε).isHermitian
    hρ.isHermitian.eigenvectorUnitary (fun i => hρ.isHermitian.eigenvalues i + ε) hdiagA Real.log

lemma posDefLog_add_eps_trace {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    Complex.re ((ρ + (ε : ℂ) • 1) * posDefLog (posDef_add_eps_one hρ hε)).trace =
      ∑ i : α, (hρ.isHermitian.eigenvalues i + ε) * Real.log (hρ.isHermitian.eigenvalues i + ε) := by
  let U : Matrix α α ℂ := hρ.isHermitian.eigenvectorUnitary
  have hU_L : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hρ.isHermitian.eigenvectorUnitary.2
  have hU_R : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ.isHermitian.eigenvectorUnitary.2
  let D1 : Matrix α α ℂ := Matrix.diagonal (fun i => ((hρ.isHermitian.eigenvalues i + ε : ℝ) : ℂ))
  let D2 : Matrix α α ℂ := Matrix.diagonal (fun i => (Real.log (hρ.isHermitian.eigenvalues i + ε) : ℂ))
  have hdiagA : ρ + (ε : ℂ) • 1 = U * D1 * Uᴴ := by
    have h1 : (ε : ℂ) • (1 : Matrix α α ℂ) = U * Matrix.diagonal (fun _ : α => (ε : ℂ)) * Uᴴ := by
      rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_R]
    have hsp : ρ = U * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hρ.isHermitian.spectral_theorem
    conv_lhs => rw [hsp, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j <;> simp [D1, hij]
  rw [posDefLog_add_eps_eq_diag hρ hε]
  change Complex.re ((ρ + (ε : ℂ) • 1) * (U * D2 * Uᴴ)).trace = _
  rw [hdiagA]
  have hmul : (U * D1 * Uᴴ) * (U * D2 * Uᴴ) = U * (D1 * D2) * Uᴴ := by
    calc (U * D1 * Uᴴ) * (U * D2 * Uᴴ)
        = U * D1 * (Uᴴ * U) * D2 * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * D1 * D2 * Uᴴ := by rw [hU_L, Matrix.mul_one]
      _ = U * (D1 * D2) * Uᴴ := by simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_L, Matrix.one_mul]
  simp [D1, D2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

lemma posDefLog_embedRight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {B : Matrix β β ℂ} (hB : B.PosDef) :
    posDefLog (embedRight_posDef (α := α) hB) = embedRight (posDefLog hB) := by
  let UB : Matrix β β ℂ := hB.isHermitian.eigenvectorUnitary
  have hUB_R : UB * UBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB.isHermitian.eigenvectorUnitary.2
  let V : Matrix.unitaryGroup (α × β) ℂ :=
    ⟨embedRight UB, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, embedRight_conjTranspose,
          embedRight_mul, hUB_R, embedRight_one]⟩
  have hdiag : embedRight (α := α) B =
      (V : Matrix (α × β) (α × β) ℂ) *
        Matrix.diagonal (fun p : α × β => (hB.isHermitian.eigenvalues p.2 : ℂ)) *
        (V : Matrix (α × β) (α × β) ℂ)ᴴ := by
    have hsp : B = UB * Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ)) * UBᴴ := by
      simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hB.isHermitian.spectral_theorem
    have hmd : embedRight (α := α) (Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ))) =
        Matrix.diagonal (fun p : α × β => (hB.isHermitian.eigenvalues p.2 : ℂ)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [embedRight, ha, hb]
    calc embedRight (α := α) B
        = embedRight (UB * Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ)) * UBᴴ) := by rw [← hsp]
      _ = embedRight UB * embedRight (Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ))) *
            (embedRight UB)ᴴ := by rw [embedRight_conjTranspose, embedRight_mul, embedRight_mul]
      _ = _ := by rw [hmd]
  have hcfc := isHermitian_cfc_eq_of_unitary_diag (embedRight_posDef (α := α) hB).isHermitian
    V (fun p : α × β => hB.isHermitian.eigenvalues p.2) hdiag Real.log
  have hmd_log : Matrix.diagonal (fun p : α × β => (Real.log (hB.isHermitian.eigenvalues p.2) : ℂ)) =
      embedRight (α := α) (Matrix.diagonal (fun j => (Real.log (hB.isHermitian.eigenvalues j) : ℂ))) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [embedRight, ha, hb]
  rw [posDefLog, hcfc, hmd_log]
  change embedRight UB * embedRight (Matrix.diagonal (fun j => (Real.log (hB.isHermitian.eigenvalues j) : ℂ))) *
      (embedRight UB)ᴴ = embedRight (posDefLog hB)
  rw [embedRight_conjTranspose, embedRight_mul, embedRight_mul]
  rfl

lemma posDefLog_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {B : Matrix α α ℂ} (hB : B.PosDef) :
    posDefLog (posDef_reindex e hB) = Matrix.reindex e e (posDefLog hB) := by
  let UB : Matrix α α ℂ := hB.isHermitian.eigenvectorUnitary
  have hUB_R : UB * UBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB.isHermitian.eigenvectorUnitary.2
  let V : Matrix.unitaryGroup β ℂ :=
    ⟨Matrix.reindex e e UB, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]
      have hij := congrFun (congrFun hUB_R (e.symm i)) (e.symm j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hij
      simpa [Matrix.one_apply, e.symm.injective.eq_iff] using hij⟩
  have hdiag : Matrix.reindex e e B =
      (V : Matrix β β ℂ) *
        Matrix.diagonal (fun j : β => (hB.isHermitian.eigenvalues (e.symm j) : ℂ)) *
        (V : Matrix β β ℂ)ᴴ := by
    have hsp : B = UB * Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ)) * UBᴴ := by
      simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hB.isHermitian.spectral_theorem
    ext i j
    simp only [V, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Matrix.mul_apply]
    have hL : B (e.symm i) (e.symm j) =
        ∑ k : α, UB (e.symm i) k * (hB.isHermitian.eigenvalues k : ℂ) * star (UB (e.symm j) k) := by
      conv_lhs => rw [hsp]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [hL, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      simp
  have hcfc := isHermitian_cfc_eq_of_unitary_diag (posDef_reindex e hB).isHermitian
    V (fun j : β => hB.isHermitian.eigenvalues (e.symm j)) hdiag Real.log
  rw [posDefLog, hcfc]
  ext i j
  simp only [V, posDefLog, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Function.comp_def, Matrix.reindex_apply, Matrix.submatrix_apply, UB]
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => by
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    simp

lemma posDefLog_congr {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) (h : A = B) :
    posDefLog hA = posDefLog hB := by
  subst h; rfl

lemma tendsto_mul_log_add_right (x : ℝ) (_hx : 0 ≤ x) :
    Tendsto (fun ε : ℝ => (x + ε) * Real.log (x + ε)) (𝓝[>] 0) (𝓝 (-Real.negMulLog x)) := by
  have hcont : ContinuousAt (fun u : ℝ => u * Real.log u) x := Real.continuous_mul_log.continuousAt
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hadd : Tendsto (fun ε : ℝ => x + ε) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa [add_zero] using (tendsto_const_nhds (x := x)).add hid
  have hcomp : Tendsto (fun ε : ℝ => (x + ε) * Real.log (x + ε)) (𝓝[>] 0) (𝓝 (x * Real.log x)) :=
    hcont.tendsto.comp hadd
  simpa [Real.negMulLog] using hcomp

lemma tendsto_const_mul_log_add_right (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun ε : ℝ => x * Real.log (x + ε)) (𝓝[>] 0) (𝓝 (-Real.negMulLog x)) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.negMulLog]
  · have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hadd : Tendsto (fun ε : ℝ => x + ε) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa [add_zero] using (tendsto_const_nhds (x := x)).add hid
    have hlog : Tendsto (fun ε : ℝ => Real.log (x + ε)) (𝓝[>] 0) (𝓝 (Real.log x)) :=
      (Real.continuousAt_log hpos.ne').tendsto.comp hadd
    simpa [Real.negMulLog] using hlog.const_mul x

lemma tendsto_eps_mul_log_add_right (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun ε : ℝ => ε * Real.log (x + ε)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_mul_log_add_right x hx
  have h2 := tendsto_const_mul_log_add_right x hx
  have hsub := h1.sub h2
  simp only [sub_self] at hsub
  refine hsub.congr fun ε => by ring

private lemma trace_add_smul_mul_posDefLog_embedRight
    {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (M : Matrix (σ × τ) (σ × τ) ℂ) (Q : Matrix τ τ ℂ) (hQ : Q.PosSemidef)
    (hM : ptraceLeft M = Q) (c δ : ℝ) (hδ : 0 < δ) :
    Complex.re ((M + (c : ℂ) • 1) * posDefLog (embedRight_posDef (α := σ) (posDef_add_eps_one hQ hδ))).trace =
      ∑ j : τ, (hQ.isHermitian.eigenvalues j + (Fintype.card σ : ℝ) * c) *
        Real.log (hQ.isHermitian.eigenvalues j + δ) := by
  rw [posDefLog_embedRight (posDef_add_eps_one hQ hδ), trace_mul_embedRight]
  have hpl : ptraceLeft (M + (c : ℂ) • (1 : Matrix (σ × τ) (σ × τ) ℂ)) =
      Q + (((Fintype.card σ : ℝ) * c : ℝ) : ℂ) • (1 : Matrix τ τ ℂ) := by
    ext t1 t2
    simp only [ptraceLeft, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    rw [← hM]; simp only [ptraceLeft, Matrix.of_apply]; congr 1
    by_cases ht : t1 = t2
    · subst ht; simp
    · simp [ht]
  rw [hpl, posDefLog_add_eps_eq_diag hQ hδ]
  let UQ : Matrix τ τ ℂ := hQ.isHermitian.eigenvectorUnitary
  have hUQ_L : UQᴴ * UQ = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ.isHermitian.eigenvectorUnitary.2
  have hUQ_R : UQ * UQᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ.isHermitian.eigenvectorUnitary.2
  let D1 : Matrix τ τ ℂ :=
    Matrix.diagonal (fun j => ((hQ.isHermitian.eigenvalues j + (Fintype.card σ : ℝ) * c : ℝ) : ℂ))
  let D2 : Matrix τ τ ℂ :=
    Matrix.diagonal (fun j => (Real.log (hQ.isHermitian.eigenvalues j + δ) : ℂ))
  have hQ1 : Q + (((Fintype.card σ : ℝ) * c : ℝ) : ℂ) • 1 = UQ * D1 * UQᴴ := by
    have h1 : (((Fintype.card σ : ℝ) * c : ℝ) : ℂ) • (1 : Matrix τ τ ℂ) =
        UQ * Matrix.diagonal (fun _ : τ => (((Fintype.card σ : ℝ) * c : ℝ) : ℂ)) * UQᴴ := by
      rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUQ_R]
    have hsp : Q = UQ * Matrix.diagonal (fun j => (hQ.isHermitian.eigenvalues j : ℂ)) * UQᴴ := by
      simpa [UQ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hQ.isHermitian.spectral_theorem
    conv_lhs => rw [hsp, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext r s; by_cases hrs : r = s <;> simp [D1, hrs]
  rw [hQ1]
  change Complex.re ((UQ * D1 * UQᴴ) * (UQ * D2 * UQᴴ)).trace = _
  have hmul : (UQ * D1 * UQᴴ) * (UQ * D2 * UQᴴ) = UQ * (D1 * D2) * UQᴴ := by
    calc (UQ * D1 * UQᴴ) * (UQ * D2 * UQᴴ)
        = UQ * D1 * (UQᴴ * UQ) * D2 * UQᴴ := by simp only [Matrix.mul_assoc]
      _ = UQ * D1 * D2 * UQᴴ := by rw [hUQ_L, Matrix.mul_one]
      _ = UQ * (D1 * D2) * UQᴴ := by simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUQ_L, Matrix.one_mul]
  simp [D1, D2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

private lemma relEntropy_trace_split {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P Q : Matrix σ σ ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    Complex.re (P * (posDefLog hP - posDefLog hQ) - P + Q).trace =
      Complex.re (P * posDefLog hP).trace - Complex.re (P * posDefLog hQ).trace +
        Complex.re (-P + Q).trace := by
  have h1 : P * (posDefLog hP - posDefLog hQ) - P + Q =
      (P * posDefLog hP - P * posDefLog hQ) + (-P + Q) := by rw [Matrix.mul_sub]; abel
  rw [h1, Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]

/-- Shared exact evaluation of `D(A_ε ‖ B_ε) - D(A_{1,ε} ‖ B_{1,ε})` for any tripartite state. -/
private lemma tripartite_relEntropy_diff_eval {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Nonempty α] [Nonempty β] [Nonempty γ]
    {ρ : Matrix ((α × β) × γ) ((α × β) × γ) ℂ} (hρ : ρ.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    let ρAB : Matrix (α × β) (α × β) ℂ := ptraceRight ρ
    let eAssoc : (α × β) × γ ≃ α × (β × γ) := Equiv.prodAssoc α β γ
    let ρ' : Matrix (α × (β × γ)) (α × (β × γ)) ℂ := Matrix.reindex eAssoc eAssoc ρ
    let ρBC : Matrix (β × γ) (β × γ) ℂ := ptraceLeft ρ'
    let ρB : Matrix β β ℂ := ptraceRight ρBC
    have hρAB : ρAB.PosSemidef := ptraceRight_posSemidef hρ
    have hρBC : ρBC.PosSemidef := by
      let sw := Equiv.prodComm α (β × γ)
      have hsw : ρBC = ptraceRight (Matrix.reindex sw sw ρ') := by
        ext b1 b2; simp [ρBC, ptraceLeft, ptraceRight, sw, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hsw]
      exact ptraceRight_posSemidef (posSemidef_reindex sw (posSemidef_reindex eAssoc hρ))
    have hρB : ρB.PosSemidef := ptraceRight_posSemidef hρBC
    let hA := posDef_add_eps_one hρ hε
    let hB := posDef_reindex eAssoc.symm (embedRight_posDef (α := α) (posDef_add_eps_one hρBC hε))
    relEntropy hA hB - relEntropy (ptraceRight_posDef hA) (ptraceRight_posDef hB) =
      (∑ i, (hρ.isHermitian.eigenvalues i + ε) * Real.log (hρ.isHermitian.eigenvalues i + ε)) -
      (∑ j, (hρBC.isHermitian.eigenvalues j + (Fintype.card α : ℝ) * ε) *
        Real.log (hρBC.isHermitian.eigenvalues j + ε)) -
      (∑ k, (hρAB.isHermitian.eigenvalues k + (Fintype.card γ : ℝ) * ε) *
        Real.log (hρAB.isHermitian.eigenvalues k + (Fintype.card γ : ℝ) * ε)) +
      (∑ l, (hρB.isHermitian.eigenvalues l + (Fintype.card α : ℝ) * (Fintype.card γ : ℝ) * ε) *
        Real.log (hρB.isHermitian.eigenvalues l + (Fintype.card γ : ℝ) * ε)) := by
  intro ρAB eAssoc ρ' ρBC ρB hρAB hρBC hρB hA hB
  let dC : ℝ := (Fintype.card γ : ℝ)
  let dA : ℝ := (Fintype.card α : ℝ)
  have hdC_pos : 0 < dC := Nat.cast_pos.mpr Fintype.card_pos
  let B_eps : Matrix ((α × β) × γ) ((α × β) × γ) ℂ :=
    Matrix.reindex eAssoc.symm eAssoc.symm (embedRight (ρBC + (ε : ℂ) • 1))
  have hA1_eq : ptraceRight (ρ + (ε : ℂ) • 1) = ρAB + ((dC * ε : ℝ) : ℂ) • 1 := by
    rw [ptraceRight_add, ptraceRight_smul, ptraceRight_one, smul_smul]
    congr 1; simp [dC, mul_comm]
  have hB1_eq : ptraceRight B_eps = embedRight (ρB + ((dC * ε : ℝ) : ℂ) • 1) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [ptraceRight, B_eps, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, eAssoc, Equiv.prodAssoc_apply, embedRight, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases ha : a1 = a2
    · subst ha
      simp only [↓reduceIte, ρB, ptraceRight, Matrix.of_apply]
      by_cases hb : b1 = b2
      · subst hb
        simp only [Matrix.one_apply_eq, mul_one, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, dC]
        push_cast; ring
      · simp [hb]
    · simp [ha]
  have hρB_eq : ptraceLeft ρAB = ρB := by
    ext b1 b2
    simp only [ρB, ρBC, ρAB, ptraceLeft, ptraceRight, Matrix.of_apply]
    exact Finset.sum_comm
  have htr_cancel : Complex.re (-(ρ + (ε : ℂ) • 1) + B_eps).trace =
      Complex.re (-(ptraceRight (ρ + (ε : ℂ) • 1)) + ptraceRight B_eps).trace := by
    simp only [Matrix.trace_add, Matrix.trace_neg, ptraceRight_trace]
  have hT1 := posDefLog_add_eps_trace hρ hε
  have hT2 : Complex.re ((ρ + (ε : ℂ) • 1) * posDefLog hB).trace =
      ∑ j, (hρBC.isHermitian.eigenvalues j + dA * ε) * Real.log (hρBC.isHermitian.eigenvalues j + ε) := by
    have hlogB : posDefLog hB =
        Matrix.reindex eAssoc.symm eAssoc.symm
          (posDefLog (embedRight_posDef (α := α) (posDef_add_eps_one hρBC hε))) :=
      posDefLog_reindex eAssoc.symm _
    have hA_re : ρ + (ε : ℂ) • 1 = Matrix.reindex eAssoc.symm eAssoc.symm (ρ' + (ε : ℂ) • 1) := by
      ext i j; by_cases hij : i = j <;> simp [ρ', hij]
    have htr_re : ((ρ + (ε : ℂ) • 1) * posDefLog hB).trace =
        ((ρ' + (ε : ℂ) • 1) * posDefLog (embedRight_posDef (α := α) (posDef_add_eps_one hρBC hε))).trace := by
      rw [hlogB, hA_re]
      have hmul : Matrix.reindex eAssoc.symm eAssoc.symm (ρ' + (ε : ℂ) • 1) *
          Matrix.reindex eAssoc.symm eAssoc.symm
            (posDefLog (embedRight_posDef (α := α) (posDef_add_eps_one hρBC hε))) =
          Matrix.reindex eAssoc.symm eAssoc.symm
            ((ρ' + (ε : ℂ) • 1) * posDefLog (embedRight_posDef (α := α) (posDef_add_eps_one hρBC hε))) := by
        simp [Matrix.reindex_apply]
      rw [hmul, trace_reindex_eq]
    rw [htr_re]
    exact trace_add_smul_mul_posDefLog_embedRight ρ' ρBC hρBC rfl ε ε hε
  have hT3 : Complex.re ((ptraceRight (ρ + (ε : ℂ) • 1)) * posDefLog (ptraceRight_posDef hA)).trace =
      ∑ k, (hρAB.isHermitian.eigenvalues k + dC * ε) * Real.log (hρAB.isHermitian.eigenvalues k + dC * ε) := by
    have hdCε : 0 < dC * ε := mul_pos hdC_pos hε
    have heq := posDefLog_add_eps_trace hρAB hdCε
    have hlog_eq : posDefLog (ptraceRight_posDef hA) = posDefLog (posDef_add_eps_one hρAB hdCε) :=
      posDefLog_congr _ _ hA1_eq
    rw [hlog_eq, hA1_eq]
    exact heq
  have hT4 : Complex.re ((ptraceRight (ρ + (ε : ℂ) • 1)) * posDefLog (ptraceRight_posDef hB)).trace =
      ∑ l, (hρB.isHermitian.eigenvalues l + dA * dC * ε) * Real.log (hρB.isHermitian.eigenvalues l + dC * ε) := by
    have hdCε : 0 < dC * ε := mul_pos hdC_pos hε
    have heq := trace_add_smul_mul_posDefLog_embedRight ρAB ρB hρB hρB_eq (dC * ε) (dC * ε) hdCε
    have hlog_eq : posDefLog (ptraceRight_posDef hB) =
        posDefLog (embedRight_posDef (α := α) (posDef_add_eps_one hρB hdCε)) :=
      posDefLog_congr _ _ hB1_eq
    rw [hlog_eq, hA1_eq]
    simpa [dA, mul_assoc] using heq
  unfold relEntropy
  rw [relEntropy_trace_split hA hB,
      relEntropy_trace_split (ptraceRight_posDef hA) (ptraceRight_posDef hB),
      hT1, hT2, hT3, hT4, htr_cancel]
  ring

/-- **Tripartite Strong Subadditivity (`vnEntropy_ssa`)**:
For any density matrix `ρ` on `(α × β) × γ` (`Nonempty α, β, γ`),
`S(ρ_ABC) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC)`. -/
theorem vnEntropy_ssa {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Nonempty α] [Nonempty β] [Nonempty γ]
    {ρ : Matrix ((α × β) × γ) ((α × β) × γ) ℂ} (hρ : IsDensityMatrix ρ) :
    let ρAB : Matrix (α × β) (α × β) ℂ := ptraceRight ρ
    let eAssoc : (α × β) × γ ≃ α × (β × γ) := Equiv.prodAssoc α β γ
    let ρBC : Matrix (β × γ) (β × γ) ℂ := ptraceLeft (Matrix.reindex eAssoc eAssoc ρ)
    let ρB : Matrix β β ℂ := ptraceRight ρBC
    vnEntropy ρ + vnEntropy ρB ≤ vnEntropy ρAB + vnEntropy ρBC := by
  intro ρAB eAssoc ρBC ρB
  let ρ' : Matrix (α × (β × γ)) (α × (β × γ)) ℂ := Matrix.reindex eAssoc eAssoc ρ
  have hρAB_psd : ρAB.PosSemidef := ptraceRight_posSemidef hρ.1
  have hρBC_psd : ρBC.PosSemidef := by
    let sw := Equiv.prodComm α (β × γ)
    have hsw : ρBC = ptraceRight (Matrix.reindex sw sw ρ') := by
      ext b1 b2; simp [ρBC, ρ', ptraceLeft, ptraceRight, sw, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hsw]
    exact ptraceRight_posSemidef (posSemidef_reindex sw (posSemidef_reindex eAssoc hρ.1))
  have hρB_psd : ρB.PosSemidef := ptraceRight_posSemidef hρBC_psd
  let dC : ℝ := (Fintype.card γ : ℝ)
  let dA : ℝ := (Fintype.card α : ℝ)
  have hdC_pos : 0 < dC := Nat.cast_pos.mpr Fintype.card_pos
  let fEps : ℝ → ℝ := fun ε =>
    (∑ i, (hρ.1.isHermitian.eigenvalues i + ε) * Real.log (hρ.1.isHermitian.eigenvalues i + ε)) -
    (∑ j, (hρBC_psd.isHermitian.eigenvalues j + dA * ε) * Real.log (hρBC_psd.isHermitian.eigenvalues j + ε)) -
    (∑ k, (hρAB_psd.isHermitian.eigenvalues k + dC * ε) * Real.log (hρAB_psd.isHermitian.eigenvalues k + dC * ε)) +
    (∑ l, (hρB_psd.isHermitian.eigenvalues l + dA * dC * ε) * Real.log (hρB_psd.isHermitian.eigenvalues l + dC * ε))
  have hf_nn : ∀ ε : ℝ, 0 < ε → 0 ≤ fEps ε := by
    intro ε hε
    have hev := tripartite_relEntropy_diff_eval hρ.1 hε
    dsimp only at hev
    dsimp only [fEps, dA, dC]
    rw [← hev]
    exact sub_nonneg.mpr (relEntropy_ptraceRight_le _ _)
  have hlim : Tendsto fEps (𝓝[>] 0)
      (𝓝 (vnEntropy ρAB + vnEntropy ρBC - vnEntropy ρ - vnEntropy ρB)) := by
    have hL1 : Tendsto (fun ε : ℝ => ∑ i, (hρ.1.isHermitian.eigenvalues i + ε) *
        Real.log (hρ.1.isHermitian.eigenvalues i + ε)) (𝓝[>] 0) (𝓝 (-vnEntropy ρ)) := by
      rw [vnEntropy_eq hρ.1.isHermitian, ← Finset.sum_neg_distrib]
      exact tendsto_finset_sum_aux Finset.univ _ _ fun i _ => tendsto_mul_log_add_right _ (hρ.1.eigenvalues_nonneg i)
    have hL2 : Tendsto (fun ε : ℝ => ∑ j, (hρBC_psd.isHermitian.eigenvalues j + dA * ε) *
        Real.log (hρBC_psd.isHermitian.eigenvalues j + ε)) (𝓝[>] 0) (𝓝 (-vnEntropy ρBC)) := by
      rw [vnEntropy_eq hρBC_psd.isHermitian, ← Finset.sum_neg_distrib]
      refine tendsto_finset_sum_aux Finset.univ _ _ fun j _ => ?_
      have h1 := tendsto_const_mul_log_add_right _ (hρBC_psd.eigenvalues_nonneg j)
      have h2 := (tendsto_eps_mul_log_add_right _ (hρBC_psd.eigenvalues_nonneg j)).const_mul dA
      have hadd := h1.add h2
      simp only [mul_zero, add_zero] at hadd
      refine hadd.congr fun ε => by ring
    have hscale : Tendsto (fun ε : ℝ => dC * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa [mul_zero] using hid.const_mul dC
      · filter_upwards [self_mem_nhdsWithin] with ε hε using mul_pos hdC_pos hε
    have hL3 : Tendsto (fun ε : ℝ => ∑ k, (hρAB_psd.isHermitian.eigenvalues k + dC * ε) *
        Real.log (hρAB_psd.isHermitian.eigenvalues k + dC * ε)) (𝓝[>] 0) (𝓝 (-vnEntropy ρAB)) := by
      rw [vnEntropy_eq hρAB_psd.isHermitian, ← Finset.sum_neg_distrib]
      exact tendsto_finset_sum_aux Finset.univ _ _ fun k _ =>
        (tendsto_mul_log_add_right _ (hρAB_psd.eigenvalues_nonneg k)).comp hscale
    have hL4 : Tendsto (fun ε : ℝ => ∑ l, (hρB_psd.isHermitian.eigenvalues l + dA * dC * ε) *
        Real.log (hρB_psd.isHermitian.eigenvalues l + dC * ε)) (𝓝[>] 0) (𝓝 (-vnEntropy ρB)) := by
      rw [vnEntropy_eq hρB_psd.isHermitian, ← Finset.sum_neg_distrib]
      refine tendsto_finset_sum_aux Finset.univ _ _ fun l _ => ?_
      have h1 := (tendsto_const_mul_log_add_right _ (hρB_psd.eigenvalues_nonneg l)).comp hscale
      have h2 := ((tendsto_eps_mul_log_add_right _ (hρB_psd.eigenvalues_nonneg l)).comp hscale).const_mul dA
      have hadd := h1.add h2
      simp only [mul_zero, add_zero] at hadd
      refine hadd.congr fun ε => by dsimp only [Function.comp_apply]; ring
    have hcomb := ((hL1.sub hL2).sub hL3).add hL4
    have htarget : -vnEntropy ρ - -vnEntropy ρBC - -vnEntropy ρAB + -vnEntropy ρB =
        vnEntropy ρAB + vnEntropy ρBC - vnEntropy ρ - vnEntropy ρB := by ring
    rwa [htarget] at hcomb
  have hge0 : 0 ≤ vnEntropy ρAB + vnEntropy ρBC - vnEntropy ρ - vnEntropy ρB := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using hf_nn ε hε
  linarith

/-- Helper: Rayleigh quotient bound `Re (vᴴ ρ v) ≤ ∑ k, normSq (v k)` for any density matrix `ρ`. -/
private lemma density_rayleigh_le {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) (v : α → ℂ) :
    Complex.re (star v ⬝ᵥ (ρ *ᵥ v)) ≤ ∑ k : α, Complex.normSq (v k) := by
  let U : Matrix α α ℂ := hρ.1.isHermitian.eigenvectorUnitary
  let w : α → ℂ := Uᴴ *ᵥ v
  have hsp : ρ = U * Matrix.diagonal (fun k => (hρ.1.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hρ.1.isHermitian.spectral_theorem
  have hconj : star w = star v ᵥ* U := by
    ext k
    simp [w, Matrix.vecMul, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, star_sum, mul_comm]
  have hval : Complex.re (star v ⬝ᵥ (ρ *ᵥ v)) =
      ∑ k : α, hρ.1.isHermitian.eigenvalues k * Complex.normSq (w k) := by
    have h1 : star v ⬝ᵥ (ρ *ᵥ v) =
        star w ⬝ᵥ (Matrix.diagonal (fun k => (hρ.1.isHermitian.eigenvalues k : ℂ)) *ᵥ w) := by
      conv_lhs => rw [hsp]
      simp only [w, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, hconj, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : star (w k) * ((hρ.1.isHermitian.eigenvalues k : ℂ) * w k) =
        ((hρ.1.isHermitian.eigenvalues k * Complex.normSq (w k) : ℝ) : ℂ) := by
      rw [Complex.star_def]
      have hnm : w k * starRingEnd ℂ (w k) = (Complex.normSq (w k) : ℂ) := Complex.mul_conj _
      calc starRingEnd ℂ (w k) * ((hρ.1.isHermitian.eigenvalues k : ℂ) * w k)
          = (hρ.1.isHermitian.eigenvalues k : ℂ) * (w k * starRingEnd ℂ (w k)) := by ring
        _ = _ := by rw [hnm]; push_cast; ring
    rw [hc, Complex.ofReal_re]
  have hnorm : ∑ k : α, Complex.normSq (w k) = ∑ k : α, Complex.normSq (v k) := by
    have h1 : star w ⬝ᵥ w = star v ⬝ᵥ v := by
      have hU_R : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ.1.isHermitian.eigenvectorUnitary.2
      rw [hconj, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_R, Matrix.vecMul_one]
    have hre := congrArg Complex.re h1
    have hsum : ∀ u : α → ℂ, Complex.re (star u ⬝ᵥ u) = ∑ k : α, Complex.normSq (u k) := fun u => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hsum, hsum] at hre
    exact hre
  rw [hval, ← hnorm]
  calc ∑ k : α, hρ.1.isHermitian.eigenvalues k * Complex.normSq (w k)
      ≤ ∑ k : α, 1 * Complex.normSq (w k) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (eigenvalues_le_one hρ k) (Complex.normSq_nonneg _)
    _ = ∑ k : α, Complex.normSq (w k) := by simp

/-- **Flat-Conditioning SSA Equality (`ssa_eq_of_flat_middle`)**:
If `ρ` is a tripartite density matrix on `(α × β) × γ` with maximally mixed middle marginal
`ρ_B = (1 / |β|) • 1` and `S(ρ_ABC) + S(ρ_B) = S(ρ_AB) + S(ρ_BC)`, then
`ρ = |β| • (embedLeft ρ_AB * reindex (I_α ⊗ ρ_BC))` and the two lifted marginals commute. -/
theorem ssa_eq_of_flat_middle {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Nonempty α] [Nonempty β] [Nonempty γ]
    {ρ : Matrix ((α × β) × γ) ((α × β) × γ) ℂ} (hρ : IsDensityMatrix ρ)
    (hflat : ptraceRight (ptraceLeft (Matrix.reindex (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ) ρ)) =
      (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix β β ℂ))
    (heq :
      let ρAB := ptraceRight ρ
      let ρBC := ptraceLeft (Matrix.reindex (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ) ρ)
      vnEntropy ρ + vnEntropy (ptraceRight ρBC) = vnEntropy ρAB + vnEntropy ρBC) :
    let ρAB := ptraceRight ρ
    let eAssoc := Equiv.prodAssoc α β γ
    let ρBC := ptraceLeft (Matrix.reindex eAssoc eAssoc ρ)
    let M_AB : Matrix ((α × β) × γ) ((α × β) × γ) ℂ := embedLeft ρAB
    let M_BC : Matrix ((α × β) × γ) ((α × β) × γ) ℂ := Matrix.reindex eAssoc.symm eAssoc.symm (embedRight ρBC)
    ρ = (Fintype.card β : ℂ) • (M_AB * M_BC) ∧ M_AB * M_BC = M_BC * M_AB := by
  intro ρAB eAssoc ρBC M_AB M_BC
  set q : ℝ := (Fintype.card β : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let dC : ℝ := (Fintype.card γ : ℝ)
  let dA : ℝ := (Fintype.card α : ℝ)
  have hdC_pos : 0 < dC := Nat.cast_pos.mpr Fintype.card_pos
  let ρ' : Matrix (α × (β × γ)) (α × (β × γ)) ℂ := Matrix.reindex eAssoc eAssoc ρ
  have hρAB_psd : ρAB.PosSemidef := ptraceRight_posSemidef hρ.1
  have hρBC_psd : ρBC.PosSemidef := by
    let sw := Equiv.prodComm α (β × γ)
    have hsw : ρBC = ptraceRight (Matrix.reindex sw sw ρ') := by
      ext b1 b2; simp [ρBC, ρ', ptraceLeft, ptraceRight, sw, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hsw]
    exact ptraceRight_posSemidef (posSemidef_reindex sw (posSemidef_reindex eAssoc hρ.1))
  have hρBC_dm : IsDensityMatrix ρBC := by
    refine ⟨hρBC_psd, ?_⟩
    have htr : ρBC.trace = ρ'.trace := by
      simp only [ρBC, ρ', ptraceLeft, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
        Fintype.sum_prod_type]
      calc ∑ b : β, ∑ c : γ, ∑ a : α, (Matrix.reindex eAssoc eAssoc ρ) (a, b, c) (a, b, c)
          = ∑ b : β, ∑ a : α, ∑ c : γ, (Matrix.reindex eAssoc eAssoc ρ) (a, b, c) (a, b, c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : α, ∑ b : β, ∑ c : γ, (Matrix.reindex eAssoc eAssoc ρ) (a, b, c) (a, b, c) :=
            Finset.sum_comm
    rw [htr, trace_reindex_eq, hρ.2]
  have hρB_psd : (ptraceRight ρBC).PosSemidef := ptraceRight_posSemidef hρBC_psd
  let U1 : Matrix (α × β) (α × β) ℂ := hρAB_psd.isHermitian.eigenvectorUnitary
  have hU1_L : U1ᴴ * U1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hρAB_psd.isHermitian.eigenvectorUnitary.2
  have hU1_R : U1 * U1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρAB_psd.isHermitian.eigenvectorUnitary.2
  let inv1 : ℝ → ℝ → Matrix (α × β) (α × β) ℂ := fun ε t =>
    U1 * Matrix.diagonal (fun k =>
      (((hρAB_psd.isHermitian.eigenvalues k - q⁻¹) /
        ((1 - t) * (q⁻¹ + dC * ε) + t * (hρAB_psd.isHermitian.eigenvalues k + dC * ε)) : ℝ) : ℂ)) * U1ᴴ
  let W_fn : ℝ → ℝ → Matrix ((α × β) × γ) ((α × β) × γ) ℂ := fun ε t =>
    (ρ - M_BC) - mtOp (ρ + (ε : ℂ) • 1) (M_BC + (ε : ℂ) • 1) t (embedLeft (inv1 ε t))
  have hB_eps_eq : ∀ ε : ℝ,
      Matrix.reindex eAssoc.symm eAssoc.symm (embedRight (α := α) (ρBC + (ε : ℂ) • 1)) =
        M_BC + (ε : ℂ) • 1 := by
    intro ε
    ext ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hc : c1 = c2 <;>
      simp [M_BC, embedRight, eAssoc, Matrix.one_apply, ha, hb, hc]
  have hW_match : ∀ (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      let hA := posDef_add_eps_one hρ.1 hε
      let hB := posDef_reindex eAssoc.symm (embedRight_posDef (α := α) (posDef_add_eps_one hρBC_psd hε))
      W_fn ε t = (ρ + (ε : ℂ) • 1 - Matrix.reindex eAssoc.symm eAssoc.symm (embedRight (ρBC + (ε : ℂ) • 1))) -
        mtOp (ρ + (ε : ℂ) • 1) (Matrix.reindex eAssoc.symm eAssoc.symm (embedRight (ρBC + (ε : ℂ) • 1))) t
          (embedLeft (invMt (ptraceRight_posDef hA) (ptraceRight_posDef hB) t
            (ptraceRight (ρ + (ε : ℂ) • 1) -
              ptraceRight (Matrix.reindex eAssoc.symm eAssoc.symm (embedRight (ρBC + (ε : ℂ) • 1)))))) := by
    intro ε hε t ht hA hB
    let B_eps := Matrix.reindex eAssoc.symm eAssoc.symm (embedRight (α := α) (ρBC + (ε : ℂ) • 1))
    have hA1_eq : ptraceRight (ρ + (ε : ℂ) • 1) = ρAB + ((dC * ε : ℝ) : ℂ) • 1 := by
      rw [ptraceRight_add, ptraceRight_smul, ptraceRight_one, smul_smul]; congr 1; simp [dC, mul_comm]
    have hB1_eq : ptraceRight B_eps = (((q⁻¹ + dC * ε : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [ptraceRight, B_eps, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, eAssoc, Equiv.prodAssoc_apply, embedRight, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      by_cases ha : a1 = a2
      · subst ha
        simp only [↓reduceIte, Finset.sum_add_distrib]
        have hsum_bc : ∑ c : γ, ρBC (b1, c) (b2, c) =
            ((((q⁻¹ : ℝ) : ℂ) • (1 : Matrix β β ℂ)) b1 b2) := by
          have h1 := congrFun (congrFun hflat b1) b2
          dsimp only [ptraceRight, Matrix.of_apply] at h1
          exact h1
        rw [hsum_bc]
        by_cases hb : b1 = b2
        · subst hb
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dC]
          push_cast; ring
        · simp [hb]
      · simp [ha]
    have hΔ_eq : ρ + (ε : ℂ) • 1 - B_eps = ρ - M_BC := by dsimp only [B_eps]; rw [hB_eps_eq ε]; abel
    have hΔ1_eq : ptraceRight (ρ + (ε : ℂ) • 1) - ptraceRight B_eps = ρAB - ((q⁻¹ : ℝ) : ℂ) • 1 := by
      rw [hA1_eq, hB1_eq]
      ext p1 p2
      by_cases hp : p1 = p2 <;> simp [hp]
    have hsolve : mtOp (ptraceRight (ρ + (ε : ℂ) • 1)) (ptraceRight B_eps) t (inv1 ε t) =
        ptraceRight (ρ + (ε : ℂ) • 1) - ptraceRight B_eps := by
      rw [hA1_eq, hB1_eq]
      have hsub1 : (ρAB + ((dC * ε : ℝ) : ℂ) • 1) - (((q⁻¹ + dC * ε : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ)) =
          ρAB - ((q⁻¹ : ℝ) : ℂ) • 1 := by
        ext p1 p2; by_cases hp : p1 = p2 <;> simp [hp]
      rw [hsub1]
      have hspAB : ρAB = U1 * Matrix.diagonal (fun k => (hρAB_psd.isHermitian.eigenvalues k : ℂ)) * U1ᴴ := by
        simpa [U1, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hρAB_psd.isHermitian.spectral_theorem
      have hdiagAB : ρAB + ((dC * ε : ℝ) : ℂ) • 1 =
          U1 * Matrix.diagonal (fun k => ((hρAB_psd.isHermitian.eigenvalues k + dC * ε : ℝ) : ℂ)) * U1ᴴ := by
        have h1 : ((dC * ε : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) =
            U1 * Matrix.diagonal (fun _ => ((dC * ε : ℝ) : ℂ)) * U1ᴴ := by
          rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1_R]
        conv_lhs => rw [hspAB, h1]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext r s; by_cases hrs : r = s <;> simp [hrs]
      have hdiagΔ1 : ρAB - ((q⁻¹ : ℝ) : ℂ) • 1 =
          U1 * Matrix.diagonal (fun k => ((hρAB_psd.isHermitian.eigenvalues k - q⁻¹ : ℝ) : ℂ)) * U1ᴴ := by
        have h1 : ((q⁻¹ : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) =
            U1 * Matrix.diagonal (fun _ => ((q⁻¹ : ℝ) : ℂ)) * U1ᴴ := by
          rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1_R]
        conv_lhs => rw [hspAB, h1]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext r s; by_cases hrs : r = s <;> simp [hrs]
      unfold mtOp inv1
      rw [hdiagAB, hdiagΔ1]
      let D_inv : Matrix (α × β) (α × β) ℂ := Matrix.diagonal (fun k =>
        (((hρAB_psd.isHermitian.eigenvalues k - q⁻¹) /
          ((1 - t) * (q⁻¹ + dC * ε) + t * (hρAB_psd.isHermitian.eigenvalues k + dC * ε)) : ℝ) : ℂ))
      let D_a : Matrix (α × β) (α × β) ℂ :=
        Matrix.diagonal (fun k => ((hρAB_psd.isHermitian.eigenvalues k + dC * ε : ℝ) : ℂ))
      change ((1 - t : ℝ) : ℂ) • ((U1 * D_inv * U1ᴴ) * (((q⁻¹ + dC * ε : ℝ) : ℂ) • 1)) +
          ((t : ℝ) : ℂ) • ((U1 * D_a * U1ᴴ) * (U1 * D_inv * U1ᴴ)) = _
      have hterm1 : (U1 * D_inv * U1ᴴ) * (((q⁻¹ + dC * ε : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ)) =
          U1 * (((q⁻¹ + dC * ε : ℝ) : ℂ) • D_inv) * U1ᴴ := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      have hterm2 : (U1 * D_a * U1ᴴ) * (U1 * D_inv * U1ᴴ) = U1 * (D_a * D_inv) * U1ᴴ := by
        calc (U1 * D_a * U1ᴴ) * (U1 * D_inv * U1ᴴ)
            = U1 * D_a * (U1ᴴ * U1) * D_inv * U1ᴴ := by simp only [Matrix.mul_assoc]
          _ = U1 * D_a * D_inv * U1ᴴ := by rw [hU1_L, Matrix.mul_one]
          _ = U1 * (D_a * D_inv) * U1ᴴ := by simp only [Matrix.mul_assoc]
      rw [hterm1, hterm2, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
          ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext r s
      by_cases hrs : r = s
      · subst hrs
        simp only [D_inv, D_a, Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.diagonal_apply_eq]
        have hden_pos : 0 < (1 - t) * (q⁻¹ + dC * ε) + t * (hρAB_psd.isHermitian.eigenvalues r + dC * ε) := by
          have h1 : 0 ≤ t := ht.1
          have h2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have hev := hρAB_psd.eigenvalues_nonneg r
          have hqinv : 0 < q⁻¹ + dC * ε := by positivity
          have haeps : 0 < hρAB_psd.isHermitian.eigenvalues r + dC * ε := by positivity
          rcases eq_or_lt_of_le h1 with rfl | ht_pos
          · simp [hqinv]
          · nlinarith
        have hreal : (1 - t) * ((q⁻¹ + dC * ε) * ((hρAB_psd.isHermitian.eigenvalues r - q⁻¹) /
              ((1 - t) * (q⁻¹ + dC * ε) + t * (hρAB_psd.isHermitian.eigenvalues r + dC * ε)))) +
            t * ((hρAB_psd.isHermitian.eigenvalues r + dC * ε) * ((hρAB_psd.isHermitian.eigenvalues r - q⁻¹) /
              ((1 - t) * (q⁻¹ + dC * ε) + t * (hρAB_psd.isHermitian.eigenvalues r + dC * ε)))) =
            hρAB_psd.isHermitian.eigenvalues r - q⁻¹ := by
          calc (1 - t) * ((q⁻¹ + dC * ε) * ((hρAB_psd.isHermitian.eigenvalues r - q⁻¹) /
                  ((1 - t) * (q⁻¹ + dC * ε) + t * (hρAB_psd.isHermitian.eigenvalues r + dC * ε)))) +
                t * ((hρAB_psd.isHermitian.eigenvalues r + dC * ε) * ((hρAB_psd.isHermitian.eigenvalues r - q⁻¹) /
                  ((1 - t) * (q⁻¹ + dC * ε) + t * (hρAB_psd.isHermitian.eigenvalues r + dC * ε))))
              = ((1 - t) * (q⁻¹ + dC * ε) + t * (hρAB_psd.isHermitian.eigenvalues r + dC * ε)) *
                  ((hρAB_psd.isHermitian.eigenvalues r - q⁻¹) /
                    ((1 - t) * (q⁻¹ + dC * ε) + t * (hρAB_psd.isHermitian.eigenvalues r + dC * ε))) := by ring
            _ = hρAB_psd.isHermitian.eigenvalues r - q⁻¹ := mul_div_cancel₀ _ hden_pos.ne'
        exact_mod_cast hreal
      · simp [D_inv, D_a, Matrix.diagonal_mul_diagonal, hrs]
    have hinv_eq : inv1 ε t = invMt (ptraceRight_posDef hA) (ptraceRight_posDef hB) t
        (ptraceRight (ρ + (ε : ℂ) • 1) - ptraceRight B_eps) := by
      rw [← hsolve, invMt_mtOp _ _ ht]
    dsimp only [W_fn]
    rw [← hB_eps_eq ε, ← hΔ_eq, hinv_eq]
  -- Continuity of `(ε, t) ↦ hsNormSq (W_fn ε t)` on `[0, 1] × [0, 1/2]`.
  have hcont2 : ContinuousOn (fun p : ℝ × ℝ => hsNormSq (W_fn p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2 : ℝ)) := by
    have hinv_c : ∀ p1 p2, ContinuousOn (fun p : ℝ × ℝ => inv1 p.1 p.2 p1 p2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2 : ℝ)) := by
      intro p1 p2
      have hsimp : ∀ p : ℝ × ℝ, inv1 p.1 p.2 p1 p2 =
          ∑ k : α × β, U1 p1 k *
            ((((hρAB_psd.isHermitian.eigenvalues k - q⁻¹) /
              ((1 - p.2) * (q⁻¹ + dC * p.1) + p.2 * (hρAB_psd.isHermitian.eigenvalues k + dC * p.1)) : ℝ) : ℂ)) *
            U1ᴴ k p2 := fun p => by
        dsimp only [inv1]; rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]
      simp_rw [hsimp]
      refine continuousOn_finset_sum_complex Finset.univ _ fun k _ => ContinuousOn.mul ?_ continuousOn_const
      refine continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _))
      refine continuousOn_const.div ?_ fun p hp => ?_
      · exact ((continuousOn_const.sub continuousOn_snd).mul
            (continuousOn_const.add (continuousOn_const.mul continuousOn_fst))).add
          (continuousOn_snd.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_fst)))
      · have hev := hρAB_psd.eigenvalues_nonneg k
        have hp1 : 0 ≤ p.1 := hp.1.1
        have hp2_0 : 0 ≤ p.2 := hp.2.1
        have hp2_1 : 1 / 2 ≤ 1 - p.2 := by linarith [hp.2.2]
        have hqinv : 0 < q⁻¹ := inv_pos.mpr hq_pos
        have hdce : 0 ≤ dC * p.1 := mul_nonneg hdC_pos.le hp1
        nlinarith
    have hW_c : ∀ r c, ContinuousOn (fun p : ℝ × ℝ => W_fn p.1 p.2 r c)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2 : ℝ)) := by
      intro r c
      dsimp only [W_fn, mtOp]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        embedLeft, Matrix.of_apply]
      refine continuousOn_const.sub (ContinuousOn.add ?_ ?_)
      · refine (Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.sub continuousOn_snd) (Set.mapsTo_univ _ _)).mul ?_
        refine continuousOn_finset_sum_complex Finset.univ _ fun k _ => ContinuousOn.mul ?_ ?_
        · by_cases hk : r.2 = k.2
          · simp only [hk, ↓reduceIte]; exact hinv_c r.1 k.1
          · simp only [hk, ↓reduceIte]; exact continuousOn_const
        · exact continuousOn_const.add
            ((Complex.continuous_ofReal.continuousOn.comp continuousOn_fst (Set.mapsTo_univ _ _)).mul continuousOn_const)
      · refine (Complex.continuous_ofReal.continuousOn.comp continuousOn_snd (Set.mapsTo_univ _ _)).mul ?_
        refine continuousOn_finset_sum_complex Finset.univ _ fun k _ => ContinuousOn.mul ?_ ?_
        · exact continuousOn_const.add
            ((Complex.continuous_ofReal.continuousOn.comp continuousOn_fst (Set.mapsTo_univ _ _)).mul continuousOn_const)
        · by_cases hk : k.2 = c.2
          · simp only [hk, ↓reduceIte]; exact hinv_c k.1 c.1
          · simp only [hk, ↓reduceIte]; exact continuousOn_const
    simp_rw [hsNormSq_eq_sum]
    exact continuousOn_finset_sum_aux Finset.univ _ fun r _ =>
      continuousOn_finset_sum_aux Finset.univ _ fun c _ =>
        Complex.continuous_normSq.continuousOn.comp (hW_c r c) (Set.mapsTo_univ _ _)
  have hW_slice_cont : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun t : ℝ => hsNormSq (W_fn ε t)) (Set.Icc 0 (1 / 2)) :=
    fun _ hε => continuousOn_slice hcont2 hε
  -- For `0 < ε ≤ 1`, `(1/4) * ∫_0^(1/2) hsNormSq (W_fn ε t) ≤ diff(ε)`.
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), hsNormSq (W_fn ε t)) ≤
        (∑ i, (hρ.1.isHermitian.eigenvalues i + ε) * Real.log (hρ.1.isHermitian.eigenvalues i + ε)) -
        (∑ j, (hρBC_psd.isHermitian.eigenvalues j + dA * ε) * Real.log (hρBC_psd.isHermitian.eigenvalues j + ε)) -
        (∑ k, (hρAB_psd.isHermitian.eigenvalues k + dC * ε) * Real.log (hρAB_psd.isHermitian.eigenvalues k + dC * ε)) +
        (∑ l, (hρB_psd.isHermitian.eigenvalues l + dA * dC * ε) * Real.log (hρB_psd.isHermitian.eigenvalues l + dC * ε)) := by
    intro ε hε hε1
    have heval := tripartite_relEntropy_diff_eval hρ.1 hε
    dsimp only at heval
    rw [← heval]
    let hA := posDef_add_eps_one hρ.1 hε
    let hB := posDef_reindex eAssoc.symm (embedRight_posDef (α := α) (posDef_add_eps_one hρBC_psd hε))
    let B_eps := Matrix.reindex eAssoc.symm eAssoc.symm (embedRight (α := α) (ρBC + (ε : ℂ) • 1))
    rw [relEntropy_sub_ptraceRight_eq_integral hA hB]
    have hAle : ∀ i, hA.isHermitian.eigenvalues i ≤ 2 := by
      intro i
      let v : ((α × β) × γ) → ℂ := ⇑(hA.isHermitian.eigenvectorBasis i)
      have hvv : star v ⬝ᵥ v = 1 := by
        have hU := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
        simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, v] using congrFun (congrFun hU i) i
      have hv_norm : ∑ p, Complex.normSq (v p) = 1 := by
        have hre := congrArg Complex.re hvv
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun p _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hray : (hA.isHermitian.eigenvalues i : ℂ) = star v ⬝ᵥ ((ρ + (ε : ℂ) • 1) *ᵥ v) := by
        have hv := hA.isHermitian.mulVec_eigenvectorBasis i
        rw [show (ρ + (ε : ℂ) • 1) *ᵥ v = (hA.isHermitian.eigenvalues i : ℂ) • v by
          simpa [RCLike.real_smul_eq_coe_smul] using hv, dotProduct_smul, smul_eq_mul, hvv, mul_one]
      have hre := congrArg Complex.re hray
      simp only [Complex.ofReal_re, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re, hvv, mul_one] at hre
      have hρ_le := density_rayleigh_le hρ v
      linarith
    have hBle : ∀ j, hB.isHermitian.eigenvalues j ≤ 2 := by
      intro j
      let v : ((α × β) × γ) → ℂ := ⇑(hB.isHermitian.eigenvectorBasis j)
      have hvv : star v ⬝ᵥ v = 1 := by
        have hU := Matrix.mem_unitaryGroup_iff'.mp hB.isHermitian.eigenvectorUnitary.2
        simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, v] using congrFun (congrFun hU j) j
      have hray : (hB.isHermitian.eigenvalues j : ℂ) = star v ⬝ᵥ (B_eps *ᵥ v) := by
        have hv := hB.isHermitian.mulVec_eigenvectorBasis j
        rw [show B_eps *ᵥ v = (hB.isHermitian.eigenvalues j : ℂ) • v by
          simpa [B_eps, v, RCLike.real_smul_eq_coe_smul] using hv, dotProduct_smul, smul_eq_mul, hvv, mul_one]
      have hB_ray : star v ⬝ᵥ (B_eps *ᵥ v) =
          ∑ a : α, star (fun bc => v (eAssoc.symm (a, bc))) ⬝ᵥ
            ((ρBC + (ε : ℂ) • 1) *ᵥ (fun bc => v (eAssoc.symm (a, bc)))) := by
        simp only [dotProduct, Matrix.mulVec, B_eps, Matrix.reindex_apply, Matrix.submatrix_apply,
          embedRight, Matrix.of_apply, Pi.star_apply]
        rw [← Equiv.sum_comp eAssoc.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun bc1 _ => ?_
        congr 1
        rw [← Equiv.sum_comp eAssoc.symm, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; simp [Ne.symm ha']
        · intro hm; exact absurd (Finset.mem_univ a) hm
      have htot : ∑ a : α, ∑ bc : β × γ, Complex.normSq (v (eAssoc.symm (a, bc))) = 1 := by
        have h1 : ∑ a : α, ∑ bc : β × γ, Complex.normSq (v (eAssoc.symm (a, bc))) =
            ∑ p : (α × β) × γ, Complex.normSq (v p) := by
          rw [sum_prod_curried]
          simp only [Prod.mk.eta]
          exact Equiv.sum_comp eAssoc.symm (fun p => Complex.normSq (v p))
        rw [h1]
        have hre := congrArg Complex.re hvv
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun p _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hre := congrArg Complex.re hray
      rw [Complex.ofReal_re, hB_ray, Complex.re_sum] at hre
      have hle : hB.isHermitian.eigenvalues j ≤
          (1 + ε) * ∑ a : α, ∑ bc : β × γ, Complex.normSq (v (eAssoc.symm (a, bc))) := by
        rw [hre, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        let va : β × γ → ℂ := fun bc => v (eAssoc.symm (a, bc))
        have h1 := density_rayleigh_le hρBC_dm va
        have h2 : Complex.re (star va ⬝ᵥ (((ε : ℂ) • (1 : Matrix (β × γ) (β × γ) ℂ)) *ᵥ va)) =
            ε * ∑ bc : β × γ, Complex.normSq (va bc) := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          have hs : star va ⬝ᵥ va = ((∑ bc : β × γ, Complex.normSq (va bc) : ℝ) : ℂ) := by
            simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun bc _ => by
              rw [Complex.star_def, mul_comm, Complex.mul_conj]
          rw [hs]; norm_cast
        rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, h2]
        dsimp only [va] at h1 h2
        linarith
      rw [htot, mul_one] at hle
      linarith
    let fInt : ℝ → ℝ := fun t =>
      (1 - t) * hsInner ((ρ + (ε : ℂ) • 1 - B_eps) - mtOp (ρ + (ε : ℂ) • 1) B_eps t
        (embedLeft (invMt (ptraceRight_posDef hA) (ptraceRight_posDef hB) t
          (ptraceRight (ρ + (ε : ℂ) • 1) - ptraceRight B_eps))))
        (invMt hA hB t ((ρ + (ε : ℂ) • 1 - B_eps) - mtOp (ρ + (ε : ℂ) • 1) B_eps t
          (embedLeft (invMt (ptraceRight_posDef hA) (ptraceRight_posDef hB) t
            (ptraceRight (ρ + (ε : ℂ) • 1) - ptraceRight B_eps)))))
    have hfInt_cont : ContinuousOn fInt (Set.Icc 0 1) := by
      refine ((dpi_term_continuousOn hA hB).sub
          (dpi_term_continuousOn (ptraceRight_posDef hA) (ptraceRight_posDef hB))).congr fun t ht => ?_
      have hp := dpi_integrand_pythagoras hA hB ht
      dsimp only [fInt, B_eps, Pi.sub_apply]
      rw [← mul_sub, hp]
    have hsplit : ∫ t in (0 : ℝ)..1, fInt t =
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), fInt t) + ∫ t in (1 / 2 : ℝ)..1, fInt t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hfInt_cont.mono (by intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
        (hfInt_cont.mono (by intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable).symm
    have hsec_nn : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, fInt t := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
      exact mul_nonneg (sub_nonneg.mpr ht.2) (hsInner_invMt_nonneg hA hB ⟨by linarith [ht.1], ht.2⟩ _)
    have hfirst_ge : (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), hsNormSq (W_fn ε t)) ≤
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), fInt t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuousOn_const.mul (hW_slice_cont ε ⟨hε.le, hε1⟩)).mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
        (hfInt_cont.mono (by intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
        fun t ht => ?_
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      have hWm := hW_match ε hε t ht01
      have hge := hsInner_invMt_ge_of_eig_le hA hB ht01 (by norm_num : (0 : ℝ) < 2) hAle hBle (W_fn ε t)
      have h1mt : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      dsimp only [fInt]
      rw [← hWm]
      have hnnW : 0 ≤ hsNormSq (W_fn ε t) := hsNormSq_nonneg _
      nlinarith
    dsimp only
    linarith
  have hW0_int_zero : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), hsNormSq (W_fn 0 t) = 0 := by
    have huc : UniformContinuousOn (fun p : ℝ × ℝ => hsNormSq (W_fn p.1 p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2 : ℝ)) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont2
    have hlim_int : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..(1 / 2 : ℝ), hsNormSq (W_fn ε t))
        (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..(1 / 2 : ℝ), hsNormSq (W_fn 0 t))) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      rcases Metric.uniformContinuousOn_iff.mp huc δ hδ with ⟨η, hη, hη_spec⟩
      filter_upwards [Ioo_mem_nhdsGT (lt_min hη (by norm_num : (0 : ℝ) < 1))] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_lt_η : ε < η := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hε_le1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hε.2 (min_le_right _ _))
      have hint_e : IntervalIntegrable (fun t => hsNormSq (W_fn ε t)) volume 0 (1 / 2) :=
        ((hW_slice_cont ε ⟨hε_pos.le, hε_le1⟩).mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
      have hint_0 : IntervalIntegrable (fun t => hsNormSq (W_fn 0 t)) volume 0 (1 / 2) :=
        ((hW_slice_cont 0 ⟨le_rfl, by norm_num⟩).mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_e hint_0]
      have hnorm : |∫ t in (0 : ℝ)..(1 / 2 : ℝ), (hsNormSq (W_fn ε t) - hsNormSq (W_fn 0 t))| ≤
          ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), δ := by
        calc |∫ t in (0 : ℝ)..(1 / 2 : ℝ), (hsNormSq (W_fn ε t) - hsNormSq (W_fn 0 t))|
            ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |hsNormSq (W_fn ε t) - hsNormSq (W_fn 0 t)| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), δ := by
              refine intervalIntegral.integral_mono_on (by norm_num)
                (hint_e.sub hint_0).abs intervalIntegrable_const fun t ht => ?_
              have hd := hη_spec (ε, t) ⟨⟨hε_pos.le, hε_le1⟩, ht⟩ (0, t) ⟨⟨le_rfl, by norm_num⟩, ht⟩ (by
                rw [Prod.dist_eq]
                refine max_lt ?_ ?_
                · simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_η
                · simpa using hη)
              exact le_of_lt (by simpa [Real.dist_eq] using hd)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnorm
      linarith
    have hlim_rhs : Tendsto (fun ε : ℝ =>
        (∑ i, (hρ.1.isHermitian.eigenvalues i + ε) * Real.log (hρ.1.isHermitian.eigenvalues i + ε)) -
        (∑ j, (hρBC_psd.isHermitian.eigenvalues j + dA * ε) * Real.log (hρBC_psd.isHermitian.eigenvalues j + ε)) -
        (∑ k, (hρAB_psd.isHermitian.eigenvalues k + dC * ε) * Real.log (hρAB_psd.isHermitian.eigenvalues k + dC * ε)) +
        (∑ l, (hρB_psd.isHermitian.eigenvalues l + dA * dC * ε) * Real.log (hρB_psd.isHermitian.eigenvalues l + dC * ε)))
        (𝓝[>] 0) (𝓝 0) := by
      have hL1 : Tendsto (fun ε : ℝ => ∑ i, (hρ.1.isHermitian.eigenvalues i + ε) *
          Real.log (hρ.1.isHermitian.eigenvalues i + ε)) (𝓝[>] 0) (𝓝 (-vnEntropy ρ)) := by
        rw [vnEntropy_eq hρ.1.isHermitian, ← Finset.sum_neg_distrib]
        exact tendsto_finset_sum_aux Finset.univ _ _ fun i _ => tendsto_mul_log_add_right _ (hρ.1.eigenvalues_nonneg i)
      have hL2 : Tendsto (fun ε : ℝ => ∑ j, (hρBC_psd.isHermitian.eigenvalues j + dA * ε) *
          Real.log (hρBC_psd.isHermitian.eigenvalues j + ε)) (𝓝[>] 0) (𝓝 (-vnEntropy ρBC)) := by
        rw [vnEntropy_eq hρBC_psd.isHermitian, ← Finset.sum_neg_distrib]
        refine tendsto_finset_sum_aux Finset.univ _ _ fun j _ => ?_
        have h1 := tendsto_const_mul_log_add_right _ (hρBC_psd.eigenvalues_nonneg j)
        have h2 := (tendsto_eps_mul_log_add_right _ (hρBC_psd.eigenvalues_nonneg j)).const_mul dA
        have hadd := h1.add h2
        simp only [mul_zero, add_zero] at hadd
        refine hadd.congr fun ε => by ring
      have hscale : Tendsto (fun ε : ℝ => dC * ε) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa [mul_zero] using hid.const_mul dC
        · filter_upwards [self_mem_nhdsWithin] with ε hε using mul_pos hdC_pos hε
      have hL3 : Tendsto (fun ε : ℝ => ∑ k, (hρAB_psd.isHermitian.eigenvalues k + dC * ε) *
          Real.log (hρAB_psd.isHermitian.eigenvalues k + dC * ε)) (𝓝[>] 0) (𝓝 (-vnEntropy ρAB)) := by
        rw [vnEntropy_eq hρAB_psd.isHermitian, ← Finset.sum_neg_distrib]
        exact tendsto_finset_sum_aux Finset.univ _ _ fun k _ =>
          (tendsto_mul_log_add_right _ (hρAB_psd.eigenvalues_nonneg k)).comp hscale
      have hL4 : Tendsto (fun ε : ℝ => ∑ l, (hρB_psd.isHermitian.eigenvalues l + dA * dC * ε) *
          Real.log (hρB_psd.isHermitian.eigenvalues l + dC * ε)) (𝓝[>] 0) (𝓝 (-vnEntropy (ptraceRight ρBC))) := by
        rw [vnEntropy_eq hρB_psd.isHermitian, ← Finset.sum_neg_distrib]
        refine tendsto_finset_sum_aux Finset.univ _ _ fun l _ => ?_
        have h1 := (tendsto_const_mul_log_add_right _ (hρB_psd.eigenvalues_nonneg l)).comp hscale
        have h2 := ((tendsto_eps_mul_log_add_right _ (hρB_psd.eigenvalues_nonneg l)).comp hscale).const_mul dA
        have hadd := h1.add h2
        simp only [mul_zero, add_zero] at hadd
        refine hadd.congr fun ε => by dsimp only [Function.comp_apply]; ring
      have hcomb := ((hL1.sub hL2).sub hL3).add hL4
      have hz : -vnEntropy ρ - -vnEntropy ρBC - -vnEntropy ρAB + -vnEntropy (ptraceRight ρBC) = 0 := by
        dsimp only at heq; linarith
      rwa [hz] at hcomb
    have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), hsNormSq (W_fn ε t)) ≤
        (∑ i, (hρ.1.isHermitian.eigenvalues i + ε) * Real.log (hρ.1.isHermitian.eigenvalues i + ε)) -
        (∑ j, (hρBC_psd.isHermitian.eigenvalues j + dA * ε) * Real.log (hρBC_psd.isHermitian.eigenvalues j + ε)) -
        (∑ k, (hρAB_psd.isHermitian.eigenvalues k + dC * ε) * Real.log (hρAB_psd.isHermitian.eigenvalues k + dC * ε)) +
        (∑ l, (hρB_psd.isHermitian.eigenvalues l + dA * dC * ε) * Real.log (hρB_psd.isHermitian.eigenvalues l + dC * ε)) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      exact hbound ε hε.1 hε.2.le
    have hle0 : (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), hsNormSq (W_fn 0 t)) ≤ 0 :=
      le_of_tendsto_of_tendsto (hlim_int.const_mul (1 / 4 : ℝ)) hlim_rhs hle_ev
    have hge0 : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), hsNormSq (W_fn 0 t) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => hsNormSq_nonneg _
    linarith
  have hW00 : hsNormSq (W_fn 0 0) = 0 := by
    by_contra hne
    have hpos : 0 < hsNormSq (W_fn 0 0) := lt_of_le_of_ne (hsNormSq_nonneg _) (Ne.symm hne)
    have hW0_cont := hW_slice_cont 0 ⟨le_rfl, by norm_num⟩
    have hcont0 : ContinuousWithinAt (fun t => hsNormSq (W_fn 0 t)) (Set.Icc 0 (1 / 2)) 0 :=
      hW0_cont 0 ⟨le_rfl, by norm_num⟩
    have hev : {t : ℝ | hsNormSq (W_fn 0 0) / 2 < hsNormSq (W_fn 0 t)} ∈ 𝓝[Set.Icc 0 (1 / 2)] 0 :=
      hcont0.eventually (Ioi_mem_nhds (half_lt_self hpos))
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hδ_spec⟩
    set c : ℝ := min (δ / 2) (1 / 2)
    have hc_pos : 0 < c := lt_min (half_pos hδ) (by norm_num)
    have hc_le : c ≤ 1 / 2 := min_le_right _ _
    have hc_lt : c < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hint1 : IntervalIntegrable (fun t => hsNormSq (W_fn 0 t)) volume 0 c :=
      (hW0_cont.mono (by intro t ht; rw [Set.uIcc_of_le hc_pos.le] at ht; exact ⟨ht.1, le_trans ht.2 hc_le⟩)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t => hsNormSq (W_fn 0 t)) volume c (1 / 2) :=
      (hW0_cont.mono (by intro t ht; rw [Set.uIcc_of_le hc_le] at ht; exact ⟨le_trans hc_pos.le ht.1, ht.2⟩)).intervalIntegrable
    have hsp := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have h2_nn : 0 ≤ ∫ t in c..(1 / 2 : ℝ), hsNormSq (W_fn 0 t) :=
      intervalIntegral.integral_nonneg hc_le fun t _ => hsNormSq_nonneg _
    have h1_ge : c * (hsNormSq (W_fn 0 0) / 2) ≤ ∫ t in (0 : ℝ)..c, hsNormSq (W_fn 0 t) := by
      have hcst : c * (hsNormSq (W_fn 0 0) / 2) = ∫ _ in (0 : ℝ)..c, (hsNormSq (W_fn 0 0) / 2) := by
        simp [intervalIntegral.integral_const]; ring
      rw [hcst]
      refine intervalIntegral.integral_mono_on hc_pos.le intervalIntegrable_const hint1 fun t ht => ?_
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hc_lt
      exact le_of_lt (hδ_spec ⟨Metric.mem_ball.mpr hdist, ⟨ht.1, le_trans ht.2 hc_le⟩⟩)
    have hprod_pos : 0 < c * (hsNormSq (W_fn 0 0) / 2) := mul_pos hc_pos (half_pos hpos)
    linarith
  have hW_zero : W_fn 0 0 = 0 := (hsNormSq_eq_zero_iff _).mp hW00
  have hinv00 : inv1 0 0 = (Fintype.card β : ℂ) • ρAB - 1 := by
    dsimp only [inv1]
    have hdiag_eq : Matrix.diagonal (fun k =>
        (((hρAB_psd.isHermitian.eigenvalues k - q⁻¹) /
          ((1 - 0) * (q⁻¹ + dC * 0) + 0 * (hρAB_psd.isHermitian.eigenvalues k + dC * 0)) : ℝ) : ℂ)) =
        (Fintype.card β : ℂ) • Matrix.diagonal (fun k => (hρAB_psd.isHermitian.eigenvalues k : ℂ)) - 1 := by
      ext r s
      by_cases hrs : r = s
      · subst hrs
        simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
        have hreal : (hρAB_psd.isHermitian.eigenvalues r - q⁻¹) /
            ((1 - 0) * (q⁻¹ + dC * 0) + 0 * (hρAB_psd.isHermitian.eigenvalues r + dC * 0)) =
            q * hρAB_psd.isHermitian.eigenvalues r - 1 := by
          simp only [sub_zero, mul_zero, add_zero, one_mul]
          field_simp [hq_pos.ne']
          ring
        exact_mod_cast hreal
      · simp [hrs]
    rw [hdiag_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1_R]
    congr 1
    simpa [U1, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hρAB_psd.isHermitian.spectral_theorem.symm
  have hmain : ρ = (Fintype.card β : ℂ) • (M_AB * M_BC) := by
    dsimp only [W_fn, mtOp] at hW_zero
    simp only [Complex.ofReal_zero, zero_smul, add_zero, sub_zero, Complex.ofReal_one, one_smul] at hW_zero
    rw [hinv00] at hW_zero
    have hemb : embedLeft (β := γ) ((Fintype.card β : ℂ) • ρAB - 1) =
        (Fintype.card β : ℂ) • M_AB - 1 := by
      ext ⟨p1, c1⟩ ⟨p2, c2⟩
      by_cases hc : c1 = c2 <;> by_cases hp : p1 = p2 <;> simp [embedLeft, M_AB, Matrix.one_apply, hc, hp]
    rw [hemb, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hW_zero
    have hsub : ρ - (Fintype.card β : ℂ) • (M_AB * M_BC) = 0 := by
      calc ρ - (Fintype.card β : ℂ) • (M_AB * M_BC)
          = ρ - M_BC - ((Fintype.card β : ℂ) • (M_AB * M_BC) - M_BC) := by abel
        _ = 0 := hW_zero
    exact sub_eq_zero.mp hsub
  have hcomm : M_AB * M_BC = M_BC * M_AB := by
    have hMAB_h : M_ABᴴ = M_AB := by
      dsimp only [M_AB]; rw [embedLeft_conjTranspose, hρAB_psd.isHermitian.eq]
    have hMBC_h : M_BCᴴ = M_BC := by
      ext i j
      have hij := congrFun (congrFun hρBC_psd.isHermitian.eq (eAssoc i).2) (eAssoc j).2
      by_cases ha : (eAssoc i).1 = (eAssoc j).1
      · simp only [M_BC, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, embedRight, Matrix.of_apply, ha, ↓reduceIte]
        simpa [Matrix.conjTranspose_apply] using hij
      · have ha' : (eAssoc j).1 ≠ (eAssoc i).1 := Ne.symm ha
        simp [M_BC, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          embedRight, ha, ha']
    have hconj := congrArg Matrix.conjTranspose hmain
    rw [hρ.1.isHermitian.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hMAB_h, hMBC_h,
        star_natCast] at hconj
    have heq' : (Fintype.card β : ℂ) • (M_AB * M_BC) = (Fintype.card β : ℂ) • (M_BC * M_AB) :=
      hmain.symm.trans hconj
    have hne : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact smul_right_injective (Matrix _ _ ℂ) hne heq'
  exact ⟨hmain, hcomm⟩

end TripartiteSSA

/-! ## 4. Multi-Register Partial Trace, Submodularity, Araki-Lieb, and Quantum Lift Polymatroid -/

section MultiRegister

/-- Full configuration space `∀ i : Fin n, Fin (d i)` of `n` finite quantum registers. -/
abbrev FullCfg {n : ℕ} (d : Fin n → ℕ) := ∀ i : Fin n, Fin (d i)

/-- Subsystem configuration space `∀ i : ↥X, Fin (d i.1)` on a register subset `X ⊆ Fin n`. -/
abbrev SubCfg {n : ℕ} (d : Fin n → ℕ) (X : Finset (Fin n)) := ∀ i : ↥X, Fin (d i.1)

/-- Merge configurations on `X` and `Xᶜ` into a full configuration. -/
def mergeCfg {n : ℕ} {d : Fin n → ℕ} (X : Finset (Fin n))
    (u : SubCfg d X) (w : SubCfg d Xᶜ) : FullCfg d :=
  fun i => if h : i ∈ X then u ⟨i, h⟩ else w ⟨i, Finset.mem_compl.mpr h⟩

/-- Bijection `SubCfg d X × SubCfg d Xᶜ ≃ FullCfg d`. -/
def mergeEquiv {n : ℕ} (d : Fin n → ℕ) (X : Finset (Fin n)) :
    (SubCfg d X × SubCfg d Xᶜ) ≃ FullCfg d where
  toFun p := mergeCfg X p.1 p.2
  invFun x := (fun i => x i.1, fun i => x i.1)
  left_inv p := by
    apply Prod.ext <;> funext ⟨i, hi⟩
    · simp only [mergeCfg, hi, ↓reduceDIte]
    · have hnot : i ∉ X := Finset.mem_compl.mp hi
      simp only [mergeCfg, hnot, ↓reduceDIte]
  right_inv x := by
    funext i
    by_cases h : i ∈ X <;> simp only [mergeCfg, h, ↓reduceDIte]

/-- Reduced density matrix `ρ_X` obtained by tracing out `Xᶜ`. -/
def marginal {n : ℕ} {d : Fin n → ℕ}
    (ρ : Matrix (FullCfg d) (FullCfg d) ℂ) (X : Finset (Fin n)) :
    Matrix (SubCfg d X) (SubCfg d X) ℂ :=
  ptraceRight (Matrix.reindex (mergeEquiv d X).symm (mergeEquiv d X).symm ρ)

lemma marginal_isDensityMatrix {n : ℕ} {d : Fin n → ℕ}
    {ρ : Matrix (FullCfg d) (FullCfg d) ℂ} (hρ : IsDensityMatrix ρ) (X : Finset (Fin n)) :
    IsDensityMatrix (marginal ρ X) :=
  ⟨ptraceRight_posSemidef (posSemidef_reindex (mergeEquiv d X).symm hρ.1),
   (ptraceRight_trace _).trans ((trace_reindex_eq _ _).trans hρ.2)⟩

lemma vnEntropy_marginal_empty {n : ℕ} {d : Fin n → ℕ}
    {ρ : Matrix (FullCfg d) (FullCfg d) ℂ} (hρ : IsDensityMatrix ρ) :
    vnEntropy (marginal ρ ∅) = 0 := by
  have hm := marginal_isDensityMatrix hρ ∅
  have hcard : Fintype.card (SubCfg d ∅) = 1 := by
    rw [Fintype.card_pi]; simp
  have hle := vnEntropy_le_log_card hm
  have hnn := vnEntropy_nonneg hm
  rw [hcard, Nat.cast_one, Real.log_one] at hle
  linarith

lemma vnEntropy_marginal_univ {n : ℕ} {d : Fin n → ℕ}
    (ρ : Matrix (FullCfg d) (FullCfg d) ℂ) :
    vnEntropy (marginal ρ Finset.univ) = vnEntropy ρ := by
  let eU : SubCfg d Finset.univ ≃ FullCfg d :=
    { toFun := fun u i => u ⟨i, Finset.mem_univ i⟩
      invFun := fun x i => x i.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsub : marginal ρ Finset.univ = Matrix.reindex eU.symm eU.symm ρ := by
    ext u v
    simp only [marginal, ptraceRight, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
    let _ : Unique (SubCfg d (Finset.univ : Finset (Fin n))ᶜ) :=
      ⟨⟨fun i => False.elim (by simpa using i.2)⟩, fun f => funext fun i => False.elim (by simpa using i.2)⟩
    rw [Fintype.sum_unique]
    congr 1 <;> (funext i; simp [mergeCfg, eU])
  rw [hsub, vnEntropy_reindex]

/-- Pure-state complement entropy symmetry: `S(Xᶜ) = S(X)` for any pure state `|Ψ⟩⟨Ψ|`. -/
lemma vnEntropy_marginal_compl_of_pure {n : ℕ} {d : Fin n → ℕ}
    (Ψ : FullCfg d → ℂ) (X : Finset (Fin n)) :
    vnEntropy (marginal (pureDensity Ψ) Xᶜ) = vnEntropy (marginal (pureDensity Ψ) X) := by
  let F : Matrix (SubCfg d X) (SubCfg d Xᶜ) ℂ :=
    Matrix.of fun u w => Ψ (mergeCfg X u w)
  have hX : marginal (pureDensity Ψ) X = F * Fᴴ := by
    ext u1 u2
    simp [marginal, ptraceRight, pureDensity, F, Matrix.mul_apply, Matrix.conjTranspose_apply, mergeEquiv]
  let eCC : SubCfg d (Xᶜ)ᶜ ≃ SubCfg d X :=
    { toFun := fun u i => u ⟨i.1, by simp [i.2]⟩
      invFun := fun u i => u ⟨i.1, by simpa using i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hXc : marginal (pureDensity Ψ) Xᶜ = (Fᴴ * F)ᵀ := by
    ext w1 w2
    simp only [marginal, ptraceRight, pureDensity, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, F]
    rw [← Equiv.sum_comp eCC.symm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hm1 : mergeCfg Xᶜ w1 (eCC.symm u) = mergeCfg X u w1 := by
      funext i
      by_cases hi : i ∈ X
      · have hnc : i ∉ Xᶜ := by simpa using hi
        simp only [mergeCfg, hnc, hi, ↓reduceDIte, eCC, Equiv.coe_fn_symm_mk]
      · have hc : i ∈ Xᶜ := Finset.mem_compl.mpr hi
        simp only [mergeCfg, hc, hi, ↓reduceDIte]
    have hm2 : mergeCfg Xᶜ w2 (eCC.symm u) = mergeCfg X u w2 := by
      funext i
      by_cases hi : i ∈ X
      · have hnc : i ∉ Xᶜ := by simpa using hi
        simp only [mergeCfg, hnc, hi, ↓reduceDIte, eCC, Equiv.coe_fn_symm_mk]
      · have hc : i ∈ Xᶜ := Finset.mem_compl.mpr hi
        simp only [mergeCfg, hc, hi, ↓reduceDIte]
    rw [hm1, hm2, mul_comm]
  rw [hX, hXc, vnEntropy_transpose (Matrix.isHermitian_conjTranspose_mul_self F),
      vnEntropy_mul_conjTranspose_eq]

/-- Split a disjoint union `A ∪ B` configuration into `SubCfg d A × SubCfg d B`. -/
def splitUnionEquiv {n : ℕ} (d : Fin n → ℕ) {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    (SubCfg d A × SubCfg d B) ≃ SubCfg d (A ∪ B) where
  toFun p i := if h : i.1 ∈ A then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
  invFun u := (fun i => u ⟨i.1, Finset.mem_union_left B i.2⟩, fun j => u ⟨j.1, Finset.mem_union_right A j.2⟩)
  left_inv p := by
    apply Prod.ext <;> funext ⟨i, hi⟩
    · simp only [hi, ↓reduceDIte]
    · have hnot : i ∉ A := Finset.disjoint_right.mp hdisj hi
      simp only [hnot, ↓reduceDIte]
  right_inv u := by
    funext ⟨i, hi⟩
    by_cases h : i ∈ A <;> simp only [h, ↓reduceDIte]

/-- **Multi-register Strong Subadditivity (`vnEntropy_marginal_submod`)**:
For any `n`-register density matrix `ρ` (with `∀ i, 0 < d i`) and any `X Y : Finset (Fin n)`,
`S(X ∪ Y) + S(X ∩ Y) ≤ S(X) + S(Y)`. -/
theorem vnEntropy_marginal_submod {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    {ρ : Matrix (FullCfg d) (FullCfg d) ℂ} (hρ : IsDensityMatrix ρ)
    (X Y : Finset (Fin n)) :
    vnEntropy (marginal ρ (X ∪ Y)) + vnEntropy (marginal ρ (X ∩ Y)) ≤
      vnEntropy (marginal ρ X) + vnEntropy (marginal ρ Y) := by
  let _ : ∀ S : Finset (Fin n), Nonempty (SubCfg d S) := fun S => ⟨fun i => ⟨0, hd i.1⟩⟩
  let A := X \ Y
  let B := X ∩ Y
  let C := Y \ X
  have hAB : Disjoint A B := Finset.disjoint_sdiff_inter X Y
  have hBC : Disjoint B C := (Finset.disjoint_sdiff_inter Y X).symm.mono_left (by rw [Finset.inter_comm])
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.sdiff_union_inter]
    exact Finset.disjoint_sdiff
  have hAB_eq : A ∪ B = X := Finset.sdiff_union_inter X Y
  have hBC_eq : B ∪ C = Y := by
    dsimp only [B, C]; rw [Finset.inter_comm, Finset.union_comm]; exact Finset.sdiff_union_inter Y X
  have hABC_eq : (A ∪ B) ∪ C = X ∪ Y := by rw [hAB_eq, Finset.union_sdiff_self_eq_union]
  let eAB : SubCfg d A × SubCfg d B ≃ SubCfg d X :=
    (splitUnionEquiv d hAB).trans (Equiv.cast (congrArg (SubCfg d) hAB_eq))
  let eBC : SubCfg d B × SubCfg d C ≃ SubCfg d Y :=
    (splitUnionEquiv d hBC).trans (Equiv.cast (congrArg (SubCfg d) hBC_eq))
  let eABC : (SubCfg d A × SubCfg d B) × SubCfg d C ≃ SubCfg d (X ∪ Y) :=
    ((splitUnionEquiv d hAB).prodCongr (Equiv.refl _)).trans
      ((splitUnionEquiv d hABC).trans (Equiv.cast (congrArg (SubCfg d) hABC_eq)))
  have hcast : ∀ (S1 S2 : Finset (Fin n)) (hEq : S1 = S2) (f : SubCfg d S1) (x : Fin n) (hx : x ∈ S2),
      (Equiv.cast (congrArg (SubCfg d) hEq) f) ⟨x, hx⟩ = f ⟨x, hEq ▸ hx⟩ := by
    rintro S1 _ rfl f x hx; rfl
  have heABC_A : ∀ a b c (i : Fin n) (hi : i ∈ A) (hU : i ∈ X ∪ Y),
      eABC ((a, b), c) ⟨i, hU⟩ = a ⟨i, hi⟩ := by
    intro a b c i hi hU
    dsimp only [eABC, Equiv.trans_apply]
    rw [hcast _ _ hABC_eq]
    have h1 : i ∈ A ∪ B := Finset.mem_union_left B hi
    simp only [splitUnionEquiv, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, h1, hi, ↓reduceDIte]
  have heABC_B : ∀ a b c (i : Fin n) (hi : i ∈ B) (hU : i ∈ X ∪ Y),
      eABC ((a, b), c) ⟨i, hU⟩ = b ⟨i, hi⟩ := by
    intro a b c i hi hU
    dsimp only [eABC, Equiv.trans_apply]
    rw [hcast _ _ hABC_eq]
    have h1 : i ∈ A ∪ B := Finset.mem_union_right A hi
    have hna : i ∉ A := Finset.disjoint_right.mp hAB hi
    simp only [splitUnionEquiv, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, h1, hna, ↓reduceDIte]
  have heABC_C : ∀ a b c (i : Fin n) (hi : i ∈ C) (hU : i ∈ X ∪ Y),
      eABC ((a, b), c) ⟨i, hU⟩ = c ⟨i, hi⟩ := by
    intro a b c i hi hU
    dsimp only [eABC, Equiv.trans_apply]
    rw [hcast _ _ hABC_eq]
    have hnab : i ∉ A ∪ B := Finset.disjoint_right.mp hABC hi
    simp only [splitUnionEquiv, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, hnab, ↓reduceDIte]
  let ρU := marginal ρ (X ∪ Y)
  have hρU : IsDensityMatrix ρU := marginal_isDensityMatrix hρ (X ∪ Y)
  let ρ3 : Matrix ((SubCfg d A × SubCfg d B) × SubCfg d C) ((SubCfg d A × SubCfg d B) × SubCfg d C) ℂ :=
    Matrix.reindex eABC.symm eABC.symm ρU
  have hρ3 : IsDensityMatrix ρ3 :=
    ⟨posSemidef_reindex eABC.symm hρU.1, (trace_reindex_eq _ _).trans hρU.2⟩
  have hssa := vnEntropy_ssa hρ3
  dsimp only at hssa
  have hE1 : vnEntropy ρ3 = vnEntropy (marginal ρ (X ∪ Y)) := vnEntropy_reindex eABC.symm ρU
  have hM_X : ptraceRight ρ3 = Matrix.reindex eAB.symm eAB.symm (marginal ρ X) := by
    have hdisjC : Disjoint C (X ∪ Y)ᶜ := Finset.disjoint_right.mpr fun i hi hC =>
      Finset.mem_compl.mp hi (Finset.mem_union_right X (Finset.mem_sdiff.mp hC).1)
    have hXC : C ∪ (X ∪ Y)ᶜ = Xᶜ := by
      ext i
      by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
        simp [C, hx, hy]
    let eXc : SubCfg d C × SubCfg d (X ∪ Y)ᶜ ≃ SubCfg d Xᶜ :=
      (splitUnionEquiv d hdisjC).trans (Equiv.cast (congrArg (SubCfg d) hXC))
    ext p1 p2
    simp only [ptraceRight, ρ3, ρU, marginal, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
    rw [sum_prod_curried, ← Equiv.sum_comp eXc]
    refine Finset.sum_congr rfl fun ⟨c, w⟩ _ => ?_
    congr 1 <;> (
      funext i
      by_cases hiA : i ∈ A
      · have hiX : i ∈ X := (Finset.mem_sdiff.mp hiA).1
        have hiU : i ∈ X ∪ Y := Finset.mem_union_left Y hiX
        simp only [mergeCfg, hiU, hiX, ↓reduceDIte]
        rw [heABC_A _ _ _ i hiA hiU]
        dsimp only [eAB, Equiv.trans_apply]; rw [hcast _ _ hAB_eq]
        simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiA, ↓reduceDIte]
      · by_cases hiB : i ∈ B
        · have hiX : i ∈ X := (Finset.mem_inter.mp hiB).1
          have hiU : i ∈ X ∪ Y := Finset.mem_union_left Y hiX
          simp only [mergeCfg, hiU, hiX, ↓reduceDIte]
          rw [heABC_B _ _ _ i hiB hiU]
          dsimp only [eAB, Equiv.trans_apply]; rw [hcast _ _ hAB_eq]
          simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiA, ↓reduceDIte]
        · have hiX : i ∉ X := by
            intro hx; by_cases hy : i ∈ Y
            · exact hiB (Finset.mem_inter.mpr ⟨hx, hy⟩)
            · exact hiA (Finset.mem_sdiff.mpr ⟨hx, hy⟩)
          by_cases hiC : i ∈ C
          · have hiU : i ∈ X ∪ Y := Finset.mem_union_right X (Finset.mem_sdiff.mp hiC).1
            simp only [mergeCfg, hiU, hiX, ↓reduceDIte]
            rw [heABC_C _ _ _ i hiC hiU]
            dsimp only [eXc, Equiv.trans_apply]; rw [hcast _ _ hXC]
            simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiC, ↓reduceDIte]
          · have hiU : i ∉ X ∪ Y := by
              intro hu; rcases Finset.mem_union.mp hu with hx | hy
              · exact hiX hx
              · exact hiC (Finset.mem_sdiff.mpr ⟨hy, hiX⟩)
            simp only [mergeCfg, hiU, hiX, ↓reduceDIte]
            dsimp only [eXc, Equiv.trans_apply]; rw [hcast _ _ hXC]
            simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiC, ↓reduceDIte])
  have hM_Y : ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ρ3) =
      Matrix.reindex eBC.symm eBC.symm (marginal ρ Y) := by
    have hdisjA : Disjoint A (X ∪ Y)ᶜ := Finset.disjoint_right.mpr fun i hi hA =>
      Finset.mem_compl.mp hi (Finset.mem_union_left Y (Finset.mem_sdiff.mp hA).1)
    have hYC : A ∪ (X ∪ Y)ᶜ = Yᶜ := by
      ext i
      by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
        simp [A, hx, hy]
    let eYc : SubCfg d A × SubCfg d (X ∪ Y)ᶜ ≃ SubCfg d Yᶜ :=
      (splitUnionEquiv d hdisjA).trans (Equiv.cast (congrArg (SubCfg d) hYC))
    ext p1 p2
    simp only [ptraceLeft, ρ3, ρU, marginal, ptraceRight, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply]
    rw [sum_prod_curried, ← Equiv.sum_comp eYc]
    refine Finset.sum_congr rfl fun ⟨a, w⟩ _ => ?_
    have harg : ∀ p : SubCfg d B × SubCfg d C,
        mergeCfg (X ∪ Y) (eABC ((a, p.1), p.2)) w = mergeCfg Y (eBC p) (eYc (a, w)) := by
      intro p
      funext i
      by_cases hiA : i ∈ A
      · have hiU : i ∈ X ∪ Y := Finset.mem_union_left Y (Finset.mem_sdiff.mp hiA).1
        have hiY : i ∉ Y := (Finset.mem_sdiff.mp hiA).2
        simp only [mergeCfg, hiU, hiY, ↓reduceDIte]
        rw [heABC_A _ _ _ i hiA hiU]
        dsimp only [eYc, Equiv.trans_apply]; rw [hcast _ _ hYC]
        simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiA, ↓reduceDIte]
      · by_cases hiB : i ∈ B
        · have hiY : i ∈ Y := (Finset.mem_inter.mp hiB).2
          have hiU : i ∈ X ∪ Y := Finset.mem_union_right X hiY
          simp only [mergeCfg, hiU, hiY, ↓reduceDIte]
          rw [heABC_B _ _ _ i hiB hiU]
          dsimp only [eBC, Equiv.trans_apply]; rw [hcast _ _ hBC_eq]
          simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiB, ↓reduceDIte]
        · by_cases hiC : i ∈ C
          · have hiY : i ∈ Y := (Finset.mem_sdiff.mp hiC).1
            have hiU : i ∈ X ∪ Y := Finset.mem_union_right X hiY
            simp only [mergeCfg, hiU, hiY, ↓reduceDIte]
            rw [heABC_C _ _ _ i hiC hiU]
            dsimp only [eBC, Equiv.trans_apply]; rw [hcast _ _ hBC_eq]
            simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiB, ↓reduceDIte]
          · have hiY : i ∉ Y := by
              intro hy; by_cases hx : i ∈ X
              · exact hiB (Finset.mem_inter.mpr ⟨hx, hy⟩)
              · exact hiC (Finset.mem_sdiff.mpr ⟨hy, hx⟩)
            have hiU : i ∉ X ∪ Y := by
              intro hu; rcases Finset.mem_union.mp hu with hx | hy
              · exact hiA (Finset.mem_sdiff.mpr ⟨hx, hiY⟩)
              · exact hiY hy
            simp only [mergeCfg, hiU, hiY, ↓reduceDIte]
            dsimp only [eYc, Equiv.trans_apply]; rw [hcast _ _ hYC]
            simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiA, ↓reduceDIte]
    rw [harg p1, harg p2]
  have hM_B : ptraceRight (ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ρ3)) =
      marginal ρ (X ∩ Y) := by
    rw [hM_Y]
    have hdisjCYc : Disjoint C Yᶜ := Finset.disjoint_right.mpr fun i hi hC =>
      Finset.mem_compl.mp hi (Finset.mem_sdiff.mp hC).1
    have hBc : C ∪ Yᶜ = Bᶜ := by
      ext i
      by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
        simp [C, B, hx, hy]
    let eBc : SubCfg d C × SubCfg d Yᶜ ≃ SubCfg d Bᶜ :=
      (splitUnionEquiv d hdisjCYc).trans (Equiv.cast (congrArg (SubCfg d) hBc))
    ext b1 b2
    simp only [ptraceRight, marginal, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
    rw [sum_prod_curried, ← Equiv.sum_comp eBc]
    refine Finset.sum_congr rfl fun ⟨c, w⟩ _ => ?_
    have harg : ∀ b : SubCfg d B,
        mergeCfg Y (eBC (b, c)) w = mergeCfg B b (eBc (c, w)) := by
      intro b
      funext i
      by_cases hiB : i ∈ B
      · have hiY : i ∈ Y := (Finset.mem_inter.mp hiB).2
        simp only [mergeCfg, hiY, hiB, ↓reduceDIte]
        dsimp only [eBC, Equiv.trans_apply]; rw [hcast _ _ hBC_eq]
        simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiB, ↓reduceDIte]
      · by_cases hiC : i ∈ C
        · have hiY : i ∈ Y := (Finset.mem_sdiff.mp hiC).1
          simp only [mergeCfg, hiY, hiB, ↓reduceDIte]
          dsimp only [eBC, eBc, Equiv.trans_apply]; rw [hcast _ _ hBC_eq, hcast _ _ hBc]
          simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiB, hiC, ↓reduceDIte]
        · have hiY : i ∉ Y := by
            intro hy; by_cases hx : i ∈ X
            · exact hiB (Finset.mem_inter.mpr ⟨hx, hy⟩)
            · exact hiC (Finset.mem_sdiff.mpr ⟨hy, hx⟩)
          simp only [mergeCfg, hiY, hiB, ↓reduceDIte]
          dsimp only [eBc, Equiv.trans_apply]; rw [hcast _ _ hBc]
          simp only [splitUnionEquiv, Equiv.coe_fn_mk, hiC, ↓reduceDIte]
    rw [harg b1, harg b2]
  rw [hE1, hM_B, hM_X, hM_Y, vnEntropy_reindex, vnEntropy_reindex] at hssa
  exact hssa

/-- **Multi-register Araki-Lieb Inequality (`vnEntropy_marginal_araki_lieb`)**:
For any `n`-register density matrix `ρ` (with `∀ i, 0 < d i`), any `X : Finset (Fin n)`, and `i : Fin n`,
`S(X) ≤ S(insert i X) + S({i})`. Proved by spectral purification on `n + 1` registers + submodularity. -/
theorem vnEntropy_marginal_araki_lieb {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    {ρ : Matrix (FullCfg d) (FullCfg d) ℂ} (hρ : IsDensityMatrix ρ)
    (X : Finset (Fin n)) (i : Fin n) :
    vnEntropy (marginal ρ X) ≤ vnEntropy (marginal ρ (insert i X)) + vnEntropy (marginal ρ {i}) := by
  by_cases hi : i ∈ X
  · rw [Finset.insert_eq_of_mem hi]
    linarith [vnEntropy_nonneg (marginal_isDensityMatrix hρ {i})]
  let dE : ℕ := Fintype.card (FullCfg d)
  have hdE : 0 < dE := by
    let _ : Nonempty (FullCfg d) := ⟨fun j => ⟨0, hd j⟩⟩
    exact Fintype.card_pos
  let d' : Fin (n + 1) → ℕ := fun j => if h : j.val < n then d ⟨j.val, h⟩ else dE
  have hd'_cast : ∀ k : Fin n, d' k.castSucc = d k := fun k => by
    simp only [d', Fin.val_castSucc, k.2, ↓reduceDIte, Fin.eta]
  have hd'_last : d' (Fin.last n) = dE := by
    simp only [d', Fin.val_last, lt_irrefl, ↓reduceDIte]
  have hd' : ∀ j : Fin (n + 1), 0 < d' j := fun j => by
    dsimp only [d']
    by_cases h : j.val < n
    · simp only [h, ↓reduceDIte]; exact hd ⟨j.val, h⟩
    · simp only [h, ↓reduceDIte]; exact hdE
  let eE : Fin dE ≃ FullCfg d := (Fintype.equivFin (FullCfg d)).symm
  let eFull : FullCfg d' ≃ FullCfg d × FullCfg d :=
    { toFun := fun x =>
        (fun k => Fin.cast (hd'_cast k) (x k.castSucc),
         eE (Fin.cast hd'_last (x (Fin.last n))))
      invFun := fun p j =>
        if h : j.val < n then
          Fin.cast (by simp only [d', h, ↓reduceDIte]) (p.1 ⟨j.val, h⟩)
        else
          Fin.cast (by simp only [d', h, ↓reduceDIte]) (eE.symm p.2)
      left_inv := fun x => by
        funext j
        by_cases h : j.val < n
        · simp only [h, ↓reduceDIte]
          apply Fin.ext
          change (x (⟨j.val, h⟩ : Fin n).castSucc).val = (x j).val
          have hj : (⟨j.val, h⟩ : Fin n).castSucc = j := Fin.ext rfl
          rw [hj]
        · simp only [h, ↓reduceDIte]
          apply Fin.ext
          have hj : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := j.2; omega)
          subst hj
          simp [eE]
      right_inv := fun p => by
        apply Prod.ext
        · funext k
          apply Fin.ext
          simp only [Fin.val_cast, Fin.val_castSucc, k.2, ↓reduceDIte, Fin.eta]
        · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
          have hcast : Fin.cast hd'_last (Fin.cast (by simp only [d', Fin.val_last, lt_irrefl, ↓reduceDIte]) (eE.symm p.2)) = eE.symm p.2 := by
            apply Fin.ext; rfl
          rw [hcast, Equiv.apply_symm_apply] }
  let U : Matrix (FullCfg d) (FullCfg d) ℂ := hρ.1.isHermitian.eigenvectorUnitary
  let Ψ : FullCfg d' → ℂ := fun y =>
    let p := eFull y
    (Real.sqrt (hρ.1.isHermitian.eigenvalues p.2) : ℂ) * U p.1 p.2
  have hΨ_unit : IsUnitVec Ψ := by
    unfold IsUnitVec
    rw [← Equiv.sum_comp eFull.symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ k : FullCfg d,
        ∑ x : FullCfg d, star (Ψ (eFull.symm (x, k))) * Ψ (eFull.symm (x, k)) =
        (hρ.1.isHermitian.eigenvalues k : ℂ) := by
      intro k
      have hU_col : ∑ x : FullCfg d, star (U x k) * U x k = 1 := by
        have hU := Matrix.mem_unitaryGroup_iff'.mp hρ.1.isHermitian.eigenvectorUnitary.2
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, U] using congrFun (congrFun hU k) k
      have hsq : (Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ) *
          (Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ) = (hρ.1.isHermitian.eigenvalues k : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hρ.1.eigenvalues_nonneg k)
      have hsimp : ∀ x : FullCfg d,
          star (Ψ (eFull.symm (x, k))) * Ψ (eFull.symm (x, k)) =
          (hρ.1.isHermitian.eigenvalues k : ℂ) * (star (U x k) * U x k) := by
        intro x
        simp only [Ψ, Equiv.apply_symm_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        calc (Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ) * starRingEnd ℂ (U x k) *
              ((Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ) * U x k)
            = ((Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ) *
                (Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ)) * (starRingEnd ℂ (U x k) * U x k) := by ring
          _ = (hρ.1.isHermitian.eigenvalues k : ℂ) * (starRingEnd ℂ (U x k) * U x k) := by rw [hsq]
      simp_rw [hsimp, ← Finset.mul_sum, hU_col, mul_one]
    simp_rw [hterm]
    exact hρ.1.isHermitian.trace_eq_sum_eigenvalues.symm.trans hρ.2
  have hmarg_eq : ∀ S : Finset (Fin n),
      vnEntropy (marginal (pureDensity Ψ) (S.image Fin.castSucc)) = vnEntropy (marginal ρ S) := by
    intro S
    let S' : Finset (Fin (n + 1)) := S.image Fin.castSucc
    let eS : SubCfg d' S' ≃ SubCfg d S :=
      { toFun := fun u k => Fin.cast (hd'_cast k.1) (u ⟨k.1.castSucc, Finset.mem_image_of_mem _ k.2⟩)
        invFun := fun u k =>
          have hk : k.1.val < n := by
            rcases Finset.mem_image.mp k.2 with ⟨j, _, hj⟩
            rw [← hj]; exact j.2
          have hmem : (⟨k.1.val, hk⟩ : Fin n) ∈ S := by
            rcases Finset.mem_image.mp k.2 with ⟨j, hjS, hj⟩
            have : (⟨k.1.val, hk⟩ : Fin n) = j := Fin.ext (by simpa using congrArg Fin.val hj.symm)
            rw [this]; exact hjS
          Fin.cast (by simp only [d', hk, ↓reduceDIte]) (u ⟨⟨k.1.val, hk⟩, hmem⟩)
        left_inv := fun u => by
          funext ⟨k, hk⟩
          rcases Finset.mem_image.mp hk with ⟨j, hjS, rfl⟩
          apply Fin.ext; rfl
        right_inv := fun u => by
          funext ⟨j, hj⟩
          apply Fin.ext; rfl }
    have hmat_eq : marginal (pureDensity Ψ) S' = Matrix.reindex eS.symm eS.symm (marginal ρ S) := by
      let eSc : SubCfg d' S'ᶜ ≃ SubCfg d Sᶜ × FullCfg d :=
        { toFun := fun w =>
            (fun j => Fin.cast (hd'_cast j.1) (w ⟨j.1.castSucc, by
                rw [Finset.mem_compl]; intro hm
                rcases Finset.mem_image.mp hm with ⟨k, hk, hkeq⟩
                exact Finset.mem_compl.mp j.2 (Fin.castSucc_injective n hkeq ▸ hk)⟩),
             eE (Fin.cast hd'_last (w ⟨Fin.last n, by
                rw [Finset.mem_compl]; intro hm
                rcases Finset.mem_image.mp hm with ⟨k, _, hkeq⟩
                exact Fin.castSucc_ne_last k hkeq⟩)))
          invFun := fun p k =>
            if h : k.1.val < n then
              have hj : (⟨k.1.val, h⟩ : Fin n) ∈ Sᶜ := by
                rw [Finset.mem_compl]; intro hjS
                have hcast_eq : (⟨k.1.val, h⟩ : Fin n).castSucc = k.1 := Fin.ext rfl
                exact Finset.mem_compl.mp k.2 (hcast_eq ▸ Finset.mem_image_of_mem _ hjS)
              Fin.cast (by simp only [d', h, ↓reduceDIte]) (p.1 ⟨⟨k.1.val, h⟩, hj⟩)
            else
              Fin.cast (by simp only [d', h, ↓reduceDIte]) (eE.symm p.2)
          left_inv := fun w => by
            funext ⟨k, hk⟩
            by_cases h : k.val < n
            · simp only [h, ↓reduceDIte]
              apply Fin.ext
              simp only [Fin.val_cast]
              exact congrArg (fun u : ↥S'ᶜ => (w u).val) (Subtype.ext (Fin.ext rfl))
            · simp only [h, ↓reduceDIte]
              have hkeq : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := k.2; omega)
              subst hkeq
              apply Fin.ext
              simp [eE]
          right_inv := fun p => by
            apply Prod.ext
            · funext ⟨j, hj⟩; apply Fin.ext; simp only [Fin.val_cast, Fin.val_castSucc, j.2, ↓reduceDIte, Fin.eta]
            · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
              have hcast : Fin.cast hd'_last (Fin.cast (by simp only [d', Fin.val_last, lt_irrefl, ↓reduceDIte]) (eE.symm p.2)) = eE.symm p.2 := by
                apply Fin.ext; rfl
              rw [hcast, Equiv.apply_symm_apply] }
      ext u1 u2
      simp only [marginal, ptraceRight, pureDensity, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
      rw [← Equiv.sum_comp eSc.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hspec : ρ (mergeCfg S (eS u1) w) (mergeCfg S (eS u2) w) =
          ∑ k : FullCfg d,
            (hρ.1.isHermitian.eigenvalues k : ℂ) *
              U (mergeCfg S (eS u1) w) k * star (U (mergeCfg S (eS u2) w) k) := by
        have hsp : ρ = U * Matrix.diagonal (fun k => (hρ.1.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
            hρ.1.isHermitian.spectral_theorem
        conv_lhs => rw [hsp]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; ring
      rw [hspec]
      refine Finset.sum_congr rfl fun k _ => ?_
      have harg : ∀ u : SubCfg d' S',
          eFull (mergeCfg S' u (eSc.symm (w, k))) = (mergeCfg S (eS u) w, k) := by
        intro u
        apply Prod.ext
        · funext j
          by_cases hj : j ∈ S
          · have hj' : j.castSucc ∈ S' := Finset.mem_image_of_mem _ hj
            apply Fin.ext
            simp only [eFull, Equiv.coe_fn_mk, mergeCfg, hj', hj, ↓reduceDIte, eS, Fin.val_cast]
          · have hj' : j.castSucc ∉ S' := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨k', hk', hkeq⟩
              exact hj (Fin.castSucc_injective n hkeq ▸ hk')
            apply Fin.ext
            simp only [eFull, Equiv.coe_fn_mk, mergeCfg, hj', hj, ↓reduceDIte, eSc, Equiv.coe_fn_symm_mk,
              Fin.val_cast, Fin.val_castSucc, j.2, Fin.eta]
        · have hlast : Fin.last n ∉ S' := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨k', _, hkeq⟩
            exact Fin.castSucc_ne_last k' hkeq
          dsimp only [eFull, Equiv.coe_fn_mk]
          simp only [mergeCfg, hlast, ↓reduceDIte, eSc, Equiv.coe_fn_symm_mk, Fin.val_last, lt_irrefl]
          have hcast : Fin.cast hd'_last (Fin.cast (by simp only [d', Fin.val_last, lt_irrefl, ↓reduceDIte]) (eE.symm k)) = eE.symm k := by
            apply Fin.ext; rfl
          rw [hcast, Equiv.apply_symm_apply]
      simp only [Ψ, harg u1, harg u2, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ) *
          (Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ) = (hρ.1.isHermitian.eigenvalues k : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hρ.1.eigenvalues_nonneg k)
      calc (Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ) * U (mergeCfg S (eS u1) w) k *
            ((Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ) * starRingEnd ℂ (U (mergeCfg S (eS u2) w) k))
          = ((Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ) *
              (Real.sqrt (hρ.1.isHermitian.eigenvalues k) : ℂ)) *
              U (mergeCfg S (eS u1) w) k * starRingEnd ℂ (U (mergeCfg S (eS u2) w) k) := by ring
        _ = (hρ.1.isHermitian.eigenvalues k : ℂ) *
              U (mergeCfg S (eS u1) w) k * starRingEnd ℂ (U (mergeCfg S (eS u2) w) k) := by rw [hsq]
    rw [hmat_eq, vnEntropy_reindex]
  -- Apply submodularity of `pureDensity Ψ` to `A' = ((insert i X).image Fin.castSucc)ᶜ` and `B' = ({i}).image Fin.castSucc`:
  -- `A' ∪ B' = (X.image Fin.castSucc)ᶜ` (`S = S(X)` by purity), `A' ∩ B' = ∅` (`S = 0`), `S(A') = S(insert i X)` by purity!
  let A' : Finset (Fin (n + 1)) := ((insert i X).image Fin.castSucc)ᶜ
  let B' : Finset (Fin (n + 1)) := ({i} : Finset (Fin n)).image Fin.castSucc
  have hsub := vnEntropy_marginal_submod hd' (pureDensity_isDensityMatrix hΨ_unit) A' B'
  have hU : A' ∪ B' = (X.image Fin.castSucc)ᶜ := by
    ext j
    simp only [A', B', Finset.mem_union, Finset.mem_compl, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (hnot | ⟨k, rfl, rfl⟩)
      · rintro ⟨k, hkX, rfl⟩; exact hnot ⟨k, Or.inr hkX, rfl⟩
      · rintro ⟨k', hk', hkeq⟩; exact hi (Fin.castSucc_injective n hkeq ▸ hk')
    · intro hnot
      by_cases hj : j = i.castSucc
      · right; exact ⟨i, rfl, hj.symm⟩
      · left; rintro ⟨k, rfl | hkX, rfl⟩
        · exact hj rfl
        · exact hnot ⟨k, hkX, rfl⟩
  have hI : A' ∩ B' = ∅ := by
    ext j
    simp only [A', B', Finset.mem_inter, Finset.mem_compl, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro hnot ⟨k, hki, hkeq⟩
    exact hnot ⟨k, Or.inl hki, hkeq⟩
  rw [hU, hI, vnEntropy_marginal_empty (pureDensity_isDensityMatrix hΨ_unit), add_zero,
      vnEntropy_marginal_compl_of_pure, vnEntropy_marginal_compl_of_pure,
      hmarg_eq X, hmarg_eq (insert i X), hmarg_eq {i}] at hsub
  exact hsub

/-- The quantum lift `h_ρ(X) = S(ρ_X) + ∑ i ∈ X, S(ρ_{i})` of ANY `n`-register density matrix
is a genuine `Polymatroid n` (proved from first principles via SSA and Araki-Lieb). -/
noncomputable def quantumLiftPolymatroid {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    {ρ : Matrix (FullCfg d) (FullCfg d) ℂ} (hρ : IsDensityMatrix ρ) : Polymatroid n where
  val X := vnEntropy (marginal ρ X) + ∑ i ∈ X, vnEntropy (marginal ρ {i})
  empty_zero := by simp [vnEntropy_marginal_empty hρ]
  mono := by
    classical
    intro X Y hXY
    have hEq : Y = X ∪ (Y \ X) := (Finset.union_sdiff_of_subset hXY).symm
    rw [hEq]
    have hstep : ∀ T : Finset (Fin n), Disjoint X T →
        vnEntropy (marginal ρ X) + ∑ i ∈ X, vnEntropy (marginal ρ {i}) ≤
        vnEntropy (marginal ρ (X ∪ T)) + ∑ i ∈ X ∪ T, vnEntropy (marginal ρ {i}) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; rw [Finset.union_empty]
      | @insert a t ha ih =>
        intro hdisj
        have hdisj' : Disjoint X t := Disjoint.mono_right (Finset.subset_insert a t) hdisj
        have haX : a ∉ X := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a t)
        have haXt : a ∉ X ∪ t := by simp [haX, ha]
        have hu : X ∪ insert a t = insert a (X ∪ t) := by ext x; simp
        rw [hu, Finset.sum_insert haXt]
        have h1 := ih hdisj'
        have h2 := vnEntropy_marginal_araki_lieb hd hρ (X ∪ t) a
        linarith
    exact hstep (Y \ X) Finset.disjoint_sdiff
  submod := by
    classical
    intro X Y
    have hsum :
        (∑ i ∈ X ∪ Y, vnEntropy (marginal ρ {i})) + (∑ i ∈ X ∩ Y, vnEntropy (marginal ρ {i})) =
        (∑ i ∈ X, vnEntropy (marginal ρ {i})) + (∑ i ∈ Y, vnEntropy (marginal ρ {i})) :=
      Finset.sum_union_inter
    have hssa := vnEntropy_marginal_submod hd hρ X Y
    linarith

end MultiRegister

end M1Lean.Quantum
