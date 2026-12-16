module

public import M1Lean.OperatorWeylSymp
public import M1Lean.ForcingCerts1020

/-!
# M1 Theorem 1 & Corollary 1: Full Hilbert-Space Operator-Algebraic Rigidity
(`r4_cost.tex` Theorem 1, `appK_qss.tex` lines 245-294)

Proves the complete operator-algebraic rigidity of ideal quantum secret sharing schemes
and erasure-correcting codes for the Fano (`Γ_F` / `AG(3,2)`) and non-Fano (`Γ_NF` / `R_8`)
access structures over arbitrary finite-dimensional Hilbert spaces `(ℂ^D)^{⊗ 8}`, together
with `D = 2` local-unitary uniqueness of Steane's `[[7, 1, 3]]` code:

1. **`thm1_entropic_rigidity`**: Full entropic characterization of `AG(3,2)` (`D = 2^k`)
   and `R_8` (`Odd D`) pure states as local-unitary Weyl stabilizer states (both directions).
2. **`thm1_ideal_qss_rigidity`**: Arbitrary (pure or mixed) ideal QSS schemes on `(ℂ^D)^{⊗ 8}`
   are forced pure with matroid entropies and satisfy the full Theorem 1 dichotomy.
3. **`thm1_erasure_code_rigidity`**: Physical CPTP Kraus erasure-correcting codes on 7 qudits
   of dimension `D` encoding 1 qudit of dimension `D` satisfy the full Theorem 1 dichotomy.
4. **`cor1_steane_code_uniqueness`**: For `D = 2`, every 7-qubit code correcting all
   unauthorized erasures of `Γ_F` is locally unitarily equivalent to Steane's code.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators

namespace M1Lean

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-! ## 1. Global Tensor-Product Operators, Weyl Stabilizer States & Projection Cardinalities -/

section GlobalLocalOps

/-- Tensor product of local matrices `A v : Matrix (α v) (β v) ℂ` across `v : Fin n`. -/
def globalLocalOp {n : ℕ} {α β : Fin n → Type*}
    (A : ∀ v : Fin n, Matrix (α v) (β v) ℂ) :
    Matrix (∀ v : Fin n, α v) (∀ v : Fin n, β v) ℂ :=
  Matrix.of fun x y => ∏ v : Fin n, A v (x v) (y v)

/-- Subsystem tensor product of local matrices on `X : Finset (Fin n)`. -/
def subLocalOp {n : ℕ} {α β : Fin n → Type*} (X : Finset (Fin n))
    (A : ∀ v : Fin n, Matrix (α v) (β v) ℂ) :
    Matrix (∀ v : ↥X, α v.1) (∀ v : ↥X, β v.1) ℂ :=
  Matrix.of fun x y => ∏ v : ↥X, A v.1 (x v) (y v)

lemma globalLocalOp_apply {n : ℕ} {α β : Fin n → Type*}
    (A : ∀ v : Fin n, Matrix (α v) (β v) ℂ) (x : ∀ v, α v) (y : ∀ v, β v) :
    globalLocalOp A x y = ∏ v : Fin n, A v (x v) (y v) := rfl

lemma globalLocalOp_one {n : ℕ} {α : Fin n → Type*} [∀ v, DecidableEq (α v)] :
    globalLocalOp (fun v : Fin n => (1 : Matrix (α v) (α v) ℂ)) = 1 := by
  classical
  ext x y
  simp only [globalLocalOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ v : Fin n, x v ≠ y v := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨v, hv⟩
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

lemma globalLocalOp_mul {n : ℕ} {α β γ : Fin n → Type*} [∀ v, Fintype (β v)]
    (A : ∀ v : Fin n, Matrix (α v) (β v) ℂ) (B : ∀ v : Fin n, Matrix (β v) (γ v) ℂ) :
    globalLocalOp A * globalLocalOp B = globalLocalOp (fun v => A v * B v) := by
  ext x z
  simp only [Matrix.mul_apply, globalLocalOp, Matrix.of_apply]
  trans ∑ y : ∀ v : Fin n, β v, ∏ v : Fin n, A v (x v) (y v) * B v (y v) (z v)
  · exact Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib.symm
  · exact (Fintype.prod_sum (fun v yv => A v (x v) yv * B v yv (z v))).symm

lemma globalLocalOp_conjTranspose {n : ℕ} {α β : Fin n → Type*}
    (A : ∀ v : Fin n, Matrix (α v) (β v) ℂ) :
    (globalLocalOp A)ᴴ = globalLocalOp (fun v => (A v)ᴴ) := by
  ext y x
  simp [globalLocalOp, Matrix.conjTranspose_apply, star_prod]

lemma globalLocalOp_trace {n : ℕ} {α : Fin n → Type*} [∀ v, Fintype (α v)]
    (A : ∀ v : Fin n, Matrix (α v) (α v) ℂ) :
    Matrix.trace (globalLocalOp A) = ∏ v : Fin n, Matrix.trace (A v) := by
  simp only [Matrix.trace, Matrix.diag_apply, globalLocalOp, Matrix.of_apply]
  exact (Fintype.prod_sum (fun v xv => A v xv xv)).symm

lemma globalLocalOp_smul {n : ℕ} {α β : Fin n → Type*}
    (c : Fin n → ℂ) (A : ∀ v : Fin n, Matrix (α v) (β v) ℂ) :
    globalLocalOp (fun v => c v • A v) = (∏ v : Fin n, c v) • globalLocalOp A := by
  ext x y
  simp [globalLocalOp, Finset.prod_mul_distrib]

lemma subLocalOp_one {n : ℕ} {α : Fin n → Type*} [∀ v, DecidableEq (α v)] (X : Finset (Fin n)) :
    subLocalOp X (fun v : Fin n => (1 : Matrix (α v) (α v) ℂ)) = 1 := by
  classical
  ext x y
  simp only [subLocalOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ v : ↥X, x v ≠ y v := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨v, hv⟩
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

lemma subLocalOp_mul {n : ℕ} {α β γ : Fin n → Type*} [∀ v, Fintype (β v)] (X : Finset (Fin n))
    (A : ∀ v : Fin n, Matrix (α v) (β v) ℂ) (B : ∀ v : Fin n, Matrix (β v) (γ v) ℂ) :
    subLocalOp X A * subLocalOp X B = subLocalOp X (fun v => A v * B v) := by
  ext x z
  simp only [Matrix.mul_apply, subLocalOp, Matrix.of_apply]
  trans ∑ y : ∀ v : ↥X, β v.1, ∏ v : ↥X, A v.1 (x v) (y v) * B v.1 (y v) (z v)
  · exact Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib.symm
  · exact (Fintype.prod_sum (fun (v : ↥X) yv => A v.1 (x v) yv * B v.1 yv (z v))).symm

lemma subLocalOp_conjTranspose {n : ℕ} {α β : Fin n → Type*} (X : Finset (Fin n))
    (A : ∀ v : Fin n, Matrix (α v) (β v) ℂ) :
    (subLocalOp X A)ᴴ = subLocalOp X (fun v => (A v)ᴴ) := by
  ext y x
  simp [subLocalOp, Matrix.conjTranspose_apply, star_prod]

/-- Factoring `∏ v : Fin n, f v` into `(∏ v : ↥X, f v.1) * (∏ v : ↥Xᶜ, f v.1)`. -/
lemma prod_split_finset {n : ℕ} (X : Finset (Fin n)) (f : Fin n → ℂ) :
    (∏ v : Fin n, f v) = (∏ v : ↥X, f v.1) * (∏ v : ↥Xᶜ, f v.1) := by
  classical
  have h1 : (∏ v : ↥X, f v.1) = ∏ v ∈ X, f v := Finset.prod_coe_sort X f
  have h2 : (∏ v : ↥Xᶜ, f v.1) = ∏ v ∈ Xᶜ, f v := Finset.prod_coe_sort Xᶜ f
  rw [h1, h2, ← Finset.prod_union disjoint_compl_right, Finset.union_compl]

/-- Marginal of a global tensor-product operator `globalLocalOp A`:
`marginal (globalLocalOp A) X = (∏ v : ↥Xᶜ, trace (A v.1)) • subLocalOp X A`. -/
lemma marginal_globalLocalOp {n : ℕ} {d : Fin n → ℕ}
    (A : ∀ v : Fin n, Matrix (Fin (d v)) (Fin (d v)) ℂ) (X : Finset (Fin n)) :
    Quantum.marginal (d := d) (globalLocalOp A) X =
      (∏ v : ↥Xᶜ, Matrix.trace (A v.1)) • subLocalOp X A := by
  ext u1 u2
  simp only [Quantum.marginal, Quantum.ptraceRight, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
    globalLocalOp, Matrix.smul_apply, smul_eq_mul, subLocalOp]
  have hterm : ∀ w : Quantum.SubCfg d Xᶜ,
      (∏ v : Fin n, A v (Quantum.mergeCfg X u1 w v) (Quantum.mergeCfg X u2 w v)) =
      (∏ v : ↥X, A v.1 (u1 v) (u2 v)) * (∏ v : ↥Xᶜ, A v.1 (w v) (w v)) := by
    intro w
    rw [prod_split_finset X]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      simp [Quantum.mergeCfg, v.2]
    · refine Finset.prod_congr rfl fun v _ => ?_
      have hnot : v.1 ∉ X := Finset.mem_compl.mp v.2
      simp [Quantum.mergeCfg, hnot]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_comm]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply]
  exact (Fintype.prod_sum (fun (v : ↥Xᶜ) x => A v.1 x x)).symm

/-- Conjugating a density matrix by local unitaries `U v` conjugates every marginal `ρ_X`
by the local unitary `subLocalOp X U`. -/
lemma marginal_conj_globalLocalOp {n : ℕ} {d : Fin n → ℕ}
    (U : ∀ v : Fin n, Matrix (Fin (d v)) (Fin (d v)) ℂ)
    (hU : ∀ v, U v ∈ Matrix.unitaryGroup (Fin (d v)) ℂ)
    (ρ : Matrix (Quantum.FullCfg d) (Quantum.FullCfg d) ℂ) (X : Finset (Fin n)) :
    Quantum.marginal (globalLocalOp U * ρ * (globalLocalOp U)ᴴ) X =
      subLocalOp X U * Quantum.marginal ρ X * (subLocalOp X U)ᴴ := by
  have hUL : ∀ v, (U v)ᴴ * U v = 1 := fun v => by
    have h := Matrix.mem_unitaryGroup_iff'.mp (hU v); rwa [Matrix.star_eq_conjTranspose] at h
  ext u1 u2
  simp only [Quantum.marginal, Quantum.ptraceRight, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
    Matrix.mul_apply, globalLocalOp, subLocalOp, Matrix.conjTranspose_apply, star_prod]
  -- Expand LHS over `w`, `y`, `z` split by `mergeEquiv d X`:
  have hL : (∑ w : Quantum.SubCfg d Xᶜ,
      ∑ z : Quantum.FullCfg d,
        (∑ y : Quantum.FullCfg d,
          (∏ v : Fin n, U v (Quantum.mergeCfg X u1 w v) (y v)) * ρ y z) *
        (∏ v : Fin n, star (U v (Quantum.mergeCfg X u2 w v) (z v)))) =
      ∑ yX : Quantum.SubCfg d X, ∑ zX : Quantum.SubCfg d X,
        (∏ v : ↥X, U v.1 (u1 v) (yX v)) *
        (∑ yXc : Quantum.SubCfg d Xᶜ, ∑ zXc : Quantum.SubCfg d Xᶜ,
          ρ (Quantum.mergeCfg X yX yXc) (Quantum.mergeCfg X zX zXc) *
          (∑ w : Quantum.SubCfg d Xᶜ,
            (∏ v : ↥Xᶜ, star (U v.1 (w v) (zXc v)) * U v.1 (w v) (yXc v)))) *
        (∏ v : ↥X, star (U v.1 (u2 v) (zX v))) := by
    have hsplit_inner : ∀ (w : Quantum.SubCfg d Xᶜ) (y z : Quantum.FullCfg d),
        (∏ v : Fin n, U v (Quantum.mergeCfg X u1 w v) (y v)) * ρ y z *
          (∏ v : Fin n, star (U v (Quantum.mergeCfg X u2 w v) (z v))) =
        (∏ v : ↥X, U v.1 (u1 v) (y v.1)) *
        (ρ y z * (∏ v : ↥Xᶜ, star (U v.1 (w v) (z v.1)) * U v.1 (w v) (y v.1))) *
        (∏ v : ↥X, star (U v.1 (u2 v) (z v.1))) := by
      intro w y z
      rw [prod_split_finset X (fun v => U v (Quantum.mergeCfg X u1 w v) (y v)),
          prod_split_finset X (fun v => star (U v (Quantum.mergeCfg X u2 w v) (z v)))]
      have h1 : (∏ v : ↥X, U v.1 (Quantum.mergeCfg X u1 w v.1) (y v.1)) =
          ∏ v : ↥X, U v.1 (u1 v) (y v.1) :=
        Finset.prod_congr rfl fun v _ => by simp [Quantum.mergeCfg, v.2]
      have h2 : (∏ v : ↥Xᶜ, U v.1 (Quantum.mergeCfg X u1 w v.1) (y v.1)) =
          ∏ v : ↥Xᶜ, U v.1 (w v) (y v.1) :=
        Finset.prod_congr rfl fun v _ => by
          have hn : v.1 ∉ X := Finset.mem_compl.mp v.2; simp [Quantum.mergeCfg, hn]
      have h3 : (∏ v : ↥X, star (U v.1 (Quantum.mergeCfg X u2 w v.1) (z v.1))) =
          ∏ v : ↥X, star (U v.1 (u2 v) (z v.1)) :=
        Finset.prod_congr rfl fun v _ => by simp [Quantum.mergeCfg, v.2]
      have h4 : (∏ v : ↥Xᶜ, star (U v.1 (Quantum.mergeCfg X u2 w v.1) (z v.1))) =
          ∏ v : ↥Xᶜ, star (U v.1 (w v) (z v.1)) :=
        Finset.prod_congr rfl fun v _ => by
          have hn : v.1 ∉ X := Finset.mem_compl.mp v.2; simp [Quantum.mergeCfg, hn]
      rw [h1, h2, h3, h4, Finset.prod_mul_distrib]; ring
    simp_rw [Finset.sum_mul, hsplit_inner]
    trans ∑ y : Quantum.FullCfg d, ∑ z : Quantum.FullCfg d, ∑ w : Quantum.SubCfg d Xᶜ,
        (∏ v : ↥X, U v.1 (u1 v) (y v.1)) *
        (ρ y z * (∏ v : ↥Xᶜ, star (U v.1 (w v) (z v.1)) * U v.1 (w v) (y v.1))) *
        (∏ v : ↥X, star (U v.1 (u2 v) (z v.1)))
    · rw [Finset.sum_comm]
      trans ∑ z : Quantum.FullCfg d, ∑ y : Quantum.FullCfg d, ∑ w : Quantum.SubCfg d Xᶜ,
          (∏ v : ↥X, U v.1 (u1 v) (y v.1)) *
          (ρ y z * (∏ v : ↥Xᶜ, star (U v.1 (w v) (z v.1)) * U v.1 (w v) (y v.1))) *
          (∏ v : ↥X, star (U v.1 (u2 v) (z v.1)))
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    · rw [← Equiv.sum_comp (Quantum.mergeEquiv d X), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun yX _ => ?_
      trans ∑ yXc : Quantum.SubCfg d Xᶜ, ∑ zX : Quantum.SubCfg d X, ∑ zXc : Quantum.SubCfg d Xᶜ,
          ∑ w : Quantum.SubCfg d Xᶜ,
            (∏ v : ↥X, U v.1 (u1 v) (yX v)) *
            (ρ (Quantum.mergeCfg X yX yXc) (Quantum.mergeCfg X zX zXc) *
              (∏ v : ↥Xᶜ, star (U v.1 (w v) (zXc v)) * U v.1 (w v) (yXc v))) *
            (∏ v : ↥X, star (U v.1 (u2 v) (zX v)))
      · refine Finset.sum_congr rfl fun yXc _ => ?_
        rw [← Equiv.sum_comp (Quantum.mergeEquiv d X), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun zX _ => Finset.sum_congr rfl fun zXc _ =>
          Finset.sum_congr rfl fun w _ => ?_
        have hyX : ∀ v : ↥X, Quantum.mergeCfg X yX yXc v.1 = yX v := fun v => by simp [Quantum.mergeCfg, v.2]
        have hyXc : ∀ v : ↥Xᶜ, Quantum.mergeCfg X yX yXc v.1 = yXc v := fun v => by
          have hn : v.1 ∉ X := Finset.mem_compl.mp v.2; simp [Quantum.mergeCfg, hn]
        have hzX : ∀ v : ↥X, Quantum.mergeCfg X zX zXc v.1 = zX v := fun v => by simp [Quantum.mergeCfg, v.2]
        have hzXc : ∀ v : ↥Xᶜ, Quantum.mergeCfg X zX zXc v.1 = zXc v := fun v => by
          have hn : v.1 ∉ X := Finset.mem_compl.mp v.2; simp [Quantum.mergeCfg, hn]
        simp only [Quantum.mergeEquiv, Equiv.coe_fn_mk, hyX, hyXc, hzX, hzXc]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun zX _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun yXc _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun zXc _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  -- Evaluate the inner unitary orthogonality sum on `Xᶜ`:
  have horth : ∀ (yXc zXc : Quantum.SubCfg d Xᶜ),
      (∑ w : Quantum.SubCfg d Xᶜ, ∏ v : ↥Xᶜ, star (U v.1 (w v) (zXc v)) * U v.1 (w v) (yXc v)) =
      if zXc = yXc then 1 else 0 := by
    intro yXc zXc
    rw [← Fintype.prod_sum (fun (v : ↥Xᶜ) wv => star (U v.1 wv (zXc v)) * U v.1 wv (yXc v))]
    have hv_orth : ∀ v : ↥Xᶜ,
        (∑ wv : Fin (d v.1), star (U v.1 wv (zXc v)) * U v.1 wv (yXc v)) =
        if zXc v = yXc v then 1 else 0 := by
      intro v
      have h := congrFun (congrFun (hUL v.1) (zXc v)) (yXc v)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    simp_rw [hv_orth]
    by_cases heq : zXc = yXc
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      have hex : ∃ v : ↥Xᶜ, zXc v ≠ yXc v := by
        by_contra hall; push Not at hall; exact heq (funext hall)
      rcases hex with ⟨v, hv⟩
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
  rw [hL]
  simp_rw [horth]
  trans ∑ yX : Quantum.SubCfg d X, ∑ zX : Quantum.SubCfg d X,
      (∏ v : ↥X, U v.1 (u1 v) (yX v)) *
      (∑ yXc : Quantum.SubCfg d Xᶜ, ρ (Quantum.mergeCfg X yX yXc) (Quantum.mergeCfg X zX yXc)) *
      (∏ v : ↥X, star (U v.1 (u2 v) (zX v)))
  · refine Finset.sum_congr rfl fun yX _ => Finset.sum_congr rfl fun zX _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun yXc _ => ?_
    rw [Finset.sum_eq_single yXc]
    · simp
    · intro zXc _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ yXc) hm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun zX _ => ?_
    rw [Finset.sum_mul]

/-- Local unitary invariance of every marginal von Neumann entropy. -/
lemma vnEntropy_marginal_conj_globalLocalOp {n : ℕ} {d : Fin n → ℕ}
    (U : ∀ v : Fin n, Matrix (Fin (d v)) (Fin (d v)) ℂ)
    (hU : ∀ v, U v ∈ Matrix.unitaryGroup (Fin (d v)) ℂ)
    {ρ : Matrix (Quantum.FullCfg d) (Quantum.FullCfg d) ℂ}
    (_hρ : Quantum.IsDensityMatrix ρ) (X : Finset (Fin n)) :
    Quantum.vnEntropy (Quantum.marginal (globalLocalOp U * ρ * (globalLocalOp U)ᴴ) X) =
      Quantum.vnEntropy (Quantum.marginal ρ X) := by
  rw [marginal_conj_globalLocalOp U hU ρ X]
  have hsubU : subLocalOp X U ∈ Matrix.unitaryGroup (Quantum.SubCfg d X) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, subLocalOp_conjTranspose,
        subLocalOp_mul X (fun v => (U v)ᴴ) U]
    have h1 : (fun v : Fin n => (U v)ᴴ * U v) = fun _ => 1 := funext fun v => by
      have h := Matrix.mem_unitaryGroup_iff'.mp (hU v); rwa [Matrix.star_eq_conjTranspose] at h
    rw [h1, subLocalOp_one]
  exact Quantum.vnEntropy_conj_unitary ⟨subLocalOp X U, hsubU⟩

/-- Pure-state rank-1 projector uniqueness: a Hermitian idempotent of trace `1` fixing a unit
vector `Ψ` equals `pureDensity Ψ`. -/
lemma eq_pureDensity_of_proj_fix {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℂ} {Ψ : α → ℂ} (hΨ : Quantum.IsUnitVec Ψ)
    (hPh : P.IsHermitian) (hPsq : P * P = P) (hPtr : Matrix.trace P = 1)
    (hPfix : P *ᵥ Ψ = Ψ) :
    P = Quantum.pureDensity Ψ := by
  let ρ := Quantum.pureDensity Ψ
  have hPρ : P * ρ = ρ := by
    ext r c
    have hr := congrFun hPfix r
    simp only [Matrix.mul_apply, ρ, Quantum.pureDensity, Matrix.of_apply, Matrix.mulVec, dotProduct] at hr ⊢
    calc ∑ k : α, P r k * (Ψ k * star (Ψ c))
        = (∑ k : α, P r k * Ψ k) * star (Ψ c) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = Ψ r * star (Ψ c) := by rw [hr]
  have hρP : ρ * P = ρ := by
    have h1 := congrArg Matrix.conjTranspose hPρ
    have hρh : ρᴴ = ρ := (Quantum.pureDensity_isDensityMatrix hΨ).1.isHermitian.eq
    rw [Matrix.conjTranspose_mul, hPh.eq, hρh] at h1
    exact h1
  have hρsq : ρ * ρ = ρ := by
    ext r c
    simp only [Matrix.mul_apply, ρ, Quantum.pureDensity, Matrix.of_apply]
    calc ∑ k : α, Ψ r * star (Ψ k) * (Ψ k * star (Ψ c))
        = Ψ r * (∑ k : α, star (Ψ k) * Ψ k) * star (Ψ c) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = Ψ r * star (Ψ c) := by rw [hΨ, mul_one]
  let Q := P - ρ
  have hQh : Qᴴ = Q := by
    dsimp only [Q]; rw [Matrix.conjTranspose_sub, hPh.eq, (Quantum.pureDensity_isDensityMatrix hΨ).1.isHermitian.eq]
  have hQsq : Q * Q = Q := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPsq, hPρ, hρP, hρsq]
    abel
  have hQtr : Matrix.trace Q = 0 := by
    dsimp only [Q]
    rw [Matrix.trace_sub, hPtr, (Quantum.pureDensity_isDensityMatrix hΨ).2, sub_self]
  have hhs0 : Quantum.hsNormSq Q = 0 := by
    unfold Quantum.hsNormSq Quantum.hsInner
    rw [hQh, hQsq, hQtr, Complex.zero_re]
  exact sub_eq_zero.mp ((Quantum.hsNormSq_eq_zero_iff Q).mp hhs0)

/-- The 8-system matroid rank function: `ag32Rank` for `isF = true`, `r8Rank` for `isF = false`. -/
def matroidRank8 (isF : Bool) (X : Finset (Fin 8)) : ℕ :=
  if isF then Layer3.ag32Rank X else Layer3.r8Rank X

/-- Entropic characterization of an 8-party pure state realizing `AG(3,2)` (`isF = true`)
or `R_8` (`isF = false`) at local dimension `D`. -/
def HasMatroidEntropies (isF : Bool) (D : ℕ) (Ψ : (Fin 8 → Fin D) → ℂ) : Prop :=
  Quantum.IsUnitVec Ψ ∧
    ∀ X : Finset (Fin 8),
      Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) X) =
        ((2 * (matroidRank8 isF X : ℝ) - (X.card : ℝ)) * Real.log (D : ℝ))

/-- Local-unitary multi-qudit Weyl stabilizer state on `(ℂ^D)^{⊗ 8}` with uniform prime-power
local dimensions `q : Fin J → ℕ` (`∏ i, q i = D`), phase-space stabilizer subgroup
`L ≤ (Fin 8 → MultiPhase q)` of order `D^8`, and exact stabilizer-projector expansion. -/
def IsLocalUnitaryWeylStabilizerState (D : ℕ) (Ψ : (Fin 8 → Fin D) → ℂ)
    (P : (J : ℕ) → (Fin J → ℕ) → Prop) : Prop :=
  ∃ (J : ℕ) (q : Fin J → ℕ) (_ : ∀ i : Fin J, NeZero (q i)) (ζ : Fin J → ℂ)
    (T : Fin 8 → Matrix (Fin D) (OperatorRigidity.MultiIdx q) ℂ)
    (L : AddSubgroup (Fin 8 → OperatorRigidity.MultiPhase q))
    (_ : Fintype ↥L)
    (α : ↥L → ℂ),
    (∀ i : Fin J, IsPrimePow (q i)) ∧
    (∀ i : Fin J, 2 ≤ q i) ∧
    (∏ i : Fin J, q i = D) ∧
    P J q ∧
    (∀ i : Fin J, IsPrimitiveRoot (ζ i) (q i)) ∧
    (∀ v : Fin 8, (T v)ᴴ * T v = 1 ∧ T v * (T v)ᴴ = 1) ∧
    Nat.card ↥L = D ^ 8 ∧
    (∀ p : ↥L, star (α p) * α p = 1) ∧
    (∀ p : ↥L,
      (α p • globalLocalOp (fun v => T v * OperatorRigidity.multiWeyl q ζ (p.1 v) * (T v)ᴴ)) *ᵥ Ψ = Ψ) ∧
    Quantum.pureDensity Ψ =
      ((D : ℂ) ^ 8)⁻¹ •
        ∑ p : ↥L, α p • globalLocalOp (fun v => T v * OperatorRigidity.multiWeyl q ζ (p.1 v) * (T v)ᴴ)

/-- Projection homomorphism restricting `Fin 8 → V` onto a subset `Y : Finset (Fin 8)`
(zeroing coordinates outside `Y`). -/
def projSet8 {V : Type*} [AddCommGroup V] (Y : Finset (Fin 8)) :
    (Fin 8 → V) →+ (Fin 8 → V) where
  toFun f v := if v ∈ Y then f v else 0
  map_zero' := by funext v; simp
  map_add' f g := by funext v; by_cases h : v ∈ Y <;> simp [h]

/-- Step 6 bridge: for any 8-party Weyl stabilizer state whose entropies equal
`(2 * r_M(X) - |X|) * log D` (`D ≥ 2`), the stabilizer label subgroup `L` satisfies
`|pr_Y L| = (D^2)^(r_M Y)` on every subset `Y : Finset (Fin 8)`. -/
theorem weylStab_proj_card_of_entropy {isF : Bool} {D : ℕ} (hD : 2 ≤ D)
    {Ψ : (Fin 8 → Fin D) → ℂ} (hΨ : HasMatroidEntropies isF D Ψ)
    {J : ℕ} {q : Fin J → ℕ} [∀ i, NeZero (q i)] (hprod : ∏ i : Fin J, q i = D)
    {ζ : Fin J → ℂ} (hζ : ∀ i, IsPrimitiveRoot (ζ i) (q i))
    {T : Fin 8 → Matrix (Fin D) (OperatorRigidity.MultiIdx q) ℂ}
    (hT : ∀ v : Fin 8, (T v)ᴴ * T v = 1 ∧ T v * (T v)ᴴ = 1)
    {L : AddSubgroup (Fin 8 → OperatorRigidity.MultiPhase q)} [Fintype ↥L]
    (hL_card : Nat.card ↥L = D ^ 8)
    {α : ↥L → ℂ}
    (hfix : ∀ p : ↥L,
      (α p • globalLocalOp (fun v => T v * OperatorRigidity.multiWeyl q ζ (p.1 v) * (T v)ᴴ)) *ᵥ Ψ = Ψ)
    (hproj : Quantum.pureDensity Ψ =
      ((D : ℂ) ^ 8)⁻¹ •
        ∑ p : ↥L, α p • globalLocalOp (fun v => T v * OperatorRigidity.multiWeyl q ζ (p.1 v) * (T v)ᴴ)) :
    ∀ Y : Finset (Fin 8),
      Nat.card ↥(L.map (projSet8 Y)) = (D ^ 2) ^ (matroidRank8 isF Y) := by
  classical
  have hD_pos : 0 < D := by omega
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hlogD_pos : (0 : ℝ) < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  let W : ∀ v : Fin 8, OperatorRigidity.MultiPhase q → Matrix (Fin D) (Fin D) ℂ :=
    fun v p => T v * OperatorRigidity.multiWeyl q ζ p * (T v)ᴴ
  have hW_tr : ∀ (v : Fin 8) (p : OperatorRigidity.MultiPhase q),
      Matrix.trace (W v p) = if p = 0 then (D : ℂ) else 0 := by
    intro v p
    dsimp only [W]
    rw [Matrix.trace_mul_cycle, (hT v).1, Matrix.one_mul, OperatorRigidity.multiWeyl_trace q hζ p]
    have hqC : (∏ i : Fin J, (q i : ℂ)) = (D : ℂ) := by exact_mod_cast hprod
    rw [hqC]
  let S : ↥L → Matrix (Fin 8 → Fin D) (Fin 8 → Fin D) ℂ :=
    fun p => α p • globalLocalOp (fun v => W v (p.1 v))
  -- Multiplicativity `S p1 * S p2 = S (p1 + p2)` forced by fixing `Ψ ≠ 0`:
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0; have := hΨ.1; simp [Quantum.IsUnitVec, h0] at this
  have hS_mul : ∀ p1 p2 : ↥L, S p1 * S p2 = S (p1 + p2) := by
    intro p1 p2
    have hW_mul : ∀ (v : Fin 8) (a b : OperatorRigidity.MultiPhase q),
        ∃ c : ℂ, W v a * W v b = c • W v (a + b) := by
      intro v a b
      refine ⟨∏ i : Fin J, ((ζ i) ^ (a i).2.val) ^ (-(b i).1).val, ?_⟩
      dsimp only [W]
      calc T v * OperatorRigidity.multiWeyl q ζ a * (T v)ᴴ *
            (T v * OperatorRigidity.multiWeyl q ζ b * (T v)ᴴ)
          = T v * (OperatorRigidity.multiWeyl q ζ a * ((T v)ᴴ * T v) *
              OperatorRigidity.multiWeyl q ζ b) * (T v)ᴴ := by simp only [Matrix.mul_assoc]
        _ = T v * (OperatorRigidity.multiWeyl q ζ a * OperatorRigidity.multiWeyl q ζ b) * (T v)ᴴ := by
            rw [(hT v).1, Matrix.mul_one]
        _ = _ := by
            rw [OperatorRigidity.multiWeyl_mul q hζ a b, Matrix.mul_smul, Matrix.smul_mul]
    choose μ hμ using hW_mul
    have hprod_eq : S p1 * S p2 =
        (α p1 * α p2 * (∏ v : Fin 8, μ v (p1.1 v) (p2.1 v))) •
          globalLocalOp (fun v => W v ((p1 + p2).1 v)) := by
      dsimp only [S]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, globalLocalOp_mul]
      have hfun : (fun v : Fin 8 => W v (p1.1 v) * W v (p2.1 v)) =
          fun v => μ v (p1.1 v) (p2.1 v) • W v ((p1 + p2).1 v) := funext fun v => hμ v (p1.1 v) (p2.1 v)
      rw [hfun, globalLocalOp_smul, smul_smul]
    have hact1 : (S p1 * S p2) *ᵥ Ψ = Ψ := by
      rw [← Matrix.mulVec_mulVec, hfix p2, hfix p1]
    have hact2 : S (p1 + p2) *ᵥ Ψ = Ψ := hfix (p1 + p2)
    have hα_ne : α (p1 + p2) ≠ 0 := by
      intro h0
      have h1 := hfix (p1 + p2)
      simp [h0] at h1
      exact hΨ_ne h1.symm
    have hscalar_eq : α p1 * α p2 * (∏ v : Fin 8, μ v (p1.1 v) (p2.1 v)) = α (p1 + p2) := by
      have h1 : (α p1 * α p2 * (∏ v : Fin 8, μ v (p1.1 v) (p2.1 v))) •
          (globalLocalOp (fun v => W v ((p1 + p2).1 v)) *ᵥ Ψ) =
          α (p1 + p2) • (globalLocalOp (fun v => W v ((p1 + p2).1 v)) *ᵥ Ψ) := by
        calc (α p1 * α p2 * (∏ v : Fin 8, μ v (p1.1 v) (p2.1 v))) •
              (globalLocalOp (fun v => W v ((p1 + p2).1 v)) *ᵥ Ψ)
            = (S p1 * S p2) *ᵥ Ψ := by rw [hprod_eq, Matrix.smul_mulVec]
          _ = Ψ := hact1
          _ = S (p1 + p2) *ᵥ Ψ := hact2.symm
          _ = α (p1 + p2) • (globalLocalOp (fun v => W v ((p1 + p2).1 v)) *ᵥ Ψ) := by
              dsimp only [S]; rw [Matrix.smul_mulVec]
      have hvec_ne : globalLocalOp (fun v => W v ((p1 + p2).1 v)) *ᵥ Ψ ≠ 0 := by
        intro h0
        have h2 := hfix (p1 + p2)
        rw [Matrix.smul_mulVec, h0, smul_zero] at h2
        exact hΨ_ne h2.symm
      have hsub : ((α p1 * α p2 * (∏ v : Fin 8, μ v (p1.1 v) (p2.1 v))) - α (p1 + p2)) •
          (globalLocalOp (fun v => W v ((p1 + p2).1 v)) *ᵥ Ψ) = 0 := by
        rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hvec_ne)
    rw [hprod_eq, hscalar_eq]
  -- Now prove the cardinality identity for every `Y : Finset (Fin 8)` via `X = Yᶜ`:
  intro Y
  let X : Finset (Fin 8) := Yᶜ
  have hXc : Xᶜ = Y := compl_compl Y
  let prY : ↥L →+ (Fin 8 → OperatorRigidity.MultiPhase q) := (projSet8 Y).comp L.subtype
  have hprY_range : prY.range = L.map (projSet8 Y) := by
    ext x; simp [prY, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  have hcard_mul : Nat.card ↥L = Nat.card ↥prY.range * Nat.card ↥prY.ker := by
    have heq1 : Nat.card (↥L ⧸ prY.ker) = Nat.card ↥prY.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange prY).toEquiv
    have heq2 : Nat.card ↥L = Nat.card (↥L ⧸ prY.ker) * Nat.card ↥prY.ker := by
      have h := AddSubgroup.card_mul_index prY.ker
      have hind : prY.ker.index = Nat.card (↥L ⧸ prY.ker) := rfl
      rw [hind, mul_comm] at h
      exact h.symm
    rw [heq2, heq1]
  -- Compute `marginal (pureDensity Ψ) X`:
  let subS : ↥prY.ker → Matrix (Quantum.SubCfg (fun _ : Fin 8 => D) X)
      (Quantum.SubCfg (fun _ : Fin 8 => D) X) ℂ :=
    fun p => α p.1 • subLocalOp X (fun v => W v (p.1.1 v))
  have hmarg : Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) X =
      ((D : ℂ) ^ X.card)⁻¹ • ∑ p : ↥prY.ker, subS p := by
    have hlin : Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) X =
        ((D : ℂ) ^ 8)⁻¹ • ∑ p : ↥L,
          α p • Quantum.marginal (d := fun _ : Fin 8 => D) (globalLocalOp (fun v => W v (p.1 v))) X := by
      rw [hproj]
      ext u1 u2
      simp only [Quantum.marginal, Quantum.ptraceRight, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hlin]
    have hterm : ∀ p : ↥L,
        α p • Quantum.marginal (d := fun _ : Fin 8 => D) (globalLocalOp (fun v => W v (p.1 v))) X =
        if p ∈ prY.ker then ((D : ℂ) ^ Y.card) • (α p • subLocalOp X (fun v => W v (p.1 v))) else 0 := by
      intro p
      rw [marginal_globalLocalOp (fun v => W v (p.1 v)) X]
      simp_rw [hW_tr]
      by_cases hp : p ∈ prY.ker
      · simp only [hp, ↓reduceIte]
        have hp0 : ∀ v : ↥Xᶜ, p.1 v.1 = 0 := fun v => by
          have hvY : v.1 ∈ Y := hXc ▸ v.2
          have h := congrFun hp v.1
          simpa [prY, projSet8, hvY] using h
        have hprodD : (∏ v : ↥Xᶜ, if p.1 v.1 = 0 then (D : ℂ) else 0) = (D : ℂ) ^ Y.card := by
          trans ∏ _v : ↥Xᶜ, (D : ℂ)
          · exact Finset.prod_congr rfl fun v _ => by simp [hp0 v]
          · rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hXc]
        rw [hprodD, smul_smul, smul_smul, mul_comm]
      · simp only [hp, ↓reduceIte]
        have hex : ∃ v : ↥Xᶜ, p.1 v.1 ≠ 0 := by
          by_contra hall; push Not at hall
          apply hp
          funext v
          by_cases hv : v ∈ Y
          · have hvXc : v ∈ Xᶜ := hXc.symm ▸ hv
            simpa [prY, projSet8, hv] using hall ⟨v, hvXc⟩
          · simp [prY, projSet8, hv]
        rcases hex with ⟨v, hv⟩
        have hprod0 : (∏ w : ↥Xᶜ, if p.1 w.1 = 0 then (D : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
        rw [hprod0, zero_smul, smul_zero]
    simp_rw [hterm]
    have hsum_ker : (∑ p : ↥L, if p ∈ prY.ker then
        ((D : ℂ) ^ Y.card) • (α p • subLocalOp X (fun v => W v (p.1 v))) else 0) =
        ((D : ℂ) ^ Y.card) • ∑ p : ↥prY.ker, subS p := by
      rw [Finset.smul_sum]
      trans ∑ p ∈ (Finset.univ : Finset ↥L).filter (fun p => p ∈ prY.ker),
          ((D : ℂ) ^ Y.card) • (α p • subLocalOp X (fun v => W v (p.1 v)))
      · rw [Finset.sum_filter]
      · exact Finset.sum_subtype (p := fun p : ↥L => p ∈ prY.ker)
          ((Finset.univ : Finset ↥L).filter (fun p => p ∈ prY.ker))
          (fun p => by simp)
          (fun p => ((D : ℂ) ^ Y.card) • (α p • subLocalOp X (fun v => W v (p.1 v))))
    rw [hsum_ker, smul_smul]
    congr 1
    have hcard_add : X.card + Y.card = 8 := by
      have := Finset.card_add_card_compl X
      rw [hXc, Fintype.card_fin] at this
      exact this
    have hpow : (D : ℂ) ^ 8 = (D : ℂ) ^ X.card * (D : ℂ) ^ Y.card := by
      rw [← pow_add, hcard_add]
    rw [hpow, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hD_ne), mul_one]
  -- Multiplicativity of `subS` on `prY.ker` (follows from `hS_mul` since outside `X` every `W v 0 = 1`):
  have hsubS_mul : ∀ p1 p2 : ↥prY.ker, subS p1 * subS p2 = subS (p1 + p2) := by
    intro p1 p2
    have hW0 : ∀ v : Fin 8, W v 0 = 1 := fun v => by
      dsimp only [W]; rw [OperatorRigidity.multiWeyl_zero, Matrix.mul_one, (hT v).2]
    have hS12 := hS_mul p1.1 p2.1
    -- Restrict `S p1 * S p2 = S (p1 + p2)` to `X` by fixing `w0 : SubCfg Xᶜ := 0`:
    let w0 : Quantum.SubCfg (fun _ : Fin 8 => D) Xᶜ := fun _ => ⟨0, hD_pos⟩
    have hS_eval : ∀ (p : ↥prY.ker) (u1 u2 : Quantum.SubCfg (fun _ : Fin 8 => D) X),
        S p.1 (Quantum.mergeCfg X u1 w0) (Quantum.mergeCfg X u2 w0) = subS p u1 u2 := by
      intro p u1 u2
      dsimp only [S, subS]
      simp only [Matrix.smul_apply, smul_eq_mul, globalLocalOp, subLocalOp, Matrix.of_apply]
      congr 1
      rw [prod_split_finset X]
      have h1 : (∏ v : ↥X, W v.1 (p.1.1 v.1) (Quantum.mergeCfg X u1 w0 v.1) (Quantum.mergeCfg X u2 w0 v.1)) =
          ∏ v : ↥X, W v.1 (p.1.1 v.1) (u1 v) (u2 v) :=
        Finset.prod_congr rfl fun v _ => by simp [Quantum.mergeCfg, v.2]
      have h2 : (∏ v : ↥Xᶜ, W v.1 (p.1.1 v.1) (Quantum.mergeCfg X u1 w0 v.1) (Quantum.mergeCfg X u2 w0 v.1)) = 1 :=
        Finset.prod_eq_one fun v _ => by
          have hvY : v.1 ∈ Y := hXc ▸ v.2
          have hp0 : p.1.1 v.1 = 0 := by simpa [prY, projSet8, hvY] using congrFun p.2 v.1
          have hnot : v.1 ∉ X := Finset.mem_compl.mp v.2
          simp [Quantum.mergeCfg, hnot, hp0, hW0]
      rw [h1, h2, mul_one]
    ext u1 u2
    have hprod_entry := congrFun (congrFun hS12 (Quantum.mergeCfg X u1 w0)) (Quantum.mergeCfg X u2 w0)
    change (S p1.1 * S p2.1) (Quantum.mergeCfg X u1 w0) (Quantum.mergeCfg X u2 w0) =
      S (p1 + p2).1 (Quantum.mergeCfg X u1 w0) (Quantum.mergeCfg X u2 w0) at hprod_entry
    rw [hS_eval (p1 + p2) u1 u2] at hprod_entry
    rw [← hprod_entry]
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp (Quantum.mergeEquiv (fun _ : Fin 8 => D) X), Fintype.sum_prod_type]
    symm
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single w0]
    · simp only [Quantum.mergeEquiv, Equiv.coe_fn_mk, hS_eval p1 u1 u, hS_eval p2 u u2]
    · intro w _ hne
      have hex : ∃ v : ↥Xᶜ, w v ≠ w0 v := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨v, hv⟩
      have hvY : v.1 ∈ Y := hXc ▸ v.2
      have hp0 : p1.1.1 v.1 = 0 := by simpa [prY, projSet8, hvY] using congrFun p1.2 v.1
      have hnot : v.1 ∉ X := Finset.mem_compl.mp v.2
      have hzero : S p1.1 (Quantum.mergeCfg X u1 w0) (Quantum.mergeCfg X u w) = 0 := by
        dsimp only [S]
        simp only [Matrix.smul_apply, smul_eq_mul, globalLocalOp, Matrix.of_apply]
        have hfac0 : (∏ j : Fin 8, W j (p1.1.1 j) (Quantum.mergeCfg X u1 w0 j) (Quantum.mergeCfg X u w j)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ v.1) ?_
          simp [Quantum.mergeCfg, hnot, hp0, hW0, Ne.symm hv]
        rw [hfac0, mul_zero]
      simp only [Quantum.mergeEquiv, Equiv.coe_fn_mk, hzero, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ w0) hm
  -- Hence `(marginal (pureDensity Ψ) X) ^ 2 = (|prY.ker| / D^|X|) • marginal (pureDensity Ψ) X`:
  let ρX := Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) X
  have hsq : ρX * ρX = (((Nat.card ↥prY.ker : ℝ) / ((D : ℝ) ^ X.card) : ℝ) : ℂ) • ρX := by
    have hsum_sq : (∑ p : ↥prY.ker, subS p) * (∑ p : ↥prY.ker, subS p) =
        (Nat.card ↥prY.ker : ℂ) • ∑ p : ↥prY.ker, subS p := by
      rw [Matrix.sum_mul]
      trans ∑ p1 : ↥prY.ker, ∑ p2 : ↥prY.ker, subS (p1 + p2)
      · refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Matrix.mul_sum]
        exact Finset.sum_congr rfl fun p2 _ => hsubS_mul p1 p2
      · have hshift : ∀ p1 : ↥prY.ker, (∑ p2 : ↥prY.ker, subS (p1 + p2)) = ∑ p : ↥prY.ker, subS p :=
          fun p1 => Equiv.sum_comp (Equiv.addLeft p1) subS
        simp_rw [hshift, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
          Nat.card_eq_fintype_card]
    dsimp only [ρX]
    rw [hmarg, Matrix.smul_mul, Matrix.mul_smul, hsum_sq, smul_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  -- Compute entropy via `vnEntropy_of_sq_eq` and equate with `(2 * r_M Y - |Y|) * log D`:
  have hker_pos : (0 : ℝ) < (Nat.card ↥prY.ker : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hDX_pos : (0 : ℝ) < (D : ℝ) ^ X.card := pow_pos (Nat.cast_pos.mpr hD_pos) _
  have hc_pos : (0 : ℝ) < (Nat.card ↥prY.ker : ℝ) / (D : ℝ) ^ X.card := div_pos hker_pos hDX_pos
  have hS_ker : Quantum.vnEntropy ρX = -Real.log ((Nat.card ↥prY.ker : ℝ) / (D : ℝ) ^ X.card) :=
    Quantum.vnEntropy_of_sq_eq (Quantum.marginal_isDensityMatrix (Quantum.pureDensity_isDensityMatrix hΨ.1) X)
      hc_pos hsq
  have hS_Y : Quantum.vnEntropy ρX = ((2 * (matroidRank8 isF Y : ℝ) - (Y.card : ℝ)) * Real.log (D : ℝ)) := by
    have hcompl := Quantum.vnEntropy_marginal_compl_of_pure (d := fun _ : Fin 8 => D) Ψ X
    rw [hXc] at hcompl
    rw [← hcompl]
    exact hΨ.2 Y
  have hcard_add : X.card + Y.card = 8 := by
    have := Finset.card_add_card_compl X
    rw [hXc, Fintype.card_fin] at this
    exact this
  have hrange_pos : (0 : ℝ) < (Nat.card ↥prY.range : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hDY_pos : (0 : ℝ) < (D : ℝ) ^ Y.card := pow_pos (Nat.cast_pos.mpr hD_pos) _
  have hratio : ((D : ℝ) ^ X.card) / (Nat.card ↥prY.ker : ℝ) =
      (Nat.card ↥prY.range : ℝ) / (D : ℝ) ^ Y.card := by
    have hmulR : (D : ℝ) ^ 8 = (Nat.card ↥prY.range : ℝ) * (Nat.card ↥prY.ker : ℝ) := by
      exact_mod_cast hL_card.symm.trans hcard_mul
    have hpowR : (D : ℝ) ^ 8 = (D : ℝ) ^ X.card * (D : ℝ) ^ Y.card := by
      rw [← pow_add, hcard_add]
    field_simp [hker_pos.ne', hDY_pos.ne']
    linarith
  have hlog_eq : Real.log (Nat.card ↥prY.range : ℝ) = Real.log (((D ^ 2) ^ (matroidRank8 isF Y) : ℕ) : ℝ) := by
    have h1 : Real.log ((D : ℝ) ^ X.card / (Nat.card ↥prY.ker : ℝ)) =
        (2 * (matroidRank8 isF Y : ℝ) - (Y.card : ℝ)) * Real.log (D : ℝ) := by
      rw [Real.log_div hDX_pos.ne' hker_pos.ne', ← neg_sub, ← Real.log_div hker_pos.ne' hDX_pos.ne',
          ← hS_ker, hS_Y]
    rw [hratio, Real.log_div hrange_pos.ne' hDY_pos.ne', Real.log_pow] at h1
    have h2 : Real.log (Nat.card ↥prY.range : ℝ) = 2 * (matroidRank8 isF Y : ℝ) * Real.log (D : ℝ) := by
      linarith
    rw [h2]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast; ring
  have hnat_pos : (0 : ℝ) < (((D ^ 2) ^ (matroidRank8 isF Y) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos (pow_pos hD_pos 2) _)
  have hreal_eq : (Nat.card ↥prY.range : ℝ) = (((D ^ 2) ^ (matroidRank8 isF Y) : ℕ) : ℝ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr hrange_pos) (Set.mem_Ioi.mpr hnat_pos) hlog_eq
  rw [← hprY_range]
  exact_mod_cast hreal_eq

end GlobalLocalOps

/-! ## 2. Forward Rigidity: Steps 1-6 (M1 Supplementary Note 10, `appK_qss.tex` L252-275) -/

section ForwardRigidity

/-- Reduced entropic properties `(A)` and `(B)` on `R_8` (shared by both `AG(3,2)` and `R_8`!). -/
structure CommonEntropicHyp (D : ℕ) (Ψ : (Fin 8 → Fin D) → ℂ) : Prop where
  unit : Quantum.IsUnitVec Ψ
  propA : ∀ X : Finset (Fin 8), X.card ≤ 3 →
    Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) X) =
      (X.card : ℝ) * Real.log (D : ℝ)
  propB : ∀ Pl ∈ Layer3.r8Planes,
    Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) Pl) =
      2 * Real.log (D : ℝ)

lemma commonEntropicHyp_of_hasMatroidEntropies {isF : Bool} {D : ℕ}
    {Ψ : (Fin 8 → Fin D) → ℂ} (hΨ : HasMatroidEntropies isF D Ψ) :
    CommonEntropicHyp D Ψ where
  unit := hΨ.1
  propA X hX := by
    rw [hΨ.2 X]
    have hrk : matroidRank8 isF X = X.card := by
      unfold matroidRank8
      cases isF
      · exact Layer3.propA_indep_le3.2 X hX
      · exact Layer3.propA_indep_le3.1 X hX
    rw [hrk]; ring
  propB Pl hPl := by
    rw [hΨ.2 Pl]
    have hcard4 : Pl.card = 4 := by
      have hall : ∀ P ∈ Layer3.r8Planes, P.card = 4 := by decide
      exact hall Pl hPl
    have hrk : matroidRank8 isF Pl = 3 := by
      have hsub : Pl ∈ Layer3.ag32Planes := (List.mem_filter.mp hPl).1
      unfold matroidRank8
      cases isF
      · simp [Layer3.r8Rank, hcard4, hPl]
      · simp [Layer3.ag32Rank, hcard4, hsub]
    rw [hrk, hcard4]; norm_num

/-- A 4-pair partition of `Fin 8` whose pairwise unions all lie in `r8Planes`. -/
structure GoodPairPartition where
  e : Fin 4 × Fin 2 ≃ Fin 8
  planes_mem : ∀ r s : Fin 4, r ≠ s →
    ({e (r, 0), e (r, 1), e (s, 0), e (s, 1)} : Finset (Fin 8)) ∈ Layer3.r8Planes

/-- Unitary basis `A : Fin 4 → Fin (D^2) → U(D)` produced by Step 1 for a `GoodPairPartition`. -/
structure Step1Basis {D : ℕ} (P : GoodPairPartition) (Ψ : (Fin 8 → Fin D) → ℂ) where
  A : Fin 4 → Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ
  unitary : ∀ r j, A r j ∈ Matrix.unitaryGroup (Fin D) ℂ
  hs_orth : ∀ r j k, Matrix.trace ((A r j)ᴴ * A r k) = if j = k then (D : ℂ) else 0
  ghz_exp : ∀ x : Fin 8 → Fin D,
    Ψ x = ((D : ℂ) ^ 3)⁻¹ * ∑ j : Fin (D ^ 2), ∏ r : Fin 4, A r j (x (P.e (r, 0))) (x (P.e (r, 1)))
  prod_unique : ∀ r s : Fin 4, r ≠ s →
    ∀ u v : (Fin D × Fin D) → ℂ, u ≠ 0 → v ≠ 0 →
      (∀ p q : Fin D × Fin D,
        (∑ j : Fin (D ^ 2),
          (∑ p' : Fin D × Fin D, ∑ q' : Fin D × Fin D,
            star ((D : ℂ)⁻¹ * A r j p'.1 p'.2 * A s j q'.1 q'.2) * (u p' * v q')) *
          ((D : ℂ)⁻¹ * A r j p.1 p.2 * A s j q.1 q.2)) = u p * v q) →
      ∃ j : Fin (D ^ 2), ∃ α β : ℂ,
        (∀ p : Fin D × Fin D, u p = α * A r j p.1 p.2) ∧
        (∀ q : Fin D × Fin D, v q = β * A s j q.1 q.2)

/-- Reindexing equivalence `(Fin 4 → Fin (D^2)) ≃ (Fin 8 → Fin D)` induced by `P : GoodPairPartition`. -/
private def pairCfgEquiv (D : ℕ) (P : GoodPairPartition) :
    (Fin 4 → Fin (D ^ 2)) ≃ (Fin 8 → Fin D) :=
  let eSq : Fin D × Fin D ≃ Fin (D ^ 2) :=
    finProdFinEquiv.trans (finCongr (sq D).symm)
  { toFun := fun f v =>
      let rp := P.e.symm v
      let ab := eSq.symm (f rp.1)
      if rp.2 = 0 then ab.1 else ab.2
    invFun := fun x r => eSq (x (P.e (r, 0)), x (P.e (r, 1)))
    left_inv := fun f => by
      funext r
      have h0 : P.e.symm (P.e (r, 0)) = (r, 0) := P.e.symm_apply_apply (r, 0)
      have h1 : P.e.symm (P.e (r, 1)) = (r, 1) := P.e.symm_apply_apply (r, 1)
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [h0, h1, ↓reduceIte, hne, Prod.mk.eta, Equiv.apply_symm_apply]
    right_inv := fun x => by
      funext v
      rcases h : P.e.symm v with ⟨r, b⟩
      have hv : P.e (r, b) = v := by rw [← h, P.e.apply_symm_apply]
      have hne : (1 : Fin 2) ≠ 0 := by decide
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases hb with rfl | rfl
      · simp [h, hv]
      · simp [h, hv, hne] }

/-- **Step 1 (`step1_good_dir_unitary_basis`, `appK_qss.tex` L252)**:
Every `GoodPairPartition` decomposes `Ψ` into a 4-party GHZ state of local dimension `D^2`
whose local pair basis vectors are maximally entangled (`A r j ∈ U(D)` HS-orthogonal). -/
theorem step1_good_dir_unitary_basis {D : ℕ} (hD : 2 ≤ D)
    {Ψ : (Fin 8 → Fin D) → ℂ} (hΨ : CommonEntropicHyp D Ψ) (P : GoodPairPartition) :
    Nonempty (Step1Basis P Ψ) := by
  classical
  have hD_pos : 0 < D := by omega
  have hD2_pos : 0 < D ^ 2 := pow_pos hD_pos 2
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hsqrtD_ne : (Real.sqrt (D : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hD_pos))
  have hsqrtD_sq : (Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) = (D : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg D)
  let eSq : Fin D × Fin D ≃ Fin (D ^ 2) := finProdFinEquiv.trans (finCongr (sq D).symm)
  let eCfg := pairCfgEquiv D P
  let Ψ4 : (Fin 4 → Fin (D ^ 2)) → ℂ := fun f => Ψ (eCfg f)
  have hΨ4_unit : Quantum.IsUnitVec Ψ4 := by
    unfold Quantum.IsUnitVec
    rw [Equiv.sum_comp eCfg (fun x => star (Ψ x) * Ψ x)]
    exact hΨ.unit
  -- Match marginals of `Ψ4` on `S ⊆ Fin 4` with marginals of `Ψ` on `S8 := image of S × Fin 2`:
  have hmarg_S : ∀ S : Finset (Fin 4),
      let S8 : Finset (Fin 8) := (S ×ˢ (Finset.univ : Finset (Fin 2))).image P.e
      Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 4 => D ^ 2) (Quantum.pureDensity Ψ4) S) =
        Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) S8) := by
    intro S
    let S8 : Finset (Fin 8) := (S ×ˢ (Finset.univ : Finset (Fin 2))).image P.e
    have hmem_S8 : ∀ v : Fin 8, v ∈ S8 ↔ (P.e.symm v).1 ∈ S := by
      intro v
      simp only [S8, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨r, b⟩, hr, rfl⟩; simpa using hr
      · intro hr; exact ⟨P.e.symm v, hr, P.e.apply_symm_apply v⟩
    let eSub : Quantum.SubCfg (fun _ : Fin 4 => D ^ 2) S ≃
        Quantum.SubCfg (fun _ : Fin 8 => D) S8 :=
      { toFun := fun u v =>
          let rp := P.e.symm v.1
          let ab := eSq.symm (u ⟨rp.1, (hmem_S8 v.1).mp v.2⟩)
          if rp.2 = 0 then ab.1 else ab.2
        invFun := fun u r =>
          eSq (u ⟨P.e (r.1, 0), (hmem_S8 _).mpr (by simp [r.2])⟩,
               u ⟨P.e (r.1, 1), (hmem_S8 _).mpr (by simp [r.2])⟩)
        left_inv := fun u => by
          funext ⟨r, hr⟩
          have h0 : P.e.symm (P.e (r, 0)) = (r, 0) := P.e.symm_apply_apply (r, 0)
          have h1 : P.e.symm (P.e (r, 1)) = (r, 1) := P.e.symm_apply_apply (r, 1)
          have hne : (1 : Fin 2) ≠ 0 := by decide
          have hu_eq : ∀ (x : Fin 4) (hx : x ∈ S), x = r → u ⟨x, hx⟩ = u ⟨r, hr⟩ := by
            rintro _ _ rfl; rfl
          dsimp only
          simp only [h0, h1, ↓reduceIte, hne]
          rw [hu_eq _ _ (congrArg Prod.fst h0), hu_eq _ _ (congrArg Prod.fst h1), Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun u => by
          funext ⟨v, hv⟩
          rcases h : P.e.symm v with ⟨r, b⟩
          have hveq : P.e (r, b) = v := by rw [← h, P.e.apply_symm_apply]
          have hne : (1 : Fin 2) ≠ 0 := by decide
          have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
          dsimp only
          rcases hb with rfl | rfl
          · simp only [h, ↓reduceIte, Equiv.symm_apply_apply]
            exact congrArg u (Subtype.ext (by dsimp only; rw [h]; exact hveq))
          · simp only [h, hne, ↓reduceIte, Equiv.symm_apply_apply]
            exact congrArg u (Subtype.ext (by dsimp only; rw [h]; exact hveq)) }
    let eSubC : Quantum.SubCfg (fun _ : Fin 4 => D ^ 2) Sᶜ ≃
        Quantum.SubCfg (fun _ : Fin 8 => D) S8ᶜ :=
      { toFun := fun w v =>
          let rp := P.e.symm v.1
          let ab := eSq.symm (w ⟨rp.1, by
            rw [Finset.mem_compl]; intro h; exact Finset.mem_compl.mp v.2 ((hmem_S8 v.1).mpr h)⟩)
          if rp.2 = 0 then ab.1 else ab.2
        invFun := fun w r =>
          eSq (w ⟨P.e (r.1, 0), by
                rw [Finset.mem_compl]; intro h
                exact Finset.mem_compl.mp r.2 (by simpa using (hmem_S8 _).mp h)⟩,
               w ⟨P.e (r.1, 1), by
                rw [Finset.mem_compl]; intro h
                exact Finset.mem_compl.mp r.2 (by simpa using (hmem_S8 _).mp h)⟩)
        left_inv := fun w => by
          funext ⟨r, hr⟩
          have h0 : P.e.symm (P.e (r, 0)) = (r, 0) := P.e.symm_apply_apply (r, 0)
          have h1 : P.e.symm (P.e (r, 1)) = (r, 1) := P.e.symm_apply_apply (r, 1)
          have hne : (1 : Fin 2) ≠ 0 := by decide
          have hw_eq : ∀ (x : Fin 4) (hx : x ∈ Sᶜ), x = r → w ⟨x, hx⟩ = w ⟨r, hr⟩ := by
            rintro _ _ rfl; rfl
          dsimp only
          simp only [h0, h1, ↓reduceIte, hne]
          rw [hw_eq _ _ (congrArg Prod.fst h0), hw_eq _ _ (congrArg Prod.fst h1), Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun w => by
          funext ⟨v, hv⟩
          rcases h : P.e.symm v with ⟨r, b⟩
          have hveq : P.e (r, b) = v := by rw [← h, P.e.apply_symm_apply]
          have hne : (1 : Fin 2) ≠ 0 := by decide
          have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
          dsimp only
          rcases hb with rfl | rfl
          · simp only [h, ↓reduceIte, Equiv.symm_apply_apply]
            exact congrArg w (Subtype.ext (by dsimp only; rw [h]; exact hveq))
          · simp only [h, hne, ↓reduceIte, Equiv.symm_apply_apply]
            exact congrArg w (Subtype.ext (by dsimp only; rw [h]; exact hveq)) }
    have hmat : Quantum.marginal (d := fun _ : Fin 4 => D ^ 2) (Quantum.pureDensity Ψ4) S =
        Matrix.reindex eSub.symm eSub.symm
          (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) S8) := by
      ext u1 u2
      simp only [Quantum.marginal, Quantum.ptraceRight, Quantum.pureDensity, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.mergeEquiv, Equiv.symm_symm,
        Equiv.coe_fn_mk, Ψ4]
      rw [← Equiv.sum_comp eSubC.symm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcfg : ∀ u : Quantum.SubCfg (fun _ : Fin 4 => D ^ 2) S,
          eCfg (Quantum.mergeCfg S u (eSubC.symm w)) = Quantum.mergeCfg S8 (eSub u) w := by
        intro u; funext v
        by_cases hv : v ∈ S8
        · have hr : (P.e.symm v).1 ∈ S := (hmem_S8 v).mp hv
          simp only [eCfg, pairCfgEquiv, Equiv.coe_fn_mk, Quantum.mergeCfg, hv, hr, ↓reduceDIte, eSub]
          rfl
        · have hr : (P.e.symm v).1 ∉ S := fun h => hv ((hmem_S8 v).mpr h)
          rcases h : P.e.symm v with ⟨r, b⟩
          have hveq : P.e (r, b) = v := by rw [← h, P.e.apply_symm_apply]
          have hne : (1 : Fin 2) ≠ 0 := by decide
          have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
          simp only [eCfg, pairCfgEquiv, Equiv.coe_fn_mk, Quantum.mergeCfg, hv, hr, ↓reduceDIte, eSubC,
            Equiv.coe_fn_symm_mk]
          change (if (P.e.symm v).2 = 0 then
              (eSq.symm (eSq (w ⟨P.e ((P.e.symm v).1, 0), _⟩, w ⟨P.e ((P.e.symm v).1, 1), _⟩))).1
            else
              (eSq.symm (eSq (w ⟨P.e ((P.e.symm v).1, 0), _⟩, w ⟨P.e ((P.e.symm v).1, 1), _⟩))).2) = w ⟨v, _⟩
          rw [Equiv.symm_apply_apply]
          rcases hb with rfl | rfl
          · simp only [h, ↓reduceIte]; exact congrArg w (Subtype.ext (by dsimp only; rw [h]; exact hveq))
          · simp only [h, hne, ↓reduceIte]; exact congrArg w (Subtype.ext (by dsimp only; rw [h]; exact hveq))
      rw [hcfg u1, hcfg u2]
    rw [hmat, Quantum.vnEntropy_reindex]
  have hS1 : ∀ i : Fin 4,
      Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 4 => D ^ 2) (Quantum.pureDensity Ψ4) {i}) =
        Real.log ((D ^ 2 : ℕ) : ℝ) := by
    intro i
    rw [hmarg_S {i}]
    have hcard : ((({i} : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 2))).image P.e).card = 2 := by
      rw [Finset.card_image_of_injective _ P.e.injective, Finset.card_product, Finset.card_singleton,
          Finset.card_univ, Fintype.card_fin]
    rw [hΨ.propA _ (by omega), hcard]
    push_cast; rw [Real.log_pow]; ring
  have hS2 : ∀ i j : Fin 4, i ≠ j →
      Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 4 => D ^ 2) (Quantum.pureDensity Ψ4) {i, j}) =
        Real.log ((D ^ 2 : ℕ) : ℝ) := by
    intro i j hij
    rw [hmarg_S {i, j}]
    have hset : (({i, j} : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 2))).image P.e =
        {P.e (i, 0), P.e (i, 1), P.e (j, 0), P.e (j, 1)} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨r, b⟩, rfl | rfl, rfl⟩
        · have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
          rcases hb with rfl | rfl <;> simp
        · have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
          rcases hb with rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨(i, 0), Or.inl rfl, rfl⟩
        · exact ⟨(i, 1), Or.inl rfl, rfl⟩
        · exact ⟨(j, 0), Or.inr rfl, rfl⟩
        · exact ⟨(j, 1), Or.inr rfl, rfl⟩
    rw [hset, hΨ.propB _ (P.planes_mem i j hij)]
    push_cast; rw [Real.log_pow]; ring
  rcases Quantum.lemma10_5_ghz_rigidity hD2_pos Ψ4 hΨ4_unit hS1 hS2 with ⟨a, ha_on, hΨ4_ghz, hprod_uniq⟩
  let A : Fin 4 → Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ :=
    fun r j => Matrix.of fun x y => (Real.sqrt (D : ℝ) : ℂ) * a r j (eSq (x, y))
  have hA_orth : ∀ r j k, Matrix.trace ((A r j)ᴴ * A r k) = if j = k then (D : ℂ) else 0 := by
    intro r j k
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply]
    have hsum : (∑ y : Fin D, ∑ x : Fin D,
        star ((Real.sqrt (D : ℝ) : ℂ) * a r j (eSq (x, y))) *
        ((Real.sqrt (D : ℝ) : ℂ) * a r k (eSq (x, y)))) =
        (D : ℂ) * ∑ z : Fin (D ^ 2), star (a r j z) * a r k z := by
      conv_rhs => rw [← Equiv.sum_comp eSq, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      calc (Real.sqrt (D : ℝ) : ℂ) * (starRingEnd ℂ) (a r j (eSq (x, y))) *
              ((Real.sqrt (D : ℝ) : ℂ) * a r k (eSq (x, y)))
          = ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) *
              ((starRingEnd ℂ) (a r j (eSq (x, y))) * a r k (eSq (x, y))) := by ring
        _ = (D : ℂ) * ((starRingEnd ℂ) (a r j (eSq (x, y))) * a r k (eSq (x, y))) := by rw [hsqrtD_sq]
    rw [hsum, ha_on r j k]
    by_cases hjk : j = k <;> simp [hjk]
  -- Prove `A r j ∈ U(D)` via property `(A)` on the 3-element set `{P.e (r', 0), P.e (r', 1), P.e (r, 0)}`:
  have hA_unit : ∀ r j, A r j ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    intro r j0
    let r' : Fin 4 := if r = 0 then 1 else 0
    have hrr' : r' ≠ r := by fin_cases r <;> decide
    let S3 : Finset (Fin 8) := {P.e (r', 0), P.e (r', 1), P.e (r, 0)}
    have hS3_card : S3.card = 3 := by
      have h1 : P.e (r', 0) ≠ P.e (r', 1) := fun h => by have := P.e.injective h; simp at this
      have h2 : P.e (r', 0) ≠ P.e (r, 0) := fun h => hrr' (congrArg Prod.fst (P.e.injective h))
      have h3 : P.e (r', 1) ≠ P.e (r, 0) := fun h => hrr' (congrArg Prod.fst (P.e.injective h))
      simp [S3, h1, h2, h3]
    have hS3_ent : Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) S3) =
        Real.log (Fintype.card (Quantum.SubCfg (fun _ : Fin 8 => D) S3) : ℝ) := by
      rw [hΨ.propA S3 (by omega), hS3_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_coe, hS3_card, Fintype.card_fin]
      push_cast; rw [Real.log_pow]; norm_num
    have _ : Nonempty (Quantum.SubCfg (fun _ : Fin 8 => D) S3) := ⟨fun _ => ⟨0, hD_pos⟩⟩
    have hS3_max0 := Quantum.eq_smul_one_of_vnEntropy_eq_log
      (Quantum.marginal_isDensityMatrix (Quantum.pureDensity_isDensityMatrix hΨ.unit) S3) hS3_ent
    have hcard_S3 : (Fintype.card (Quantum.SubCfg (fun _ : Fin 8 => D) S3) : ℝ) = (D : ℝ) ^ 3 := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS3_card, Fintype.card_fin]
      push_cast; rfl
    have hS3_max : Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) S3 =
        ((D : ℂ) ^ 3)⁻¹ • 1 := by
      rw [hS3_max0, hcard_S3]
      push_cast; rfl
    -- Compute `(marginal (pureDensity Ψ) S3)` directly from `hΨ4_ghz` on `S3`:
    let eS3 : (Fin (D ^ 2) × Fin D) ≃ Quantum.SubCfg (fun _ : Fin 8 => D) S3 :=
      { toFun := fun ⟨z, x⟩ ⟨v, hv⟩ =>
          if v = P.e (r', 0) then (eSq.symm z).1
          else if v = P.e (r', 1) then (eSq.symm z).2
          else x
        invFun := fun u =>
          (eSq (u ⟨P.e (r', 0), by simp [S3]⟩, u ⟨P.e (r', 1), by simp [S3]⟩),
           u ⟨P.e (r, 0), by simp [S3]⟩)
        left_inv := fun ⟨z, x⟩ => by
          have h10 : P.e (r', 1) ≠ P.e (r', 0) := fun h => by have := P.e.injective h; simp at this
          have h20 : P.e (r, 0) ≠ P.e (r', 0) := fun h => hrr' (congrArg Prod.fst (P.e.injective h)).symm
          have h21 : P.e (r, 0) ≠ P.e (r', 1) := fun h => hrr' (congrArg Prod.fst (P.e.injective h)).symm
          apply Prod.ext
          · simp [h10]
          · simp [h20, h21]
        right_inv := fun u => by
          funext ⟨v, hv⟩
          have h10 : P.e (r', 1) ≠ P.e (r', 0) := fun h => by have := P.e.injective h; simp at this
          have h20 : P.e (r, 0) ≠ P.e (r', 0) := fun h => hrr' (congrArg Prod.fst (P.e.injective h)).symm
          have h21 : P.e (r, 0) ≠ P.e (r', 1) := fun h => hrr' (congrArg Prod.fst (P.e.injective h)).symm
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · simp
          · simp [h10]
          · simp [h20, h21] }
    -- Extract `A r j0 * (A r j0)ᴴ = 1` by evaluating `∑ z1 z2, star (a r' j0 z1) * ρ_{S3} (z1, x1) (z2, x2) * a r' j0 z2`:
    have hΨ_eval : ∀ f : Fin 4 → Fin (D ^ 2),
        Ψ (eCfg f) = ((D : ℂ)⁻¹) * ∑ j : Fin (D ^ 2), ∏ t : Fin 4, a t j (f t) := by
      intro f
      have h := hΨ4_ghz f
      have hsq : Real.sqrt ((D ^ 2 : ℕ) : ℝ) = (D : ℝ) := by
        rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg D)]
      rw [hsq] at h
      simpa [Ψ4, Fin.prod_univ_four, mul_assoc] using h
    -- Build the exact entry of `ρ_{S3}` at `(eS3 (z1, x1), eS3 (z2, x2))`:
    have hS3_entry : ∀ (z1 z2 : Fin (D ^ 2)) (x1 x2 : Fin D),
        Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) S3 (eS3 (z1, x1)) (eS3 (z2, x2)) =
        ((D : ℂ) ^ 3)⁻¹ * ∑ j : Fin (D ^ 2),
          a r' j z1 * star (a r' j z2) * (A r j * (A r j)ᴴ) x1 x2 := by
      intro z1 z2 x1 x2
      -- Pick the two remaining pairs `r2, r3` distinct from `r, r'`:
      have hrem : ∃ r2 r3 : Fin 4, r2 ≠ r' ∧ r2 ≠ r ∧ r3 ≠ r' ∧ r3 ≠ r ∧ r2 ≠ r3 := by
        fin_cases r <;> decide
      rcases hrem with ⟨r2, r3, hr2r', hr2r, hr3r', hr3r, hr23⟩
      let eCompl : (Fin D × Fin (D ^ 2) × Fin (D ^ 2)) ≃ Quantum.SubCfg (fun _ : Fin 8 => D) S3ᶜ :=
        { toFun := fun ⟨y, w2, w3⟩ ⟨v, hv⟩ =>
            if v = P.e (r, 1) then y
            else if v = P.e (r2, 0) then (eSq.symm w2).1
            else if v = P.e (r2, 1) then (eSq.symm w2).2
            else if v = P.e (r3, 0) then (eSq.symm w3).1
            else (eSq.symm w3).2
          invFun := fun w =>
            (w ⟨P.e (r, 1), by
                rw [Finset.mem_compl]; simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨fun h => hrr' (congrArg Prod.fst (P.e.injective h)).symm,
                        fun h => hrr' (congrArg Prod.fst (P.e.injective h)).symm,
                        fun h => by have := P.e.injective h; simp at this⟩⟩,
             eSq (w ⟨P.e (r2, 0), by
                    rw [Finset.mem_compl]; simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => hr2r' (congrArg Prod.fst (P.e.injective h)),
                           fun h => hr2r' (congrArg Prod.fst (P.e.injective h)),
                           fun h => hr2r (congrArg Prod.fst (P.e.injective h))⟩⟩,
                  w ⟨P.e (r2, 1), by
                    rw [Finset.mem_compl]; simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => hr2r' (congrArg Prod.fst (P.e.injective h)),
                           fun h => hr2r' (congrArg Prod.fst (P.e.injective h)),
                           fun h => hr2r (congrArg Prod.fst (P.e.injective h))⟩⟩),
             eSq (w ⟨P.e (r3, 0), by
                    rw [Finset.mem_compl]; simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => hr3r' (congrArg Prod.fst (P.e.injective h)),
                           fun h => hr3r' (congrArg Prod.fst (P.e.injective h)),
                           fun h => hr3r (congrArg Prod.fst (P.e.injective h))⟩⟩,
                  w ⟨P.e (r3, 1), by
                    rw [Finset.mem_compl]; simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => hr3r' (congrArg Prod.fst (P.e.injective h)),
                           fun h => hr3r' (congrArg Prod.fst (P.e.injective h)),
                           fun h => hr3r (congrArg Prod.fst (P.e.injective h))⟩⟩))
          left_inv := fun ⟨y, w2, w3⟩ => by
            have hne_p : ∀ {a b : Fin 4} {c d : Fin 2}, a ≠ b → P.e (a, c) ≠ P.e (b, d) :=
              fun h heq => h (congrArg Prod.fst (P.e.injective heq))
            have h01 : ∀ a : Fin 4, P.e (a, 1) ≠ P.e (a, 0) :=
              fun a heq => by have := P.e.injective heq; simp at this
            apply Prod.ext
            · simp
            · apply Prod.ext
              · simp [hne_p hr2r, h01 r2]
              · simp [hne_p hr3r, hne_p hr23.symm, h01 r3]
          right_inv := fun w => by
            funext ⟨v, hv⟩
            have hne_p : ∀ {a b : Fin 4} {c d : Fin 2}, a ≠ b → P.e (a, c) ≠ P.e (b, d) :=
              fun h heq => h (congrArg Prod.fst (P.e.injective heq))
            have h01 : ∀ a : Fin 4, P.e (a, 1) ≠ P.e (a, 0) :=
              fun a heq => by have := P.e.injective heq; simp at this
            rcases h : P.e.symm v with ⟨t, b⟩
            have hveq : P.e (t, b) = v := by rw [← h, P.e.apply_symm_apply]
            have ht4 : t = r' ∨ t = r ∨ t = r2 ∨ t = r3 := by
              have hcard4 : ({r', r, r2, r3} : Finset (Fin 4)).card = 4 := by
                simp [hrr', hr2r'.symm, hr3r'.symm, hr2r.symm, hr3r.symm, hr23]
              have huniv : ({r', r, r2, r3} : Finset (Fin 4)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by simp [hcard4])
              have hmem : t ∈ ({r', r, r2, r3} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ t
              simpa using hmem
            have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
            rcases ht4 with ht | ht | ht | ht <;> rw [ht] at hveq <;> rcases hb with rfl | rfl
            · exfalso; exact Finset.mem_compl.mp hv (by simp [S3, ← hveq])
            · exfalso; exact Finset.mem_compl.mp hv (by simp [S3, ← hveq])
            · exfalso; exact Finset.mem_compl.mp hv (by simp [S3, ← hveq])
            · simp only [← hveq, ↓reduceIte]; exact congrArg w (Subtype.ext hveq)
            · simp only [← hveq, hne_p hr2r, ↓reduceIte, Equiv.symm_apply_apply]; exact congrArg w (Subtype.ext hveq)
            · simp only [← hveq, hne_p hr2r, h01 r2, ↓reduceIte, Equiv.symm_apply_apply]; exact congrArg w (Subtype.ext hveq)
            · simp only [← hveq, hne_p hr3r, hne_p hr23.symm, ↓reduceIte, Equiv.symm_apply_apply]; exact congrArg w (Subtype.ext hveq)
            · simp only [← hveq, hne_p hr3r, hne_p hr23.symm, h01 r3, ↓reduceIte, Equiv.symm_apply_apply]; exact congrArg w (Subtype.ext hveq) }
      have hmerge_cfg : ∀ (z : Fin (D ^ 2)) (x y : Fin D) (w2 w3 : Fin (D ^ 2)),
          Quantum.mergeCfg S3 (eS3 (z, x)) (eCompl (y, w2, w3)) =
          eCfg (fun t => if t = r' then z else if t = r then eSq (x, y) else if t = r2 then w2 else w3) := by
        intro z x y w2 w3
        funext v
        rcases h : P.e.symm v with ⟨t, b⟩
        have hveq : P.e (t, b) = v := by rw [← h, P.e.apply_symm_apply]
        have hne_p : ∀ {a b : Fin 4} {c d : Fin 2}, a ≠ b → P.e (a, c) ≠ P.e (b, d) :=
          fun h heq => h (congrArg Prod.fst (P.e.injective heq))
        have h01 : ∀ a : Fin 4, P.e (a, 1) ≠ P.e (a, 0) :=
          fun a heq => by have := P.e.injective heq; simp at this
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have ht4 : t = r' ∨ t = r ∨ t = r2 ∨ t = r3 := by
          have hcard4 : ({r', r, r2, r3} : Finset (Fin 4)).card = 4 := by
            simp [hrr', hr2r'.symm, hr3r'.symm, hr2r.symm, hr3r.symm, hr23]
          have huniv : ({r', r, r2, r3} : Finset (Fin 4)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simp [hcard4])
          have hmem : t ∈ ({r', r, r2, r3} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ t
          simpa using hmem
        have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        rcases ht4 with ht | ht | ht | ht <;> rw [ht] at hveq <;> rcases hb with rfl | rfl
        · rw [← hveq]; simp only [Quantum.mergeCfg, S3, Finset.mem_insert, true_or, ↓reduceDIte,
            eS3, eCfg, pairCfgEquiv, eSq, Equiv.coe_fn_mk, Equiv.symm_apply_apply, ↓reduceIte]
        · rw [← hveq]; simp only [Quantum.mergeCfg, S3, Finset.mem_insert, true_or, or_true, ↓reduceDIte,
            eS3, eCfg, pairCfgEquiv, eSq, Equiv.coe_fn_mk, Equiv.symm_apply_apply, h01 r', h10, ↓reduceIte]
        · rw [← hveq]; simp only [Quantum.mergeCfg, S3, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceDIte,
            eS3, eCfg, pairCfgEquiv, eSq, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hne_p hrr'.symm, hrr'.symm, ↓reduceIte]
        · rw [← hveq]
          have hnot : P.e (r, 1) ∉ S3 := by simp [S3, hne_p hrr'.symm, h01 r]
          simp only [Quantum.mergeCfg, hnot, ↓reduceDIte, eCompl, eCfg, pairCfgEquiv, eSq, Equiv.coe_fn_mk,
            Equiv.symm_apply_apply, hrr'.symm, h10, ↓reduceIte]
        · rw [← hveq]
          have hnot : P.e (r2, 0) ∉ S3 := by simp [S3, hne_p hr2r', hne_p hr2r]
          simp only [Quantum.mergeCfg, hnot, ↓reduceDIte, eCompl, eCfg, pairCfgEquiv, eSq, Equiv.coe_fn_mk,
            Equiv.symm_apply_apply, hr2r', hr2r, hne_p hr2r, ↓reduceIte]
        · rw [← hveq]
          have hnot : P.e (r2, 1) ∉ S3 := by simp [S3, hne_p hr2r', hne_p hr2r]
          simp only [Quantum.mergeCfg, hnot, ↓reduceDIte, eCompl, eCfg, pairCfgEquiv, eSq, Equiv.coe_fn_mk,
            Equiv.symm_apply_apply, hr2r', hr2r, hne_p hr2r, h01 r2, h10, ↓reduceIte]
        · rw [← hveq]
          have hnot : P.e (r3, 0) ∉ S3 := by simp [S3, hne_p hr3r', hne_p hr3r]
          simp only [Quantum.mergeCfg, hnot, ↓reduceDIte, eCompl, eCfg, pairCfgEquiv, eSq, Equiv.coe_fn_mk,
            Equiv.symm_apply_apply, hr3r', hr3r, hr23.symm, hne_p hr3r, hne_p hr23.symm, ↓reduceIte]
        · rw [← hveq]
          have hnot : P.e (r3, 1) ∉ S3 := by simp [S3, hne_p hr3r', hne_p hr3r]
          simp only [Quantum.mergeCfg, hnot, ↓reduceDIte, eCompl, eCfg, pairCfgEquiv, eSq, Equiv.coe_fn_mk,
            Equiv.symm_apply_apply, hr3r', hr3r, hr23.symm, hne_p hr3r, hne_p hr23.symm, h01 r3, h10, ↓reduceIte]
      have hprod4 : ∀ (g : Fin 4 → ℂ), (∏ t : Fin 4, g t) = g r' * g r * g r2 * g r3 := by
        intro g
        have hcard4 : ({r', r, r2, r3} : Finset (Fin 4)).card = 4 := by
          simp [hrr', hr2r'.symm, hr3r'.symm, hr2r.symm, hr3r.symm, hr23]
        have huniv : ({r', r, r2, r3} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hcard4])
        rw [← huniv, Finset.prod_insert (by simp [hrr', hr2r'.symm, hr3r'.symm]),
            Finset.prod_insert (by simp [hr2r.symm, hr3r.symm]),
            Finset.prod_insert (by simp [hr23]), Finset.prod_singleton]
        ring
      simp only [Quantum.marginal, Quantum.ptraceRight, Quantum.pureDensity, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
      rw [← Equiv.sum_comp eCompl, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hmerge_cfg, hΨ_eval, hprod4]
      simp only [hrr'.symm, hr2r', hr2r, hr3r', hr3r, hr23.symm, ↓reduceIte]
      -- Sum over `w2` and `w3` first using `ha_on`:
      have hsum_w : ∀ y : Fin D,
          (∑ w2 : Fin (D ^ 2), ∑ w3 : Fin (D ^ 2),
            ((D : ℂ)⁻¹ * ∑ j, a r' j z1 * a r j (eSq (x1, y)) * a r2 j w2 * a r3 j w3) *
            star ((D : ℂ)⁻¹ * ∑ k, a r' k z2 * a r k (eSq (x2, y)) * a r2 k w2 * a r3 k w3)) =
          ((D : ℂ) ^ 2)⁻¹ * ∑ j : Fin (D ^ 2),
            a r' j z1 * star (a r' j z2) * (a r j (eSq (x1, y)) * star (a r j (eSq (x2, y)))) := by
        intro y
        have hDinv_star : star ((D : ℂ)⁻¹) = (D : ℂ)⁻¹ := by simp
        have hexp_w : ∀ w2 w3 : Fin (D ^ 2),
            ((D : ℂ)⁻¹ * ∑ j : Fin (D ^ 2), a r' j z1 * a r j (eSq (x1, y)) * a r2 j w2 * a r3 j w3) *
            star ((D : ℂ)⁻¹ * ∑ k : Fin (D ^ 2), a r' k z2 * a r k (eSq (x2, y)) * a r2 k w2 * a r3 k w3) =
            ∑ j : Fin (D ^ 2), ∑ k : Fin (D ^ 2),
              (D : ℂ)⁻¹ * (a r' j z1 * a r j (eSq (x1, y)) * a r2 j w2 * a r3 j w3) *
              (star (a r' k z2 * a r k (eSq (x2, y)) * a r2 k w2 * a r3 k w3) * (D : ℂ)⁻¹) := fun w2 w3 => by
          rw [star_mul', hDinv_star, star_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hexp_w]
        -- Exchange sums to put `j, k` outside `w2, w3`:
        trans ∑ j : Fin (D ^ 2), ∑ k : Fin (D ^ 2),
            ((D : ℂ) ^ 2)⁻¹ * (a r' j z1 * star (a r' k z2)) *
            (a r j (eSq (x1, y)) * star (a r k (eSq (x2, y)))) *
            (∑ w2 : Fin (D ^ 2), star (a r2 k w2) * a r2 j w2) *
            (∑ w3 : Fin (D ^ 2), star (a r3 k w3) * a r3 j w3)
        · rw [Finset.sum_comm]
          trans ∑ w3 : Fin (D ^ 2), ∑ j : Fin (D ^ 2), ∑ k : Fin (D ^ 2), ∑ w2 : Fin (D ^ 2),
              (D : ℂ)⁻¹ * (a r' j z1 * a r j (eSq (x1, y)) * a r2 j w2 * a r3 j w3) *
              (star (a r' k z2 * a r k (eSq (x2, y)) * a r2 k w2 * a r3 k w3) * (D : ℂ)⁻¹)
          · refine Finset.sum_congr rfl fun w3 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w3 _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w2 _ => ?_
            simp only [star_mul', sq, mul_inv]; ring
        · simp_rw [ha_on r2, ha_on r3]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp; ring
          · intro k _ hkj; simp [hkj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
      simp_rw [hsum_w]
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      rw [Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpow3 : ((D : ℂ) ^ 3)⁻¹ * ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) = ((D : ℂ) ^ 2)⁻¹ := by
        rw [hsqrtD_sq]; field_simp [hD_ne]
      calc ((D : ℂ) ^ 2)⁻¹ * (a r' j z1 * (starRingEnd ℂ) (a r' j z2) *
              (a r j (eSq (x1, y)) * (starRingEnd ℂ) (a r j (eSq (x2, y)))))
          = (((D : ℂ) ^ 3)⁻¹ * ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ))) *
              (a r' j z1 * (starRingEnd ℂ) (a r' j z2) *
                (a r j (eSq (x1, y)) * (starRingEnd ℂ) (a r j (eSq (x2, y))))) := by rw [hpow3]
        _ = _ := by ring
    -- Now pair `hS3_max` and `hS3_entry` with `star (a r' j0 z1) * a r' j0 z2`:
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext x1 x2
    have hpair :
        (∑ z1 : Fin (D ^ 2), ∑ z2 : Fin (D ^ 2),
          star (a r' j0 z1) *
          Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) S3 (eS3 (z1, x1)) (eS3 (z2, x2)) *
          a r' j0 z2) =
        ((D : ℂ) ^ 3)⁻¹ * (if x1 = x2 then 1 else 0) := by
      rw [hS3_max]
      have h1 : ∀ z1 z2 : Fin (D ^ 2),
          (((D : ℂ) ^ 3)⁻¹ • (1 : Matrix (Quantum.SubCfg (fun _ : Fin 8 => D) S3) _ ℂ)) (eS3 (z1, x1)) (eS3 (z2, x2)) =
          if z1 = z2 ∧ x1 = x2 then ((D : ℂ) ^ 3)⁻¹ else 0 := by
        intro z1 z2
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, eS3.injective.eq_iff, Prod.mk.injEq]
        by_cases h : z1 = z2 ∧ x1 = x2 <;> simp [h]
      simp_rw [h1]
      by_cases hx : x1 = x2
      · subst hx
        simp only [and_true, ↓reduceIte, mul_one]
        trans ∑ z1 : Fin (D ^ 2), star (a r' j0 z1) * ((D : ℂ) ^ 3)⁻¹ * a r' j0 z1
        · refine Finset.sum_congr rfl fun z1 _ => ?_
          rw [Finset.sum_eq_single z1]
          · simp
          · intro z2 _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ z1) hm
        · have hnorm := ha_on r' j0 j0
          simp only [↓reduceIte] at hnorm
          calc ∑ z1 : Fin (D ^ 2), star (a r' j0 z1) * ((D : ℂ) ^ 3)⁻¹ * a r' j0 z1
              = ((D : ℂ) ^ 3)⁻¹ * ∑ z1 : Fin (D ^ 2), star (a r' j0 z1) * a r' j0 z1 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = ((D : ℂ) ^ 3)⁻¹ := by rw [hnorm, mul_one]
      · simp [hx]
    have hpair2 :
        (∑ z1 : Fin (D ^ 2), ∑ z2 : Fin (D ^ 2),
          star (a r' j0 z1) *
          Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) S3 (eS3 (z1, x1)) (eS3 (z2, x2)) *
          a r' j0 z2) =
        ((D : ℂ) ^ 3)⁻¹ * (A r j0 * (A r j0)ᴴ) x1 x2 := by
      simp_rw [hS3_entry, Finset.mul_sum, Finset.sum_mul]
      trans ∑ j : Fin (D ^ 2),
          ((D : ℂ) ^ 3)⁻¹ * (A r j * (A r j)ᴴ) x1 x2 *
          (∑ z1 : Fin (D ^ 2), star (a r' j0 z1) * a r' j z1) *
          (∑ z2 : Fin (D ^ 2), star (a r' j z2) * a r' j0 z2)
      · rw [Finset.sum_comm]
        trans ∑ z2 : Fin (D ^ 2), ∑ j : Fin (D ^ 2), ∑ z1 : Fin (D ^ 2),
            star (a r' j0 z1) * (((D : ℂ) ^ 3)⁻¹ * (a r' j z1 * star (a r' j z2) * (A r j * (A r j)ᴴ) x1 x2)) *
            a r' j0 z2
        · refine Finset.sum_congr rfl fun z2 _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z2 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z1 _ => by ring
      · simp_rw [ha_on r']
        rw [Finset.sum_eq_single j0]
        · simp
        · intro j _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ j0) hm
    have heq := hpair2.symm.trans hpair
    have hinv_ne : ((D : ℂ) ^ 3)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 3 hD_ne)
    simpa [Matrix.one_apply] using mul_left_cancel₀ hinv_ne heq
  -- Package `Step1Basis P Ψ`:
  refine ⟨{
    A := A
    unitary := hA_unit
    hs_orth := hA_orth
    ghz_exp := fun x => by
      have hx : x = eCfg (eCfg.symm x) := (eCfg.apply_symm_apply x).symm
      have h1 := hΨ4_ghz (eCfg.symm x)
      have hsq : Real.sqrt ((D ^ 2 : ℕ) : ℝ) = (D : ℝ) := by
        rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg D)]
      rw [hsq] at h1
      change Ψ (eCfg (eCfg.symm x)) = _ at h1
      rw [← hx] at h1
      rw [h1]
      have hfac : ∀ (j : Fin (D ^ 2)),
          a 0 j (eCfg.symm x 0) * a 1 j (eCfg.symm x 1) * a 2 j (eCfg.symm x 2) * a 3 j (eCfg.symm x 3) =
          ((D : ℂ) ^ 2)⁻¹ * ∏ r : Fin 4, A r j (x (P.e (r, 0))) (x (P.e (r, 1))) := by
        intro j
        rw [Fin.prod_univ_four]
        have he : ∀ r : Fin 4, A r j (x (P.e (r, 0))) (x (P.e (r, 1))) =
            (Real.sqrt (D : ℝ) : ℂ) * a r j (eCfg.symm x r) := fun _ => rfl
        rw [he 0, he 1, he 2, he 3]
        have h4 : (Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) *
            ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) = (D : ℂ) ^ 2 := by
          rw [hsqrtD_sq, sq]
        calc a 0 j (eCfg.symm x 0) * a 1 j (eCfg.symm x 1) * a 2 j (eCfg.symm x 2) * a 3 j (eCfg.symm x 3)
            = ((D : ℂ) ^ 2)⁻¹ * ((D : ℂ) ^ 2) *
                (a 0 j (eCfg.symm x 0) * a 1 j (eCfg.symm x 1) * a 2 j (eCfg.symm x 2) * a 3 j (eCfg.symm x 3)) := by
              rw [inv_mul_cancel₀ (pow_ne_zero 2 hD_ne), one_mul]
          _ = ((D : ℂ) ^ 2)⁻¹ * ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) *
                ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ))) *
                (a 0 j (eCfg.symm x 0) * a 1 j (eCfg.symm x 1) * a 2 j (eCfg.symm x 2) * a 3 j (eCfg.symm x 3)) := by
              rw [h4]
          _ = _ := by ring
      simp_rw [hfac, ← Finset.mul_sum]
      rw [← mul_assoc]
      congr 1
      push_cast
      field_simp [hD_ne]
    prod_unique := fun r s hrs u v hu hv hsupp => by
      let u' : Fin (D ^ 2) → ℂ := fun z => u (eSq.symm z)
      let v' : Fin (D ^ 2) → ℂ := fun z => v (eSq.symm z)
      have hu' : u' ≠ 0 := fun h0 => hu (funext fun p => by
        have := congrFun h0 (eSq p); simpa [u'] using this)
      have hv' : v' ≠ 0 := fun h0 => hv (funext fun q => by
        have := congrFun h0 (eSq q); simpa [v'] using this)
      -- Express `((D^2 : ℂ) • rho2 Ψ4 r s) *ᵥ (u' ⊗ v')` in terms of `A r j` and `A s j`:
      have hrho2_eq : ∀ p1 q1 p2 q2 : Fin (D ^ 2),
          ((D ^ 2 : ℕ) : ℂ) * Quantum.rho2 Ψ4 r s (p1, q1) (p2, q2) =
          ∑ j : Fin (D ^ 2), a r j p1 * a s j q1 * star (a r j p2 * a s j q2) := by
        intro p1 q1 p2 q2
        -- Compute `rho2 Ψ4 r s` directly from `hΨ4_ghz`:
        have hrem : ∃ r2 r3 : Fin 4, r2 ≠ r ∧ r2 ≠ s ∧ r3 ≠ r ∧ r3 ≠ s ∧ r2 ≠ r3 := by
          fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | decide
        rcases hrem with ⟨r2, r3, hr2r, hr2s, hr3r, hr3s, hr23⟩
        have hΨ_eval : ∀ f : Fin 4 → Fin (D ^ 2),
            Ψ4 f = ((D : ℂ)⁻¹) * ∑ j : Fin (D ^ 2), a r j (f r) * a s j (f s) * a r2 j (f r2) * a r3 j (f r3) := by
          intro f
          have h := hΨ4_ghz f
          have hsq : Real.sqrt ((D ^ 2 : ℕ) : ℝ) = (D : ℝ) := by
            rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg D)]
          rw [hsq] at h
          rw [h]; push_cast; congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcard4 : ({r, s, r2, r3} : Finset (Fin 4)).card = 4 := by
            simp [hrs, hr2r.symm, hr3r.symm, hr2s.symm, hr3s.symm, hr23]
          have huniv : ({r, s, r2, r3} : Finset (Fin 4)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simp [hcard4])
          have hprod : (∏ t : Fin 4, a t j (f t)) =
              a r j (f r) * a s j (f s) * a r2 j (f r2) * a r3 j (f r3) := by
            rw [← huniv, Finset.prod_insert (by simp [hrs, hr2r.symm, hr3r.symm]),
                Finset.prod_insert (by simp [hr2s.symm, hr3s.symm]),
                Finset.prod_insert (by simp [hr23]), Finset.prod_singleton]; ring
          rw [← hprod, Fin.prod_univ_four]
        unfold Quantum.rho2
        simp only [Matrix.of_apply]
        let mkF : Fin (D ^ 2) → Fin (D ^ 2) → Fin (D ^ 2) → Fin (D ^ 2) → (Fin 4 → Fin (D ^ 2)) :=
          fun p q w2 w3 t => if t = r then p else if t = s then q else if t = r2 then w2 else w3
        let eAll : (Fin (D ^ 2) × Fin (D ^ 2) × Fin (D ^ 2) × Fin (D ^ 2)) ≃ (Fin 4 → Fin (D ^ 2)) :=
          { toFun := fun ⟨p, q, w2, w3⟩ => mkF p q w2 w3
            invFun := fun f => (f r, f s, f r2, f r3)
            left_inv := fun ⟨p, q, w2, w3⟩ => by
              simp [mkF, hrs.symm, hr2r, hr2s, hr3r, hr3s, hr23.symm]
            right_inv := fun f => by
              funext t
              have hcard4 : ({r, s, r2, r3} : Finset (Fin 4)).card = 4 := by
                simp [hrs, hr2r.symm, hr3r.symm, hr2s.symm, hr3s.symm, hr23]
              have huniv : ({r, s, r2, r3} : Finset (Fin 4)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by simp [hcard4])
              have hmem : t ∈ ({r, s, r2, r3} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ t
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with ht | ht | ht | ht <;> rw [ht] <;>
                simp [mkF, hrs.symm, hr2r, hr2s, hr3r, hr3s, hr23.symm] }
        have hsum_rho : (∑ x : Fin 4 → Fin (D ^ 2),
            if x r = p1 ∧ x s = q1 then
              Ψ4 x * star (Ψ4 (Function.update (Function.update x r p2) s q2)) else 0) =
            ∑ w2 : Fin (D ^ 2), ∑ w3 : Fin (D ^ 2),
              Ψ4 (mkF p1 q1 w2 w3) * star (Ψ4 (mkF p2 q2 w2 w3)) := by
          rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          have hupd : ∀ w2 w3,
              Function.update (Function.update (mkF p1 q1 w2 w3) r p2) s q2 = mkF p2 q2 w2 w3 := by
            intro w2 w3; funext t
            have hcard4 : ({r, s, r2, r3} : Finset (Fin 4)).card = 4 := by
              simp [hrs, hr2r.symm, hr3r.symm, hr2s.symm, hr3s.symm, hr23]
            have huniv : ({r, s, r2, r3} : Finset (Fin 4)) = Finset.univ :=
              Finset.eq_univ_of_card _ (by simp [hcard4])
            have hmem : t ∈ ({r, s, r2, r3} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with ht | ht | ht | ht <;> rw [ht] <;>
              simp [Function.update, mkF, hrs, hrs.symm, hr2r, hr2s, hr3r, hr3s, hr23.symm]
          rw [Finset.sum_eq_single p1]
          · rw [Finset.sum_eq_single q1]
            · refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w3 _ => ?_
              simp [eAll, mkF, hrs.symm, hupd w2 w3]
            · intro q _ hq
              refine Finset.sum_eq_zero fun w2 _ => Finset.sum_eq_zero fun w3 _ => ?_
              simp [eAll, mkF, hrs.symm, hq]
            · intro hm; exact absurd (Finset.mem_univ q1) hm
          · intro p _ hp
            refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun w2 _ => Finset.sum_eq_zero fun w3 _ => ?_
            simp [eAll, mkF, hp]
          · intro hm; exact absurd (Finset.mem_univ p1) hm
        rw [hsum_rho]
        simp_rw [hΨ_eval]
        have hsimp : ∀ (p q w2 w3 : Fin (D ^ 2)) (j : Fin (D ^ 2)),
            a r j (mkF p q w2 w3 r) * a s j (mkF p q w2 w3 s) *
            a r2 j (mkF p q w2 w3 r2) * a r3 j (mkF p q w2 w3 r3) =
            a r j p * a s j q * a r2 j w2 * a r3 j w3 := by
          intro p q w2 w3 j
          simp [mkF, hrs.symm, hr2r, hr2s, hr3r, hr3s, hr23.symm]
        simp_rw [hsimp]
        have hDinv_star : star ((D : ℂ)⁻¹) = (D : ℂ)⁻¹ := by simp
        have hexp_term : ∀ w2 w3 : Fin (D ^ 2),
            ((D : ℂ)⁻¹ * ∑ j : Fin (D ^ 2), a r j p1 * a s j q1 * a r2 j w2 * a r3 j w3) *
            star ((D : ℂ)⁻¹ * ∑ k : Fin (D ^ 2), a r k p2 * a s k q2 * a r2 k w2 * a r3 k w3) =
            ∑ j : Fin (D ^ 2), ∑ k : Fin (D ^ 2),
              (D : ℂ)⁻¹ * (a r j p1 * a s j q1 * a r2 j w2 * a r3 j w3) *
              (star (a r k p2 * a s k q2 * a r2 k w2 * a r3 k w3) * (D : ℂ)⁻¹) := fun w2 w3 => by
          rw [star_mul', hDinv_star, star_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hexp_term]
        trans ((D ^ 2 : ℕ) : ℂ) * ∑ j : Fin (D ^ 2), ∑ k : Fin (D ^ 2),
            ((D : ℂ) ^ 2)⁻¹ * (a r j p1 * a s j q1 * star (a r k p2 * a s k q2)) *
            (∑ w2 : Fin (D ^ 2), star (a r2 k w2) * a r2 j w2) *
            (∑ w3 : Fin (D ^ 2), star (a r3 k w3) * a r3 j w3)
        · congr 1
          rw [Finset.sum_comm]
          trans ∑ w3 : Fin (D ^ 2), ∑ j : Fin (D ^ 2), ∑ k : Fin (D ^ 2), ∑ w2 : Fin (D ^ 2),
              (D : ℂ)⁻¹ * (a r j p1 * a s j q1 * a r2 j w2 * a r3 j w3) *
              (star (a r k p2 * a s k q2 * a r2 k w2 * a r3 k w3) * (D : ℂ)⁻¹)
          · refine Finset.sum_congr rfl fun w3 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w3 _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w2 _ => ?_
            simp only [star_mul', sq, mul_inv]; ring
        · simp_rw [ha_on r2, ha_on r3]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, mul_one, Nat.cast_pow]
            rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hD_ne), one_mul]
          · intro k _ hkj; simp [hkj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
      have hfix' : (((D ^ 2 : ℕ) : ℂ) • Quantum.rho2 Ψ4 r s) *ᵥ
          (fun pq : Fin (D ^ 2) × Fin (D ^ 2) => u' pq.1 * v' pq.2) =
          (fun pq : Fin (D ^ 2) × Fin (D ^ 2) => u' pq.1 * v' pq.2) := by
        funext ⟨p1, q1⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
        simp_rw [hrho2_eq]
        have hA_a : ∀ (t : Fin 4) (j : Fin (D ^ 2)) (p : Fin D × Fin D),
            a t j (eSq p) = (Real.sqrt (D : ℝ) : ℂ)⁻¹ * A t j p.1 p.2 := by
          intro t j p; simp [A, inv_mul_cancel_left₀ hsqrtD_ne]
        have hstep : (∑ p2 : Fin (D ^ 2), ∑ q2 : Fin (D ^ 2),
            (∑ j : Fin (D ^ 2), a r j p1 * a s j q1 * star (a r j p2 * a s j q2)) *
            (u' p2 * v' q2)) =
            ∑ j : Fin (D ^ 2),
              (∑ p' : Fin D × Fin D, ∑ q' : Fin D × Fin D,
                star ((D : ℂ)⁻¹ * A r j p'.1 p'.2 * A s j q'.1 q'.2) * (u p' * v q')) *
              ((D : ℂ)⁻¹ * A r j (eSq.symm p1).1 (eSq.symm p1).2 * A s j (eSq.symm q1).1 (eSq.symm q1).2) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          trans ∑ j : Fin (D ^ 2), ∑ p2 : Fin (D ^ 2), ∑ q2 : Fin (D ^ 2),
              a r j p1 * a s j q1 * star (a r j p2 * a s j q2) * (u' p2 * v' q2)
          · trans ∑ q2 : Fin (D ^ 2), ∑ j : Fin (D ^ 2), ∑ p2 : Fin (D ^ 2),
                a r j p1 * a s j q1 * star (a r j p2 * a s j q2) * (u' p2 * v' q2)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Equiv.sum_comp eSq]
            refine Finset.sum_congr rfl fun p' _ => ?_
            rw [← Equiv.sum_comp eSq]
            refine Finset.sum_congr rfl fun q' _ => ?_
            have hp1 : p1 = eSq (eSq.symm p1) := (eSq.apply_symm_apply p1).symm
            have hq1 : q1 = eSq (eSq.symm q1) := (eSq.apply_symm_apply q1).symm
            conv_lhs => rw [hp1, hq1]
            rw [hA_a r j (eSq.symm p1), hA_a s j (eSq.symm q1), hA_a r j p', hA_a s j q']
            have hinv_sq : (Real.sqrt (D : ℝ) : ℂ)⁻¹ * (Real.sqrt (D : ℝ) : ℂ)⁻¹ = (D : ℂ)⁻¹ := by
              rw [← mul_inv, hsqrtD_sq]
            have hinv_st : star ((Real.sqrt (D : ℝ) : ℂ)⁻¹) = (Real.sqrt (D : ℝ) : ℂ)⁻¹ := by
              simp
            have hDinv_st : star ((D : ℂ)⁻¹) = (D : ℂ)⁻¹ := by simp
            simp only [u', v', Equiv.symm_apply_apply, star_mul', hinv_st, hDinv_st]
            rw [← hinv_sq]; ring
        rw [hstep]
        exact hsupp (eSq.symm p1) (eSq.symm q1)
      rcases hprod_uniq r s hrs u' v' hu' hv' hfix' with ⟨j, α, β, hu_eq, hv_eq⟩
      refine ⟨j, α * (Real.sqrt (D : ℝ) : ℂ)⁻¹, β * (Real.sqrt (D : ℝ) : ℂ)⁻¹, ?_, ?_⟩
      · intro p
        have h := congrFun hu_eq (eSq p)
        simp only [u', Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at h
        rw [h]; simp only [A, Matrix.of_apply]; field_simp [hsqrtD_ne]
      · intro q
        have h := congrFun hv_eq (eSq q)
        simp only [v', Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at h
        rw [h]; simp only [A, Matrix.of_apply]; field_simp [hsqrtD_ne]
  }⟩

/-- Projective unitary family `𝒫` generated by a HS-orthogonal unitary family `A : Fin (D^2) → U(D)`:
all unit-modulus scalar multiples of `A j * (A j0)ᴴ`. -/
def projUnitarySet {D : ℕ} (hD : 0 < D) (A : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ) :
    Set (Matrix (Fin D) (Fin D) ℂ) :=
  let j0 : Fin (D ^ 2) := ⟨0, pow_pos hD 2⟩
  { M | ∃ (j : Fin (D ^ 2)) (c : ℂ), star c * c = 1 ∧ M = c • (A j * (A j0)ᴴ) }

/-- **Step 2 (`step2_plane_stabilizers`, `appK_qss.tex` L254-262)**:
Given a plane `Π = {a, b, c, d}` split into `δ`-pairs `(a, b), (c, d)` (pair 0 and pair 1 of
`Pδ`) and `γ`-pairs `(a, c), (b, d)` (pair 0 and pair 1 of `Pγ`), the `δ`-basis operators
`U j = A j * (A 0)ᴴ` on `a` form an abelian nice error basis `(G_Π, U, β)` of order `D^2`,
and the plane carries an exact abelian stabilizer group `S_Π : G_Π → U((ℂ^D)^{⊗ 8})`
fixing `Ψ` with local factors `U k` at `a`, `M k` at `b`, `U' k` at `c`, `M' k` at `d`, and `1`
elsewhere. -/
theorem step2_plane_stabilizers {D : ℕ} (hD : 2 ≤ D)
    {Ψ : (Fin 8 → Fin D) → ℂ} (_hΨ : CommonEntropicHyp D Ψ)
    {Pδ Pγ : GoodPairPartition}
    (Bδ : Step1Basis Pδ Ψ) (Bγ : Step1Basis Pγ Ψ)
    (ha : Pγ.e (0, 0) = Pδ.e (0, 0))
    (hb : Pγ.e (1, 0) = Pδ.e (0, 1))
    (hc : Pγ.e (0, 1) = Pδ.e (1, 0))
    (hd : Pγ.e (1, 1) = Pδ.e (1, 1)) :
    let j0 : Fin (D ^ 2) := ⟨0, pow_pos (by omega) 2⟩
    let U : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => Bδ.A 0 j * (Bδ.A 0 j0)ᴴ
    let U' : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => Bδ.A 1 j * (Bδ.A 1 j0)ᴴ
    let M : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ :=
      fun j => ((Bδ.A 0 j0)ᴴ * (U j)ᴴ * Bδ.A 0 j0)ᵀ
    let M' : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ :=
      fun j => ((Bδ.A 1 j0)ᴴ * (U' j)ᴴ * Bδ.A 1 j0)ᵀ
    ∃ (instG : AddCommGroup (Fin (D ^ 2))) (β : Fin (D ^ 2) → Fin (D ^ 2) → ℂ),
      (@Zero.zero _ instG.toZero = j0) ∧
      @Layer3.IsAltBicharacter (Fin (D ^ 2)) instG _ β ∧
      (∀ k l, U k * U l = β k l • (U l * U k)) ∧
      (∀ k l, U' k * U' l = (β k l)⁻¹ • (U' l * U' k)) ∧
      (∀ k l, ∃ c : ℂ, star c * c = 1 ∧ U k * U l = c • U (@HAdd.hAdd _ _ _ (@instHAdd _ instG.toAdd) k l)) ∧
      (∀ k l, ∃ c : ℂ, star c * c = 1 ∧ U' k * U' l = c • U' (@HAdd.hAdd _ _ _ (@instHAdd _ instG.toAdd) k l)) ∧
      (∀ k,
        let loc : Fin 8 → Matrix (Fin D) (Fin D) ℂ := fun v =>
          if v = Pδ.e (0, 0) then U k
          else if v = Pδ.e (0, 1) then M k
          else if v = Pδ.e (1, 0) then U' k
          else if v = Pδ.e (1, 1) then M' k
          else 1
        globalLocalOp loc *ᵥ Ψ = Ψ) ∧
      (∀ k l,
        let loc := fun m => fun v : Fin 8 =>
          if v = Pδ.e (0, 0) then U m
          else if v = Pδ.e (0, 1) then M m
          else if v = Pδ.e (1, 0) then U' m
          else if v = Pδ.e (1, 1) then M' m
          else 1
        globalLocalOp (loc k) * globalLocalOp (loc l) =
          globalLocalOp (loc (@HAdd.hAdd _ _ _ (@instHAdd _ instG.toAdd) k l))) := by
  classical
  have hD0 : 0 < D := by omega
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD0.ne'
  let j0 : Fin (D ^ 2) := ⟨0, pow_pos hD0 2⟩
  let A := Bδ.A 0
  let B := Bδ.A 1
  let C := Bγ.A 0
  let F := Bγ.A 1
  let U : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => A j * (A j0)ᴴ
  let U' : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => B j * (B j0)ᴴ
  let M : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => ((A j0)ᴴ * (U j)ᴴ * A j0)ᵀ
  let M' : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => ((B j0)ᴴ * (U' j)ᴴ * B j0)ᵀ
  have hU_unit : ∀ j, U j ∈ Matrix.unitaryGroup (Fin D) ℂ := fun j =>
    Submonoid.mul_mem _ (Bδ.unitary 0 j) (Unitary.star_mem (Bδ.unitary 0 j0))
  have hU'_unit : ∀ j, U' j ∈ Matrix.unitaryGroup (Fin D) ℂ := fun j =>
    Submonoid.mul_mem _ (Bδ.unitary 1 j) (Unitary.star_mem (Bδ.unitary 1 j0))
  have hUL : ∀ {X : Matrix (Fin D) (Fin D) ℂ}, X ∈ Matrix.unitaryGroup (Fin D) ℂ → Xᴴ * X = 1 :=
    fun h => by have := Matrix.mem_unitaryGroup_iff'.mp h; rwa [Matrix.star_eq_conjTranspose] at this
  have hUR : ∀ {X : Matrix (Fin D) (Fin D) ℂ}, X ∈ Matrix.unitaryGroup (Fin D) ℂ → X * Xᴴ = 1 :=
    fun h => by have := Matrix.mem_unitaryGroup_iff.mp h; rwa [Matrix.star_eq_conjTranspose] at this
  have hU_orth : ∀ j k, Matrix.trace ((U j)ᴴ * U k) = if j = k then (D : ℂ) else 0 := by
    intro j k
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Matrix.trace (A j0 * (A j)ᴴ * (A k * (A j0)ᴴ))
        = Matrix.trace ((A j0 * (A j)ᴴ * A k) * (A j0)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A j0)ᴴ * (A j0 * ((A j)ᴴ * A k))) := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A j)ᴴ * A k) := by
          rw [← Matrix.mul_assoc (A j0)ᴴ (A j0), hUL (Bδ.unitary 0 j0), Matrix.one_mul]
      _ = if j = k then (D : ℂ) else 0 := Bδ.hs_orth 0 j k
  have hU'_orth : ∀ j k, Matrix.trace ((U' j)ᴴ * U' k) = if j = k then (D : ℂ) else 0 := by
    intro j k
    dsimp only [U']
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Matrix.trace (B j0 * (B j)ᴴ * (B k * (B j0)ᴴ))
        = Matrix.trace ((B j0 * (B j)ᴴ * B k) * (B j0)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((B j0)ᴴ * (B j0 * ((B j)ᴴ * B k))) := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((B j)ᴴ * B k) := by
          rw [← Matrix.mul_assoc (B j0)ᴴ (B j0), hUL (Bδ.unitary 1 j0), Matrix.one_mul]
      _ = if j = k then (D : ℂ) else 0 := Bδ.hs_orth 1 j k
  -- Step 2a: Equate the plane marginal `ρ_Pl` in the `δ`-basis and `γ`-basis:
  have hplane_eq : ∀ (xa xb xc xd xa' xb' xc' xd' : Fin D),
      (∑ j : Fin (D ^ 2), (A j xa xb * B j xc xd) * star (A j xa' xb' * B j xc' xd')) =
      (∑ k : Fin (D ^ 2), (C k xa xc * F k xb xd) * star (C k xa' xc' * F k xb' xd')) := by
    intro xa xb xc xd xa' xb' xc' xd'
    let Pl : Finset (Fin 8) := {Pδ.e (0, 0), Pδ.e (0, 1), Pδ.e (1, 0), Pδ.e (1, 1)}
    -- Helper computing `D^4 * marginal (pureDensity Ψ) Pl` from any `Step1Basis P Ψ` whose first 2 pairs are `Pl`:
    have hcalc_marg : ∀ (P : GoodPairPartition) (BP : Step1Basis P Ψ)
        (x00 x01 x10 x11 y00 y01 y10 y11 : Fin D),
        let PlP : Finset (Fin 8) := {P.e (0, 0), P.e (0, 1), P.e (1, 0), P.e (1, 1)}
        let u1 : Quantum.SubCfg (fun _ : Fin 8 => D) PlP := fun ⟨v, _⟩ =>
          if v = P.e (0, 0) then x00
          else if v = P.e (0, 1) then x01
          else if v = P.e (1, 0) then x10
          else x11
        let u2 : Quantum.SubCfg (fun _ : Fin 8 => D) PlP := fun ⟨v, _⟩ =>
          if v = P.e (0, 0) then y00
          else if v = P.e (0, 1) then y01
          else if v = P.e (1, 0) then y10
          else y11
        ((D : ℂ) ^ 4) * Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) PlP u1 u2 =
          ∑ j : Fin (D ^ 2), (BP.A 0 j x00 x01 * BP.A 1 j x10 x11) *
            star (BP.A 0 j y00 y01 * BP.A 1 j y10 y11) := by
      intro P BP x00 x01 x10 x11 y00 y01 y10 y11 PlP u1 u2
      let eC : ((Fin D × Fin D) × (Fin D × Fin D)) ≃ Quantum.SubCfg (fun _ : Fin 8 => D) PlPᶜ :=
        { toFun := fun ⟨⟨a2, b2⟩, ⟨a3, b3⟩⟩ ⟨v, _⟩ =>
            if v = P.e (2, 0) then a2
            else if v = P.e (2, 1) then b2
            else if v = P.e (3, 0) then a3
            else b3
          invFun := fun w =>
            ((w ⟨P.e (2, 0), by
                rw [Finset.mem_compl]; simp only [PlP, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this⟩⟩,
              w ⟨P.e (2, 1), by
                rw [Finset.mem_compl]; simp only [PlP, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this⟩⟩),
             (w ⟨P.e (3, 0), by
                rw [Finset.mem_compl]; simp only [PlP, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this⟩⟩,
              w ⟨P.e (3, 1), by
                rw [Finset.mem_compl]; simp only [PlP, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this,
                       fun h => by have := P.e.injective h; simp at this⟩⟩))
          left_inv := fun ⟨⟨a2, b2⟩, ⟨a3, b3⟩⟩ => by
            have hne : ∀ {p q : Fin 4 × Fin 2}, p ≠ q → P.e p ≠ P.e q := fun h he => h (P.e.injective he)
            apply Prod.ext <;> apply Prod.ext <;> simp [hne]
          right_inv := fun w => by
            funext ⟨v, hv⟩
            have hne : ∀ {p q : Fin 4 × Fin 2}, p ≠ q → P.e p ≠ P.e q := fun h he => h (P.e.injective he)
            rcases h : P.e.symm v with ⟨r, b⟩
            have hveq : P.e (r, b) = v := by rw [← h, P.e.apply_symm_apply]
            have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
            have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
            rcases hr4 with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl
            · exfalso; exact Finset.mem_compl.mp hv (by simp [PlP, ← hveq])
            · exfalso; exact Finset.mem_compl.mp hv (by simp [PlP, ← hveq])
            · exfalso; exact Finset.mem_compl.mp hv (by simp [PlP, ← hveq])
            · exfalso; exact Finset.mem_compl.mp hv (by simp [PlP, ← hveq])
            · simp [← hveq]; exact congrArg w (Subtype.ext hveq)
            · simp [← hveq, hne]; exact congrArg w (Subtype.ext hveq)
            · simp [← hveq, hne]; exact congrArg w (Subtype.ext hveq)
            · simp [← hveq, hne]; exact congrArg w (Subtype.ext hveq) }
      have hne_P : ∀ {p q : Fin 4 × Fin 2}, p ≠ q → P.e p ≠ P.e q := fun h he => h (P.e.injective he)
      have heval_u1 : ∀ w : (Fin D × Fin D) × (Fin D × Fin D),
          Ψ (Quantum.mergeCfg PlP u1 (eC w)) =
          ((D : ℂ) ^ 3)⁻¹ * ∑ j : Fin (D ^ 2),
            BP.A 0 j x00 x01 * BP.A 1 j x10 x11 * BP.A 2 j w.1.1 w.1.2 * BP.A 3 j w.2.1 w.2.2 := by
        intro ⟨⟨a2, b2⟩, ⟨a3, b3⟩⟩
        rw [BP.ghz_exp]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.prod_univ_four]
        have hnot20 : P.e (2, 0) ∉ PlP := by simp [PlP, hne_P]
        have hnot21 : P.e (2, 1) ∉ PlP := by simp [PlP, hne_P]
        have hnot30 : P.e (3, 0) ∉ PlP := by simp [PlP, hne_P]
        have hnot31 : P.e (3, 1) ∉ PlP := by simp [PlP, hne_P]
        simp [Quantum.mergeCfg, PlP, u1, eC, hnot20, hnot21, hnot30, hnot31, hne_P]
      have heval_u2 : ∀ w : (Fin D × Fin D) × (Fin D × Fin D),
          Ψ (Quantum.mergeCfg PlP u2 (eC w)) =
          ((D : ℂ) ^ 3)⁻¹ * ∑ j : Fin (D ^ 2),
            BP.A 0 j y00 y01 * BP.A 1 j y10 y11 * BP.A 2 j w.1.1 w.1.2 * BP.A 3 j w.2.1 w.2.2 := by
        intro ⟨⟨a2, b2⟩, ⟨a3, b3⟩⟩
        rw [BP.ghz_exp]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.prod_univ_four]
        have hnot20 : P.e (2, 0) ∉ PlP := by simp [PlP, hne_P]
        have hnot21 : P.e (2, 1) ∉ PlP := by simp [PlP, hne_P]
        have hnot30 : P.e (3, 0) ∉ PlP := by simp [PlP, hne_P]
        have hnot31 : P.e (3, 1) ∉ PlP := by simp [PlP, hne_P]
        simp [Quantum.mergeCfg, PlP, u2, eC, hnot20, hnot21, hnot30, hnot31, hne_P]
      simp only [Quantum.marginal, Quantum.ptraceRight, Quantum.pureDensity, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
      rw [← Equiv.sum_comp eC, Fintype.sum_prod_type]
      simp_rw [heval_u1, heval_u2]
      have hD3_st : star (((D : ℂ) ^ 3)⁻¹) = ((D : ℂ) ^ 3)⁻¹ := by simp
      have hexp_m : ∀ w2 w3 : Fin D × Fin D,
          (((D : ℂ) ^ 3)⁻¹ * ∑ j : Fin (D ^ 2), BP.A 0 j x00 x01 * BP.A 1 j x10 x11 * BP.A 2 j w2.1 w2.2 * BP.A 3 j w3.1 w3.2) *
          star (((D : ℂ) ^ 3)⁻¹ * ∑ k : Fin (D ^ 2), BP.A 0 k y00 y01 * BP.A 1 k y10 y11 * BP.A 2 k w2.1 w2.2 * BP.A 3 k w3.1 w3.2) =
          ∑ j : Fin (D ^ 2), ∑ k : Fin (D ^ 2),
            ((D : ℂ) ^ 3)⁻¹ * (BP.A 0 j x00 x01 * BP.A 1 j x10 x11 * BP.A 2 j w2.1 w2.2 * BP.A 3 j w3.1 w3.2) *
            (star (BP.A 0 k y00 y01 * BP.A 1 k y10 y11 * BP.A 2 k w2.1 w2.2 * BP.A 3 k w3.1 w3.2) * ((D : ℂ) ^ 3)⁻¹) := fun w2 w3 => by
        rw [star_mul', hD3_st, star_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hexp_m]
      trans ((D : ℂ) ^ 4) * ∑ j : Fin (D ^ 2), ∑ k : Fin (D ^ 2),
          ((D : ℂ) ^ 6)⁻¹ * (BP.A 0 j x00 x01 * BP.A 1 j x10 x11 * star (BP.A 0 k y00 y01 * BP.A 1 k y10 y11)) *
          Matrix.trace ((BP.A 2 k)ᴴ * BP.A 2 j) * Matrix.trace ((BP.A 3 k)ᴴ * BP.A 3 j)
      · congr 1
        rw [Finset.sum_comm]
        trans ∑ w3 : Fin D × Fin D, ∑ j : Fin (D ^ 2), ∑ k : Fin (D ^ 2), ∑ w2 : Fin D × Fin D,
            ((D : ℂ) ^ 3)⁻¹ * (BP.A 0 j x00 x01 * BP.A 1 j x10 x11 * BP.A 2 j w2.1 w2.2 * BP.A 3 j w3.1 w3.2) *
            (star (BP.A 0 k y00 y01 * BP.A 1 k y10 y11 * BP.A 2 k w2.1 w2.2 * BP.A 3 k w3.1 w3.2) * ((D : ℂ) ^ 3)⁻¹)
        · refine Finset.sum_congr rfl fun w3 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          have htr_prod : ∀ (t : Fin 4),
              (∑ b : Fin D, ∑ a : Fin D, star (BP.A t k a b) * BP.A t j a b) =
              ∑ w : Fin D × Fin D, star (BP.A t k w.1 w.2) * BP.A t j w.1 w.2 := by
            intro t; rw [Fintype.sum_prod_type, Finset.sum_comm]
          rw [htr_prod 2, htr_prod 3, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w3 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w2 _ => ?_
          simp only [star_mul']
          have h6 : ((D : ℂ) ^ 3)⁻¹ * ((D : ℂ) ^ 3)⁻¹ = ((D : ℂ) ^ 6)⁻¹ := by field_simp [hD_ne]
          rw [← h6]; ring
      · simp_rw [BP.hs_orth 2, BP.hs_orth 3]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          have h1 : (D : ℂ) ^ 4 * (((D : ℂ) ^ 6)⁻¹ * (D : ℂ) * (D : ℂ)) = 1 := by
            field_simp [hD_ne]
          calc (D : ℂ) ^ 4 * (((D : ℂ) ^ 6)⁻¹ *
                  (BP.A 0 j x00 x01 * BP.A 1 j x10 x11 * star (BP.A 0 j y00 y01 * BP.A 1 j y10 y11)) *
                  (D : ℂ) * (D : ℂ))
              = ((D : ℂ) ^ 4 * (((D : ℂ) ^ 6)⁻¹ * (D : ℂ) * (D : ℂ))) *
                  (BP.A 0 j x00 x01 * BP.A 1 j x10 x11 * star (BP.A 0 j y00 y01 * BP.A 1 j y10 y11)) := by ring
            _ = BP.A 0 j x00 x01 * BP.A 1 j x10 x11 * star (BP.A 0 j y00 y01 * BP.A 1 j y10 y11) := by
                  rw [h1, one_mul]
        · intro k _ hkj; simp [hkj]
        · intro hm; exact absurd (Finset.mem_univ j) hm
    have hPl_eq : ({Pγ.e (0, 0), Pγ.e (0, 1), Pγ.e (1, 0), Pγ.e (1, 1)} : Finset (Fin 8)) = Pl := by
      simp only [Pl, ha, hb, hc, hd]; ext v; simp; tauto
    have hδ := hcalc_marg Pδ Bδ xa xb xc xd xa' xb' xc' xd'
    have hγ := hcalc_marg Pγ Bγ xa xc xb xd xa' xc' xb' xd'
    rw [← hδ, ← hγ]
    congr 1
    -- Both sides evaluate `marginal (pureDensity Ψ) Pl` at the exact same configurations `(u1, u2)`!
    have hneδ : ∀ {p q : Fin 4 × Fin 2}, p ≠ q → Pδ.e p ≠ Pδ.e q := fun h he => h (Pδ.e.injective he)
    simp only [Quantum.marginal, Quantum.ptraceRight, Quantum.pureDensity, Matrix.of_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
    let eC : Quantum.SubCfg (fun _ : Fin 8 => D) Plᶜ ≃
        Quantum.SubCfg (fun _ : Fin 8 => D) ({Pγ.e (0, 0), Pγ.e (0, 1), Pγ.e (1, 0), Pγ.e (1, 1)} : Finset (Fin 8))ᶜ :=
      { toFun := fun w v => w ⟨v.1, by simpa [hPl_eq] using v.2⟩
        invFun := fun w v => w ⟨v.1, by simpa [← hPl_eq] using v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eC.symm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hm1 : ∀ (a0 b0 c0 d0 : Fin D),
        Quantum.mergeCfg Pl
          (fun ⟨v, _⟩ => if v = Pδ.e (0, 0) then a0 else if v = Pδ.e (0, 1) then b0
            else if v = Pδ.e (1, 0) then c0 else d0) (eC.symm w) =
        Quantum.mergeCfg {Pγ.e (0, 0), Pγ.e (0, 1), Pγ.e (1, 0), Pγ.e (1, 1)}
          (fun ⟨v, _⟩ => if v = Pγ.e (0, 0) then a0 else if v = Pγ.e (0, 1) then c0
            else if v = Pγ.e (1, 0) then b0 else d0) w := by
      intro a0 b0 c0 d0; funext v
      by_cases hv : v ∈ Pl
      · have hvγ : v ∈ ({Pγ.e (0, 0), Pγ.e (0, 1), Pγ.e (1, 0), Pγ.e (1, 1)} : Finset (Fin 8)) := hPl_eq.symm ▸ hv
        simp only [Quantum.mergeCfg, hv, ↓reduceDIte, ha, hb, hc, hd]
        simp only [Pl, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> simp [hneδ]
      · have hvγ : v ∉ ({Pγ.e (0, 0), Pγ.e (0, 1), Pγ.e (1, 0), Pγ.e (1, 1)} : Finset (Fin 8)) := by
          rwa [hPl_eq]
        simp [Quantum.mergeCfg, hv, hvγ, eC]
    rw [hm1 xa xb xc xd, hm1 xa' xb' xc' xd']
  -- Step 2b: Define unitary `Q, Q'` from `C, F` and show `M_j = Q * diag(Δ j) * Q'ᴴ`, hence `U_j ⊗ U'_j` commute!
  have hsqrtD_ne : (Real.sqrt (D : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hD0))
  have hsqrtD_sq : (Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) = (D : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg D)
  have hinv_sq : (Real.sqrt (D : ℝ) : ℂ)⁻¹ * (Real.sqrt (D : ℝ) : ℂ)⁻¹ = (D : ℂ)⁻¹ := by
    rw [← mul_inv, hsqrtD_sq]
  have hsqrtD_inv_st : star ((Real.sqrt (D : ℝ) : ℂ)⁻¹) = (Real.sqrt (D : ℝ) : ℂ)⁻¹ := by
    simp
  let Q : Matrix (Fin D × Fin D) (Fin (D ^ 2)) ℂ :=
    Matrix.of fun p k => (Real.sqrt (D : ℝ) : ℂ)⁻¹ * C k p.1 p.2
  let Q' : Matrix (Fin D × Fin D) (Fin (D ^ 2)) ℂ :=
    Matrix.of fun q k => (Real.sqrt (D : ℝ) : ℂ)⁻¹ * star (F k q.1 q.2)
  have hQL : Qᴴ * Q = 1 := by
    ext k1 k2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Q, Matrix.of_apply]
    have htr := Bγ.hs_orth 0 k1 k2
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at htr
    calc ∑ p : Fin D × Fin D, star ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * C k1 p.1 p.2) *
              ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * C k2 p.1 p.2)
        = (D : ℂ)⁻¹ * (∑ y : Fin D, ∑ x : Fin D, star (C k1 x y) * C k2 x y) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            simp only [star_mul', hsqrtD_inv_st]
            calc (Real.sqrt (D : ℝ) : ℂ)⁻¹ * star (C k1 x y) * ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * C k2 x y)
                = ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * (Real.sqrt (D : ℝ) : ℂ)⁻¹) * (star (C k1 x y) * C k2 x y) := by ring
              _ = (D : ℂ)⁻¹ * (star (C k1 x y) * C k2 x y) := by rw [hinv_sq]
      _ = (D : ℂ)⁻¹ * (if k1 = k2 then (D : ℂ) else 0) := by rw [htr]
      _ = if k1 = k2 then 1 else 0 := by
          by_cases h12 : k1 = k2 <;> simp [h12, inv_mul_cancel₀ hD_ne]
  have hQ'L : Q'ᴴ * Q' = 1 := by
    ext k1 k2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Q', Matrix.of_apply]
    have htr := Bγ.hs_orth 1 k2 k1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at htr
    calc ∑ q : Fin D × Fin D, star ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * star (F k1 q.1 q.2)) *
              ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * star (F k2 q.1 q.2))
        = (D : ℂ)⁻¹ * (∑ y : Fin D, ∑ x : Fin D, star (F k2 x y) * F k1 x y) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            simp only [star_mul', star_star, hsqrtD_inv_st]
            calc (Real.sqrt (D : ℝ) : ℂ)⁻¹ * F k1 x y * ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * star (F k2 x y))
                = ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * (Real.sqrt (D : ℝ) : ℂ)⁻¹) * (star (F k2 x y) * F k1 x y) := by ring
              _ = (D : ℂ)⁻¹ * (star (F k2 x y) * F k1 x y) := by rw [hinv_sq]
      _ = (D : ℂ)⁻¹ * (if k2 = k1 then (D : ℂ) else 0) := by rw [htr]
      _ = if k1 = k2 then 1 else 0 := by
          by_cases h12 : k1 = k2 <;> simp [h12, Ne.symm, inv_mul_cancel₀ hD_ne]
  let Mmat : Fin (D ^ 2) → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
    fun j => Matrix.of fun p q => A j p.1 q.1 * B j p.2 q.2
  let Δ : Fin (D ^ 2) → Fin (D ^ 2) → ℂ := fun j k =>
    (D : ℂ)⁻¹ * ∑ p' : Fin D × Fin D, ∑ q' : Fin D × Fin D,
      star (C k p'.1 p'.2 * F k q'.1 q'.2) * Mmat j p' q'
  have hMmat_diag : ∀ j : Fin (D ^ 2), Mmat j = Q * Matrix.diagonal (Δ j) * Q'ᴴ := by
    intro j
    ext p q
    have hsum_lhs : (∑ p' : Fin D × Fin D, ∑ q' : Fin D × Fin D,
        ((D : ℂ) ^ 2)⁻¹ * (∑ j' : Fin (D ^ 2),
          (A j' p.1 q.1 * B j' p.2 q.2) * star (A j' p'.1 q'.1 * B j' p'.2 q'.2)) *
        Mmat j p' q') = Mmat j p q := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      trans ∑ j' : Fin (D ^ 2), ((D : ℂ) ^ 2)⁻¹ * (A j' p.1 q.1 * B j' p.2 q.2) *
          (Matrix.trace ((A j')ᴴ * A j) * Matrix.trace ((B j')ᴴ * B j))
      · rw [Finset.sum_comm]
        trans ∑ q' : Fin D × Fin D, ∑ j' : Fin (D ^ 2), ∑ p' : Fin D × Fin D,
            ((D : ℂ) ^ 2)⁻¹ * (A j' p.1 q.1 * B j' p.2 q.2 * star (A j' p'.1 q'.1 * B j' p'.2 q'.2)) *
            Mmat j p' q'
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Mmat, Matrix.of_apply, Fintype.sum_prod_type]
          calc ∑ q'1 : Fin D, ∑ q'2 : Fin D, ∑ p'1 : Fin D, ∑ p'2 : Fin D,
                  ((D : ℂ) ^ 2)⁻¹ * (A j' p.1 q.1 * B j' p.2 q.2 * star (A j' p'1 q'1 * B j' p'2 q'2)) *
                  (A j p'1 q'1 * B j p'2 q'2)
              = ∑ q'1 : Fin D, ∑ p'1 : Fin D, ∑ q'2 : Fin D, ∑ p'2 : Fin D,
                  ((D : ℂ) ^ 2)⁻¹ * (A j' p.1 q.1 * B j' p.2 q.2) *
                  ((star (A j' p'1 q'1) * A j p'1 q'1) * (star (B j' p'2 q'2) * B j p'2 q'2)) := by
                refine Finset.sum_congr rfl fun q'1 _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p'1 _ => Finset.sum_congr rfl fun q'2 _ =>
                  Finset.sum_congr rfl fun p'2 _ => by simp only [star_mul']; ring
            _ = ((D : ℂ) ^ 2)⁻¹ * (A j' p.1 q.1 * B j' p.2 q.2) *
                  ((∑ q'1 : Fin D, ∑ p'1 : Fin D, star (A j' p'1 q'1) * A j p'1 q'1) *
                   (∑ q'2 : Fin D, ∑ p'2 : Fin D, star (B j' p'2 q'2) * B j p'2 q'2)) := by
                symm
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q'1 _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p'1 _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q'2 _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
      · dsimp only [A, B]
        simp_rw [Bδ.hs_orth 0, Bδ.hs_orth 1]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, Mmat, Matrix.of_apply]
          have h1 : ((D : ℂ) ^ 2)⁻¹ * ((D : ℂ) * (D : ℂ)) = 1 := by field_simp [hD_ne]
          calc ((D : ℂ) ^ 2)⁻¹ * (A j p.1 q.1 * B j p.2 q.2) * ((D : ℂ) * (D : ℂ))
              = (((D : ℂ) ^ 2)⁻¹ * ((D : ℂ) * (D : ℂ))) * (A j p.1 q.1 * B j p.2 q.2) := by ring
            _ = A j p.1 q.1 * B j p.2 q.2 := by rw [h1, one_mul]
        · intro j' _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [← hsum_lhs]
    simp_rw [hplane_eq p.1 q.1 p.2 q.2]
    have hRHS_expand : (Q * Matrix.diagonal (Δ j) * Q'ᴴ) p q =
        ∑ k : Fin (D ^ 2), ∑ p' : Fin D × Fin D, ∑ q' : Fin D × Fin D,
          ((D : ℂ) ^ 2)⁻¹ * (C k p.1 p.2 * F k q.1 q.2 * star (C k p'.1 p'.2 * F k q'.1 q'.2)) * Mmat j p' q' := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Q, Q',
        Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        star_mul', star_star, hsqrtD_inv_st, Δ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [sq, mul_inv, ← hinv_sq]; ring
    rw [hRHS_expand]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ q' : Fin D × Fin D, ∑ k : Fin (D ^ 2), ∑ p' : Fin D × Fin D,
        ((D : ℂ) ^ 2)⁻¹ * (C k p.1 p.2 * F k q.1 q.2 * star (C k p'.1 p'.2 * F k q'.1 q'.2)) * Mmat j p' q'
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  -- Hence `U j ⊗ U' j = Mmat j * (Mmat j0)ᴴ = Q * diag(...) * Qᴴ`, so `(U j ⊗ U' j)` commute pairwise!
  let UU : Fin (D ^ 2) → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
    (fun j => Matrix.of fun p p' => U j p.1 p'.1 * U' j p.2 p'.2)
  have hUU_eq : ∀ j : Fin (D ^ 2), UU j = Mmat j * (Mmat j0)ᴴ := by
    intro j
    ext p p'
    simp only [UU, Mmat, U, U', Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q2 _ => by ring
  have hUU_diag : ∀ j : Fin (D ^ 2),
      UU j = Q * Matrix.diagonal (fun k => Δ j k * star (Δ j0 k)) * Qᴴ := by
    intro j
    rw [hUU_eq j, hMmat_diag j, hMmat_diag j0, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    calc Q * Matrix.diagonal (Δ j) * Q'ᴴ * (Q' * (Matrix.diagonal (star (Δ j0)) * Qᴴ))
        = Q * Matrix.diagonal (Δ j) * (Q'ᴴ * Q') * Matrix.diagonal (star (Δ j0)) * Qᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (Δ j) * Matrix.diagonal (star (Δ j0))) * Qᴴ := by
          rw [hQ'L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.diagonal_mul_diagonal]; rfl
  have hUU_comm : ∀ j k : Fin (D ^ 2), UU j * UU k = UU k * UU j := by
    intro j k
    rw [hUU_diag j, hUU_diag k]
    have hmul : ∀ a b : Fin (D ^ 2) → ℂ,
        (Q * Matrix.diagonal a * Qᴴ) * (Q * Matrix.diagonal b * Qᴴ) =
        Q * Matrix.diagonal (fun i => a i * b i) * Qᴴ := fun a b => by
      calc Q * Matrix.diagonal a * Qᴴ * (Q * Matrix.diagonal b * Qᴴ)
          = Q * Matrix.diagonal a * (Qᴴ * Q) * Matrix.diagonal b * Qᴴ := by simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal a * Matrix.diagonal b) * Qᴴ := by
            rw [hQL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]
    rw [hmul, hmul]
    have hfn : (fun i : Fin (D ^ 2) => (Δ j i * star (Δ j0 i)) * (Δ k i * star (Δ j0 i))) =
        (fun i : Fin (D ^ 2) => (Δ k i * star (Δ j0 i)) * (Δ j i * star (Δ j0 i))) :=
      funext fun i => by ring
    rw [hfn]
  have hUU_mul : ∀ j k : Fin (D ^ 2), UU j * UU k = Matrix.of fun p p' => (U j * U k) p.1 p'.1 * (U' j * U' k) p.2 p'.2 := by
    intro j k
    ext p p'
    simp only [Matrix.mul_apply, UU, Matrix.of_apply, Fintype.sum_prod_type]
    symm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r2 _ => by ring
  -- Extract commutation scalars `β j k` with `U j * U k = β j k • (U k * U j)` and `U' j * U' k = (β j k)⁻¹ • (U' k * U' j)`:
  have hex_β : ∀ j k : Fin (D ^ 2), ∃ c : ℂ,
      U j * U k = c • (U k * U j) ∧ U' j * U' k = c⁻¹ • (U' k * U' j) := by
    intro j k
    have hcomm_entry : ∀ a1 a2 b1 b2 : Fin D,
        (U j * U k) a1 a2 * (U' j * U' k) b1 b2 = (U k * U j) a1 a2 * (U' k * U' j) b1 b2 := by
      intro a1 a2 b1 b2
      have h := congrFun (congrFun (hUU_comm j k) (a1, b1)) (a2, b2)
      rw [hUU_mul j k, hUU_mul k j] at h
      simpa using h
    have hex_U' : ∃ b1 b2 : Fin D, (U' j * U' k) b1 b2 ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : U' j * U' k = 0 := by ext r c; exact hall r c
      have hu := hUL (Submonoid.mul_mem _ (hU'_unit j) (hU'_unit k))
      rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul] at hu
      have h00 := congrFun (congrFun hu ⟨0, hD0⟩) ⟨0, hD0⟩
      simp at h00
    have hex_U : ∃ a1 a2 : Fin D, (U k * U j) a1 a2 ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : U k * U j = 0 := by ext r c; exact hall r c
      have hu := hUL (Submonoid.mul_mem _ (hU_unit k) (hU_unit j))
      rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul] at hu
      have h00 := congrFun (congrFun hu ⟨0, hD0⟩) ⟨0, hD0⟩
      simp at h00
    rcases hex_U' with ⟨b1, b2, hbne⟩
    rcases hex_U with ⟨a1, a2, hane⟩
    let c : ℂ := (U' k * U' j) b1 b2 / (U' j * U' k) b1 b2
    have hUeq : U j * U k = c • (U k * U j) := by
      ext r s
      simp only [Matrix.smul_apply, smul_eq_mul, c]
      have h := hcomm_entry r s b1 b2
      apply mul_right_cancel₀ hbne
      calc (U j * U k) r s * (U' j * U' k) b1 b2
          = (U k * U j) r s * (U' k * U' j) b1 b2 := h
        _ = (U' k * U' j) b1 b2 / (U' j * U' k) b1 b2 * (U k * U j) r s * (U' j * U' k) b1 b2 := by
            symm
            calc (U' k * U' j) b1 b2 / (U' j * U' k) b1 b2 * (U k * U j) r s * (U' j * U' k) b1 b2
                = (U k * U j) r s * ((U' k * U' j) b1 b2 / (U' j * U' k) b1 b2 * (U' j * U' k) b1 b2) := by ring
              _ = (U k * U j) r s * (U' k * U' j) b1 b2 := by rw [div_mul_cancel₀ _ hbne]
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hUeq
      have hu := hUL (Submonoid.mul_mem _ (hU_unit j) (hU_unit k))
      rw [hUeq, Matrix.conjTranspose_zero, Matrix.zero_mul] at hu
      have h00 := congrFun (congrFun hu ⟨0, hD0⟩) ⟨0, hD0⟩
      simp at h00
    have hU'eq : U' j * U' k = c⁻¹ • (U' k * U' j) := by
      ext r s
      simp only [Matrix.smul_apply, smul_eq_mul]
      have h := hcomm_entry a1 a2 r s
      have hUa := congrFun (congrFun hUeq a1) a2
      simp only [Matrix.smul_apply, smul_eq_mul] at hUa
      rw [hUa] at h
      have h2 : c * (U' j * U' k) r s = (U' k * U' j) r s := by
        apply mul_right_cancel₀ hane
        calc c * (U' j * U' k) r s * (U k * U j) a1 a2
            = c * (U k * U j) a1 a2 * (U' j * U' k) r s := by ring
          _ = (U k * U j) a1 a2 * (U' k * U' j) r s := h
          _ = (U' k * U' j) r s * (U k * U j) a1 a2 := by ring
      rw [← h2, inv_mul_cancel_left₀ hc_ne]
    exact ⟨c, hUeq, hU'eq⟩
  let β : Fin (D ^ 2) → Fin (D ^ 2) → ℂ := fun j k => Classical.choose (hex_β j k)
  have hβ_U : ∀ j k, U j * U k = β j k • (U k * U j) :=
    fun j k => (Classical.choose_spec (hex_β j k)).1
  have hβ_U' : ∀ j k, U' j * U' k = (β j k)⁻¹ • (U' k * U' j) :=
    fun j k => (Classical.choose_spec (hex_β j k)).2
  have hβ_conj : ∀ k l, U k * U l * (U k)ᴴ = β k l • U l := fun k l => by
    rw [hβ_U k l, Matrix.smul_mul, Matrix.mul_assoc, hUR (hU_unit k), Matrix.mul_one]
  -- Step 2c: Apply Lemma 10.6 to `(U, β)` and align `U'` via Lemma 10.6(a)!
  rcases OperatorRigidity.lemma10_6_commuting_unitary_basis hD (by simp) U hU_unit hU_orth β hβ_conj with
    ⟨instG, Utilde, hUt0, hUt_scale, _, hNice, hβ_alt⟩
  let addG : Fin (D ^ 2) → Fin (D ^ 2) → Fin (D ^ 2) :=
    @HAdd.hAdd _ _ _ (@instHAdd _ instG.toAdd)
  let zeroG : Fin (D ^ 2) := @Zero.zero _ instG.toZero
  let negG : Fin (D ^ 2) → Fin (D ^ 2) := @Neg.neg _ instG.toNeg
  have hUj0 : U j0 = 1 := hUR (Bδ.unitary 0 j0)
  have hU'j0 : U' j0 = 1 := hUR (Bδ.unitary 1 j0)
  have hzero_eq : zeroG = j0 := by
    rcases hUt_scale zeroG with ⟨c, hc, hUt⟩
    have hUt0' : Utilde zeroG = 1 := hUt0
    rw [hUt0'] at hUt
    by_contra hne
    have htr := hU_orth j0 zeroG
    simp only [Ne.symm hne, ↓reduceIte, hUj0, Matrix.conjTranspose_one, Matrix.one_mul] at htr
    have htr2 : Matrix.trace (U zeroG) = star c * (D : ℂ) := by
      have hU0 : U zeroG = star c • 1 := by
        calc U zeroG = (star c * c) • U zeroG := by rw [hc, one_smul]
          _ = star c • (c • U zeroG) := (smul_smul _ _ _).symm
          _ = star c • 1 := by rw [← hUt]
      rw [hU0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [htr2] at htr
    have hsc_ne : star c ≠ 0 := fun h0 => by simp [h0] at hc
    exact mul_ne_zero hsc_ne hD_ne htr
  -- Closure of `U` under `addG` up to unit-modulus scalar:
  have hU_mul_add : ∀ k l : Fin (D ^ 2), ∃ c : ℂ, star c * c = 1 ∧ U k * U l = c • U (addG k l) := by
    intro k l
    rcases hNice.mul_up_to_scalar (Multiplicative.ofAdd k) (Multiplicative.ofAdd l) with ⟨c0, hc0⟩
    have hc0' : Utilde k * Utilde l = c0 • Utilde (addG k l) := hc0
    rcases hUt_scale k with ⟨ck, hck, hUk⟩
    rcases hUt_scale l with ⟨cl, hcl, hUl⟩
    rcases hUt_scale (addG k l) with ⟨ckl, hckl, hUkl⟩
    rw [hUk, hUl, hUkl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul] at hc0'
    let c : ℂ := star ck * star cl * (c0 * ckl)
    have hmul : U k * U l = c • U (addG k l) := by
      calc U k * U l = (star ck * star cl) • ((ck * cl) • (U k * U l)) := by
            rw [smul_smul]
            have h1 : star ck * star cl * (ck * cl) = 1 := by
              calc star ck * star cl * (ck * cl) = (star ck * ck) * (star cl * cl) := by ring
                _ = 1 := by rw [hck, hcl, mul_one]
            rw [h1, one_smul]
        _ = (star ck * star cl) • ((c0 * ckl) • U (addG k l)) := by rw [hc0']
        _ = c • U (addG k l) := smul_smul _ _ _
    have hc_unit : star c * c = 1 := by
      have h1 := hUL (Submonoid.mul_mem _ (hU_unit k) (hU_unit l))
      rw [hmul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hUL (hU_unit (addG k l))] at h1
      simpa using congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
    exact ⟨c, hc_unit, hmul⟩
  -- Closure of `U'` under `addG` with the EXACT SAME group law via Lemma 10.6(a):
  have hU'_conj : ∀ k l, U' k * U' l * (U' k)ᴴ = (β k l)⁻¹ • U' l := fun k l => by
    rw [hβ_U' k l, Matrix.smul_mul, Matrix.mul_assoc, hUR (hU'_unit k), Matrix.mul_one]
  have hU'_mul_add : ∀ k l : Fin (D ^ 2), ∃ c : ℂ, star c * c = 1 ∧ U' k * U' l = c • U' (addG k l) := by
    intro k l
    have hY_ne : U' k * U' l ≠ 0 := fun h0 => by
      have h1 := hUL (Submonoid.mul_mem _ (hU'_unit k) (hU'_unit l))
      rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul] at h1
      have h00 := congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
      simp at h00
    have hY_eig : ∀ m : Fin (D ^ 2), U' m * (U' k * U' l) * (U' m)ᴴ = (β m (addG k l))⁻¹ • (U' k * U' l) := by
      intro m
      have hmr : β m (addG k l) = β m k * β m l := hβ_alt.map_add_right m k l
      calc U' m * (U' k * U' l) * (U' m)ᴴ
          = (U' m * U' k * (U' m)ᴴ) * (U' m * U' l * (U' m)ᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (U' m)ᴴ (U' m), hUL (hU'_unit m), Matrix.one_mul]
        _ = ((β m k)⁻¹ • U' k) * ((β m l)⁻¹ • U' l) := by rw [hU'_conj m k, hU'_conj m l]
        _ = ((β m k)⁻¹ * (β m l)⁻¹) • (U' k * U' l) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (β m (addG k l))⁻¹ • (U' k * U' l) := by rw [hmr, mul_inv]
    rcases OperatorRigidity.lemma10_6_part_a hD0 (by simp) U' hU'_unit hU'_orth
        (fun m n => (β m n)⁻¹) hU'_conj hY_ne hY_eig with ⟨t, ⟨c, _, hmul, hβeq⟩, _⟩
    have ht_eq : t = addG k l := by
      have hadd_zero : ∀ x, addG x zeroG = x := fun x => @add_zero _ instG.toAddMonoid.toAddZeroClass x
      have hneg_add : ∀ x, addG (negG x) x = zeroG := fun x => @neg_add_cancel _ instG.toAddGroup x
      have hadd_neg_eq : ∀ x y, addG x (negG y) = zeroG → x = y := fun x y h => by
        have h1 : addG (addG x (negG y)) y = addG zeroG y := congrArg (fun z => addG z y) h
        have h2 : addG (addG x (negG y)) y = addG x (addG (negG y) y) := @add_assoc _ instG.toAddSemigroup x (negG y) y
        have h3 : addG zeroG y = y := @zero_add _ instG.toAddMonoid.toAddZeroClass y
        rw [h2, hneg_add, hadd_zero, h3] at h1
        exact h1
      have hdiff : addG t (negG (addG k l)) = zeroG := by
        refine hβ_alt.nondeg (addG t (negG (addG k l))) fun m => ?_
        have hinv_eq : β m t = β m (addG k l) := inv_injective (hβeq m)
        have hskew : ∀ x y, β x y * β y x = 1 := fun x y => by
          have h := hβ_alt.alt (addG x y)
          have hl : β (addG x y) (addG x y) = β x (addG x y) * β y (addG x y) :=
            hβ_alt.map_add_left x y (addG x y)
          have hr1 : β x (addG x y) = β x x * β x y := hβ_alt.map_add_right x x y
          have hr2 : β y (addG x y) = β y x * β y y := hβ_alt.map_add_right y x y
          rw [hl, hr1, hr2, hβ_alt.alt x, hβ_alt.alt y, one_mul, mul_one] at h
          exact h
        have h0R : ∀ x, β x zeroG = 1 := fun x => by
          have h : β x (addG zeroG zeroG) = β x zeroG * β x zeroG := hβ_alt.map_add_right x zeroG zeroG
          rw [hadd_zero] at h
          have hne : β x zeroG ≠ 0 := fun h0 => by have := hskew x zeroG; simp [h0] at this
          exact mul_left_cancel₀ hne (by rw [mul_one]; exact h.symm)
        have hnegR : ∀ x y, β x (negG y) = (β x y)⁻¹ := fun x y => by
          have h : β x (addG (negG y) y) = β x (negG y) * β x y := hβ_alt.map_add_right x (negG y) y
          rw [hneg_add, h0R] at h
          exact eq_inv_of_mul_eq_one_left h.symm
        have hne : β m (addG k l) ≠ 0 := fun h0 => by have := hskew m (addG k l); simp [h0] at this
        have h1 : β m (addG t (negG (addG k l))) = 1 := by
          have hr : β m (addG t (negG (addG k l))) = β m t * β m (negG (addG k l)) :=
            hβ_alt.map_add_right m t (negG (addG k l))
          rw [hr, hnegR, hinv_eq, mul_inv_cancel₀ hne]
        have h2 := hskew (addG t (negG (addG k l))) m
        rw [h1, mul_one] at h2
        exact h2
      exact hadd_neg_eq t (addG k l) hdiff
    subst ht_eq
    have hc_unit : star c * c = 1 := by
      have h1 := hUL (Submonoid.mul_mem _ (hU'_unit k) (hU'_unit l))
      rw [hmul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hUL (hU'_unit (addG k l))] at h1
      simpa using congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
    exact ⟨c, hc_unit, hmul⟩
  -- Step 2d: Check `S_Π k *ᵥ Ψ = Ψ` and `S_Π k * S_Π l = S_Π (k + l)`:
  have hβ_ne : ∀ k l, β k l ≠ 0 := fun k l h0 => by
    have h1 := hUL (Submonoid.mul_mem _ (hU_unit k) (hU_unit l))
    rw [hβ_U k l, h0, zero_smul, Matrix.conjTranspose_zero, Matrix.zero_mul] at h1
    have h00 := congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
    simp at h00
  have hUM_act : ∀ k j, U k * A j * (M k)ᵀ = β k j • A j := by
    intro k j
    dsimp only [M]
    rw [Matrix.transpose_transpose]
    have hAj : A j = U j * A j0 := by
      dsimp only [U]; rw [Matrix.mul_assoc, hUL (Bδ.unitary 0 j0), Matrix.mul_one]
    calc U k * A j * ((A j0)ᴴ * (U k)ᴴ * A j0)
        = U k * (U j * A j0) * ((A j0)ᴴ * (U k)ᴴ * A j0) := by rw [← hAj]
      _ = (U k * U j * (U k)ᴴ) * A j0 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (A j0) (A j0)ᴴ, hUR (Bδ.unitary 0 j0), Matrix.one_mul]
      _ = (β k j • U j) * A j0 := by rw [hβ_conj k j]
      _ = β k j • A j := by rw [Matrix.smul_mul, ← hAj]
  have hU'M'_act : ∀ k j, U' k * B j * (M' k)ᵀ = (β k j)⁻¹ • B j := by
    intro k j
    dsimp only [M']
    rw [Matrix.transpose_transpose]
    have hBj : B j = U' j * B j0 := by
      dsimp only [U']; rw [Matrix.mul_assoc, hUL (Bδ.unitary 1 j0), Matrix.mul_one]
    calc U' k * B j * ((B j0)ᴴ * (U' k)ᴴ * B j0)
        = U' k * (U' j * B j0) * ((B j0)ᴴ * (U' k)ᴴ * B j0) := by rw [← hBj]
      _ = (U' k * U' j * (U' k)ᴴ) * B j0 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (B j0) (B j0)ᴴ, hUR (Bδ.unitary 1 j0), Matrix.one_mul]
      _ = ((β k j)⁻¹ • U' j) * B j0 := by rw [hU'_conj k j]
      _ = (β k j)⁻¹ • B j := by rw [Matrix.smul_mul, ← hBj]
  have hneδ : ∀ {p q : Fin 4 × Fin 2}, p ≠ q → Pδ.e p ≠ Pδ.e q := fun h he => h (Pδ.e.injective he)
  refine ⟨instG, β, hzero_eq, hβ_alt, hβ_U, hβ_U', hU_mul_add, hU'_mul_add, ?_, ?_⟩
  · intro k
    funext x
    let loc : ∀ v : Fin 8, Matrix (Fin D) (Fin D) ℂ := fun v =>
      if v = Pδ.e (0, 0) then U k
      else if v = Pδ.e (0, 1) then M k
      else if v = Pδ.e (1, 0) then U' k
      else if v = Pδ.e (1, 1) then M' k
      else 1
    simp only [Matrix.mulVec, dotProduct, globalLocalOp, Matrix.of_apply]
    simp_rw [Bδ.ghz_exp]
    trans ((D : ℂ) ^ 3)⁻¹ * ∑ j : Fin (D ^ 2), ∑ y : Fin 8 → Fin D,
        (∏ v : Fin 8, loc v (x v) (y v)) * ∏ r : Fin 4, Bδ.A r j (y (Pδ.e (r, 0))) (y (Pδ.e (r, 1)))
    · rw [Finset.mul_sum]
      trans ∑ y : Fin 8 → Fin D, ∑ j : Fin (D ^ 2),
          ((D : ℂ) ^ 3)⁻¹ * ((∏ v : Fin 8, loc v (x v) (y v)) *
            ∏ r : Fin 4, Bδ.A r j (y (Pδ.e (r, 0))) (y (Pδ.e (r, 1))))
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      -- Reindex `y : Fin 8 → Fin D` as `f : Fin 4 → Fin D × Fin D` via `Pδ.e`:
      let eY : (Fin 4 → Fin D × Fin D) ≃ (Fin 8 → Fin D) :=
        { toFun := fun f v => let p := Pδ.e.symm v; if p.2 = 0 then (f p.1).1 else (f p.1).2
          invFun := fun y r => (y (Pδ.e (r, 0)), y (Pδ.e (r, 1)))
          left_inv := fun f => by
            funext r
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp [h10]
          right_inv := fun y => by
            funext v; rcases h : Pδ.e.symm v with ⟨r, b⟩
            have hv : Pδ.e (r, b) = v := by rw [← h, Pδ.e.apply_symm_apply]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
            rcases hb with rfl | rfl <;> simp [h, hv, h10] }
      rw [← Equiv.sum_comp eY]
      have hterm : ∀ f : Fin 4 → Fin D × Fin D,
          (∏ v : Fin 8, loc v (x v) (eY f v)) *
            (∏ r : Fin 4, Bδ.A r j (eY f (Pδ.e (r, 0))) (eY f (Pδ.e (r, 1)))) =
          ∏ r : Fin 4,
            (loc (Pδ.e (r, 0)) (x (Pδ.e (r, 0))) (f r).1 *
             Bδ.A r j (f r).1 (f r).2 *
             loc (Pδ.e (r, 1)) (x (Pδ.e (r, 1))) (f r).2) := by
        intro f
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have heY0 : ∀ r : Fin 4, eY f (Pδ.e (r, 0)) = (f r).1 := fun r => by simp [eY]
        have heY1 : ∀ r : Fin 4, eY f (Pδ.e (r, 1)) = (f r).2 := fun r => by simp [eY, h10]
        rw [← Equiv.prod_comp Pδ.e (fun v => loc v (x v) (eY f v)), Fintype.prod_prod_type]
        simp_rw [Fin.prod_univ_two, heY0, heY1, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => by ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun r (ab : Fin D × Fin D) =>
        loc (Pδ.e (r, 0)) (x (Pδ.e (r, 0))) ab.1 *
        Bδ.A r j ab.1 ab.2 *
        loc (Pδ.e (r, 1)) (x (Pδ.e (r, 1))) ab.2)]
      have hpair_eval : ∀ (L R X : Matrix (Fin D) (Fin D) ℂ) (a b : Fin D),
          (∑ ab : Fin D × Fin D, L a ab.1 * X ab.1 ab.2 * R b ab.2) = (L * X * Rᵀ) a b := by
        intro L R X a b
        rw [Fintype.sum_prod_type]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => by rw [Finset.sum_mul]
      simp_rw [hpair_eval]
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      have hloc00 : loc (Pδ.e (0, 0)) = U k := by simp [loc]
      have hloc01 : loc (Pδ.e (0, 1)) = M k := by simp [loc, hneδ]
      have hloc10 : loc (Pδ.e (1, 0)) = U' k := by simp [loc, hneδ]
      have hloc11 : loc (Pδ.e (1, 1)) = M' k := by simp [loc, hneδ]
      have hloc20 : loc (Pδ.e (2, 0)) = 1 := by simp [loc, hneδ]
      have hloc21 : loc (Pδ.e (2, 1)) = 1 := by simp [loc, hneδ]
      have hloc30 : loc (Pδ.e (3, 0)) = 1 := by simp [loc, hneδ]
      have hloc31 : loc (Pδ.e (3, 1)) = 1 := by simp [loc, hneδ]
      rw [hloc00, hloc01, hloc10, hloc11, hloc20, hloc21, hloc30, hloc31,
          Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
      change (U k * A j * (M k)ᵀ) _ _ * (U' k * B j * (M' k)ᵀ) _ _ * _ * _ =
          A j _ _ * B j _ _ * _ * _
      rw [hUM_act k j, hU'M'_act k j]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hcan : β k j * (β k j)⁻¹ = 1 := mul_inv_cancel₀ (hβ_ne k j)
      calc (β k j * A j (x (Pδ.e (0, 0))) (x (Pδ.e (0, 1)))) *
            ((β k j)⁻¹ * B j (x (Pδ.e (1, 0))) (x (Pδ.e (1, 1)))) *
            Bδ.A 2 j (x (Pδ.e (2, 0))) (x (Pδ.e (2, 1))) *
            Bδ.A 3 j (x (Pδ.e (3, 0))) (x (Pδ.e (3, 1)))
          = (β k j * (β k j)⁻¹) *
            (A j (x (Pδ.e (0, 0))) (x (Pδ.e (0, 1))) * B j (x (Pδ.e (1, 0))) (x (Pδ.e (1, 1))) *
             Bδ.A 2 j (x (Pδ.e (2, 0))) (x (Pδ.e (2, 1))) * Bδ.A 3 j (x (Pδ.e (3, 0))) (x (Pδ.e (3, 1)))) := by ring
        _ = _ := by rw [hcan, one_mul]
  · intro k l
    rcases hU_mul_add k l with ⟨c, hc_unit, hUkl⟩
    rcases hU'_mul_add k l with ⟨c', hc'_unit, hU'kl⟩
    have hMkl : M k * M l = star c • M (addG k l) := by
      dsimp only [M]
      rw [← Matrix.transpose_mul, ← Matrix.transpose_smul]
      congr 1
      calc (A j0)ᴴ * (U l)ᴴ * A j0 * ((A j0)ᴴ * (U k)ᴴ * A j0)
          = (A j0)ᴴ * (U l)ᴴ * (A j0 * (A j0)ᴴ) * (U k)ᴴ * A j0 := by simp only [Matrix.mul_assoc]
        _ = (A j0)ᴴ * ((U l)ᴴ * (U k)ᴴ) * A j0 := by rw [hUR (Bδ.unitary 0 j0), Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (A j0)ᴴ * (U k * U l)ᴴ * A j0 := by rw [← Matrix.conjTranspose_mul]
        _ = (A j0)ᴴ * (c • U (addG k l))ᴴ * A j0 := by rw [hUkl]
        _ = star c • ((A j0)ᴴ * (U (addG k l))ᴴ * A j0) := by
            rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
    have hM'kl : M' k * M' l = star c' • M' (addG k l) := by
      dsimp only [M']
      rw [← Matrix.transpose_mul, ← Matrix.transpose_smul]
      congr 1
      calc (B j0)ᴴ * (U' l)ᴴ * B j0 * ((B j0)ᴴ * (U' k)ᴴ * B j0)
          = (B j0)ᴴ * (U' l)ᴴ * (B j0 * (B j0)ᴴ) * (U' k)ᴴ * B j0 := by simp only [Matrix.mul_assoc]
        _ = (B j0)ᴴ * ((U' l)ᴴ * (U' k)ᴴ) * B j0 := by rw [hUR (Bδ.unitary 1 j0), Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (B j0)ᴴ * (U' k * U' l)ᴴ * B j0 := by rw [← Matrix.conjTranspose_mul]
        _ = (B j0)ᴴ * (c' • U' (addG k l))ᴴ * B j0 := by rw [hU'kl]
        _ = star c' • ((B j0)ᴴ * (U' (addG k l))ᴴ * B j0) := by
            rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
    dsimp only
    rw [globalLocalOp_mul]
    let sc : Fin 8 → ℂ := fun v =>
      if v = Pδ.e (0, 0) then c
      else if v = Pδ.e (0, 1) then star c
      else if v = Pδ.e (1, 0) then c'
      else if v = Pδ.e (1, 1) then star c'
      else 1
    have hfun : (fun v : Fin 8 =>
        (if v = Pδ.e (0, 0) then U k else if v = Pδ.e (0, 1) then M k
          else if v = Pδ.e (1, 0) then U' k else if v = Pδ.e (1, 1) then M' k else 1) *
        (if v = Pδ.e (0, 0) then U l else if v = Pδ.e (0, 1) then M l
          else if v = Pδ.e (1, 0) then U' l else if v = Pδ.e (1, 1) then M' l else 1)) =
        fun v => sc v • (if v = Pδ.e (0, 0) then U (addG k l) else if v = Pδ.e (0, 1) then M (addG k l)
          else if v = Pδ.e (1, 0) then U' (addG k l) else if v = Pδ.e (1, 1) then M' (addG k l) else 1) := by
      funext v
      by_cases h00 : v = Pδ.e (0, 0)
      · subst h00; simp [sc, hUkl]
      · by_cases h01 : v = Pδ.e (0, 1)
        · subst h01; simp [sc, h00, hMkl]
        · by_cases h10 : v = Pδ.e (1, 0)
          · subst h10; simp [sc, h00, h01, hU'kl]
          · by_cases h11 : v = Pδ.e (1, 1)
            · subst h11; simp [sc, h00, h01, h10, hM'kl]
            · simp [sc, h00, h01, h10, h11]
    rw [hfun, globalLocalOp_smul]
    have hprod_sc : (∏ v : Fin 8, sc v) = 1 := by
      rw [← Equiv.prod_comp Pδ.e sc, Fintype.prod_prod_type]
      simp [Fin.prod_univ_four, Fin.prod_univ_two, sc, Pδ.e.injective.eq_iff]
      calc (c * star c) * (c' * star c') = (star c * c) * (star c' * c') := by ring
        _ = 1 := by rw [hc_unit, hc'_unit, mul_one]
    rw [hprod_sc, one_smul]

/-- **Step 3 (`step3_dir_indep`, `appK_qss.tex` L264)**:
In the setting of Step 2, every `γ`-basis operator `C k * (C j0)ᴴ` on system `a = Pδ.e (0, 0)`
is a unit-modulus scalar multiple of a unique `δ`-basis operator `U l = A l * (A j0)ᴴ`.
Hence the projective unitary group `𝒫_γ(a)` coincides with `𝒫_δ(a)`. -/
theorem step3_dir_indep {D : ℕ} (hD : 2 ≤ D)
    {Ψ : (Fin 8 → Fin D) → ℂ} (hΨ : CommonEntropicHyp D Ψ)
    {Pδ Pγ : GoodPairPartition}
    (Bδ : Step1Basis Pδ Ψ) (Bγ : Step1Basis Pγ Ψ)
    (ha : Pγ.e (0, 0) = Pδ.e (0, 0))
    (hb : Pγ.e (1, 0) = Pδ.e (0, 1))
    (hc : Pγ.e (0, 1) = Pδ.e (1, 0))
    (hd : Pγ.e (1, 1) = Pδ.e (1, 1)) :
    ∀ k : Fin (D ^ 2), ∃ (l : Fin (D ^ 2)) (α : ℂ),
      star α * α = 1 ∧
        Bγ.A 0 k * (Bγ.A 0 ⟨0, pow_pos (by omega) 2⟩)ᴴ =
          α • (Bδ.A 0 l * (Bδ.A 0 ⟨0, pow_pos (by omega) 2⟩)ᴴ) := by
  classical
  have hD0 : 0 < D := by omega
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD0.ne'
  let j0 : Fin (D ^ 2) := ⟨0, pow_pos hD0 2⟩
  let A := Bδ.A 0
  let B := Bδ.A 1
  let C := Bγ.A 0
  let F := Bγ.A 1
  let U : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => A j * (A j0)ᴴ
  let U' : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => B j * (B j0)ᴴ
  let M : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => ((A j0)ᴴ * (U j)ᴴ * A j0)ᵀ
  let M' : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => ((B j0)ᴴ * (U' j)ᴴ * B j0)ᵀ
  have hUL : ∀ {X : Matrix (Fin D) (Fin D) ℂ}, X ∈ Matrix.unitaryGroup (Fin D) ℂ → Xᴴ * X = 1 :=
    fun h => by have := Matrix.mem_unitaryGroup_iff'.mp h; rwa [Matrix.star_eq_conjTranspose] at this
  have hUR : ∀ {X : Matrix (Fin D) (Fin D) ℂ}, X ∈ Matrix.unitaryGroup (Fin D) ℂ → X * Xᴴ = 1 :=
    fun h => by have := Matrix.mem_unitaryGroup_iff.mp h; rwa [Matrix.star_eq_conjTranspose] at this
  have hU_unit : ∀ j, U j ∈ Matrix.unitaryGroup (Fin D) ℂ := fun j =>
    Submonoid.mul_mem _ (Bδ.unitary 0 j) (Unitary.star_mem (Bδ.unitary 0 j0))
  have hU'_unit : ∀ j, U' j ∈ Matrix.unitaryGroup (Fin D) ℂ := fun j =>
    Submonoid.mul_mem _ (Bδ.unitary 1 j) (Unitary.star_mem (Bδ.unitary 1 j0))
  have hU_orth : ∀ j k, Matrix.trace ((U j)ᴴ * U k) = if j = k then (D : ℂ) else 0 := by
    intro j k
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Matrix.trace (A j0 * (A j)ᴴ * (A k * (A j0)ᴴ))
        = Matrix.trace ((A j0 * (A j)ᴴ * A k) * (A j0)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A j0)ᴴ * (A j0 * ((A j)ᴴ * A k))) := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A j)ᴴ * A k) := by
          rw [← Matrix.mul_assoc (A j0)ᴴ (A j0), hUL (Bδ.unitary 0 j0), Matrix.one_mul]
      _ = if j = k then (D : ℂ) else 0 := Bδ.hs_orth 0 j k
  rcases step2_plane_stabilizers hD hΨ Bδ Bγ ha hb hc hd with
    ⟨instG, β, _, _, hβ_U, _, _, _, hS_fix, _⟩
  have hβ_conj : ∀ m l, U m * U l * (U m)ᴴ = β m l • U l := fun m l => by
    rw [hβ_U m l, Matrix.smul_mul, Matrix.mul_assoc, hUR (hU_unit m), Matrix.mul_one]
  -- For every `m`, `S_Π m` fixes `Ψ`, so `(N_m ⊗ K_m)` fixes `g_k ⊗ h_k` for every `k`!
  -- Using `Bγ.ghz_exp` directly: `S_Π m *ᵥ Ψ = Ψ` gives, on `(0, 1)`-pairs of `Pγ`,
  -- `(U m * C k * (U' m)ᵀ) ⊗ (M m * F k * (M' m)ᵀ) = C k ⊗ F k` up to the 2-pair sum over `k`!
  -- Wait: even cleaner! Compute `(S_Π m *ᵥ Ψ)` in `Bγ.ghz_exp` and project out pairs `2, 3` of `Pγ` using `Bγ.hs_orth 2, 3`:
  have hCF_fix : ∀ (m k : Fin (D ^ 2)) (xa xc xb xd : Fin D),
      (U m * C k * (U' m)ᵀ) xa xc * (M m * F k * (M' m)ᵀ) xb xd = C k xa xc * F k xb xd := by
    intro m k0 xa xc xb xd
    let loc : ∀ v : Fin 8, Matrix (Fin D) (Fin D) ℂ := fun v =>
      if v = Pδ.e (0, 0) then U m
      else if v = Pδ.e (0, 1) then M m
      else if v = Pδ.e (1, 0) then U' m
      else if v = Pδ.e (1, 1) then M' m
      else 1
    have hneγ : ∀ {p q : Fin 4 × Fin 2}, p ≠ q → Pγ.e p ≠ Pγ.e q := fun h he => h (Pγ.e.injective he)
    have hneδ : ∀ {p q : Fin 4 × Fin 2}, p ≠ q → Pδ.e p ≠ Pδ.e q := fun h he => h (Pδ.e.injective he)
    have hloc_γ00 : loc (Pγ.e (0, 0)) = U m := by simp [loc, ha]
    have hloc_γ01 : loc (Pγ.e (0, 1)) = U' m := by simp [loc, hc, hneδ]
    have hloc_γ10 : loc (Pγ.e (1, 0)) = M m := by simp [loc, hb, hneδ]
    have hloc_γ11 : loc (Pγ.e (1, 1)) = M' m := by simp [loc, hd, hneδ]
    have hloc_γ20 : loc (Pγ.e (2, 0)) = 1 := by
      have h1 : Pγ.e (2, 0) ≠ Pδ.e (0, 0) := by rw [← ha]; exact hneγ (by decide)
      have h2 : Pγ.e (2, 0) ≠ Pδ.e (0, 1) := by rw [← hb]; exact hneγ (by decide)
      have h3 : Pγ.e (2, 0) ≠ Pδ.e (1, 0) := by rw [← hc]; exact hneγ (by decide)
      have h4 : Pγ.e (2, 0) ≠ Pδ.e (1, 1) := by rw [← hd]; exact hneγ (by decide)
      simp [loc, h1, h2, h3, h4]
    have hloc_γ21 : loc (Pγ.e (2, 1)) = 1 := by
      have h1 : Pγ.e (2, 1) ≠ Pδ.e (0, 0) := by rw [← ha]; exact hneγ (by decide)
      have h2 : Pγ.e (2, 1) ≠ Pδ.e (0, 1) := by rw [← hb]; exact hneγ (by decide)
      have h3 : Pγ.e (2, 1) ≠ Pδ.e (1, 0) := by rw [← hc]; exact hneγ (by decide)
      have h4 : Pγ.e (2, 1) ≠ Pδ.e (1, 1) := by rw [← hd]; exact hneγ (by decide)
      simp [loc, h1, h2, h3, h4]
    have hloc_γ30 : loc (Pγ.e (3, 0)) = 1 := by
      have h1 : Pγ.e (3, 0) ≠ Pδ.e (0, 0) := by rw [← ha]; exact hneγ (by decide)
      have h2 : Pγ.e (3, 0) ≠ Pδ.e (0, 1) := by rw [← hb]; exact hneγ (by decide)
      have h3 : Pγ.e (3, 0) ≠ Pδ.e (1, 0) := by rw [← hc]; exact hneγ (by decide)
      have h4 : Pγ.e (3, 0) ≠ Pδ.e (1, 1) := by rw [← hd]; exact hneγ (by decide)
      simp [loc, h1, h2, h3, h4]
    have hloc_γ31 : loc (Pγ.e (3, 1)) = 1 := by
      have h1 : Pγ.e (3, 1) ≠ Pδ.e (0, 0) := by rw [← ha]; exact hneγ (by decide)
      have h2 : Pγ.e (3, 1) ≠ Pδ.e (0, 1) := by rw [← hb]; exact hneγ (by decide)
      have h3 : Pγ.e (3, 1) ≠ Pδ.e (1, 0) := by rw [← hc]; exact hneγ (by decide)
      have h4 : Pγ.e (3, 1) ≠ Pδ.e (1, 1) := by rw [← hd]; exact hneγ (by decide)
      simp [loc, h1, h2, h3, h4]
    -- Compute `(globalLocalOp loc *ᵥ Ψ) x` in the `Pγ`-basis for arbitrary `x`:
    have hact_γ : ∀ x : Fin 8 → Fin D,
        (∑ k : Fin (D ^ 2),
          (U m * C k * (U' m)ᵀ) (x (Pγ.e (0, 0))) (x (Pγ.e (0, 1))) *
          (M m * F k * (M' m)ᵀ) (x (Pγ.e (1, 0))) (x (Pγ.e (1, 1))) *
          Bγ.A 2 k (x (Pγ.e (2, 0))) (x (Pγ.e (2, 1))) *
          Bγ.A 3 k (x (Pγ.e (3, 0))) (x (Pγ.e (3, 1)))) =
        ∑ k : Fin (D ^ 2),
          C k (x (Pγ.e (0, 0))) (x (Pγ.e (0, 1))) *
          F k (x (Pγ.e (1, 0))) (x (Pγ.e (1, 1))) *
          Bγ.A 2 k (x (Pγ.e (2, 0))) (x (Pγ.e (2, 1))) *
          Bγ.A 3 k (x (Pγ.e (3, 0))) (x (Pγ.e (3, 1))) := by
      intro x
      have hfix_x := congrFun (hS_fix m) x
      have hLHS : (globalLocalOp loc *ᵥ Ψ) x =
          ((D : ℂ) ^ 3)⁻¹ * ∑ k : Fin (D ^ 2),
            (U m * C k * (U' m)ᵀ) (x (Pγ.e (0, 0))) (x (Pγ.e (0, 1))) *
            (M m * F k * (M' m)ᵀ) (x (Pγ.e (1, 0))) (x (Pγ.e (1, 1))) *
            Bγ.A 2 k (x (Pγ.e (2, 0))) (x (Pγ.e (2, 1))) *
            Bγ.A 3 k (x (Pγ.e (3, 0))) (x (Pγ.e (3, 1))) := by
        simp only [Matrix.mulVec, dotProduct, globalLocalOp, Matrix.of_apply]
        simp_rw [Bγ.ghz_exp]
        trans ((D : ℂ) ^ 3)⁻¹ * ∑ k : Fin (D ^ 2), ∑ y : Fin 8 → Fin D,
            (∏ v : Fin 8, loc v (x v) (y v)) * ∏ r : Fin 4, Bγ.A r k (y (Pγ.e (r, 0))) (y (Pγ.e (r, 1)))
        · rw [Finset.mul_sum]
          trans ∑ y : Fin 8 → Fin D, ∑ k : Fin (D ^ 2),
              ((D : ℂ) ^ 3)⁻¹ * ((∏ v : Fin 8, loc v (x v) (y v)) *
                ∏ r : Fin 4, Bγ.A r k (y (Pγ.e (r, 0))) (y (Pγ.e (r, 1))))
          · refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
        · congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          let eY : (Fin 4 → Fin D × Fin D) ≃ (Fin 8 → Fin D) :=
            { toFun := fun f v => let p := Pγ.e.symm v; if p.2 = 0 then (f p.1).1 else (f p.1).2
              invFun := fun y r => (y (Pγ.e (r, 0)), y (Pγ.e (r, 1)))
              left_inv := fun f => by
                funext r; have h10 : (1 : Fin 2) ≠ 0 := by decide
                simp [h10]
              right_inv := fun y => by
                funext v; rcases h : Pγ.e.symm v with ⟨r, b⟩
                have hv : Pγ.e (r, b) = v := by rw [← h, Pγ.e.apply_symm_apply]
                have h10 : (1 : Fin 2) ≠ 0 := by decide
                have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
                rcases hb with rfl | rfl <;> simp [h, hv, h10] }
          rw [← Equiv.sum_comp eY]
          have hterm : ∀ f : Fin 4 → Fin D × Fin D,
              (∏ v : Fin 8, loc v (x v) (eY f v)) *
                (∏ r : Fin 4, Bγ.A r k (eY f (Pγ.e (r, 0))) (eY f (Pγ.e (r, 1)))) =
              ∏ r : Fin 4,
                (loc (Pγ.e (r, 0)) (x (Pγ.e (r, 0))) (f r).1 *
                 Bγ.A r k (f r).1 (f r).2 *
                 loc (Pγ.e (r, 1)) (x (Pγ.e (r, 1))) (f r).2) := by
            intro f
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            have heY0 : ∀ r : Fin 4, eY f (Pγ.e (r, 0)) = (f r).1 := fun r => by simp [eY]
            have heY1 : ∀ r : Fin 4, eY f (Pγ.e (r, 1)) = (f r).2 := fun r => by simp [eY, h10]
            rw [← Equiv.prod_comp Pγ.e (fun v => loc v (x v) (eY f v)), Fintype.prod_prod_type]
            simp_rw [Fin.prod_univ_two, heY0, heY1, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun r _ => by ring
          simp_rw [hterm]
          rw [← Fintype.prod_sum (fun r (ab : Fin D × Fin D) =>
            loc (Pγ.e (r, 0)) (x (Pγ.e (r, 0))) ab.1 *
            Bγ.A r k ab.1 ab.2 *
            loc (Pγ.e (r, 1)) (x (Pγ.e (r, 1))) ab.2)]
          have hpair_eval : ∀ (L R X : Matrix (Fin D) (Fin D) ℂ) (a b : Fin D),
              (∑ ab : Fin D × Fin D, L a ab.1 * X ab.1 ab.2 * R b ab.2) = (L * X * Rᵀ) a b := by
            intro L R X a b
            rw [Fintype.sum_prod_type]
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => by rw [Finset.sum_mul]
          simp_rw [hpair_eval]
          rw [Fin.prod_univ_four, hloc_γ00, hloc_γ01, hloc_γ10, hloc_γ11,
              hloc_γ20, hloc_γ21, hloc_γ30, hloc_γ31,
              Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
      have hRHS : Ψ x = ((D : ℂ) ^ 3)⁻¹ * ∑ k : Fin (D ^ 2),
          C k (x (Pγ.e (0, 0))) (x (Pγ.e (0, 1))) *
          F k (x (Pγ.e (1, 0))) (x (Pγ.e (1, 1))) *
          Bγ.A 2 k (x (Pγ.e (2, 0))) (x (Pγ.e (2, 1))) *
          Bγ.A 3 k (x (Pγ.e (3, 0))) (x (Pγ.e (3, 1))) := by
        rw [Bγ.ghz_exp]
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Fin.prod_univ_four]
      rw [hLHS, hRHS] at hfix_x
      exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 3 hD_ne)) hfix_x
    -- Now pair `hact_γ` with `star (Bγ.A 2 k0 w2.1 w2.2 * Bγ.A 3 k0 w3.1 w3.2)` over `(w2, w3)`:
    let mkX : (Fin D × Fin D) → (Fin D × Fin D) → (Fin 8 → Fin D) := fun w2 w3 v =>
      match Pγ.e.symm v with
      | (0, 0) => xa | (0, 1) => xc | (1, 0) => xb | (1, 1) => xd
      | (2, 0) => w2.1 | (2, 1) => w2.2 | (3, 0) => w3.1 | (3, 1) => w3.2
    have hmk : ∀ w2 w3,
        mkX w2 w3 (Pγ.e (0, 0)) = xa ∧ mkX w2 w3 (Pγ.e (0, 1)) = xc ∧
        mkX w2 w3 (Pγ.e (1, 0)) = xb ∧ mkX w2 w3 (Pγ.e (1, 1)) = xd ∧
        mkX w2 w3 (Pγ.e (2, 0)) = w2.1 ∧ mkX w2 w3 (Pγ.e (2, 1)) = w2.2 ∧
        mkX w2 w3 (Pγ.e (3, 0)) = w3.1 ∧ mkX w2 w3 (Pγ.e (3, 1)) = w3.2 := fun w2 w3 => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [mkX]
    have hpair_fn : ∀ (g : Fin (D ^ 2) → ℂ),
        (∑ w2 : Fin D × Fin D, ∑ w3 : Fin D × Fin D,
          star (Bγ.A 2 k0 w2.1 w2.2) * star (Bγ.A 3 k0 w3.1 w3.2) *
          ∑ k : Fin (D ^ 2), g k * Bγ.A 2 k w2.1 w2.2 * Bγ.A 3 k w3.1 w3.2) =
        (D : ℂ) ^ 2 * g k0 := by
      intro g
      simp_rw [Finset.mul_sum]
      trans ∑ k : Fin (D ^ 2), g k *
          (Matrix.trace ((Bγ.A 2 k0)ᴴ * Bγ.A 2 k) * Matrix.trace ((Bγ.A 3 k0)ᴴ * Bγ.A 3 k))
      · rw [Finset.sum_comm]
        trans ∑ w3 : Fin D × Fin D, ∑ k : Fin (D ^ 2), ∑ w2 : Fin D × Fin D,
            star (Bγ.A 2 k0 w2.1 w2.2) * star (Bγ.A 3 k0 w3.1 w3.2) *
            (g k * Bγ.A 2 k w2.1 w2.2 * Bγ.A 3 k w3.1 w3.2)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          have htr : ∀ t : Fin 4,
              (∑ b : Fin D, ∑ a : Fin D, star (Bγ.A t k0 a b) * Bγ.A t k a b) =
              ∑ w : Fin D × Fin D, star (Bγ.A t k0 w.1 w.2) * Bγ.A t k w.1 w.2 := fun t => by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
          rw [htr 2, htr 3, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w3 _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w2 _ => by ring
      · simp_rw [Bγ.hs_orth 2, Bγ.hs_orth 3]
        rw [Finset.sum_eq_single k0]
        · simp [sq]; ring
        · intro k _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ k0) hm
    have h1 : (D : ℂ) ^ 2 * ((U m * C k0 * (U' m)ᵀ) xa xc * (M m * F k0 * (M' m)ᵀ) xb xd) =
        (D : ℂ) ^ 2 * (C k0 xa xc * F k0 xb xd) := by
      rw [← hpair_fn (fun k => (U m * C k * (U' m)ᵀ) xa xc * (M m * F k * (M' m)ᵀ) xb xd),
          ← hpair_fn (fun k => C k xa xc * F k xb xd)]
      refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w3 _ => ?_
      congr 1
      have h := hact_γ (mkX w2 w3)
      have hm := hmk w2 w3
      simpa only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2] using h
    exact mul_left_cancel₀ (pow_ne_zero 2 hD_ne) h1
  -- Pair `hCF_fix` with `star (F k xb xd)` (`∑ xb xd, |F k xb xd|^2 = D`) to get `U m * C k * (U' m)ᵀ = lam • C k`:
  have hC_eig : ∀ m k : Fin (D ^ 2), ∃ lam : ℂ, star lam * lam = 1 ∧ U m * C k * (U' m)ᵀ = lam • C k := by
    intro m k
    let c : ℂ := (D : ℂ)⁻¹ * ∑ xb : Fin D, ∑ xd : Fin D, star (F k xb xd) * (M m * F k * (M' m)ᵀ) xb xd
    have hce : c • (U m * C k * (U' m)ᵀ) = C k := by
      ext xa xc
      simp only [Matrix.smul_apply, smul_eq_mul, c]
      calc (D : ℂ)⁻¹ * (∑ xb : Fin D, ∑ xd : Fin D, star (F k xb xd) * (M m * F k * (M' m)ᵀ) xb xd) *
              (U m * C k * (U' m)ᵀ) xa xc
          = (D : ℂ)⁻¹ * ∑ xb : Fin D, ∑ xd : Fin D,
              star (F k xb xd) * ((U m * C k * (U' m)ᵀ) xa xc * (M m * F k * (M' m)ᵀ) xb xd) := by
            rw [mul_assoc, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun xb _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun xd _ => by ring
        _ = (D : ℂ)⁻¹ * ∑ xb : Fin D, ∑ xd : Fin D, star (F k xb xd) * (C k xa xc * F k xb xd) := by
            congr 1; refine Finset.sum_congr rfl fun xb _ => Finset.sum_congr rfl fun xd _ => by
              rw [hCF_fix m k xa xc xb xd]
        _ = (D : ℂ)⁻¹ * (C k xa xc * Matrix.trace ((F k)ᴴ * F k)) := by
            congr 1
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun xd _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xb _ => by ring
        _ = C k xa xc := by
            rw [Bγ.hs_orth 1 k k]; simp only [↓reduceIte]
            field_simp [hD_ne]
    have hc_ne : c ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at hce
      have h1 : (C k)ᴴ * C k = 1 := hUL (Bγ.unitary 0 k)
      rw [← hce, Matrix.conjTranspose_zero, Matrix.zero_mul] at h1
      have h00 := congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
      simp at h00
    have hmul : U m * C k * (U' m)ᵀ = c⁻¹ • C k := by
      calc U m * C k * (U' m)ᵀ = c⁻¹ • (c • (U m * C k * (U' m)ᵀ)) := by
            rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        _ = c⁻¹ • C k := by rw [hce]
    have hU'T_unit : (U' m)ᵀ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have h1 := congrArg Matrix.transpose (hUL (hU'_unit m))
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h1
      have hct : ((U' m)ᴴ)ᵀ = ((U' m)ᵀ)ᴴ := by ext r s; rfl
      rw [← hct]
      exact h1
    have hprod_unit : U m * C k * (U' m)ᵀ ∈ Matrix.unitaryGroup (Fin D) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (hU_unit m) (Bγ.unitary 0 k)) hU'T_unit
    have hlam_unit : star c⁻¹ * c⁻¹ = 1 := by
      have h1 := hUL hprod_unit
      rw [hmul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hUL (Bγ.unitary 0 k)] at h1
      simpa using congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
    exact ⟨c⁻¹, hlam_unit, hmul⟩
  -- Finally, for any `k`, `Y := C k * (C j0)ᴴ` is a joint eigenoperator of `Ad_{U m}`, so Lemma 10.6(a) applies!
  intro k
  let lam : Fin (D ^ 2) → Fin (D ^ 2) → ℂ := fun m j => Classical.choose (hC_eig m j)
  have hlam_eq : ∀ m j, U m * C j * (U' m)ᵀ = lam m j • C j :=
    fun m j => (Classical.choose_spec (hC_eig m j)).2
  let Y : Matrix (Fin D) (Fin D) ℂ := C k * (C j0)ᴴ
  have hY_unit : Y ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    Submonoid.mul_mem _ (Bγ.unitary 0 k) (Unitary.star_mem (Bγ.unitary 0 j0))
  have hY_ne : Y ≠ 0 := fun h0 => by
    have h1 := hUL hY_unit
    rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul] at h1
    have h00 := congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
    simp at h00
  have hY_eig : ∀ m : Fin (D ^ 2), U m * Y * (U m)ᴴ = (lam m k * star (lam m j0)) • Y := by
    intro m
    have hU'T_R : (U' m)ᵀ * ((U' m)ᵀ)ᴴ = 1 := by
      have h1 := congrArg Matrix.transpose (hUL (hU'_unit m))
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h1
      have hct : ((U' m)ᴴ)ᵀ = ((U' m)ᵀ)ᴴ := by ext r s; rfl
      rwa [← hct]
    have h1 : (U m * C k * (U' m)ᵀ) * (U m * C j0 * (U' m)ᵀ)ᴴ = U m * Y * (U m)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc U m * C k * (U' m)ᵀ * (((U' m)ᵀ)ᴴ * ((C j0)ᴴ * (U m)ᴴ))
          = U m * C k * ((U' m)ᵀ * ((U' m)ᵀ)ᴴ) * (C j0)ᴴ * (U m)ᴴ := by simp only [Matrix.mul_assoc]
        _ = U m * (C k * (C j0)ᴴ) * (U m)ᴴ := by rw [hU'T_R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [← h1, hlam_eq m k, hlam_eq m j0, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rcases OperatorRigidity.lemma10_6_part_a hD0 (by simp) U hU_unit hU_orth β hβ_conj hY_ne hY_eig with
    ⟨l, ⟨α, _, hY_eq, _⟩, _⟩
  have hα_unit : star α * α = 1 := by
    have h1 := hUL hY_unit
    rw [hY_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hUL (hU_unit l)] at h1
    simpa using congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
  exact ⟨l, α, hα_unit, hY_eq⟩

/-! ### Step 4: Global `D^8`-Element Stabilizer Group from 4 Planes -/

/-- Reindexing and optionally transposing pairs of a `Step1Basis` without re-invoking Step 1. -/
noncomputable def Step1Basis.reindexPairs {D : ℕ} {P P' : GoodPairPartition}
    {Ψ : (Fin 8 → Fin D) → ℂ} (B : Step1Basis P Ψ)
    (σ : Equiv.Perm (Fin 4)) (fl : Fin 4 → Bool)
    (heq : ∀ r : Fin 4,
      if fl r then P'.e (r, 0) = P.e (σ r, 1) ∧ P'.e (r, 1) = P.e (σ r, 0)
      else P'.e (r, 0) = P.e (σ r, 0) ∧ P'.e (r, 1) = P.e (σ r, 1)) :
    Step1Basis P' Ψ where
  A r j := if fl r then (B.A (σ r) j)ᵀ else B.A (σ r) j
  unitary r j := by
    cases hfl : fl r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact B.unitary (σ r) j
    · simp only [↓reduceIte]
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hL := Matrix.mem_unitaryGroup_iff'.mp (B.unitary (σ r) j)
      rw [Matrix.star_eq_conjTranspose] at hL
      have h1 := congrArg Matrix.transpose hL
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h1
      have hct : ((B.A (σ r) j)ᴴ)ᵀ = ((B.A (σ r) j)ᵀ)ᴴ := by ext a b; rfl
      rwa [← hct]
  hs_orth r j k := by
    cases hfl : fl r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact B.hs_orth (σ r) j k
    · simp only [↓reduceIte]
      have hct : ((B.A (σ r) j)ᵀ)ᴴ = ((B.A (σ r) j)ᴴ)ᵀ := by ext a b; rfl
      rw [hct, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
      exact B.hs_orth (σ r) j k
  ghz_exp x := by
    rw [B.ghz_exp x]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.prod_comp σ (fun r => B.A r j (x (P.e (r, 0))) (x (P.e (r, 1))))]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hr := heq r
    cases hfl : fl r
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      rw [hr.1, hr.2]
    · simp only [hfl, ↓reduceIte] at hr ⊢
      rw [hr.1, hr.2]; rfl
  prod_unique r s hrs u v hu hv hsupp := by
    let sw : Bool → (Fin D × Fin D) → (Fin D × Fin D) := fun b p => if b then (p.2, p.1) else p
    let eSw : ∀ b : Bool, (Fin D × Fin D) ≃ (Fin D × Fin D) := fun b =>
      { toFun := sw b
        invFun := sw b
        left_inv := fun p => by cases b <;> simp [sw]
        right_inv := fun p => by cases b <;> simp [sw] }
    have hsw_inv : ∀ (b : Bool) (p : Fin D × Fin D), eSw b (eSw b p) = p := fun b p => by
      cases b <;> simp [eSw, sw]
    let u' : (Fin D × Fin D) → ℂ := fun p => u (eSw (fl r) p)
    let v' : (Fin D × Fin D) → ℂ := fun q => v (eSw (fl s) q)
    have hu' : u' ≠ 0 := fun h0 => hu (funext fun p => by
      have h1 := congrFun h0 (eSw (fl r) p)
      dsimp only [u', Pi.zero_apply] at h1
      rwa [hsw_inv] at h1)
    have hv' : v' ≠ 0 := fun h0 => hv (funext fun q => by
      have h1 := congrFun h0 (eSw (fl s) q)
      dsimp only [v', Pi.zero_apply] at h1
      rwa [hsw_inv] at h1)
    have hA_sw : ∀ (t : Fin 4) (j : Fin (D ^ 2)) (p : Fin D × Fin D),
        (if fl t then (B.A (σ t) j)ᵀ else B.A (σ t) j) (eSw (fl t) p).1 (eSw (fl t) p).2 =
        B.A (σ t) j p.1 p.2 := fun t j p => by cases fl t <;> rfl
    have hsupp' : ∀ p q : Fin D × Fin D,
        (∑ j : Fin (D ^ 2),
          (∑ p' : Fin D × Fin D, ∑ q' : Fin D × Fin D,
            star ((D : ℂ)⁻¹ * B.A (σ r) j p'.1 p'.2 * B.A (σ s) j q'.1 q'.2) * (u' p' * v' q')) *
          ((D : ℂ)⁻¹ * B.A (σ r) j p.1 p.2 * B.A (σ s) j q.1 q.2)) = u' p * v' q := by
      intro p q
      have h := hsupp (eSw (fl r) p) (eSw (fl s) q)
      symm
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA_sw r j p, hA_sw s j q]
      congr 1
      rw [← Equiv.sum_comp (eSw (fl r))]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [← Equiv.sum_comp (eSw (fl s))]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [hA_sw r j p', hA_sw s j q']
    rcases B.prod_unique (σ r) (σ s) (fun h => hrs (σ.injective h)) u' v' hu' hv' hsupp' with
      ⟨j, α, β, hu_eq, hv_eq⟩
    refine ⟨j, α, β, fun p => ?_, fun q => ?_⟩
    · have h := hu_eq (eSw (fl r) p)
      have h1 : u' (eSw (fl r) p) = u p := by
        dsimp only [u']; rw [hsw_inv]
      rw [h1] at h
      have h2 := hA_sw r j (eSw (fl r) p)
      rw [hsw_inv] at h2
      rw [h, ← h2]
    · have h := hv_eq (eSw (fl s) q)
      have h1 : v' (eSw (fl s) q) = v q := by
        dsimp only [v']; rw [hsw_inv]
      rw [h1] at h
      have h2 := hA_sw s j (eSw (fl s) q)
      rw [hsw_inv] at h2
      rw [h, ← h2]

/-- Construct a `GoodPairPartition` from an explicit `4 × 2` vertex table verified by `decide`. -/
private noncomputable def mkPart (v : Fin 4 → Fin 2 → Fin 8)
    (hbij : Function.Bijective (fun p : Fin 4 × Fin 2 => v p.1 p.2))
    (hpl : ∀ r s : Fin 4, r ≠ s →
      ({v r 0, v r 1, v s 0, v s 1} : Finset (Fin 8)) ∈ Layer3.r8Planes) :
    GoodPairPartition where
  e := Equiv.ofBijective (fun p : Fin 4 × Fin 2 => v p.1 p.2) hbij
  planes_mem := hpl

private noncomputable def part_1_2 : GoodPairPartition :=
  mkPart ![![0, 1], ![2, 4], ![3, 5], ![6, 7]] (by decide) (by decide)
private noncomputable def part_1_3 : GoodPairPartition :=
  mkPart ![![0, 1], ![3, 5], ![2, 4], ![6, 7]] (by decide) (by decide)
private noncomputable def part_1_4 : GoodPairPartition :=
  mkPart ![![0, 1], ![7, 6], ![2, 4], ![3, 5]] (by decide) (by decide)
private noncomputable def part_1_2f : GoodPairPartition :=
  mkPart ![![2, 4], ![0, 1], ![3, 5], ![6, 7]] (by decide) (by decide)
private noncomputable def part_1_5 : GoodPairPartition :=
  mkPart ![![3, 5], ![6, 7], ![0, 1], ![2, 4]] (by decide) (by decide)
private noncomputable def part_1_5f : GoodPairPartition :=
  mkPart ![![6, 7], ![3, 5], ![0, 1], ![2, 4]] (by decide) (by decide)
private noncomputable def part_2_star : GoodPairPartition :=
  mkPart ![![0, 2], ![3, 6], ![1, 4], ![5, 7]] (by decide) (by decide)
private noncomputable def part_2_pl2 : GoodPairPartition :=
  mkPart ![![0, 2], ![1, 4], ![3, 6], ![5, 7]] (by decide) (by decide)
private noncomputable def part_2_pl2f : GoodPairPartition :=
  mkPart ![![2, 0], ![4, 1], ![6, 3], ![7, 5]] (by decide) (by decide)
private noncomputable def part_2_pl5 : GoodPairPartition :=
  mkPart ![![3, 6], ![5, 7], ![0, 2], ![1, 4]] (by decide) (by decide)
private noncomputable def part_2_pl5f : GoodPairPartition :=
  mkPart ![![6, 3], ![7, 5], ![2, 0], ![4, 1]] (by decide) (by decide)
private noncomputable def part_3_pl3 : GoodPairPartition :=
  mkPart ![![0, 3], ![1, 5], ![2, 6], ![4, 7]] (by decide) (by decide)
private noncomputable def part_7_pl4 : GoodPairPartition :=
  mkPart ![![0, 7], ![1, 6], ![2, 5], ![3, 4]] (by decide) (by decide)
private noncomputable def part_3_star : GoodPairPartition :=
  mkPart ![![0, 3], ![2, 6], ![1, 5], ![4, 7]] (by decide) (by decide)

/-- Fresh wrapper type carrying an `AddCommGroup` structure on `Fin n` without colliding with
`Fin.instAdd` / `Fin.instZero`. -/
private structure GroupCarrier (n : ℕ) where
  val : Fin n
deriving DecidableEq

private def groupCarrierEquiv (n : ℕ) : GroupCarrier n ≃ Fin n where
  toFun := GroupCarrier.val
  invFun := GroupCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance (n : ℕ) : Fintype (GroupCarrier n) :=
  Fintype.ofEquiv (Fin n) (groupCarrierEquiv n).symm

/-- **Step 4 (`step4_global_stabilizer_group`, `appK_qss.tex` L265-267)**:
Every 8-party pure state `Ψ` satisfying `CommonEntropicHyp D Ψ` (`D ≥ 2`) admits a finite
abelian group `G` of order `D^2` with nondegenerate alternating bicharacter `β`, nice error
bases `E v : G → U(D)` at all 8 sites (`v : Fin 8`), and a stabilizer label subgroup
`L ≤ (Fin 8 → G)` of order `D^8` whose exact phase-weighted tensor operators fix `Ψ` and
reconstruct `pureDensity Ψ = (D^8)⁻¹ • ∑ p : L, α p • globalLocalOp (E p)`. -/
theorem step4_global_stabilizer_group {D : ℕ} (hD : 2 ≤ D)
    {Ψ : (Fin 8 → Fin D) → ℂ} (hΨ : CommonEntropicHyp D Ψ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
      (β : G → G → ℂ)
      (E : Fin 8 → G → Matrix (Fin D) (Fin D) ℂ)
      (L : AddSubgroup (Fin 8 → G)) (_ : Fintype ↥L)
      (α : ↥L → ℂ),
      Fintype.card G = D ^ 2 ∧
      Layer3.IsAltBicharacter G β ∧
      (∀ v : Fin 8, E v 0 = 1) ∧
      (∀ v : Fin 8, ∀ g : G, E v g ∈ Matrix.unitaryGroup (Fin D) ℂ) ∧
      (∀ v : Fin 8, ∀ g h : G, Matrix.trace ((E v g)ᴴ * E v h) = if g = h then (D : ℂ) else 0) ∧
      (∀ v : Fin 8, ∀ g h : G, ∃ c : ℂ, star c * c = 1 ∧ E v g * E v h = c • E v (g + h)) ∧
      (∀ v : Fin 8, ∀ g h : G,
        E v g * E v h = (if v ∈ ({0, 4, 5, 6} : Finset (Fin 8)) then β g h else (β g h)⁻¹) • (E v h * E v g)) ∧
      Nat.card ↥L = D ^ 8 ∧
      (∀ p : ↥L, star (α p) * α p = 1) ∧
      (∀ p : ↥L, (α p • globalLocalOp (fun v => E v (p.1 v))) *ᵥ Ψ = Ψ) ∧
      Quantum.pureDensity Ψ =
        ((D : ℂ) ^ 8)⁻¹ • ∑ p : ↥L, α p • globalLocalOp (fun v => E v (p.1 v)) := by
  classical
  have hD0 : 0 < D := by omega
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD0.ne'
  have hΨ_ne : Ψ ≠ 0 := fun h0 => by have := hΨ.unit; simp [Quantum.IsUnitVec, h0] at this
  let j0 : Fin (D ^ 2) := ⟨0, pow_pos hD0 2⟩
  have hUL : ∀ {X : Matrix (Fin D) (Fin D) ℂ}, X ∈ Matrix.unitaryGroup (Fin D) ℂ → Xᴴ * X = 1 :=
    fun h => by have := Matrix.mem_unitaryGroup_iff'.mp h; rwa [Matrix.star_eq_conjTranspose] at this
  have hUR : ∀ {X : Matrix (Fin D) (Fin D) ℂ}, X ∈ Matrix.unitaryGroup (Fin D) ℂ → X * Xᴴ = 1 :=
    fun h => by have := Matrix.mem_unitaryGroup_iff.mp h; rwa [Matrix.star_eq_conjTranspose] at this
  -- 1. Build Step-1 bases for the 4 directions (`δ = 1, 2, 3, 7`) and reindex pairs cleanly:
  rcases step1_good_dir_unitary_basis hD hΨ part_1_2 with ⟨B1⟩
  rcases step1_good_dir_unitary_basis hD hΨ part_2_star with ⟨B2⟩
  rcases step1_good_dir_unitary_basis hD hΨ part_3_pl3 with ⟨B3_pl3⟩
  rcases step1_good_dir_unitary_basis hD hΨ part_7_pl4 with ⟨B7_pl4⟩
  rcases step1_good_dir_unitary_basis hD hΨ part_3_star with ⟨B3_star⟩
  let σ13 : Equiv.Perm (Fin 4) := Equiv.ofBijective (![0, 2, 1, 3]) (by decide)
  let σ14 : Equiv.Perm (Fin 4) := Equiv.ofBijective (![0, 3, 1, 2]) (by decide)
  let σ12f : Equiv.Perm (Fin 4) := Equiv.ofBijective (![1, 0, 2, 3]) (by decide)
  let σ15 : Equiv.Perm (Fin 4) := Equiv.ofBijective (![2, 3, 0, 1]) (by decide)
  let σ15f : Equiv.Perm (Fin 4) := Equiv.ofBijective (![3, 2, 0, 1]) (by decide)
  let σ2pl2 : Equiv.Perm (Fin 4) := Equiv.ofBijective (![0, 2, 1, 3]) (by decide)
  let σ2pl5 : Equiv.Perm (Fin 4) := Equiv.ofBijective (![1, 3, 0, 2]) (by decide)
  let B1_3 : Step1Basis part_1_3 Ψ := B1.reindexPairs σ13 (fun _ => false) (by intro r; fin_cases r <;> decide)
  let B1_4 : Step1Basis part_1_4 Ψ := B1.reindexPairs σ14 ![false, true, false, false] (by intro r; fin_cases r <;> decide)
  let B1_2f : Step1Basis part_1_2f Ψ := B1.reindexPairs σ12f (fun _ => false) (by intro r; fin_cases r <;> decide)
  let B1_5 : Step1Basis part_1_5 Ψ := B1.reindexPairs σ15 (fun _ => false) (by intro r; fin_cases r <;> decide)
  let B1_5f : Step1Basis part_1_5f Ψ := B1.reindexPairs σ15f (fun _ => false) (by intro r; fin_cases r <;> decide)
  let B2_pl2 : Step1Basis part_2_pl2 Ψ := B2.reindexPairs σ2pl2 (fun _ => false) (by intro r; fin_cases r <;> decide)
  let B2_pl2f : Step1Basis part_2_pl2f Ψ := B2.reindexPairs σ2pl2 (fun _ => true) (by intro r; fin_cases r <;> decide)
  let B2_pl5 : Step1Basis part_2_pl5 Ψ := B2.reindexPairs σ2pl5 (fun _ => false) (by intro r; fin_cases r <;> decide)
  let B2_pl5f : Step1Basis part_2_pl5f Ψ := B2.reindexPairs σ2pl5 (fun _ => true) (by intro r; fin_cases r <;> decide)
  -- 2. Apply Step 2 to the 4 planes `Pl_2 = {0,1,2,4}`, `Pl_3 = {0,1,3,5}`, `Pl_4 = {0,1,6,7}`, `Pl_* = {0,2,3,6}`:
  rcases step2_plane_stabilizers hD hΨ B1 B2_pl2 (by decide) (by decide) (by decide) (by decide) with
    ⟨instG, β0, h0_2, hβ0_alt, hU0_comm, hU2_comm, hU0_mul, hU2_mul, hS2_fix, hS2_mul⟩
  rcases step2_plane_stabilizers hD hΨ B1_3 B3_pl3 (by decide) (by decide) (by decide) (by decide) with
    ⟨instG3, β3, _, _, hU0_comm3, hU3_comm, hU0_mul3, hU3_mul, hS3_fix, hS3_mul⟩
  rcases step2_plane_stabilizers hD hΨ B1_4 B7_pl4 (by decide) (by decide) (by decide) (by decide) with
    ⟨instG4, β4, _, _, hU0_comm4, hU7_comm, hU0_mul4, hU7_mul, hS4_fix, hS4_mul⟩
  rcases step2_plane_stabilizers hD hΨ B2 B3_star (by decide) (by decide) (by decide) (by decide) with
    ⟨instGs, _, h0_s, _, _, _, _, _, hSs_fix, hSs_mul⟩
  -- 3. Transport `instG` onto the clean carrier `G := GroupCarrier (D^2)`:
  let G := GroupCarrier (D ^ 2)
  let eG : G ≃ Fin (D ^ 2) := groupCarrierEquiv (D ^ 2)
  let instAG : AddCommGroup G := @Equiv.addCommGroup G (Fin (D ^ 2)) eG instG
  let _ : AddCommGroup G := instAG
  let addG : Fin (D ^ 2) → Fin (D ^ 2) → Fin (D ^ 2) := @HAdd.hAdd _ _ _ (@instHAdd _ instG.toAdd)
  let addG3 : Fin (D ^ 2) → Fin (D ^ 2) → Fin (D ^ 2) := @HAdd.hAdd _ _ _ (@instHAdd _ instG3.toAdd)
  let addG4 : Fin (D ^ 2) → Fin (D ^ 2) → Fin (D ^ 2) := @HAdd.hAdd _ _ _ (@instHAdd _ instG4.toAdd)
  let addGs : Fin (D ^ 2) → Fin (D ^ 2) → Fin (D ^ 2) := @HAdd.hAdd _ _ _ (@instHAdd _ instGs.toAdd)
  have heG_zero : eG 0 = j0 := by
    change eG (eG.symm (@Zero.zero _ instG.toZero)) = j0
    rw [eG.apply_symm_apply]
    exact h0_2
  have heG_add : ∀ x y : G, eG (x + y) = addG (eG x) (eG y) := fun x y => by
    change eG (eG.symm (addG (eG x) (eG y))) = addG (eG x) (eG y)
    exact eG.apply_symm_apply _
  -- Helper: HS-orthogonality of `U0` forces `β3 = β0`, `β4 = β0`, `addG3 = addG`, `addG4 = addG`!
  let U0 : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => B1.A 0 j * (B1.A 0 j0)ᴴ
  have hU0_unit : ∀ j, U0 j ∈ Matrix.unitaryGroup (Fin D) ℂ := fun j =>
    Submonoid.mul_mem _ (B1.unitary 0 j) (Unitary.star_mem (B1.unitary 0 j0))
  have hU0_orth : ∀ j k, Matrix.trace ((U0 j)ᴴ * U0 k) = if j = k then (D : ℂ) else 0 := by
    intro j k; dsimp only [U0]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Matrix.trace (B1.A 0 j0 * (B1.A 0 j)ᴴ * (B1.A 0 k * (B1.A 0 j0)ᴴ))
        = Matrix.trace ((B1.A 0 j0 * (B1.A 0 j)ᴴ * B1.A 0 k) * (B1.A 0 j0)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((B1.A 0 j0)ᴴ * (B1.A 0 j0 * ((B1.A 0 j)ᴴ * B1.A 0 k))) := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((B1.A 0 j)ᴴ * B1.A 0 k) := by
          rw [← Matrix.mul_assoc (B1.A 0 j0)ᴴ (B1.A 0 j0), hUL (B1.unitary 0 j0), Matrix.one_mul]
      _ = if j = k then (D : ℂ) else 0 := B1.hs_orth 0 j k
  have hsmul_U0_eq : ∀ {c1 c2 : ℂ} {m1 m2 : Fin (D ^ 2)},
      c1 ≠ 0 → c1 • U0 m1 = c2 • U0 m2 → m1 = m2 := by
    intro c1 c2 m1 m2 hc1 h
    by_contra hne
    have htr := congrArg (fun X => Matrix.trace ((U0 m1)ᴴ * X)) h
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, hU0_orth m1 m1, hU0_orth m1 m2] at htr
    simp only [↓reduceIte, hne, mul_zero] at htr
    exact mul_ne_zero hc1 hD_ne htr
  have hB13_0 : ∀ j, B1_3.A 0 j = B1.A 0 j := fun _ => rfl
  have hB14_0 : ∀ j, B1_4.A 0 j = B1.A 0 j := fun _ => rfl
  have hadd3_eq : ∀ k l, addG3 k l = addG k l := fun k l => by
    rcases hU0_mul k l with ⟨c, hc, h1⟩
    rcases hU0_mul3 k l with ⟨c3, hc3, h3⟩
    have hc3_ne : c3 ≠ 0 := fun h0 => by simp [h0] at hc3
    exact hsmul_U0_eq hc3_ne (h3.symm.trans h1)
  have hadd4_eq : ∀ k l, addG4 k l = addG k l := fun k l => by
    rcases hU0_mul k l with ⟨c, hc, h1⟩
    rcases hU0_mul4 k l with ⟨c4, hc4, h4⟩
    have hc4_ne : c4 ≠ 0 := fun h0 => by simp [h0] at hc4
    exact hsmul_U0_eq hc4_ne (h4.symm.trans h1)
  have hβ3_eq : ∀ k l, β3 k l = β0 k l := fun k l => by
    have h3 : U0 k * U0 l = β3 k l • (U0 l * U0 k) := hU0_comm3 k l
    have h1 := h3.symm.trans (hU0_comm k l)
    have h2 := congrArg (fun X => (U0 l * U0 k)ᴴ * X) h1
    rw [Matrix.mul_smul, Matrix.mul_smul, hUL (Submonoid.mul_mem _ (hU0_unit l) (hU0_unit k))] at h2
    simpa using congrFun (congrFun h2 ⟨0, hD0⟩) ⟨0, hD0⟩
  have hβ4_eq : ∀ k l, β4 k l = β0 k l := fun k l => by
    have h4 : U0 k * U0 l = β4 k l • (U0 l * U0 k) := hU0_comm4 k l
    have h1 := h4.symm.trans (hU0_comm k l)
    have h2 := congrArg (fun X => (U0 l * U0 k)ᴴ * X) h1
    rw [Matrix.mul_smul, Matrix.mul_smul, hUL (Submonoid.mul_mem _ (hU0_unit l) (hU0_unit k))] at h2
    simpa using congrFun (congrFun h2 ⟨0, hD0⟩) ⟨0, hD0⟩
  -- 4. Define the canonical 8-site nice error basis `E : Fin 8 → G → U(D)`:
  let U2 : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => B1.A 1 j * (B1.A 1 j0)ᴴ
  let U3 : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => B1.A 2 j * (B1.A 2 j0)ᴴ
  let U7 : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => (B1.A 3 j)ᵀ * ((B1.A 3 j0)ᵀ)ᴴ
  let M0 : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => ((B1.A 0 j0)ᴴ * (U0 j)ᴴ * B1.A 0 j0)ᵀ
  let M2 : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => ((B1.A 1 j0)ᴴ * (U2 j)ᴴ * B1.A 1 j0)ᵀ
  let M3 : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => ((B1.A 2 j0)ᴴ * (U3 j)ᴴ * B1.A 2 j0)ᵀ
  let M7 : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun j => (((B1.A 3 j0)ᵀ)ᴴ * (U7 j)ᴴ * (B1.A 3 j0)ᵀ)ᵀ
  let E_fin : Fin 8 → Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ := fun v j =>
    match v with
    | 0 => U0 j | 1 => M0 j | 2 => U2 j | 3 => U3 j
    | 4 => M2 j | 5 => M3 j | 6 => M7 j | 7 => U7 j
  let E : Fin 8 → G → Matrix (Fin D) (Fin D) ℂ := fun v g => E_fin v (eG g)
  let β : G → G → ℂ := fun x y => β0 (eG x) (eG y)
  -- Helper proving all nice-basis properties of a transpose-partner `M_X j = (X0ᴴ * (U_X j)ᴴ * X0)ᵀ`:
  have hM_props : ∀ (X : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ)
      (hX_u : ∀ j, X j ∈ Matrix.unitaryGroup (Fin D) ℂ)
      (hX_o : ∀ j k, Matrix.trace ((X j)ᴴ * X k) = if j = k then (D : ℂ) else 0)
      (γ : Fin (D ^ 2) → Fin (D ^ 2) → ℂ)
      (hU_comm : ∀ k l, (X k * (X j0)ᴴ) * (X l * (X j0)ᴴ) = γ k l • ((X l * (X j0)ᴴ) * (X k * (X j0)ᴴ)))
      (hU_mul : ∀ k l, ∃ c : ℂ, star c * c = 1 ∧ (X k * (X j0)ᴴ) * (X l * (X j0)ᴴ) = c • (X (addG k l) * (X j0)ᴴ)),
      let UX := fun j => X j * (X j0)ᴴ
      let MX := fun j => ((X j0)ᴴ * (UX j)ᴴ * X j0)ᵀ
      (UX j0 = 1) ∧
      (∀ j, UX j ∈ Matrix.unitaryGroup (Fin D) ℂ) ∧
      (∀ j k, Matrix.trace ((UX j)ᴴ * UX k) = if j = k then (D : ℂ) else 0) ∧
      (MX j0 = 1) ∧
      (∀ j, MX j ∈ Matrix.unitaryGroup (Fin D) ℂ) ∧
      (∀ j k, Matrix.trace ((MX j)ᴴ * MX k) = if j = k then (D : ℂ) else 0) ∧
      (∀ k l, ∃ c : ℂ, star c * c = 1 ∧ MX k * MX l = c • MX (addG k l)) ∧
      (∀ k l, MX k * MX l = (γ k l)⁻¹ • (MX l * MX k)) := by
    intro X hX_u hX_o γ hUc hUm UX MX
    have hUX_u : ∀ j, UX j ∈ Matrix.unitaryGroup (Fin D) ℂ := fun j =>
      Submonoid.mul_mem _ (hX_u j) (Unitary.star_mem (hX_u j0))
    have hUX0 : UX j0 = 1 := hUR (hX_u j0)
    have hUX_o : ∀ j k, Matrix.trace ((UX j)ᴴ * UX k) = if j = k then (D : ℂ) else 0 := fun j k => by
      dsimp only [UX]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Matrix.trace (X j0 * (X j)ᴴ * (X k * (X j0)ᴴ))
          = Matrix.trace ((X j0 * (X j)ᴴ * X k) * (X j0)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((X j0)ᴴ * (X j0 * ((X j)ᴴ * X k))) := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((X j)ᴴ * X k) := by rw [← Matrix.mul_assoc (X j0)ᴴ (X j0), hUL (hX_u j0), Matrix.one_mul]
        _ = if j = k then (D : ℂ) else 0 := hX_o j k
    have hMX_simp : ∀ j, MX j = ((X j)ᴴ * X j0)ᵀ := fun j => by
      dsimp only [MX, UX]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      congr 1; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (X j0)ᴴ (X j0), hUL (hX_u j0), Matrix.one_mul]
    have hMX0 : MX j0 = 1 := by rw [hMX_simp, hUL (hX_u j0), Matrix.transpose_one]
    have hMX_u : ∀ j, MX j ∈ Matrix.unitaryGroup (Fin D) ℂ := fun j => by
      rw [hMX_simp, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have h1 : ((X j)ᴴ * X j0) ∈ Matrix.unitaryGroup (Fin D) ℂ :=
        Submonoid.mul_mem _ (Unitary.star_mem (hX_u j)) (hX_u j0)
      have h2 := congrArg Matrix.transpose (hUL h1)
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h2
      have hct : (((X j)ᴴ * X j0)ᴴ)ᵀ = (((X j)ᴴ * X j0)ᵀ)ᴴ := by ext a b; rfl
      rwa [← hct]
    have hMX_o : ∀ j k, Matrix.trace ((MX j)ᴴ * MX k) = if j = k then (D : ℂ) else 0 := fun j k => by
      rw [hMX_simp j, hMX_simp k]
      have hct : (((X j)ᴴ * X j0)ᵀ)ᴴ = (((X j)ᴴ * X j0)ᴴ)ᵀ := by ext a b; rfl
      rw [hct, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      calc Matrix.trace ((X k)ᴴ * X j0 * ((X j0)ᴴ * X j))
          = Matrix.trace ((X k)ᴴ * (X j0 * (X j0)ᴴ) * X j) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((X k)ᴴ * X j) := by rw [hUR (hX_u j0), Matrix.mul_one]
        _ = if k = j then (D : ℂ) else 0 := hX_o k j
        _ = if j = k then (D : ℂ) else 0 := by simp only [eq_comm]
    have hMX_mul_raw : ∀ k l, MX k * MX l = ((X j0)ᴴ * (UX k * UX l)ᴴ * X j0)ᵀ := fun k l => by
      dsimp only [MX]; rw [← Matrix.transpose_mul]; congr 1
      calc (X j0)ᴴ * (UX l)ᴴ * X j0 * ((X j0)ᴴ * (UX k)ᴴ * X j0)
          = (X j0)ᴴ * (UX l)ᴴ * (X j0 * (X j0)ᴴ) * (UX k)ᴴ * X j0 := by simp only [Matrix.mul_assoc]
        _ = (X j0)ᴴ * ((UX l)ᴴ * (UX k)ᴴ) * X j0 := by rw [hUR (hX_u j0), Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (X j0)ᴴ * (UX k * UX l)ᴴ * X j0 := by rw [← Matrix.conjTranspose_mul]
    have hMX_mul : ∀ k l, ∃ c : ℂ, star c * c = 1 ∧ MX k * MX l = c • MX (addG k l) := fun k l => by
      rcases hUm k l with ⟨c, hc, hmul⟩
      refine ⟨star c, by rw [star_star, mul_comm]; exact hc, ?_⟩
      rw [hMX_mul_raw k l, hmul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul]
    have hMX_comm : ∀ k l, MX k * MX l = (γ k l)⁻¹ • (MX l * MX k) := fun k l => by
      have hγ_unit : star (γ k l) * γ k l = 1 := by
        have h1 := hUL (Submonoid.mul_mem _ (hUX_u k) (hUX_u l))
        rw [hUc k l, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            hUL (Submonoid.mul_mem _ (hUX_u l) (hUX_u k))] at h1
        simpa using congrFun (congrFun h1 ⟨0, hD0⟩) ⟨0, hD0⟩
      have hst_eq : star (γ k l) = (γ k l)⁻¹ := eq_inv_of_mul_eq_one_left hγ_unit
      rw [hMX_mul_raw k l, hMX_mul_raw l k, hUc k l, Matrix.conjTranspose_smul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, hst_eq]
    exact ⟨hUX0, hUX_u, hUX_o, hMX0, hMX_u, hMX_o, hMX_mul, hMX_comm⟩
  have hU3_comm' : ∀ k l, (B1.A 2 k * (B1.A 2 j0)ᴴ) * (B1.A 2 l * (B1.A 2 j0)ᴴ) =
      (β0 k l)⁻¹ • ((B1.A 2 l * (B1.A 2 j0)ᴴ) * (B1.A 2 k * (B1.A 2 j0)ᴴ)) := fun k l => by
    have h := hU3_comm k l; rw [hβ3_eq k l] at h; exact h
  have hU3_mul' : ∀ k l, ∃ c : ℂ, star c * c = 1 ∧
      (B1.A 2 k * (B1.A 2 j0)ᴴ) * (B1.A 2 l * (B1.A 2 j0)ᴴ) =
      c • (B1.A 2 (addG k l) * (B1.A 2 j0)ᴴ) := fun k l => by
    rcases hU3_mul k l with ⟨c, hc, hm⟩
    exact ⟨c, hc, by rw [← hadd3_eq k l]; exact hm⟩
  have hU7_comm' : ∀ k l, (B1_4.A 1 k * (B1_4.A 1 j0)ᴴ) * (B1_4.A 1 l * (B1_4.A 1 j0)ᴴ) =
      (β0 k l)⁻¹ • ((B1_4.A 1 l * (B1_4.A 1 j0)ᴴ) * (B1_4.A 1 k * (B1_4.A 1 j0)ᴴ)) := fun k l => by
    have h := hU7_comm k l; rw [hβ4_eq k l] at h; exact h
  have hU7_mul' : ∀ k l, ∃ c : ℂ, star c * c = 1 ∧
      (B1_4.A 1 k * (B1_4.A 1 j0)ᴴ) * (B1_4.A 1 l * (B1_4.A 1 j0)ᴴ) =
      c • (B1_4.A 1 (addG k l) * (B1_4.A 1 j0)ᴴ) := fun k l => by
    rcases hU7_mul k l with ⟨c, hc, hm⟩
    exact ⟨c, hc, by rw [← hadd4_eq k l]; exact hm⟩
  have hP0 := hM_props (B1.A 0) (B1.unitary 0) (B1.hs_orth 0) β0 hU0_comm hU0_mul
  have hP2 := hM_props (B1.A 1) (B1.unitary 1) (B1.hs_orth 1) (fun k l => (β0 k l)⁻¹) hU2_comm hU2_mul
  have hP3 := hM_props (B1.A 2) (B1.unitary 2) (B1.hs_orth 2) (fun k l => (β0 k l)⁻¹) hU3_comm' hU3_mul'
  have hP7 := hM_props (B1_4.A 1) (B1_4.unitary 1) (B1_4.hs_orth 1) (fun k l => (β0 k l)⁻¹) hU7_comm' hU7_mul'
  have hE0 : ∀ v : Fin 8, E v 0 = 1 := fun v => by
    dsimp only [E]; rw [heG_zero]
    fin_cases v
    · exact hP0.1
    · exact hP0.2.2.2.1
    · exact hP2.1
    · exact hP3.1
    · exact hP2.2.2.2.1
    · exact hP3.2.2.2.1
    · exact hP7.2.2.2.1
    · exact hP7.1
  have hE_unit : ∀ (v : Fin 8) (g : G), E v g ∈ Matrix.unitaryGroup (Fin D) ℂ := fun v g => by
    dsimp only [E]
    fin_cases v
    · exact hP0.2.1 _
    · exact hP0.2.2.2.2.1 _
    · exact hP2.2.1 _
    · exact hP3.2.1 _
    · exact hP2.2.2.2.2.1 _
    · exact hP3.2.2.2.2.1 _
    · exact hP7.2.2.2.2.1 _
    · exact hP7.2.1 _
  have hE_orth : ∀ (v : Fin 8) (g h : G), Matrix.trace ((E v g)ᴴ * E v h) = if g = h then (D : ℂ) else 0 := by
    intro v g h
    have hite : (if g = h then (D : ℂ) else 0) = (if eG g = eG h then (D : ℂ) else 0) := by
      by_cases hgh : g = h
      · subst hgh; simp
      · have hne : eG g ≠ eG h := fun h1 => hgh (eG.injective h1)
        simp [hgh, hne]
    rw [hite]; dsimp only [E]
    fin_cases v
    · exact hP0.2.2.1 (eG g) (eG h)
    · exact hP0.2.2.2.2.2.1 (eG g) (eG h)
    · exact hP2.2.2.1 (eG g) (eG h)
    · exact hP3.2.2.1 (eG g) (eG h)
    · exact hP2.2.2.2.2.2.1 (eG g) (eG h)
    · exact hP3.2.2.2.2.2.1 (eG g) (eG h)
    · exact hP7.2.2.2.2.2.1 (eG g) (eG h)
    · exact hP7.2.2.1 (eG g) (eG h)
  have hE_mul : ∀ (v : Fin 8) (g h : G), ∃ c : ℂ, star c * c = 1 ∧ E v g * E v h = c • E v (g + h) := by
    intro v g h
    dsimp only [E]; rw [heG_add]
    fin_cases v
    · exact hU0_mul (eG g) (eG h)
    · exact hP0.2.2.2.2.2.2.1 (eG g) (eG h)
    · exact hU2_mul (eG g) (eG h)
    · exact hU3_mul' (eG g) (eG h)
    · exact hP2.2.2.2.2.2.2.1 (eG g) (eG h)
    · exact hP3.2.2.2.2.2.2.1 (eG g) (eG h)
    · exact hP7.2.2.2.2.2.2.1 (eG g) (eG h)
    · exact hU7_mul' (eG g) (eG h)
  have hE_comm : ∀ (v : Fin 8) (g h : G),
      E v g * E v h = (if v ∈ ({0, 4, 5, 6} : Finset (Fin 8)) then β g h else (β g h)⁻¹) • (E v h * E v g) := by
    intro v g h
    dsimp only [E, β]
    fin_cases v
    · exact hU0_comm (eG g) (eG h)
    · exact hP0.2.2.2.2.2.2.2 (eG g) (eG h)
    · exact hU2_comm (eG g) (eG h)
    · exact hU3_comm' (eG g) (eG h)
    · change M2 (eG g) * M2 (eG h) = β0 (eG g) (eG h) • (M2 (eG h) * M2 (eG g))
      rw [← inv_inv (β0 (eG g) (eG h))]; exact hP2.2.2.2.2.2.2.2 (eG g) (eG h)
    · change M3 (eG g) * M3 (eG h) = β0 (eG g) (eG h) • (M3 (eG h) * M3 (eG g))
      rw [← inv_inv (β0 (eG g) (eG h))]; exact hP3.2.2.2.2.2.2.2 (eG g) (eG h)
    · change M7 (eG g) * M7 (eG h) = β0 (eG g) (eG h) • (M7 (eG h) * M7 (eG g))
      rw [← inv_inv (β0 (eG g) (eG h))]; exact hP7.2.2.2.2.2.2.2 (eG g) (eG h)
    · exact hU7_comm' (eG g) (eG h)
  have hβ_alt : Layer3.IsAltBicharacter G β := by
    rcases hβ0_alt with ⟨hml, hmr, halt, hnd⟩
    refine ⟨fun x y z => ?_, fun x y z => ?_, fun x => halt (eG x), fun x hx => ?_⟩
    · change β0 (eG (x + y)) (eG z) = β0 (eG x) (eG z) * β0 (eG y) (eG z)
      rw [heG_add]; exact hml (eG x) (eG y) (eG z)
    · change β0 (eG x) (eG (y + z)) = β0 (eG x) (eG y) * β0 (eG x) (eG z)
      rw [heG_add]; exact hmr (eG x) (eG y) (eG z)
    · have h1 : eG x = @Zero.zero _ instG.toZero :=
        hnd (eG x) fun y => by simpa [β] using hx (eG.symm y)
      exact eG.injective (h1.trans (h0_2.trans heG_zero.symm))
  -- Helper: global HS-orthogonality of `globalLocalOp (fun v => E v (f v))`:
  have hglob_orth : ∀ f g : Fin 8 → G,
      Matrix.trace ((globalLocalOp (fun v => E v (f v)))ᴴ * globalLocalOp (fun v => E v (g v))) =
      if f = g then (D : ℂ) ^ 8 else 0 := by
    intro f g
    rw [globalLocalOp_conjTranspose, globalLocalOp_mul, globalLocalOp_trace]
    simp_rw [hE_orth]
    by_cases hfg : f = g
    · subst hfg; simp
    · simp only [hfg, ↓reduceIte]
      have hex : ∃ v : Fin 8, f v ≠ g v := by
        by_contra hall; push Not at hall; exact hfg (funext hall)
      rcases hex with ⟨v, hv⟩
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
  -- 5. Express all 4 plane stabilizer families `S_2, S_3, S_4, S_*` in the `E` basis using Step 3 on `Pl_*`:
  have hS2_eq : ∀ g : G,
      globalLocalOp (fun v => E v (if v ∈ ({0, 1, 2, 4} : Finset (Fin 8)) then g else 0)) *ᵥ Ψ = Ψ := by
    intro g
    have h := hS2_fix (eG g)
    have hloc : (fun v : Fin 8 => E v (if v ∈ ({0, 1, 2, 4} : Finset (Fin 8)) then g else 0)) =
        (fun v : Fin 8 =>
          if v = part_1_2.e (0, 0) then B1.A 0 (eG g) * (B1.A 0 j0)ᴴ
          else if v = part_1_2.e (0, 1) then ((B1.A 0 j0)ᴴ * (B1.A 0 (eG g) * (B1.A 0 j0)ᴴ)ᴴ * B1.A 0 j0)ᵀ
          else if v = part_1_2.e (1, 0) then B1.A 1 (eG g) * (B1.A 1 j0)ᴴ
          else if v = part_1_2.e (1, 1) then ((B1.A 1 j0)ᴴ * (B1.A 1 (eG g) * (B1.A 1 j0)ᴴ)ᴴ * B1.A 1 j0)ᵀ
          else 1) := by
      funext v; fin_cases v
      · simp [part_1_2, mkPart, E, E_fin, U0]
      · simp [part_1_2, mkPart, E, E_fin, M0, U0]
      · simp [part_1_2, mkPart, E, E_fin, U2]
      · simp [part_1_2, mkPart, hE0]
      · simp [part_1_2, mkPart, E, E_fin, M2, U2]
      · simp [part_1_2, mkPart, hE0]
      · simp [part_1_2, mkPart, hE0]
      · simp [part_1_2, mkPart, hE0]
    rw [hloc]; exact h
  have hS3_eq : ∀ g : G,
      globalLocalOp (fun v => E v (if v ∈ ({0, 1, 3, 5} : Finset (Fin 8)) then g else 0)) *ᵥ Ψ = Ψ := by
    intro g
    have h := hS3_fix (eG g)
    have hloc : (fun v : Fin 8 => E v (if v ∈ ({0, 1, 3, 5} : Finset (Fin 8)) then g else 0)) =
        (fun v : Fin 8 =>
          if v = part_1_3.e (0, 0) then B1_3.A 0 (eG g) * (B1_3.A 0 j0)ᴴ
          else if v = part_1_3.e (0, 1) then ((B1_3.A 0 j0)ᴴ * (B1_3.A 0 (eG g) * (B1_3.A 0 j0)ᴴ)ᴴ * B1_3.A 0 j0)ᵀ
          else if v = part_1_3.e (1, 0) then B1_3.A 1 (eG g) * (B1_3.A 1 j0)ᴴ
          else if v = part_1_3.e (1, 1) then ((B1_3.A 1 j0)ᴴ * (B1_3.A 1 (eG g) * (B1_3.A 1 j0)ᴴ)ᴴ * B1_3.A 1 j0)ᵀ
          else 1) := by
      funext v; fin_cases v
      · simp [part_1_3, mkPart, B1_3, Step1Basis.reindexPairs, σ13, E, E_fin, U0]
      · simp [part_1_3, mkPart, B1_3, Step1Basis.reindexPairs, σ13, E, E_fin, M0, U0]
      · simp [part_1_3, mkPart, hE0]
      · simp [part_1_3, mkPart, B1_3, Step1Basis.reindexPairs, σ13, E, E_fin, U3]
      · simp [part_1_3, mkPart, hE0]
      · simp [part_1_3, mkPart, B1_3, Step1Basis.reindexPairs, σ13, E, E_fin, M3, U3]
      · simp [part_1_3, mkPart, hE0]
      · simp [part_1_3, mkPart, hE0]
    rw [hloc]; exact h
  have hS4_eq : ∀ g : G,
      globalLocalOp (fun v => E v (if v ∈ ({0, 1, 6, 7} : Finset (Fin 8)) then g else 0)) *ᵥ Ψ = Ψ := by
    intro g
    have h := hS4_fix (eG g)
    have hloc : (fun v : Fin 8 => E v (if v ∈ ({0, 1, 6, 7} : Finset (Fin 8)) then g else 0)) =
        (fun v : Fin 8 =>
          if v = part_1_4.e (0, 0) then B1_4.A 0 (eG g) * (B1_4.A 0 j0)ᴴ
          else if v = part_1_4.e (0, 1) then ((B1_4.A 0 j0)ᴴ * (B1_4.A 0 (eG g) * (B1_4.A 0 j0)ᴴ)ᴴ * B1_4.A 0 j0)ᵀ
          else if v = part_1_4.e (1, 0) then B1_4.A 1 (eG g) * (B1_4.A 1 j0)ᴴ
          else if v = part_1_4.e (1, 1) then ((B1_4.A 1 j0)ᴴ * (B1_4.A 1 (eG g) * (B1_4.A 1 j0)ᴴ)ᴴ * B1_4.A 1 j0)ᵀ
          else 1) := by
      funext v; fin_cases v
      · simp [part_1_4, mkPart, B1_4, Step1Basis.reindexPairs, σ14, E, E_fin, U0]
      · simp [part_1_4, mkPart, B1_4, Step1Basis.reindexPairs, σ14, E, E_fin, M0, U0]
      · simp [part_1_4, mkPart, hE0]
      · simp [part_1_4, mkPart, hE0]
      · simp [part_1_4, mkPart, hE0]
      · simp [part_1_4, mkPart, hE0]
      · simp [part_1_4, mkPart, B1_4, Step1Basis.reindexPairs, σ14, E, E_fin, M7, U7]
      · simp [part_1_4, mkPart, B1_4, Step1Basis.reindexPairs, σ14, E, E_fin, U7]
    rw [hloc]; exact h
  -- Step 3 alignment of `S_*` (`part_2_star` on `{0, 2, 3, 6}`) into `E`:
  have hst3_0 := step3_dir_indep hD hΨ B1 B2_pl2 (by decide) (by decide) (by decide) (by decide)
  have hst3_2 := step3_dir_indep hD hΨ B1_2f B2_pl2f (by decide) (by decide) (by decide) (by decide)
  have hst3_3 := step3_dir_indep hD hΨ B1_5 B2_pl5 (by decide) (by decide) (by decide) (by decide)
  have hst3_6 := step3_dir_indep hD hΨ B1_5f B2_pl5f (by decide) (by decide) (by decide) (by decide)
  have hM_star_adj : ∀ (X : Fin (D ^ 2) → Matrix (Fin D) (Fin D) ℂ)
      (hX_u : ∀ j, X j ∈ Matrix.unitaryGroup (Fin D) ℂ) (k : Fin (D ^ 2)),
      ((X j0)ᴴ * (X k * (X j0)ᴴ)ᴴ * X j0)ᵀ = ((X k)ᵀ * ((X j0)ᵀ)ᴴ)ᴴ := by
    intro X hX_u k
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h1 : (X j0)ᴴ * (X j0 * (X k)ᴴ) * X j0 = (X k)ᴴ * X j0 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (X j0)ᴴ (X j0), hUL (hX_u j0), Matrix.one_mul]
    rw [h1, Matrix.transpose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hct : ((X k)ᴴ)ᵀ = ((X k)ᵀ)ᴴ := by ext a b; rfl
    rw [hct]
  have hM7_adj : ∀ l : Fin (D ^ 2), M7 l = (B1.A 3 l * (B1.A 3 j0)ᴴ)ᴴ := fun l => by
    have h := hM_star_adj (fun j => (B1.A 3 j)ᵀ) (B1_4.unitary 1) l
    simpa [M7, U7, Matrix.transpose_transpose] using h
  -- Extract `S_* k = c_* k • globalLocalOp (E (f_* k))` with `M'_* k = c6 • E 6 (f_* k 6)`:
  have hSs_decomp : ∀ k : Fin (D ^ 2), ∃ (c : ℂ) (f : Fin 8 → G),
      star c * c = 1 ∧
      (∀ v : Fin 8, v ∉ ({0, 2, 3, 6} : Finset (Fin 8)) → f v = 0) ∧
      (c • globalLocalOp (fun v => E v (f v))) *ᵥ Ψ = Ψ ∧
      (∃ c6 : ℂ, star c6 * c6 = 1 ∧
        ((B2.A 1 j0)ᴴ * (B2.A 1 k * (B2.A 1 j0)ᴴ)ᴴ * B2.A 1 j0)ᵀ = c6 • E 6 (f 6)) := by
    intro k
    rcases hst3_0 k with ⟨l0, c0, hc0, h0⟩
    rcases hst3_2 k with ⟨l2, c2, hc2, h2⟩
    rcases hst3_3 k with ⟨l3, c3, hc3, h3⟩
    rcases hst3_6 k with ⟨l6, c6, hc6, h6⟩
    -- At site `2`, `((B2.A 0 k)ᵀ * ((B2.A 0 j0)ᵀ)ᴴ)ᴴ = star c2 • (E 2 (eG.symm l2))ᴴ = c2' • E 2 (-(eG.symm l2))`:
    have hE2_neg : ∃ c2' : ℂ, star c2' * c2' = 1 ∧
        ((B2.A 0 j0)ᴴ * (B2.A 0 k * (B2.A 0 j0)ᴴ)ᴴ * B2.A 0 j0)ᵀ = c2' • E 2 (-(eG.symm l2)) := by
      have hM2s : ((B2.A 0 j0)ᴴ * (B2.A 0 k * (B2.A 0 j0)ᴴ)ᴴ * B2.A 0 j0)ᵀ =
          star c2 • (E 2 (eG.symm l2))ᴴ := by
        rw [hM_star_adj (B2.A 0) (B2.unitary 0) k]
        have h2' : (B2.A 0 k)ᵀ * ((B2.A 0 j0)ᵀ)ᴴ = c2 • E 2 (eG.symm l2) := by
          simpa [B2_pl2f, B1_2f, Step1Basis.reindexPairs, σ2pl2, σ12f, E, E_fin, U2] using h2
        rw [h2', Matrix.conjTranspose_smul]
      rcases hE_mul 2 (eG.symm l2) (-(eG.symm l2)) with ⟨d, hd, hdmul⟩
      rw [add_neg_cancel, hE0 2] at hdmul
      have hadj : (E 2 (eG.symm l2))ᴴ = star d • E 2 (-(eG.symm l2)) := by
        have h1 := congrArg (fun X => (E 2 (eG.symm l2))ᴴ * X) hdmul
        rw [← Matrix.mul_assoc, hUL (hE_unit 2 _), Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
        calc (E 2 (eG.symm l2))ᴴ = (star d * d) • (E 2 (eG.symm l2))ᴴ := by rw [hd, one_smul]
          _ = star d • (d • (E 2 (eG.symm l2))ᴴ) := (smul_smul _ _ _).symm
          _ = star d • E 2 (-(eG.symm l2)) := by rw [← h1]
      refine ⟨star c2 * star d, ?_, ?_⟩
      · calc star (star c2 * star d) * (star c2 * star d) = (star c2 * c2) * (star d * d) := by
              rw [star_mul', star_star, star_star]; ring
          _ = 1 := by rw [hc2, hd, mul_one]
      · rw [hM2s, hadj, smul_smul]
    rcases hE2_neg with ⟨c2', hc2', h2_eq⟩
    have h6_eq : ((B2.A 1 j0)ᴴ * (B2.A 1 k * (B2.A 1 j0)ᴴ)ᴴ * B2.A 1 j0)ᵀ = star c6 • E 6 (eG.symm l6) := by
      rw [hM_star_adj (B2.A 1) (B2.unitary 1) k]
      have h6' : (B2.A 1 k)ᵀ * ((B2.A 1 j0)ᵀ)ᴴ = c6 • (B1.A 3 l6 * (B1.A 3 j0)ᴴ) := by
        simpa [B2_pl5f, B1_5f, Step1Basis.reindexPairs, σ2pl5, σ15f] using h6
      rw [h6', Matrix.conjTranspose_smul, ← hM7_adj l6]
      rfl
    let f : Fin 8 → G := fun v =>
      match v with
      | 0 => eG.symm l0 | 2 => -(eG.symm l2) | 3 => eG.symm l3 | 6 => eG.symm l6 | _ => 0
    let sc : Fin 8 → ℂ := fun v =>
      match v with
      | 0 => c0 | 2 => c2' | 3 => c3 | 6 => star c6 | _ => 1
    have hsc_prod : star (∏ v : Fin 8, sc v) * (∏ v : Fin 8, sc v) = 1 := by
      rw [Fin.prod_univ_eight]
      simp only [sc, mul_one]
      calc star (c0 * c2' * c3 * star c6) * (c0 * c2' * c3 * star c6)
          = (star c0 * c0) * (star c2' * c2') * (star c3 * c3) * (star c6 * c6) := by
            simp only [star_mul, star_star]; ring
        _ = 1 := by rw [hc0, hc2', hc3, hc6]; norm_num
    have hloc_s : (fun v : Fin 8 =>
        if v = part_2_star.e (0, 0) then B2.A 0 k * (B2.A 0 j0)ᴴ
        else if v = part_2_star.e (0, 1) then ((B2.A 0 j0)ᴴ * (B2.A 0 k * (B2.A 0 j0)ᴴ)ᴴ * B2.A 0 j0)ᵀ
        else if v = part_2_star.e (1, 0) then B2.A 1 k * (B2.A 1 j0)ᴴ
        else if v = part_2_star.e (1, 1) then ((B2.A 1 j0)ᴴ * (B2.A 1 k * (B2.A 1 j0)ᴴ)ᴴ * B2.A 1 j0)ᵀ
        else 1) = fun v => sc v • E v (f v) := by
      funext v; fin_cases v
      · simpa [part_2_star, mkPart, B2_pl2, Step1Basis.reindexPairs, σ2pl2, sc, f, E, E_fin, U0] using h0
      · simp [part_2_star, mkPart, sc, f, hE0]
      · simpa [part_2_star, mkPart, sc, f] using h2_eq
      · simpa [part_2_star, mkPart, B2_pl5, B1_5, Step1Basis.reindexPairs, σ2pl5, σ15, sc, f, E, E_fin, U3] using h3
      · simp [part_2_star, mkPart, sc, f, hE0]
      · simp [part_2_star, mkPart, sc, f, hE0]
      · simpa [part_2_star, mkPart, sc, f] using h6_eq
      · simp [part_2_star, mkPart, sc, f, hE0]
    refine ⟨∏ v : Fin 8, sc v, f, hsc_prod, ?_, ?_, ⟨star c6, by rw [star_star, mul_comm]; exact hc6, h6_eq⟩⟩
    · intro v hv; fin_cases v <;> simp [f] at hv ⊢
    · have hfix := hSs_fix k
      dsimp only at hfix
      rw [hloc_s, globalLocalOp_smul] at hfix
      exact hfix
  let c_star : Fin (D ^ 2) → ℂ := fun k => Classical.choose (hSs_decomp k)
  let f_star : Fin (D ^ 2) → (Fin 8 → G) := fun k => Classical.choose (Classical.choose_spec (hSs_decomp k))
  have hc_star_unit : ∀ k, star (c_star k) * c_star k = 1 :=
    fun k => (Classical.choose_spec (Classical.choose_spec (hSs_decomp k))).1
  have hf_star_supp : ∀ k (v : Fin 8), v ∉ ({0, 2, 3, 6} : Finset (Fin 8)) → f_star k v = 0 :=
    fun k => (Classical.choose_spec (Classical.choose_spec (hSs_decomp k))).2.1
  have hSs_fix_E : ∀ k, (c_star k • globalLocalOp (fun v => E v (f_star k v))) *ᵥ Ψ = Ψ :=
    fun k => (Classical.choose_spec (Classical.choose_spec (hSs_decomp k))).2.2.1
  have hf_star_6_inj : Function.Injective (fun k => f_star k 6) := by
    intro k l hkl
    change f_star k 6 = f_star l 6 at hkl
    by_contra hne
    rcases (Classical.choose_spec (Classical.choose_spec (hSs_decomp k))).2.2.2 with ⟨ck, hck, hk_eq⟩
    rcases (Classical.choose_spec (Classical.choose_spec (hSs_decomp l))).2.2.2 with ⟨cl, hcl, hl_eq⟩
    have horth_B2 : Matrix.trace ((((B2.A 1 j0)ᴴ * (B2.A 1 k * (B2.A 1 j0)ᴴ)ᴴ * B2.A 1 j0)ᵀ)ᴴ *
        (((B2.A 1 j0)ᴴ * (B2.A 1 l * (B2.A 1 j0)ᴴ)ᴴ * B2.A 1 j0)ᵀ)) = 0 := by
      have h1 : ∀ m, ((B2.A 1 j0)ᴴ * (B2.A 1 m * (B2.A 1 j0)ᴴ)ᴴ * B2.A 1 j0)ᵀ = ((B2.A 1 m)ᴴ * B2.A 1 j0)ᵀ := fun m => by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; congr 1
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (B2.A 1 j0)ᴴ (B2.A 1 j0), hUL (B2.unitary 1 j0), Matrix.one_mul]
      rw [h1 k, h1 l]
      have hct : (((B2.A 1 k)ᴴ * B2.A 1 j0)ᵀ)ᴴ = (((B2.A 1 k)ᴴ * B2.A 1 j0)ᴴ)ᵀ := by ext a b; rfl
      rw [hct, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Matrix.trace ((B2.A 1 l)ᴴ * B2.A 1 j0 * ((B2.A 1 j0)ᴴ * B2.A 1 k))
          = Matrix.trace ((B2.A 1 l)ᴴ * (B2.A 1 j0 * (B2.A 1 j0)ᴴ) * B2.A 1 k) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((B2.A 1 l)ᴴ * B2.A 1 k) := by rw [hUR (B2.unitary 1 j0), Matrix.mul_one]
        _ = 0 := by rw [B2.hs_orth 1 l k]; simp [Ne.symm hne]
    rw [hk_eq, hl_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul] at horth_B2
    change star ck * cl * Matrix.trace ((E 6 (f_star k 6))ᴴ * E 6 (f_star l 6)) = 0 at horth_B2
    rw [hkl, hE_orth 6] at horth_B2
    simp only [↓reduceIte] at horth_B2
    have hck_ne : star ck ≠ 0 := fun h0 => by rw [h0, zero_mul] at hck; norm_num at hck
    have hcl_ne : cl ≠ 0 := fun h0 => by rw [h0, mul_zero] at hcl; norm_num at hcl
    exact mul_ne_zero (mul_ne_zero hck_ne hcl_ne) hD_ne horth_B2
  -- 6. Build the stabilizer group `L ≤ (Fin 8 → G)` of all labels `f` admitting a unit scalar `α` with `(α • globalLocalOp (E f)) *ᵥ Ψ = Ψ`:
  have hL_closed_mul : ∀ {f1 f2 : Fin 8 → G} {a1 a2 : ℂ},
      star a1 * a1 = 1 → star a2 * a2 = 1 →
      (a1 • globalLocalOp (fun v => E v (f1 v))) *ᵥ Ψ = Ψ →
      (a2 • globalLocalOp (fun v => E v (f2 v))) *ᵥ Ψ = Ψ →
      ∃ a12 : ℂ, star a12 * a12 = 1 ∧
        (a1 • globalLocalOp (fun v => E v (f1 v))) * (a2 • globalLocalOp (fun v => E v (f2 v))) =
          a12 • globalLocalOp (fun v => E v ((f1 + f2) v)) ∧
        (a12 • globalLocalOp (fun v => E v ((f1 + f2) v))) *ᵥ Ψ = Ψ := by
    intro f1 f2 a1 a2 ha1 ha2 h1 h2
    have hloc_m : ∀ v : Fin 8, ∃ cv : ℂ, star cv * cv = 1 ∧ E v (f1 v) * E v (f2 v) = cv • E v ((f1 + f2) v) :=
      fun v => hE_mul v (f1 v) (f2 v)
    let cv : Fin 8 → ℂ := fun v => Classical.choose (hloc_m v)
    have hcv_u : ∀ v, star (cv v) * cv v = 1 := fun v => (Classical.choose_spec (hloc_m v)).1
    have hcv_e : ∀ v, E v (f1 v) * E v (f2 v) = cv v • E v ((f1 + f2) v) :=
      fun v => (Classical.choose_spec (hloc_m v)).2
    let a12 : ℂ := a1 * a2 * ∏ v : Fin 8, cv v
    have ha12_u : star a12 * a12 = 1 := by
      have hpu : star (∏ v : Fin 8, cv v) * (∏ v : Fin 8, cv v) = 1 := by
        rw [star_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun v _ => hcv_u v
      dsimp only [a12]
      calc star (a1 * a2 * ∏ v : Fin 8, cv v) * (a1 * a2 * ∏ v : Fin 8, cv v)
          = (star a1 * a1) * (star a2 * a2) * (star (∏ v : Fin 8, cv v) * ∏ v : Fin 8, cv v) := by
            simp only [star_mul]; ring
        _ = 1 := by rw [ha1, ha2, hpu]; norm_num
    have hprod_eq : (a1 • globalLocalOp (fun v => E v (f1 v))) * (a2 • globalLocalOp (fun v => E v (f2 v))) =
        a12 • globalLocalOp (fun v => E v ((f1 + f2) v)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, globalLocalOp_mul]
      have hfn : (fun v : Fin 8 => E v (f1 v) * E v (f2 v)) = fun v => cv v • E v ((f1 + f2) v) :=
        funext hcv_e
      rw [hfn, globalLocalOp_smul, smul_smul]
    have hfix12 : (a12 • globalLocalOp (fun v => E v ((f1 + f2) v))) *ᵥ Ψ = Ψ := by
      rw [← hprod_eq, ← Matrix.mulVec_mulVec, h2, h1]
    exact ⟨a12, ha12_u, hprod_eq, hfix12⟩
  have hL_closed_neg : ∀ {f : Fin 8 → G} {a : ℂ},
      star a * a = 1 → (a • globalLocalOp (fun v => E v (f v))) *ᵥ Ψ = Ψ →
      ∃ an : ℂ, star an * an = 1 ∧
        (a • globalLocalOp (fun v => E v (f v)))ᴴ = an • globalLocalOp (fun v => E v ((-f) v)) ∧
        (an • globalLocalOp (fun v => E v ((-f) v))) *ᵥ Ψ = Ψ := by
    intro f a ha hf
    have hloc_n : ∀ v : Fin 8, ∃ cv : ℂ, star cv * cv = 1 ∧ (E v (f v))ᴴ = cv • E v ((-f) v) := by
      intro v
      rcases hE_mul v (f v) (-(f v)) with ⟨d, hd, hdmul⟩
      rw [add_neg_cancel, hE0 v] at hdmul
      have h1 := congrArg (fun X => (E v (f v))ᴴ * X) hdmul
      rw [← Matrix.mul_assoc, hUL (hE_unit v _), Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
      refine ⟨star d, by rw [star_star, mul_comm]; exact hd, ?_⟩
      calc (E v (f v))ᴴ = (star d * d) • (E v (f v))ᴴ := by rw [hd, one_smul]
        _ = star d • (d • (E v (f v))ᴴ) := (smul_smul _ _ _).symm
        _ = star d • E v (-(f v)) := by rw [← h1]
    let cv : Fin 8 → ℂ := fun v => Classical.choose (hloc_n v)
    have hcv_u : ∀ v, star (cv v) * cv v = 1 := fun v => (Classical.choose_spec (hloc_n v)).1
    have hcv_e : ∀ v, (E v (f v))ᴴ = cv v • E v ((-f) v) := fun v => (Classical.choose_spec (hloc_n v)).2
    let an : ℂ := star a * ∏ v : Fin 8, cv v
    have han_u : star an * an = 1 := by
      have hpu : star (∏ v : Fin 8, cv v) * (∏ v : Fin 8, cv v) = 1 := by
        rw [star_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun v _ => hcv_u v
      dsimp only [an]
      calc star (star a * ∏ v : Fin 8, cv v) * (star a * ∏ v : Fin 8, cv v)
          = (star a * a) * (star (∏ v : Fin 8, cv v) * ∏ v : Fin 8, cv v) := by
            simp only [star_mul, star_star]; ring
        _ = 1 := by rw [ha, hpu, mul_one]
    have hadj_eq : (a • globalLocalOp (fun v => E v (f v)))ᴴ = an • globalLocalOp (fun v => E v ((-f) v)) := by
      rw [Matrix.conjTranspose_smul, globalLocalOp_conjTranspose]
      have hfn : (fun v : Fin 8 => (E v (f v))ᴴ) = fun v => cv v • E v ((-f) v) := funext hcv_e
      rw [hfn, globalLocalOp_smul, smul_smul]
    have hUglob : (a • globalLocalOp (fun v => E v (f v)))ᴴ * (a • globalLocalOp (fun v => E v (f v))) = 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ha, one_smul,
          globalLocalOp_conjTranspose, globalLocalOp_mul]
      have hfn : (fun v : Fin 8 => (E v (f v))ᴴ * E v (f v)) = fun _ => 1 := funext fun v => hUL (hE_unit v _)
      rw [hfn, globalLocalOp_one]
    have hfixn : (an • globalLocalOp (fun v => E v ((-f) v))) *ᵥ Ψ = Ψ := by
      rw [← hadj_eq]
      calc (a • globalLocalOp (fun v => E v (f v)))ᴴ *ᵥ Ψ
          = (a • globalLocalOp (fun v => E v (f v)))ᴴ *ᵥ ((a • globalLocalOp (fun v => E v (f v))) *ᵥ Ψ) := by rw [hf]
        _ = ((a • globalLocalOp (fun v => E v (f v)))ᴴ * (a • globalLocalOp (fun v => E v (f v)))) *ᵥ Ψ :=
            Matrix.mulVec_mulVec _ _ _
        _ = Ψ := by rw [hUglob, Matrix.one_mulVec]
    exact ⟨an, han_u, hadj_eq, hfixn⟩
  let L : AddSubgroup (Fin 8 → G) :=
    { carrier := { f | ∃ a : ℂ, star a * a = 1 ∧ (a • globalLocalOp (fun v => E v (f v))) *ᵥ Ψ = Ψ }
      zero_mem' := ⟨1, by simp, by
        have hfn : (fun v : Fin 8 => E v 0) = fun _ => 1 := funext hE0
        simp [hfn, globalLocalOp_one]⟩
      add_mem' := fun {f1 f2} ⟨a1, ha1, h1⟩ ⟨a2, ha2, h2⟩ => by
        rcases hL_closed_mul ha1 ha2 h1 h2 with ⟨a12, ha12, _, h12⟩
        exact ⟨a12, ha12, h12⟩
      neg_mem' := fun {f} ⟨a, ha, hf⟩ => by
        rcases hL_closed_neg ha hf with ⟨an, han, _, hn⟩
        exact ⟨an, han, hn⟩ }
  let α : ↥L → ℂ := fun p => Classical.choose p.2
  have hα_unit : ∀ p : ↥L, star (α p) * α p = 1 := fun p => (Classical.choose_spec p.2).1
  have hα_fix : ∀ p : ↥L, (α p • globalLocalOp (fun v => E v (p.1 v))) *ᵥ Ψ = Ψ :=
    fun p => (Classical.choose_spec p.2).2
  let S : ↥L → Matrix (Fin 8 → Fin D) (Fin 8 → Fin D) ℂ :=
    fun p => α p • globalLocalOp (fun v => E v (p.1 v))
  have hS_uniq : ∀ (p : ↥L) (c : ℂ), (c • globalLocalOp (fun v => E v (p.1 v))) *ᵥ Ψ = Ψ → c = α p := by
    intro p c hc
    have hvec_ne : globalLocalOp (fun v => E v (p.1 v)) *ᵥ Ψ ≠ 0 := fun h0 => by
      have h := hα_fix p; rw [Matrix.smul_mulVec, h0, smul_zero] at h; exact hΨ_ne h.symm
    have hsub : (c - α p) • (globalLocalOp (fun v => E v (p.1 v)) *ᵥ Ψ) = 0 := by
      rw [sub_smul, ← Matrix.smul_mulVec, ← Matrix.smul_mulVec, hc, hα_fix p, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hvec_ne)
  have hS_mul : ∀ p q : ↥L, S p * S q = S (p + q) := fun p q => by
    rcases hL_closed_mul (hα_unit p) (hα_unit q) (hα_fix p) (hα_fix q) with ⟨a12, _, hprod, hfix⟩
    have ha_eq : a12 = α (p + q) := hS_uniq (p + q) a12 hfix
    dsimp only [S]; rw [hprod, ha_eq]; rfl
  have hS_adj : ∀ p : ↥L, (S p)ᴴ = S (-p) := fun p => by
    rcases hL_closed_neg (hα_unit p) (hα_fix p) with ⟨an, _, hadj, hfix⟩
    have han_eq : an = α (-p) := hS_uniq (-p) an hfix
    dsimp only [S]; rw [hadj, han_eq]; rfl
  have hS_zero : S 0 = 1 := by
    have hfn : (fun v : Fin 8 => E v 0) = fun _ => 1 := funext hE0
    have h1 : α 0 = 1 := (hS_uniq 0 1 (by simp [hfn, globalLocalOp_one])).symm
    dsimp only [S]; rw [h1, one_smul]; change globalLocalOp (fun v => E v 0) = 1; rw [hfn, globalLocalOp_one]
  have hS_tr : ∀ p : ↥L, Matrix.trace (S p) = if p = 0 then (D : ℂ) ^ 8 else 0 := by
    intro p
    by_cases hp : p = 0
    · subst hp; simp only [↓reduceIte, hS_zero, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    · simp only [hp, ↓reduceIte]
      have hne0 : p.1 ≠ 0 := fun h0 => hp (Subtype.ext h0)
      have htr := hglob_orth 0 p.1
      have hfn : (fun v : Fin 8 => E v 0) = fun _ => 1 := funext hE0
      change Matrix.trace ((globalLocalOp (fun v => E v 0))ᴴ * globalLocalOp (fun v => E v (p.1 v))) =
        (if (0 : Fin 8 → G) = p.1 then (D : ℂ) ^ 8 else 0) at htr
      rw [hfn, globalLocalOp_one, Matrix.conjTranspose_one, Matrix.one_mul] at htr
      simp only [Ne.symm hne0, ↓reduceIte] at htr
      dsimp only [S]; rw [Matrix.trace_smul, smul_eq_mul, htr, mul_zero]
  -- 7. Lower bound `|L| ≥ D^8` via the injective map `(k2, k3, k4, ks) ↦ g2 k2 + g3 k3 + g4 k4 + f_star ks`:
  let g2 : G → Fin 8 → G := fun g v => if v ∈ ({0, 1, 2, 4} : Finset (Fin 8)) then g else 0
  let g3 : G → Fin 8 → G := fun g v => if v ∈ ({0, 1, 3, 5} : Finset (Fin 8)) then g else 0
  let g4 : G → Fin 8 → G := fun g v => if v ∈ ({0, 1, 6, 7} : Finset (Fin 8)) then g else 0
  have hg2_mem : ∀ g, g2 g ∈ L := fun g => ⟨1, by simp, by simpa [g2] using hS2_eq g⟩
  have hg3_mem : ∀ g, g3 g ∈ L := fun g => ⟨1, by simp, by simpa [g3] using hS3_eq g⟩
  have hg4_mem : ∀ g, g4 g ∈ L := fun g => ⟨1, by simp, by simpa [g4] using hS4_eq g⟩
  have hfs_mem : ∀ k, f_star k ∈ L := fun k => ⟨c_star k, hc_star_unit k, hSs_fix_E k⟩
  let Φ : (G × G × G × Fin (D ^ 2)) → ↥L := fun ⟨k2, k3, k4, ks⟩ =>
    ⟨g2 k2 + g3 k3 + g4 k4 + f_star ks,
     L.add_mem (L.add_mem (L.add_mem (hg2_mem k2) (hg3_mem k3)) (hg4_mem k4)) (hfs_mem ks)⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨a2, a3, a4, as⟩ ⟨b2, b3, b4, bs⟩ h
    have hf : g2 a2 + g3 a3 + g4 a4 + f_star as = g2 b2 + g3 b3 + g4 b4 + f_star bs := congrArg Subtype.val h
    have h4 : a2 = b2 := by
      have hv := congrFun hf 4
      have has4 : f_star as 4 = 0 := hf_star_supp as 4 (by decide)
      have hbs4 : f_star bs 4 = 0 := hf_star_supp bs 4 (by decide)
      simpa [g2, g3, g4, has4, hbs4] using hv
    have h5 : a3 = b3 := by
      have hv := congrFun hf 5
      have has5 : f_star as 5 = 0 := hf_star_supp as 5 (by decide)
      have hbs5 : f_star bs 5 = 0 := hf_star_supp bs 5 (by decide)
      simpa [g2, g3, g4, has5, hbs5] using hv
    have h7 : a4 = b4 := by
      have hv := congrFun hf 7
      have has7 : f_star as 7 = 0 := hf_star_supp as 7 (by decide)
      have hbs7 : f_star bs 7 = 0 := hf_star_supp bs 7 (by decide)
      simpa [g2, g3, g4, has7, hbs7] using hv
    subst h4; subst h5; subst h7
    have h6 : f_star as 6 = f_star bs 6 := by
      have hv := congrFun hf 6
      simp only [Pi.add_apply, g2, g3, g4] at hv
      exact add_left_cancel hv
    have hs : as = bs := hf_star_6_inj h6
    subst hs; rfl
  have hcard_G : Fintype.card G = D ^ 2 := by
    rw [Fintype.card_congr eG, Fintype.card_fin]
  have hL_ge : D ^ 8 ≤ Nat.card ↥L := by
    have hle := Nat.card_le_card_of_injective Φ hΦ_inj
    have hc4 : Nat.card (G × G × G × Fin (D ^ 2)) = D ^ 8 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
          hcard_G, Fintype.card_fin]
      ring
    omega
  -- 8. Upper bound `|L| ≤ D^8` (and equality!) via rank-1 projector `P := |L|⁻¹ • ∑ p : L, S p`:
  have hL_pos : 0 < Nat.card ↥L := Nat.card_pos
  have hL_neC : (Nat.card ↥L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  let P : Matrix (Fin 8 → Fin D) (Fin 8 → Fin D) ℂ := ((Nat.card ↥L : ℂ))⁻¹ • ∑ p : ↥L, S p
  have hP_herm : P.IsHermitian := by
    change Pᴴ = P
    dsimp only [P]
    rw [Matrix.conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_natCast,
        Matrix.conjTranspose_sum]
    congr 1
    simp_rw [hS_adj]
    exact Equiv.sum_comp (Equiv.neg ↥L) S
  have hP_sq : P * P = P := by
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
    have hsum_sq : (∑ p : ↥L, S p * ∑ q : ↥L, S q) = (Nat.card ↥L : ℂ) • ∑ p : ↥L, S p := by
      trans ∑ p : ↥L, ∑ q : ↥L, S (p + q)
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun q _ => hS_mul p q
      · have hshift : ∀ p : ↥L, (∑ q : ↥L, S (p + q)) = ∑ r : ↥L, S r := fun p =>
          Equiv.sum_comp (Equiv.addLeft p) S
        simp_rw [hshift, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
          Nat.card_eq_fintype_card]
    rw [hsum_sq, smul_smul]
    congr 1; field_simp [hL_neC]
  have hP_fix : P *ᵥ Ψ = Ψ := by
    dsimp only [P, S]
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp_rw [hα_fix]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        Nat.card_eq_fintype_card, inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := ↥L)).ne'), one_smul]
  have hP_tr : Matrix.trace P = (D : ℂ) ^ 8 / (Nat.card ↥L : ℂ) := by
    dsimp only [P]
    rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    simp_rw [hS_tr]
    rw [Finset.sum_ite_eq' Finset.univ (0 : ↥L) (fun _ => (D : ℂ) ^ 8)]
    simp only [Finset.mem_univ, ↓reduceIte, div_eq_inv_mul]
  -- Since `P` is a Hermitian projector fixing unit vector `Ψ`, `Tr(P) ≥ 1`, so `|L| ≤ D^8`!
  have hP_tr_ge1 : (1 : ℝ) ≤ (Matrix.trace P).re := by
    let Q := P - Quantum.pureDensity Ψ
    have hPρ : P * Quantum.pureDensity Ψ = Quantum.pureDensity Ψ := by
      ext r c
      have hr := congrFun hP_fix r
      simp only [Matrix.mul_apply, Quantum.pureDensity, Matrix.of_apply, Matrix.mulVec, dotProduct] at hr ⊢
      calc ∑ k, P r k * (Ψ k * star (Ψ c))
          = (∑ k, P r k * Ψ k) * star (Ψ c) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = Ψ r * star (Ψ c) := by rw [hr]
    have hρh : (Quantum.pureDensity Ψ)ᴴ = Quantum.pureDensity Ψ :=
      (Quantum.pureDensity_isDensityMatrix hΨ.unit).1.isHermitian.eq
    have hρP : Quantum.pureDensity Ψ * P = Quantum.pureDensity Ψ := by
      have h1 := congrArg Matrix.conjTranspose hPρ
      rwa [Matrix.conjTranspose_mul, hP_herm.eq, hρh] at h1
    have hρsq : Quantum.pureDensity Ψ * Quantum.pureDensity Ψ = Quantum.pureDensity Ψ := by
      ext r c
      simp only [Matrix.mul_apply, Quantum.pureDensity, Matrix.of_apply]
      calc ∑ k, Ψ r * star (Ψ k) * (Ψ k * star (Ψ c))
          = Ψ r * (∑ k, star (Ψ k) * Ψ k) * star (Ψ c) := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = Ψ r * star (Ψ c) := by rw [hΨ.unit, mul_one]
    have hQ_eq : Qᴴ * Q = Q := by
      dsimp only [Q]
      rw [Matrix.conjTranspose_sub, hP_herm.eq, hρh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          hP_sq, hPρ, hρP, hρsq]
      abel
    have hQ_nn : (0 : ℝ) ≤ (Matrix.trace Q).re := by
      have h := Quantum.hsNormSq_nonneg Q
      unfold Quantum.hsNormSq Quantum.hsInner at h
      rwa [hQ_eq] at h
    have hQ_tr : Matrix.trace Q = Matrix.trace P - 1 := by
      dsimp only [Q]; rw [Matrix.trace_sub, (Quantum.pureDensity_isDensityMatrix hΨ.unit).2]
    rw [hQ_tr, Complex.sub_re, Complex.one_re] at hQ_nn
    linarith
  have hL_le : Nat.card ↥L ≤ D ^ 8 := by
    rw [hP_tr] at hP_tr_ge1
    have hre : ((D : ℂ) ^ 8 / (Nat.card ↥L : ℂ)).re = (D : ℝ) ^ 8 / (Nat.card ↥L : ℝ) := by
      have hcast : ((D : ℂ) ^ 8 / (Nat.card ↥L : ℂ)) = (((D : ℝ) ^ 8 / (Nat.card ↥L : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre] at hP_tr_ge1
    have hL_posR : (0 : ℝ) < (Nat.card ↥L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hleR : (Nat.card ↥L : ℝ) ≤ (D : ℝ) ^ 8 := by
      have h := (one_le_div hL_posR).mp hP_tr_ge1; exact h
    exact_mod_cast hleR
  have hL_card : Nat.card ↥L = D ^ 8 := le_antisymm hL_le hL_ge
  have hP_tr1 : Matrix.trace P = 1 := by
    rw [hP_tr, hL_card, Nat.cast_pow, div_self (pow_ne_zero 8 hD_ne)]
  have hP_eq : P = Quantum.pureDensity Ψ := eq_pureDensity_of_proj_fix hΨ.unit hP_herm hP_sq hP_tr1 hP_fix
  have hproj : Quantum.pureDensity Ψ = ((D : ℂ) ^ 8)⁻¹ • ∑ p : ↥L, S p := by
    rw [← hP_eq]; dsimp only [P]; rw [hL_card, Nat.cast_pow]
  refine ⟨G, instAG, inferInstance, inferInstance, β, E, L, inferInstance, α,
    hcard_G, hβ_alt, hE0, hE_unit, hE_orth, hE_mul, hE_comm, hL_card, hα_unit, hα_fix, hproj⟩

/-! ### Step 5: Local Symplectic Weyl Form & Step 6: Dimension Dichotomy -/

/-- Coordinate-swap automorphism `(a, b) ↦ (b, a)` on `MultiPhase q`, inverting the standard
symplectic bicharacter. -/
private def swapMultiPhase {J : ℕ} (q : Fin J → ℕ) :
    OperatorRigidity.MultiPhase q ≃+ OperatorRigidity.MultiPhase q where
  toFun f i := ((f i).2, (f i).1)
  invFun f i := ((f i).2, (f i).1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Ordered product of site Weyl generators `(u i)^(p i).1.val * (w i)^(p i).2.val` over `Fin J`. -/
private def genWeylProd {D J : ℕ} {q : Fin J → ℕ}
    (u w : Fin J → Matrix (Fin D) (Fin D) ℂ) (p : OperatorRigidity.MultiPhase q) :
    Matrix (Fin D) (Fin D) ℂ :=
  (List.finRange J).foldr (fun i acc => (u i) ^ (p i).1.val * (w i) ^ (p i).2.val * acc) 1

/-- **Step 5 (`step5_local_weyl_form`, `appK_qss.tex` L268-272)**:
Every 8-party pure state `Ψ` satisfying `CommonEntropicHyp D Ψ` (`D ≥ 2`) is locally unitarily
equivalent to a multi-qudit Weyl stabilizer state on `(ℂ^D)^{⊗ 8}` with uniform prime-power
dimensions `q : Fin J → ℕ` (`∏ i, q i = D`). -/
theorem step5_local_weyl_form {D : ℕ} (hD : 2 ≤ D)
    {Ψ : (Fin 8 → Fin D) → ℂ} (hΨ : CommonEntropicHyp D Ψ) :
    IsLocalUnitaryWeylStabilizerState D Ψ (fun _ _ => True) := by
  classical
  have hD0 : 0 < D := by omega
  rcases step4_global_stabilizer_group hD hΨ with
    ⟨G, instAG, instFG, instDG, β, E, L, instFL, α, hcard_G, hβ_alt, hE0, hE_unit, hE_orth,
     hE_mul, hE_comm, hL_card, hα_unit, hα_fix, hproj⟩
  let _ : AddCommGroup G := instAG
  let _ : Fintype G := instFG
  let _ : DecidableEq G := instDG
  let _ : Fintype ↥L := instFL
  have hUL : ∀ {X : Matrix (Fin D) (Fin D) ℂ}, X ∈ Matrix.unitaryGroup (Fin D) ℂ → Xᴴ * X = 1 :=
    fun h => by have := Matrix.mem_unitaryGroup_iff'.mp h; rwa [Matrix.star_eq_conjTranspose] at this
  -- 1. Apply Lemma 10.7 once to `(G, β)` to get `(J, q, ζ, e)`:
  rcases OperatorRigidity.lemma10_7_general_symplectic_basis hβ_alt with
    ⟨J, q, ζ, e, hq_pp, hq_ge2, hζ_prim, hcard_prod, hβ_form⟩
  have hq_nz : ∀ i : Fin J, NeZero (q i) := fun i => ⟨(hq_pp i).ne_zero⟩
  let _ : ∀ i : Fin J, NeZero (q i) := hq_nz
  have hprod : ∏ i : Fin J, q i = D := OperatorRigidity.symplectic_prod_eq_dim hcard_G hcard_prod
  -- 2. At each site `v : Fin 8`, orient `e_v : MultiPhase q ≃+ G` so `E v (e_v x)` has standard bicharacter `+β_std`:
  let e_v : Fin 8 → OperatorRigidity.MultiPhase q ≃+ G := fun v =>
    if v ∈ ({0, 4, 5, 6} : Finset (Fin 8)) then e else (swapMultiPhase q).trans e
  have hEv_comm : ∀ (v : Fin 8) (x y : OperatorRigidity.MultiPhase q),
      E v (e_v v x) * E v (e_v v y) =
        (∏ i : Fin J, (ζ i) ^ (((x i).1 * (y i).2 - (x i).2 * (y i).1 : ZMod (q i)).val)) •
          (E v (e_v v y) * E v (e_v v x)) := by
    intro v x y
    by_cases hv : v ∈ ({0, 4, 5, 6} : Finset (Fin 8))
    · have h1 := hE_comm v (e x) (e y)
      simp only [e_v, hv, ↓reduceIte] at h1 ⊢
      rw [h1, hβ_form x y]
    · have h1 := hE_comm v (e (swapMultiPhase q x)) (e (swapMultiPhase q y))
      simp only [e_v, hv, ↓reduceIte, AddEquiv.trans_apply] at h1 ⊢
      rw [h1, hβ_form (swapMultiPhase q x) (swapMultiPhase q y)]
      congr 1
      have hneg_pow : ∀ (i : Fin J) (a : ZMod (q i)), ((ζ i) ^ (-a).val)⁻¹ = (ζ i) ^ a.val := fun i a => by
        have hmod : ((-a) + a).val = ((-a).val + a.val) % (q i) := ZMod.val_add (-a) a
        rw [neg_add_cancel, ZMod.val_zero] at hmod
        have hdiv : (q i) ∣ (-a).val + a.val := Nat.dvd_of_mod_eq_zero hmod.symm
        have hmul1 : (ζ i) ^ (-a).val * (ζ i) ^ a.val = 1 := by
          rw [← pow_add]; exact ((hζ_prim i).pow_eq_one_iff_dvd _).mpr hdiv
        have hinv := congrArg Inv.inv (eq_inv_of_mul_eq_one_left hmul1)
        simpa [inv_inv] using hinv
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsub : (swapMultiPhase q x i).1 * (swapMultiPhase q y i).2 -
          (swapMultiPhase q x i).2 * (swapMultiPhase q y i).1 =
          -(((x i).1 * (y i).2 - (x i).2 * (y i).1 : ZMod (q i))) := by
        simp [swapMultiPhase]
      rw [hsub, hneg_pow i]
  -- 3. At each site `v : Fin 8`, rescale generators and apply `step5_weyl_local_unitary`:
  have hsite_weyl : ∀ v : Fin 8, ∃ (T : Matrix (Fin D) (OperatorRigidity.MultiIdx q) ℂ)
      (γ : OperatorRigidity.MultiPhase q → ℂ),
      Tᴴ * T = 1 ∧ T * Tᴴ = 1 ∧
      (∀ p, star (γ p) * γ p = 1) ∧
      (∀ p, E v (e_v v p) = γ p • (T * OperatorRigidity.multiWeyl q ζ p * Tᴴ)) := by
    intro v
    have hpow_scal : ∀ (g : G) (n : ℕ), ∃ c : ℂ, star c * c = 1 ∧ (E v g) ^ n = c • E v (n • g) := by
      intro g n
      induction n with
      | zero => exact ⟨1, by simp, by simp [hE0 v]⟩
      | succ n ih =>
        rcases ih with ⟨c1, hc1, h1⟩
        rcases hE_mul v (n • g) g with ⟨c2, hc2, h2⟩
        refine ⟨c1 * c2, ?_, ?_⟩
        · calc star (c1 * c2) * (c1 * c2) = (star c1 * c1) * (star c2 * c2) := by rw [star_mul]; ring
            _ = 1 := by rw [hc1, hc2, mul_one]
        · rw [pow_succ, h1, Matrix.smul_mul, h2, smul_smul, succ_nsmul]
    have hres_u : ∀ i : Fin J, ∃ α : ℂ, star α * α = 1 ∧
        (α • E v (e_v v (Pi.single i (1, 0)))) ∈ Matrix.unitaryGroup (Fin D) ℂ ∧
        (α • E v (e_v v (Pi.single i (1, 0)))) ^ (q i) = 1 := by
      intro i
      rcases hpow_scal (e_v v (Pi.single i (1, 0))) (q i) with ⟨c, _, hc⟩
      have hq0 : (q i) • (Pi.single (M := fun k => ZMod (q k) × ZMod (q k)) i (1, 0)) = 0 := by
        funext k; by_cases hk : k = i
        · subst hk; simp [Prod.smul_mk]
        · simp [Pi.single_eq_of_ne hk]
      rw [← map_nsmul, hq0, map_zero, hE0 v] at hc
      exact OperatorRigidity.rescale_unitary_scalar_pow hD0 (by have := hq_ge2 i; omega) (hE_unit v _) hc
    have hres_w : ∀ i : Fin J, ∃ α : ℂ, star α * α = 1 ∧
        (α • E v (e_v v (Pi.single i (0, 1)))) ∈ Matrix.unitaryGroup (Fin D) ℂ ∧
        (α • E v (e_v v (Pi.single i (0, 1)))) ^ (q i) = 1 := by
      intro i
      rcases hpow_scal (e_v v (Pi.single i (0, 1))) (q i) with ⟨c, _, hc⟩
      have hq0 : (q i) • (Pi.single (M := fun k => ZMod (q k) × ZMod (q k)) i (0, 1)) = 0 := by
        funext k; by_cases hk : k = i
        · subst hk; simp [Prod.smul_mk]
        · simp [Pi.single_eq_of_ne hk]
      rw [← map_nsmul, hq0, map_zero, hE0 v] at hc
      exact OperatorRigidity.rescale_unitary_scalar_pow hD0 (by have := hq_ge2 i; omega) (hE_unit v _) hc
    let αu : Fin J → ℂ := fun i => Classical.choose (hres_u i)
    let αw : Fin J → ℂ := fun i => Classical.choose (hres_w i)
    let u : Fin J → Matrix (Fin D) (Fin D) ℂ := fun i => αu i • E v (e_v v (Pi.single i (1, 0)))
    let w : Fin J → Matrix (Fin D) (Fin D) ℂ := fun i => αw i • E v (e_v v (Pi.single i (0, 1)))
    have hu_unit : ∀ i, u i ∈ Matrix.unitaryGroup (Fin D) ℂ := fun i => (Classical.choose_spec (hres_u i)).2.1
    have hw_unit : ∀ i, w i ∈ Matrix.unitaryGroup (Fin D) ℂ := fun i => (Classical.choose_spec (hres_w i)).2.1
    have hu_pow : ∀ i, (u i) ^ (q i) = 1 := fun i => (Classical.choose_spec (hres_u i)).2.2
    have hw_pow : ∀ i, (w i) ^ (q i) = 1 := fun i => (Classical.choose_spec (hres_w i)).2.2
    have huw : ∀ i, u i * w i = (ζ i) • (w i * u i) := fun i => by
      dsimp only [u, w]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEv_comm v, smul_smul]
      have hprod_i : (∏ k : Fin J, (ζ k) ^ (((Pi.single (M := fun j => ZMod (q j) × ZMod (q j)) i (1, 0) k).1 *
          (Pi.single (M := fun j => ZMod (q j) × ZMod (q j)) i (0, 1) k).2 -
          (Pi.single (M := fun j => ZMod (q j) × ZMod (q j)) i (1, 0) k).2 *
          (Pi.single (M := fun j => ZMod (q j) × ZMod (q j)) i (0, 1) k).1 : ZMod (q k)).val)) = ζ i := by
        rw [Finset.prod_eq_single i]
        · have hval1 : (1 : ZMod (q i)).val = 1 := @ZMod.val_one'' (q i) (by have := hq_ge2 i; omega)
          simp [hval1]
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hprod_i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1; ring
    have hu_comm : ∀ i j, u i * u j = u j * u i := fun i j => by
      dsimp only [u]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEv_comm v, smul_smul]
      have hprod1 : (∏ k : Fin J, (ζ k) ^ (((Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (1, 0) k).1 *
          (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) j (1, 0) k).2 -
          (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (1, 0) k).2 *
          (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) j (1, 0) k).1 : ZMod (q k)).val)) = 1 :=
        Finset.prod_eq_one fun k _ => by
          by_cases hki : k = i
          · subst k
            by_cases hji : i = j
            · subst j; simp
            · simp [Pi.single_eq_of_ne hji]
          · simp [Pi.single_eq_of_ne hki]
      rw [hprod1, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (αu i)]
    have hw_comm : ∀ i j, w i * w j = w j * w i := fun i j => by
      dsimp only [w]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEv_comm v, smul_smul]
      have hprod1 : (∏ k : Fin J, (ζ k) ^ (((Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (0, 1) k).1 *
          (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) j (0, 1) k).2 -
          (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (0, 1) k).2 *
          (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) j (0, 1) k).1 : ZMod (q k)).val)) = 1 :=
        Finset.prod_eq_one fun k _ => by
          by_cases hki : k = i
          · subst k
            by_cases hji : i = j
            · subst j; simp
            · simp [Pi.single_eq_of_ne hji]
          · simp [Pi.single_eq_of_ne hki]
      rw [hprod1, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (αw i)]
    have huw_off : ∀ i j, i ≠ j → u i * w j = w j * u i := fun i j hij => by
      dsimp only [u, w]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEv_comm v, smul_smul]
      have hprod1 : (∏ k : Fin J, (ζ k) ^ (((Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (1, 0) k).1 *
          (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) j (0, 1) k).2 -
          (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (1, 0) k).2 *
          (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) j (0, 1) k).1 : ZMod (q k)).val)) = 1 :=
        Finset.prod_eq_one fun k _ => by
          by_cases hki : k = i
          · subst hki; simp [Pi.single_eq_of_ne hij]
          · simp [Pi.single_eq_of_ne hki]
      rw [hprod1, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (αu i)]
    rcases OperatorRigidity.step5_weyl_local_unitary hD0 q hq_ge2 hprod ζ hζ_prim u w
        hu_unit hw_unit hu_pow hw_pow huw hu_comm hw_comm huw_off with ⟨T, hTL, hTR, hTu, hTw⟩
    -- Prove for every `p : MultiPhase q`, `genWeylProd u w p` equals BOTH `T * multiWeyl q ζ p * Tᴴ`
    -- (up to unit scalar) AND `E v (e_v v p)` (up to unit scalar)!
    have hT_conj : ∀ M, T * (Tᴴ * M * T) * Tᴴ = M := fun M => by
      calc T * (Tᴴ * M * T) * Tᴴ = (T * Tᴴ) * M * (T * Tᴴ) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hTR, Matrix.one_mul, Matrix.mul_one]
    have hconj_pow : ∀ (A : Matrix (OperatorRigidity.MultiIdx q) (OperatorRigidity.MultiIdx q) ℂ) (m : ℕ),
        (T * A * Tᴴ) ^ m = T * (A ^ m) * Tᴴ := fun A m => by
      induction m with
      | zero => simp [hTR]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]
        calc T * A ^ m * Tᴴ * (T * A * Tᴴ)
            = T * A ^ m * (Tᴴ * T) * A * Tᴴ := by simp only [Matrix.mul_assoc]
          _ = T * (A ^ m * A) * Tᴴ := by rw [hTL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hW_pow_single : ∀ (i : Fin J) (a b : ZMod (q i)) (m : ℕ),
        ∃ c : ℂ, star c * c = 1 ∧
          (OperatorRigidity.multiWeyl q ζ (Pi.single i (a, b))) ^ m =
          c • OperatorRigidity.multiWeyl q ζ (m • Pi.single i (a, b)) := by
      intro i a b m
      induction m with
      | zero => exact ⟨1, by simp, by simp [OperatorRigidity.multiWeyl_zero]⟩
      | succ m ih =>
        rcases ih with ⟨c1, hc1, h1⟩
        rw [pow_succ, h1, Matrix.smul_mul, OperatorRigidity.multiWeyl_mul q hζ_prim, smul_smul, succ_nsmul]
        have hζ_u : ∀ k : Fin J, star (ζ k) * ζ k = 1 := fun k => by
          have hn : ‖ζ k‖ = 1 := (hζ_prim k).norm'_eq_one (NeZero.ne (q k))
          have hns : Complex.normSq (ζ k) = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
          rw [Complex.star_def, mul_comm, Complex.mul_conj, hns, Complex.ofReal_one]
        have hcp_u : ∀ (p1 p2 : OperatorRigidity.MultiPhase q),
            star (∏ k : Fin J, ((ζ k) ^ (p1 k).2.val) ^ (-(p2 k).1).val) *
              (∏ k : Fin J, ((ζ k) ^ (p1 k).2.val) ^ (-(p2 k).1).val) = 1 := fun p1 p2 => by
          rw [star_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun k _ => ?_
          rw [star_pow, star_pow, ← mul_pow, ← mul_pow, hζ_u k, one_pow, one_pow]
        refine ⟨_, ?_, rfl⟩
        have hcp1 := hcp_u (m • Pi.single i (a, b)) (Pi.single i (a, b))
        set dd := ∏ k : Fin J, ((ζ k) ^ ((m • Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (a, b)) k).2.val) ^
          (-(Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (a, b) k).1).val
        calc star (c1 * dd) * (c1 * dd) = (star c1 * c1) * (star dd * dd) := by rw [star_mul]; ring
          _ = 1 := by rw [hc1, hcp1, mul_one]
    have hgen_vs_W : ∀ (l : List (Fin J)) (p : OperatorRigidity.MultiPhase q),
        ∃ c : ℂ, star c * c = 1 ∧
          l.foldr (fun i acc => (u i) ^ (p i).1.val * (w i) ^ (p i).2.val * acc) 1 =
          c • (T * OperatorRigidity.multiWeyl q ζ
            (l.foldr (fun i acc => Pi.single i (p i) + acc) 0) * Tᴴ) := by
      intro l p
      induction l with
      | nil => exact ⟨1, by simp, by simp [OperatorRigidity.multiWeyl_zero, hTR]⟩
      | cons i l ih =>
        rcases ih with ⟨cl, hcl, hl⟩
        have hui : u i = T * OperatorRigidity.multiWeyl q ζ (Pi.single i (1, 0)) * Tᴴ := by
          rw [← hTu i, hT_conj]
        have hwi : w i = T * OperatorRigidity.multiWeyl q ζ (Pi.single i (0, 1)) * Tᴴ := by
          rw [← hTw i, hT_conj]
        rcases hW_pow_single i 1 0 (p i).1.val with ⟨c1, hc1, hp1⟩
        rcases hW_pow_single i 0 1 (p i).2.val with ⟨c2, hc2, hp2⟩
        have hsm1 : (p i).1.val • Pi.single (M := fun k => ZMod (q k) × ZMod (q k)) i (1, 0) =
            Pi.single i ((p i).1, 0) := by
          funext k; by_cases hk : k = i
          · subst hk; simp [Prod.smul_mk]
          · simp [Pi.single_eq_of_ne hk]
        have hsm2 : (p i).2.val • Pi.single (M := fun k => ZMod (q k) × ZMod (q k)) i (0, 1) =
            Pi.single i (0, (p i).2) := by
          funext k; by_cases hk : k = i
          · subst hk; simp [Prod.smul_mk]
          · simp [Pi.single_eq_of_ne hk]
        rw [hsm1] at hp1; rw [hsm2] at hp2
        have hpi_add : Pi.single (M := fun k => ZMod (q k) × ZMod (q k)) i ((p i).1, 0) +
            Pi.single i (0, (p i).2) = Pi.single i (p i) := by
          funext k; by_cases hk : k = i
          · subst hk; simp
          · simp [Pi.single_eq_of_ne hk]
        have hζ_u : ∀ k : Fin J, star (ζ k) * ζ k = 1 := fun k => by
          have hn : ‖ζ k‖ = 1 := (hζ_prim k).norm'_eq_one (NeZero.ne (q k))
          have hns : Complex.normSq (ζ k) = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
          rw [Complex.star_def, mul_comm, Complex.mul_conj, hns, Complex.ofReal_one]
        have hcp_u : ∀ (p1 p2 : OperatorRigidity.MultiPhase q),
            star (∏ k : Fin J, ((ζ k) ^ (p1 k).2.val) ^ (-(p2 k).1).val) *
              (∏ k : Fin J, ((ζ k) ^ (p1 k).2.val) ^ (-(p2 k).1).val) = 1 := fun p1 p2 => by
          rw [star_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun k _ => ?_
          rw [star_pow, star_pow, ← mul_pow, ← mul_pow, hζ_u k, one_pow, one_pow]
        simp only [List.foldr_cons]
        rw [hl, hui, hwi, hconj_pow, hconj_pow, hp1, hp2]
        have hmulT : ∀ A B, (T * A * Tᴴ) * (T * B * Tᴴ) = T * (A * B) * Tᴴ := fun A B => by
          calc T * A * Tᴴ * (T * B * Tᴴ) = T * A * (Tᴴ * T) * B * Tᴴ := by simp only [Matrix.mul_assoc]
            _ = T * (A * B) * Tᴴ := by rw [hTL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hmulT,
          OperatorRigidity.multiWeyl_mul q hζ_prim, hpi_add]
        refine ⟨_, ?_, rfl⟩
        have hcp1 := hcp_u (Pi.single i ((p i).1, 0)) (Pi.single i (0, (p i).2))
        have hcp2 := hcp_u (Pi.single i (p i))
          (l.foldr (fun j acc => Pi.single j (p j) + acc) (0 : OperatorRigidity.MultiPhase q))
        set d1 := ∏ k : Fin J, ((ζ k) ^ (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i ((p i).1, 0) k).2.val) ^
          (-(Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (0, (p i).2) k).1).val
        set d2 := ∏ k : Fin J, ((ζ k) ^ (Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (p i) k).2.val) ^
          (-(l.foldr (fun j acc => Pi.single j (p j) + acc) (0 : OperatorRigidity.MultiPhase q) k).1).val
        calc star (cl * (c2 * (c1 * d1) * d2)) * (cl * (c2 * (c1 * d1) * d2))
            = (star c1 * c1) * (star c2 * c2) * (star cl * cl) * (star d1 * d1) * (star d2 * d2) := by
              simp only [star_mul]; ring
          _ = 1 := by rw [hc1, hc2, hcl, hcp1, hcp2]; norm_num
    have hgen_vs_E : ∀ (l : List (Fin J)) (p : OperatorRigidity.MultiPhase q),
        ∃ c : ℂ, star c * c = 1 ∧
          l.foldr (fun i acc => (u i) ^ (p i).1.val * (w i) ^ (p i).2.val * acc) 1 =
          c • E v (e_v v (l.foldr (fun i acc => Pi.single i (p i) + acc) 0)) := by
      intro l p
      induction l with
      | nil => exact ⟨1, by simp, by simp [hE0 v]⟩
      | cons i l ih =>
        rcases ih with ⟨cl, hcl, hl⟩
        have hαu_u : star (αu i) * αu i = 1 := (Classical.choose_spec (hres_u i)).1
        have hαw_u : star (αw i) * αw i = 1 := (Classical.choose_spec (hres_w i)).1
        rcases hpow_scal (e_v v (Pi.single i (1, 0))) (p i).1.val with ⟨c1, hc1, hp1⟩
        rcases hpow_scal (e_v v (Pi.single i (0, 1))) (p i).2.val with ⟨c2, hc2, hp2⟩
        have hsm1 : (p i).1.val • Pi.single (M := fun k => ZMod (q k) × ZMod (q k)) i (1, 0) =
            Pi.single i ((p i).1, 0) := by
          funext k; by_cases hk : k = i
          · subst hk; simp [Prod.smul_mk]
          · simp [Pi.single_eq_of_ne hk]
        have hsm2 : (p i).2.val • Pi.single (M := fun k => ZMod (q k) × ZMod (q k)) i (0, 1) =
            Pi.single i (0, (p i).2) := by
          funext k; by_cases hk : k = i
          · subst hk; simp [Prod.smul_mk]
          · simp [Pi.single_eq_of_ne hk]
        rw [← map_nsmul, hsm1] at hp1; rw [← map_nsmul, hsm2] at hp2
        have hpi_add : Pi.single (M := fun k => ZMod (q k) × ZMod (q k)) i ((p i).1, 0) +
            Pi.single i (0, (p i).2) = Pi.single i (p i) := by
          funext k; by_cases hk : k = i
          · subst hk; simp
          · simp [Pi.single_eq_of_ne hk]
        rcases hE_mul v (e_v v (Pi.single i ((p i).1, 0))) (e_v v (Pi.single i (0, (p i).2))) with ⟨d1, hd1, hm1⟩
        rw [← map_add, hpi_add] at hm1
        rcases hE_mul v (e_v v (Pi.single i (p i)))
            (e_v v (l.foldr (fun i acc => Pi.single i (p i) + acc) 0)) with ⟨d2, hd2, hm2⟩
        rw [← map_add] at hm2
        simp only [List.foldr_cons]
        rw [hl]
        dsimp only [u, w]
        rw [smul_pow, smul_pow, hp1, hp2]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hm1, hm2]
        refine ⟨_, ?_, rfl⟩
        have hpow_u : ∀ {z : ℂ} (m : ℕ), star z * z = 1 → star (z ^ m) * z ^ m = 1 := fun {z} m hz => by
          rw [star_pow, ← mul_pow, hz, one_pow]
        have hpu1 := hpow_u (p i).1.val hαu_u
        have hpu2 := hpow_u (p i).2.val hαw_u
        calc star (cl * (αw i ^ (p i).2.val * c2 * (αu i ^ (p i).1.val * c1 * d1) * d2)) *
              (cl * (αw i ^ (p i).2.val * c2 * (αu i ^ (p i).1.val * c1 * d1) * d2))
            = (star (αu i ^ (p i).1.val) * αu i ^ (p i).1.val) * (star c1 * c1) *
              (star (αw i ^ (p i).2.val) * αw i ^ (p i).2.val) * (star c2 * c2) *
              (star cl * cl) * (star d1 * d1) * (star d2 * d2) := by simp only [star_mul]; ring
          _ = 1 := by rw [hpu1, hc1, hpu2, hc2, hcl, hd1, hd2]; norm_num
    have hfold_finRange : ∀ p : OperatorRigidity.MultiPhase q,
        (List.finRange J).foldr (fun i acc => Pi.single i (p i) + acc) 0 = p := by
      intro p
      have haux : ∀ (l : List (Fin J)), l.Nodup → ∀ k : Fin J,
          (l.foldr (fun i acc => Pi.single (M := fun t => ZMod (q t) × ZMod (q t)) i (p i) + acc) 0) k =
          if k ∈ l then p k else 0 := by
        intro l hl k
        induction l with
        | nil => simp
        | cons j l ih =>
          rw [List.nodup_cons] at hl
          simp only [List.foldr_cons, Pi.add_apply, ih hl.2, List.mem_cons]
          by_cases hkj : k = j
          · subst hkj; simp [hl.1]
          · simp [hkj]
      funext k
      rw [haux (List.finRange J) (List.nodup_finRange J) k]
      simp [List.mem_finRange]
    have hE_to_W : ∀ p : OperatorRigidity.MultiPhase q, ∃ γp : ℂ, star γp * γp = 1 ∧
        E v (e_v v p) = γp • (T * OperatorRigidity.multiWeyl q ζ p * Tᴴ) := by
      intro p
      rcases hgen_vs_W (List.finRange J) p with ⟨cW, hcW, hW⟩
      rcases hgen_vs_E (List.finRange J) p with ⟨cE, hcE, hE⟩
      rw [hfold_finRange p] at hW hE
      refine ⟨star cE * cW, ?_, ?_⟩
      · calc star (star cE * cW) * (star cE * cW) = (star cE * cE) * (star cW * cW) := by
              rw [star_mul, star_star]; ring
          _ = 1 := by rw [hcE, hcW, mul_one]
      · calc E v (e_v v p) = (star cE * cE) • E v (e_v v p) := by rw [hcE, one_smul]
          _ = star cE • (cE • E v (e_v v p)) := (smul_smul _ _ _).symm
          _ = star cE • (cW • (T * OperatorRigidity.multiWeyl q ζ p * Tᴴ)) := by rw [← hE, hW]
          _ = (star cE * cW) • (T * OperatorRigidity.multiWeyl q ζ p * Tᴴ) := smul_smul _ _ _
    let γ : OperatorRigidity.MultiPhase q → ℂ := fun p => Classical.choose (hE_to_W p)
    exact ⟨T, γ, hTL, hTR, fun p => (Classical.choose_spec (hE_to_W p)).1,
      fun p => (Classical.choose_spec (hE_to_W p)).2⟩
  -- 4. Assemble the global Weyl stabilizer witness across all 8 sites:
  let T : Fin 8 → Matrix (Fin D) (OperatorRigidity.MultiIdx q) ℂ :=
    fun v => Classical.choose (hsite_weyl v)
  let γ : Fin 8 → OperatorRigidity.MultiPhase q → ℂ :=
    fun v => Classical.choose (Classical.choose_spec (hsite_weyl v))
  have hT_unit : ∀ v : Fin 8, (T v)ᴴ * T v = 1 ∧ T v * (T v)ᴴ = 1 := fun v =>
    ⟨(Classical.choose_spec (Classical.choose_spec (hsite_weyl v))).1,
     (Classical.choose_spec (Classical.choose_spec (hsite_weyl v))).2.1⟩
  have hγ_unit : ∀ (v : Fin 8) (p : OperatorRigidity.MultiPhase q), star (γ v p) * γ v p = 1 :=
    fun v => (Classical.choose_spec (Classical.choose_spec (hsite_weyl v))).2.2.1
  have hE_eq_W : ∀ (v : Fin 8) (p : OperatorRigidity.MultiPhase q),
      E v (e_v v p) = γ v p • (T v * OperatorRigidity.multiWeyl q ζ p * (T v)ᴴ) :=
    fun v => (Classical.choose_spec (Classical.choose_spec (hsite_weyl v))).2.2.2
  let e8 : (Fin 8 → OperatorRigidity.MultiPhase q) ≃+ (Fin 8 → G) :=
    AddEquiv.piCongrRight e_v
  let L' : AddSubgroup (Fin 8 → OperatorRigidity.MultiPhase q) := L.comap e8.toAddMonoidHom
  let eL : ↥L' ≃ ↥L :=
    { toFun := fun p => ⟨e8 p.1, p.2⟩
      invFun := fun p => ⟨e8.symm p.1, by change e8 (e8.symm p.1) ∈ L; simp [p.2]⟩
      left_inv := fun p => Subtype.ext (e8.symm_apply_apply p.1)
      right_inv := fun p => Subtype.ext (e8.apply_symm_apply p.1) }
  have hL'_card : Nat.card ↥L' = D ^ 8 := (Nat.card_congr eL).trans hL_card
  let α' : ↥L' → ℂ := fun p => α (eL p) * ∏ v : Fin 8, γ v (p.1 v)
  have hα'_unit : ∀ p : ↥L', star (α' p) * α' p = 1 := fun p => by
    have hpu : star (∏ v : Fin 8, γ v (p.1 v)) * (∏ v : Fin 8, γ v (p.1 v)) = 1 := by
      rw [star_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun v _ => hγ_unit v (p.1 v)
    dsimp only [α']
    calc star (α (eL p) * ∏ v : Fin 8, γ v (p.1 v)) * (α (eL p) * ∏ v : Fin 8, γ v (p.1 v))
        = (star (α (eL p)) * α (eL p)) * (star (∏ v : Fin 8, γ v (p.1 v)) * ∏ v : Fin 8, γ v (p.1 v)) := by
          rw [star_mul]; ring
      _ = 1 := by rw [hα_unit (eL p), hpu, mul_one]
  have hOp_eq : ∀ p : ↥L',
      α' p • globalLocalOp (fun v => T v * OperatorRigidity.multiWeyl q ζ (p.1 v) * (T v)ᴴ) =
      α (eL p) • globalLocalOp (fun v => E v ((eL p).1 v)) := fun p => by
    have hfn : (fun v : Fin 8 => E v ((eL p).1 v)) =
        fun v => γ v (p.1 v) • (T v * OperatorRigidity.multiWeyl q ζ (p.1 v) * (T v)ᴴ) :=
      funext fun v => hE_eq_W v (p.1 v)
    rw [hfn, globalLocalOp_smul, smul_smul]
  refine ⟨J, q, hq_nz, ζ, T, L', inferInstance, α', hq_pp, hq_ge2, hprod, trivial, hζ_prim,
    hT_unit, hL'_card, hα'_unit, ?_, ?_⟩
  · intro p; rw [hOp_eq p]; exact hα_fix (eL p)
  · rw [hproj]; congr 1
    rw [← Equiv.sum_comp eL (fun p : ↥L => α p • globalLocalOp (fun v => E v (p.1 v)))]
    exact Finset.sum_congr rfl fun p _ => (hOp_eq p).symm

/-- **Step 6 (`step6_dimension_dichotomy`, `appK_qss.tex` L273-279)**:
Combining Step 5 with `weylStab_proj_card_of_entropy` and `Layer3.step6_ag32_closure` /
`Layer3.step6_r8_closure` forces `D = 2^k` (`1 ≤ k`, with all `q i = 2`) for `AG(3,2)` and
`Odd D` (with all `q i` odd) for `R_8`. -/
theorem step6_dimension_dichotomy {isF : Bool} {D : ℕ} (hD : 2 ≤ D)
    {Ψ : (Fin 8 → Fin D) → ℂ} (hΨ : HasMatroidEntropies isF D Ψ) :
    (if isF then ∃ k : ℕ, 1 ≤ k ∧ D = 2 ^ k else Odd D) ∧
    IsLocalUnitaryWeylStabilizerState D Ψ
      (fun _ q => if isF then ∀ i, q i = 2 else ∀ i, Odd (q i)) := by
  classical
  have hcomm := commonEntropicHyp_of_hasMatroidEntropies hΨ
  rcases step5_local_weyl_form hD hcomm with
    ⟨J, q, hq_nz, ζ, T, L, instFL, α, hq_pp, hq_ge2, hprod, _, hζ_prim,
     hT_unit, hL_card, hα_unit, hα_fix, hproj⟩
  let _ : ∀ i : Fin J, NeZero (q i) := hq_nz
  let _ : Fintype ↥L := instFL
  have hproj_card := weylStab_proj_card_of_entropy hD hΨ hprod hζ_prim hT_unit hL_card hα_fix hproj
  -- Transfer `L ≤ (Fin 8 → MultiPhase q)` to `L' ≤ MultiPhase q × (Fin 7 → MultiPhase q)`:
  let V := OperatorRigidity.MultiPhase q
  let eSplit : (Fin 8 → V) ≃+ (V × (Fin 7 → V)) :=
    { toFun := fun f => (f 0, fun p => f p.succ)
      invFun := fun p v => Fin.cases p.1 p.2 v
      left_inv := fun f => by funext v; refine Fin.cases rfl (fun _ => rfl) v
      right_inv := fun ⟨a, g⟩ => Prod.ext rfl (funext fun _ => rfl)
      map_add' := fun _ _ => rfl }
  let L' : AddSubgroup (V × (Fin 7 → V)) := L.map eSplit.toAddMonoidHom
  have hV_card : Nat.card V = D ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    have hfac : ∀ i : Fin J, Fintype.card (ZMod (q i) × ZMod (q i)) = (q i) ^ 2 := fun i => by
      rw [Fintype.card_prod, ZMod.card, sq]
    simp_rw [hfac, Finset.prod_pow, hprod]
  have hfst_card : Nat.card ↥(L'.map (AddMonoidHom.fst V (Fin 7 → V))) = D ^ 2 := by
    let e0 : ↥(L.map (projSet8 {0})) ≃ ↥(L'.map (AddMonoidHom.fst V (Fin 7 → V))) :=
      { toFun := fun x => ⟨x.1 0, by
            rcases x.2 with ⟨g, hg, hfg⟩
            refine ⟨eSplit g, ⟨g, hg, rfl⟩, ?_⟩
            have h0 := congrFun hfg 0
            simpa [projSet8, eSplit] using h0⟩
        invFun := fun y => ⟨fun v => if v = 0 then y.1 else 0, by
            rcases y.2 with ⟨p, ⟨g, hg, hgp⟩, hpa⟩
            refine ⟨g, hg, funext fun v => ?_⟩
            by_cases hv : v = 0
            · subst hv
              simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mem_singleton, ↓reduceIte]
              have h1 := congrArg Prod.fst hgp
              simpa [eSplit] using h1.trans hpa
            · simp [projSet8, hv]⟩
        left_inv := fun x => by
          rcases x with ⟨f, g, hg, hfg⟩
          apply Subtype.ext; funext v
          by_cases hv : v = 0
          · subst hv; simp
          · have h1 := congrFun hfg v
            simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mem_singleton, hv, ↓reduceIte] at h1
            simp [hv, ← h1]
        right_inv := fun y => Subtype.ext rfl }
    rw [← Nat.card_congr e0, hproj_card {0}]
    have hr0 : matroidRank8 isF {0} = 1 := by cases isF <;> rfl
    rw [hr0, pow_one]
  have hprRT_card : ∀ S : Finset (Fin 7),
      Nat.card ↥(L'.map (M1Lean.prRT S)) =
        Nat.card ↥(L'.map (AddMonoidHom.fst V (Fin 7 → V))) *
          (Nat.card V) ^ (matroidRank8 isF (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)) - 1) := by
    intro S
    let Y : Finset (Fin 8) := insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)
    let eS : ↥(L.map (projSet8 Y)) ≃ ↥(L'.map (M1Lean.prRT S)) :=
      { toFun := fun x =>
          ⟨(x.1 0, fun p => x.1 p.1.succ), by
            rcases x.2 with ⟨g, hg, hfg⟩
            refine ⟨eSplit g, ⟨g, hg, rfl⟩, ?_⟩
            apply Prod.ext
            · have h0 := congrFun hfg 0
              have h0Y : (0 : Fin 8) ∈ Y := Finset.mem_insert_self 0 _
              simpa [projSet8, h0Y, eSplit, M1Lean.prRT] using h0
            · funext ⟨p, hp⟩
              have hpY : p.succ ∈ Y := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
              have hp_eq := congrFun hfg p.succ
              simpa [projSet8, hpY, eSplit, M1Lean.prRT] using hp_eq⟩
        invFun := fun y =>
          ⟨fun v => if hv : v = 0 then y.1.1
            else if hS : (v.pred hv) ∈ S then y.1.2 ⟨v.pred hv, hS⟩ else 0, by
            rcases y.2 with ⟨p, ⟨g, hg, hgp⟩, hpa⟩
            refine ⟨g, hg, funext fun v => ?_⟩
            by_cases hv : v = 0
            · subst hv
              have h0Y : (0 : Fin 8) ∈ Y := Finset.mem_insert_self 0 _
              simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h0Y, ↓reduceIte, ↓reduceDIte]
              have h1 := congrArg Prod.fst hpa
              have h2 := congrArg Prod.fst hgp
              simpa [M1Lean.prRT, eSplit] using h2.trans h1
            · have hv_eq : (v.pred hv).succ = v := Fin.succ_pred v hv
              by_cases hS : v.pred hv ∈ S
              · have hvY : v ∈ Y := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v.pred hv, hS, hv_eq⟩)
                simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hvY, hv, hS, ↓reduceIte, ↓reduceDIte]
                have h1 := congrFun (congrArg Prod.snd hpa) ⟨v.pred hv, hS⟩
                have h2 := congrFun (congrArg Prod.snd hgp) (v.pred hv)
                simpa [M1Lean.prRT, eSplit, hv_eq] using h2.trans h1
              · have hvY : v ∉ Y := by
                  intro hm; rcases Finset.mem_insert.mp hm with rfl | hm'
                  · exact hv rfl
                  · rcases Finset.mem_map.mp hm' with ⟨q, hqS, hqv⟩
                    have hq_eq : q = v.pred hv := Fin.succ_injective _ (hqv.trans hv_eq.symm)
                    exact hS (hq_eq ▸ hqS)
                simp [projSet8, hvY, hv, hS]⟩
        left_inv := fun x => by
          rcases x with ⟨f, g, hg, hfg⟩
          apply Subtype.ext; funext v
          by_cases hv : v = 0
          · subst hv; simp
          · have hv_eq : (v.pred hv).succ = v := Fin.succ_pred v hv
            by_cases hS : v.pred hv ∈ S
            · simp [hv, hS, hv_eq]
            · have hvY : v ∉ Y := by
                intro hm; rcases Finset.mem_insert.mp hm with rfl | hm'
                · exact hv rfl
                · rcases Finset.mem_map.mp hm' with ⟨q, hqS, hqv⟩
                  exact hS ((Fin.succ_injective _ (hqv.trans hv_eq.symm)) ▸ hqS)
              have h1 := congrFun hfg v
              simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hvY, ↓reduceIte] at h1
              simp [hv, hS, ← h1]
        right_inv := fun y => by
          rcases y with ⟨⟨a, u⟩, hy⟩
          apply Subtype.ext; apply Prod.ext
          · simp
          · funext ⟨p, hp⟩
            have hne : p.succ ≠ 0 := Fin.succ_ne_zero p
            simp [hne, hp] }
    rw [← Nat.card_congr eS, hproj_card Y, hfst_card, hV_card]
    have hge1 : 1 ≤ matroidRank8 isF Y := by
      have h0Y : 0 ∈ Y := Finset.mem_insert_self 0 _
      have hc : 1 ≤ Y.card := Finset.card_pos.mpr ⟨0, h0Y⟩
      unfold matroidRank8 Layer3.ag32Rank Layer3.r8Rank
      cases isF <;> split_ifs <;> omega
    rw [← pow_succ', Nat.sub_add_cancel hge1]
  cases isF with
  | true =>
    have h2 : ∀ x : V, (2 : ℕ) • x = 0 := Layer3.step6_ag32_closure L' (by simpa [matroidRank8] using hprRT_card)
    have hq2 : ∀ i : Fin J, q i = 2 :=
      OperatorRigidity.symplectic_all_two_of_two_torsion hq_ge2 (AddEquiv.refl V) h2
    have hD_pow : D = 2 ^ J := by
      rw [← hprod]; simp_rw [hq2]; simp
    have hJ1 : 1 ≤ J := by
      by_contra h0
      have hJ0 : J = 0 := by omega
      rw [hJ0, pow_zero] at hD_pow; omega
    exact ⟨⟨J, hJ1, hD_pow⟩,
      ⟨J, q, hq_nz, ζ, T, L, instFL, α, hq_pp, hq_ge2, hprod, hq2, hζ_prim,
       hT_unit, hL_card, hα_unit, hα_fix, hproj⟩⟩
  | false =>
    have hodd_V : Odd (Fintype.card V) :=
      (Layer3.step6_r8_closure L' (by simpa [matroidRank8] using hprRT_card)).2
    have hV_fc : Fintype.card V = (∏ i : Fin J, q i) ^ 2 := by
      rw [← Nat.card_eq_fintype_card, hV_card, hprod]
    have hq_odd : ∀ i : Fin J, Odd (q i) :=
      OperatorRigidity.symplectic_all_odd_of_odd_card hV_fc hodd_V
    have hD_odd : Odd D := by
      rw [← hprod]
      exact Finset.prod_induction q Odd (fun _ _ ha hb => ha.mul hb) odd_one (fun i _ => hq_odd i)
    exact ⟨hD_odd,
      ⟨J, q, hq_nz, ζ, T, L, instFL, α, hq_pp, hq_ge2, hprod, hq_odd, hζ_prim,
       hT_unit, hL_card, hα_unit, hα_fix, hproj⟩⟩

end ForwardRigidity

/-! ## 3. Converse CSS Pure States (`AG(3,2)` for `D = 2^k` and `R_8` for `Odd D`) -/

section ConverseCSS

private lemma ag32Planes_compl_mem : ∀ P ∈ Layer3.ag32Planes, Pᶜ ∈ Layer3.ag32Planes := by
  decide

private lemma r8Planes_compl_mem : ∀ P ∈ Layer3.r8Planes, Pᶜ ∈ Layer3.r8Planes := by
  decide

private lemma matroidRank8_compl (isF : Bool) (X : Finset (Fin 8)) :
    matroidRank8 isF Xᶜ + X.card = matroidRank8 isF X + 4 := by
  have hcc : Xᶜ.card = 8 - X.card := by
    have := Finset.card_compl X; simpa using this
  have hle8 : X.card ≤ 8 := by
    have := Finset.card_le_univ X; simpa using this
  cases isF with
  | true =>
    have hiff : Xᶜ ∈ Layer3.ag32Planes ↔ X ∈ Layer3.ag32Planes :=
      ⟨fun h => by simpa [compl_compl] using ag32Planes_compl_mem Xᶜ h,
       fun h => ag32Planes_compl_mem X h⟩
    unfold matroidRank8 Layer3.ag32Rank
    by_cases h4 : X.card = 4
    · by_cases hP : X ∈ Layer3.ag32Planes <;> simp [h4, hcc, hP, hiff]
    · have h4c : Xᶜ.card ≠ 4 := by omega
      simp only [↓reduceIte, h4, h4c, false_and]
      split_ifs <;> omega
  | false =>
    have hiff : Xᶜ ∈ Layer3.r8Planes ↔ X ∈ Layer3.r8Planes :=
      ⟨fun h => by simpa [compl_compl] using r8Planes_compl_mem Xᶜ h,
       fun h => r8Planes_compl_mem X h⟩
    unfold matroidRank8 Layer3.r8Rank
    by_cases h4 : X.card = 4
    · by_cases hP : X ∈ Layer3.r8Planes <;> simp [h4, hcc, hP, hiff]
    · have h4c : Xᶜ.card ≠ 4 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, h4, h4c, false_and]
      split_ifs <;> omega

private lemma card_le_two_mul_matroidRank8 (isF : Bool) (X : Finset (Fin 8)) :
    X.card ≤ 2 * matroidRank8 isF X := by
  have hle8 : X.card ≤ 8 := by
    have := Finset.card_le_univ X; simpa using this
  cases isF with
  | true =>
    unfold matroidRank8 Layer3.ag32Rank; simp only [↓reduceIte]; split_ifs <;> omega
  | false =>
    unfold matroidRank8 Layer3.r8Rank; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

/-- Uniform CSS superposition over a subgroup `C ≤ (Fin 8 → A)` transported to `(Fin 8 → Fin D)`
via `eA : A ≃ Fin D`. -/
noncomputable def cssSubgroupState {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {D : ℕ} (eA : A ≃ Fin D) (C : AddSubgroup (Fin 8 → A)) [DecidablePred (· ∈ C)]
    [Fintype ↥C] : (Fin 8 → Fin D) → ℂ :=
  fun x => if (fun v => eA.symm (x v)) ∈ C then ((Real.sqrt (Fintype.card ↥C : ℝ) : ℂ))⁻¹ else 0

/-- General subgroup-code marginal entropy theorem: if `C ≤ (Fin 8 → A)` (`|A| = D ≥ 2`) has
`|C| = D^4` and `|pr_X C| = D^(r_M X)` for every `X : Finset (Fin 8)`, then `cssSubgroupState eA C`
satisfies `HasMatroidEntropies isF D`. -/
theorem cssSubgroupState_hasMatroidEntropies {isF : Bool} {A : Type*} [AddCommGroup A]
    [Fintype A] [DecidableEq A] {D : ℕ} (hD : 2 ≤ D) (eA : A ≃ Fin D)
    (C : AddSubgroup (Fin 8 → A)) [DecidablePred (· ∈ C)] [Fintype ↥C]
    (hC_card : Nat.card ↥C = D ^ 4)
    (hC_proj : ∀ X : Finset (Fin 8), Nat.card ↥(C.map (projSet8 X)) = D ^ (matroidRank8 isF X)) :
    HasMatroidEntropies isF D (cssSubgroupState eA C) := by
  classical
  have hD0 : 0 < D := by omega
  have hDR_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD0
  have hC_pos : 0 < Fintype.card ↥C := by
    rw [← Nat.card_eq_fintype_card, hC_card]; exact pow_pos hD0 4
  have hC_ne : (Fintype.card ↥C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  have hsq_C : ((Real.sqrt (Fintype.card ↥C : ℝ) : ℂ))⁻¹ *
      ((Real.sqrt (Fintype.card ↥C : ℝ) : ℂ))⁻¹ = (Fintype.card ↥C : ℂ)⁻¹ := by
    rw [← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card ↥C))
  let e8 : (Fin 8 → A) ≃ (Fin 8 → Fin D) := Equiv.piCongrRight (fun _ => eA)
  have hunit : Quantum.IsUnitVec (cssSubgroupState eA C) := by
    unfold Quantum.IsUnitVec
    rw [← Equiv.sum_comp e8]
    have hterm : ∀ f : Fin 8 → A,
        star (cssSubgroupState eA C (e8 f)) * cssSubgroupState eA C (e8 f) =
        if f ∈ C then (Fintype.card ↥C : ℂ)⁻¹ else 0 := fun f => by
      have hf_eq : (fun v : Fin 8 => eA.symm (e8 f v)) = f := funext fun v => eA.symm_apply_apply (f v)
      unfold cssSubgroupState
      rw [hf_eq]
      by_cases hf : f ∈ C
      · simp only [hf, ↓reduceIte, star_inv₀, Complex.star_def, Complex.conj_ofReal, hsq_C]
      · simp [hf]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter (fun f : Fin 8 → A => f ∈ C)).card = Fintype.card ↥C := by
      rw [← Fintype.card_subtype]
    rw [hfilt, mul_inv_cancel₀ hC_ne]
  refine ⟨hunit, fun X => ?_⟩
  let ρX := Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity (cssSubgroupState eA C)) X
  have hρX_dm : Quantum.IsDensityMatrix ρX :=
    Quantum.marginal_isDensityMatrix (Quantum.pureDensity_isDensityMatrix hunit) X
  let KX : AddSubgroup (Fin 8 → A) := C ⊓ (projSet8 X).ker
  let KXc : AddSubgroup (Fin 8 → A) := C ⊓ (projSet8 Xᶜ).ker
  have hKX_card : Nat.card ↥KX * Nat.card ↥(C.map (projSet8 X)) = Nat.card ↥C := by
    let φ : ↥C →+ (Fin 8 → A) := (projSet8 X).comp C.subtype
    have hr : φ.range = C.map (projSet8 X) := by
      ext f; simp [φ, AddMonoidHom.mem_range, AddSubgroup.mem_map]
    have eK : ↥φ.ker ≃ ↥KX :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := M1Lean.nat_card_eq_range_mul_ker φ
    rw [hr, Nat.card_congr eK] at h1
    linarith
  have hKXc_card : Nat.card ↥KXc * Nat.card ↥(C.map (projSet8 Xᶜ)) = Nat.card ↥C := by
    let φ : ↥C →+ (Fin 8 → A) := (projSet8 Xᶜ).comp C.subtype
    have hr : φ.range = C.map (projSet8 Xᶜ) := by
      ext f; simp [φ, AddMonoidHom.mem_range, AddSubgroup.mem_map]
    have eK : ↥φ.ker ≃ ↥KXc :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := M1Lean.nat_card_eq_range_mul_ker φ
    rw [hr, Nat.card_congr eK] at h1
    linarith
  let liftX : Quantum.SubCfg (fun _ : Fin 8 => D) X → (Fin 8 → A) :=
    fun u v => if hv : v ∈ X then eA.symm (u ⟨v, hv⟩) else 0
  have hρX_entry : ∀ u1 u2 : Quantum.SubCfg (fun _ : Fin 8 => D) X,
      ρX u1 u2 = if liftX u1 ∈ C.map (projSet8 X) ∧ liftX u2 - liftX u1 ∈ KXc
        then (Nat.card ↥KX : ℂ) / (Nat.card ↥C : ℂ) else 0 := by
    intro u1 u2
    have hsum : ρX u1 u2 = (Nat.card ↥C : ℂ)⁻¹ *
        ∑ w : Quantum.SubCfg (fun _ : Fin 8 => D) Xᶜ,
          if (fun v => eA.symm (Quantum.mergeCfg X u1 w v)) ∈ C ∧
             (fun v => eA.symm (Quantum.mergeCfg X u2 w v)) ∈ C then (1 : ℂ) else 0 := by
      simp only [ρX, Quantum.marginal, Quantum.ptraceRight, Quantum.pureDensity,
        Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.mergeEquiv,
        Equiv.symm_symm, Equiv.coe_fn_mk, cssSubgroupState, Nat.card_eq_fintype_card, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : (fun v => eA.symm (Quantum.mergeCfg X u1 w v)) ∈ C <;>
        by_cases h2 : (fun v => eA.symm (Quantum.mergeCfg X u2 w v)) ∈ C <;>
        simp [h1, h2, Complex.conj_ofReal, hsq_C]
    rw [hsum]
    have hdiff_eq : ∀ w : Quantum.SubCfg (fun _ : Fin 8 => D) Xᶜ,
        (fun v => eA.symm (Quantum.mergeCfg X u2 w v)) -
          (fun v => eA.symm (Quantum.mergeCfg X u1 w v)) = liftX u2 - liftX u1 := fun w => by
      funext v; simp only [Pi.sub_apply, liftX, Quantum.mergeCfg]
      by_cases hv : v ∈ X <;> simp [hv]
    have hproj_merge : ∀ (u : Quantum.SubCfg (fun _ : Fin 8 => D) X)
        (w : Quantum.SubCfg (fun _ : Fin 8 => D) Xᶜ),
        projSet8 X (fun v => eA.symm (Quantum.mergeCfg X u w v)) = liftX u := fun u w => by
      funext v; simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, liftX, Quantum.mergeCfg]
      by_cases hv : v ∈ X <;> simp [hv]
    by_cases hcond : liftX u1 ∈ C.map (projSet8 X) ∧ liftX u2 - liftX u1 ∈ KXc
    · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      rcases hcond.1 with ⟨c0, hc0C, hc0_eq⟩
      have hiff_w : ∀ w : Quantum.SubCfg (fun _ : Fin 8 => D) Xᶜ,
          ((fun v => eA.symm (Quantum.mergeCfg X u1 w v)) ∈ C ∧
           (fun v => eA.symm (Quantum.mergeCfg X u2 w v)) ∈ C) ↔
          (fun v => eA.symm (Quantum.mergeCfg X u1 w v)) ∈ C := fun w => by
        constructor
        · exact And.left
        · intro h1
          refine ⟨h1, ?_⟩
          have heq : (fun v => eA.symm (Quantum.mergeCfg X u2 w v)) =
              (fun v => eA.symm (Quantum.mergeCfg X u1 w v)) + (liftX u2 - liftX u1) := by
            rw [← hdiff_eq w]; abel
          rw [heq]; exact C.add_mem h1 hcond.2.1
      simp_rw [hiff_w]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      let eW : {w : Quantum.SubCfg (fun _ : Fin 8 => D) Xᶜ //
          (fun v => eA.symm (Quantum.mergeCfg X u1 w v)) ∈ C} ≃ ↥KX :=
        { toFun := fun w =>
            ⟨(fun v => eA.symm (Quantum.mergeCfg X u1 w.1 v)) - c0,
             C.sub_mem w.2 hc0C, by
              change projSet8 X ((fun v => eA.symm (Quantum.mergeCfg X u1 w.1 v)) - c0) = 0
              rw [map_sub, hproj_merge u1 w.1, hc0_eq, sub_self]⟩
          invFun := fun k =>
            ⟨fun v => eA (c0 v.1 + k.1 v.1), by
              have heq : (fun v => eA.symm (Quantum.mergeCfg X u1 (fun j => eA (c0 j.1 + k.1 j.1)) v)) = c0 + k.1 := by
                funext v
                by_cases hv : v ∈ X
                · have hk0 : k.1 v = 0 := by
                    have := congrFun k.2.2 v; simpa [projSet8, hv] using this
                  have hc0v : c0 v = eA.symm (u1 ⟨v, hv⟩) := by
                    have := congrFun hc0_eq v; simpa [projSet8, liftX, hv] using this
                  simp [Quantum.mergeCfg, hv, hc0v, hk0]
                · simp [Quantum.mergeCfg, hv]
              rw [heq]; exact C.add_mem hc0C k.2.1⟩
          left_inv := fun w => by
            apply Subtype.ext; funext ⟨v, hv⟩
            have hnv : v ∉ X := Finset.mem_compl.mp hv
            simp [Quantum.mergeCfg, hnv]
          right_inv := fun k => by
            apply Subtype.ext; funext v
            by_cases hv : v ∈ X
            · have hk0 : k.1 v = 0 := by
                have := congrFun k.2.2 v; simpa [projSet8, hv] using this
              have hc0v : c0 v = eA.symm (u1 ⟨v, hv⟩) := by
                have := congrFun hc0_eq v; simpa [projSet8, liftX, hv] using this
              simp [Quantum.mergeCfg, hv, hc0v, hk0]
            · simp [Quantum.mergeCfg, hv] }
      have hcnt : (Finset.univ.filter fun w : Quantum.SubCfg (fun _ : Fin 8 => D) Xᶜ =>
          (fun v => eA.symm (Quantum.mergeCfg X u1 w v)) ∈ C).card = Nat.card ↥KX := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eW]
      rw [hcnt, div_eq_inv_mul]
    · simp only [hcond, ↓reduceIte]
      have hzero : ∀ w : Quantum.SubCfg (fun _ : Fin 8 => D) Xᶜ,
          ¬ ((fun v => eA.symm (Quantum.mergeCfg X u1 w v)) ∈ C ∧
             (fun v => eA.symm (Quantum.mergeCfg X u2 w v)) ∈ C) := by
        intro w ⟨h1, h2⟩
        apply hcond
        refine ⟨⟨_, h1, hproj_merge u1 w⟩, ?_, ?_⟩
        · rw [← hdiff_eq w]; exact C.sub_mem h2 h1
        · funext v
          by_cases hv : v ∈ Xᶜ
          · have hnv : v ∉ X := Finset.mem_compl.mp hv
            simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hv, ↓reduceIte,
              Pi.sub_apply, liftX, hnv, ↓reduceDIte, sub_self, Pi.zero_apply]
          · simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hv, ↓reduceIte, Pi.zero_apply]
      have hsum0 : (∑ w : Quantum.SubCfg (fun _ : Fin 8 => D) Xᶜ,
          if (fun v => eA.symm (Quantum.mergeCfg X u1 w v)) ∈ C ∧
             (fun v => eA.symm (Quantum.mergeCfg X u2 w v)) ∈ C then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun w _ => by simp [hzero w]
      rw [hsum0, mul_zero]
  let cR : ℝ := ((D : ℝ) ^ (2 * matroidRank8 isF X - X.card))⁻¹
  have hcR_pos : 0 < cR := inv_pos.mpr (pow_pos hDR_pos _)
  have hcR_eq : (cR : ℂ) = (Nat.card ↥KXc : ℂ) * (Nat.card ↥KX : ℂ) / (Nat.card ↥C : ℂ) := by
    have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD0.ne'
    have hKX_C : (Nat.card ↥KX : ℂ) * (D : ℂ) ^ (matroidRank8 isF X) = (D : ℂ) ^ 4 := by
      have := hKX_card; rw [hC_proj X, hC_card] at this; exact_mod_cast this
    have hKXc_C : (Nat.card ↥KXc : ℂ) * (D : ℂ) ^ (matroidRank8 isF Xᶜ) = (D : ℂ) ^ 4 := by
      have := hKXc_card; rw [hC_proj Xᶜ, hC_card] at this; exact_mod_cast this
    have hpow_id : matroidRank8 isF X + matroidRank8 isF Xᶜ =
        4 + (2 * matroidRank8 isF X - X.card) := by
      have h1 := matroidRank8_compl isF X
      have h2 := card_le_two_mul_matroidRank8 isF X
      omega
    have hmul_eq : (Nat.card ↥KXc : ℂ) * (Nat.card ↥KX : ℂ) *
        (D : ℂ) ^ (2 * matroidRank8 isF X - X.card) = (Nat.card ↥C : ℂ) := by
      have h4ne : (D : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hD_ne
      apply mul_right_cancel₀ h4ne
      calc (Nat.card ↥KXc : ℂ) * (Nat.card ↥KX : ℂ) * (D : ℂ) ^ (2 * matroidRank8 isF X - X.card) * (D : ℂ) ^ 4
          = (Nat.card ↥KXc : ℂ) * (Nat.card ↥KX : ℂ) *
              (D : ℂ) ^ (4 + (2 * matroidRank8 isF X - X.card)) := by rw [pow_add]; ring
        _ = (Nat.card ↥KXc : ℂ) * (Nat.card ↥KX : ℂ) *
              (D : ℂ) ^ (matroidRank8 isF X + matroidRank8 isF Xᶜ) := by rw [← hpow_id]
        _ = ((Nat.card ↥KX : ℂ) * (D : ℂ) ^ (matroidRank8 isF X)) *
            ((Nat.card ↥KXc : ℂ) * (D : ℂ) ^ (matroidRank8 isF Xᶜ)) := by rw [pow_add]; ring
        _ = (D : ℂ) ^ 4 * (D : ℂ) ^ 4 := by rw [hKX_C, hKXc_C]
        _ = (Nat.card ↥C : ℂ) * (D : ℂ) ^ 4 := by rw [hC_card]; push_cast; rfl
    have hC_ne' : (Nat.card ↥C : ℂ) ≠ 0 := by rw [Nat.card_eq_fintype_card]; exact hC_ne
    have hDpow_ne : (D : ℂ) ^ (2 * matroidRank8 isF X - X.card) ≠ 0 := pow_ne_zero _ hD_ne
    dsimp only [cR]
    push_cast
    rw [eq_div_iff hC_ne', ← hmul_eq]
    field_simp [hDpow_ne]
  have hsq_ρX : ρX * ρX = (cR : ℂ) • ρX := by
    ext u1 u3
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hcR_eq]
    simp_rw [hρX_entry]
    by_cases hcond : liftX u1 ∈ C.map (projSet8 X) ∧ liftX u3 - liftX u1 ∈ KXc
    · simp only [hcond.1, hcond.2, and_self, true_and, ↓reduceIte]
      have hterm : ∀ u2 : Quantum.SubCfg (fun _ : Fin 8 => D) X,
          (if liftX u2 - liftX u1 ∈ KXc
            then (Nat.card ↥KX : ℂ) / (Nat.card ↥C : ℂ) else 0) *
          (if liftX u2 ∈ C.map (projSet8 X) ∧ liftX u3 - liftX u2 ∈ KXc
            then (Nat.card ↥KX : ℂ) / (Nat.card ↥C : ℂ) else 0) =
          if liftX u2 - liftX u1 ∈ KXc
            then ((Nat.card ↥KX : ℂ) / (Nat.card ↥C : ℂ)) ^ 2 else 0 := fun u2 => by
        by_cases h12 : liftX u2 - liftX u1 ∈ KXc
        · have hu2 : liftX u2 ∈ C.map (projSet8 X) := by
            have hk_proj : projSet8 X (liftX u2 - liftX u1) = liftX u2 - liftX u1 := by
              funext v; simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply, liftX]
              by_cases hv : v ∈ X <;> simp [hv]
            have hmem : liftX u2 - liftX u1 ∈ C.map (projSet8 X) := ⟨_, h12.1, hk_proj⟩
            have heq : liftX u2 = liftX u1 + (liftX u2 - liftX u1) := by abel
            rw [heq]; exact (C.map (projSet8 X)).add_mem hcond.1 hmem
          have h23 : liftX u3 - liftX u2 ∈ KXc := by
            have heq : liftX u3 - liftX u2 = (liftX u3 - liftX u1) - (liftX u2 - liftX u1) := by abel
            rw [heq]; exact KXc.sub_mem hcond.2 h12
          simp [h12, hu2, h23, sq]
        · simp [h12]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      let eU2 : {u2 : Quantum.SubCfg (fun _ : Fin 8 => D) X // liftX u2 - liftX u1 ∈ KXc} ≃ ↥KXc :=
        { toFun := fun u => ⟨liftX u.1 - liftX u1, u.2⟩
          invFun := fun k =>
            ⟨fun v => eA (liftX u1 v.1 + k.1 v.1), by
              have heq : liftX (fun v => eA (liftX u1 v.1 + k.1 v.1)) - liftX u1 = k.1 := by
                funext v
                by_cases hv : v ∈ X
                · simp [liftX, hv]
                · have hk0 : k.1 v = 0 := by
                    have := congrFun k.2.2 v; simpa [projSet8, hv] using this
                  simp [liftX, hv, hk0]
              rw [heq]; exact k.2⟩
          left_inv := fun u => by
            apply Subtype.ext; funext ⟨v, hv⟩; simp [liftX, hv]
          right_inv := fun k => by
            apply Subtype.ext; funext v
            by_cases hv : v ∈ X
            · simp [liftX, hv]
            · have hk0 : k.1 v = 0 := by
                have := congrFun k.2.2 v; simpa [projSet8, hv] using this
              simp [liftX, hv, hk0] }
      have hcnt : (Finset.univ.filter fun u2 : Quantum.SubCfg (fun _ : Fin 8 => D) X =>
          liftX u2 - liftX u1 ∈ KXc).card = Nat.card ↥KXc := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eU2]
      rw [hcnt]; ring
    · simp only [hcond, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun u2 _ => ?_
      by_cases h1 : liftX u1 ∈ C.map (projSet8 X) ∧ liftX u2 - liftX u1 ∈ KXc
      · by_cases h2 : liftX u2 ∈ C.map (projSet8 X) ∧ liftX u3 - liftX u2 ∈ KXc
        · exfalso; apply hcond
          refine ⟨h1.1, ?_⟩
          have heq : liftX u3 - liftX u1 = (liftX u2 - liftX u1) + (liftX u3 - liftX u2) := by abel
          rw [heq]; exact KXc.add_mem h1.2 h2.2
        · simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  have hent := Quantum.vnEntropy_of_sq_eq hρX_dm hcR_pos hsq_ρX
  dsimp only [cR] at hent
  rw [Real.log_inv, neg_neg, Real.log_pow] at hent
  have hle := card_le_two_mul_matroidRank8 isF X
  have hcast : ((2 * matroidRank8 isF X - X.card : ℕ) : ℝ) = 2 * (matroidRank8 isF X : ℝ) - (X.card : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast] at hent
  exact hent

/-- Generator matrix rows of the 8-vertex affine cube code over `ℤ` in `Layer3Spec` order
`0=R, 1=A, 2=B, 3=C, 4=W, 5=X, 6=Y, 7=Z`. -/
private def cubeGenVec (v : Fin 8) : Fin 4 → ℤ :=
  match v with
  | 0 => ![1, 0, 0, 0]
  | 1 => ![1, 1, 0, 0]
  | 2 => ![1, 0, 1, 0]
  | 3 => ![1, 0, 0, 1]
  | 4 => ![1, 1, 1, 0]
  | 5 => ![1, 1, 0, 1]
  | 6 => ![1, 0, 1, 1]
  | 7 => ![1, 1, 1, 1]

/-- Cube code evaluation homomorphism `(Fin 4 → ZMod d) →+ (Fin 8 → ZMod d)`. -/
private def cubeGenMap (d : ℕ) [NeZero d] : (Fin 4 → ZMod d) →+ (Fin 8 → ZMod d) where
  toFun u v := ∑ j : Fin 4, (cubeGenVec v j : ZMod d) * u j
  map_zero' := by funext v; simp
  map_add' u1 u2 := by funext v; simp [mul_add, Finset.sum_add_distrib]

/-- Computable `4 × 4` integer determinant for fast kernel `decide` checks. -/
private def det3Z (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

private def det4Z (M : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  M 0 0 * det3Z ![M 1 1, M 1 2, M 1 3] ![M 2 1, M 2 2, M 2 3] ![M 3 1, M 3 2, M 3 3] -
  M 0 1 * det3Z ![M 1 0, M 1 2, M 1 3] ![M 2 0, M 2 2, M 2 3] ![M 3 0, M 3 2, M 3 3] +
  M 0 2 * det3Z ![M 1 0, M 1 1, M 1 3] ![M 2 0, M 2 1, M 2 3] ![M 3 0, M 3 1, M 3 3] -
  M 0 3 * det3Z ![M 1 0, M 1 1, M 1 2] ![M 2 0, M 2 1, M 2 2] ![M 3 0, M 3 1, M 3 2]

private lemma det_eq_det4Z (M : Matrix (Fin 4) (Fin 4) ℤ) : M.det = det4Z M := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_mul, neg_one_mul, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, det4Z, det3Z, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

private def unitVec4Z (j : Fin 4) : Fin 4 → ℤ := fun k => if k = j then 1 else 0

/-- Standard `AG(3,2)` converse pure state for every `D = 2^k` (`1 ≤ k`). -/
theorem ag32_converse_state {D k : ℕ} (hk : 1 ≤ k) (hD_eq : D = 2 ^ k) :
    ∃ Ψ : (Fin 8 → Fin D) → ℂ, HasMatroidEntropies true D Ψ := by
  classical
  have hD : 2 ≤ D := by
    have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  let C1 : AddSubgroup (Fin 8 → ZMod 2) := (cubeGenMap 2).range
  have hgen2_inj : Function.Injective (cubeGenMap 2) := by
    have h : ∀ u v : Fin 4 → ZMod 2, cubeGenMap 2 u = cubeGenMap 2 v → u = v := by decide
    exact h
  have hC1_card : Nat.card ↥C1 = 16 := by
    let e : (Fin 4 → ZMod 2) ≃ ↥C1 :=
      Equiv.ofBijective (fun u => ⟨cubeGenMap 2 u, ⟨u, rfl⟩⟩)
        ⟨fun u v h => hgen2_inj (congrArg Subtype.val h), fun ⟨_, u, rfl⟩ => ⟨u, rfl⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  -- Kernel cardinality of `(projSet8 X).comp (cubeGenMap 2)` for every `X : Finset (Fin 8)`:
  have hzero_set_plane : ∀ u : Fin 4 → ZMod 2, u ≠ 0 →
      (Finset.univ.filter fun v : Fin 8 => cubeGenMap 2 u v = 0) = ∅ ∨
      (Finset.univ.filter fun v : Fin 8 => cubeGenMap 2 u v = 0) ∈ Layer3.ag32Planes := by
    decide
  have hplane_card : ∀ P ∈ Layer3.ag32Planes, P.card = 4 := by decide
  have hker1 : ∀ a : Fin 8,
      (Finset.univ.filter fun u : Fin 4 → ZMod 2 => cubeGenMap 2 u a = 0).card = 8 := by decide
  have hker2 : ∀ a b : Fin 8, a ≠ b →
      (Finset.univ.filter fun u : Fin 4 → ZMod 2 => cubeGenMap 2 u a = 0 ∧ cubeGenMap 2 u b = 0).card = 4 := by decide
  have hker3 : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
      (Finset.univ.filter fun u : Fin 4 → ZMod 2 =>
        cubeGenMap 2 u a = 0 ∧ cubeGenMap 2 u b = 0 ∧ cubeGenMap 2 u c = 0).card = 2 := by decide
  have hkerP : ∀ P ∈ Layer3.ag32Planes,
      (Finset.univ.filter fun u : Fin 4 → ZMod 2 => ∀ v ∈ P, cubeGenMap 2 u v = 0).card = 2 := by decide
  have hC1_proj : ∀ X : Finset (Fin 8), Nat.card ↥(C1.map (projSet8 X)) = 2 ^ (Layer3.ag32Rank X) := by
    intro X
    let φ : (Fin 4 → ZMod 2) →+ (Fin 8 → ZMod 2) := (projSet8 X).comp (cubeGenMap 2)
    have hr : φ.range = C1.map (projSet8 X) := by
      ext f; simp [φ, C1, AddMonoidHom.mem_range, AddSubgroup.mem_map]
    have hker_eq : Nat.card ↥φ.ker = (Finset.univ.filter fun u : Fin 4 → ZMod 2 => ∀ v ∈ X, cubeGenMap 2 u v = 0).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨u, hu⟩ => ⟨u, fun v hv => by
            have := congrFun hu v; simpa [φ, projSet8, hv] using this⟩
          invFun := fun ⟨u, hu⟩ => ⟨u, funext fun v => by
            by_cases hv : v ∈ X <;> simp [φ, projSet8, hv, hu]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hker_val : (Finset.univ.filter fun u : Fin 4 → ZMod 2 => ∀ v ∈ X, cubeGenMap 2 u v = 0).card =
        2 ^ (4 - Layer3.ag32Rank X) := by
      by_cases h0 : X.card = 0
      · rw [Finset.card_eq_zero.mp h0]; simp [Layer3.ag32Rank]
      · by_cases h1 : X.card = 1
        · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
          have hrk : Layer3.ag32Rank ({a} : Finset (Fin 8)) = 1 := by simp [Layer3.ag32Rank]
          rw [hrk]; simpa using hker1 a
        · by_cases h2 : X.card = 2
          · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
            have hrk : Layer3.ag32Rank ({a, b} : Finset (Fin 8)) = 2 := by
              unfold Layer3.ag32Rank; rw [Finset.card_pair hab]; simp
            rw [hrk]; simpa [and_comm] using hker2 a b hab
          · by_cases h3 : X.card = 3
            · rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
              have hcard3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
              have hrk : Layer3.ag32Rank ({a, b, c} : Finset (Fin 8)) = 3 := by
                unfold Layer3.ag32Rank; rw [hcard3]; simp
              rw [hrk]
              simpa [Finset.mem_insert, Finset.mem_singleton] using hker3 a b c hab hac hbc
            · by_cases h4 : X.card = 4
              · by_cases hP : X ∈ Layer3.ag32Planes
                · have hrk : Layer3.ag32Rank X = 3 := by unfold Layer3.ag32Rank; simp [h4, hP]
                  rw [hrk]; exact hkerP X hP
                · have hrk : Layer3.ag32Rank X = 4 := by unfold Layer3.ag32Rank; simp [h4, hP]
                  rw [hrk]
                  have hsub : (Finset.univ.filter fun u : Fin 4 → ZMod 2 => ∀ v ∈ X, cubeGenMap 2 u v = 0) = {0} := by
                    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    constructor
                    · intro hu
                      by_contra hu0
                      have hsubZ : X ⊆ Finset.univ.filter (fun v : Fin 8 => cubeGenMap 2 u v = 0) :=
                        fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hu v hv⟩
                      rcases hzero_set_plane u hu0 with hem | hZ
                      · rw [hem] at hsubZ; have := Finset.card_le_card hsubZ; simp [h4] at this
                      · have hceq : X = Finset.univ.filter (fun v : Fin 8 => cubeGenMap 2 u v = 0) :=
                          Finset.eq_of_subset_of_card_le hsubZ (by rw [hplane_card _ hZ, h4])
                        exact hP (hceq ▸ hZ)
                    · rintro rfl v _; simp
                  rw [hsub, Finset.card_singleton]; rfl
              · have hge5 : 5 ≤ X.card := by omega
                have hrk : Layer3.ag32Rank X = 4 := by
                  unfold Layer3.ag32Rank
                  simp [show ¬ X.card ≤ 3 by omega, show X.card ≠ 4 by omega]
                rw [hrk]
                have hsub : (Finset.univ.filter fun u : Fin 4 → ZMod 2 => ∀ v ∈ X, cubeGenMap 2 u v = 0) = {0} := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  constructor
                  · intro hu
                    by_contra hu0
                    have hsubZ : X ⊆ Finset.univ.filter (fun v : Fin 8 => cubeGenMap 2 u v = 0) :=
                      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hu v hv⟩
                    rcases hzero_set_plane u hu0 with hem | hZ
                    · rw [hem] at hsubZ; have := Finset.card_le_card hsubZ; rw [Finset.card_empty] at this; omega
                    · have := Finset.card_le_card hsubZ; rw [hplane_card _ hZ] at this; omega
                  · rintro rfl v _; simp
                rw [hsub, Finset.card_singleton]; rfl
    have hmul := M1Lean.nat_card_eq_range_mul_ker φ
    have hdom : Nat.card (Fin 4 → ZMod 2) = 16 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
    have hrk_le4 : Layer3.ag32Rank X ≤ 4 := by
      unfold Layer3.ag32Rank
      by_cases h3 : X.card ≤ 3
      · simp [h3]; omega
      · by_cases h4 : X.card = 4
        · by_cases hP : X ∈ Layer3.ag32Planes <;> simp [h4, hP]
        · simp [h3, h4]
    rw [hdom, hr, hker_eq, hker_val] at hmul
    have hpow : 16 = 2 ^ Layer3.ag32Rank X * 2 ^ (4 - Layer3.ag32Rank X) := by
      rw [← pow_add, Nat.add_sub_cancel' hrk_le4]; norm_num
    rw [hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) _) hmul.symm
  -- Lift `C1` to `k` independent copies on `A = Fin k → ZMod 2` (`|A| = 2^k = D`):
  let A := Fin k → ZMod 2
  have hA_card : Fintype.card A = D := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hD_eq]
  let eA : A ≃ Fin D := Fintype.equivFinOfCardEq hA_card
  let Ck : AddSubgroup (Fin 8 → A) :=
    { carrier := { f | ∀ j : Fin k, (fun v => f v j) ∈ C1 }
      zero_mem' := fun _ => C1.zero_mem
      add_mem' := fun hf hg j => C1.add_mem (hf j) (hg j)
      neg_mem' := fun hf j => C1.neg_mem (hf j) }
  have hCk_card : Nat.card ↥Ck = D ^ 4 := by
    let eC : ↥Ck ≃ (Fin k → ↥C1) :=
      { toFun := fun f j => ⟨fun v => f.1 v j, f.2 j⟩
        invFun := fun g => ⟨fun v j => (g j).1 v, fun j => (g j).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eC, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, hC1_card, hD_eq]
    calc (16 : ℕ) ^ k = (2 ^ 4) ^ k := rfl
      _ = (2 ^ k) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hCk_proj : ∀ X : Finset (Fin 8), Nat.card ↥(Ck.map (projSet8 X)) = D ^ (matroidRank8 true X) := by
    intro X
    let eP : ↥(Ck.map (projSet8 X)) ≃ (Fin k → ↥(C1.map (projSet8 X))) :=
      { toFun := fun f j =>
          ⟨fun v => f.1 v j, by
            rcases f.2 with ⟨g, hg, hfg⟩
            refine ⟨fun v => g v j, hg j, funext fun v => ?_⟩
            have hv_eq := congrFun (congrFun hfg v) j
            by_cases hv : v ∈ X
            · simpa [projSet8, hv] using hv_eq
            · simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hv, ↓reduceIte] at hv_eq ⊢
              exact hv_eq⟩
        invFun := fun h =>
          ⟨fun v j => (h j).1 v, by
            have hex : ∀ j : Fin k, ∃ c ∈ C1, projSet8 X c = (h j).1 := fun j => (h j).2
            let c : Fin k → Fin 8 → ZMod 2 := fun j => Classical.choose (hex j)
            refine ⟨fun v j => c j v, fun j => (Classical.choose_spec (hex j)).1, funext fun v => funext fun j => ?_⟩
            have hcj := congrFun (Classical.choose_spec (hex j)).2 v
            dsimp only [c]
            by_cases hv : v ∈ X
            · simpa [projSet8, hv] using hcj
            · simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hv, ↓reduceIte] at hcj ⊢
              exact hcj⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eP, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, hC1_proj X, hD_eq]
    change (2 ^ Layer3.ag32Rank X) ^ k = (2 ^ k) ^ Layer3.ag32Rank X
    rw [← pow_mul, ← pow_mul, mul_comm]
  exact ⟨cssSubgroupState eA Ck, cssSubgroupState_hasMatroidEntropies hD eA Ck hCk_card hCk_proj⟩

/-- Standard `R_8` converse pure state for every odd `D ≥ 3`. -/
theorem r8_converse_state {D : ℕ} (hD : 2 ≤ D) (hOdd : Odd D) :
    ∃ Ψ : (Fin 8 → Fin D) → ℂ, HasMatroidEntropies false D Ψ := by
  classical
  have _ : NeZero D := ⟨by omega⟩
  have h2_unit : ∃ inv2 : ZMod D, inv2 * (2 : ZMod D) = 1 := by
    rcases hOdd with ⟨t, ht⟩
    refine ⟨((t + 1 : ℕ) : ZMod D), ?_⟩
    have heq : (t + 1) * 2 = D + 1 := by omega
    calc ((t + 1 : ℕ) : ZMod D) * (2 : ZMod D) = (((t + 1) * 2 : ℕ) : ZMod D) := by push_cast; rfl
      _ = ((D + 1 : ℕ) : ZMod D) := by rw [heq]
      _ = 1 := by simp
  -- Core linear-algebra lemma: if `M : Matrix (Fin 4) (Fin 4) ℤ` has `det4Z M ∈ {±1, ±2}`,
  -- then `u ↦ M.map Int.cast *ᵥ u` is a bijection on `Fin 4 → ZMod D`!
  have hmat_bij : ∀ (M : Matrix (Fin 4) (Fin 4) ℤ),
      (det4Z M = 1 ∨ det4Z M = -1 ∨ det4Z M = 2 ∨ det4Z M = -2) →
      Function.Bijective (fun u : Fin 4 → ZMod D => (M.map Int.cast) *ᵥ u) := by
    intro M hdet
    have hinv_det : ∃ invd : ZMod D, invd * ((M.det : ℤ) : ZMod D) = 1 := by
      rw [det_eq_det4Z M]
      rcases hdet with h | h | h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
      · rcases h2_unit with ⟨inv2, hinv2⟩; exact ⟨inv2, by simpa [h] using hinv2⟩
      · rcases h2_unit with ⟨inv2, hinv2⟩; exact ⟨-inv2, by simp [h]; simpa using hinv2⟩
    rcases hinv_det with ⟨invd, hinvd⟩
    let M' : Matrix (Fin 4) (Fin 4) (ZMod D) := M.map Int.cast
    let N' : Matrix (Fin 4) (Fin 4) (ZMod D) := invd • (M.adjugate.map Int.cast)
    have hL : N' * M' = 1 := by
      dsimp only [N', M']
      rw [Matrix.smul_mul]
      have hmap : (M.adjugate.map (Int.cast : ℤ → ZMod D)) * (M.map Int.cast) =
          (M.adjugate * M).map Int.cast := by
        ext i j; simp [Matrix.mul_apply]
      rw [hmap, Matrix.adjugate_mul]
      have hsc : (M.det • (1 : Matrix (Fin 4) (Fin 4) ℤ)).map (Int.cast : ℤ → ZMod D) =
          ((M.det : ℤ) : ZMod D) • (1 : Matrix (Fin 4) (Fin 4) (ZMod D)) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        · simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, Int.cast_zero]
      rw [hsc, smul_smul, hinvd, one_smul]
    have hR : M' * N' = 1 := by
      dsimp only [N', M']
      rw [Matrix.mul_smul]
      have hmap : (M.map (Int.cast : ℤ → ZMod D)) * (M.adjugate.map Int.cast) =
          (M * M.adjugate).map Int.cast := by
        ext i j; simp [Matrix.mul_apply]
      rw [hmap, Matrix.mul_adjugate]
      have hsc : (M.det • (1 : Matrix (Fin 4) (Fin 4) ℤ)).map (Int.cast : ℤ → ZMod D) =
          ((M.det : ℤ) : ZMod D) • (1 : Matrix (Fin 4) (Fin 4) (ZMod D)) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        · simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, Int.cast_zero]
      rw [hsc, smul_smul, hinvd, one_smul]
    refine ⟨fun u v h => ?_, fun y => ⟨N' *ᵥ y, by
      change M' *ᵥ (N' *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]⟩⟩
    have h1 : N' *ᵥ (M' *ᵥ u) = N' *ᵥ (M' *ᵥ v) := congrArg (N' *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  -- Pure-kernel integer determinant checks (56 triples, 28 pairs, 70 ordered quadruples, 12 planes):
  have hdet1 : ∀ a : Fin 8,
      det4Z (Matrix.of ![cubeGenVec a, unitVec4Z 1, unitVec4Z 2, unitVec4Z 3]) = 1 := by decide
  have hdet2 : ∀ a b : Fin 8, a ≠ b → ∃ j1 j2 : Fin 4,
      let d := det4Z (Matrix.of ![cubeGenVec a, cubeGenVec b, unitVec4Z j1, unitVec4Z j2])
      d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by decide
  have hdet3 : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c → ∃ j1 : Fin 4,
      let d := det4Z (Matrix.of ![cubeGenVec a, cubeGenVec b, cubeGenVec c, unitVec4Z j1])
      d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by decide
  have hdet4_ord : ∀ a b c d : Fin 8, a < b → b < c → c < d →
      ({a, b, c, d} : Finset (Fin 8)) ∉ Layer3.r8Planes →
      let dt := det4Z (Matrix.of ![cubeGenVec a, cubeGenVec b, cubeGenVec c, cubeGenVec d])
      dt = 1 ∨ dt = -1 ∨ dt = 2 ∨ dt = -2 := by decide
  have hplane_dep : ∀ P ∈ Layer3.r8Planes,
      ∃ a b c d : Fin 8, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        P = {a, b, c, d} ∧
        ∃ s1 ∈ ({-1, 1} : Finset ℤ), ∃ s2 ∈ ({-1, 1} : Finset ℤ), ∃ s3 ∈ ({-1, 1} : Finset ℤ),
          ∀ j : Fin 4, cubeGenVec d j = s1 * cubeGenVec a j + s2 * cubeGenVec b j + s3 * cubeGenVec c j := by
    decide
  have hplane_swap : ∀ P ∈ Layer3.r8Planes, ∀ a ∈ P, ∀ x : Fin 8, x ∉ P →
      insert x (P.erase a) ∉ Layer3.r8Planes := by decide
  -- Helper: counting kernel of `k` rows when extended to a bijective `4 × 4` matrix:
  have hmulVec_row : ∀ (M : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → ZMod D) (r : Fin 4),
      ((M.map Int.cast) *ᵥ u) r = ∑ j : Fin 4, (M r j : ZMod D) * u j := fun _ _ _ => rfl
  let CD : AddSubgroup (Fin 8 → ZMod D) := (cubeGenMap D).range
  have hCD_proj : ∀ X : Finset (Fin 8), Nat.card ↥(CD.map (projSet8 X)) = D ^ (Layer3.r8Rank X) := by
    intro X
    let φ : (Fin 4 → ZMod D) →+ (Fin 8 → ZMod D) := (projSet8 X).comp (cubeGenMap D)
    have hr : φ.range = CD.map (projSet8 X) := by
      ext f; simp [φ, CD, AddMonoidHom.mem_range, AddSubgroup.mem_map]
    have hker_iff : ∀ u : Fin 4 → ZMod D, u ∈ φ.ker ↔ ∀ v ∈ X, cubeGenMap D u v = 0 := fun u => by
      constructor
      · intro hu v hv; have := congrFun hu v; simpa [φ, projSet8, hv] using this
      · intro hu; funext v; by_cases hv : v ∈ X <;> simp [φ, projSet8, hv, hu]
    have hker_card : Nat.card ↥φ.ker = D ^ (4 - Layer3.r8Rank X) := by
      have hcard_of_bij : ∀ (M : Matrix (Fin 4) (Fin 4) ℤ) (r : ℕ) (_hr : r ≤ 4),
          Function.Bijective (fun u : Fin 4 → ZMod D => (M.map Int.cast) *ᵥ u) →
          (∀ u, u ∈ φ.ker ↔ ∀ i : Fin 4, i.val < r → ((M.map Int.cast) *ᵥ u) i = 0) →
          Nat.card ↥φ.ker = D ^ (4 - r) := by
        intro M r hr hbij hiff
        let eM := Equiv.ofBijective _ hbij
        let eK : ↥φ.ker ≃ (Fin (4 - r) → ZMod D) :=
          { toFun := fun u k => eM u.1 ⟨r + k.val, by have := k.2; omega⟩
            invFun := fun z =>
              ⟨eM.symm (fun i => if hi : i.val < r then 0 else z ⟨i.val - r, by have := i.2; omega⟩), by
                rw [hiff]
                intro i hi
                have h1 := congrFun (eM.apply_symm_apply
                  (fun i => if hi : i.val < r then 0 else z ⟨i.val - r, by have := i.2; omega⟩)) i
                change ((M.map Int.cast) *ᵥ _) i = _ at h1
                simpa [hi] using h1⟩
            left_inv := fun u => by
              apply Subtype.ext
              apply eM.injective
              rw [eM.apply_symm_apply]
              funext i
              by_cases hi : i.val < r
              · simp only [hi, ↓reduceDIte]; exact ((hiff u.1).mp u.2 i hi).symm
              · simp only [hi, ↓reduceDIte]
                have heq : (⟨r + (i.val - r), by have := i.2; omega⟩ : Fin 4) = i := Fin.ext (by dsimp only; omega)
                rw [heq]
            right_inv := fun z => by
              funext k
              have h1 := congrFun (eM.apply_symm_apply
                (fun i => if hi : i.val < r then 0 else z ⟨i.val - r, by have := i.2; omega⟩))
                ⟨r + k.val, by have := k.2; omega⟩
              have hnot : ¬ (r + k.val < r) := by omega
              simp only [hnot, ↓reduceDIte] at h1
              have heq : (⟨r + k.val - r, by have := k.2; omega⟩ : Fin (4 - r)) = k := Fin.ext (by dsimp only; omega)
              rw [heq] at h1; exact h1 }
        rw [Nat.card_congr eK, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      by_cases h0 : X.card = 0
      · have hX0 : X = ∅ := Finset.card_eq_zero.mp h0
        have hrk : Layer3.r8Rank X = 0 := by rw [hX0]; simp [Layer3.r8Rank]
        rw [hrk]
        have htop : φ.ker = ⊤ := by
          ext u; simp only [AddSubgroup.mem_top, iff_true, hker_iff, hX0]
          intro v hv; exact absurd hv (Finset.notMem_empty v)
        rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
            Fintype.card_fun, ZMod.card, Fintype.card_fin]
      · by_cases h1 : X.card = 1
        · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
          have hrk : Layer3.r8Rank ({a} : Finset (Fin 8)) = 1 := by simp [Layer3.r8Rank]
          rw [hrk]
          let M := Matrix.of ![cubeGenVec a, unitVec4Z 1, unitVec4Z 2, unitVec4Z 3]
          refine hcard_of_bij M 1 (by omega) (hmat_bij M (Or.inl (hdet1 a))) fun u => ?_
          rw [hker_iff]
          constructor
          · intro hu i hi
            have hi0 : i = 0 := Fin.ext (by omega)
            subst hi0; exact hu a (Finset.mem_singleton_self a)
          · intro hM v hv
            rw [Finset.mem_singleton.mp hv]; exact hM 0 (by omega)
        · by_cases h2 : X.card = 2
          · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
            have hrk : Layer3.r8Rank ({a, b} : Finset (Fin 8)) = 2 := by
              unfold Layer3.r8Rank; rw [Finset.card_pair hab]; simp
            rw [hrk]
            rcases hdet2 a b hab with ⟨j1, j2, hdt⟩
            let M := Matrix.of ![cubeGenVec a, cubeGenVec b, unitVec4Z j1, unitVec4Z j2]
            refine hcard_of_bij M 2 (by omega) (hmat_bij M hdt) fun u => ?_
            rw [hker_iff]
            constructor
            · intro hu i hi
              have h01 : i = 0 ∨ i = 1 := by omega
              rcases h01 with rfl | rfl
              · exact hu a (by simp)
              · exact hu b (by simp)
            · intro hM v hv
              rcases Finset.mem_insert.mp hv with rfl | hb
              · exact hM 0 (by omega)
              · rw [Finset.mem_singleton.mp hb]; exact hM 1 (by omega)
          · by_cases h3 : X.card = 3
            · rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
              have hcard3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
              have hrk : Layer3.r8Rank ({a, b, c} : Finset (Fin 8)) = 3 := by
                unfold Layer3.r8Rank; rw [hcard3]; simp
              rw [hrk]
              rcases hdet3 a b c hab hac hbc with ⟨j1, hdt⟩
              let M := Matrix.of ![cubeGenVec a, cubeGenVec b, cubeGenVec c, unitVec4Z j1]
              refine hcard_of_bij M 3 (by omega) (hmat_bij M hdt) fun u => ?_
              rw [hker_iff]
              constructor
              · intro hu i hi
                have h012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                rcases h012 with rfl | rfl | rfl
                · exact hu a (by simp)
                · exact hu b (by simp)
                · exact hu c (by simp)
              · intro hM v hv
                rcases Finset.mem_insert.mp hv with rfl | hbc'
                · exact hM 0 (by omega)
                · rcases Finset.mem_insert.mp hbc' with rfl | hc'
                  · exact hM 1 (by omega)
                  · rw [Finset.mem_singleton.mp hc']; exact hM 2 (by omega)
            · by_cases h4 : X.card = 4
              · by_cases hP : X ∈ Layer3.r8Planes
                · have hrk : Layer3.r8Rank X = 3 := by unfold Layer3.r8Rank; simp [h4, hP]
                  rw [hrk]
                  rcases hplane_dep X hP with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hXeq, s1, _, s2, _, s3, _, hdep⟩
                  rcases hdet3 a b c hab hac hbc with ⟨j1, hdt⟩
                  let M := Matrix.of ![cubeGenVec a, cubeGenVec b, cubeGenVec c, unitVec4Z j1]
                  refine hcard_of_bij M 3 (by omega) (hmat_bij M hdt) fun u => ?_
                  rw [hker_iff, hXeq]
                  constructor
                  · intro hu i hi
                    have h012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                    rcases h012 with rfl | rfl | rfl
                    · exact hu a (by simp)
                    · exact hu b (by simp)
                    · exact hu c (by simp)
                  · intro hM v hv
                    rcases Finset.mem_insert.mp hv with rfl | hv1
                    · exact hM 0 (by omega)
                    · rcases Finset.mem_insert.mp hv1 with rfl | hv2
                      · exact hM 1 (by omega)
                      · rcases Finset.mem_insert.mp hv2 with rfl | hv3
                        · exact hM 2 (by omega)
                        · rw [Finset.mem_singleton.mp hv3]
                          change ∑ j : Fin 4, (cubeGenVec d j : ZMod D) * u j = 0
                          have ha0 : ∑ j : Fin 4, (cubeGenVec a j : ZMod D) * u j = 0 := hM 0 (by omega)
                          have hb0 : ∑ j : Fin 4, (cubeGenVec b j : ZMod D) * u j = 0 := hM 1 (by omega)
                          have hc0 : ∑ j : Fin 4, (cubeGenVec c j : ZMod D) * u j = 0 := hM 2 (by omega)
                          have hterm : ∀ j : Fin 4, (cubeGenVec d j : ZMod D) * u j =
                              (s1 : ZMod D) * ((cubeGenVec a j : ZMod D) * u j) +
                              (s2 : ZMod D) * ((cubeGenVec b j : ZMod D) * u j) +
                              (s3 : ZMod D) * ((cubeGenVec c j : ZMod D) * u j) := fun j => by
                            rw [hdep j]; push_cast; ring
                          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ha0, hb0, hc0]
                          ring
                · have hrk : Layer3.r8Rank X = 4 := by unfold Layer3.r8Rank; simp [h4, hP]
                  rw [hrk]
                  let e := X.orderEmbOfFin h4
                  have hXeq : X = {e 0, e 1, e 2, e 3} := by
                    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · intro hx
                      have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
                      rcases hmem with ⟨i, rfl⟩
                      fin_cases i <;> simp
                    · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem X h4 _
                  have hP' : ({e 0, e 1, e 2, e 3} : Finset (Fin 8)) ∉ Layer3.r8Planes := hXeq ▸ hP
                  have hdt := hdet4_ord (e 0) (e 1) (e 2) (e 3) (e.strictMono (by decide))
                    (e.strictMono (by decide)) (e.strictMono (by decide)) hP'
                  let M := Matrix.of ![cubeGenVec (e 0), cubeGenVec (e 1), cubeGenVec (e 2), cubeGenVec (e 3)]
                  refine hcard_of_bij M 4 (by omega) (hmat_bij M hdt) fun u => ?_
                  rw [hker_iff, hXeq]
                  constructor
                  · intro hu i _
                    fin_cases i
                    · exact hu (e 0) (by simp)
                    · exact hu (e 1) (by simp)
                    · exact hu (e 2) (by simp)
                    · exact hu (e 3) (by simp)
                  · intro hM v hv
                    rcases Finset.mem_insert.mp hv with rfl | hv1
                    · exact hM 0 (by omega)
                    · rcases Finset.mem_insert.mp hv1 with rfl | hv2
                      · exact hM 1 (by omega)
                      · rcases Finset.mem_insert.mp hv2 with rfl | hv3
                        · exact hM 2 (by omega)
                        · rw [Finset.mem_singleton.mp hv3]; exact hM 3 (by omega)
              · have hge5 : 5 ≤ X.card := by omega
                have hrk : Layer3.r8Rank X = 4 := by
                  unfold Layer3.r8Rank
                  simp [show ¬ X.card ≤ 3 by omega, show X.card ≠ 4 by omega]
                rw [hrk]
                -- Extract a 4-element non-plane `S' ⊆ X`:
                rcases Finset.exists_subset_card_eq (by omega : 4 ≤ X.card) with ⟨S, hSX, hScard⟩
                have hex_np : ∃ S' : Finset (Fin 8), S' ⊆ X ∧ S'.card = 4 ∧ S' ∉ Layer3.r8Planes := by
                  by_cases hSP : S ∈ Layer3.r8Planes
                  · have hdiff_ne : (X \ S).Nonempty := by
                      rw [Finset.nonempty_iff_ne_empty]; intro h0
                      have hsub : X ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp h0
                      have := Finset.card_le_card hsub; omega
                    rcases hdiff_ne with ⟨x, hx⟩
                    have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
                    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
                    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨a, haS⟩
                    refine ⟨insert x (S.erase a), ?_, ?_, hplane_swap S hSP a haS x hxS⟩
                    · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
                      · exact hxX
                      · exact hSX (Finset.mem_of_mem_erase hv')
                    · have hx_er : x ∉ S.erase a := fun hm => hxS (Finset.mem_of_mem_erase hm)
                      rw [Finset.card_insert_of_notMem hx_er, Finset.card_erase_of_mem haS, hScard]
                  · exact ⟨S, hSX, hScard, hSP⟩
                rcases hex_np with ⟨S', hS'X, hS'card, hS'np⟩
                let e := S'.orderEmbOfFin hS'card
                have hS'eq : S' = {e 0, e 1, e 2, e 3} := by
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · intro hx
                    have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
                    rcases hmem with ⟨i, rfl⟩
                    fin_cases i <;> simp
                  · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S' hS'card _
                have hP' : ({e 0, e 1, e 2, e 3} : Finset (Fin 8)) ∉ Layer3.r8Planes := hS'eq ▸ hS'np
                have hdt := hdet4_ord (e 0) (e 1) (e 2) (e 3) (e.strictMono (by decide))
                  (e.strictMono (by decide)) (e.strictMono (by decide)) hP'
                let M := Matrix.of ![cubeGenVec (e 0), cubeGenVec (e 1), cubeGenVec (e 2), cubeGenVec (e 3)]
                have hbij := hmat_bij M hdt
                have hbot : φ.ker = ⊥ := by
                  ext u; simp only [AddSubgroup.mem_bot, hker_iff]
                  constructor
                  · intro hu
                    apply hbij.1
                    funext i
                    change ((M.map Int.cast) *ᵥ u) i = ((M.map Int.cast) *ᵥ 0) i
                    rw [hmulVec_row, Matrix.mulVec_zero]
                    fin_cases i
                    · exact hu (e 0) (hS'X (Finset.orderEmbOfFin_mem S' hS'card 0))
                    · exact hu (e 1) (hS'X (Finset.orderEmbOfFin_mem S' hS'card 1))
                    · exact hu (e 2) (hS'X (Finset.orderEmbOfFin_mem S' hS'card 2))
                    · exact hu (e 3) (hS'X (Finset.orderEmbOfFin_mem S' hS'card 3))
                  · rintro rfl v _; simp
                have hcard1 : Nat.card ↥φ.ker = 1 := by
                  rw [hbot]
                  exact Nat.card_eq_one_iff_exists.mpr ⟨0, fun ⟨x, hx⟩ => Subtype.ext (AddSubgroup.mem_bot.mp hx)⟩
                simpa using hcard1
    have hmul := M1Lean.nat_card_eq_range_mul_ker φ
    have hdom : Nat.card (Fin 4 → ZMod D) = D ^ 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hrk_le4 : Layer3.r8Rank X ≤ 4 := by unfold Layer3.r8Rank; split_ifs <;> omega
    rw [hdom, hr, hker_card] at hmul
    have hpow : D ^ 4 = D ^ Layer3.r8Rank X * D ^ (4 - Layer3.r8Rank X) := by
      rw [← pow_add, Nat.add_sub_cancel' hrk_le4]
    rw [hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) _) hmul.symm
  have hCD_card : Nat.card ↥CD = D ^ 4 := by
    have hU := hCD_proj Finset.univ
    have hmapU : CD.map (projSet8 Finset.univ) = CD := by
      have hid : projSet8 (V := ZMod D) Finset.univ = AddMonoidHom.id _ := by
        ext f v; simp [projSet8]
      rw [hid, AddSubgroup.map_id]
    have hrU : Layer3.r8Rank (Finset.univ : Finset (Fin 8)) = 4 := by
      unfold Layer3.r8Rank; simp
    rw [hmapU, hrU] at hU
    exact hU
  let eA : ZMod D ≃ Fin D := Fintype.equivFinOfCardEq (ZMod.card D)
  exact ⟨cssSubgroupState eA CD, cssSubgroupState_hasMatroidEntropies hD eA CD hCD_card hCD_proj⟩

end ConverseCSS

/-! ## 4. Step 0 Reductions & Headline M1 Theorem 1 / Corollary 1 -/

section HeadlineTheorems

/-- **M1 Theorem 1 (Entropic Rigidity, `r4_cost.tex` Theorem 1, `appK_qss.tex` L280)**:
For every `D ≥ 2`:
1. An 8-party pure state on `(ℂ^D)^{⊗ 8}` with matroid entropies `(2 r_M(X) - |X|) log D` exists
   if and only if `D = 2^k` (`k ≥ 1`) for `M = AG(3,2)`, and `Odd D` for `M = R_8`.
2. Every such pure state is locally unitarily equivalent to a multi-qudit Weyl stabilizer state
   (of qubits for `AG(3,2)` and of odd prime-power qudits for `R_8`). -/
theorem thm1_entropic_rigidity (isF : Bool) {D : ℕ} (hD : 2 ≤ D) :
    ((∃ Ψ : (Fin 8 → Fin D) → ℂ, HasMatroidEntropies isF D Ψ) ↔
      (if isF then ∃ k : ℕ, 1 ≤ k ∧ D = 2 ^ k else Odd D)) ∧
    (∀ Ψ : (Fin 8 → Fin D) → ℂ, HasMatroidEntropies isF D Ψ →
      IsLocalUnitaryWeylStabilizerState D Ψ
        (fun _ q => if isF then ∀ i, q i = 2 else ∀ i, Odd (q i))) := by
  refine ⟨⟨fun ⟨Ψ, hΨ⟩ => (step6_dimension_dichotomy hD hΨ).1, fun hcond => ?_⟩,
    fun Ψ hΨ => (step6_dimension_dichotomy hD hΨ).2⟩
  cases isF with
  | true =>
    rcases hcond with ⟨k, hk, hDk⟩
    exact ag32_converse_state hk hDk
  | false =>
    exact r8_converse_state hD hcond

/-- Embed player subset `T : Finset (Fin 7)` into `Fin 8` as `{p.succ | p ∈ T}`. -/
def embedPlayers8 (T : Finset (Fin 7)) : Finset (Fin 8) :=
  T.image Fin.succ

/-- An ideal quantum secret sharing scheme (pure or mixed) on `(ℂ^D)^{⊗ 8}` (secret `0 = R`,
seven shares `1..7 = A..Z`, all of local dimension `D`) for `Γ_F` (`isF = true`) or `Γ_NF`
(`isF = false`). Note `S({v}) ≤ log D` is automatic on `(ℂ^D)^{⊗ 8}`. -/
def IsIdealQSSScheme (isF : Bool) (D : ℕ)
    (ρ : Matrix (Fin 8 → Fin D) (Fin 8 → Fin D) ℂ) : Prop :=
  Quantum.IsDensityMatrix ρ ∧
  Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) ρ {0}) = Real.log (D : ℝ) ∧
  ∀ T : Finset (Fin 7), T.Nonempty →
    Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) ρ {0}) +
      Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) ρ (embedPlayers8 T)) -
      Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) ρ (insert 0 (embedPlayers8 T))) =
    if isAuthCase isF (playerMask7 T) = true then 2 * Real.log (D : ℝ) else 0

private def fanoLineForPlayer : Fin 7 → Finset (Fin 7)
  | 0 => {0, 1, 3}
  | 1 => {0, 1, 3}
  | 2 => {0, 2, 4}
  | 3 => {0, 1, 3}
  | 4 => {0, 2, 4}
  | 5 => {1, 2, 5}
  | 6 => {0, 5, 6}

private lemma fanoLineForPlayer_spec :
    (∀ p : Fin 7, p ∈ fanoLineForPlayer p) ∧
    (∀ (isF : Bool) (p : Fin 7), isAuthCase isF (playerMask7 (fanoLineForPlayer p)) = true) ∧
    (∀ (isF : Bool) (p : Fin 7), isAuthCase isF (playerMask7 ((fanoLineForPlayer p).erase p)) = false) ∧
    (∀ p : Fin 7, ((fanoLineForPlayer p).erase p).Nonempty) := by
  decide

private lemma matroidRank8_access_diff (isF : Bool) (T : Finset (Fin 7)) (hT : T.Nonempty) :
    matroidRank8 isF (insert 0 (embedPlayers8 T)) =
      matroidRank8 isF (embedPlayers8 T) + if isAuthCase isF (playerMask7 T) = true then 0 else 1 := by
  let t := playerMask7 T
  have ht_lt : t < 128 := by
    dsimp only [t, playerMask7]
    have hle := Finset.sum_le_sum_of_subset (f := fun p : Fin 7 => pow28 p.val) (Finset.subset_univ T)
    have hu : (∑ p : Fin 7, pow28 p.val) = 127 := by decide
    omega
  have ht_pos : 0 < t := by
    rcases hT with ⟨p, hp⟩
    have hle : pow28 p.val ≤ t :=
      Finset.single_le_sum (f := fun q : Fin 7 => pow28 q.val) (fun _ _ => Nat.zero_le _) hp
    have hpos : ∀ q : Fin 7, 0 < pow28 q.val := by decide
    exact lt_of_lt_of_le (hpos p) hle
  have hmaskT : maskPlayers7 t = T := by
    have h1 := maskToFinset8_finsetToMask8 (T.image Fin.castSucc)
    ext p
    have hm : finsetToMask8 (T.image Fin.castSucc) = t := by
      dsimp only [finsetToMask8, t, playerMask7]
      rw [Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
      rfl
    rw [hm] at h1
    have hiff : p.castSucc ∈ maskToFinset8 t ↔ p.castSucc ∈ T.image Fin.castSucc := by rw [h1]
    have hinj : ∀ a b : Fin 7, a.castSucc = b.castSucc → a = b := fun _ _ h => Fin.castSucc_injective 7 h
    simp only [maskPlayers7, maskToFinset8, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image] at hiff ⊢
    constructor
    · intro hp; rcases hiff.mp hp with ⟨q, hq, hqp⟩; rw [← hinj q p hqp]; exact hq
    · intro hp; exact hiff.mpr ⟨p, hp, rfl⟩
  have hcheck : ∀ (b : Bool) (k : Fin 128), 0 < k.val →
      matroidRank8 b (insert 0 (embedPlayers8 (maskPlayers7 k.val))) =
        matroidRank8 b (embedPlayers8 (maskPlayers7 k.val)) +
          if isAuthCase b k.val = true then 0 else 1 := by
    intro b k hk
    cases b
    · have h1 : ∀ m : Fin 64, 0 < m.val →
          matroidRank8 false (insert 0 (embedPlayers8 (maskPlayers7 m.val))) =
            matroidRank8 false (embedPlayers8 (maskPlayers7 m.val)) +
              if isAuthCase false m.val = true then 0 else 1 := by decide
      have h2 : ∀ m : Fin 64,
          matroidRank8 false (insert 0 (embedPlayers8 (maskPlayers7 (m.val + 64)))) =
            matroidRank8 false (embedPlayers8 (maskPlayers7 (m.val + 64))) +
              if isAuthCase false (m.val + 64) = true then 0 else 1 := by decide
      by_cases hlt : k.val < 64
      · exact h1 ⟨k.val, hlt⟩ hk
      · simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hlt)] using h2 ⟨k.val - 64, by omega⟩
    · have h1 : ∀ m : Fin 64, 0 < m.val →
          matroidRank8 true (insert 0 (embedPlayers8 (maskPlayers7 m.val))) =
            matroidRank8 true (embedPlayers8 (maskPlayers7 m.val)) +
              if isAuthCase true m.val = true then 0 else 1 := by decide
      have h2 : ∀ m : Fin 64,
          matroidRank8 true (insert 0 (embedPlayers8 (maskPlayers7 (m.val + 64)))) =
            matroidRank8 true (embedPlayers8 (maskPlayers7 (m.val + 64))) +
              if isAuthCase true (m.val + 64) = true then 0 else 1 := by decide
      by_cases hlt : k.val < 64
      · exact h1 ⟨k.val, hlt⟩ hk
      · simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hlt)] using h2 ⟨k.val - 64, by omega⟩
  have hres := hcheck isF ⟨t, ht_lt⟩ ht_pos
  simpa [hmaskT, t] using hres

/-- **M1 Theorem 1 (Ideal QSS Rigidity, `r4_cost.tex` Theorem 1, `appK_qss.tex` L245-279)**:
For every `D ≥ 2`:
1. An ideal quantum secret sharing scheme (pure or mixed) on `(ℂ^D)^{⊗ 8}` exists for `Γ_F`
   if and only if `D = 2^k` (`k ≥ 1`), and for `Γ_NF` if and only if `Odd D`.
2. Every such scheme `ρ` is forced to be pure (`ρ = pureDensity Ψ`) with exact matroid entropies
   `HasMatroidEntropies isF D Ψ` and is locally unitarily equivalent to a multi-qudit Weyl
   stabilizer state (of qubits for `Γ_F` and of odd prime-power qudits for `Γ_NF`). -/
theorem thm1_ideal_qss_rigidity (isF : Bool) {D : ℕ} (hD : 2 ≤ D) :
    ((∃ ρ : Matrix (Fin 8 → Fin D) (Fin 8 → Fin D) ℂ, IsIdealQSSScheme isF D ρ) ↔
      (if isF then ∃ k : ℕ, 1 ≤ k ∧ D = 2 ^ k else Odd D)) ∧
    (∀ ρ : Matrix (Fin 8 → Fin D) (Fin 8 → Fin D) ℂ, IsIdealQSSScheme isF D ρ →
      ∃ Ψ : (Fin 8 → Fin D) → ℂ,
        ρ = Quantum.pureDensity Ψ ∧
        HasMatroidEntropies isF D Ψ ∧
        IsLocalUnitaryWeylStabilizerState D Ψ
          (fun _ q => if isF then ∀ i, q i = 2 else ∀ i, Odd (q i))) := by
  have hD0 : 0 < D := by omega
  have hlogD_pos : (0 : ℝ) < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have h2log_pos : (0 : ℝ) < 2 * Real.log (D : ℝ) := by linarith
  have hfwd : ∀ ρ : Matrix (Fin 8 → Fin D) (Fin 8 → Fin D) ℂ, IsIdealQSSScheme isF D ρ →
      ∃ Ψ : (Fin 8 → Fin D) → ℂ,
        ρ = Quantum.pureDensity Ψ ∧
        HasMatroidEntropies isF D Ψ ∧
        IsLocalUnitaryWeylStabilizerState D Ψ
          (fun _ q => if isF then ∀ i, q i = 2 else ∀ i, Odd (q i)) := by
    intro ρ ⟨hρ, hS0, hacc⟩
    let h_lift : Polymatroid 8 := Quantum.quantumLiftPolymatroid (d := fun _ => D) (fun _ => hD0) hρ
    let g : Polymatroid 8 :=
      { val := fun X => (2 * Real.log (D : ℝ))⁻¹ * h_lift.val X
        empty_zero := by rw [h_lift.empty_zero, mul_zero]
        mono := fun hXY => mul_le_mul_of_nonneg_left (h_lift.mono hXY) (inv_nonneg.mpr h2log_pos.le)
        submod := fun X Y => by have := h_lift.submod X Y; nlinarith [inv_nonneg.mpr h2log_pos.le] }
    have hsing_le : ∀ v : Fin 8,
        Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) ρ {v}) ≤ Real.log (D : ℝ) := by
      intro v
      have hcard : Fintype.card (Quantum.SubCfg (fun _ : Fin 8 => D) {v}) = D := by
        rw [Fintype.card_pi]; simp
      let _ : Nonempty (Quantum.SubCfg (fun _ : Fin 8 => D) {v}) := ⟨fun _ => ⟨0, hD0⟩⟩
      have hle := Quantum.vnEntropy_le_log_card (Quantum.marginal_isDensityMatrix hρ {v})
      rwa [hcard] at hle
    have h0_notMem : ∀ T : Finset (Fin 7), (0 : Fin 8) ∉ embedPlayers8 T := by
      intro T hm; rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩; exact Fin.succ_ne_zero q hq
    have h_lift_acc : ∀ T : Finset (Fin 7), T.Nonempty →
        h_lift.val (insert 0 (embedPlayers8 T)) - h_lift.val (embedPlayers8 T) =
          if isAuthCase isF (playerMask7 T) = true then 0 else 2 * Real.log (D : ℝ) := by
      intro T hT
      have ha := hacc T hT
      dsimp only [h_lift, Quantum.quantumLiftPolymatroid]
      rw [Finset.sum_insert (h0_notMem T)]
      rw [hS0] at ha ⊢
      split_ifs at ha ⊢ <;> linarith
    -- Force `S({p.succ}) = log D` for every player `p : Fin 7`:
    have hSp : ∀ p : Fin 7,
        Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) ρ {p.succ}) = Real.log (D : ℝ) := by
      intro p
      let L := fanoLineForPlayer p
      let K := L.erase p
      have hpL : p ∈ L := fanoLineForPlayer_spec.1 p
      have hL_auth : isAuthCase isF (playerMask7 L) = true := fanoLineForPlayer_spec.2.1 isF p
      have hK_unauth : isAuthCase isF (playerMask7 K) = false := fanoLineForPlayer_spec.2.2.1 isF p
      have hK_ne : K.Nonempty := fanoLineForPlayer_spec.2.2.2 p
      have hL_ne : L.Nonempty := ⟨p, hpL⟩
      have h0L := h_lift_acc L hL_ne; simp only [hL_auth, ↓reduceIte] at h0L
      have h0K := h_lift_acc K hK_ne; simp only [hK_unauth, Bool.false_eq_true, ↓reduceIte] at h0K
      have hmono : h_lift.val (insert 0 (embedPlayers8 K)) ≤ h_lift.val (insert 0 (embedPlayers8 L)) :=
        h_lift.mono (Finset.insert_subset_insert 0 (Finset.image_subset_image (Finset.erase_subset p L)))
      have hunion : embedPlayers8 K ∪ {p.succ} = embedPlayers8 L := by
        ext x; simp only [embedPlayers8, K, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (⟨q, ⟨_, hqL⟩, rfl⟩ | rfl)
          · exact ⟨q, hqL, rfl⟩
          · exact ⟨p, hpL, rfl⟩
        · rintro ⟨q, hqL, rfl⟩
          by_cases hqp : q = p
          · subst hqp; right; rfl
          · left; exact ⟨q, ⟨hqp, hqL⟩, rfl⟩
      have hsub : h_lift.val (embedPlayers8 L) ≤ h_lift.val (embedPlayers8 K) + h_lift.val {p.succ} := by
        rw [← hunion]; exact h_lift.subadd (embedPlayers8 K) {p.succ}
      have hsing_p : h_lift.val {p.succ} =
          2 * Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) ρ {p.succ}) := by
        dsimp only [h_lift, Quantum.quantumLiftPolymatroid]; rw [Finset.sum_singleton]; ring
      have hle := hsing_le p.succ
      linarith
    have hSv : ∀ v : Fin 8,
        Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) ρ {v}) = Real.log (D : ℝ) := by
      intro v
      refine Fin.cases hS0 hSp v
    have hg_hyp : IdealQSSPolymatroidHyp isF g := by
      refine ⟨fun i => ?_, fun T hT => ?_⟩
      · dsimp only [g, h_lift, Quantum.quantumLiftPolymatroid]
        rw [Finset.sum_singleton, hSv i]
        field_simp [hlogD_pos.ne']
        norm_num
      · change (2 * Real.log (D : ℝ))⁻¹ * h_lift.val (insert 0 (embedPlayers8 T)) -
          (2 * Real.log (D : ℝ))⁻¹ * h_lift.val (embedPlayers8 T) = _
        rw [← mul_sub, h_lift_acc T hT]
        split_ifs
        · ring
        · exact inv_mul_cancel₀ h2log_pos.ne'
    have hg_eq : ∀ X : Finset (Fin 8), g.val X = (matroidRank8 isF X : ℝ) := by
      cases isF with
      | true => exact lemma10_3_forcing_ag32 hg_hyp
      | false => exact lemma10_3_forcing_r8 hg_hyp
    have hS_all : ∀ X : Finset (Fin 8),
        Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) ρ X) =
          (2 * (matroidRank8 isF X : ℝ) - (X.card : ℝ)) * Real.log (D : ℝ) := by
      intro X
      have hX := hg_eq X
      dsimp only [g, h_lift, Quantum.quantumLiftPolymatroid] at hX
      have hsumX : ∑ i ∈ X, Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) ρ {i}) =
          (X.card : ℝ) * Real.log (D : ℝ) := by
        rw [Finset.sum_congr rfl fun i _ => hSv i, Finset.sum_const, nsmul_eq_mul]
      rw [hsumX] at hX
      have hmul := congrArg (fun t => (2 * Real.log (D : ℝ)) * t) hX
      rw [← mul_assoc, mul_inv_cancel₀ h2log_pos.ne', one_mul] at hmul
      linarith
    have hS_univ : Quantum.vnEntropy ρ = 0 := by
      rw [← Quantum.vnEntropy_marginal_univ (d := fun _ : Fin 8 => D) ρ, hS_all Finset.univ]
      have hrU : matroidRank8 isF Finset.univ = 4 := by
        cases isF <;> simp [matroidRank8, Layer3.ag32Rank, Layer3.r8Rank]
      rw [hrU, Finset.card_univ, Fintype.card_fin]
      norm_num
    rcases Quantum.exists_pureDensity_of_vnEntropy_eq_zero hρ hS_univ with ⟨Ψ, hΨ_unit, hρ_eq⟩
    have hmat : HasMatroidEntropies isF D Ψ := ⟨hΨ_unit, fun X => hρ_eq ▸ hS_all X⟩
    exact ⟨Ψ, hρ_eq, hmat, (thm1_entropic_rigidity isF hD).2 Ψ hmat⟩
  refine ⟨⟨fun ⟨ρ, hqss⟩ => ?_, fun hcond => ?_⟩, hfwd⟩
  · rcases hfwd ρ hqss with ⟨Ψ, _, hmat, _⟩
    exact (thm1_entropic_rigidity isF hD).1.mp ⟨Ψ, hmat⟩
  · rcases (thm1_entropic_rigidity isF hD).1.mpr hcond with ⟨Ψ, hmat⟩
    refine ⟨Quantum.pureDensity Ψ, Quantum.pureDensity_isDensityMatrix hmat.1, ?_, ?_⟩
    · rw [hmat.2 {0}]
      have hr0 : matroidRank8 isF {0} = 1 := by cases isF <;> rfl
      rw [hr0, Finset.card_singleton]; norm_num
    · intro T hT
      have h0T : (0 : Fin 8) ∉ embedPlayers8 T := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩; exact Fin.succ_ne_zero q hq
      rw [hmat.2 {0}, hmat.2 (embedPlayers8 T), hmat.2 (insert 0 (embedPlayers8 T)),
          Finset.card_singleton, Finset.card_insert_of_notMem h0T, matroidRank8_access_diff isF T hT]
      have hr0 : matroidRank8 isF {0} = 1 := by cases isF <;> rfl
      rw [hr0]
      split_ifs <;> (push_cast; ring)

/-! ### Physical CPTP Erasure-Correcting Codes (`thm1_erasure_code_rigidity`) -/

/-- The 8-party Bell-purified reference-code vector `(1/√D) ∑_r |r⟩_0 ⊗ (V_enc |r⟩)` for an
encoding matrix `V_enc : Matrix (Fin 7 → Fin D) (Fin D) ℂ`. -/
noncomputable def bellCodeVec {D : ℕ} (V_enc : Matrix (Fin 7 → Fin D) (Fin D) ℂ) :
    (Fin 8 → Fin D) → ℂ :=
  fun x => ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * V_enc (fun p => x p.succ) (x 0)

/-- Lift a physical recovery Kraus operator acting on surviving shares `embedPlayers8 T`
trivially on reference register `0 : Fin 8`. -/
def liftKrausR {D : ℕ} {T : Finset (Fin 7)}
    (K : Matrix (Fin 7 → Fin D) (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 T)) ℂ) :
    Matrix (Fin 8 → Fin D)
      (Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 T))) ℂ :=
  Matrix.of fun x y =>
    if x 0 = y ⟨0, Finset.mem_insert_self 0 _⟩ then
      K (fun p => x p.succ) (fun p => y ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
    else 0

/-- A 7-qudit quantum erasure-correcting code encoding 1 qudit of dimension `D` into 7 qudits
of dimension `D` that corrects the erasure of every unauthorized subset `E` of `Γ_F`
(`isF = true`) or `Γ_NF` (`isF = false`) via a physical CPTP Kraus recovery channel on `Eᶜ`. -/
def IsErasureCode7 (isF : Bool) (D : ℕ) (V_enc : Matrix (Fin 7 → Fin D) (Fin D) ℂ) : Prop :=
  V_encᴴ * V_enc = 1 ∧
  ∀ E : Finset (Fin 7), isAuthCase isF (playerMask7 E) = false →
    ∃ (m : ℕ) (K : Fin m → Matrix (Fin 7 → Fin D)
        (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ)) ℂ),
      (∑ a : Fin m, (K a)ᴴ * K a = 1) ∧
      (∑ a : Fin m,
        liftKrausR (K a) *
          Quantum.marginal (d := fun _ : Fin 8 => D)
            (Quantum.pureDensity (bellCodeVec V_enc)) (insert 0 (embedPlayers8 Eᶜ)) *
          (liftKrausR (K a))ᴴ =
        Quantum.pureDensity (bellCodeVec V_enc))

private lemma bellCodeVec_isUnitVec {D : ℕ} (hD : 2 ≤ D)
    {V_enc : Matrix (Fin 7 → Fin D) (Fin D) ℂ} (hiso : V_encᴴ * V_enc = 1) :
    Quantum.IsUnitVec (bellCodeVec V_enc) := by
  have hD0 : 0 < D := by omega
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD0.ne'
  have hsqD : ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ = (D : ℂ)⁻¹ := by
    rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg D)
  have hstar_sqrt : star (Real.sqrt (D : ℝ) : ℂ) = (Real.sqrt (D : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  let eCons : (Fin D × (Fin 7 → Fin D)) ≃ (Fin 8 → Fin D) :=
    { toFun := fun p v => Fin.cases p.1 p.2 v
      invFun := fun x => (x 0, fun p => x p.succ)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
      right_inv := fun x => by funext v; refine Fin.cases rfl (fun _ => rfl) v }
  unfold Quantum.IsUnitVec
  rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
  have hrow : ∀ r : Fin D,
      ∑ x : Fin 7 → Fin D, star (bellCodeVec V_enc (eCons (r, x))) * bellCodeVec V_enc (eCons (r, x)) =
      (D : ℂ)⁻¹ := fun r => by
    have hterm : ∀ x : Fin 7 → Fin D,
        star (bellCodeVec V_enc (eCons (r, x))) * bellCodeVec V_enc (eCons (r, x)) =
        (D : ℂ)⁻¹ * (star (V_enc x r) * V_enc x r) := fun x => by
      simp only [bellCodeVec, eCons, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ,
        star_mul, star_inv₀, hstar_sqrt]
      calc star (V_enc x r) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * (((Real.sqrt (D : ℝ) : ℂ))⁻¹ * V_enc x r)
          = (((Real.sqrt (D : ℝ) : ℂ))⁻¹ * ((Real.sqrt (D : ℝ) : ℂ))⁻¹) * (star (V_enc x r) * V_enc x r) := by ring
        _ = (D : ℂ)⁻¹ * (star (V_enc x r) * V_enc x r) := by rw [hsqD]
    simp_rw [hterm, ← Finset.mul_sum]
    have hiso_r := congrFun (congrFun hiso r) r
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hiso_r
    rw [hiso_r, mul_one]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hD_ne]

private lemma vnEntropy_maxMix_tensor {D : ℕ} (hD : 2 ≤ D) {γ : Type*} [Fintype γ] [DecidableEq γ]
    {σ : Matrix γ γ ℂ} (hσ : Quantum.IsDensityMatrix σ) :
    Quantum.vnEntropy ((D : ℂ)⁻¹ • Quantum.embedRight (α := Fin D) σ) =
      Real.log (D : ℝ) + Quantum.vnEntropy σ := by
  have hD0 : 0 < D := by omega
  have hDR_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD0
  let B : Matrix (Fin D × γ) (Fin D × γ) ℂ := (D : ℂ)⁻¹ • Quantum.embedRight (α := Fin D) σ
  let U : Matrix γ γ ℂ := hσ.1.isHermitian.eigenvectorUnitary
  have hU_L : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hσ.1.isHermitian.eigenvectorUnitary.2
  have hU_R : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hσ.1.isHermitian.eigenvectorUnitary.2
  let Vm : Matrix (Fin D × γ) (Fin D × γ) ℂ := Quantum.embedRight (α := Fin D) U
  have hVm_mem : Vm ∈ Matrix.unitaryGroup (Fin D × γ) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext ⟨r1, c1⟩ ⟨r2, c2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vm, Quantum.embedRight, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hr : r1 = r2
    · subst hr
      rw [Finset.sum_eq_single r1]
      · simp only [↓reduceIte, true_and]
        have h := congrFun (congrFun hU_L c1) c2
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      · intro r _ hne; refine Finset.sum_eq_zero fun k _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ r1) hm
    · simp only [hr, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : r = r1
      · subst h1; simp [hr]
      · simp [h1]
  let V : Matrix.unitaryGroup (Fin D × γ) ℂ := ⟨Vm, hVm_mem⟩
  let μ : Fin D × γ → ℝ := fun p => (D : ℝ)⁻¹ * hσ.1.isHermitian.eigenvalues p.2
  have hσ_sp : σ = U * Matrix.diagonal (fun k => (hσ.1.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hσ.1.isHermitian.spectral_theorem
  have hdiag : B = (V : Matrix (Fin D × γ) (Fin D × γ) ℂ) *
      Matrix.diagonal (fun p => (μ p : ℂ)) * (V : Matrix (Fin D × γ) (Fin D × γ) ℂ)ᴴ := by
    ext ⟨r1, c1⟩ ⟨r2, c2⟩
    simp only [B, Matrix.smul_apply, smul_eq_mul, Quantum.embedRight, Matrix.of_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, V, Vm,
      Fintype.sum_prod_type, μ]
    by_cases hr : r1 = r2
    · subst hr
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r1]
      · trans (D : ℂ)⁻¹ * (U * Matrix.diagonal (fun k => (hσ.1.isHermitian.eigenvalues k : ℂ)) * Uᴴ) c1 c2
        · rw [← hσ_sp]
        · simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single r1]
          · rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
            · simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]; ring
            · intro j _ hjk; simp [hjk]
            · intro hm; exact absurd (Finset.mem_univ k) hm
            · intro j _ hjk; simp [hjk]
            · intro hm; exact absurd (Finset.mem_univ k) hm
          · intro r _ hne; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ r1) hm
      · intro r _ hne; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ r1) hm
    · simp only [hr, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h2 : r2 = r
      · subst h2
        have hsum0 : (∑ a : Fin D, ∑ b : γ,
            (if r1 = a then U c1 b else 0) * (if (a, b) = (r2, k) then ↑((↑D)⁻¹ * hσ.1.isHermitian.eigenvalues b) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases ha : r1 = a
          · subst ha; simp [hr]
          · simp [ha]
        rw [hsum0, zero_mul]
      · simp [h2]
  have hB_herm : B.IsHermitian := by
    rw [Matrix.IsHermitian, hdiag, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have hdc : Matrix.diagonal (star fun p : Fin D × γ => (μ p : ℂ)) = Matrix.diagonal (fun p => (μ p : ℂ)) := by
      ext p q; by_cases h : p = q <;> simp [h]
    rw [hdc, Matrix.mul_assoc]
  have hcfc := Quantum.isHermitian_cfc_eq_of_unitary_diag hB_herm V μ hdiag Real.negMulLog
  have htr1 : (hB_herm.cfc Real.negMulLog).trace = ∑ p : Fin D × γ, (Real.negMulLog (hB_herm.eigenvalues p) : ℂ) := by
    unfold Matrix.IsHermitian.cfc
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hUL : (hB_herm.eigenvectorUnitary : Matrix (Fin D × γ) (Fin D × γ) ℂ)ᴴ *
        (hB_herm.eigenvectorUnitary : Matrix (Fin D × γ) (Fin D × γ) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hB_herm.eigenvectorUnitary.2
    rw [Matrix.trace_mul_cycle, hUL, Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  have htr2 : (hB_herm.cfc Real.negMulLog).trace = ∑ p : Fin D × γ, (Real.negMulLog (μ p) : ℂ) := by
    have hVL : (V : Matrix (Fin D × γ) (Fin D × γ) ℂ)ᴴ * (V : Matrix (Fin D × γ) (Fin D × γ) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
    rw [hcfc, Matrix.trace_mul_cycle, hVL, Matrix.one_mul, Matrix.trace_diagonal]
  have hve : Quantum.vnEntropy B = ∑ p : Fin D × γ, Real.negMulLog (μ p) := by
    rw [Quantum.vnEntropy_eq hB_herm]
    have hre := congrArg Complex.re (htr1.symm.trans htr2)
    simpa using hre
  rw [hve, Fintype.sum_prod_type]
  have hpt : ∀ k : γ, Real.negMulLog ((D : ℝ)⁻¹ * hσ.1.isHermitian.eigenvalues k) =
      (D : ℝ)⁻¹ * (Real.negMulLog (hσ.1.isHermitian.eigenvalues k) +
        hσ.1.isHermitian.eigenvalues k * Real.log (D : ℝ)) := fun k => by
    have hnn := hσ.1.eigenvalues_nonneg k
    unfold Real.negMulLog
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_mul (inv_ne_zero hDR_pos.ne') hpos.ne', Real.log_inv]; ring
  dsimp only [μ]
  simp_rw [hpt, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hDR_pos.ne', one_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      Quantum.sum_eigenvalues_eq_one hσ, one_mul, Quantum.vnEntropy_eq hσ.1.isHermitian, add_comm]

private lemma isAuthCase_compl_selfDual (isF : Bool) (T : Finset (Fin 7)) :
    isAuthCase isF (playerMask7 Tᶜ) = !isAuthCase isF (playerMask7 T) := by
  let t := playerMask7 T
  have ht_lt : t < 128 := by
    dsimp only [t, playerMask7]
    have hle := Finset.sum_le_sum_of_subset (f := fun p : Fin 7 => pow28 p.val) (Finset.subset_univ T)
    have hu : (∑ p : Fin 7, pow28 p.val) = 127 := by decide
    omega
  have hcompl_mask : playerMask7 Tᶜ = 127 - t := by
    have hsum : playerMask7 T + playerMask7 Tᶜ = 127 := by
      dsimp only [playerMask7]
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      decide
    omega
  rw [hcompl_mask]
  have hchk : ∀ (b : Bool) (k : Fin 128), isAuthCase b (127 - k.val) = !isAuthCase b k.val := by decide
  exact hchk isF ⟨t, ht_lt⟩

private lemma compl_insert_embedPlayers8 (E : Finset (Fin 7)) :
    (insert 0 (embedPlayers8 Eᶜ))ᶜ = embedPlayers8 E := by
  ext v; refine Fin.cases ?_ (fun p => ?_) v
  · simp [embedPlayers8]
  · simp only [Finset.mem_compl, Finset.mem_insert, Fin.succ_ne_zero, false_or, embedPlayers8,
      Finset.mem_image]
    constructor
    · intro h; refine ⟨p, ?_, rfl⟩
      by_contra hpE
      exact h ⟨p, hpE, rfl⟩
    · rintro ⟨q, hqE, hqp⟩ ⟨q', hq'Ec, hq'p⟩
      have h1 : q = p := Fin.succ_injective _ hqp
      have h2 : q' = p := Fin.succ_injective _ hq'p
      subst h1; subst h2; exact hq'Ec hqE

private lemma erasure_code_fwd (isF : Bool) {D : ℕ} (hD : 2 ≤ D)
    (V_enc : Matrix (Fin 7 → Fin D) (Fin D) ℂ) (hcode : IsErasureCode7 isF D V_enc) :
    HasMatroidEntropies isF D (bellCodeVec V_enc) ∧
    IsLocalUnitaryWeylStabilizerState D (bellCodeVec V_enc)
      (fun _ q => if isF then ∀ i, q i = 2 else ∀ i, Odd (q i)) := by
  classical
  have hD0 : 0 < D := by omega
  have hDR_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD0
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD0.ne'
  have hsqD : ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ = (D : ℂ)⁻¹ := by
    rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg D)
  have hstar_sqrt : star (Real.sqrt (D : ℝ) : ℂ) = (Real.sqrt (D : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hcompl_ins := compl_insert_embedPlayers8
  rcases hcode with ⟨hiso, hrec⟩
  let Ψ := bellCodeVec V_enc
  have hΨ_unit : Quantum.IsUnitVec Ψ := bellCodeVec_isUnitVec hD hiso
  have hρ_dm : Quantum.IsDensityMatrix (Quantum.pureDensity Ψ) := Quantum.pureDensity_isDensityMatrix hΨ_unit
  -- Reference marginal `ρ_{0} = D⁻¹ • 1`, so `S({0}) = log D`:
  have hS0 : Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) {0}) =
      Real.log (D : ℝ) := by
    let e0 : Quantum.SubCfg (fun _ : Fin 8 => D) {0} ≃ Fin D :=
      { toFun := fun u => u ⟨0, Finset.mem_singleton_self 0⟩
        invFun := fun r _ => r
        left_inv := fun u => by
          funext ⟨i, hi⟩; have hi0 : i = 0 := Finset.mem_singleton.mp hi; subst hi0; rfl
        right_inv := fun _ => rfl }
    let e0c : Quantum.SubCfg (fun _ : Fin 8 => D) ({0} : Finset (Fin 8))ᶜ ≃ (Fin 7 → Fin D) :=
      { toFun := fun w p => w ⟨p.succ, by simp⟩
        invFun := fun x ⟨v, hv⟩ => x (v.pred (by simpa using hv))
        left_inv := fun w => by
          funext ⟨v, hv⟩
          have hv0 : v ≠ 0 := by simpa using hv
          exact congrArg w (Subtype.ext (Fin.succ_pred v hv0))
        right_inv := fun x => by funext p; simp }
    have hm0 : Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) {0} =
        Matrix.reindex e0.symm e0.symm ((D : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ)) := by
      ext u1 u2
      simp only [Quantum.marginal, Quantum.ptraceRight, Quantum.pureDensity, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.mergeEquiv, Equiv.symm_symm,
        Equiv.coe_fn_mk, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, e0]
      rw [← Equiv.sum_comp e0c.symm]
      have hterm : ∀ x : Fin 7 → Fin D,
          Ψ (Quantum.mergeCfg {0} u1 (e0c.symm x)) * star (Ψ (Quantum.mergeCfg {0} u2 (e0c.symm x))) =
          (D : ℂ)⁻¹ * (star (V_enc x (u2 ⟨0, Finset.mem_singleton_self 0⟩)) *
            V_enc x (u1 ⟨0, Finset.mem_singleton_self 0⟩)) := fun x => by
        have h1 : ∀ u : Quantum.SubCfg (fun _ : Fin 8 => D) {0},
            (fun p : Fin 7 => Quantum.mergeCfg {0} u (e0c.symm x) p.succ) = x := fun u => by
          funext p; simp [Quantum.mergeCfg, e0c]
        have h2 : ∀ u : Quantum.SubCfg (fun _ : Fin 8 => D) {0},
            Quantum.mergeCfg {0} u (e0c.symm x) 0 = u ⟨0, Finset.mem_singleton_self 0⟩ := fun u => by
          simp [Quantum.mergeCfg]
        simp only [Ψ, bellCodeVec, h1, h2, star_mul, star_inv₀, hstar_sqrt]
        calc ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * V_enc x (u1 ⟨0, Finset.mem_singleton_self 0⟩) *
              (star (V_enc x (u2 ⟨0, Finset.mem_singleton_self 0⟩)) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹)
            = (((Real.sqrt (D : ℝ) : ℂ))⁻¹ * ((Real.sqrt (D : ℝ) : ℂ))⁻¹) *
                (star (V_enc x (u2 ⟨0, Finset.mem_singleton_self 0⟩)) *
                  V_enc x (u1 ⟨0, Finset.mem_singleton_self 0⟩)) := by ring
          _ = (D : ℂ)⁻¹ * (star (V_enc x (u2 ⟨0, Finset.mem_singleton_self 0⟩)) *
                V_enc x (u1 ⟨0, Finset.mem_singleton_self 0⟩)) := by rw [hsqD]
      simp_rw [hterm, ← Finset.mul_sum]
      have hiso_e := congrFun (congrFun hiso (u2 ⟨0, Finset.mem_singleton_self 0⟩))
        (u1 ⟨0, Finset.mem_singleton_self 0⟩)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hiso_e
      rw [hiso_e]
      by_cases h : u1 ⟨0, Finset.mem_singleton_self 0⟩ = u2 ⟨0, Finset.mem_singleton_self 0⟩ <;> simp [h, eq_comm]
    rw [hm0, Quantum.vnEntropy_reindex]
    have hdm : Quantum.IsDensityMatrix ((D : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ)) := by
      have := Quantum.marginal_isDensityMatrix hρ_dm {0}
      rw [hm0] at this
      exact ⟨Quantum.posSemidef_reindex e0 this.1 |> fun h => by simpa [Matrix.reindex_apply] using h,
             by rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hD_ne]⟩
    have hsq : ((D : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ)) * ((D : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ)) =
        (((D : ℝ)⁻¹ : ℝ) : ℂ) • ((D : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]; push_cast; rfl
    rw [Quantum.vnEntropy_of_sq_eq hdm (inv_pos.mpr hDR_pos) hsq, Real.log_inv, neg_neg]
  -- Decoupling on every unauthorized `E`: `S({0} ∪ E_8) = log D + S(E_8)`:
  have hdecouple : ∀ E : Finset (Fin 7), isAuthCase isF (playerMask7 E) = false →
      Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ)
        (insert 0 (embedPlayers8 E))) =
      Real.log (D : ℝ) +
        Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ)
          (embedPlayers8 E)) := by
    intro E hE_unauth
    rcases hrec E hE_unauth with ⟨m, K, hK_tp, hK_rec⟩
    let Y := insert 0 (embedPlayers8 Eᶜ)
    let ψ : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ → (Quantum.SubCfg (fun _ : Fin 8 => D) Y → ℂ) :=
      fun w y => Ψ (Quantum.mergeCfg Y y w)
    have hmarg_sum : Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) Y =
        ∑ w : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ, Quantum.pureDensity (ψ w) := by
      ext y1 y2
      simp [Quantum.marginal, Quantum.ptraceRight, Quantum.pureDensity, Quantum.mergeEquiv, ψ,
        Matrix.sum_apply]
    have hrec_sum : ∑ a : Fin m, ∑ w : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ,
        Quantum.pureDensity (liftKrausR (K a) *ᵥ ψ w) = Quantum.pureDensity Ψ := by
      rw [← hK_rec, hmarg_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      ext x1 x2
      simp only [Matrix.mul_apply, Quantum.pureDensity, Matrix.of_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct, star_sum, star_mul]
      trans ∑ y1, ∑ y2, liftKrausR (K a) x1 y1 * (ψ w y1 * star (ψ w y2)) * star (liftKrausR (K a) x2 y2)
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y2 _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y2 _ => by rw [Finset.sum_mul]
    -- Every `liftKrausR (K a) *ᵥ ψ w` is a scalar multiple `c a w • Ψ`:
    let c : Fin m → Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ → ℂ :=
      fun a w => star Ψ ⬝ᵥ (liftKrausR (K a) *ᵥ ψ w)
    have hcollin : ∀ (a : Fin m) (w : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ),
        liftKrausR (K a) *ᵥ ψ w = c a w • Ψ := by
      intro a w
      let v := liftKrausR (K a) *ᵥ ψ w
      let φ := v - c a w • Ψ
      have hΨφ : star Ψ ⬝ᵥ φ = 0 := by
        simp only [φ, dotProduct_sub, dotProduct_smul, smul_eq_mul, c]
        have h1 : star Ψ ⬝ᵥ Ψ = 1 := hΨ_unit
        rw [h1, mul_one, sub_self]
      have hφΨ : star φ ⬝ᵥ Ψ = 0 := by
        have hst : star (star Ψ ⬝ᵥ φ) = star φ ⬝ᵥ Ψ := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
        rw [← hst, hΨφ, star_zero]
      have hquad0 : (star φ ⬝ᵥ (Quantum.pureDensity Ψ *ᵥ φ)).re = 0 := by
        have hmul : Quantum.pureDensity Ψ *ᵥ φ = (star Ψ ⬝ᵥ φ) • Ψ := by
          funext x; simp only [Matrix.mulVec, dotProduct, Quantum.pureDensity, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul, Pi.star_apply]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [hmul, hΨφ, zero_smul, dotProduct_zero, Complex.zero_re]
      rw [← hrec_sum] at hquad0
      have hterm_nn : ∀ (a' : Fin m) (w' : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ),
          0 ≤ (star φ ⬝ᵥ (Quantum.pureDensity (liftKrausR (K a') *ᵥ ψ w') *ᵥ φ)).re := fun a' w' => by
        have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (Quantum.pureDensity_posSemidef (liftKrausR (K a') *ᵥ ψ w'))).2 φ
        exact (Complex.le_def.mp hpsd).1
      have hsum_re : (star φ ⬝ᵥ ((∑ a' : Fin m, ∑ w' : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ,
          Quantum.pureDensity (liftKrausR (K a') *ᵥ ψ w')) *ᵥ φ)).re =
          ∑ a' : Fin m, ∑ w' : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ,
            (star φ ⬝ᵥ (Quantum.pureDensity (liftKrausR (K a') *ᵥ ψ w') *ᵥ φ)).re := by
        simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      rw [hsum_re] at hquad0
      have hwa : (star φ ⬝ᵥ (Quantum.pureDensity v *ᵥ φ)).re = 0 := by
        have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
          Finset.sum_nonneg fun w' _ => hterm_nn a' w').mp hquad0 a (Finset.mem_univ a)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun w' _ => hterm_nn a w').mp ha0 w (Finset.mem_univ w)
      have hinner_eq : star φ ⬝ᵥ (Quantum.pureDensity v *ᵥ φ) = (star φ ⬝ᵥ v) * star (star φ ⬝ᵥ v) := by
        have h1 : Quantum.pureDensity v *ᵥ φ = (star v ⬝ᵥ φ) • v := by
          funext x; simp only [Matrix.mulVec, dotProduct, Quantum.pureDensity, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul, Pi.star_apply]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [h1, dotProduct_smul, smul_eq_mul, mul_comm]
        congr 1
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
      have hφv : star φ ⬝ᵥ v = star φ ⬝ᵥ φ := by
        have hv_eq : v = φ + c a w • Ψ := by dsimp only [φ]; abel
        rw [hv_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, hφΨ, mul_zero, add_zero]
      rw [hinner_eq, hφv] at hwa
      have hnorm0 : (star φ ⬝ᵥ φ) = 0 := by
        have hre_z : ((star φ ⬝ᵥ φ) * star (star φ ⬝ᵥ φ)).re = Complex.normSq (star φ ⬝ᵥ φ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [hre_z] at hwa
        exact Complex.normSq_eq_zero.mp hwa
      have hφ0 : φ = 0 := by
        funext x
        have hre_sum : ∑ y : Fin 8 → Fin D, Complex.normSq (φ y) = 0 := by
          have h1 := congrArg Complex.re hnorm0
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at h1
          have hterm : ∀ y : Fin 8 → Fin D, (star (φ y) * φ y).re = Complex.normSq (φ y) := fun y => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
          rw [← h1]
          exact Finset.sum_congr rfl fun y _ => (hterm y).symm
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg (φ y)).mp
          hre_sum x (Finset.mem_univ x)
        exact Complex.normSq_eq_zero.mp hx0
      exact sub_eq_zero.mp hφ0
    -- Express `ρ_{R, E}` as `(D⁻¹ • 1_R) ⊗ ρ_E` via `eRE`:
    let eRE : Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E)) ≃
        Fin D × Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) :=
      { toFun := fun u => (u ⟨0, Finset.mem_insert_self 0 _⟩, fun p => u ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
        invFun := fun p ⟨v, hv⟩ =>
          if hv0 : v = 0 then p.1
          else p.2 ⟨v, (Finset.mem_insert.mp hv).resolve_left hv0⟩
        left_inv := fun u => by
          funext ⟨v, hv⟩; by_cases hv0 : v = 0
          · subst hv0; simp
          · simp [hv0]
        right_inv := fun ⟨r, w⟩ => Prod.ext (by simp) (by
          funext ⟨v, hv⟩
          have hv0 : v ≠ 0 := by
            rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact Fin.succ_ne_zero q
          simp [hv0]) }
    let eYcE : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ ≃ Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) :=
      Equiv.cast (congrArg (Quantum.SubCfg (fun _ : Fin 8 => D)) (hcompl_ins E))
    let eREcEc : Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ ≃
        Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ) :=
      Equiv.cast (congrArg (Quantum.SubCfg (fun _ : Fin 8 => D)) (by
        simpa [compl_compl] using hcompl_ins Eᶜ))
    have hfactor : ∀ (r1 r2 : Fin D) (w1 w2 : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E)),
        Matrix.reindex eRE eRE
          (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) (insert 0 (embedPlayers8 E)))
          (r1, w1) (r2, w2) =
        (if r1 = r2 then (D : ℂ)⁻¹ else 0) *
          ∑ a : Fin m, c a (eYcE.symm w1) * star (c a (eYcE.symm w2)) := by
      intro r1 r2 w1 w2
      let fvec : Fin D → Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) →
          (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ) → ℂ) :=
        fun r w u => Ψ (Quantum.mergeCfg (insert 0 (embedPlayers8 E)) (eRE.symm (r, w)) (eREcEc.symm u))
      have hLHS_eq : Matrix.reindex eRE eRE
          (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) (insert 0 (embedPlayers8 E)))
          (r1, w1) (r2, w2) =
          ∑ u : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ),
            fvec r1 w1 u * star (fvec r2 w2 u) := by
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.marginal, Quantum.ptraceRight,
          Quantum.pureDensity, Matrix.of_apply, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk, fvec]
        exact (Equiv.sum_comp eREcEc.symm _).symm
      have hK_act : ∀ (a : Fin m) (r : Fin D) (w : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E))
          (x : Fin 7 → Fin D),
          (K a *ᵥ fvec r w) x = c a (eYcE.symm w) * Ψ (Fin.cases r x) := by
        intro a r w x
        have hcol := congrFun (hcollin a (eYcE.symm w)) (Fin.cases r x)
        rw [Pi.smul_apply, smul_eq_mul] at hcol
        rw [← hcol]
        simp only [Matrix.mulVec, dotProduct, liftKrausR, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
        let eY : Quantum.SubCfg (fun _ : Fin 8 => D) Y ≃
            Fin D × Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ) :=
          { toFun := fun y => (y ⟨0, Finset.mem_insert_self 0 _⟩, fun p => y ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
            invFun := fun p ⟨v, hv⟩ =>
              if hv0 : v = 0 then p.1
              else p.2 ⟨v, (Finset.mem_insert.mp hv).resolve_left hv0⟩
            left_inv := fun y => by
              funext ⟨v, hv⟩; by_cases hv0 : v = 0
              · subst hv0; simp
              · simp [hv0]
            right_inv := fun ⟨r', u'⟩ => Prod.ext (by simp) (by
              funext ⟨v, hv⟩
              have hv0 : v ≠ 0 := by
                rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact Fin.succ_ne_zero q
              simp [hv0]) }
        rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun u _ => ?_
          have hr0 : eY.symm (r, u) ⟨0, Finset.mem_insert_self 0 _⟩ = r := by simp [eY]
          have hu_eq : (fun p : ↥(embedPlayers8 Eᶜ) => eY.symm (r, u) ⟨p.1, Finset.mem_insert_of_mem p.2⟩) = u := by
            funext ⟨v, hv⟩
            have hv0 : v ≠ 0 := by rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact Fin.succ_ne_zero q
            simp [eY, hv0]
          simp only [hr0, ↓reduceIte, hu_eq]
          congr 1
          dsimp only [fvec, ψ]
          congr 1; funext v
          refine Fin.cases ?_ (fun p => ?_) v
          · simp [Quantum.mergeCfg, eRE, eY, Y]
          · have hp0 : p.succ ≠ 0 := Fin.succ_ne_zero p
            by_cases hpE : p ∈ E
            · have hpE8 : p.succ ∈ embedPlayers8 E := Finset.mem_image_of_mem _ hpE
              have hpY : p.succ ∉ Y := by
                intro hm; rcases Finset.mem_insert.mp hm with h0 | hm'
                · exact hp0 h0
                · rcases Finset.mem_image.mp hm' with ⟨q, hqEc, hqp⟩
                  exact Finset.mem_compl.mp hqEc ((Fin.succ_injective _ hqp) ▸ hpE)
              have hcast_w : eYcE.symm w ⟨p.succ, Finset.mem_compl.mpr hpY⟩ = w ⟨p.succ, hpE8⟩ := by
                have h1 : ∀ (S1 S2 : Finset (Fin 8)) (hEq : S1 = S2) (z : Quantum.SubCfg (fun _ : Fin 8 => D) S2)
                    (i : Fin 8) (hi1 : i ∈ S1) (hi2 : i ∈ S2),
                    (Equiv.cast (congrArg (Quantum.SubCfg (fun _ : Fin 8 => D)) hEq)).symm z ⟨i, hi1⟩ = z ⟨i, hi2⟩ := by
                  rintro S1 _ rfl z i hi1 _; rfl
                exact h1 Yᶜ (embedPlayers8 E) (hcompl_ins E) w p.succ (Finset.mem_compl.mpr hpY) hpE8
              simp only [Quantum.mergeCfg, Finset.mem_insert, hpE8, or_true, ↓reduceDIte, eRE,
                Equiv.coe_fn_symm_mk, hp0, hpY, hcast_w]
            · have hpEc : p ∈ Eᶜ := Finset.mem_compl.mpr hpE
              have hpEc8 : p.succ ∈ embedPlayers8 Eᶜ := Finset.mem_image_of_mem _ hpEc
              have hpY : p.succ ∈ Y := Finset.mem_insert_of_mem hpEc8
              have hpNE : p.succ ∉ insert 0 (embedPlayers8 E) := by
                intro hm; rcases Finset.mem_insert.mp hm with h0 | hm'
                · exact hp0 h0
                · rcases Finset.mem_image.mp hm' with ⟨q, hqE, hqp⟩
                  exact hpE ((Fin.succ_injective _ hqp) ▸ hqE)
              have hcast_u : eREcEc.symm u ⟨p.succ, Finset.mem_compl.mpr hpNE⟩ = u ⟨p.succ, hpEc8⟩ := by
                have h1 : ∀ (S1 S2 : Finset (Fin 8)) (hEq : S1 = S2) (z : Quantum.SubCfg (fun _ : Fin 8 => D) S2)
                    (i : Fin 8) (hi1 : i ∈ S1) (hi2 : i ∈ S2),
                    (Equiv.cast (congrArg (Quantum.SubCfg (fun _ : Fin 8 => D)) hEq)).symm z ⟨i, hi1⟩ = z ⟨i, hi2⟩ := by
                  rintro S1 _ rfl z i hi1 _; rfl
                exact h1 (insert 0 (embedPlayers8 E))ᶜ (embedPlayers8 Eᶜ)
                  (by simpa [compl_compl] using hcompl_ins Eᶜ) u p.succ (Finset.mem_compl.mpr hpNE) hpEc8
              simp only [Quantum.mergeCfg, hpNE, ↓reduceDIte, hpY, eY, Equiv.coe_fn_symm_mk, hp0, hcast_u]
        · intro r' _ hr'
          refine Finset.sum_eq_zero fun u _ => ?_
          have hr0 : eY.symm (r', u) ⟨0, Finset.mem_insert_self 0 _⟩ = r' := by simp [eY]
          simp [hr0, Ne.symm hr']
        · intro hm; exact absurd (Finset.mem_univ r) hm
      -- Insert `∑ a, (K a)ᴴ * K a = 1`:
      rw [hLHS_eq]
      have hins : ∑ u : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ), fvec r1 w1 u * star (fvec r2 w2 u) =
          ∑ a : Fin m, ∑ x : Fin 7 → Fin D, (K a *ᵥ fvec r1 w1) x * star ((K a *ᵥ fvec r2 w2) x) := by
        have h1 : ∀ a : Fin m, ∑ x : Fin 7 → Fin D, (K a *ᵥ fvec r1 w1) x * star ((K a *ᵥ fvec r2 w2) x) =
            ∑ u1, ∑ u2, fvec r1 w1 u1 * ((K a)ᴴ * K a) u2 u1 * star (fvec r2 w2 u2) := fun a => by
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
          trans ∑ x : Fin 7 → Fin D, ∑ u1, ∑ u2,
              K a x u1 * fvec r1 w1 u1 * (star (K a x u2) * star (fvec r2 w2 u2))
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u2 _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u2 _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
        symm
        simp_rw [h1]
        rw [Finset.sum_comm]
        trans ∑ u1, ∑ u2, fvec r1 w1 u1 * (∑ a : Fin m, ((K a)ᴴ * K a) u2 u1) * star (fvec r2 w2 u2)
        · refine Finset.sum_congr rfl fun u1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u2 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        · refine Finset.sum_congr rfl fun u1 _ => ?_
          have htp_row : ∀ u2, (∑ a : Fin m, ((K a)ᴴ * K a) u2 u1) = if u2 = u1 then 1 else 0 := fun u2 => by
            have h := congrFun (congrFun hK_tp u2) u1
            simpa [Matrix.sum_apply, Matrix.one_apply] using h
          simp_rw [htp_row]
          rw [Finset.sum_eq_single u1]
          · simp
          · intro u2 _ hu2; simp [hu2]
          · intro hm; exact absurd (Finset.mem_univ u1) hm
      rw [hins]
      simp_rw [hK_act]
      have hΨ_orth : ∑ x : Fin 7 → Fin D, Ψ (Fin.cases r1 x) * star (Ψ (Fin.cases r2 x)) =
          if r1 = r2 then (D : ℂ)⁻¹ else 0 := by
        have hterm : ∀ x : Fin 7 → Fin D,
            Ψ (Fin.cases r1 x) * star (Ψ (Fin.cases r2 x)) =
            (D : ℂ)⁻¹ * (star (V_enc x r2) * V_enc x r1) := fun x => by
          simp only [Ψ, bellCodeVec, Fin.cases_zero, Fin.cases_succ, star_mul, star_inv₀, hstar_sqrt]
          calc ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * V_enc x r1 * (star (V_enc x r2) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹)
              = (((Real.sqrt (D : ℝ) : ℂ))⁻¹ * ((Real.sqrt (D : ℝ) : ℂ))⁻¹) * (star (V_enc x r2) * V_enc x r1) := by ring
            _ = (D : ℂ)⁻¹ * (star (V_enc x r2) * V_enc x r1) := by rw [hsqD]
        simp_rw [hterm, ← Finset.mul_sum]
        have h := congrFun (congrFun hiso r2) r1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
        rw [h]; by_cases hr : r1 = r2 <;> simp [hr, eq_comm]
      have hpull : ∀ a : Fin m,
          ∑ x : Fin 7 → Fin D,
            (c a (eYcE.symm w1) * Ψ (Fin.cases r1 x)) * star (c a (eYcE.symm w2) * Ψ (Fin.cases r2 x)) =
          (c a (eYcE.symm w1) * star (c a (eYcE.symm w2))) *
            (if r1 = r2 then (D : ℂ)⁻¹ else 0) := fun a => by
        rw [← hΨ_orth, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by simp only [star_mul]; ring
      simp_rw [hpull]
      rw [← Finset.sum_mul, mul_comm]
    -- Identify `∑ a, c a (eYcE.symm w1) * star (c a (eYcE.symm w2)) = ρ_E w1 w2` by taking `ptraceLeft`:
    have hρE_eq : ∀ w1 w2 : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E),
        Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) (embedPlayers8 E) w1 w2 =
        ∑ a : Fin m, c a (eYcE.symm w1) * star (c a (eYcE.symm w2)) := by
      intro w1 w2
      have hptL : Quantum.ptraceLeft (Matrix.reindex eRE eRE
          (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) (insert 0 (embedPlayers8 E)))) w1 w2 =
          Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) (embedPlayers8 E) w1 w2 := by
        simp only [Quantum.ptraceLeft, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Quantum.marginal, Quantum.ptraceRight, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
        let eSplit : (Fin D × Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ) ≃
            Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E)ᶜ :=
          { toFun := fun p ⟨v, hv⟩ =>
              if hv0 : v = 0 then p.1
              else p.2 ⟨v, Finset.mem_compl.mpr fun hm => by
                rcases Finset.mem_insert.mp hm with rfl | hm'
                · exact hv0 rfl
                · exact Finset.mem_compl.mp hv hm'⟩
            invFun := fun z =>
              (z ⟨0, Finset.mem_compl.mpr fun hm => by
                  rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩; exact Fin.succ_ne_zero q hq⟩,
               fun ⟨v, hv⟩ => z ⟨v, Finset.mem_compl.mpr fun hm => Finset.mem_compl.mp hv (Finset.mem_insert_of_mem hm)⟩)
            left_inv := fun ⟨r, u⟩ => Prod.ext (by simp) (by
              funext ⟨v, hv⟩
              have hv0 : v ≠ 0 := fun h0 => by subst h0; exact Finset.mem_compl.mp hv (Finset.mem_insert_self 0 _)
              simp [hv0])
            right_inv := fun z => by
              funext ⟨v, hv⟩; by_cases hv0 : v = 0
              · subst hv0; simp
              · simp [hv0] }
        have hps : ∀ f : Fin D → Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ → ℂ,
            (∑ a, ∑ b, f a b) = ∑ p : Fin D × Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ, f p.1 p.2 :=
          fun f => (Fintype.sum_prod_type (fun p => f p.1 p.2)).symm
        rw [hps, ← Equiv.sum_comp eSplit.symm]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hm : ∀ w : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E),
            Quantum.mergeCfg (insert 0 (embedPlayers8 E)) (eRE.symm ((eSplit.symm z).1, w)) (eSplit.symm z).2 =
            Quantum.mergeCfg (embedPlayers8 E) w z := fun w => by
          funext v; refine Fin.cases ?_ (fun p => ?_) v
          · have h0n : (0 : Fin 8) ∉ embedPlayers8 E := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩; exact Fin.succ_ne_zero q hq
            simp [Quantum.mergeCfg, eRE, eSplit, h0n]
          · by_cases hp : p.succ ∈ embedPlayers8 E
            · simp [Quantum.mergeCfg, hp, Fin.succ_ne_zero, eRE]
            · have hp' : p.succ ∉ insert 0 (embedPlayers8 E) := by simp [hp, Fin.succ_ne_zero]
              simp [Quantum.mergeCfg, hp, hp', eSplit]
        rw [hm w1, hm w2]
      rw [← hptL]
      simp only [Quantum.ptraceLeft, Matrix.of_apply, hfactor, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul]
    have hre_eq : Matrix.reindex eRE eRE
        (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) (insert 0 (embedPlayers8 E))) =
        (D : ℂ)⁻¹ • Quantum.embedRight (α := Fin D)
          (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) (embedPlayers8 E)) := by
      ext ⟨r1, w1⟩ ⟨r2, w2⟩
      rw [hfactor r1 r2 w1 w2, ← hρE_eq w1 w2]
      by_cases hr : r1 = r2 <;> simp [Quantum.embedRight, hr]
    rw [← Quantum.vnEntropy_reindex eRE, hre_eq]
    exact vnEntropy_maxMix_tensor hD (Quantum.marginal_isDensityMatrix hρ_dm (embedPlayers8 E))
  -- Assemble `IsIdealQSSScheme isF D (Quantum.pureDensity Ψ)` via self-duality + purity:
  have hqss : IsIdealQSSScheme isF D (Quantum.pureDensity Ψ) := by
    refine ⟨hρ_dm, hS0, fun T _ => ?_⟩
    by_cases hauth : isAuthCase isF (playerMask7 T) = true
    · simp only [hauth, ↓reduceIte]
      have hEc_unauth : isAuthCase isF (playerMask7 Tᶜ) = false := by
        rw [isAuthCase_compl_selfDual, hauth]; rfl
      have hdec := hdecouple Tᶜ hEc_unauth
      have hc1 : (insert 0 (embedPlayers8 Tᶜ))ᶜ = embedPlayers8 T := hcompl_ins T
      have hc2 : (embedPlayers8 Tᶜ)ᶜ = insert 0 (embedPlayers8 T) := by
        have := hcompl_ins Tᶜ; rw [compl_compl] at this; rw [← this, compl_compl]
      have hS1 := Quantum.vnEntropy_marginal_compl_of_pure (d := fun _ : Fin 8 => D) Ψ (insert 0 (embedPlayers8 Tᶜ))
      have hS2 := Quantum.vnEntropy_marginal_compl_of_pure (d := fun _ : Fin 8 => D) Ψ (embedPlayers8 Tᶜ)
      rw [hc1] at hS1; rw [hc2] at hS2
      rw [hS0]; linarith [hdec, hS1, hS2]
    · have hT_unauth : isAuthCase isF (playerMask7 T) = false := Bool.eq_false_iff.mpr hauth
      simp only [hT_unauth, Bool.false_eq_true, ↓reduceIte]
      have hdec := hdecouple T hT_unauth
      rw [hS0]; linarith
  rcases (thm1_ideal_qss_rigidity isF hD).2 (Quantum.pureDensity Ψ) hqss with ⟨Ψ', hρ_eq, hmat', hstab'⟩
  -- Since `pureDensity Ψ = pureDensity Ψ'`, `Ψ'` is a unit-phase multiple of `Ψ` (or directly `hmat`/`hstab` transfer):
  have hΨ'_phase : ∃ θ : ℂ, star θ * θ = 1 ∧ Ψ = θ • Ψ' := by
    let θ := star Ψ' ⬝ᵥ Ψ
    have hmul : Quantum.pureDensity Ψ' *ᵥ Ψ = θ • Ψ' := by
      funext x; simp only [Matrix.mulVec, dotProduct, Quantum.pureDensity, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Pi.star_apply, θ]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
    have hfix : Quantum.pureDensity Ψ *ᵥ Ψ = Ψ := by
      funext x; simp only [Matrix.mulVec, dotProduct, Quantum.pureDensity, Matrix.of_apply]
      calc ∑ y, Ψ x * star (Ψ y) * Ψ y = Ψ x * ∑ y, star (Ψ y) * Ψ y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = Ψ x := by rw [hΨ_unit, mul_one]
    have hEq : Ψ = θ • Ψ' := by rw [← hfix, hρ_eq, hmul]
    have hθu : star θ * θ = 1 := by
      have hu := hΨ_unit
      rw [hEq] at hu
      simp only [Quantum.IsUnitVec, Pi.smul_apply, smul_eq_mul, star_mul] at hu
      have hfac : ∑ x, star (Ψ' x) * star θ * (θ * Ψ' x) = (star θ * θ) * ∑ x, star (Ψ' x) * Ψ' x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hfac, hmat'.1, mul_one] at hu; exact hu
    exact ⟨θ, hθu, hEq⟩
  rcases hΨ'_phase with ⟨θ, hθu, hΨeq⟩
  have hmat : HasMatroidEntropies isF D Ψ := ⟨hΨ_unit, fun X => by rw [hρ_eq]; exact hmat'.2 X⟩
  exact ⟨hmat, (thm1_entropic_rigidity isF hD).2 Ψ hmat⟩

private lemma erasure_code_converse (isF : Bool) {D : ℕ} (hD : 2 ≤ D)
    (hcond : if isF then ∃ k : ℕ, 1 ≤ k ∧ D = 2 ^ k else Odd D) :
    ∃ V_enc : Matrix (Fin 7 → Fin D) (Fin D) ℂ, IsErasureCode7 isF D V_enc := by
  classical
  have hD0 : 0 < D := by omega
  have hDR_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD0
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD0.ne'
  have hsqD_mul : (Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) = (D : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg D)
  have hsqrt_ne : (Real.sqrt (D : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr hDR_pos)
  have hstar_sqrt : star (Real.sqrt (D : ℝ) : ℂ) = (Real.sqrt (D : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hcompl_ins := compl_insert_embedPlayers8
  rcases (thm1_entropic_rigidity isF hD).1.mpr hcond with ⟨Ψ, hmat⟩
  have hρ_dm := Quantum.pureDensity_isDensityMatrix hmat.1
  -- Extract isometric `V_enc` from `S({0}) = log D` (`ρ_{0} = D⁻¹ • 1`):
  have hm0_eq : Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) {0} =
      (((D : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Quantum.SubCfg (fun _ : Fin 8 => D) {0}) _ ℂ) := by
    have hcard : Fintype.card (Quantum.SubCfg (fun _ : Fin 8 => D) {0}) = D := by
      rw [Fintype.card_pi]; simp
    let _ : Nonempty (Quantum.SubCfg (fun _ : Fin 8 => D) {0}) := ⟨fun _ => ⟨0, hD0⟩⟩
    have hS0 : Quantum.vnEntropy (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) {0}) =
        Real.log (Fintype.card (Quantum.SubCfg (fun _ : Fin 8 => D) {0}) : ℝ) := by
      rw [hcard, hmat.2 {0}]
      have hr0 : matroidRank8 isF {0} = 1 := by cases isF <;> rfl
      rw [hr0, Finset.card_singleton]; norm_num
    have h := Quantum.eq_smul_one_of_vnEntropy_eq_log (Quantum.marginal_isDensityMatrix hρ_dm {0}) hS0
    simpa [hcard] using h
  let V_enc : Matrix (Fin 7 → Fin D) (Fin D) ℂ :=
    Matrix.of fun x r => (Real.sqrt (D : ℝ) : ℂ) * Ψ (Fin.cases r x)
  have hbell_eq : bellCodeVec V_enc = Ψ := by
    funext x
    simp only [bellCodeVec, V_enc, Matrix.of_apply, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    congr 1; funext v; refine Fin.cases rfl (fun _ => rfl) v
  have hiso : V_encᴴ * V_enc = 1 := by
    let e0c : Quantum.SubCfg (fun _ : Fin 8 => D) ({0} : Finset (Fin 8))ᶜ ≃ (Fin 7 → Fin D) :=
      { toFun := fun w p => w ⟨p.succ, by simp⟩
        invFun := fun x ⟨v, hv⟩ => x (v.pred (by simpa using hv))
        left_inv := fun w => by
          funext ⟨v, hv⟩; have hv0 : v ≠ 0 := by simpa using hv
          exact congrArg w (Subtype.ext (Fin.succ_pred v hv0))
        right_inv := fun x => by funext p; simp }
    ext r1 r2
    have h0 := congrFun (congrFun hm0_eq (fun _ => r2)) (fun _ => r1)
    simp only [Quantum.marginal, Quantum.ptraceRight, Quantum.pureDensity, Matrix.of_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.mergeEquiv, Equiv.symm_symm,
      Equiv.coe_fn_mk, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h0
    rw [← Equiv.sum_comp e0c.symm] at h0
    have hm_eq : ∀ (r : Fin D) (x : Fin 7 → Fin D),
        Quantum.mergeCfg {0} (fun _ => r) (e0c.symm x) = Fin.cases r x := fun r x => by
      funext v; refine Fin.cases (by simp [Quantum.mergeCfg]) (fun p => by simp [Quantum.mergeCfg, e0c]) v
    simp_rw [hm_eq] at h0
    have hfun_iff : ((fun _ : ↥({0} : Finset (Fin 8)) => r2) = (fun _ => r1)) ↔ r1 = r2 := by
      constructor
      · intro h; exact (congrFun h ⟨0, Finset.mem_singleton_self 0⟩).symm
      · intro h; subst h; rfl
    simp only [hfun_iff, Complex.ofReal_inv, Complex.ofReal_natCast] at h0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V_enc, Matrix.of_apply, Matrix.one_apply,
      star_mul, hstar_sqrt]
    calc ∑ x : Fin 7 → Fin D, star (Ψ (Fin.cases r1 x)) * (Real.sqrt (D : ℝ) : ℂ) *
          ((Real.sqrt (D : ℝ) : ℂ) * Ψ (Fin.cases r2 x))
        = (D : ℂ) * ∑ x : Fin 7 → Fin D, Ψ (Fin.cases r2 x) * star (Ψ (Fin.cases r1 x)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
            calc star (Ψ (Fin.cases r1 x)) * (Real.sqrt (D : ℝ) : ℂ) *
                  ((Real.sqrt (D : ℝ) : ℂ) * Ψ (Fin.cases r2 x))
                = ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) *
                    (Ψ (Fin.cases r2 x) * star (Ψ (Fin.cases r1 x))) := by ring
              _ = (D : ℂ) * (Ψ (Fin.cases r2 x) * star (Ψ (Fin.cases r1 x))) := by rw [hsqD_mul]
      _ = (D : ℂ) * ((D : ℂ)⁻¹ * if r1 = r2 then 1 else 0) := by rw [h0]
      _ = if r1 = r2 then 1 else 0 := by rw [← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul]
  refine ⟨V_enc, hiso, fun E hE_unauth => ?_⟩
  rw [hbell_eq]
  -- Show `ρ_{R, E} ≃ (D⁻¹ • 1_R) ⊗ ρ_E` via `Quantum.ssa_eq_of_flat_middle` with trivial middle `Unit`:
  let eRE : Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E)) ≃
      (Fin D × Unit) × Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) :=
    { toFun := fun u => ((u ⟨0, Finset.mem_insert_self 0 _⟩, ()), fun p => u ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
      invFun := fun p ⟨v, hv⟩ =>
        if hv0 : v = 0 then p.1.1
        else p.2 ⟨v, (Finset.mem_insert.mp hv).resolve_left hv0⟩
      left_inv := fun u => by
        funext ⟨v, hv⟩; by_cases hv0 : v = 0
        · subst hv0; simp
        · simp [hv0]
      right_inv := fun ⟨⟨r, u0⟩, w⟩ => by
        cases u0
        refine Prod.ext (Prod.ext (by simp) rfl) ?_
        funext ⟨v, hv⟩
        have hv0 : v ≠ 0 := by rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact Fin.succ_ne_zero q
        simp [hv0] }
  let ρRE3 := Matrix.reindex eRE eRE
    (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) (insert 0 (embedPlayers8 E)))
  have hρRE3_dm : Quantum.IsDensityMatrix ρRE3 :=
    ⟨Quantum.posSemidef_reindex eRE (Quantum.marginal_isDensityMatrix hρ_dm _).1,
     (Quantum.trace_reindex_eq eRE _).trans (Quantum.marginal_isDensityMatrix hρ_dm _).2⟩
  let _ : Nonempty (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E)) := ⟨fun _ => ⟨0, hD0⟩⟩
  let _ : Nonempty (Fin D) := ⟨⟨0, hD0⟩⟩
  have hρAB_eq : Quantum.ptraceRight ρRE3 =
      ((D : ℂ)⁻¹ • (1 : Matrix (Fin D × Unit) (Fin D × Unit) ℂ)) := by
    let e0U : Quantum.SubCfg (fun _ : Fin 8 => D) {0} ≃ (Fin D × Unit) :=
      { toFun := fun u => (u ⟨0, Finset.mem_singleton_self 0⟩, ())
        invFun := fun p _ => p.1
        left_inv := fun u => by
          funext ⟨v, hv⟩; have hv0 : v = 0 := Finset.mem_singleton.mp hv; subst hv0; rfl
        right_inv := fun ⟨r, u0⟩ => by cases u0; rfl }
    have hpt : Quantum.ptraceRight ρRE3 =
        Matrix.reindex e0U e0U (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) {0}) := by
      let eSplit : (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) ×
            Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ) ≃
          Quantum.SubCfg (fun _ : Fin 8 => D) ({0} : Finset (Fin 8))ᶜ :=
        { toFun := fun p ⟨v, hv⟩ =>
            if hE : v ∈ embedPlayers8 E then p.1 ⟨v, hE⟩
            else p.2 ⟨v, Finset.mem_compl.mpr fun hm => by
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact Finset.mem_compl.mp hv (Finset.mem_singleton_self 0)
              · exact hE hm'⟩
          invFun := fun z =>
            (fun ⟨v, hv⟩ => z ⟨v, Finset.mem_compl.mpr fun h0 => by
                rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩
                exact Fin.succ_ne_zero q (Finset.mem_singleton.mp h0)⟩,
             fun ⟨v, hv⟩ => z ⟨v, Finset.mem_compl.mpr fun h0 => by
                have hv0 : v = 0 := Finset.mem_singleton.mp h0; subst hv0
                exact Finset.mem_compl.mp hv (Finset.mem_insert_self 0 _)⟩)
          left_inv := fun ⟨w, u⟩ => Prod.ext (by funext ⟨v, hv⟩; simp [hv]) (by
            funext ⟨v, hv⟩
            have hnv : v ∉ embedPlayers8 E := fun hm => Finset.mem_compl.mp hv (Finset.mem_insert_of_mem hm)
            simp [hnv])
          right_inv := fun z => by
            funext ⟨v, hv⟩; by_cases hE : v ∈ embedPlayers8 E <;> simp [hE] }
      ext ⟨r1, u1⟩ ⟨r2, u2⟩; cases u1; cases u2
      simp only [Quantum.ptraceRight, ρRE3, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Quantum.marginal, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
      have hps : ∀ f : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) →
            Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ → ℂ,
          (∑ a, ∑ b, f a b) =
          ∑ p : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) ×
            Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ, f p.1 p.2 :=
        fun f => (Fintype.sum_prod_type (fun p => f p.1 p.2)).symm
      rw [hps, ← Equiv.sum_comp eSplit.symm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hm : ∀ r : Fin D,
          Quantum.mergeCfg (insert 0 (embedPlayers8 E)) (eRE.symm ((r, ()), (eSplit.symm z).1)) (eSplit.symm z).2 =
          Quantum.mergeCfg {0} (e0U.symm (r, ())) z := fun r => by
        funext v; refine Fin.cases (by simp [Quantum.mergeCfg, eRE, e0U]) (fun p => ?_) v
        by_cases hp : p.succ ∈ embedPlayers8 E
        · simp [Quantum.mergeCfg, hp, Fin.succ_ne_zero, eRE, eSplit]
        · have hp' : p.succ ∉ insert 0 (embedPlayers8 E) := by simp [hp, Fin.succ_ne_zero]
          simp [Quantum.mergeCfg, hp', Fin.succ_ne_zero, eSplit]
      rw [hm r1, hm r2]
    rw [hpt, hm0_eq]
    ext ⟨r1, u1⟩ ⟨r2, u2⟩; cases u1; cases u2
    by_cases hr : r1 = r2
    · subst hr; simp [Matrix.reindex_apply, e0U]
    · have hne : e0U.symm (r1, ()) ≠ e0U.symm (r2, ()) := fun h => hr (congrArg Prod.fst (e0U.symm.injective h))
      simp [Matrix.reindex_apply, hr, hne]
  have hρBC_eq : Quantum.ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ρRE3) =
      Matrix.reindex (Equiv.punitProd _).symm (Equiv.punitProd _).symm
        (Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) (embedPlayers8 E)) := by
    let eSplit : (Fin D × Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ) ≃
        Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E)ᶜ :=
      { toFun := fun p ⟨v, hv⟩ =>
          if hv0 : v = 0 then p.1
          else p.2 ⟨v, Finset.mem_compl.mpr fun hm => by
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · exact hv0 rfl
            · exact Finset.mem_compl.mp hv hm'⟩
        invFun := fun z =>
          (z ⟨0, Finset.mem_compl.mpr fun hm => by
              rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩; exact Fin.succ_ne_zero q hq⟩,
           fun ⟨v, hv⟩ => z ⟨v, Finset.mem_compl.mpr fun hm => Finset.mem_compl.mp hv (Finset.mem_insert_of_mem hm)⟩)
        left_inv := fun ⟨r, u⟩ => Prod.ext (by simp) (by
          funext ⟨v, hv⟩
          have hv0 : v ≠ 0 := fun h0 => by subst h0; exact Finset.mem_compl.mp hv (Finset.mem_insert_self 0 _)
          simp [hv0])
        right_inv := fun z => by
          funext ⟨v, hv⟩; by_cases hv0 : v = 0
          · subst hv0; simp
          · simp [hv0] }
    ext ⟨u1, w1⟩ ⟨u2, w2⟩; cases u1; cases u2
    simp only [Quantum.ptraceLeft, ρRE3, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Quantum.marginal, Quantum.ptraceRight, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Equiv.prodAssoc_symm_apply, Equiv.punitProd]
    have hps : ∀ f : Fin D → Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ → ℂ,
        (∑ a, ∑ b, f a b) = ∑ p : Fin D × Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ, f p.1 p.2 :=
      fun f => (Fintype.sum_prod_type (fun p => f p.1 p.2)).symm
    rw [hps, ← Equiv.sum_comp eSplit.symm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hm : ∀ w : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E),
        Quantum.mergeCfg (insert 0 (embedPlayers8 E)) (eRE.symm (((eSplit.symm z).1, ()), w)) (eSplit.symm z).2 =
        Quantum.mergeCfg (embedPlayers8 E) w z := fun w => by
      funext v; refine Fin.cases ?_ (fun p => ?_) v
      · have h0n : (0 : Fin 8) ∉ embedPlayers8 E := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩; exact Fin.succ_ne_zero q hq
        simp [Quantum.mergeCfg, eRE, eSplit, h0n]
      · by_cases hp : p.succ ∈ embedPlayers8 E
        · simp [Quantum.mergeCfg, hp, Fin.succ_ne_zero, eRE]
        · have hp' : p.succ ∉ insert 0 (embedPlayers8 E) := by simp [hp, Fin.succ_ne_zero]
          simp [Quantum.mergeCfg, hp, hp', eSplit]
    rw [hm w1, hm w2]; rfl
  have hρB_flat : Quantum.ptraceRight
        (Quantum.ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ρRE3)) =
      (((Fintype.card Unit : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    rw [hρBC_eq]; ext u1 u2; cases u1; cases u2
    simp only [Quantum.ptraceRight, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.punitProd, Equiv.symm_symm, Fintype.card_unique, Nat.cast_one, inv_one,
      Complex.ofReal_one, one_smul, Matrix.one_apply, ↓reduceIte]
    exact (Quantum.marginal_isDensityMatrix hρ_dm (embedPlayers8 E)).2
  have hssa_eq_hyp : Quantum.vnEntropy ρRE3 +
        Quantum.vnEntropy (Quantum.ptraceRight
          (Quantum.ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ρRE3))) =
      Quantum.vnEntropy (Quantum.ptraceRight ρRE3) +
        Quantum.vnEntropy (Quantum.ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ρRE3)) := by
    rw [Quantum.vnEntropy_reindex, hρB_flat, hρBC_eq, Quantum.vnEntropy_reindex]
    have hS_unit : Quantum.vnEntropy ((((Fintype.card Unit : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) = 0 := by
      have hdm : Quantum.IsDensityMatrix ((((Fintype.card Unit : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) := by
        simp only [Fintype.card_unique, Nat.cast_one, inv_one, Complex.ofReal_one, one_smul]
        exact ⟨Matrix.PosSemidef.one, by simp⟩
      have hsq : ((((Fintype.card Unit : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) *
          ((((Fintype.card Unit : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) =
          ((1 : ℝ) : ℂ) • ((((Fintype.card Unit : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) := by
        simp
      rw [Quantum.vnEntropy_of_sq_eq hdm zero_lt_one hsq, Real.log_one, neg_zero]
    have hS_AB : Quantum.vnEntropy (Quantum.ptraceRight ρRE3) = Real.log (D : ℝ) := by
      rw [hρAB_eq]
      have hdm : Quantum.IsDensityMatrix ((D : ℂ)⁻¹ • (1 : Matrix (Fin D × Unit) (Fin D × Unit) ℂ)) := by
        rw [← hρAB_eq]; exact ⟨Quantum.ptraceRight_posSemidef hρRE3_dm.1, (Quantum.ptraceRight_trace _).trans hρRE3_dm.2⟩
      have hsq : ((D : ℂ)⁻¹ • (1 : Matrix (Fin D × Unit) (Fin D × Unit) ℂ)) *
          ((D : ℂ)⁻¹ • (1 : Matrix (Fin D × Unit) (Fin D × Unit) ℂ)) =
          (((D : ℝ)⁻¹ : ℝ) : ℂ) • ((D : ℂ)⁻¹ • (1 : Matrix (Fin D × Unit) (Fin D × Unit) ℂ)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]; push_cast; rfl
      rw [Quantum.vnEntropy_of_sq_eq hdm (inv_pos.mpr hDR_pos) hsq, Real.log_inv, neg_neg]
    rw [hS_unit, add_zero, hS_AB, hmat.2 (insert 0 (embedPlayers8 E)), hmat.2 (embedPlayers8 E)]
    by_cases hE_em : E = ∅
    · subst hE_em
      have hr0 : matroidRank8 isF {0} = 1 := by cases isF <;> rfl
      have hrE : matroidRank8 isF (∅ : Finset (Fin 8)) = 0 := by cases isF <;> rfl
      simp [embedPlayers8, hr0, hrE]; ring
    · have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_em
      have h0E : (0 : Fin 8) ∉ embedPlayers8 E := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩; exact Fin.succ_ne_zero q hq
      rw [Finset.card_insert_of_notMem h0E, matroidRank8_access_diff isF E hE_ne, hE_unauth]
      simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  have hprod_RE := (Quantum.ssa_eq_of_flat_middle hρRE3_dm hρB_flat hssa_eq_hyp).1
  -- Extract exact matrix factorization `ρRE3 ((r1, ()), w1) ((r2, ()), w2) = (if r1 = r2 then D⁻¹ else 0) * ρ_E w1 w2`:
  let ρE := Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) (embedPlayers8 E)
  have hρE_dm : Quantum.IsDensityMatrix ρE := Quantum.marginal_isDensityMatrix hρ_dm (embedPlayers8 E)
  have hρRE_fact : ∀ (r1 r2 : Fin D) (w1 w2 : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E)),
      ρRE3 ((r1, ()), w1) ((r2, ()), w2) = (if r1 = r2 then (D : ℂ)⁻¹ else 0) * ρE w1 w2 := by
    intro r1 r2 w1 w2
    have h := congrFun (congrFun hprod_RE ((r1, ()), w1)) ((r2, ()), w2)
    rw [hρAB_eq, hρBC_eq] at h
    rw [h]
    simp only [Fintype.card_unique, Nat.cast_one, Matrix.mul_apply, Quantum.embedLeft,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Quantum.embedRight, Equiv.prodAssoc, Equiv.punitProd,
      Fintype.sum_prod_type, one_mul]
    rw [Finset.sum_eq_single r1]
    · rw [Finset.sum_eq_single ()]
      · rw [Finset.sum_eq_single w1]
        · by_cases hr : r1 = r2 <;> simp [hr, ρE]
        · intro w _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ w1) hm
      · intro u _ hne; exact absurd (Subsingleton.elim u ()) hne
      · intro hm; exact absurd (Finset.mem_univ ()) hm
    · intro r _ hne
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => by simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ r1) hm
  -- Build exact partial-isometry Kraus operators from the spectral decomposition of `ρE` + projector completion:
  let UE : Matrix (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E))
      (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E)) ℂ :=
    hρE_dm.1.isHermitian.eigenvectorUnitary
  let eigE : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) → ℝ :=
    hρE_dm.1.isHermitian.eigenvalues
  have hUE_L : UEᴴ * UE = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hρE_dm.1.isHermitian.eigenvectorUnitary.2
  have hUE_R : UE * UEᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hρE_dm.1.isHermitian.eigenvectorUnitary.2
  have hρE_eig : ∀ a b : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E),
      ∑ w1, ∑ w2, UE w1 a * ρE w2 w1 * star (UE w2 b) = if a = b then (eigE a : ℂ) else 0 := by
    intro a b
    have hsp : UEᴴ * ρE * UE = Matrix.diagonal (fun k => (eigE k : ℂ)) := by
      have h1 : ρE = UE * Matrix.diagonal (fun k => (eigE k : ℂ)) * UEᴴ := by
        simpa [UE, eigE, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hρE_dm.1.isHermitian.spectral_theorem
      conv_lhs => rw [h1]
      calc UEᴴ * (UE * Matrix.diagonal (fun k => (eigE k : ℂ)) * UEᴴ) * UE
          = (UEᴴ * UE) * Matrix.diagonal (fun k => (eigE k : ℂ)) * (UEᴴ * UE) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (eigE k : ℂ)) := by rw [hUE_L, Matrix.one_mul, Matrix.mul_one]
    have h := congrFun (congrFun hsp b) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at h
    have h_ab : (if a = b then (eigE a : ℂ) else 0) = (if b = a then (eigE b : ℂ) else 0) := by
      by_cases hab : a = b <;> simp [hab, eq_comm]
    rw [h_ab, ← h]
    refine Finset.sum_congr rfl fun w1 _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w2 _ => by ring
  let eREcEc : Quantum.SubCfg (fun _ : Fin 8 => D) (insert 0 (embedPlayers8 E))ᶜ ≃
      Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ) :=
    Equiv.cast (congrArg (Quantum.SubCfg (fun _ : Fin 8 => D)) (by
      simpa [compl_compl] using hcompl_ins Eᶜ))
  let mergeRE : Fin D → Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) →
      Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ) → (Fin 8 → Fin D) :=
    fun r w u => Quantum.mergeCfg (insert 0 (embedPlayers8 E)) (eRE.symm ((r, ()), w)) (eREcEc.symm u)
  let wVec : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) → Fin D →
      (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ) → ℂ) :=
    fun a r u => if 0 < eigE a then
      ((Real.sqrt (eigE a) : ℂ))⁻¹ * (Real.sqrt (D : ℝ) : ℂ) *
        ∑ w : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E), star (UE w a) * Ψ (mergeRE r w u)
    else 0
  have hwVec_orth : ∀ (a b : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E)) (r1 r2 : Fin D),
      ∑ u : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ), star (wVec a r1 u) * wVec b r2 u =
      if 0 < eigE a ∧ a = b ∧ r1 = r2 then 1 else 0 := by
    intro a b r1 r2
    by_cases ha : 0 < eigE a
    · by_cases hb : 0 < eigE b
      · have hsqa : ((Real.sqrt (eigE a) : ℂ))⁻¹ * ((Real.sqrt (eigE a) : ℂ))⁻¹ = (eigE a : ℂ)⁻¹ := by
          rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt ha.le
        have heig_ne : (eigE a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        have hsum_u : ∀ w1 w2 : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E),
            ∑ u : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ),
              star (Ψ (mergeRE r1 w1 u)) * Ψ (mergeRE r2 w2 u) =
            (if r1 = r2 then (D : ℂ)⁻¹ else 0) * ρE w2 w1 := fun w1 w2 => by
          have h := hρRE_fact r2 r1 w2 w1
          have hr12 : (if r1 = r2 then (D : ℂ)⁻¹ else 0) = (if r2 = r1 then (D : ℂ)⁻¹ else 0) := by
            by_cases h12 : r1 = r2 <;> simp [h12, eq_comm]
          rw [hr12, ← h]
          simp only [ρRE3, Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.marginal,
            Quantum.ptraceRight, Quantum.pureDensity, Matrix.of_apply, Quantum.mergeEquiv,
            Equiv.symm_symm, Equiv.coe_fn_mk, mergeRE]
          rw [← Equiv.sum_comp eREcEc.symm]
          refine Finset.sum_congr rfl fun u _ => mul_comm _ _
        have hstar_sqa : star (Real.sqrt (eigE a) : ℂ) = (Real.sqrt (eigE a) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        simp only [wVec, ha, hb, ↓reduceIte, star_mul, star_inv₀, hstar_sqa, hstar_sqrt, star_sum, star_star]
        trans (((Real.sqrt (eigE a) : ℂ))⁻¹ * ((Real.sqrt (eigE b) : ℂ))⁻¹) * (D : ℂ) *
            ((if r1 = r2 then (D : ℂ)⁻¹ else 0) * ∑ w1, ∑ w2, UE w1 a * ρE w2 w1 * star (UE w2 b))
        · have hexp : ∀ u : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ),
              (∑ w1, star (Ψ (mergeRE r1 w1 u)) * UE w1 a) * ((Real.sqrt (D : ℝ) : ℂ) * ((Real.sqrt (eigE a) : ℂ))⁻¹) *
                (((Real.sqrt (eigE b) : ℂ))⁻¹ * (Real.sqrt (D : ℝ) : ℂ) *
                  (∑ w2, star (UE w2 b) * Ψ (mergeRE r2 w2 u))) =
              (((Real.sqrt (eigE a) : ℂ))⁻¹ * ((Real.sqrt (eigE b) : ℂ))⁻¹) * (D : ℂ) *
                ∑ w1, ∑ w2, UE w1 a * star (UE w2 b) * (star (Ψ (mergeRE r1 w1 u)) * Ψ (mergeRE r2 w2 u)) := fun u => by
            rw [← hsqD_mul]
            have hprod : (∑ w1, star (Ψ (mergeRE r1 w1 u)) * UE w1 a) *
                (∑ w2, star (UE w2 b) * Ψ (mergeRE r2 w2 u)) =
                ∑ w1, ∑ w2, UE w1 a * star (UE w2 b) * (star (Ψ (mergeRE r1 w1 u)) * Ψ (mergeRE r2 w2 u)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w1 _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w2 _ => by ring
            rw [← hprod]; ring
          simp_rw [hexp, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          trans ∑ w1, ∑ w2, UE w1 a * star (UE w2 b) *
              (∑ u, star (Ψ (mergeRE r1 w1 u)) * Ψ (mergeRE r2 w2 u))
          · refine Finset.sum_congr rfl fun w1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w2 _ => by rw [Finset.mul_sum]
          · simp_rw [hsum_u]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w2 _ => by ring
        · rw [hρE_eig a b]
          by_cases hab : a = b
          · subst hab
            by_cases hr : r1 = r2
            · subst hr
              simp only [↓reduceIte, and_self, hsqa]
              rw [mul_assoc (eigE a : ℂ)⁻¹, ← mul_assoc (D : ℂ), mul_inv_cancel₀ hD_ne, one_mul,
                  inv_mul_cancel₀ heig_ne]
            · simp [hr]
          · simp [hab]
      · have hab : a ≠ b := fun h => hb (h ▸ ha)
        simp [wVec, hb, hab]
    · simp [wVec, ha]
  let K_main : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) →
      Matrix (Fin 7 → Fin D) (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ)) ℂ :=
    fun a => Matrix.of fun x u => ∑ r : Fin D, V_enc x r * star (wVec a r u)
  let P_supp : Matrix (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ)) _ ℂ :=
    ∑ a, (K_main a)ᴴ * K_main a
  have hKmain_gram : ∀ a u1 u2,
      ((K_main a)ᴴ * K_main a) u1 u2 = ∑ r : Fin D, wVec a r u1 * star (wVec a r u2) := fun a u1 u2 => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K_main, Matrix.of_apply, star_sum, star_mul, star_star]
    trans ∑ r1 : Fin D, ∑ r2 : Fin D,
        (∑ x : Fin 7 → Fin D, star (V_enc x r1) * V_enc x r2) * (wVec a r1 u1 * star (wVec a r2 u2))
    · trans ∑ x : Fin 7 → Fin D, ∑ r1 : Fin D, ∑ r2 : Fin D,
          (star (V_enc x r1) * V_enc x r2) * (wVec a r1 u1 * star (wVec a r2 u2))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r2 _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r2 _ => by rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun r1 _ => ?_
      have hterm : ∀ r2 : Fin D, (∑ x : Fin 7 → Fin D, star (V_enc x r1) * V_enc x r2) = if r1 = r2 then 1 else 0 := fun r2 => by
        have h := congrFun (congrFun hiso r1) r2
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      simp_rw [hterm]
      rw [Finset.sum_eq_single r1]
      · simp
      · intro r2 _ hr2; simp [Ne.symm hr2]
      · intro hm; exact absurd (Finset.mem_univ r1) hm
  have hPsupp_herm : P_suppᴴ = P_supp := by
    dsimp only [P_supp]; rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPsupp_sq : P_supp * P_supp = P_supp := by
    ext u1 u3
    simp only [Matrix.mul_apply, P_supp, Matrix.sum_apply, hKmain_gram]
    trans ∑ a1, ∑ r1 : Fin D, ∑ a2, ∑ r2 : Fin D,
        wVec a1 r1 u1 * (∑ u2, star (wVec a1 r1 u2) * wVec a2 r2 u2) * star (wVec a2 r2 u3)
    · trans ∑ u2, ∑ a1, ∑ r1 : Fin D, ∑ a2, ∑ r2 : Fin D,
          wVec a1 r1 u1 * (star (wVec a1 r1 u2) * wVec a2 r2 u2) * star (wVec a2 r2 u3)
      · refine Finset.sum_congr rfl fun u2 _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r2 _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r2 _ => by rw [Finset.mul_sum, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun r1 _ => ?_
      simp_rw [hwVec_orth]
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single r1]
        · by_cases ha : 0 < eigE a1
          · simp [ha]
          · simp [wVec, ha]
        · intro r2 _ hr2; simp [Ne.symm hr2]
        · intro hm; exact absurd (Finset.mem_univ r1) hm
      · intro a2 _ ha2; refine Finset.sum_eq_zero fun r2 _ => by simp [Ne.symm ha2]
      · intro hm; exact absurd (Finset.mem_univ a1) hm
  let Q : Matrix (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ)) _ ℂ := 1 - P_supp
  have hQ_herm : Qᴴ = Q := by dsimp only [Q]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPsupp_herm]
  have hQ_sq : Q * Q = Q := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hPsupp_sq]
    abel
  let K_comp : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ) →
      Matrix (Fin 7 → Fin D) (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ)) ℂ :=
    fun z => Matrix.of fun x u => V_enc x ⟨0, hD0⟩ * Q z u
  have hKcomp_sum : ∑ z, (K_comp z)ᴴ * K_comp z = Q := by
    ext u1 u2
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K_comp, Matrix.of_apply, star_mul]
    have h1 : ∀ z, ∑ x : Fin 7 → Fin D, star (Q z u1) * star (V_enc x ⟨0, hD0⟩) * (V_enc x ⟨0, hD0⟩ * Q z u2) =
        (∑ x : Fin 7 → Fin D, star (V_enc x ⟨0, hD0⟩) * V_enc x ⟨0, hD0⟩) * (star (Q z u1) * Q z u2) := fun z => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [h1]
    have hv0 : ∑ x : Fin 7 → Fin D, star (V_enc x ⟨0, hD0⟩) * V_enc x ⟨0, hD0⟩ = 1 := by
      have h := congrFun (congrFun hiso ⟨0, hD0⟩) ⟨0, hD0⟩
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    simp_rw [hv0, one_mul]
    have hqq : (Qᴴ * Q) u1 u2 = Q u1 u2 := by rw [hQ_herm, hQ_sq]
    rw [← hqq]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  -- Evaluate action of `liftKrausR (K_main a)` and `liftKrausR (K_comp z)` on `ρ_{R, Eᶜ}`:
  let Y := insert 0 (embedPlayers8 Eᶜ)
  let eYcE : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ ≃ Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) :=
    Equiv.cast (congrArg (Quantum.SubCfg (fun _ : Fin 8 => D)) (hcompl_ins E))
  have hmerge_match : ∀ (y : Quantum.SubCfg (fun _ : Fin 8 => D) Y)
      (w : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ),
      Ψ (Quantum.mergeCfg Y y w) =
      Ψ (mergeRE (y ⟨0, Finset.mem_insert_self 0 _⟩) (eYcE w) (fun p => y ⟨p.1, Finset.mem_insert_of_mem p.2⟩)) := by
    intro y w; congr 1; funext v
    refine Fin.cases (by simp [Quantum.mergeCfg, mergeRE, eRE, Y]) (fun p => ?_) v
    have hp0 : p.succ ≠ 0 := Fin.succ_ne_zero p
    by_cases hpE : p ∈ E
    · have hpE8 : p.succ ∈ embedPlayers8 E := Finset.mem_image_of_mem _ hpE
      have hpY : p.succ ∉ Y := by
        intro hm; rcases Finset.mem_insert.mp hm with h0 | hm'
        · exact hp0 h0
        · rcases Finset.mem_image.mp hm' with ⟨q, hqEc, hqp⟩
          exact Finset.mem_compl.mp hqEc ((Fin.succ_injective _ hqp) ▸ hpE)
      have hcast_w : eYcE w ⟨p.succ, hpE8⟩ = w ⟨p.succ, Finset.mem_compl.mpr hpY⟩ := by
        have h1 : ∀ (S1 S2 : Finset (Fin 8)) (hEq : S1 = S2) (z : Quantum.SubCfg (fun _ : Fin 8 => D) S1)
            (i : Fin 8) (hi1 : i ∈ S1) (hi2 : i ∈ S2),
            (Equiv.cast (congrArg (Quantum.SubCfg (fun _ : Fin 8 => D)) hEq)) z ⟨i, hi2⟩ = z ⟨i, hi1⟩ := by
          rintro S1 _ rfl z i hi1 _; rfl
        exact h1 Yᶜ (embedPlayers8 E) (hcompl_ins E) w p.succ (Finset.mem_compl.mpr hpY) hpE8
      simp only [Quantum.mergeCfg, mergeRE, hpY, ↓reduceDIte, Finset.mem_insert, hpE8, or_true,
        eRE, Equiv.coe_fn_symm_mk, hp0, hcast_w]
    · have hpEc : p ∈ Eᶜ := Finset.mem_compl.mpr hpE
      have hpEc8 : p.succ ∈ embedPlayers8 Eᶜ := Finset.mem_image_of_mem _ hpEc
      have hpY : p.succ ∈ Y := Finset.mem_insert_of_mem hpEc8
      have hpNE : p.succ ∉ insert 0 (embedPlayers8 E) := by
        intro hm; rcases Finset.mem_insert.mp hm with h0 | hm'
        · exact hp0 h0
        · rcases Finset.mem_image.mp hm' with ⟨q, hqE, hqp⟩
          exact hpE ((Fin.succ_injective _ hqp) ▸ hqE)
      have hcast_u : eREcEc.symm (fun q => y ⟨q.1, Finset.mem_insert_of_mem q.2⟩)
          ⟨p.succ, Finset.mem_compl.mpr hpNE⟩ = y ⟨p.succ, hpY⟩ := by
        have h1 : ∀ (S1 S2 : Finset (Fin 8)) (hEq : S1 = S2) (z : Quantum.SubCfg (fun _ : Fin 8 => D) S2)
            (i : Fin 8) (hi1 : i ∈ S1) (hi2 : i ∈ S2),
            (Equiv.cast (congrArg (Quantum.SubCfg (fun _ : Fin 8 => D)) hEq)).symm z ⟨i, hi1⟩ = z ⟨i, hi2⟩ := by
          rintro S1 _ rfl z i hi1 _; rfl
        exact h1 (insert 0 (embedPlayers8 E))ᶜ (embedPlayers8 Eᶜ)
          (by simpa [compl_compl] using hcompl_ins Eᶜ) (fun q => y ⟨q.1, Finset.mem_insert_of_mem q.2⟩)
          p.succ (Finset.mem_compl.mpr hpNE) hpEc8
      simp only [Quantum.mergeCfg, mergeRE, hpY, hpNE, ↓reduceDIte, hcast_u]
  -- Expand `Ψ (mergeRE r w u) = ∑ a, (√(eigE a) / √D) * UE w a * wVec a r u`:
  have hΨ_decomp : ∀ (r : Fin D) (w : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E))
      (u : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ)),
      Ψ (mergeRE r w u) =
      ∑ a : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E),
        (Real.sqrt (eigE a) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * UE w a * wVec a r u := by
    intro r w u
    -- First show `∑ w', star (UE w' a) * Ψ (mergeRE r w' u) = 0` whenever `eigE a = 0`!
    have hzero_a : ∀ a : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E), ¬ (0 < eigE a) →
        ∑ w' : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E), star (UE w' a) * Ψ (mergeRE r w' u) = 0 := by
      intro a hna
      have heig0 : eigE a = 0 := le_antisymm (not_lt.mp hna) (hρE_dm.1.eigenvalues_nonneg a)
      -- Norm squared summed over all `u` equals `D⁻¹ * eigE a = 0`:
      have hns0 : ∑ u' : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ),
          Complex.normSq (∑ w', star (UE w' a) * Ψ (mergeRE r w' u')) = 0 := by
        have hsum_eq : ∑ u' : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ),
            (∑ w', star (UE w' a) * Ψ (mergeRE r w' u')) *
            star (∑ w', star (UE w' a) * Ψ (mergeRE r w' u')) =
            (D : ℂ)⁻¹ * (eigE a : ℂ) := by
          have hexp : ∀ u', (∑ w', star (UE w' a) * Ψ (mergeRE r w' u')) *
              star (∑ w', star (UE w' a) * Ψ (mergeRE r w' u')) =
              ∑ w1, ∑ w2, UE w1 a * star (UE w2 a) * (Ψ (mergeRE r w2 u') * star (Ψ (mergeRE r w1 u'))) := fun u' => by
            simp only [star_sum, star_mul, star_star]
            rw [Finset.sum_mul]
            trans ∑ w2, ∑ w1, UE w1 a * star (UE w2 a) * (Ψ (mergeRE r w2 u') * star (Ψ (mergeRE r w1 u')))
            · refine Finset.sum_congr rfl fun w2 _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w1 _ => by ring
            · exact Finset.sum_comm
          simp_rw [hexp]
          rw [Finset.sum_comm]
          trans ∑ w1, ∑ w2, UE w1 a * star (UE w2 a) *
              (∑ u', Ψ (mergeRE r w2 u') * star (Ψ (mergeRE r w1 u')))
          · refine Finset.sum_congr rfl fun w1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w2 _ => by rw [Finset.mul_sum]
          · have hsu : ∀ w1 w2, ∑ u', Ψ (mergeRE r w2 u') * star (Ψ (mergeRE r w1 u')) = (D : ℂ)⁻¹ * ρE w2 w1 := fun w1 w2 => by
              have h := hρRE_fact r r w2 w1
              simp only [↓reduceIte] at h
              rw [← h]
              simp only [ρRE3, Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.marginal,
                Quantum.ptraceRight, Quantum.pureDensity, Matrix.of_apply, Quantum.mergeEquiv,
                Equiv.symm_symm, Equiv.coe_fn_mk, mergeRE]
              exact Equiv.sum_comp eREcEc.symm fun b =>
                Ψ (Quantum.mergeCfg (insert 0 (embedPlayers8 E)) (eRE.symm ((r, ()), w2)) b) *
                star (Ψ (Quantum.mergeCfg (insert 0 (embedPlayers8 E)) (eRE.symm ((r, ()), w1)) b))
            simp_rw [hsu]
            have hda := hρE_eig a a
            simp only [↓reduceIte] at hda
            rw [← hda, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w2 _ => by ring
        rw [heig0, Complex.ofReal_zero, mul_zero] at hsum_eq
        have hre := congrArg Complex.re hsum_eq
        simp only [Complex.re_sum, Complex.zero_re] at hre
        have hpt : ∀ u', ((∑ w', star (UE w' a) * Ψ (mergeRE r w' u')) *
            star (∑ w', star (UE w' a) * Ψ (mergeRE r w' u'))).re =
            Complex.normSq (∑ w', star (UE w' a) * Ψ (mergeRE r w' u')) := fun u' => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [← hre]
        exact Finset.sum_congr rfl fun u' _ => (hpt u').symm
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ => Complex.normSq_nonneg _).mp hns0 u (Finset.mem_univ u)
      exact Complex.normSq_eq_zero.mp hu0
    have hterm : ∀ a, (Real.sqrt (eigE a) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * UE w a * wVec a r u =
        UE w a * ∑ w', star (UE w' a) * Ψ (mergeRE r w' u) := fun a => by
      dsimp only [wVec]
      by_cases ha : 0 < eigE a
      · have hsq_ne : (Real.sqrt (eigE a) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr ha)
        simp only [ha, ↓reduceIte]
        calc (Real.sqrt (eigE a) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * UE w a *
              (((Real.sqrt (eigE a) : ℂ))⁻¹ * (Real.sqrt (D : ℝ) : ℂ) * ∑ w', star (UE w' a) * Ψ (mergeRE r w' u))
            = ((Real.sqrt (eigE a) : ℂ) * ((Real.sqrt (eigE a) : ℂ))⁻¹) *
              (((Real.sqrt (D : ℝ) : ℂ))⁻¹ * (Real.sqrt (D : ℝ) : ℂ)) *
              (UE w a * ∑ w', star (UE w' a) * Ψ (mergeRE r w' u)) := by ring
          _ = UE w a * ∑ w', star (UE w' a) * Ψ (mergeRE r w' u) := by
              rw [mul_inv_cancel₀ hsq_ne, inv_mul_cancel₀ hsqrt_ne, one_mul, one_mul]
      · simp only [ha, ↓reduceIte, mul_zero, hzero_a a ha]
    simp_rw [hterm]
    symm
    trans ∑ w', (∑ a, UE w a * star (UE w' a)) * Ψ (mergeRE r w' u)
    · trans ∑ a, ∑ w', UE w a * star (UE w' a) * Ψ (mergeRE r w' u)
      · refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w' _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w' _ => by rw [Finset.sum_mul]
    · have huR : ∀ w', ∑ a, UE w a * star (UE w' a) = if w = w' then 1 else 0 := fun w' => by
        have h := congrFun (congrFun hUE_R w) w'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      simp_rw [huR]
      rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ w) hm
  -- Action of `liftKrausR (K_main a)` and `liftKrausR (K_comp z)` on `ψ_w y := Ψ (mergeCfg Y y w)`:
  let ψ : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ → (Quantum.SubCfg (fun _ : Fin 8 => D) Y → ℂ) :=
    fun w y => Ψ (Quantum.mergeCfg Y y w)
  have hact_main : ∀ (a : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E))
      (w : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ),
      liftKrausR (K_main a) *ᵥ ψ w = ((Real.sqrt (eigE a) : ℂ) * UE (eYcE w) a) • Ψ := by
    intro a w
    funext x
    let eY : Quantum.SubCfg (fun _ : Fin 8 => D) Y ≃
        Fin D × Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ) :=
      { toFun := fun y => (y ⟨0, Finset.mem_insert_self 0 _⟩, fun p => y ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
        invFun := fun p ⟨v, hv⟩ =>
          if hv0 : v = 0 then p.1
          else p.2 ⟨v, (Finset.mem_insert.mp hv).resolve_left hv0⟩
        left_inv := fun y => by
          funext ⟨v, hv⟩; by_cases hv0 : v = 0
          · subst hv0; simp
          · simp [hv0]
        right_inv := fun ⟨r', u'⟩ => Prod.ext (by simp) (by
          funext ⟨v, hv⟩
          have hv0 : v ≠ 0 := by rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact Fin.succ_ne_zero q
          simp [hv0]) }
    simp only [Matrix.mulVec, dotProduct, liftKrausR, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x 0)]
    · have hterm : ∀ u : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ),
          (if x 0 = eY.symm (x 0, u) ⟨0, Finset.mem_insert_self 0 _⟩ then
            K_main a (fun p => x p.succ) (fun p => eY.symm (x 0, u) ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
          else 0) * ψ w (eY.symm (x 0, u)) =
          K_main a (fun p => x p.succ) u * Ψ (mergeRE (x 0) (eYcE w) u) := fun u => by
        have hr0 : eY.symm (x 0, u) ⟨0, Finset.mem_insert_self 0 _⟩ = x 0 := by simp [eY]
        have hu_eq : (fun p : ↥(embedPlayers8 Eᶜ) => eY.symm (x 0, u) ⟨p.1, Finset.mem_insert_of_mem p.2⟩) = u := by
          funext ⟨v, hv⟩
          have hv0 : v ≠ 0 := by rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact Fin.succ_ne_zero q
          simp [eY, hv0]
        simp only [hr0, ↓reduceIte, hu_eq, ψ, hmerge_match]
      simp_rw [hterm, hΨ_decomp, K_main, Matrix.of_apply]
      trans ∑ b, ∑ r : Fin D,
          (V_enc (fun p => x p.succ) r * ((Real.sqrt (eigE b) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * UE (eYcE w) b)) *
          (∑ u, star (wVec a r u) * wVec b (x 0) u)
      · trans ∑ u, ∑ b, ∑ r : Fin D,
            (V_enc (fun p => x p.succ) r * ((Real.sqrt (eigE b) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * UE (eYcE w) b)) *
            (star (wVec a r u) * wVec b (x 0) u)
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          trans ∑ r : Fin D, ∑ b,
              (V_enc (fun p => x p.succ) r * ((Real.sqrt (eigE b) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * UE (eYcE w) b)) *
              (star (wVec a r u) * wVec b (x 0) u)
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          · exact Finset.sum_comm
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      · simp_rw [hwVec_orth]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single (x 0)]
          · by_cases ha : 0 < eigE a
            · simp only [ha, and_self, ↓reduceIte, mul_one, V_enc, Matrix.of_apply]
              have hx_eq : Fin.cases (x 0) (fun p : Fin 7 => x p.succ) = x := by
                funext v; refine Fin.cases rfl (fun _ => rfl) v
              rw [hx_eq]
              calc (Real.sqrt (D : ℝ) : ℂ) * Ψ x *
                    ((Real.sqrt (eigE a) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * UE (eYcE w) a)
                  = ((Real.sqrt (D : ℝ) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹) *
                      ((Real.sqrt (eigE a) : ℂ) * UE (eYcE w) a * Ψ x) := by ring
                _ = (Real.sqrt (eigE a) : ℂ) * UE (eYcE w) a * Ψ x := by rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
            · have heig0 : eigE a = 0 := le_antisymm (not_lt.mp ha) (hρE_dm.1.eigenvalues_nonneg a)
              simp [heig0]
          · intro r _ hr; simp [hr]
          · intro hm; exact absurd (Finset.mem_univ (x 0)) hm
        · intro b _ hb; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hb]
        · intro hm; exact absurd (Finset.mem_univ a) hm
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun u _ => ?_
      have hr0 : eY.symm (r', u) ⟨0, Finset.mem_insert_self 0 _⟩ = r' := by simp [eY]
      simp [hr0, Ne.symm hr']
    · intro hm; exact absurd (Finset.mem_univ (x 0)) hm
  have hact_comp : ∀ (z : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ))
      (w : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ),
      liftKrausR (K_comp z) *ᵥ ψ w = 0 := by
    intro z w
    funext x
    let eY : Quantum.SubCfg (fun _ : Fin 8 => D) Y ≃
        Fin D × Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ) :=
      { toFun := fun y => (y ⟨0, Finset.mem_insert_self 0 _⟩, fun p => y ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
        invFun := fun p ⟨v, hv⟩ =>
          if hv0 : v = 0 then p.1
          else p.2 ⟨v, (Finset.mem_insert.mp hv).resolve_left hv0⟩
        left_inv := fun y => by
          funext ⟨v, hv⟩; by_cases hv0 : v = 0
          · subst hv0; simp
          · simp [hv0]
        right_inv := fun ⟨r', u'⟩ => Prod.ext (by simp) (by
          funext ⟨v, hv⟩
          have hv0 : v ≠ 0 := by rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact Fin.succ_ne_zero q
          simp [hv0]) }
    simp only [Matrix.mulVec, dotProduct, liftKrausR, Matrix.of_apply, Pi.zero_apply]
    rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x 0)]
    · have hterm : ∀ u : Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ),
          (if x 0 = eY.symm (x 0, u) ⟨0, Finset.mem_insert_self 0 _⟩ then
            K_comp z (fun p => x p.succ) (fun p => eY.symm (x 0, u) ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
          else 0) * ψ w (eY.symm (x 0, u)) =
          V_enc (fun p => x p.succ) ⟨0, hD0⟩ * (Q z u * Ψ (mergeRE (x 0) (eYcE w) u)) := fun u => by
        have hr0 : eY.symm (x 0, u) ⟨0, Finset.mem_insert_self 0 _⟩ = x 0 := by simp [eY]
        have hu_eq : (fun p : ↥(embedPlayers8 Eᶜ) => eY.symm (x 0, u) ⟨p.1, Finset.mem_insert_of_mem p.2⟩) = u := by
          funext ⟨v, hv⟩
          have hv0 : v ≠ 0 := by rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact Fin.succ_ne_zero q
          simp [eY, hv0]
        simp only [hr0, ↓reduceIte, hu_eq, ψ, hmerge_match, K_comp, Matrix.of_apply, mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum, hΨ_decomp]
      have hQw : ∀ b, ∑ u, Q z u * wVec b (x 0) u = 0 := fun b => by
        have hPw : ∑ u, P_supp z u * wVec b (x 0) u = wVec b (x 0) z := by
          simp only [P_supp, Matrix.sum_apply, hKmain_gram]
          trans ∑ a, ∑ r : Fin D, wVec a r z * ∑ u, star (wVec a r u) * wVec b (x 0) u
          · trans ∑ u, ∑ a, ∑ r : Fin D, wVec a r z * (star (wVec a r u) * wVec b (x 0) u)
            · refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
          · simp_rw [hwVec_orth]
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single (x 0)]
              · by_cases hb : 0 < eigE b
                · simp [hb]
                · simp [wVec, hb]
              · intro r _ hr; simp [hr]
              · intro hm; exact absurd (Finset.mem_univ (x 0)) hm
            · intro a _ ha; refine Finset.sum_eq_zero fun r _ => by simp [ha]
            · intro hm; exact absurd (Finset.mem_univ b) hm
        simp only [Q, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hPw, Matrix.one_apply]
        rw [Finset.sum_eq_single z]
        · simp
        · intro u _ hu; simp [Ne.symm hu]
        · intro hm; exact absurd (Finset.mem_univ z) hm
      have hsum0 : ∑ u, Q z u * ∑ b, (Real.sqrt (eigE b) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * UE (eYcE w) b * wVec b (x 0) u = 0 := by
        trans ∑ b, ((Real.sqrt (eigE b) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * UE (eYcE w) b) * ∑ u, Q z u * wVec b (x 0) u
        · trans ∑ u, ∑ b, ((Real.sqrt (eigE b) : ℂ) * ((Real.sqrt (D : ℝ) : ℂ))⁻¹ * UE (eYcE w) b) * (Q z u * wVec b (x 0) u)
          · refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
        · exact Finset.sum_eq_zero fun b _ => by rw [hQw b, mul_zero]
      rw [hsum0, mul_zero]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun u _ => ?_
      have hr0 : eY.symm (r', u) ⟨0, Finset.mem_insert_self 0 _⟩ = r' := by simp [eY]
      simp [hr0, Ne.symm hr']
    · intro hm; exact absurd (Finset.mem_univ (x 0)) hm
  -- Package `K_main ⊕ K_comp` into a `Fin m`-indexed Kraus family:
  let idxTy := Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 E) ⊕
    Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ)
  let m := Fintype.card idxTy
  let eIdx : idxTy ≃ Fin m := Fintype.equivFin idxTy
  let K : Fin m → Matrix (Fin 7 → Fin D) (Quantum.SubCfg (fun _ : Fin 8 => D) (embedPlayers8 Eᶜ)) ℂ :=
    fun i => Sum.elim K_main K_comp (eIdx.symm i)
  refine ⟨m, K, ?_, ?_⟩
  · rw [← Equiv.sum_comp eIdx]
    dsimp only [K, idxTy]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    change P_supp + ∑ z, (K_comp z)ᴴ * K_comp z = 1
    rw [hKcomp_sum]; dsimp only [Q]; abel
  · have hmarg_sum : Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) Y =
        ∑ w : Quantum.SubCfg (fun _ : Fin 8 => D) Yᶜ, Quantum.pureDensity (ψ w) := by
      ext y1 y2
      simp [Quantum.marginal, Quantum.ptraceRight, Quantum.pureDensity, Quantum.mergeEquiv, ψ, Matrix.sum_apply]
    have hconj_pure : ∀ (L : Matrix (Fin 8 → Fin D) (Quantum.SubCfg (fun _ : Fin 8 => D) Y) ℂ)
        (v : Quantum.SubCfg (fun _ : Fin 8 => D) Y → ℂ),
        L * Quantum.pureDensity v * Lᴴ = Quantum.pureDensity (L *ᵥ v) := fun L v => by
      ext x1 x2
      simp only [Matrix.mul_apply, Quantum.pureDensity, Matrix.of_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct, star_sum, star_mul]
      trans ∑ y2, ∑ y1, L x1 y1 * (v y1 * star (v y2)) * star (L x2 y2)
      · refine Finset.sum_congr rfl fun y2 _ => Finset.sum_mul _ _ _
      · rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y2 _ => by ring
    rw [← Equiv.sum_comp eIdx]
    dsimp only [K, idxTy]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    change (∑ a, liftKrausR (K_main a) * Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) Y *
        (liftKrausR (K_main a))ᴴ) +
      (∑ z, liftKrausR (K_comp z) * Quantum.marginal (d := fun _ : Fin 8 => D) (Quantum.pureDensity Ψ) Y *
        (liftKrausR (K_comp z))ᴴ) = Quantum.pureDensity Ψ
    rw [hmarg_sum]
    have hcomp0 : ∑ z, liftKrausR (K_comp z) * (∑ w, Quantum.pureDensity (ψ w)) * (liftKrausR (K_comp z))ᴴ = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [hconj_pure, hact_comp z w]
      ext x1 x2; simp [Quantum.pureDensity]
    rw [hcomp0, add_zero]
    have hmain_sum : ∀ a, liftKrausR (K_main a) * (∑ w, Quantum.pureDensity (ψ w)) * (liftKrausR (K_main a))ᴴ =
        (eigE a : ℂ) • Quantum.pureDensity Ψ := fun a => by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      simp_rw [hconj_pure, hact_main a]
      have hsc_pure : ∀ (c : ℂ), Quantum.pureDensity (c • Ψ) = (c * star c) • Quantum.pureDensity Ψ := fun c => by
        ext x1 x2; simp only [Quantum.pureDensity, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.smul_apply, star_mul]; ring
      simp_rw [hsc_pure, ← Finset.sum_smul]
      congr 1
      rw [← Equiv.sum_comp eYcE.symm]
      have hsqa : (Real.sqrt (eigE a) : ℂ) * (Real.sqrt (eigE a) : ℂ) = (eigE a : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hρE_dm.1.eigenvalues_nonneg a)
      have hstar_sqa : star (Real.sqrt (eigE a) : ℂ) = (Real.sqrt (eigE a) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hterm : ∀ w, (Real.sqrt (eigE a) : ℂ) * UE w a * star ((Real.sqrt (eigE a) : ℂ) * UE w a) =
          (eigE a : ℂ) * (star (UE w a) * UE w a) := fun w => by
        simp only [star_mul, hstar_sqa]
        calc (Real.sqrt (eigE a) : ℂ) * UE w a * (star (UE w a) * (Real.sqrt (eigE a) : ℂ))
            = ((Real.sqrt (eigE a) : ℂ) * (Real.sqrt (eigE a) : ℂ)) * (star (UE w a) * UE w a) := by ring
          _ = (eigE a : ℂ) * (star (UE w a) * UE w a) := by rw [hsqa]
      simp_rw [Equiv.apply_symm_apply, hterm, ← Finset.mul_sum]
      have hcol : ∑ w, star (UE w a) * UE w a = 1 := by
        have h := congrFun (congrFun hUE_L a) a
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
      rw [hcol, mul_one]
    simp_rw [hmain_sum, ← Finset.sum_smul]
    have htr1 : ∑ a, (eigE a : ℂ) = 1 := by
      have h := Quantum.sum_eigenvalues_eq_one hρE_dm
      exact_mod_cast h
    rw [htr1, one_smul]

/-- **M1 Theorem 1 (Erasure-Correcting Code Rigidity, `r4_cost.tex` Theorem 1, `appK_qss.tex` L282)**:
For every `D ≥ 2`:
1. A 7-qudit erasure-correcting code encoding 1 qudit of dimension `D` that corrects all
   unauthorized erasures of `Γ_F` (resp. `Γ_NF`) exists if and only if `D = 2^k` (`k ≥ 1`)
   (resp. `Odd D`).
2. Every such code `V_enc` has reference-code state `bellCodeVec V_enc` with exact matroid
   entropies `HasMatroidEntropies isF D` and is locally unitarily equivalent to a multi-qudit
   Weyl stabilizer state (of qubits for `Γ_F` and of odd prime-power qudits for `Γ_NF`). -/
theorem thm1_erasure_code_rigidity (isF : Bool) {D : ℕ} (hD : 2 ≤ D) :
    ((∃ V_enc : Matrix (Fin 7 → Fin D) (Fin D) ℂ, IsErasureCode7 isF D V_enc) ↔
      (if isF then ∃ k : ℕ, 1 ≤ k ∧ D = 2 ^ k else Odd D)) ∧
    (∀ V_enc : Matrix (Fin 7 → Fin D) (Fin D) ℂ, IsErasureCode7 isF D V_enc →
      HasMatroidEntropies isF D (bellCodeVec V_enc) ∧
      IsLocalUnitaryWeylStabilizerState D (bellCodeVec V_enc)
        (fun _ q => if isF then ∀ i, q i = 2 else ∀ i, Odd (q i))) :=
  ⟨⟨fun ⟨V_enc, hcode⟩ => (thm1_entropic_rigidity isF hD).1.mp ⟨bellCodeVec V_enc, (erasure_code_fwd isF hD V_enc hcode).1⟩,
    erasure_code_converse isF hD⟩,
   erasure_code_fwd isF hD⟩

/-! ### Corollary 1: Local-Unitary Uniqueness of Steane's `[[7, 1, 3]]` Code (`D = 2`) -/

/-- The `[7, 3, 4]` binary simplex stabilizer label subgroup on `Fin 7 → ZMod 2 × ZMod 2`
(in `A, B, C, W, X, Y, Z` order): `{(u, v, w, u+v, u+w, v+w, u+v+w)}`. -/
def steaneSimplexCode : AddSubgroup (Fin 7 → ZMod 2 × ZMod 2) :=
  AddMonoidHom.range
    { toFun := fun (t : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) =>
        ![t.1, t.2.1, t.2.2, t.1 + t.2.1, t.1 + t.2.2, t.2.1 + t.2.2, t.1 + t.2.1 + t.2.2]
      map_zero' := by funext p; fin_cases p <;> simp
      map_add' := fun a b => by funext p; fin_cases p <;> simp <;> abel }

noncomputable instance : Fintype ↥steaneSimplexCode := Fintype.ofFinite _

/-- The rank-2 orthogonal projector onto Steane's `[[7, 1, 3]]` quantum error-correcting code
subspace in `(ℂ^2)^{⊗ 7}`. -/
noncomputable def steaneCodeProj : Matrix (Fin 7 → Fin 2) (Fin 7 → Fin 2) ℂ :=
  ((64 : ℂ))⁻¹ • ∑ f : ↥steaneSimplexCode, globalLocalOp (fun p : Fin 7 => Layer3.pauliW2 (f.1 p))

private lemma pauliW2_mul_explicit (p q : ZMod 2 × ZMod 2) :
    Layer3.pauliW2 p * Layer3.pauliW2 q =
      (if p.2 = 1 ∧ q.1 = 1 then (-1 : ℂ) else 1) • Layer3.pauliW2 (p + q) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases p with ⟨a, b⟩; rcases q with ⟨a', b'⟩
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  ext i j
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
    rcases hcases a' with rfl | rfl <;> rcases hcases b' with rfl | rfl <;>
    fin_cases i <;> fin_cases j <;>
    simp [Layer3.pauliW2, Matrix.mul_apply, Fin.sum_univ_two, h11]

private lemma pauliW2_conj_pauliW2 (p q : ZMod 2 × ZMod 2) :
    Layer3.pauliW2 p * Layer3.pauliW2 q * (Layer3.pauliW2 p)ᴴ =
      (if p.1 * q.2 + p.2 * q.1 = 1 then (-1 : ℂ) else 1) • Layer3.pauliW2 q := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases p with ⟨a, b⟩; rcases q with ⟨a', b'⟩
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  ext i j
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
    rcases hcases a' with rfl | rfl <;> rcases hcases b' with rfl | rfl <;>
    fin_cases i <;> fin_cases j <;>
    simp [Layer3.pauliW2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11]

private lemma steane_simplex_even_overlap :
    ∀ u v w u' v' w' : ZMod 2,
      (∏ p : Fin 7,
        if (![u, v, w, u + v, u + w, v + w, u + v + w] p = 1 ∧
            ![u', v', w', u' + v', u' + w', v' + w', u' + v' + w'] p = 1)
        then (-1 : ℤ) else 1) = 1 := by
  decide

private lemma steane_pauli_mul (f g : ↥steaneSimplexCode) :
    globalLocalOp (fun p : Fin 7 => Layer3.pauliW2 (f.1 p)) *
      globalLocalOp (fun p : Fin 7 => Layer3.pauliW2 (g.1 p)) =
    globalLocalOp (fun p : Fin 7 => Layer3.pauliW2 ((f + g).1 p)) := by
  rw [globalLocalOp_mul]
  have hfn : (fun p : Fin 7 => Layer3.pauliW2 (f.1 p) * Layer3.pauliW2 (g.1 p)) =
      fun p => (if (f.1 p).2 = 1 ∧ (g.1 p).1 = 1 then (-1 : ℂ) else 1) • Layer3.pauliW2 ((f + g).1 p) :=
    funext fun p => pauliW2_mul_explicit (f.1 p) (g.1 p)
  rw [hfn, globalLocalOp_smul]
  rcases f.2 with ⟨⟨u, v, w⟩, hfeq⟩
  rcases g.2 with ⟨⟨u', v', w'⟩, hgeq⟩
  have hprod : (∏ p : Fin 7, if (f.1 p).2 = 1 ∧ (g.1 p).1 = 1 then (-1 : ℂ) else 1) = 1 := by
    have hZ := steane_simplex_even_overlap u.2 v.2 w.2 u'.1 v'.1 w'.1
    have hC : (∏ p : Fin 7,
        ((if (![u.2, v.2, w.2, u.2 + v.2, u.2 + w.2, v.2 + w.2, u.2 + v.2 + w.2] p = 1 ∧
              ![u'.1, v'.1, w'.1, u'.1 + v'.1, u'.1 + w'.1, v'.1 + w'.1, u'.1 + v'.1 + w'.1] p = 1)
          then (-1 : ℤ) else 1 : ℤ) : ℂ)) = 1 := by exact_mod_cast hZ
    trans (∏ p : Fin 7,
        ((if (![u.2, v.2, w.2, u.2 + v.2, u.2 + w.2, v.2 + w.2, u.2 + v.2 + w.2] p = 1 ∧
              ![u'.1, v'.1, w'.1, u'.1 + v'.1, u'.1 + w'.1, v'.1 + w'.1, u'.1 + v'.1 + w'.1] p = 1)
          then (-1 : ℤ) else 1 : ℤ) : ℂ))
    · refine Finset.prod_congr rfl fun p _ => ?_
      have hfp : (f.1 p).2 = ![u.2, v.2, w.2, u.2 + v.2, u.2 + w.2, v.2 + w.2, u.2 + v.2 + w.2] p := by
        rw [← hfeq]; fin_cases p <;> rfl
      have hgp : (g.1 p).1 = ![u'.1, v'.1, w'.1, u'.1 + v'.1, u'.1 + w'.1, v'.1 + w'.1, u'.1 + v'.1 + w'.1] p := by
        rw [← hgeq]; fin_cases p <;> rfl
      rw [hfp, hgp]; split_ifs <;> simp
    · exact hC
  rw [hprod, one_smul]

/-- **M1 Corollary 1 (`cor1_steane_code_uniqueness`, `r4_cost.tex` L16, `appK_qss.tex` L293)**:
Every 7-qubit erasure-correcting code encoding 1 logical qubit that corrects all unauthorized
erasures of the Fano plane `Γ_F` is locally unitarily equivalent to Steane's `[[7, 1, 3]]` code. -/
theorem cor1_steane_code_uniqueness
    {V_enc : Matrix (Fin 7 → Fin 2) (Fin 2) ℂ}
    (hcode : IsErasureCode7 true 2 V_enc) :
    ∃ U : Fin 7 → Matrix.unitaryGroup (Fin 2) ℂ,
      globalLocalOp (fun p => (U p : Matrix (Fin 2) (Fin 2) ℂ)) * (V_enc * V_encᴴ) *
        (globalLocalOp (fun p => (U p : Matrix (Fin 2) (Fin 2) ℂ)))ᴴ = steaneCodeProj := by
  classical
  have hD : 2 ≤ 2 := le_rfl
  rcases (thm1_erasure_code_rigidity true hD).2 V_enc hcode with ⟨hmat, hstab⟩
  rcases hstab with
    ⟨J, q, hq_nz, ζ, T, L, instFL, α, _hq_pp, hq_ge2, hprod, hq2, hζ_prim,
     hT_unit, hL_card, hα_unit, hα_fix, hproj⟩
  let _ : ∀ i : Fin J, NeZero (q i) := hq_nz
  let _ : Fintype ↥L := instFL
  -- 1. Force `J = 1`, `q 0 = 2`, `ζ 0 = -1`, and reduce `multiWeyl q ζ` to `Layer3.pauliW2`:
  have hJ1 : J = 1 := by
    have h2J : 2 ^ J = 2 := by
      calc 2 ^ J = ∏ _i : Fin J, 2 := by simp
        _ = ∏ i : Fin J, q i := Finset.prod_congr rfl fun i _ => (hq2 i).symm
        _ = 2 := hprod
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hJ0 : J = 0 := by omega
      rw [hJ0] at h2J; norm_num at h2J
    · have h4 : 2 ^ 2 ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  let i0 : Fin J := ⟨0, by omega⟩
  have hq0 : q i0 = 2 := hq2 i0
  have hζ0 : ζ i0 = -1 := by
    have hsq : (ζ i0) ^ 2 = 1 := hq0 ▸ (hζ_prim i0).pow_eq_one
    have hne1 : ζ i0 ≠ 1 := by
      intro h1
      have hdvd := (hζ_prim i0).dvd_of_pow_eq_one 1 (by simpa using h1)
      rw [hq0] at hdvd; omega
    have hfac : (ζ i0 - 1) * (ζ i0 + 1) = 0 := by linear_combination hsq
    have hadd : ζ i0 + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    linear_combination hadd
  let eIdx : OperatorRigidity.MultiIdx q ≃ Fin 2 :=
    { toFun := fun f => OperatorRigidity.zmod2EquivFin2 (cast (congrArg ZMod hq0) (f i0))
      invFun := fun a i => cast (congrArg ZMod (hq2 i).symm) (OperatorRigidity.zmod2EquivFin2.symm a)
      left_inv := fun f => by
        funext i; have hi : i = i0 := Fin.ext (by have := i.2; omega)
        subst hi; simp
      right_inv := fun a => by simp }
  let ePh : OperatorRigidity.MultiPhase q ≃+ (ZMod 2 × ZMod 2) :=
    { toFun := fun p => (cast (congrArg ZMod hq0) (p i0).1, cast (congrArg ZMod hq0) (p i0).2)
      invFun := fun ab i => (cast (congrArg ZMod (hq2 i).symm) ab.1, cast (congrArg ZMod (hq2 i).symm) ab.2)
      left_inv := fun p => by
        funext i; have hi : i = i0 := Fin.ext (by have := i.2; omega)
        subst hi; ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp
      map_add' := fun p1 p2 => by
        have hcast_add : ∀ {n m : ℕ} (h : n = m) (x y : ZMod n),
            cast (congrArg ZMod h) (x + y) = cast (congrArg ZMod h) x + cast (congrArg ZMod h) y := by
          rintro n _ rfl x y; rfl
        exact Prod.ext (hcast_add hq0 _ _) (hcast_add hq0 _ _) }
  let Pidx : Matrix (OperatorRigidity.MultiIdx q) (Fin 2) ℂ :=
    Matrix.of fun r c => if eIdx r = c then 1 else 0
  have hPidx_L : Pidxᴴ * Pidx = 1 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pidx, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (eIdx.symm a)]
    · by_cases hab : a = b <;> simp [hab]
    · intro r _ hr; have hne : eIdx r ≠ a := fun h => hr (eIdx.injective (by simpa using h))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hPidx_R : Pidx * Pidxᴴ = 1 := by
    ext r1 r2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pidx, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (eIdx r1)]
    · by_cases h : r1 = r2
      · subst h; simp
      · have hne : eIdx r2 ≠ eIdx r1 := fun heq => h (eIdx.injective heq.symm)
        simp [h, hne]
    · intro c _ hc; simp [Ne.symm hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hmultiWeyl_pauli : ∀ p : OperatorRigidity.MultiPhase q,
      Pidxᴴ * OperatorRigidity.multiWeyl q ζ p * Pidx = Layer3.pauliW2 (ePh p) := by
    intro p
    rw [← OperatorRigidity.weylOp_two_eq_pauliW2]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pidx, Matrix.of_apply]
    rw [Finset.sum_eq_single (eIdx.symm b)]
    · rw [Finset.sum_eq_single (eIdx.symm a)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul, mul_one]
        unfold OperatorRigidity.multiWeyl
        simp only [Matrix.of_apply]
        rw [Finset.prod_eq_single i0]
        · have hweyl_cast : ∀ {n : ℕ} [NeZero n] (hn : n = 2) (z : ℂ) (hz : z = -1)
              (ab : ZMod n × ZMod n) (x y : ZMod n),
              OperatorRigidity.weylOp n z ab x y =
              OperatorRigidity.weylOp 2 (-1)
                (cast (congrArg ZMod hn) ab.1, cast (congrArg ZMod hn) ab.2)
                (cast (congrArg ZMod hn) x) (cast (congrArg ZMod hn) y) := by
            rintro n _ rfl z rfl ⟨a1, a2⟩ x y; rfl
          have h1 := hweyl_cast hq0 (ζ i0) hζ0 (p i0) (eIdx.symm a i0) (eIdx.symm b i0)
          have hxa : cast (congrArg ZMod hq0) (eIdx.symm a i0) = OperatorRigidity.zmod2EquivFin2.symm a := by
            simp [eIdx]
          have hxb : cast (congrArg ZMod hq0) (eIdx.symm b i0) = OperatorRigidity.zmod2EquivFin2.symm b := by
            simp [eIdx]
          rw [hxa, hxb] at h1
          simpa [Matrix.reindex_apply, Matrix.submatrix_apply, ePh] using h1
        · intro i _ hi; exfalso; exact hi (Fin.ext (by have := i.2; omega))
        · intro hm; exact absurd (Finset.mem_univ i0) hm
      · intro r _ hr; have hne : eIdx r ≠ a := fun h => hr (eIdx.injective (by simpa using h)); simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r _ hr; have hne : eIdx r ≠ b := fun h => hr (eIdx.injective (by simpa using h)); simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let T2m : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ := fun v => T v * Pidx
  have hT2_unit : ∀ v : Fin 8, T2m v ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun v => by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    dsimp only [T2m]
    calc (T v * Pidx)ᴴ * (T v * Pidx) = Pidxᴴ * ((T v)ᴴ * T v) * Pidx := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(hT_unit v).1, Matrix.mul_one, hPidx_L]
  have hTW_eq : ∀ (v : Fin 8) (p : OperatorRigidity.MultiPhase q),
      T v * OperatorRigidity.multiWeyl q ζ p * (T v)ᴴ =
      T2m v * Layer3.pauliW2 (ePh p) * (T2m v)ᴴ := fun v p => by
    dsimp only [T2m]
    rw [← hmultiWeyl_pauli p, Matrix.conjTranspose_mul]
    calc T v * OperatorRigidity.multiWeyl q ζ p * (T v)ᴴ
        = T v * ((Pidx * Pidxᴴ) * OperatorRigidity.multiWeyl q ζ p * (Pidx * Pidxᴴ)) * (T v)ᴴ := by
            rw [hPidx_R, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- 2. Transfer `L` to `L8 ≤ (ZMod 2 × ZMod 2) × (Fin 7 → ZMod 2 × ZMod 2)` and extract `L2 = ker fst`:
  let V := ZMod 2 × ZMod 2
  let e8 : (Fin 8 → OperatorRigidity.MultiPhase q) ≃+ (V × (Fin 7 → V)) :=
    { toFun := fun f => (ePh (f 0), fun p => ePh (f p.succ))
      invFun := fun p v => Fin.cases (ePh.symm p.1) (fun i => ePh.symm (p.2 i)) v
      left_inv := fun f => by funext v; refine Fin.cases (by simp) (fun i => by simp) v
      right_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (by funext i; simp)
      map_add' := fun f g => Prod.ext (map_add ePh _ _) (funext fun i => map_add ePh _ _) }
  let L' : AddSubgroup (V × (Fin 7 → V)) := L.map e8.toAddMonoidHom
  let L2 : AddSubgroup (Fin 7 → V) := L'.comap (AddMonoidHom.inr V (Fin 7 → V))
  have hproj_card := weylStab_proj_card_of_entropy hD hmat hprod hζ_prim hT_unit hL_card hα_fix hproj
  have hV_card : Nat.card V = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  have hprRT_card : ∀ S : Finset (Fin 7),
      Nat.card ↥(L'.map (M1Lean.prRT S)) =
        Nat.card ↥(L'.map (AddMonoidHom.fst V (Fin 7 → V))) *
          (Nat.card V) ^ (Layer3.ag32Rank (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)) - 1) := by
    intro S
    let Y := insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)
    have hfst : Nat.card ↥(L'.map (AddMonoidHom.fst V (Fin 7 → V))) = 4 := by
      let e0 : ↥(L.map (projSet8 {0})) ≃ ↥(L'.map (AddMonoidHom.fst V (Fin 7 → V))) :=
        { toFun := fun x => ⟨ePh (x.1 0), by
              rcases x.2 with ⟨g, hg, hfg⟩
              refine ⟨e8 g, ⟨g, hg, rfl⟩, ?_⟩
              have h0 := congrFun hfg 0; simpa [projSet8, e8] using congrArg ePh h0⟩
          invFun := fun y => ⟨fun v => if v = 0 then ePh.symm y.1 else 0, by
              rcases y.2 with ⟨p, ⟨g, hg, hgp⟩, hpa⟩
              refine ⟨g, hg, funext fun v => ?_⟩
              by_cases hv : v = 0
              · subst hv
                simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mem_singleton, ↓reduceIte]
                have h1 := congrArg Prod.fst hgp; dsimp [e8] at h1
                exact ePh.injective (by simpa using h1.trans hpa)
              · simp [projSet8, hv]⟩
          left_inv := fun x => by
            rcases x with ⟨f, g, hg, hfg⟩
            apply Subtype.ext; funext v; by_cases hv : v = 0
            · subst hv; simp
            · have h1 := congrFun hfg v
              simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mem_singleton, hv, ↓reduceIte] at h1
              simp [hv, ← h1]
          right_inv := fun y => Subtype.ext (by simp) }
      rw [← Nat.card_congr e0, hproj_card {0}]
      have hr0 : matroidRank8 true {0} = 1 := rfl
      rw [hr0]; norm_num
    let eS : ↥(L.map (projSet8 Y)) ≃ ↥(L'.map (M1Lean.prRT S)) :=
      { toFun := fun x => ⟨(ePh (x.1 0), fun p => ePh (x.1 p.1.succ)), by
            rcases x.2 with ⟨g, hg, hfg⟩
            refine ⟨e8 g, ⟨g, hg, rfl⟩, Prod.ext ?_ (funext fun ⟨p, hp⟩ => ?_)⟩
            · have h0 := congrFun hfg 0
              have h0Y : (0 : Fin 8) ∈ Y := Finset.mem_insert_self 0 _
              simpa [projSet8, h0Y, e8, M1Lean.prRT] using congrArg ePh h0
            · have hpY : p.succ ∈ Y := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
              have hp_eq := congrFun hfg p.succ
              simpa [projSet8, hpY, e8, M1Lean.prRT] using congrArg ePh hp_eq⟩
        invFun := fun y =>
          ⟨fun v => if hv : v = 0 then ePh.symm y.1.1
            else if hS : (v.pred hv) ∈ S then ePh.symm (y.1.2 ⟨v.pred hv, hS⟩) else 0, by
            rcases y.2 with ⟨p, ⟨g, hg, hgp⟩, hpa⟩
            refine ⟨g, hg, funext fun v => ?_⟩
            by_cases hv : v = 0
            · subst hv
              have h0Y : (0 : Fin 8) ∈ Y := Finset.mem_insert_self 0 _
              simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h0Y, ↓reduceIte, ↓reduceDIte]
              have h1 := congrArg Prod.fst hpa; have h2 := congrArg Prod.fst hgp
              exact ePh.injective (by simpa [M1Lean.prRT, e8] using h2.trans h1)
            · have hv_eq : (v.pred hv).succ = v := Fin.succ_pred v hv
              by_cases hS : v.pred hv ∈ S
              · have hvY : v ∈ Y := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v.pred hv, hS, hv_eq⟩)
                simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hvY, hv, hS, ↓reduceIte, ↓reduceDIte]
                have h1 := congrFun (congrArg Prod.snd hpa) ⟨v.pred hv, hS⟩
                have h2 := congrFun (congrArg Prod.snd hgp) (v.pred hv)
                exact ePh.injective (by simpa [M1Lean.prRT, e8, hv_eq] using h2.trans h1)
              · have hvY : v ∉ Y := by
                  intro hm; rcases Finset.mem_insert.mp hm with rfl | hm'
                  · exact hv rfl
                  · rcases Finset.mem_map.mp hm' with ⟨q', hqS, hqv⟩
                    exact hS ((Fin.succ_injective _ (hqv.trans hv_eq.symm)) ▸ hqS)
                simp [projSet8, hvY, hv, hS]⟩
        left_inv := fun x => by
          rcases x with ⟨f, g, hg, hfg⟩
          apply Subtype.ext; funext v; by_cases hv : v = 0
          · subst hv; simp
          · have hv_eq : (v.pred hv).succ = v := Fin.succ_pred v hv
            by_cases hS : v.pred hv ∈ S
            · simp [hv, hS, hv_eq]
            · have hvY : v ∉ Y := by
                intro hm; rcases Finset.mem_insert.mp hm with rfl | hm'
                · exact hv rfl
                · rcases Finset.mem_map.mp hm' with ⟨q', hqS, hqv⟩
                  exact hS ((Fin.succ_injective _ (hqv.trans hv_eq.symm)) ▸ hqS)
              have h1 := congrFun hfg v
              simp only [projSet8, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hvY, ↓reduceIte] at h1
              simp [hv, hS, ← h1]
        right_inv := fun y => by
          rcases y with ⟨⟨a, u⟩, _⟩
          apply Subtype.ext; apply Prod.ext
          · simp
          · funext ⟨p, hp⟩; simp [Fin.succ_ne_zero p, hp] }
    rw [← Nat.card_congr eS, hproj_card Y, hfst, hV_card]
    have hge1 : 1 ≤ Layer3.ag32Rank Y := by
      have hc : 1 ≤ Y.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 _⟩
      unfold Layer3.ag32Rank; split_ifs <;> omega
    change (2 ^ 2) ^ Layer3.ag32Rank Y = 4 * 4 ^ (Layer3.ag32Rank Y - 1)
    rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ← pow_succ', Nat.sub_add_cancel hge1]
  -- 3. Normal form of `L2`: `∃ M : Fin 7 → (V ≃+ V)`, `f ∈ L2 ↔ (fun p => (M p).symm (f p)) ∈ steaneSimplexCode`!
  have hL2_norm : ∃ M : Fin 7 → (V ≃+ V),
      ∀ f : Fin 7 → V, f ∈ L2 ↔ (fun p => (M p).symm (f p)) ∈ steaneSimplexCode := by
    have hcard_L2_proj : ∀ (S : Finset (Fin 7)) (k : ℕ),
        Layer3.ag32Rank (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)) = k + 1 →
        Nat.card ↥(L2.map (M1Lean.projPlayers S)) = 4 ^ k := by
      intro S k hrk
      have hT := hprRT_card S; rw [hrk, Nat.add_sub_cancel, hV_card] at hT
      -- Reuse exact fiber-kernel counting on `res : L'.map (prRT S) →+ L'.map fst`:
      let res : ↥(L'.map (M1Lean.prRT S)) →+ ↥(L'.map (AddMonoidHom.fst V (Fin 7 → V))) :=
        { toFun := fun p => ⟨p.1.1, by
            rcases p.2 with ⟨⟨r, f⟩, hrf, heq⟩
            exact ⟨(r, f), hrf, congrArg Prod.fst heq⟩⟩
          map_zero' := by ext <;> rfl
          map_add' := fun _ _ => by ext <;> rfl }
      have hsurj : Function.Surjective res := by
        rintro ⟨r0, ⟨⟨r', f⟩, hrf, hr'⟩⟩; dsimp at hr'; subst hr'
        exact ⟨⟨(r', fun i => f i.1), ⟨(r', f), hrf, rfl⟩⟩, rfl⟩
      have hrange : Nat.card ↥res.range = Nat.card ↥(L'.map (AddMonoidHom.fst V (Fin 7 → V))) := by
        rw [AddMonoidHom.range_eq_top.mpr hsurj]; exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
      have eKer : ↥res.ker ≃ ↥(L2.map (M1Lean.projPlayers S)) :=
        { toFun := fun x => ⟨x.1.1.2, by
            have hx0 : x.1.1.1 = 0 := congrArg Subtype.val x.2
            rcases x.1.2 with ⟨⟨r, f⟩, hrf, heq⟩
            have hr0 : r = 0 := by have := congrArg Prod.fst heq; dsimp [M1Lean.prRT] at this; rw [this, hx0]
            subst hr0; exact ⟨f, hrf, congrArg Prod.snd heq⟩⟩
          invFun := fun y => ⟨⟨(0, y.1), by
            rcases y.2 with ⟨f, hf, hfy⟩; exact ⟨(0, f), hf, Prod.ext rfl hfy⟩⟩, by ext <;> rfl⟩
          left_inv := fun x => by
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext
            · exact (congrArg Subtype.val x.2).symm
            · rfl
          right_inv := fun _ => by ext <;> rfl }
      have hc := M1Lean.nat_card_eq_range_mul_ker res
      rw [hrange, Nat.card_congr eKer, hT] at hc
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hc.symm
    have hL2_card : Nat.card ↥L2 = 64 := by
      have hU := hcard_L2_proj Finset.univ 3 (by decide)
      have eU : ↥L2 ≃ ↥(L2.map (M1Lean.projPlayers Finset.univ)) :=
        { toFun := fun f => ⟨fun i => f.1 i.1, ⟨f.1, f.2, rfl⟩⟩
          invFun := fun g => ⟨fun i => g.1 ⟨i, Finset.mem_univ i⟩, by
            rcases g.2 with ⟨f, hf, hfg⟩; have heq : (fun i : Fin 7 => g.1 ⟨i, Finset.mem_univ i⟩) = f := by rw [← hfg]; rfl
            rw [heq]; exact hf⟩
          left_inv := fun _ => by ext <;> rfl
          right_inv := fun _ => by ext <;> rfl }
      rw [Nat.card_congr eU, hU]; norm_num
    have hcard3 : ∀ (i j k : Fin 7) (m : ℕ), i ≠ j → i ≠ k → j ≠ k →
        Layer3.ag32Rank (insert 0 (({i, j, k} : Finset (Fin 7)).map ⟨Fin.succ, Fin.succ_injective _⟩)) = m + 1 →
        Nat.card ↥(L2.map (M1Lean.coord3 i j k)) = 4 ^ m := by
      intro i j k m hij hik hjk hrk
      have hi : i ∈ ({i, j, k} : Finset (Fin 7)) := by simp
      have hj : j ∈ ({i, j, k} : Finset (Fin 7)) := by simp
      have hk : k ∈ ({i, j, k} : Finset (Fin 7)) := by simp
      let e : ↥(L2.map (M1Lean.projPlayers {i, j, k})) ≃ ↥(L2.map (M1Lean.coord3 i j k)) :=
        { toFun := fun p => ⟨(p.1 ⟨i, hi⟩, p.1 ⟨j, hj⟩, p.1 ⟨k, hk⟩), by
            rcases p.2 with ⟨f, hf, hfp⟩; exact ⟨f, hf, by rw [← hfp]; rfl⟩⟩
          invFun := fun q => ⟨fun x => if x.1 = i then q.1.1 else if x.1 = j then q.1.2.1 else q.1.2.2, by
            rcases q.2 with ⟨f, hf, hfq⟩; refine ⟨f, hf, ?_⟩; rw [← hfq]; funext x
            have hx := x.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx | hx | hx
            · simp [M1Lean.projPlayers, M1Lean.coord3, hx]
            · simp [M1Lean.projPlayers, M1Lean.coord3, hx, hij.symm]
            · simp [M1Lean.projPlayers, M1Lean.coord3, hx, hik.symm, hjk.symm]⟩
          left_inv := fun p => by
            rcases p with ⟨g, f, hf, rfl⟩; apply Subtype.ext; funext x
            have hx := x.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx | hx | hx
            · simp [M1Lean.projPlayers, hx]
            · simp [M1Lean.projPlayers, hx, hij.symm]
            · simp [M1Lean.projPlayers, hx, hik.symm, hjk.symm]
          right_inv := fun q => by
            rcases q with ⟨⟨a, b, c⟩, _⟩; apply Subtype.ext; simp [hij.symm, hik.symm, hjk.symm] }
      rw [← Nat.card_congr e]; exact hcard_L2_proj {i, j, k} m hrk
    let pABC : ↥L2 →+ V × V × V := (M1Lean.coord3 0 1 2).comp L2.subtype
    have hpABC_bij : Function.Bijective pABC := by
      have hr : pABC.range = L2.map (M1Lean.coord3 0 1 2) := by
        ext x; simp [pABC, AddMonoidHom.mem_range, AddSubgroup.mem_map]
      have hrc : Nat.card ↥pABC.range = 64 := by
        rw [hr, hcard3 0 1 2 3 (by decide) (by decide) (by decide) (by decide)]; norm_num
      have hker : Nat.card ↥pABC.ker = 1 := by
        have h1 := M1Lean.nat_card_eq_range_mul_ker pABC
        rw [hL2_card, hrc] at h1; omega
      have hinj : Function.Injective pABC := fun x y hxy => by
        have hsub : x - y ∈ pABC.ker := by change pABC (x - y) = 0; rw [map_sub, hxy, sub_self]
        rcases Nat.card_eq_one_iff_exists.mp hker with ⟨a, ha⟩
        exact sub_eq_zero.mp (congrArg Subtype.val ((ha ⟨x - y, hsub⟩).trans (ha 0).symm))
      exact M1Lean.bijective_of_injective_of_card_eq hinj (by
        rw [hL2_card, Nat.card_eq_fintype_card]; simp [V, ZMod.card])
    let eABC : V × V × V ≃+ ↥L2 := (AddEquiv.ofBijective pABC hpABC_bij).symm
    have he0 : ∀ u v w, (eABC (u, v, w)).1 0 = u := fun u v w =>
      congrArg Prod.fst ((AddEquiv.ofBijective pABC hpABC_bij).apply_symm_apply (u, v, w))
    have he1 : ∀ u v w, (eABC (u, v, w)).1 1 = v := fun u v w =>
      congrArg (fun p => p.2.1) ((AddEquiv.ofBijective pABC hpABC_bij).apply_symm_apply (u, v, w))
    have he2 : ∀ u v w, (eABC (u, v, w)).1 2 = w := fun u v w =>
      congrArg (fun p => p.2.2) ((AddEquiv.ofBijective pABC hpABC_bij).apply_symm_apply (u, v, w))
    let ΦA (P : Fin 7) : V →+ V :=
      { toFun := fun u => (eABC (u, 0, 0)).1 P
        map_zero' := by change (eABC 0).1 P = 0; rw [map_zero]; rfl
        map_add' := fun u1 u2 => by
          have hadd : (u1 + u2, (0 : V), (0 : V)) = (u1, 0, 0) + (u2, 0, 0) := by simp
          rw [hadd, map_add]; rfl }
    let ΦB (P : Fin 7) : V →+ V :=
      { toFun := fun v => (eABC (0, v, 0)).1 P
        map_zero' := by change (eABC 0).1 P = 0; rw [map_zero]; rfl
        map_add' := fun v1 v2 => by
          have hadd : ((0 : V), v1 + v2, (0 : V)) = (0, v1, 0) + (0, v2, 0) := by simp
          rw [hadd, map_add]; rfl }
    let ΦC (P : Fin 7) : V →+ V :=
      { toFun := fun w => (eABC (0, 0, w)).1 P
        map_zero' := by change (eABC 0).1 P = 0; rw [map_zero]; rfl
        map_add' := fun w1 w2 => by
          have hadd : ((0 : V), (0 : V), w1 + w2) = (0, 0, w1) + (0, 0, w2) := by simp
          rw [hadd, map_add]; rfl }
    have hcoord : ∀ P u v w, (eABC (u, v, w)).1 P = ΦA P u + ΦB P v + ΦC P w := fun P u v w => by
      have hsplit : (u, v, w) = (u, 0, 0) + (0, v, 0) + (0, 0, w) := by simp
      rw [hsplit, map_add, map_add]; rfl
    have hfunc3 : ∀ i j k : Fin 7, Nat.card ↥(L2.map (M1Lean.coord3 i j k)) = 16 →
        (∀ a b : V, ∃ f ∈ L2, f i = a ∧ f j = b) → ∀ f ∈ L2, f i = 0 → f j = 0 → f k = 0 := by
      intro i j k hc hcov f hf hfi hfj
      let pr12 : ↥(L2.map (M1Lean.coord3 i j k)) →+ V × V :=
        { toFun := fun p => (p.1.1, p.1.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hsurj : Function.Surjective pr12 := fun ⟨a, b⟩ => by
        rcases hcov a b with ⟨g, hg, hgi, hgj⟩; exact ⟨⟨(g i, g j, g k), ⟨g, hg, rfl⟩⟩, Prod.ext hgi hgj⟩
      have hinj := (M1Lean.bijective_of_surjective_of_card_eq hsurj (by rw [hc, Nat.card_prod, hV_card])).1
      exact congrArg (fun p => p.1.2.2) (hinj (a₁ := ⟨(f i, f j, f k), ⟨f, hf, rfl⟩⟩) (a₂ := 0) (Prod.ext hfi hfj))
    have hinj4 : ∀ i j k : Fin 7, Nat.card ↥(L2.map (M1Lean.coord3 i j k)) = 64 →
        ∀ f ∈ L2, f i = 0 → f j = 0 → f k = 0 → f = 0 := by
      intro i j k hc f hf hfi hfj hfk
      let p : ↥L2 →+ V × V × V := (M1Lean.coord3 i j k).comp L2.subtype
      have hr : p.range = L2.map (M1Lean.coord3 i j k) := by ext x; simp [p, AddMonoidHom.mem_range, AddSubgroup.mem_map]
      have hker : Nat.card ↥p.ker = 1 := by
        have h1 := M1Lean.nat_card_eq_range_mul_ker p; rw [hL2_card, hr, hc] at h1; omega
      have hmem : (⟨f, hf⟩ : ↥L2) ∈ p.ker := Prod.ext hfi (Prod.ext hfj hfk)
      rcases Nat.card_eq_one_iff_exists.mp hker with ⟨a, ha⟩
      exact congrArg (fun x => x.1.1) ((ha ⟨⟨f, hf⟩, hmem⟩).trans (ha 0).symm)
    have hΦC3 : ∀ w, ΦC 3 w = 0 := fun w => hfunc3 0 1 3 (hcard3 0 1 3 2 (by decide) (by decide) (by decide) (by decide))
      (fun a b => ⟨(eABC (a, b, 0)).1, (eABC (a, b, 0)).2, he0 a b 0, he1 a b 0⟩)
      (eABC (0, 0, w)).1 (eABC (0, 0, w)).2 (he0 0 0 w) (he1 0 0 w)
    have hΦB4 : ∀ v, ΦB 4 v = 0 := fun v => hfunc3 0 2 4 (hcard3 0 2 4 2 (by decide) (by decide) (by decide) (by decide))
      (fun a c => ⟨(eABC (a, 0, c)).1, (eABC (a, 0, c)).2, he0 a 0 c, he2 a 0 c⟩)
      (eABC (0, v, 0)).1 (eABC (0, v, 0)).2 (he0 0 v 0) (he2 0 v 0)
    have hΦA5 : ∀ u, ΦA 5 u = 0 := fun u => hfunc3 1 2 5 (hcard3 1 2 5 2 (by decide) (by decide) (by decide) (by decide))
      (fun b c => ⟨(eABC (0, b, c)).1, (eABC (0, b, c)).2, he1 0 b c, he2 0 b c⟩)
      (eABC (u, 0, 0)).1 (eABC (u, 0, 0)).2 (he1 u 0 0) (he2 u 0 0)
    let mkA : ∀ φ : V →+ V, (∀ x, φ x = 0 → x = 0) → V ≃+ V := fun φ hφ =>
      AddEquiv.ofBijective φ (Finite.injective_iff_bijective.mp fun x y hxy =>
        sub_eq_zero.mp (hφ (x - y) (by rw [map_sub, hxy, sub_self])))
    let eA3 := mkA (ΦA 3) fun u hu => by
      have hf := hinj4 1 2 3 (hcard3 1 2 3 3 (by decide) (by decide) (by decide) (by decide))
        (eABC (u, 0, 0)).1 (eABC (u, 0, 0)).2 (he1 u 0 0) (he2 u 0 0) hu
      simpa [he0] using congrFun hf 0
    let eB3 := mkA (ΦB 3) fun v hv => by
      have hf := hinj4 0 2 3 (hcard3 0 2 3 3 (by decide) (by decide) (by decide) (by decide))
        (eABC (0, v, 0)).1 (eABC (0, v, 0)).2 (he0 0 v 0) (he2 0 v 0) hv
      simpa [he1] using congrFun hf 1
    let eA4 := mkA (ΦA 4) fun u hu => by
      have hf := hinj4 1 2 4 (hcard3 1 2 4 3 (by decide) (by decide) (by decide) (by decide))
        (eABC (u, 0, 0)).1 (eABC (u, 0, 0)).2 (he1 u 0 0) (he2 u 0 0) hu
      simpa [he0] using congrFun hf 0
    let eC4 := mkA (ΦC 4) fun w hw => by
      have hf := hinj4 0 1 4 (hcard3 0 1 4 3 (by decide) (by decide) (by decide) (by decide))
        (eABC (0, 0, w)).1 (eABC (0, 0, w)).2 (he0 0 0 w) (he1 0 0 w) hw
      simpa [he2] using congrFun hf 2
    let eB5 := mkA (ΦB 5) fun v hv => by
      have hf := hinj4 0 2 5 (hcard3 0 2 5 3 (by decide) (by decide) (by decide) (by decide))
        (eABC (0, v, 0)).1 (eABC (0, v, 0)).2 (he0 0 v 0) (he2 0 v 0) hv
      simpa [he1] using congrFun hf 1
    let eC5 := mkA (ΦC 5) fun w hw => by
      have hf := hinj4 0 1 5 (hcard3 0 1 5 3 (by decide) (by decide) (by decide) (by decide))
        (eABC (0, 0, w)).1 (eABC (0, 0, w)).2 (he0 0 0 w) (he1 0 0 w) hw
      simpa [he2] using congrFun hf 2
    let eA6 := mkA (ΦA 6) fun u hu => by
      have hf := hinj4 1 2 6 (hcard3 1 2 6 3 (by decide) (by decide) (by decide) (by decide))
        (eABC (u, 0, 0)).1 (eABC (u, 0, 0)).2 (he1 u 0 0) (he2 u 0 0) hu
      simpa [he0] using congrFun hf 0
    let eB6 := mkA (ΦB 6) fun v hv => by
      have hf := hinj4 0 2 6 (hcard3 0 2 6 3 (by decide) (by decide) (by decide) (by decide))
        (eABC (0, v, 0)).1 (eABC (0, v, 0)).2 (he0 0 v 0) (he2 0 v 0) hv
      simpa [he1] using congrFun hf 1
    let eC6 := mkA (ΦC 6) fun w hw => by
      have hf := hinj4 0 1 6 (hcard3 0 1 6 3 (by decide) (by decide) (by decide) (by decide))
        (eABC (0, 0, w)).1 (eABC (0, 0, w)).2 (he0 0 0 w) (he1 0 0 w) hw
      simpa [he2] using congrFun hf 2
    have hV2 : ∀ x : V, x + x = 0 := by decide
    have hV_eq_of_add0 : ∀ x y : V, x + y = 0 → x = y := by decide
    have hCWZ := hfunc3 2 3 6 (hcard3 2 3 6 2 (by decide) (by decide) (by decide) (by decide)) (fun c w0 => by
      let u0 := eA3.symm w0
      refine ⟨(eABC (u0, 0, c)).1, (eABC (u0, 0, c)).2, he2 u0 0 c, ?_⟩
      rw [hcoord 3 u0 0 c, map_zero, hΦC3 c, add_zero, add_zero]; exact eA3.apply_symm_apply w0)
    have hBXZ := hfunc3 1 4 6 (hcard3 1 4 6 2 (by decide) (by decide) (by decide) (by decide)) (fun b x0 => by
      let u0 := eA4.symm x0
      refine ⟨(eABC (u0, b, 0)).1, (eABC (u0, b, 0)).2, he1 u0 b 0, ?_⟩
      rw [hcoord 4 u0 b 0, hΦB4 b, map_zero, add_zero, add_zero]; exact eA4.apply_symm_apply x0)
    have hAYZ := hfunc3 0 5 6 (hcard3 0 5 6 2 (by decide) (by decide) (by decide) (by decide)) (fun a y0 => by
      let v0 := eB5.symm y0
      refine ⟨(eABC (a, v0, 0)).1, (eABC (a, v0, 0)).2, he0 a v0 0, ?_⟩
      rw [hcoord 5 a v0 0, hΦA5 a, map_zero, zero_add, add_zero]; exact eB5.apply_symm_apply y0)
    have h3_link : ∀ x : V, eB3 (eB6.symm x) = eA3 (eA6.symm x) := fun x => by
      let u := eA6.symm x; let v := eB3.symm (eA3 u)
      have hz := hCWZ (eABC (u, v, 0)).1 (eABC (u, v, 0)).2 (he2 u v 0) (by
        rw [hcoord 3 u v 0, hΦC3 0, add_zero]; change eA3 u + eB3 v = 0
        simp [v, hV2])
      rw [hcoord 6 u v 0, map_zero, add_zero] at hz
      have hbv : eB6 v = x := by
        change eA6 (eA6.symm x) + eB6 v = 0 at hz
        rw [eA6.apply_symm_apply] at hz
        exact (hV_eq_of_add0 x (eB6 v) hz).symm
      have hv_eq : v = eB6.symm x := eB6.injective (by simp [hbv])
      rw [← hv_eq]; simp [u, v]
    have h4_link : ∀ x : V, eC4 (eC6.symm x) = eA4 (eA6.symm x) := fun x => by
      let u := eA6.symm x; let w := eC4.symm (eA4 u)
      have hz := hBXZ (eABC (u, 0, w)).1 (eABC (u, 0, w)).2 (he1 u 0 w) (by
        rw [hcoord 4 u 0 w, hΦB4 0, add_zero]; change eA4 u + eC4 w = 0
        simp [w, hV2])
      rw [hcoord 6 u 0 w, map_zero, add_zero] at hz
      have hcw : eC6 w = x := by
        change eA6 (eA6.symm x) + eC6 w = 0 at hz
        rw [eA6.apply_symm_apply] at hz
        exact (hV_eq_of_add0 x (eC6 w) hz).symm
      have hw_eq : w = eC6.symm x := eC6.injective (by simp [hcw])
      rw [← hw_eq]; simp [u, w]
    have h5_link : ∀ x : V, eC5 (eC6.symm x) = eB5 (eB6.symm x) := fun x => by
      let v := eB6.symm x; let w := eC5.symm (eB5 v)
      have hz := hAYZ (eABC (0, v, w)).1 (eABC (0, v, w)).2 (he0 0 v w) (by
        rw [hcoord 5 0 v w, hΦA5 0, zero_add]; change eB5 v + eC5 w = 0
        simp [w, hV2])
      rw [hcoord 6 0 v w, map_zero, zero_add] at hz
      have hcw : eC6 w = x := by
        change eB6 (eB6.symm x) + eC6 w = 0 at hz
        rw [eB6.apply_symm_apply] at hz
        exact (hV_eq_of_add0 x (eC6 w) hz).symm
      have hw_eq : w = eC6.symm x := eC6.injective (by simp [hcw])
      rw [← hw_eq]; simp [v, w]
    let M : Fin 7 → (V ≃+ V) :=
      ![eA6.symm, eB6.symm, eC6.symm, eA6.symm.trans eA3, eA6.symm.trans eA4, eB6.symm.trans eB5, AddEquiv.refl V]
    refine ⟨M, fun f => ?_⟩
    constructor
    · intro hf
      let u := eA6 (f 0); let v := eB6 (f 1); let w := eC6 (f 2)
      have hf_eq : f = (eABC (eA6.symm u, eB6.symm v, eC6.symm w)).1 := by
        have h1 : (⟨f, hf⟩ : ↥L2) = eABC (f 0, f 1, f 2) := (eABC.apply_symm_apply ⟨f, hf⟩).symm
        simpa [u, v, w] using congrArg Subtype.val h1
      refine ⟨(u, v, w), funext fun p => ?_⟩
      rw [hf_eq]
      fin_cases p
      · simp [M, he0]
      · simp [M, he1]
      · simp [M, he2]
      · change u + v = (eA6.symm.trans eA3).symm ((eABC (eA6.symm u, eB6.symm v, eC6.symm w)).1 3)
        rw [hcoord 3, hΦC3, add_zero]
        change u + v = eA6 (eA3.symm (eA3 (eA6.symm u) + eB3 (eB6.symm v)))
        rw [h3_link v, ← map_add eA3, eA3.symm_apply_apply, ← map_add eA6.symm, eA6.apply_symm_apply]
      · change u + w = (eA6.symm.trans eA4).symm ((eABC (eA6.symm u, eB6.symm v, eC6.symm w)).1 4)
        rw [hcoord 4, hΦB4, add_zero]
        change u + w = eA6 (eA4.symm (eA4 (eA6.symm u) + eC4 (eC6.symm w)))
        rw [h4_link w, ← map_add eA4, eA4.symm_apply_apply, ← map_add eA6.symm, eA6.apply_symm_apply]
      · change v + w = (eB6.symm.trans eB5).symm ((eABC (eA6.symm u, eB6.symm v, eC6.symm w)).1 5)
        rw [hcoord 5, hΦA5, zero_add]
        change v + w = eB6 (eB5.symm (eB5 (eB6.symm v) + eC5 (eC6.symm w)))
        rw [h5_link w, ← map_add eB5, eB5.symm_apply_apply, ← map_add eB6.symm, eB6.apply_symm_apply]
      · change u + v + w = (eABC (eA6.symm u, eB6.symm v, eC6.symm w)).1 6
        rw [hcoord 6]
        change u + v + w = eA6 (eA6.symm u) + eB6 (eB6.symm v) + eC6 (eC6.symm w)
        simp
    · rintro ⟨⟨u, v, w⟩, hfeq⟩
      have hf_eq : f = (eABC (eA6.symm u, eB6.symm v, eC6.symm w)).1 := by
        funext p
        have hp := congrFun hfeq p
        have hfp : f p = M p ((![u, v, w, u + v, u + w, v + w, u + v + w]) p) :=
          (M p).symm.injective (by simpa using hp.symm)
        rw [hfp]
        fin_cases p
        · simp [M, he0]
        · simp [M, he1]
        · simp [M, he2]
        · change (eA6.symm.trans eA3) (u + v) = (eABC (eA6.symm u, eB6.symm v, eC6.symm w)).1 3
          rw [hcoord 3, hΦC3, add_zero]
          change eA3 (eA6.symm (u + v)) = eA3 (eA6.symm u) + eB3 (eB6.symm v)
          rw [map_add eA6.symm, map_add eA3, h3_link v]
        · change (eA6.symm.trans eA4) (u + w) = (eABC (eA6.symm u, eB6.symm v, eC6.symm w)).1 4
          rw [hcoord 4, hΦB4, add_zero]
          change eA4 (eA6.symm (u + w)) = eA4 (eA6.symm u) + eC4 (eC6.symm w)
          rw [map_add eA6.symm, map_add eA4, h4_link w]
        · change (eB6.symm.trans eB5) (v + w) = (eABC (eA6.symm u, eB6.symm v, eC6.symm w)).1 5
          rw [hcoord 5, hΦA5, zero_add]
          change eB5 (eB6.symm (v + w)) = eB5 (eB6.symm v) + eC5 (eC6.symm w)
          rw [map_add eB6.symm, map_add eB5, h5_link w]
        · change u + v + w = (eABC (eA6.symm u, eB6.symm v, eC6.symm w)).1 6
          rw [hcoord 6]
          change u + v + w = eA6 (eA6.symm u) + eB6 (eB6.symm v) + eC6 (eC6.symm w)
          simp
      rw [hf_eq]; exact (eABC (eA6.symm u, eB6.symm v, eC6.symm w)).2
  rcases hL2_norm with ⟨M, hM_iff⟩
  -- 4. Trace out reference `0` in `hproj` and apply single-qubit Cliffords `C p` for `(M p).symm`:
  have hcliff : ∀ p : Fin 7, ∃ (C : Matrix.unitaryGroup (Fin 2) ℂ) (η : V → ℂ),
      ∀ x : V, (C : Matrix (Fin 2) (Fin 2) ℂ) * Layer3.pauliW2 (M p x) * (C : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        η x • Layer3.pauliW2 x := fun p => by
    rcases (Layer3.steane_gl2_symplectic_clifford_uniqueness (M p).symm).2 with ⟨C, η, _, hC⟩
    exact ⟨C, fun x => η (M p x), fun x => by simpa using hC (M p x)⟩
  let C : Fin 7 → Matrix.unitaryGroup (Fin 2) ℂ := fun p => Classical.choose (hcliff p)
  let η : Fin 7 → V → ℂ := fun p => Classical.choose (Classical.choose_spec (hcliff p))
  have hC_conj : ∀ (p : Fin 7) (x : V),
      (C p : Matrix (Fin 2) (Fin 2) ℂ) * Layer3.pauliW2 (M p x) * (C p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      η p x • Layer3.pauliW2 x := fun p => Classical.choose_spec (Classical.choose_spec (hcliff p))
  let U1 : Fin 7 → Matrix.unitaryGroup (Fin 2) ℂ :=
    fun p => C p * (⟨T2m p.succ, hT2_unit p.succ⟩ : Matrix.unitaryGroup (Fin 2) ℂ)⁻¹
  let U1_glob : Matrix (Fin 7 → Fin 2) (Fin 7 → Fin 2) ℂ :=
    globalLocalOp (fun p => (U1 p : Matrix (Fin 2) (Fin 2) ℂ))
  let P1 : Matrix (Fin 7 → Fin 2) (Fin 7 → Fin 2) ℂ := U1_glob * (V_enc * V_encᴴ) * U1_globᴴ
  -- Relate `marginal (pureDensity (bellCodeVec V_enc)) ({0}ᶜ)` to `(2 : ℂ)⁻¹ • (V_enc * V_encᴴ)`:
  let e0c : Quantum.SubCfg (fun _ : Fin 8 => 2) ({0} : Finset (Fin 8))ᶜ ≃ (Fin 7 → Fin 2) :=
    { toFun := fun u p => u ⟨p.succ, by simp⟩
      invFun := fun x ⟨v, hv⟩ => x (v.pred (by simpa using hv))
      left_inv := fun u => by
        funext ⟨v, hv⟩; have hv0 : v ≠ 0 := by simpa using hv
        exact congrArg u (Subtype.ext (Fin.succ_pred v hv0))
      right_inv := fun x => by funext p; simp }
  have hmarg_Venc : Matrix.reindex e0c e0c
      (Quantum.marginal (d := fun _ : Fin 8 => 2) (Quantum.pureDensity (bellCodeVec V_enc)) ({0}ᶜ)) =
      ((2 : ℂ))⁻¹ • (V_enc * V_encᴴ) := by
    have hsq2 : ((Real.sqrt ((2 : ℕ) : ℝ) : ℂ))⁻¹ * ((Real.sqrt ((2 : ℕ) : ℝ) : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ ((2 : ℕ) : ℝ))
    let e0cc : Quantum.SubCfg (fun _ : Fin 8 => 2) (({0} : Finset (Fin 8))ᶜ)ᶜ ≃ Fin 2 :=
      { toFun := fun w => w ⟨0, by simp⟩
        invFun := fun r _ => r
        left_inv := fun w => by
          funext ⟨v, hv⟩
          have hv0 : v = 0 := by simpa using hv
          subst hv0; rfl
        right_inv := fun _ => rfl }
    ext x1 x2
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Quantum.marginal, Quantum.ptraceRight,
      Quantum.pureDensity, Matrix.of_apply, Quantum.mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp e0cc.symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hm : ∀ x : Fin 7 → Fin 2,
        Quantum.mergeCfg ({0}ᶜ) (e0c.symm x) (e0cc.symm r) = Fin.cases r x := fun x => by
      funext v; refine Fin.cases (by simp [Quantum.mergeCfg, e0cc]) (fun p => by simp [Quantum.mergeCfg, e0c]) v
    have hstar_sq2 : star (Real.sqrt ((2 : ℕ) : ℝ) : ℂ) = (Real.sqrt ((2 : ℕ) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hm x1, hm x2]
    simp only [bellCodeVec, Fin.cases_zero, Fin.cases_succ, star_mul, star_inv₀, hstar_sq2]
    calc ((Real.sqrt ((2 : ℕ) : ℝ) : ℂ))⁻¹ * V_enc x1 r * (star (V_enc x2 r) * ((Real.sqrt ((2 : ℕ) : ℝ) : ℂ))⁻¹)
        = (((Real.sqrt ((2 : ℕ) : ℝ) : ℂ))⁻¹ * ((Real.sqrt ((2 : ℕ) : ℝ) : ℂ))⁻¹) * (V_enc x1 r * star (V_enc x2 r)) := by ring
      _ = (2 : ℂ)⁻¹ * (V_enc x1 r * star (V_enc x2 r)) := by rw [hsq2]
  -- Extract the exact stabilizer expansion of `P1` over `steaneSimplexCode`:
  have htr_pauli2 : ∀ g : V, Matrix.trace (Layer3.pauliW2 g) = if g = 0 then (2 : ℂ) else 0 := by
    intro g; rcases g with ⟨a, b⟩
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · simp [Layer3.pauliW2, Matrix.trace, Fin.sum_univ_two]; norm_num; rfl
    · simp [Layer3.pauliW2, Matrix.trace, Fin.sum_univ_two]; decide
    · simp [Layer3.pauliW2, Matrix.trace, Fin.sum_univ_two]; decide
    · simp [Layer3.pauliW2, Matrix.trace, Fin.sum_univ_two]; decide
  let eStL : ↥steaneSimplexCode ≃ {p : ↥L // ePh (p.1 0) = 0} :=
    { toFun := fun f =>
        ⟨⟨e8.symm (0, fun p => M p (f.1 p)), by
            have hmemL2 : (fun p => M p (f.1 p)) ∈ L2 := (hM_iff _).mpr (by simp [f.2])
            rcases hmemL2 with ⟨g, hg, hge⟩
            have hEq : e8.symm (0, fun p => M p (f.1 p)) = g := e8.injective (by simpa using hge.symm)
            rw [hEq]; exact hg⟩, by simp [e8]⟩
      invFun := fun p =>
        ⟨fun i => (M i).symm (ePh (p.1.1 i.succ)), by
          have hmemL2 : (fun i => ePh (p.1.1 i.succ)) ∈ L2 :=
            ⟨p.1.1, p.1.2, Prod.ext p.2 rfl⟩
          exact (hM_iff _).mp hmemL2⟩
      left_inv := fun f => by apply Subtype.ext; funext p; simp [e8]
      right_inv := fun p => by
        apply Subtype.ext; apply Subtype.ext
        apply e8.injective
        simp only [AddEquiv.apply_symm_apply]
        exact Prod.ext p.2.symm (funext fun i => by simp [e8]) }
  let β : ↥steaneSimplexCode → ℂ := fun f => α (eStL f).1 * ∏ p : Fin 7, η p (f.1 p)
  have hP1_exp : P1 = ((64 : ℂ))⁻¹ • ∑ f : ↥steaneSimplexCode, β f • globalLocalOp (fun p => Layer3.pauliW2 (f.1 p)) := by
    have hmarg_rhs : Matrix.reindex e0c e0c
        (Quantum.marginal (d := fun _ : Fin 8 => 2) (Quantum.pureDensity (bellCodeVec V_enc)) ({0}ᶜ)) =
        ((2 : ℂ) ^ 8)⁻¹ • ∑ p : ↥L,
          (if ePh (p.1 0) = 0 then (2 : ℂ) * α p else 0) •
            globalLocalOp (fun i : Fin 7 => T2m i.succ * Layer3.pauliW2 (ePh (p.1 i.succ)) * (T2m i.succ)ᴴ) := by
      rw [hproj]
      have hmarg_smul : ∀ (c : ℂ) (A : Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ),
          Quantum.marginal (d := fun _ : Fin 8 => 2) (c • A) ({0}ᶜ) =
          c • Quantum.marginal (d := fun _ : Fin 8 => 2) A ({0}ᶜ) := fun c A => by
        ext u1 u2; simp [Quantum.marginal, Quantum.ptraceRight, Finset.mul_sum]
      have hmarg_sum : ∀ (F : ↥L → Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ),
          Quantum.marginal (d := fun _ : Fin 8 => 2) (∑ p : ↥L, F p) ({0}ᶜ) =
          ∑ p : ↥L, Quantum.marginal (d := fun _ : Fin 8 => 2) (F p) ({0}ᶜ) := fun F => by
        ext u1 u2; simp [Quantum.marginal, Quantum.ptraceRight, Matrix.sum_apply]; rw [Finset.sum_comm]
      rw [hmarg_smul, hmarg_sum]
      simp_rw [hmarg_smul, hTW_eq, marginal_globalLocalOp]
      ext x1 x2
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      have hprod0 : (∏ v : ↥(({0} : Finset (Fin 8))ᶜ)ᶜ,
          Matrix.trace (T2m v.1 * Layer3.pauliW2 (ePh (p.1 v.1)) * (T2m v.1)ᴴ)) =
          if ePh (p.1 0) = 0 then (2 : ℂ) else 0 := by
        let _ : Unique ↥(({0} : Finset (Fin 8))ᶜ)ᶜ :=
          ⟨⟨⟨0, by simp⟩⟩, fun ⟨v, hv⟩ => Subtype.ext (by simpa using hv)⟩
        rw [Fintype.prod_unique]
        change Matrix.trace (T2m 0 * Layer3.pauliW2 (ePh (p.1 0)) * (T2m 0)ᴴ) = _
        have hL0 : (T2m 0)ᴴ * T2m 0 = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hT2_unit 0)
        rw [Matrix.trace_mul_cycle, hL0, Matrix.one_mul, htr_pauli2]
      rw [hprod0]
      have hsub_eq : subLocalOp ({0}ᶜ) (fun v => T2m v * Layer3.pauliW2 (ePh (p.1 v)) * (T2m v)ᴴ)
          (e0c.symm x1) (e0c.symm x2) =
          globalLocalOp (fun i : Fin 7 => T2m i.succ * Layer3.pauliW2 (ePh (p.1 i.succ)) * (T2m i.succ)ᴴ) x1 x2 := by
        simp only [subLocalOp, globalLocalOp, Matrix.of_apply]
        let e7 : Fin 7 ≃ ↥({0} : Finset (Fin 8))ᶜ :=
          { toFun := fun i => ⟨i.succ, by simp⟩
            invFun := fun ⟨v, hv⟩ => v.pred (by simpa using hv)
            left_inv := fun i => by simp
            right_inv := fun ⟨v, hv⟩ => Subtype.ext (Fin.succ_pred v (by simpa using hv)) }
        rw [← Equiv.prod_comp e7]
        refine Finset.prod_congr rfl fun i _ => by simp [e7, e0c]
      rw [hsub_eq]
      by_cases h0 : ePh (p.1 0) = 0 <;> simp [h0]
      ring
    have hVenc_exp : V_enc * V_encᴴ =
        ((64 : ℂ))⁻¹ • ∑ f : ↥steaneSimplexCode,
          α (eStL f).1 • globalLocalOp (fun i : Fin 7 => T2m i.succ * Layer3.pauliW2 (M i (f.1 i)) * (T2m i.succ)ᴴ) := by
      have h1 := hmarg_Venc.symm.trans hmarg_rhs
      have h2 := congrArg ((2 : ℂ) • ·) h1
      rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_smul] at h2
      rw [h2]
      have hsum_filt : (∑ p : ↥L, (if ePh (p.1 0) = 0 then (2 : ℂ) * α p else 0) •
          globalLocalOp (fun i : Fin 7 => T2m i.succ * Layer3.pauliW2 (ePh (p.1 i.succ)) * (T2m i.succ)ᴴ)) =
          (2 : ℂ) • ∑ f : ↥steaneSimplexCode,
            α (eStL f).1 • globalLocalOp (fun i : Fin 7 => T2m i.succ * Layer3.pauliW2 (M i (f.1 i)) * (T2m i.succ)ᴴ) := by
        have hstep : ∀ p : ↥L, (if ePh (p.1 0) = 0 then (2 : ℂ) * α p else 0) •
            globalLocalOp (fun i : Fin 7 => T2m i.succ * Layer3.pauliW2 (ePh (p.1 i.succ)) * (T2m i.succ)ᴴ) =
            if ePh (p.1 0) = 0 then
              (2 : ℂ) • (α p • globalLocalOp (fun i : Fin 7 => T2m i.succ * Layer3.pauliW2 (ePh (p.1 i.succ)) * (T2m i.succ)ᴴ))
            else 0 := fun p => by by_cases h0 : ePh (p.1 0) = 0 <;> simp [h0, smul_smul]
        simp_rw [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.smul_sum]
        congr 1
        refine (Finset.sum_bij (fun (f : ↥steaneSimplexCode) _ => (eStL f).1)
          (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eStL f).2⟩)
          (fun f1 _ f2 _ h => eStL.injective (Subtype.ext h))
          (fun p hp => ⟨eStL.symm ⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _,
            congrArg Subtype.val (eStL.apply_symm_apply _)⟩)
          (fun f _ => ?_)).symm
        congr 1; congr 1; funext i
        have hi : ePh ((eStL f).1.1 i.succ) = M i (f.1 i) := by simp [eStL, e8]
        rw [hi]
      rw [hsum_filt, smul_smul]
      congr 1; norm_num
    dsimp only [P1]
    rw [hVenc_exp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    dsimp only [U1_glob]
    rw [globalLocalOp_conjTranspose, globalLocalOp_mul, globalLocalOp_mul]
    have hfn : (fun i : Fin 7 => (U1 i : Matrix (Fin 2) (Fin 2) ℂ) *
        (T2m i.succ * Layer3.pauliW2 (M i (f.1 i)) * (T2m i.succ)ᴴ) * (U1 i : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
        fun i => η i (f.1 i) • Layer3.pauliW2 (f.1 i) := funext fun i => by
      have hU1_coe : (U1 i : Matrix (Fin 2) (Fin 2) ℂ) = (C i : Matrix (Fin 2) (Fin 2) ℂ) * (T2m i.succ)ᴴ := by
        change (C i : Matrix (Fin 2) (Fin 2) ℂ) * star (T2m i.succ) = _
        rw [Matrix.star_eq_conjTranspose]
      have hTi_L : (T2m i.succ)ᴴ * T2m i.succ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hT2_unit i.succ)
      have hU1_conj : (U1 i : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = T2m i.succ * (C i : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
        rw [hU1_coe, Matrix.conjTranspose_mul (C i : Matrix (Fin 2) (Fin 2) ℂ) (T2m i.succ)ᴴ, Matrix.conjTranspose_conjTranspose]
      rw [hU1_conj, hU1_coe]
      calc (C i : Matrix (Fin 2) (Fin 2) ℂ) * (T2m i.succ)ᴴ *
            (T2m i.succ * Layer3.pauliW2 (M i (f.1 i)) * (T2m i.succ)ᴴ) *
            (T2m i.succ * (C i : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
          = (C i : Matrix (Fin 2) (Fin 2) ℂ) * ((T2m i.succ)ᴴ * T2m i.succ) *
            Layer3.pauliW2 (M i (f.1 i)) * ((T2m i.succ)ᴴ * T2m i.succ) * (C i : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = (C i : Matrix (Fin 2) (Fin 2) ℂ) * Layer3.pauliW2 (M i (f.1 i)) * (C i : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
              rw [hTi_L, Matrix.mul_one, Matrix.mul_one]
        _ = η i (f.1 i) • Layer3.pauliW2 (f.1 i) := hC_conj i (f.1 i)
    rw [hfn, globalLocalOp_smul, smul_smul]
  -- 5. Show `P1 * P1 = P1`, `β (f + g) = β f * β g`, `β f ∈ {1, -1}`, and kill the 6 signs on `{0, 1, 2}`:
  have hU1_L : U1_globᴴ * U1_glob = 1 := by
    dsimp only [U1_glob]; rw [globalLocalOp_conjTranspose, globalLocalOp_mul]
    have hfn : (fun p : Fin 7 => (U1 p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U1 p : Matrix (Fin 2) (Fin 2) ℂ)) = fun _ => 1 :=
      funext fun p => by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U1 p).2
    rw [hfn, globalLocalOp_one]
  have hP1_sq : P1 * P1 = P1 := by
    dsimp only [P1]
    calc U1_glob * (V_enc * V_encᴴ) * U1_globᴴ * (U1_glob * (V_enc * V_encᴴ) * U1_globᴴ)
        = U1_glob * V_enc * (V_encᴴ * (U1_globᴴ * U1_glob) * V_enc) * V_encᴴ * U1_globᴴ := by simp only [Matrix.mul_assoc]
      _ = U1_glob * (V_enc * V_encᴴ) * U1_globᴴ := by rw [hU1_L, Matrix.mul_one, hcode.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hP1_tr : Matrix.trace P1 = 2 := by
    dsimp only [P1]
    rw [Matrix.trace_mul_cycle, hU1_L, Matrix.one_mul, Matrix.trace_mul_comm, hcode.1, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hpauli_orth : ∀ f g : ↥steaneSimplexCode,
      Matrix.trace ((globalLocalOp (fun p : Fin 7 => Layer3.pauliW2 (f.1 p)))ᴴ *
        globalLocalOp (fun p : Fin 7 => Layer3.pauliW2 (g.1 p))) =
      if f = g then (128 : ℂ) else 0 := by
    intro f g
    rw [globalLocalOp_conjTranspose, globalLocalOp_mul, globalLocalOp_trace]
    have hloc : ∀ p : Fin 7, Matrix.trace ((Layer3.pauliW2 (f.1 p))ᴴ * Layer3.pauliW2 (g.1 p)) =
        if f.1 p = g.1 p then (2 : ℂ) else 0 := fun p => by
      have h := Layer3.pauliW2_isNiceErrorBasis.hs_orth (Multiplicative.ofAdd (f.1 p)) (Multiplicative.ofAdd (g.1 p))
      have hiff : (Multiplicative.ofAdd (f.1 p) = Multiplicative.ofAdd (g.1 p)) ↔ f.1 p = g.1 p :=
        Multiplicative.ofAdd.injective.eq_iff
      simpa [hiff] using h
    simp_rw [hloc]
    by_cases hfg : f = g
    · subst hfg; simp; norm_num
    · simp only [hfg, ↓reduceIte]
      have hex : ∃ p : Fin 7, f.1 p ≠ g.1 p := by
        by_contra hall; push Not at hall; exact hfg (Subtype.ext (funext hall))
      rcases hex with ⟨p, hp⟩
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])
  have hβ_extract : ∀ f : ↥steaneSimplexCode,
      Matrix.trace ((globalLocalOp (fun p => Layer3.pauliW2 (f.1 p)))ᴴ * P1) = 2 * β f := by
    intro f
    rw [hP1_exp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ g : ↥steaneSimplexCode,
        Matrix.trace ((globalLocalOp (fun p => Layer3.pauliW2 (f.1 p)))ᴴ *
          (β g • globalLocalOp (fun p => Layer3.pauliW2 (g.1 p)))) =
        if g = f then β f * 128 else 0 := fun g => by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hpauli_orth f g]
      by_cases hgf : g = f
      · subst hgf; simp
      · simp [hgf, Ne.symm hgf]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hβ_unit : ∀ f : ↥steaneSimplexCode, star (β f) * β f = 1 := by
    intro f
    have hη_u : ∀ (p : Fin 7) (x : V), star (η p x) * η p x = 1 := fun p x => by
      have h1 := hC_conj p x
      have hL_p : (Layer3.pauliW2 (M p x))ᴴ * Layer3.pauliW2 (M p x) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (Layer3.pauliW2_isNiceErrorBasis.unitary_mem (Multiplicative.ofAdd (M p x)))
      have hL_x : (Layer3.pauliW2 x)ᴴ * Layer3.pauliW2 x = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (Layer3.pauliW2_isNiceErrorBasis.unitary_mem (Multiplicative.ofAdd x))
      have hCL : (C p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (C p : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (C p).2
      have hCR : (C p : Matrix (Fin 2) (Fin 2) ℂ) * (C p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (C p).2
      have hsq : ((C p : Matrix (Fin 2) (Fin 2) ℂ) * Layer3.pauliW2 (M p x) * (C p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)ᴴ *
          ((C p : Matrix (Fin 2) (Fin 2) ℂ) * Layer3.pauliW2 (M p x) * (C p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc (C p : Matrix (Fin 2) (Fin 2) ℂ) * ((Layer3.pauliW2 (M p x))ᴴ * (C p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) *
              ((C p : Matrix (Fin 2) (Fin 2) ℂ) * Layer3.pauliW2 (M p x) * (C p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
            = (C p : Matrix (Fin 2) (Fin 2) ℂ) * (Layer3.pauliW2 (M p x))ᴴ *
                ((C p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (C p : Matrix (Fin 2) (Fin 2) ℂ)) *
                Layer3.pauliW2 (M p x) * (C p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
          _ = (C p : Matrix (Fin 2) (Fin 2) ℂ) * ((Layer3.pauliW2 (M p x))ᴴ * Layer3.pauliW2 (M p x)) *
                (C p : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [hCL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hL_p, Matrix.mul_one, hCR]
      rw [h1, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hL_x] at hsq
      simpa using congrFun (congrFun hsq 0) 0
    have hpu : star (∏ p : Fin 7, η p (f.1 p)) * (∏ p : Fin 7, η p (f.1 p)) = 1 := by
      rw [star_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun p _ => hη_u p (f.1 p)
    dsimp only [β]
    calc star (α (eStL f).1 * ∏ p : Fin 7, η p (f.1 p)) * (α (eStL f).1 * ∏ p : Fin 7, η p (f.1 p))
        = (star (α (eStL f).1) * α (eStL f).1) * (star (∏ p : Fin 7, η p (f.1 p)) * ∏ p : Fin 7, η p (f.1 p)) := by
          rw [star_mul]; ring
      _ = 1 := by rw [hα_unit _, hpu, mul_one]
  -- Deduce `β (f + g) = β f * β g` from `P1 * P1 = P1` and `|β f| = 1`:
  have hβ_mul : ∀ f g : ↥steaneSimplexCode, β (f + g) = β f * β g := by
    have hP1_sq_coef : ∀ h : ↥steaneSimplexCode,
        ((64 : ℂ))⁻¹ * ∑ f : ↥steaneSimplexCode, β f * β (h - f) = β h := by
      intro h
      have h1 := congrArg (fun X => Matrix.trace ((globalLocalOp (fun p => Layer3.pauliW2 (h.1 p)))ᴴ * X)) hP1_sq
      rw [hβ_extract h] at h1
      conv_lhs at h1 => rw [hP1_exp]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
          Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum] at h1
      have hinner : ∀ f : ↥steaneSimplexCode,
          Matrix.trace ((globalLocalOp (fun p => Layer3.pauliW2 (h.1 p)))ᴴ *
            ((β f • globalLocalOp (fun p => Layer3.pauliW2 (f.1 p))) *
              ∑ g : ↥steaneSimplexCode, β g • globalLocalOp (fun p => Layer3.pauliW2 (g.1 p)))) =
          128 * (β f * β (h - f)) := fun f => by
        rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum]
        have hterm : ∀ g : ↥steaneSimplexCode,
            Matrix.trace ((globalLocalOp (fun p => Layer3.pauliW2 (h.1 p)))ᴴ *
              ((β f • globalLocalOp (fun p => Layer3.pauliW2 (f.1 p))) *
                (β g • globalLocalOp (fun p => Layer3.pauliW2 (g.1 p))))) =
            if g = h - f then 128 * (β f * β (h - f)) else 0 := fun g => by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
              steane_pauli_mul f g, hpauli_orth h (f + g)]
          have hiff : (h = f + g) ↔ (g = h - f) := by
            constructor
            · intro hh; rw [hh, add_sub_cancel_left]
            · intro hg; rw [hg, add_sub_cancel]
          by_cases hg : g = h - f
          · subst hg; simp only [add_sub_cancel, ↓reduceIte]; ring
          · have hne : h ≠ f + g := fun hh => hg (hiff.mp hh)
            simp [hg, hne]
        simp_rw [hterm, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner, ← Finset.mul_sum] at h1
      have h64 : (64 : ℂ)⁻¹ * (64 : ℂ)⁻¹ * (128 * ∑ f : ↥steaneSimplexCode, β f * β (h - f)) =
          2 * ((64 : ℂ)⁻¹ * ∑ f : ↥steaneSimplexCode, β f * β (h - f)) := by ring
      rw [h64] at h1
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h1
    have hcard_St : Fintype.card ↥steaneSimplexCode = 64 := by
      let enc : (V × V × V) → ↥steaneSimplexCode := fun t =>
        ⟨![t.1, t.2.1, t.2.2, t.1 + t.2.1, t.1 + t.2.2, t.2.1 + t.2.2, t.1 + t.2.1 + t.2.2], ⟨t, rfl⟩⟩
      have henc_bij : Function.Bijective enc :=
        ⟨fun t1 t2 h => by
          have hv := congrArg Subtype.val h
          exact Prod.ext (congrFun hv 0) (Prod.ext (congrFun hv 1) (congrFun hv 2)),
         fun ⟨_, t, rfl⟩ => ⟨t, rfl⟩⟩
      rw [← Fintype.card_congr (Equiv.ofBijective enc henc_bij)]
      simp [V, ZMod.card]
    -- For every `h`, `∑ f, star (β h) * β f * β (h - f) = 64` with each summand having `|z| = 1`, forcing each summand `= 1`!
    intro f g
    have hsum := hP1_sq_coef (f + g)
    have hmul := congrArg (fun z => star (β (f + g)) * ((64 : ℂ) * z)) hsum
    rw [← mul_assoc (64 : ℂ), mul_inv_cancel₀ (by norm_num : (64 : ℂ) ≠ 0), one_mul,
        mul_comm (64 : ℂ), ← mul_assoc (star (β (f + g))), hβ_unit (f + g), one_mul, Finset.mul_sum] at hmul
    -- Take real parts: `∑ x, (1 - (star (β (f + g)) * (β x * β (f + g - x))).re) = 0`, and each term `≥ 0`!
    have hre_le1 : ∀ z : ℂ, star z * z = 1 → z.re ≤ 1 := fun z hz => by
      have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
        have hre := congrArg Complex.re hz
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.one_re, neg_mul, sub_neg_eq_add] at hre
        nlinarith
      nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
    have hterm_u : ∀ x : ↥steaneSimplexCode,
        star (star (β (f + g)) * (β x * β (f + g - x))) * (star (β (f + g)) * (β x * β (f + g - x))) = 1 := fun x => by
      calc star (star (β (f + g)) * (β x * β (f + g - x))) * (star (β (f + g)) * (β x * β (f + g - x)))
          = (star (β (f + g)) * β (f + g)) * (star (β x) * β x) * (star (β (f + g - x)) * β (f + g - x)) := by
            simp only [star_mul, star_star]; ring
        _ = 1 := by rw [hβ_unit _, hβ_unit _, hβ_unit _]; norm_num
    have hsum_zero : ∑ x : ↥steaneSimplexCode, (1 - (star (β (f + g)) * (β x * β (f + g - x))).re) = 0 := by
      have hre := congrArg Complex.re hmul
      simp only [Complex.re_sum, Complex.re_ofNat] at hre
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_St, nsmul_eq_mul, mul_one, hre]
      norm_num
    have hf_re1 : (star (β (f + g)) * (β f * β (f + g - f))).re = 1 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.mpr (hre_le1 _ (hterm_u x))).mp
        hsum_zero f (Finset.mem_univ f)
      linarith
    have hz1 : star (β (f + g)) * (β f * β g) = 1 := by
      rw [add_sub_cancel_left] at hf_re1
      set z := star (β (f + g)) * (β f * β g)
      have hzu : star z * z = 1 := by simpa [z, add_sub_cancel_left] using hterm_u f
      have him0 : z.im = 0 := by
        have hre := congrArg Complex.re hzu
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.one_re, neg_mul, sub_neg_eq_add] at hre
        nlinarith [hf_re1]
      exact Complex.ext hf_re1 him0
    calc β (f + g) = β (f + g) * 1 := (mul_one _).symm
      _ = β (f + g) * (star (β (f + g)) * (β f * β g)) := by rw [hz1]
      _ = (star (β (f + g)) * β (f + g)) * (β f * β g) := by ring
      _ = β f * β g := by rw [hβ_unit _, one_mul]
  have hβ_zero : β 0 = 1 := by
    have h := hβ_mul 0 0; rw [add_zero] at h
    have hne : β 0 ≠ 0 := fun h0 => by have := hβ_unit 0; simp [h0] at this
    exact mul_left_cancel₀ hne (by simpa using h.symm)
  have hβ_pm1 : ∀ f : ↥steaneSimplexCode, β f = 1 ∨ β f = -1 := fun f => by
    have hf2 : f + f = 0 := by
      apply Subtype.ext; funext p
      have h2 : ∀ x : V, x + x = 0 := by decide
      exact h2 (f.1 p)
    have hsq : β f * β f = 1 := by rw [← hβ_mul f f, hf2, hβ_zero]
    have hfac : (β f - 1) * (β f + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  -- 6. Kill the 6 generator signs via single-qubit Paulis on `{0, 1, 2}`:
  let mkGen : V → V → V → ↥steaneSimplexCode := fun u v w =>
    ⟨![u, v, w, u + v, u + w, v + w, u + v + w], ⟨(u, v, w), rfl⟩⟩
  let gZ0 := mkGen (1, 0) 0 0
  let gX0 := mkGen (0, 1) 0 0
  let gZ1 := mkGen 0 (1, 0) 0
  let gX1 := mkGen 0 (0, 1) 0
  let gZ2 := mkGen 0 0 (1, 0)
  let gX2 := mkGen 0 0 (0, 1)
  let sbit : ℂ → ZMod 2 := fun c => if c = 1 then 0 else 1
  let pLab : Fin 7 → V :=
    ![(sbit (β gX0), sbit (β gZ0)), (sbit (β gX1), sbit (β gZ1)), (sbit (β gX2), sbit (β gZ2)),
      0, 0, 0, 0]
  let P_pauli : Fin 7 → Matrix.unitaryGroup (Fin 2) ℂ := fun p =>
    ⟨Layer3.pauliW2 (pLab p), Layer3.pauliW2_isNiceErrorBasis.unitary_mem (Multiplicative.ofAdd (pLab p))⟩
  let U : Fin 7 → Matrix.unitaryGroup (Fin 2) ℂ := fun p => P_pauli p * U1 p
  refine ⟨U, ?_⟩
  have hU_glob : globalLocalOp (fun p => (U p : Matrix (Fin 2) (Fin 2) ℂ)) =
      globalLocalOp (fun p => Layer3.pauliW2 (pLab p)) * U1_glob := by
    dsimp only [U1_glob]; rw [globalLocalOp_mul]; rfl
  rw [hU_glob, Matrix.conjTranspose_mul]
  calc globalLocalOp (fun p => Layer3.pauliW2 (pLab p)) * U1_glob * (V_enc * V_encᴴ) *
        (U1_globᴴ * (globalLocalOp (fun p => Layer3.pauliW2 (pLab p)))ᴴ)
      = globalLocalOp (fun p => Layer3.pauliW2 (pLab p)) * P1 *
        (globalLocalOp (fun p => Layer3.pauliW2 (pLab p)))ᴴ := by
          dsimp only [P1]; simp only [Matrix.mul_assoc]
    _ = ((64 : ℂ))⁻¹ • ∑ f : ↥steaneSimplexCode,
          (β f * ∏ p : Fin 7, if (pLab p).1 * (f.1 p).2 + (pLab p).2 * (f.1 p).1 = 1 then (-1 : ℂ) else 1) •
            globalLocalOp (fun p => Layer3.pauliW2 (f.1 p)) := by
          rw [hP1_exp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul, globalLocalOp_conjTranspose, globalLocalOp_mul, globalLocalOp_mul]
          have hfn : (fun p : Fin 7 => Layer3.pauliW2 (pLab p) * Layer3.pauliW2 (f.1 p) * (Layer3.pauliW2 (pLab p))ᴴ) =
              fun p => (if (pLab p).1 * (f.1 p).2 + (pLab p).2 * (f.1 p).1 = 1 then (-1 : ℂ) else 1) • Layer3.pauliW2 (f.1 p) :=
            funext fun p => pauliW2_conj_pauliW2 (pLab p) (f.1 p)
          rw [hfn, globalLocalOp_smul, smul_smul]
    _ = steaneCodeProj := by
          unfold steaneCodeProj
          congr 1
          refine Finset.sum_congr rfl fun f _ => ?_
          -- Prove `β' f := β f * ∏ p, sign(pLab p, f.1 p) = 1` for all `f ∈ steaneSimplexCode`:
          let β' : ↥steaneSimplexCode → ℂ := fun h =>
            β h * ∏ p : Fin 7, if (pLab p).1 * (h.1 p).2 + (pLab p).2 * (h.1 p).1 = 1 then (-1 : ℂ) else 1
          have hβ'_mul : ∀ f1 f2 : ↥steaneSimplexCode, β' (f1 + f2) = β' f1 * β' f2 := fun f1 f2 => by
            dsimp only [β']
            rw [hβ_mul f1 f2]
            have hprod : (∏ p : Fin 7, if (pLab p).1 * ((f1 + f2).1 p).2 + (pLab p).2 * ((f1 + f2).1 p).1 = 1 then (-1 : ℂ) else 1) =
                (∏ p : Fin 7, if (pLab p).1 * (f1.1 p).2 + (pLab p).2 * (f1.1 p).1 = 1 then (-1 : ℂ) else 1) *
                (∏ p : Fin 7, if (pLab p).1 * (f2.1 p).2 + (pLab p).2 * (f2.1 p).1 = 1 then (-1 : ℂ) else 1) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun p _ => ?_
              have hadd_s : ∀ a b : ZMod 2,
                  (if a + b = 1 then (-1 : ℂ) else 1) = (if a = 1 then -1 else 1) * (if b = 1 then -1 else 1) := by
                intro a b; have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
                rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
                  simp [show (1 : ZMod 2) + 1 = 0 by decide]
              have hlin : (pLab p).1 * ((f1 + f2).1 p).2 + (pLab p).2 * ((f1 + f2).1 p).1 =
                  ((pLab p).1 * (f1.1 p).2 + (pLab p).2 * (f1.1 p).1) +
                  ((pLab p).1 * (f2.1 p).2 + (pLab p).2 * (f2.1 p).1) := by
                change (pLab p).1 * ((f1.1 p).2 + (f2.1 p).2) + (pLab p).2 * ((f1.1 p).1 + (f2.1 p).1) = _
                ring
              rw [hlin, hadd_s]
            rw [hprod]; ring
          have hsign_fix : ∀ c : ℂ, (c = 1 ∨ c = -1) → c * (if sbit c = 1 then (-1 : ℂ) else 1) = 1 := fun c hc => by
            rcases hc with rfl | rfl <;> simp [sbit]
          have hβ'_eval : ∀ h : ↥steaneSimplexCode,
              β' h = β h *
                (if sbit (β gX0) * (h.1 0).2 + sbit (β gZ0) * (h.1 0).1 = 1 then (-1 : ℂ) else 1) *
                (if sbit (β gX1) * (h.1 1).2 + sbit (β gZ1) * (h.1 1).1 = 1 then (-1 : ℂ) else 1) *
                (if sbit (β gX2) * (h.1 2).2 + sbit (β gZ2) * (h.1 2).1 = 1 then (-1 : ℂ) else 1) := fun h => by
            dsimp only [β']; rw [Fin.prod_univ_seven]
            have hp0 : pLab 0 = (sbit (β gX0), sbit (β gZ0)) := rfl
            have hp1 : pLab 1 = (sbit (β gX1), sbit (β gZ1)) := rfl
            have hp2 : pLab 2 = (sbit (β gX2), sbit (β gZ2)) := rfl
            have hp3 : pLab 3 = 0 := rfl; have hp4 : pLab 4 = 0 := rfl
            have hp5 : pLab 5 = 0 := rfl; have hp6 : pLab 6 = 0 := rfl
            rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6]
            simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, zero_ne_one, ↓reduceIte, mul_one]
            ring
          have hβ'_gZ0 : β' gZ0 = 1 := by
            rw [hβ'_eval gZ0]
            have h0 : gZ0.1 0 = (1, 0) := rfl; have h1 : gZ0.1 1 = 0 := rfl; have h2 : gZ0.1 2 = 0 := rfl
            rw [h0, h1, h2]
            simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zero_add, mul_one, zero_ne_one, ↓reduceIte]
            exact hsign_fix (β gZ0) (hβ_pm1 gZ0)
          have hβ'_gX0 : β' gX0 = 1 := by
            rw [hβ'_eval gX0]
            have h0 : gX0.1 0 = (0, 1) := rfl; have h1 : gX0.1 1 = 0 := rfl; have h2 : gX0.1 2 = 0 := rfl
            rw [h0, h1, h2]
            simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, mul_one, zero_ne_one, ↓reduceIte]
            exact hsign_fix (β gX0) (hβ_pm1 gX0)
          have hβ'_gZ1 : β' gZ1 = 1 := by
            rw [hβ'_eval gZ1]
            have h0 : gZ1.1 0 = 0 := rfl; have h1 : gZ1.1 1 = (1, 0) := rfl; have h2 : gZ1.1 2 = 0 := rfl
            rw [h0, h1, h2]
            simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zero_add, mul_one, zero_ne_one, ↓reduceIte]
            exact hsign_fix (β gZ1) (hβ_pm1 gZ1)
          have hβ'_gX1 : β' gX1 = 1 := by
            rw [hβ'_eval gX1]
            have h0 : gX1.1 0 = 0 := rfl; have h1 : gX1.1 1 = (0, 1) := rfl; have h2 : gX1.1 2 = 0 := rfl
            rw [h0, h1, h2]
            simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, mul_one, zero_ne_one, ↓reduceIte]
            exact hsign_fix (β gX1) (hβ_pm1 gX1)
          have hβ'_gZ2 : β' gZ2 = 1 := by
            rw [hβ'_eval gZ2]
            have h0 : gZ2.1 0 = 0 := rfl; have h1 : gZ2.1 1 = 0 := rfl; have h2 : gZ2.1 2 = (1, 0) := rfl
            rw [h0, h1, h2]
            simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zero_add, mul_one, zero_ne_one, ↓reduceIte]
            exact hsign_fix (β gZ2) (hβ_pm1 gZ2)
          have hβ'_gX2 : β' gX2 = 1 := by
            rw [hβ'_eval gX2]
            have h0 : gX2.1 0 = 0 := rfl; have h1 : gX2.1 1 = 0 := rfl; have h2 : gX2.1 2 = (0, 1) := rfl
            rw [h0, h1, h2]
            simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, mul_one, zero_ne_one, ↓reduceIte]
            exact hsign_fix (β gX2) (hβ_pm1 gX2)
          have hβ'_zero : β' 0 = 1 := by
            dsimp only [β']; simp [hβ_zero]
          have hβ'_one : β' f = 1 := by
            rcases f.2 with ⟨⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨w1, w2⟩⟩, hfeq⟩
            have hdecomp : f =
                (if u1 = 1 then gZ0 else 0) + (if u2 = 1 then gX0 else 0) +
                (if v1 = 1 then gZ1 else 0) + (if v2 = 1 then gX1 else 0) +
                (if w1 = 1 then gZ2 else 0) + (if w2 = 1 then gX2 else 0) := by
              have hpt : ∀ (a1 a2 b1 b2 c1 c2 : ZMod 2) (p : Fin 7),
                  (![(a1, a2), (b1, b2), (c1, c2), (a1, a2) + (b1, b2), (a1, a2) + (c1, c2),
                     (b1, b2) + (c1, c2), (a1, a2) + (b1, b2) + (c1, c2)] : Fin 7 → V) p =
                  (if a1 = 1 then gZ0.1 p else 0) + (if a2 = 1 then gX0.1 p else 0) +
                  (if b1 = 1 then gZ1.1 p else 0) + (if b2 = 1 then gX1.1 p else 0) +
                  (if c1 = 1 then gZ2.1 p else 0) + (if c2 = 1 then gX2.1 p else 0) := by decide
              apply Subtype.ext; funext p; rw [← hfeq]
              dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
              have h1 := hpt u1 u2 v1 v2 w1 w2 p
              simpa only [AddSubgroup.coe_add, Pi.add_apply, apply_ite (fun x : ↥steaneSimplexCode => x.1 p),
                ZeroMemClass.coe_zero, Pi.zero_apply] using h1
            rw [hdecomp, hβ'_mul, hβ'_mul, hβ'_mul, hβ'_mul, hβ'_mul]
            have hite1 : ∀ (b : ZMod 2) (g : ↥steaneSimplexCode), β' g = 1 → β' (if b = 1 then g else 0) = 1 :=
              fun b g hg => by by_cases hb : b = 1 <;> simp [hb, hg, hβ'_zero]
            rw [hite1 u1 gZ0 hβ'_gZ0, hite1 u2 gX0 hβ'_gX0, hite1 v1 gZ1 hβ'_gZ1,
                hite1 v2 gX1 hβ'_gX1, hite1 w1 gZ2 hβ'_gZ2, hite1 w2 gX2 hβ'_gX2]
            norm_num
          change β' f • _ = _
          rw [hβ'_one, one_smul]

end HeadlineTheorems

end M1Lean
