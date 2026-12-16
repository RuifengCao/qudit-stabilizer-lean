module

public import M1Lean.QuantumEntropySSA

/-!
# Simultaneous Unitary Diagonalization and Supplementary Lemma 10.5 (4-Party GHZ Rigidity)

This module proves:
1. `simul_diag_commuting_hermitian`: any family of pairwise commuting Hermitian matrices over `ℂ`
   is simultaneously unitarily diagonalizable (proved by strong induction on `Fintype.card α`).
2. `simul_diag_commuting_unitaries`: any family of pairwise commuting unitary matrices over `ℂ`
   is simultaneously unitarily diagonalizable with unit-modulus diagonal entries.
3. `lemma10_5_ghz_rigidity`: Supplementary Lemma 10.5 — any 4-party pure state `|Ψ⟩` on `(ℂ^q)^{⊗ 4}`
   (`1 ≤ q`) whose 1-party and 2-party marginals all have von Neumann entropy `log q` is locally
   unitarily equivalent to the canonical `q`-level 4-party GHZ state
   `q^{-1/2} ∑_{n : Fin q} |a^0_n, a^1_n, a^2_n, a^3_n⟩`, and every nonzero product vector in the
   support of any 2-party marginal `ρ_{r, s}` (`r ≠ s`) is proportional to `|a^r_n⟩ ⊗ |a^s_n⟩`.

The proof of Lemma 10.5 is completely self-contained and HJPW-free: it combines
`ssa_eq_of_flat_middle` from `M1Lean.QuantumEntropySSA` with elementary transfer operators and
`simul_diag_commuting_hermitian`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace M1Lean.Quantum

private lemma sum_dite_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : {i : α // P i} → M) :
    (∑ k : α, if hk : P k then f ⟨k, hk⟩ else 0) = ∑ x : {i : α // P i}, f x := by
  rw [← Equiv.sum_comp (Equiv.sumCompl P), Fintype.sum_sum_type]
  have h1 : (∑ a₁ : {i : α // P i},
      if hk : P ((Equiv.sumCompl P) (Sum.inl a₁)) then f ⟨(Equiv.sumCompl P) (Sum.inl a₁), hk⟩ else 0) =
      ∑ x : {i : α // P i}, f x :=
    Finset.sum_congr rfl fun x _ => by simp [x.2]
  have h2 : (∑ a₂ : {i : α // ¬ P i},
      if hk : P ((Equiv.sumCompl P) (Sum.inr a₂)) then f ⟨(Equiv.sumCompl P) (Sum.inr a₂), hk⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [x.2]
  rw [h1, h2, add_zero]

private lemma prod_erase2_eq_subtype {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (a b : α) (f : α → M) :
    (∏ k ∈ (Finset.univ.erase a).erase b, f k) = ∏ k : {k : α // k ≠ a ∧ k ≠ b}, f k.1 := by
  have h1 : ((Finset.univ.erase a).erase b : Finset α) =
      Finset.univ.filter (fun k : α => k ≠ a ∧ k ≠ b) := by
    ext k; simp [and_comm]
  rw [h1]
  exact Finset.prod_subtype (Finset.univ.filter (fun k : α => k ≠ a ∧ k ≠ b))
    (p := fun k : α => k ≠ a ∧ k ≠ b) (by intro k; simp) f

private lemma reindex_smul_eq {α β : Type*} (e : α ≃ β) (c : ℂ) (M : Matrix α α ℂ) :
    Matrix.reindex e e (c • M) = c • Matrix.reindex e e M := by
  ext i j; simp

private lemma reindex_mul_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm (fun a => A (e.symm i) a * B a (e.symm j))).symm

private lemma mul_diagonal_conjTranspose_apply {β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix β β ℂ) (f : β → ℂ) (x y : β) :
    (M * Matrix.diagonal f * Mᴴ) x y = ∑ c : β, M x c * f c * star (M y c) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'; simp [hc']
  · intro hm; exact absurd (Finset.mem_univ c) hm

private lemma sum_ite_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : α → M) :
    (∑ k : α, if P k then f k else 0) = ∑ x : {i : α // P i}, f x.1 := by
  simpa using sum_dite_eq_sum_subtype P (fun x : {i : α // P i} => f x.1)

private lemma trace_mul_embedLeft {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (A : Matrix α α ℂ) :
    (M * embedLeft A).trace = (ptraceRight M * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, embedLeft, ptraceRight,
    Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ a1, ∑ b1, ∑ a2, ∑ b2, M (a1, b1) (a2, b2) * (if b2 = b1 then A a2 a1 else 0)
      = ∑ a1, ∑ b1, ∑ a2, M (a1, b1) (a2, b1) * A a2 a1 :=
        Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
          Finset.sum_congr rfl fun a2 _ => by
            rw [Finset.sum_eq_single b1]
            · simp
            · intro b2 _ hb2; simp [hb2]
            · intro hm; exact absurd (Finset.mem_univ b1) hm
    _ = ∑ a1, ∑ a2, (∑ b1, M (a1, b1) (a2, b1)) * A a2 a1 :=
        Finset.sum_congr rfl fun a1 _ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a2 _ => (Finset.sum_mul _ _ _).symm

/-! ## 1. Simultaneous Unitary Diagonalization -/

section SimultaneousDiag

/-- Entrywise block-diagonal unitary gluing of unitaries on `P` and `¬ P`. -/
private def splitUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P]
    (U1 : Matrix.unitaryGroup {i : α // P i} ℂ)
    (U2 : Matrix.unitaryGroup {i : α // ¬ P i} ℂ) : Matrix.unitaryGroup α ℂ :=
  ⟨Matrix.of fun i j =>
      if hi : P i then
        if hj : P j then (U1 : Matrix {i : α // P i} {i : α // P i} ℂ) ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if hj : P j then 0 else (U2 : Matrix {i : α // ¬ P i} {i : α // ¬ P i} ℂ) ⟨i, hi⟩ ⟨j, hj⟩,
   by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    by_cases hi : P i <;> by_cases hj : P j
    · simp only [hi, hj, ↓reduceDIte]
      have hU1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U1.2) ⟨i, hi⟩) ⟨j, hj⟩
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply, Subtype.mk.injEq] at hU1
      rw [← hU1]
      trans ∑ k : α, if hk : P k then
          (U1 : Matrix {i : α // P i} {i : α // P i} ℂ) ⟨i, hi⟩ ⟨k, hk⟩ *
            star ((U1 : Matrix {i : α // P i} {i : α // P i} ℂ) ⟨j, hj⟩ ⟨k, hk⟩) else 0
      · refine Finset.sum_congr rfl fun k _ => by
          by_cases hk : P k <;> simp [hk]
      · exact sum_dite_eq_sum_subtype P (fun k : {i : α // P i} =>
          (U1 : Matrix {i : α // P i} {i : α // P i} ℂ) ⟨i, hi⟩ k *
            star ((U1 : Matrix {i : α // P i} {i : α // P i} ℂ) ⟨j, hj⟩ k))
    · simp only [hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => by by_cases hk : P k <;> simp [hk]
    · simp only [hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => by by_cases hk : P k <;> simp [hk]
    · simp only [hi, hj, ↓reduceDIte]
      have hU2 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U2.2) ⟨i, hi⟩) ⟨j, hj⟩
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply, Subtype.mk.injEq] at hU2
      rw [← hU2]
      trans ∑ k : α, if hk : ¬ P k then
          (U2 : Matrix {i : α // ¬ P i} {i : α // ¬ P i} ℂ) ⟨i, hi⟩ ⟨k, hk⟩ *
            star ((U2 : Matrix {i : α // ¬ P i} {i : α // ¬ P i} ℂ) ⟨j, hj⟩ ⟨k, hk⟩) else 0
      · refine Finset.sum_congr rfl fun k _ => by
          by_cases hk : P k <;> simp [hk]
      · exact sum_dite_eq_sum_subtype (fun k => ¬ P k) (fun k : {i : α // ¬ P i} =>
          (U2 : Matrix {i : α // ¬ P i} {i : α // ¬ P i} ℂ) ⟨i, hi⟩ k *
            star ((U2 : Matrix {i : α // ¬ P i} {i : α // ¬ P i} ℂ) ⟨j, hj⟩ k))⟩

private lemma simul_diag_commuting_hermitian_aux.{u} :
    ∀ n : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α], Fintype.card α = n →
      ∀ {ι : Type*} (A : ι → Matrix α α ℂ),
        (∀ k, (A k).IsHermitian) →
        (∀ j k, A j * A k = A k * A j) →
        ∃ U : Matrix.unitaryGroup α ℂ, ∀ k, ∃ d : α → ℝ,
          A k = (U : Matrix α α ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix α α ℂ)ᴴ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ hcard ι A hH hcomm
    by_cases hne : Nonempty α
    · by_cases hscalar : ∀ k : ι, ∃ c : ℝ, A k = (c : ℂ) • (1 : Matrix α α ℂ)
      · refine ⟨1, fun k => ?_⟩
        rcases hscalar k with ⟨c, hc⟩
        refine ⟨fun _ => c, ?_⟩
        rw [hc]
        ext i j
        by_cases hij : i = j <;> simp [hij]
      · push Not at hscalar
        rcases hscalar with ⟨k0, hk0⟩
        let i0 : α := Classical.arbitrary α
        let U0 : Matrix.unitaryGroup α ℂ := (hH k0).eigenvectorUnitary
        let U0m : Matrix α α ℂ := U0
        have hU0_L : U0mᴴ * U0m = 1 := Matrix.mem_unitaryGroup_iff'.mp U0.2
        have hU0_R : U0m * U0mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U0.2
        let μ : α → ℝ := (hH k0).eigenvalues
        let μ0 : ℝ := μ i0
        have hne_eig : ∃ i1 : α, μ i1 ≠ μ0 := by
          by_contra hall
          push Not at hall
          exact hk0 μ0 (by
            have hsp : A k0 = U0m * Matrix.diagonal (fun i => (μ i : ℂ)) * U0mᴴ := by
              simpa [U0m, U0, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
                Function.comp_def] using (hH k0).spectral_theorem
            have hd : Matrix.diagonal (fun i : α => (μ i : ℂ)) = (μ0 : ℂ) • (1 : Matrix α α ℂ) := by
              ext i j; by_cases hij : i = j <;> simp [hij, hall]
            rw [hsp, hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU0_R])
        rcases hne_eig with ⟨i1, hi1⟩
        let B : ι → Matrix α α ℂ := fun k => U0mᴴ * A k * U0m
        have hBk0 : B k0 = Matrix.diagonal (fun i => (μ i : ℂ)) := by
          have hsp : A k0 = U0m * Matrix.diagonal (fun i => (μ i : ℂ)) * U0mᴴ := by
            simpa [U0m, U0, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Function.comp_def] using (hH k0).spectral_theorem
          dsimp only [B]
          conv_lhs => rw [hsp]
          calc U0mᴴ * (U0m * Matrix.diagonal (fun i => (μ i : ℂ)) * U0mᴴ) * U0m
              = (U0mᴴ * U0m) * Matrix.diagonal (fun i => (μ i : ℂ)) * (U0mᴴ * U0m) := by
                simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun i => (μ i : ℂ)) := by rw [hU0_L, Matrix.one_mul, Matrix.mul_one]
        have hB_comm : ∀ j k, B j * B k = B k * B j := fun j k => by
          dsimp only [B]
          calc (U0mᴴ * A j * U0m) * (U0mᴴ * A k * U0m)
              = U0mᴴ * A j * (U0m * U0mᴴ) * A k * U0m := by simp only [Matrix.mul_assoc]
            _ = U0mᴴ * (A j * A k) * U0m := by rw [hU0_R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U0mᴴ * (A k * A j) * U0m := by rw [hcomm j k]
            _ = U0mᴴ * A k * (U0m * U0mᴴ) * A j * U0m := by rw [hU0_R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (U0mᴴ * A k * U0m) * (U0mᴴ * A j * U0m) := by simp only [Matrix.mul_assoc]
        have hB_off : ∀ k i j, μ i ≠ μ j → B k i j = 0 := by
          intro k i j hne_ij
          have h := congrFun (congrFun (hB_comm k0 k) i) j
          rw [hBk0] at h
          simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
          have hsub : ((μ i : ℂ) - (μ j : ℂ)) * B k i j = 0 := by
            calc ((μ i : ℂ) - (μ j : ℂ)) * B k i j
                = (μ i : ℂ) * B k i j - B k i j * (μ j : ℂ) := by ring
              _ = 0 := sub_eq_zero.mpr h
          have hneC : (μ i : ℂ) - (μ j : ℂ) ≠ 0 := by
            intro h0; exact hne_ij (Complex.ofReal_injective (sub_eq_zero.mp h0))
          exact (mul_eq_zero.mp hsub).resolve_left hneC
        classical
        let P : α → Prop := fun i => μ i = μ0
        let α1 := {i : α // P i}
        let α2 := {i : α // ¬ P i}
        have hsum_card : Fintype.card α1 + Fintype.card α2 = n := by
          rw [← hcard, ← Fintype.card_sum]
          exact Fintype.card_congr (Equiv.sumCompl P)
        have hpos1 : 0 < Fintype.card α1 := Fintype.card_pos_iff.mpr ⟨⟨i0, rfl⟩⟩
        have hpos2 : 0 < Fintype.card α2 := Fintype.card_pos_iff.mpr ⟨⟨i1, hi1⟩⟩
        have hlt1 : Fintype.card α1 < n := by omega
        have hlt2 : Fintype.card α2 < n := by omega
        let B1 : ι → Matrix α1 α1 ℂ := fun k => Matrix.of fun a b => B k a.1 b.1
        let B2 : ι → Matrix α2 α2 ℂ := fun k => Matrix.of fun a b => B k a.1 b.1
        have hB_herm : ∀ k, (B k).IsHermitian := fun k => by
          rw [Matrix.IsHermitian]
          simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hH k).eq,
            Matrix.mul_assoc]
        have hB1_herm : ∀ k, (B1 k).IsHermitian := fun k => by
          ext a b
          have h := congrFun (congrFun (hB_herm k).eq a.1) b.1
          simpa [B1, Matrix.conjTranspose_apply] using h
        have hB2_herm : ∀ k, (B2 k).IsHermitian := fun k => by
          ext a b
          have h := congrFun (congrFun (hB_herm k).eq a.1) b.1
          simpa [B2, Matrix.conjTranspose_apply] using h
        have hB1_mul : ∀ j k (a b : α1), (B1 j * B1 k) a b = (B j * B k) a.1 b.1 := by
          intro j k a b
          simp only [Matrix.mul_apply, B1, Matrix.of_apply]
          trans ∑ c : α, if hc : P c then B j a.1 c * B k c b.1 else 0
          · exact (sum_dite_eq_sum_subtype P (fun c : α1 => B j a.1 c.1 * B k c.1 b.1)).symm
          · refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : P c
            · simp [hc]
            · simp only [hc, ↓reduceDIte]
              have hne_ac : μ a.1 ≠ μ c := by rw [a.2]; exact Ne.symm hc
              rw [hB_off j a.1 c hne_ac, zero_mul]
        have hB2_mul : ∀ j k (a b : α2), (B2 j * B2 k) a b = (B j * B k) a.1 b.1 := by
          intro j k a b
          simp only [Matrix.mul_apply, B2, Matrix.of_apply]
          trans ∑ c : α, if hc : ¬ P c then B j a.1 c * B k c b.1 else 0
          · exact (sum_dite_eq_sum_subtype (fun c => ¬ P c) (fun c : α2 => B j a.1 c.1 * B k c.1 b.1)).symm
          · refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : P c
            · simp only [hc, not_true_eq_false, ↓reduceDIte]
              have hne_ac : μ a.1 ≠ μ c := by rw [hc]; exact a.2
              rw [hB_off j a.1 c hne_ac, zero_mul]
            · simp [hc]
        have hB1_comm : ∀ j k, B1 j * B1 k = B1 k * B1 j := fun j k => by
          ext a b; rw [hB1_mul, hB1_mul, hB_comm j k]
        have hB2_comm : ∀ j k, B2 j * B2 k = B2 k * B2 j := fun j k => by
          ext a b; rw [hB2_mul, hB2_mul, hB_comm j k]
        rcases ih (Fintype.card α1) hlt1 rfl B1 hB1_herm hB1_comm with ⟨U1, hU1⟩
        rcases ih (Fintype.card α2) hlt2 rfl B2 hB2_herm hB2_comm with ⟨U2, hU2⟩
        let V : Matrix.unitaryGroup α ℂ := splitUnitary P U1 U2
        let U : Matrix.unitaryGroup α ℂ := U0 * V
        refine ⟨U, fun k => ?_⟩
        rcases hU1 k with ⟨d1, hd1⟩
        rcases hU2 k with ⟨d2, hd2⟩
        let d : α → ℝ := fun i => if hi : P i then d1 ⟨i, hi⟩ else d2 ⟨i, hi⟩
        refine ⟨d, ?_⟩
        have hBk_eq : B k = (V : Matrix α α ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (V : Matrix α α ℂ)ᴴ := by
          ext i j
          rw [mul_diagonal_conjTranspose_apply]
          by_cases hi : P i <;> by_cases hj : P j
          · have h1 := congrFun (congrFun hd1 ⟨i, hi⟩) ⟨j, hj⟩
            rw [mul_diagonal_conjTranspose_apply] at h1
            simp only [B1, Matrix.of_apply] at h1
            rw [h1]
            trans ∑ c : α, if hc : P c then
                (U1 : Matrix α1 α1 ℂ) ⟨i, hi⟩ ⟨c, hc⟩ * (d1 ⟨c, hc⟩ : ℂ) *
                  star ((U1 : Matrix α1 α1 ℂ) ⟨j, hj⟩ ⟨c, hc⟩) else 0
            · exact (sum_dite_eq_sum_subtype P (fun c : α1 =>
                (U1 : Matrix α1 α1 ℂ) ⟨i, hi⟩ c * (d1 c : ℂ) *
                  star ((U1 : Matrix α1 α1 ℂ) ⟨j, hj⟩ c))).symm
            · refine Finset.sum_congr rfl fun c _ => ?_
              by_cases hc : P c <;> simp [V, splitUnitary, d, hi, hj, hc]
          · have hne_ij : μ i ≠ μ j := by rw [hi]; exact Ne.symm hj
            rw [hB_off k i j hne_ij]
            symm
            refine Finset.sum_eq_zero fun c _ => by
              by_cases hc : P c <;> simp [V, splitUnitary, hi, hj, hc]
          · have hne_ij : μ i ≠ μ j := by rw [hj]; exact hi
            rw [hB_off k i j hne_ij]
            symm
            refine Finset.sum_eq_zero fun c _ => by
              by_cases hc : P c <;> simp [V, splitUnitary, hi, hj, hc]
          · have h2 := congrFun (congrFun hd2 ⟨i, hi⟩) ⟨j, hj⟩
            rw [mul_diagonal_conjTranspose_apply] at h2
            simp only [B2, Matrix.of_apply] at h2
            rw [h2]
            trans ∑ c : α, if hc : ¬ P c then
                (U2 : Matrix α2 α2 ℂ) ⟨i, hi⟩ ⟨c, hc⟩ * (d2 ⟨c, hc⟩ : ℂ) *
                  star ((U2 : Matrix α2 α2 ℂ) ⟨j, hj⟩ ⟨c, hc⟩) else 0
            · exact (sum_dite_eq_sum_subtype (fun c => ¬ P c) (fun c : α2 =>
                (U2 : Matrix α2 α2 ℂ) ⟨i, hi⟩ c * (d2 c : ℂ) *
                  star ((U2 : Matrix α2 α2 ℂ) ⟨j, hj⟩ c))).symm
            · refine Finset.sum_congr rfl fun c _ => ?_
              by_cases hc : P c <;> simp [V, splitUnitary, d, hi, hj, hc]
        have hAk : A k = U0m * B k * U0mᴴ := by
          dsimp only [B]
          calc A k = (U0m * U0mᴴ) * A k * (U0m * U0mᴴ) := by rw [hU0_R, Matrix.one_mul, Matrix.mul_one]
            _ = U0m * (U0mᴴ * A k * U0m) * U0mᴴ := by simp only [Matrix.mul_assoc]
        rw [hAk, hBk_eq]
        change U0m * ((V : Matrix α α ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (V : Matrix α α ℂ)ᴴ) * U0mᴴ =
          (U0m * (V : Matrix α α ℂ)) * Matrix.diagonal (fun i => (d i : ℂ)) * (U0m * (V : Matrix α α ℂ))ᴴ
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    · rw [not_nonempty_iff] at hne
      refine ⟨1, fun _ => ⟨fun i => isEmptyElim i, ?_⟩⟩
      ext i; exact isEmptyElim i

/-- Any family of pairwise commuting Hermitian matrices over `ℂ` is simultaneously unitarily
diagonalizable. -/
theorem simul_diag_commuting_hermitian {α ι : Type*} [Fintype α] [DecidableEq α]
    (A : ι → Matrix α α ℂ)
    (hH : ∀ k, (A k).IsHermitian)
    (hcomm : ∀ j k, A j * A k = A k * A j) :
    ∃ U : Matrix.unitaryGroup α ℂ, ∀ k, ∃ d : α → ℝ,
      A k = (U : Matrix α α ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix α α ℂ)ᴴ :=
  simul_diag_commuting_hermitian_aux (Fintype.card α) rfl A hH hcomm

/-- Any family of pairwise commuting unitary matrices over `ℂ` is simultaneously unitarily
diagonalizable with unit-modulus eigenvalues. -/
theorem simul_diag_commuting_unitaries {α ι : Type*} [Fintype α] [DecidableEq α]
    (W : ι → Matrix.unitaryGroup α ℂ)
    (hcomm : ∀ j k, (W j : Matrix α α ℂ) * (W k : Matrix α α ℂ) =
      (W k : Matrix α α ℂ) * (W j : Matrix α α ℂ)) :
    ∃ U : Matrix.unitaryGroup α ℂ, ∀ k, ∃ c : α → ℂ,
      (∀ i, star (c i) * c i = 1) ∧
      (W k : Matrix α α ℂ) = (U : Matrix α α ℂ) * Matrix.diagonal c * (U : Matrix α α ℂ)ᴴ := by
  have hstar_comm : ∀ j k, (W j : Matrix α α ℂ)ᴴ * (W k : Matrix α α ℂ) =
      (W k : Matrix α α ℂ) * (W j : Matrix α α ℂ)ᴴ := by
    intro j k
    have hL : (W j : Matrix α α ℂ)ᴴ * (W j : Matrix α α ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.mp (W j).2
    have hR : (W j : Matrix α α ℂ) * (W j : Matrix α α ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (W j).2
    calc (W j : Matrix α α ℂ)ᴴ * (W k : Matrix α α ℂ)
        = (W j : Matrix α α ℂ)ᴴ * (W k : Matrix α α ℂ) * ((W j : Matrix α α ℂ) * (W j : Matrix α α ℂ)ᴴ) := by
          rw [hR, Matrix.mul_one]
      _ = (W j : Matrix α α ℂ)ᴴ * ((W k : Matrix α α ℂ) * (W j : Matrix α α ℂ)) * (W j : Matrix α α ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (W j : Matrix α α ℂ)ᴴ * ((W j : Matrix α α ℂ) * (W k : Matrix α α ℂ)) * (W j : Matrix α α ℂ)ᴴ := by
          rw [hcomm k j]
      _ = ((W j : Matrix α α ℂ)ᴴ * (W j : Matrix α α ℂ)) * (W k : Matrix α α ℂ) * (W j : Matrix α α ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (W k : Matrix α α ℂ) * (W j : Matrix α α ℂ)ᴴ := by rw [hL, Matrix.one_mul]
  have hstar_star : ∀ j k, (W j : Matrix α α ℂ)ᴴ * (W k : Matrix α α ℂ)ᴴ =
      (W k : Matrix α α ℂ)ᴴ * (W j : Matrix α α ℂ)ᴴ := by
    intro j k
    have h := congrArg Matrix.conjTranspose (hcomm k j)
    simpa [Matrix.conjTranspose_mul] using h
  let H1 : ι → Matrix α α ℂ := fun k =>
    ((2 : ℂ)⁻¹) • ((W k : Matrix α α ℂ) + (W k : Matrix α α ℂ)ᴴ)
  let H2 : ι → Matrix α α ℂ := fun k =>
    (-Complex.I * (2 : ℂ)⁻¹) • ((W k : Matrix α α ℂ) - (W k : Matrix α α ℂ)ᴴ)
  let fam : ι ⊕ ι → Matrix α α ℂ := Sum.elim H1 H2
  have hfam_H : ∀ s, (fam s).IsHermitian := by
    rintro (k | k)
    · rw [Matrix.IsHermitian]
      simp only [fam, Sum.elim_inl, H1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose]
      have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
      rw [h2, add_comm]
    · rw [Matrix.IsHermitian]
      simp only [fam, Sum.elim_inr, H2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose]
      have hc : star (-Complex.I * (2 : ℂ)⁻¹) = Complex.I * (2 : ℂ)⁻¹ := by simp
      rw [hc]
      ext i j; simp; ring
  have hfam_comm : ∀ s t, fam s * fam t = fam t * fam s := by
    have hsub : ∀ j k,
        ((W j : Matrix α α ℂ) + (W j : Matrix α α ℂ)ᴴ) * ((W k : Matrix α α ℂ) + (W k : Matrix α α ℂ)ᴴ) =
        ((W k : Matrix α α ℂ) + (W k : Matrix α α ℂ)ᴴ) * ((W j : Matrix α α ℂ) + (W j : Matrix α α ℂ)ᴴ) := by
      intro j k
      simp only [Matrix.add_mul, Matrix.mul_add]
      rw [hcomm j k, hstar_comm j k, ← hstar_comm k j, hstar_star j k]
      abel
    have hmix : ∀ j k,
        ((W j : Matrix α α ℂ) + (W j : Matrix α α ℂ)ᴴ) * ((W k : Matrix α α ℂ) - (W k : Matrix α α ℂ)ᴴ) =
        ((W k : Matrix α α ℂ) - (W k : Matrix α α ℂ)ᴴ) * ((W j : Matrix α α ℂ) + (W j : Matrix α α ℂ)ᴴ) := by
      intro j k
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add]
      rw [hcomm j k, hstar_comm j k, ← hstar_comm k j, hstar_star j k]
      abel
    have hdiff : ∀ j k,
        ((W j : Matrix α α ℂ) - (W j : Matrix α α ℂ)ᴴ) * ((W k : Matrix α α ℂ) - (W k : Matrix α α ℂ)ᴴ) =
        ((W k : Matrix α α ℂ) - (W k : Matrix α α ℂ)ᴴ) * ((W j : Matrix α α ℂ) - (W j : Matrix α α ℂ)ᴴ) := by
      intro j k
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      rw [hcomm j k, hstar_comm j k, ← hstar_comm k j, hstar_star j k]
      abel
    rintro (j | j) (k | k)
    · simp only [fam, Sum.elim_inl, H1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsub j k]
    · simp only [fam, Sum.elim_inl, Sum.elim_inr, H1, H2, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm ((2 : ℂ)⁻¹), hmix j k]
    · simp only [fam, Sum.elim_inl, Sum.elim_inr, H1, H2, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm (-Complex.I * (2 : ℂ)⁻¹), (hmix k j).symm]
    · simp only [fam, Sum.elim_inr, H2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hdiff j k]
  rcases simul_diag_commuting_hermitian fam hfam_H hfam_comm with ⟨U, hU⟩
  refine ⟨U, fun k => ?_⟩
  rcases hU (Sum.inl k) with ⟨d1, hd1⟩
  rcases hU (Sum.inr k) with ⟨d2, hd2⟩
  let c : α → ℂ := fun i => (d1 i : ℂ) + Complex.I * (d2 i : ℂ)
  have hWk : (W k : Matrix α α ℂ) = (U : Matrix α α ℂ) * Matrix.diagonal c * (U : Matrix α α ℂ)ᴴ := by
    have hrec : (W k : Matrix α α ℂ) = H1 k + Complex.I • H2 k := by
      ext i j
      simp only [H1, H2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hrec]
    change fam (Sum.inl k) + Complex.I • fam (Sum.inr k) = _
    rw [hd1, hd2, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [c, hij]
  refine ⟨c, ?_, hWk⟩
  have hunit : Matrix.diagonal c * (Matrix.diagonal c)ᴴ = 1 := by
    have hU_L : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hU_R : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    have hW_R : (W k : Matrix α α ℂ) * (W k : Matrix α α ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (W k).2
    have h1 : (U : Matrix α α ℂ)ᴴ * ((W k : Matrix α α ℂ) * (W k : Matrix α α ℂ)ᴴ) * (U : Matrix α α ℂ) = 1 := by
      rw [hW_R, Matrix.mul_one, hU_L]
    rw [← h1, hWk]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Matrix.diagonal c * (Matrix.diagonal c)ᴴ
        = ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) * Matrix.diagonal c *
            ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) * (Matrix.diagonal c)ᴴ *
            ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) := by
          rw [hU_L, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  intro i
  have hii := congrFun (congrFun hunit i) i
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
  rw [Finset.sum_eq_single i] at hii
  · simpa [mul_comm] using hii
  · intro j _ hji; simp [Ne.symm hji]
  · intro hm; exact absurd (Finset.mem_univ i) hm

end SimultaneousDiag

/-! ## 2. Supplementary Lemma 10.5 (4-Party GHZ Rigidity) -/

section Lemma10_5

/-- Explicit 1-party reduced density matrix on register `r : Fin 4`. -/
def rho1 {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) (r : Fin 4) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun a b =>
    ∑ x : Fin 4 → Fin q, if x r = a then Ψ x * star (Ψ (Function.update x r b)) else 0

/-- Explicit 2-party reduced density matrix on distinct registers `r, s : Fin 4`. -/
def rho2 {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) (r s : Fin 4) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun p1 p2 =>
    ∑ x : Fin 4 → Fin q,
      if x r = p1.1 ∧ x s = p1.2 then
        Ψ x * star (Ψ (Function.update (Function.update x r p2.1) s p2.2))
      else 0

/-- Explicit 3-party reduced density matrix on `(r, s, t)` (tracing out the 4th register `u`). -/
def rho3 {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) (r s t _u : Fin 4) :
    Matrix ((Fin q × Fin q) × Fin q) ((Fin q × Fin q) × Fin q) ℂ :=
  Matrix.of fun p1 p2 =>
    ∑ c : Fin q,
      let v1 : Fin 4 → Fin q := fun k =>
        if k = r then p1.1.1 else if k = s then p1.1.2 else if k = t then p1.2 else c
      let v2 : Fin 4 → Fin q := fun k =>
        if k = r then p2.1.1 else if k = s then p2.1.2 else if k = t then p2.2 else c
      Ψ v1 * star (Ψ v2)

/-- Helper: strict convexity of `x ↦ -x log x` against `x log q + x - q x^2` forces a projector
when `S(σ) = log q` and `Tr(σ^2) = 1 / q`. -/
private lemma density_sq_eq_of_vnEntropy_and_trace_sq {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : IsDensityMatrix σ) {q : ℝ} (hq : 0 < q)
    (hS : vnEntropy σ = Real.log q)
    (hTr2 : (σ * σ).trace = ((q⁻¹ : ℝ) : ℂ)) :
    σ * σ = ((q⁻¹ : ℝ) : ℂ) • σ := by
  have hsum1 : ∑ i : α, hσ.1.isHermitian.eigenvalues i = 1 := sum_eigenvalues_eq_one hσ
  have hsum2 : ∑ i : α, (hσ.1.isHermitian.eigenvalues i) ^ 2 = q⁻¹ := by
    let U : Matrix α α ℂ := hσ.1.isHermitian.eigenvectorUnitary
    have hU_L : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hσ.1.isHermitian.eigenvectorUnitary.2
    let D : Matrix α α ℂ := Matrix.diagonal (fun i => (hσ.1.isHermitian.eigenvalues i : ℂ))
    have hsp : σ = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hσ.1.isHermitian.spectral_theorem
    have hsq : σ * σ = U * Matrix.diagonal (fun i => ((hσ.1.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hsp]
      calc (U * D * Uᴴ) * (U * D * Uᴴ)
          = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * D * D * Uᴴ := by rw [hU_L, Matrix.mul_one]
        _ = U * (D * D) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hσ.1.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext r s; by_cases hrs : r = s <;> simp [hrs, sq]
    have htr := congrArg Matrix.trace hsq
    rw [hTr2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_L, Matrix.one_mul,
        Matrix.trace_diagonal] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    exact hre.symm
  have hpt : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.negMulLog x - (x * Real.log q + x - q * x ^ 2) := by
    intro x hx
    unfold Real.negMulLog
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · have hu : 0 < q * x := mul_pos hq hpos
      have hlog := Real.log_le_sub_one_of_pos hu
      rw [Real.log_mul hq.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      nlinarith
  have hsum_zero : ∑ i : α,
      (Real.negMulLog (hσ.1.isHermitian.eigenvalues i) -
        (hσ.1.isHermitian.eigenvalues i * Real.log q + hσ.1.isHermitian.eigenvalues i -
          q * (hσ.1.isHermitian.eigenvalues i) ^ 2)) = 0 := by
    rw [Finset.sum_sub_distrib, ← vnEntropy_eq hσ.1.isHermitian, hS]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hsum1, hsum2, one_mul, mul_inv_cancel₀ hq.ne']
    ring
  have heig : ∀ i : α, hσ.1.isHermitian.eigenvalues i = 0 ∨ hσ.1.isHermitian.eigenvalues i = q⁻¹ := by
    intro i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpt _ (hσ.1.eigenvalues_nonneg j))).mp
      hsum_zero i (Finset.mem_univ i)
    set x := hσ.1.isHermitian.eigenvalues i
    have hx0 : 0 ≤ x := hσ.1.eigenvalues_nonneg i
    rcases eq_or_lt_of_le hx0 with hx_eq | hpos
    · left; exact hx_eq.symm
    · right
      by_contra hne
      have hu : 0 < q * x := mul_pos hq hpos
      have hu_ne : q * x ≠ 1 := by
        intro h1; apply hne; field_simp [hq.ne'] at h1 ⊢; linarith
      have hlt := Real.log_lt_sub_one_of_pos hu hu_ne
      rw [Real.log_mul hq.ne' hpos.ne'] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hpos
      unfold Real.negMulLog at hi0
      nlinarith
  let U : Matrix α α ℂ := hσ.1.isHermitian.eigenvectorUnitary
  have hU_L : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hσ.1.isHermitian.eigenvectorUnitary.2
  let D : Matrix α α ℂ := Matrix.diagonal (fun i => (hσ.1.isHermitian.eigenvalues i : ℂ))
  have hsp : σ = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hσ.1.isHermitian.spectral_theorem
  conv_lhs => rw [hsp]
  conv_rhs => rw [hsp]
  calc (U * D * Uᴴ) * (U * D * Uᴴ)
      = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * D * D * Uᴴ := by rw [hU_L, Matrix.mul_one]
    _ = U * (D * D) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (((q⁻¹ : ℝ) : ℂ) • D) * Uᴴ := by
        congr 2
        dsimp only [D]
        rw [Matrix.diagonal_mul_diagonal]
        ext r s
        by_cases hrs : r = s
        · subst hrs
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
          rcases heig r with h0 | hqinv
          · simp [h0]
          · simp [hqinv]
        · simp [hrs]
    _ = ((q⁻¹ : ℝ) : ℂ) • (U * D * Uᴴ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]

/-- A density matrix with `hsNormSq Q = 1` is a pure state `pureDensity v` (`IsUnitVec v`). -/
private lemma pure_of_isDensityMatrix_hsNormSq_one {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℂ} (hQ : IsDensityMatrix Q) (hhs : hsNormSq Q = 1) :
    ∃ v : α → ℂ, IsUnitVec v ∧ Q = pureDensity v := by
  have hsum1 : ∑ i : α, hQ.1.isHermitian.eigenvalues i = 1 := sum_eigenvalues_eq_one hQ
  have hsum2 : ∑ i : α, (hQ.1.isHermitian.eigenvalues i) ^ 2 = 1 := by
    let U : Matrix α α ℂ := hQ.1.isHermitian.eigenvectorUnitary
    have hU_L : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ.1.isHermitian.eigenvectorUnitary.2
    let D : Matrix α α ℂ := Matrix.diagonal (fun i => (hQ.1.isHermitian.eigenvalues i : ℂ))
    have hsp : Q = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hQ.1.isHermitian.spectral_theorem
    have hsq : Qᴴ * Q = U * Matrix.diagonal (fun i => ((hQ.1.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [hQ.1.isHermitian.eq]
      conv_lhs => rw [hsp]
      calc (U * D * Uᴴ) * (U * D * Uᴴ)
          = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * D * D * Uᴴ := by rw [hU_L, Matrix.mul_one]
        _ = U * (D * D) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hQ.1.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext r s; by_cases hrs : r = s <;> simp [hrs, sq]
    unfold hsNormSq hsInner at hhs
    rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_L, Matrix.one_mul,
        Matrix.trace_diagonal, Complex.re_sum] at hhs
    simpa only [Complex.ofReal_re] using hhs
  have hS0 : vnEntropy Q = 0 := by
    have hzero : ∑ i : α, hQ.1.isHermitian.eigenvalues i * (1 - hQ.1.isHermitian.eigenvalues i) = 0 := by
      have h1 : ∑ i : α, hQ.1.isHermitian.eigenvalues i * (1 - hQ.1.isHermitian.eigenvalues i) =
          (∑ i : α, hQ.1.isHermitian.eigenvalues i) - ∑ i : α, (hQ.1.isHermitian.eigenvalues i) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hsum1, hsum2, sub_self]
    rw [vnEntropy_eq hQ.1.isHermitian]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hQ.1.eigenvalues_nonneg j) (sub_nonneg.mpr (eigenvalues_le_one hQ j)))).mp
      hzero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h0 | h1
    · simp [h0, Real.negMulLog]
    · have he1 : hQ.1.isHermitian.eigenvalues i = 1 := by linarith
      simp [he1, Real.negMulLog]
  exact exists_pureDensity_of_vnEntropy_eq_zero hQ hS0

/-- Helper: `rho1 Ψ r` is reindex-equivalent to `marginal (pureDensity Ψ) {r}`. -/
private lemma rho1_eq_reindex_marginal {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) (r : Fin 4) :
    let d4 : Fin 4 → ℕ := fun _ => q
    let e : SubCfg d4 {r} ≃ Fin q :=
      { toFun := fun u => u ⟨r, Finset.mem_singleton_self r⟩
        invFun := fun a _ => a
        left_inv := fun u => by
          funext ⟨k, hk⟩
          have hk' : k = r := Finset.mem_singleton.mp hk
          subst hk'; rfl
        right_inv := fun _ => rfl }
    rho1 Ψ r = Matrix.reindex e e (marginal (d := d4) (pureDensity Ψ) {r}) := by
  intro d4 e
  ext a b
  simp only [rho1, marginal, ptraceRight, pureDensity, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
  let eC : {x : Fin 4 → Fin q // x r = a} ≃ SubCfg d4 ({r} : Finset (Fin 4))ᶜ :=
    { toFun := fun x k => x.1 k.1
      invFun := fun w => ⟨mergeCfg ({r} : Finset (Fin 4)) (e.symm a) w, by
        simp [mergeCfg, e]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; funext k
        by_cases hk : k = r
        · subst hk; simp [mergeCfg, e, hx]
        · have hk' : k ∉ ({r} : Finset (Fin 4)) := by simp [hk]
          simp [mergeCfg, hk']
      right_inv := fun w => by
        funext ⟨k, hk⟩
        have hk' : k ∉ ({r} : Finset (Fin 4)) := Finset.mem_compl.mp hk
        simp [mergeCfg, hk'] }
  trans ∑ x : {x : Fin 4 → Fin q // x r = a}, Ψ x.1 * star (Ψ (Function.update x.1 r b))
  · exact sum_ite_eq_sum_subtype (fun x : Fin 4 → Fin q => x r = a)
      (fun x => Ψ x * star (Ψ (Function.update x r b)))
  · rw [← Equiv.sum_comp eC.symm]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 3
    funext k
    by_cases hk : k = r
    · subst hk; simp [mergeCfg, e, Function.update]
    · have hk' : k ∉ ({r} : Finset (Fin 4)) := by simp [hk]
      simp [mergeCfg, hk', eC, Function.update, hk]

/-- Helper: `rho2 Ψ r s` (`r ≠ s`) is reindex-equivalent to `marginal (pureDensity Ψ) {r, s}`. -/
private lemma rho2_eq_reindex_marginal {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) {r s : Fin 4} (hrs : r ≠ s) :
    let d4 : Fin 4 → ℕ := fun _ => q
    let e : SubCfg d4 {r, s} ≃ Fin q × Fin q :=
      { toFun := fun u => (u ⟨r, by simp⟩, u ⟨s, by simp⟩)
        invFun := fun p k => if k.1 = r then p.1 else p.2
        left_inv := fun u => by
          funext ⟨k, hk⟩
          rcases Finset.mem_insert.mp hk with rfl | hks
          · simp
          · have hks' : k = s := Finset.mem_singleton.mp hks
            subst hks'; simp [Ne.symm hrs]
        right_inv := fun ⟨a, b⟩ => by simp [Ne.symm hrs] }
    rho2 Ψ r s = Matrix.reindex e e (marginal (d := d4) (pureDensity Ψ) {r, s}) := by
  intro d4 e
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [rho2, marginal, ptraceRight, pureDensity, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, mergeEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
  let eC : {x : Fin 4 → Fin q // x r = a1 ∧ x s = b1} ≃ SubCfg d4 ({r, s} : Finset (Fin 4))ᶜ :=
    { toFun := fun x k => x.1 k.1
      invFun := fun w => ⟨mergeCfg ({r, s} : Finset (Fin 4)) (e.symm (a1, b1)) w, by
        constructor
        · simp [mergeCfg, e]
        · simp [mergeCfg, e, Ne.symm hrs]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; funext k
        by_cases hkr : k = r
        · subst hkr; simp [mergeCfg, e, hx.1]
        · by_cases hks : k = s
          · subst hks; simp [mergeCfg, e, Ne.symm hrs, hx.2]
          · have hk' : k ∉ ({r, s} : Finset (Fin 4)) := by simp [hkr, hks]
            simp [mergeCfg, hk']
      right_inv := fun w => by
        funext ⟨k, hk⟩
        have hk' : k ∉ ({r, s} : Finset (Fin 4)) := Finset.mem_compl.mp hk
        simp [mergeCfg, hk'] }
  trans ∑ x : {x : Fin 4 → Fin q // x r = a1 ∧ x s = b1},
      Ψ x.1 * star (Ψ (Function.update (Function.update x.1 r a2) s b2))
  · exact sum_ite_eq_sum_subtype (fun x : Fin 4 → Fin q => x r = a1 ∧ x s = b1)
      (fun x => Ψ x * star (Ψ (Function.update (Function.update x r a2) s b2)))
  · rw [← Equiv.sum_comp eC.symm]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 3
    funext k
    by_cases hkr : k = r
    · subst hkr; simp [mergeCfg, e, Function.update, hrs]
    · by_cases hks : k = s
      · subst hks; simp [mergeCfg, e, Function.update, Ne.symm hrs]
      · have hk' : k ∉ ({r, s} : Finset (Fin 4)) := by simp [hkr, hks]
        simp [mergeCfg, hk', eC, Function.update, hkr, hks]

/-- Helper: given any permutation `σ : Equiv.Perm (Fin 4)`, `rho3 Ψ (σ 0) (σ 1) (σ 2) (σ 3)`
has right partial trace `rho2 Ψ (σ 0) (σ 1)`, left partial trace (after reassociation)
`rho2 Ψ (σ 1) (σ 2)`, and satisfies `rho3 * rho3 = (q : ℂ)⁻¹ • rho3` whenever `rho1 Ψ (σ 3) = q⁻¹ • 1`. -/
private lemma rho3_marginals_and_sq {q : ℕ} (hq : 0 < q) (Ψ : (Fin 4 → Fin q) → ℂ) (_hΨ : IsUnitVec Ψ)
    (σ : Equiv.Perm (Fin 4))
    (hflat3 : rho1 Ψ (σ 3) = (((q : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)) :
    let R := rho3 Ψ (σ 0) (σ 1) (σ 2) (σ 3)
    IsDensityMatrix R ∧
    R * R = (((q : ℝ)⁻¹ : ℝ) : ℂ) • R ∧
    vnEntropy R = Real.log q ∧
    ptraceRight R = rho2 Ψ (σ 0) (σ 1) ∧
    ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) R) = rho2 Ψ (σ 1) (σ 2) := by
  intro R
  let e4 : ((Fin q × Fin q) × Fin q) × Fin q ≃ (Fin 4 → Fin q) :=
    { toFun := fun p k =>
        if k = σ 0 then p.1.1.1
        else if k = σ 1 then p.1.1.2
        else if k = σ 2 then p.1.2
        else p.2
      invFun := fun x => (((x (σ 0), x (σ 1)), x (σ 2)), x (σ 3))
      left_inv := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => by
        have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
        have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
        have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
        have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
        have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
        have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
        simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      right_inv := fun x => by
        funext k
        have h := σ.apply_symm_apply k
        generalize hs : σ.symm k = m at h
        fin_cases m <;> rw [← h]
        · simp
        · simp [σ.injective.ne (by decide : (1 : Fin 4) ≠ 0)]
        · simp [σ.injective.ne (by decide : (2 : Fin 4) ≠ 0), σ.injective.ne (by decide : (2 : Fin 4) ≠ 1)]
        · simp [σ.injective.ne (by decide : (3 : Fin 4) ≠ 0), σ.injective.ne (by decide : (3 : Fin 4) ≠ 1),
            σ.injective.ne (by decide : (3 : Fin 4) ≠ 2)] }
  let F : Matrix ((Fin q × Fin q) × Fin q) (Fin q) ℂ := Matrix.of fun p c => Ψ (e4 (p, c))
  have hR_FF : R = F * Fᴴ := by
    ext p1 p2
    simp [R, rho3, F, e4, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hFtF : Fᴴ * F = (rho1 Ψ (σ 3))ᵀ := by
    ext c1 c2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, F, rho1,
      Matrix.of_apply]
    have hpart : ∀ x : Fin 4 → Fin q,
        (if x (σ 3) = c2 then Ψ x * star (Ψ (Function.update x (σ 3) c1)) else 0) =
        (if x (σ 3) = c2 then star (Ψ (Function.update x (σ 3) c1)) * Ψ x else 0) :=
      fun x => by by_cases h : x (σ 3) = c2 <;> simp [h, mul_comm]
    simp_rw [hpart]
    have hcomp := (Equiv.sum_comp e4 (fun x => if x (σ 3) = c2 then star (Ψ (Function.update x (σ 3) c1)) * Ψ x else 0)).symm
    conv_rhs => rw [hcomp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single c2]
    · have h30 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
      have h31 : σ 3 ≠ σ 1 := σ.injective.ne (by decide)
      have h32 : σ 3 ≠ σ 2 := σ.injective.ne (by decide)
      have he3 : e4 (p, c2) (σ 3) = c2 := by simp [e4, h30, h31, h32]
      have hupd : Function.update (e4 (p, c2)) (σ 3) c1 = e4 (p, c1) := by
        funext k
        by_cases hk : k = σ 3
        · subst hk; simp [e4, h30, h31, h32]
        · simp [Function.update, hk, e4]
          have h := σ.apply_symm_apply k
          generalize hs : σ.symm k = m at h
          fin_cases m <;> rw [← h] at hk ⊢ <;> simp_all
      simp [he3, hupd]
    · intro c' _ hc'
      have h30 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
      have h31 : σ 3 ≠ σ 1 := σ.injective.ne (by decide)
      have h32 : σ 3 ≠ σ 2 := σ.injective.ne (by decide)
      have he3 : e4 (p, c') (σ 3) = c' := by simp [e4, h30, h31, h32]
      simp [he3, hc']
    · intro hm; exact absurd (Finset.mem_univ c2) hm
  have hFtF_val : Fᴴ * F = (((q : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
    rw [hFtF, hflat3, Matrix.transpose_smul, Matrix.transpose_one]
  have hR_dm : IsDensityMatrix R := by
    refine ⟨?_, ?_⟩
    · rw [hR_FF]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], fun x => ?_⟩
      have h1 : star x ⬝ᵥ ((F * Fᴴ) *ᵥ x) = star (Fᴴ *ᵥ x) ⬝ᵥ (Fᴴ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1
        ext c
        simp [Matrix.vecMul, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, star_sum, mul_comm]
      rw [h1]
      exact Finset.sum_nonneg fun c _ => by
        rw [Pi.star_apply, mul_comm]; exact mul_star_self_nonneg _
    · rw [hR_FF, Matrix.trace_mul_comm, hFtF_val, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, smul_eq_mul]
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      exact_mod_cast inv_mul_cancel₀ hqR
  have hR_sq : R * R = (((q : ℝ)⁻¹ : ℝ) : ℂ) • R := by
    rw [hR_FF]
    calc (F * Fᴴ) * (F * Fᴴ) = F * (Fᴴ * F) * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = F * ((((q : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)) * Fᴴ := by rw [hFtF_val]
      _ = (((q : ℝ)⁻¹ : ℝ) : ℂ) • (F * Fᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hR_ent : vnEntropy R = Real.log q := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have h := vnEntropy_of_sq_eq hR_dm (inv_pos.mpr hq_pos) hR_sq
    rwa [Real.log_inv, neg_neg] at h
  have hptrR : ptraceRight R = rho2 Ψ (σ 0) (σ 1) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [ptraceRight, R, rho3, rho2, Matrix.of_apply]
    have hcomp := (Equiv.sum_comp e4 (fun x =>
      if x (σ 0) = a1 ∧ x (σ 1) = b1 then
        Ψ x * star (Ψ (Function.update (Function.update x (σ 0) a2) (σ 1) b2))
      else 0)).symm
    rw [hcomp, Fintype.sum_prod_type]
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
    have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
    symm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (a1, b1)]
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      have he0 : e4 (((a1, b1), c), d) (σ 0) = a1 := by simp [e4]
      have he1 : e4 (((a1, b1), c), d) (σ 1) = b1 := by simp [e4, h01.symm]
      have hupd : Function.update (Function.update (e4 (((a1, b1), c), d)) (σ 0) a2) (σ 1) b2 =
          e4 (((a2, b2), c), d) := by
        funext k
        have hk := σ.apply_symm_apply k
        generalize hs : σ.symm k = m at hk
        fin_cases m <;> rw [← hk]
        · simp [Function.update, e4, h01]
        · simp [Function.update, e4, h01.symm]
        · simp [Function.update, e4, h02.symm, h12.symm]
        · simp [Function.update, e4, h03.symm, h13.symm, h23.symm]
      simp only [he0, he1, and_self, ↓reduceIte]
      rw [hupd]
      rfl
    · intro ⟨a', b'⟩ _ hab'
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      have he0 : e4 (((a', b'), c), d) (σ 0) = a' := by simp [e4]
      have he1 : e4 (((a', b'), c), d) (σ 1) = b' := by simp [e4, h01.symm]
      have hnot : ¬ (a' = a1 ∧ b' = b1) := fun h => hab' (Prod.ext h.1 h.2)
      simp [he0, he1, hnot]
    · intro hm; exact absurd (Finset.mem_univ (a1, b1)) hm
  have hptrL : ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) R) =
      rho2 Ψ (σ 1) (σ 2) := by
    ext ⟨b1, c1⟩ ⟨b2, c2⟩
    simp only [ptraceLeft, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
      R, rho3, rho2, Matrix.of_apply]
    have hcomp := (Equiv.sum_comp e4 (fun x =>
      if x (σ 1) = b1 ∧ x (σ 2) = c1 then
        Ψ x * star (Ψ (Function.update (Function.update x (σ 1) b2) (σ 2) c2))
      else 0)).symm
    rw [hcomp, Fintype.sum_prod_type]
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
    have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
    symm
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b1]
    · rw [Finset.sum_eq_single c1]
      · refine Finset.sum_congr rfl fun d _ => ?_
        have he1 : e4 (((a, b1), c1), d) (σ 1) = b1 := by simp [e4, h01.symm]
        have he2 : e4 (((a, b1), c1), d) (σ 2) = c1 := by simp [e4, h02.symm, h12.symm]
        have hupd : Function.update (Function.update (e4 (((a, b1), c1), d)) (σ 1) b2) (σ 2) c2 =
            e4 (((a, b2), c2), d) := by
          funext k
          have hk := σ.apply_symm_apply k
          generalize hs : σ.symm k = m at hk
          fin_cases m <;> rw [← hk]
          · simp [Function.update, e4, h01, h02]
          · simp [Function.update, e4, h01.symm, h12]
          · simp [Function.update, e4, h02.symm, h12.symm]
          · simp [Function.update, e4, h03.symm, h13.symm, h23.symm]
        simp only [he1, he2, and_self, ↓reduceIte]
        rw [hupd]
        rfl
      · intro c' _ hc'
        refine Finset.sum_eq_zero fun d _ => ?_
        have he2 : e4 (((a, b1), c'), d) (σ 2) = c' := by simp [e4, h02.symm, h12.symm]
        simp [he2, hc']
      · intro hm; exact absurd (Finset.mem_univ c1) hm
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun d _ => ?_
      have he1 : e4 (((a, b'), c'), d) (σ 1) = b' := by simp [e4, h01.symm]
      simp [he1, hb']
    · intro hm; exact absurd (Finset.mem_univ b1) hm
  exact ⟨hR_dm, hR_sq, hR_ent, hptrR, hptrL⟩

/-- Symmetry of `rho2`: swapping registers corresponds to swapping product coordinates. -/
private lemma rho2_swap {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) {r s : Fin 4} (hrs : r ≠ s) :
    rho2 Ψ s r = Matrix.reindex (Equiv.prodComm (Fin q) (Fin q)) (Equiv.prodComm (Fin q) (Fin q))
      (rho2 Ψ r s) := by
  ext ⟨b1, a1⟩ ⟨b2, a2⟩
  simp only [rho2, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x s = b1 ∧ x r = a1
  · have h' : x r = a1 ∧ x s = b1 := ⟨h.2, h.1⟩
    simp only [h.1, h.2, and_self, ↓reduceIte]
    rw [Function.update_comm hrs]
  · have h' : ¬ (x r = a1 ∧ x s = b1) := fun h1 => h ⟨h1.2, h1.1⟩
    simp [h, h']

/-- Marginal of `rho2 Ψ r s` is `rho1 Ψ r` (right trace) and `rho1 Ψ s` (left trace). -/
private lemma ptraceRight_rho2 {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) {r s : Fin 4} (hrs : r ≠ s) :
    ptraceRight (rho2 Ψ r s) = rho1 Ψ r := by
  ext a1 a2
  simp only [ptraceRight, rho2, rho1, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x r = a1
  · simp only [hx, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single (x s)]
    · simp only [↓reduceIte]
      have hupd : Function.update (Function.update x r a2) s (x s) = Function.update x r a2 := by
        funext k; by_cases hks : k = s <;> simp [Function.update, hks, Ne.symm hrs]
      rw [hupd]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ (x s)) hm
  · simp [hx]

private lemma ptraceLeft_rho2 {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) {r s : Fin 4} (hrs : r ≠ s) :
    ptraceLeft (rho2 Ψ r s) = rho1 Ψ s := by
  have h := ptraceRight_rho2 Ψ hrs.symm
  rw [← h, rho2_swap Ψ hrs]
  ext b1 b2
  simp [ptraceLeft, ptraceRight, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- For any distinct `r, s : Fin 4`, under the hypotheses of Lemma 10.5, `Pm_{r, s} = q • rho2 Ψ r s`
is an orthogonal projector with `ptraceRight Pm = 1`, `ptraceLeft Pm = 1`, `Tr(Pm) = q`, and on any
3 distinct registers `(r, s, t)` the three lifted pair projectors coincide pairwise in product and
commute. -/
private lemma pair_projector_and_triple_comm {q : ℕ} (hq : 0 < q) (Ψ : (Fin 4 → Fin q) → ℂ)
    (hΨ : IsUnitVec Ψ)
    (hS1 : ∀ i : Fin 4, vnEntropy (rho1 Ψ i) = Real.log q)
    (hS2 : ∀ i j : Fin 4, i ≠ j → vnEntropy (rho2 Ψ i j) = Real.log q)
    (σ : Equiv.Perm (Fin 4)) :
    let r := σ 0; let s := σ 1; let t := σ 2; let u := σ 3
    let Pmrs := (q : ℂ) • rho2 Ψ r s
    let Pmst := (q : ℂ) • rho2 Ψ s t
    let Pmrt := (q : ℂ) • rho2 Ψ r t
    let P_rs : Matrix ((Fin q × Fin q) × Fin q) ((Fin q × Fin q) × Fin q) ℂ := embedLeft Pmrs
    let P_st : Matrix ((Fin q × Fin q) × Fin q) ((Fin q × Fin q) × Fin q) ℂ :=
      Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm (embedRight Pmst)
    let P_rt : Matrix ((Fin q × Fin q) × Fin q) ((Fin q × Fin q) × Fin q) ℂ :=
      Matrix.of fun p1 p2 => if p1.1.2 = p2.1.2 then Pmrt (p1.1.1, p1.2) (p2.1.1, p2.2) else 0
    (Pmrs.IsHermitian ∧ Pmrs * Pmrs = Pmrs ∧ ptraceRight Pmrs = 1 ∧ ptraceLeft Pmrs = 1 ∧ Pmrs.trace = (q : ℂ)) ∧
    (P_rs * P_st = (q : ℂ) • rho3 Ψ r s t u ∧
     P_rt * P_st = (q : ℂ) • rho3 Ψ r s t u ∧
     P_rs * P_rt = (q : ℂ) • rho3 Ψ r s t u ∧
     P_rs * P_st = P_st * P_rs ∧
     P_rt * P_st = P_st * P_rt ∧
     P_rs * P_rt = P_rt * P_rs) := by
  intro r s t u Pmrs Pmst Pmrt P_rs P_st P_rt
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hflat : ∀ i : Fin 4, rho1 Ψ i = (((q : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
    intro i
    have hdm : IsDensityMatrix (rho1 Ψ i) := by
      have hre := rho1_eq_reindex_marginal Ψ i
      dsimp only at hre
      rw [hre]
      have hm := marginal_isDensityMatrix (pureDensity_isDensityMatrix hΨ) ({i} : Finset (Fin 4))
      exact ⟨posSemidef_reindex _ hm.1, (trace_reindex_eq _ _).trans hm.2⟩
    have hEq := eq_smul_one_of_vnEntropy_eq_log hdm (by simpa [Fintype.card_fin] using hS1 i)
    simpa [Fintype.card_fin] using hEq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrs : r ≠ s := σ.injective.ne (by decide)
  have hst : s ≠ t := σ.injective.ne (by decide)
  have hrt : r ≠ t := σ.injective.ne (by decide)
  -- Apply `rho3_marginals_and_sq` and `ssa_eq_of_flat_middle` to `(r, s, t, u)`:
  have h3_rst := rho3_marginals_and_sq hq Ψ hΨ σ (hflat u)
  dsimp only at h3_rst
  rcases h3_rst with ⟨hR_dm, hR_sq, hR_ent, hR_ptrR, hR_ptrL⟩
  have hssa1 := ssa_eq_of_flat_middle hR_dm
    (by rw [hR_ptrL, ptraceRight_rho2 Ψ hst]; simpa [Fintype.card_fin] using hflat s)
    (by
      dsimp only
      rw [hR_ptrR, hR_ptrL, ptraceRight_rho2 Ψ hst, hR_ent, hS1 s, hS2 r s hrs, hS2 s t hst])
  dsimp only at hssa1
  have hM1_eq : embedLeft (ptraceRight (rho3 Ψ r s t u)) = (q : ℂ)⁻¹ • P_rs := by
    rw [hR_ptrR]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases hc : b1 = b2
    · simp only [P_rs, Pmrs, embedLeft, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hc, ↓reduceIte]
      change rho2 Ψ (σ 0) (σ 1) a1 a2 = (q : ℂ)⁻¹ * ((q : ℂ) * rho2 Ψ (σ 0) (σ 1) a1 a2)
      rw [← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
    · simp [P_rs, Pmrs, embedLeft, hc]
  have hM2_eq : Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
      (embedRight (ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (rho3 Ψ r s t u)))) =
      (q : ℂ)⁻¹ • P_st := by
    rw [hR_ptrL]; ext ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩
    by_cases ha : a1 = a2
    · simp only [P_st, Pmst, embedRight, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ha, ↓reduceIte]
      change rho2 Ψ (σ 1) (σ 2) (b1, c1) (b2, c2) = (q : ℂ)⁻¹ * ((q : ℂ) * rho2 Ψ (σ 1) (σ 2) (b1, c1) (b2, c2))
      rw [← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
    · simp [P_st, Pmst, embedRight, ha]
  have hP12 : P_rs * P_st = (q : ℂ) • rho3 Ψ r s t u ∧ P_rs * P_st = P_st * P_rs := by
    rcases hssa1 with ⟨heq1, hcm1⟩
    rw [hM1_eq, hM2_eq] at heq1 hcm1
    rw [Fintype.card_fin] at heq1
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at heq1 hcm1
    have hinv : (q : ℂ) * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹) = (q : ℂ)⁻¹ := by field_simp [hq_ne]
    rw [hinv] at heq1
    constructor
    · calc P_rs * P_st = (q : ℂ) • ((q : ℂ)⁻¹ • (P_rs * P_st)) := by rw [smul_smul, mul_inv_cancel₀ hq_ne, one_smul]
        _ = (q : ℂ) • rho3 Ψ r s t u := by rw [← heq1]
    · have hinv2 : (q : ℂ)⁻¹ * (q : ℂ)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hq_ne) (inv_ne_zero hq_ne)
      exact smul_right_injective _ hinv2 hcm1
  -- Second orientation `(r, t, s, u)` (swapping 1 and 2 in `σ`):
  let σ2 : Equiv.Perm (Fin 4) := σ * Equiv.swap (1 : Fin 4) (2 : Fin 4)
  have hσ2_0 : σ2 0 = r := by change σ ((Equiv.swap (1 : Fin 4) 2) 0) = σ 0; rw [show (Equiv.swap (1 : Fin 4) 2) 0 = 0 by decide]
  have hσ2_1 : σ2 1 = t := by simp [σ2, t]
  have hσ2_2 : σ2 2 = s := by simp [σ2, s]
  have hσ2_3 : σ2 3 = u := by change σ ((Equiv.swap (1 : Fin 4) 2) 3) = σ 3; rw [show (Equiv.swap (1 : Fin 4) 2) 3 = 3 by decide]
  have h3_rts := rho3_marginals_and_sq hq Ψ hΨ σ2 (by rw [hσ2_3]; exact hflat u)
  dsimp only at h3_rts
  rw [hσ2_0, hσ2_1, hσ2_2, hσ2_3] at h3_rts
  rcases h3_rts with ⟨hR2_dm, _, hR2_ent, hR2_ptrR, hR2_ptrL⟩
  have hssa2 := ssa_eq_of_flat_middle hR2_dm
    (by rw [hR2_ptrL, ptraceRight_rho2 Ψ hst.symm]; simpa [Fintype.card_fin] using hflat t)
    (by
      dsimp only
      rw [hR2_ptrR, hR2_ptrL, ptraceRight_rho2 Ψ hst.symm, hR2_ent, hS1 t, hS2 r t hrt, hS2 t s hst.symm])
  dsimp only at hssa2
  -- Transport `hssa2` back via `eSwap23 : ((Fin q × Fin q) × Fin q) ≃ ((Fin q × Fin q) × Fin q)` swapping 2nd & 3rd:
  let e23 : (Fin q × Fin q) × Fin q ≃ (Fin q × Fin q) × Fin q :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hre_R2 : Matrix.reindex e23 e23 (rho3 Ψ r t s u) = rho3 Ψ r s t u := by
    ext ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e23, Equiv.coe_fn_symm_mk, rho3, Matrix.of_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    · congr 1; funext k; by_cases hkr : k = r <;> by_cases hks : k = s <;> by_cases hkt : k = t <;>
        simp [hkr, hks, hkt, hst, hst.symm]
    · congr 2; funext k; by_cases hkr : k = r <;> by_cases hks : k = s <;> by_cases hkt : k = t <;>
        simp [hkr, hks, hkt, hst, hst.symm]
  have hre_Mrt : Matrix.reindex e23 e23 (embedLeft (ptraceRight (rho3 Ψ r t s u))) = (q : ℂ)⁻¹ • P_rt := by
    rw [hR2_ptrR]
    ext ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩
    by_cases hb : b1 = b2 <;> simp [e23, embedLeft, P_rt, Pmrt, hb, hq_ne]
  have hre_Mst : Matrix.reindex e23 e23 (Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
      (embedRight (ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (rho3 Ψ r t s u))))) =
      (q : ℂ)⁻¹ • P_st := by
    rw [hR2_ptrL, rho2_swap Ψ hst]
    ext ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩
    by_cases ha : a1 = a2 <;> simp [e23, embedRight, P_st, Pmst, ha, hq_ne]
  have hP23 : P_rt * P_st = (q : ℂ) • rho3 Ψ r s t u ∧ P_rt * P_st = P_st * P_rt := by
    rcases hssa2 with ⟨heq2, hcm2⟩
    have heq2' := congrArg (Matrix.reindex e23 e23) heq2
    have hcm2' := congrArg (Matrix.reindex e23 e23) hcm2
    rw [reindex_smul_eq, reindex_mul_eq] at heq2'
    rw [reindex_mul_eq, reindex_mul_eq] at hcm2'
    rw [hre_R2, hre_Mrt, hre_Mst, Fintype.card_fin] at heq2'
    rw [hre_Mrt, hre_Mst] at hcm2'
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at heq2' hcm2'
    have hinv : (q : ℂ) * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹) = (q : ℂ)⁻¹ := by field_simp [hq_ne]
    rw [hinv] at heq2'
    constructor
    · calc P_rt * P_st = (q : ℂ) • ((q : ℂ)⁻¹ • (P_rt * P_st)) := by rw [smul_smul, mul_inv_cancel₀ hq_ne, one_smul]
        _ = (q : ℂ) • rho3 Ψ r s t u := by rw [← heq2']
    · have hinv2 : (q : ℂ)⁻¹ * (q : ℂ)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hq_ne) (inv_ne_zero hq_ne)
      exact smul_right_injective _ hinv2 hcm2'
  -- Third orientation `(s, r, t, u)` (swapping 0 and 1 in `σ`):
  let σ3 : Equiv.Perm (Fin 4) := σ * Equiv.swap (0 : Fin 4) (1 : Fin 4)
  have hσ3_0 : σ3 0 = s := by simp [σ3, s]
  have hσ3_1 : σ3 1 = r := by simp [σ3, r]
  have hσ3_2 : σ3 2 = t := by change σ ((Equiv.swap (0 : Fin 4) 1) 2) = σ 2; rw [show (Equiv.swap (0 : Fin 4) 1) 2 = 2 by decide]
  have hσ3_3 : σ3 3 = u := by change σ ((Equiv.swap (0 : Fin 4) 1) 3) = σ 3; rw [show (Equiv.swap (0 : Fin 4) 1) 3 = 3 by decide]
  have h3_srt := rho3_marginals_and_sq hq Ψ hΨ σ3 (by rw [hσ3_3]; exact hflat u)
  dsimp only at h3_srt
  rw [hσ3_0, hσ3_1, hσ3_2, hσ3_3] at h3_srt
  rcases h3_srt with ⟨hR3_dm, _, hR3_ent, hR3_ptrR, hR3_ptrL⟩
  have hssa3 := ssa_eq_of_flat_middle hR3_dm
    (by rw [hR3_ptrL, ptraceRight_rho2 Ψ hrt]; simpa [Fintype.card_fin] using hflat r)
    (by
      dsimp only
      rw [hR3_ptrR, hR3_ptrL, ptraceRight_rho2 Ψ hrt, hR3_ent, hS1 r, hS2 s r hrs.symm, hS2 r t hrt])
  dsimp only at hssa3
  let e12 : (Fin q × Fin q) × Fin q ≃ (Fin q × Fin q) × Fin q :=
    { toFun := fun p => ((p.1.2, p.1.1), p.2)
      invFun := fun p => ((p.1.2, p.1.1), p.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hre_R3 : Matrix.reindex e12 e12 (rho3 Ψ s r t u) = rho3 Ψ r s t u := by
    ext ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e12, Equiv.coe_fn_symm_mk, rho3, Matrix.of_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    · congr 1; funext k; by_cases hkr : k = r <;> by_cases hks : k = s <;> by_cases hkt : k = t <;>
        simp [hkr, hks, hkt, hrs, hrs.symm, hrt.symm, hst.symm]
    · congr 2; funext k; by_cases hkr : k = r <;> by_cases hks : k = s <;> by_cases hkt : k = t <;>
        simp [hkr, hks, hkt, hrs, hrs.symm, hrt.symm, hst.symm]
  have hre_Mrs : Matrix.reindex e12 e12 (embedLeft (ptraceRight (rho3 Ψ s r t u))) = (q : ℂ)⁻¹ • P_rs := by
    rw [hR3_ptrR, rho2_swap Ψ hrs]
    ext ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩
    by_cases hc : c1 = c2 <;> simp [e12, embedLeft, P_rs, Pmrs, hc, hq_ne]
  have hre_Mrt3 : Matrix.reindex e12 e12 (Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
      (embedRight (ptraceLeft (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (rho3 Ψ s r t u))))) =
      (q : ℂ)⁻¹ • P_rt := by
    rw [hR3_ptrL]
    ext ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩
    by_cases hb : b1 = b2 <;> simp [e12, embedRight, P_rt, Pmrt, hb, hq_ne]
  have hP13 : P_rs * P_rt = (q : ℂ) • rho3 Ψ r s t u ∧ P_rs * P_rt = P_rt * P_rs := by
    rcases hssa3 with ⟨heq3, hcm3⟩
    have heq3' := congrArg (Matrix.reindex e12 e12) heq3
    have hcm3' := congrArg (Matrix.reindex e12 e12) hcm3
    rw [reindex_smul_eq, reindex_mul_eq] at heq3'
    rw [reindex_mul_eq, reindex_mul_eq] at hcm3'
    rw [hre_R3, hre_Mrs, hre_Mrt3, Fintype.card_fin] at heq3'
    rw [hre_Mrs, hre_Mrt3] at hcm3'
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at heq3' hcm3'
    have hinv : (q : ℂ) * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹) = (q : ℂ)⁻¹ := by field_simp [hq_ne]
    rw [hinv] at heq3'
    constructor
    · calc P_rs * P_rt = (q : ℂ) • ((q : ℂ)⁻¹ • (P_rs * P_rt)) := by rw [smul_smul, mul_inv_cancel₀ hq_ne, one_smul]
        _ = (q : ℂ) • rho3 Ψ r s t u := by rw [← heq3']
    · have hinv2 : (q : ℂ)⁻¹ * (q : ℂ)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hq_ne) (inv_ne_zero hq_ne)
      exact smul_right_injective _ hinv2 hcm3'
  -- Deduce `P_rs * rho3 = rho3`, hence `Tr(rho2^2) = q⁻¹`, hence `Pmrs * Pmrs = Pmrs`:
  have hP_rs_sq_R : (P_rs * P_rs - 1) * rho3 Ψ r s t u = 0 := by
    have h1 : P_rs * P_rs * ((q : ℂ) • rho3 Ψ r s t u) = (q : ℂ) • rho3 Ψ r s t u := by
      have hsq' : ((q : ℂ) • rho3 Ψ r s t u) * ((q : ℂ) • rho3 Ψ r s t u) = (q : ℂ) • rho3 Ψ r s t u := by
        rw [Matrix.smul_mul, Matrix.mul_smul, hR_sq, smul_smul, smul_smul]
        congr 1; push_cast; field_simp [hq_ne]
      calc P_rs * P_rs * ((q : ℂ) • rho3 Ψ r s t u)
          = P_rs * P_rs * (P_rt * P_st) := by rw [hP23.1]
        _ = P_rs * (P_rs * P_rt) * P_st := by simp only [Matrix.mul_assoc]
        _ = P_rs * (P_rt * P_rs) * P_st := by rw [hP13.2]
        _ = (P_rs * P_rt) * (P_rs * P_st) := by simp only [Matrix.mul_assoc]
        _ = ((q : ℂ) • rho3 Ψ r s t u) * ((q : ℂ) • rho3 Ψ r s t u) := by rw [hP13.1, hP12.1]
        _ = (q : ℂ) • rho3 Ψ r s t u := hsq'
    rw [Matrix.mul_smul] at h1
    have h2 : P_rs * P_rs * rho3 Ψ r s t u = rho3 Ψ r s t u := smul_right_injective _ hq_ne h1
    rw [Matrix.sub_mul, Matrix.one_mul, h2, sub_self]
  have hrho2_dm : IsDensityMatrix (rho2 Ψ r s) := by
    have hre := rho2_eq_reindex_marginal Ψ hrs
    dsimp only at hre
    rw [hre]
    have hm := marginal_isDensityMatrix (pureDensity_isDensityMatrix hΨ) ({r, s} : Finset (Fin 4))
    exact ⟨posSemidef_reindex _ hm.1, (trace_reindex_eq _ _).trans hm.2⟩
  have hP_rs_psd : P_rs.PosSemidef := by
    have hPm_psd : Pmrs.PosSemidef := by
      have h1 : Pmrs = ((q : ℝ) : ℂ) • rho2 Ψ r s := by simp [Pmrs]
      rw [h1]
      have hrho2_psd := Matrix.posSemidef_iff_dotProduct_mulVec.mp hrho2_dm.1
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hrho2_psd.1.eq]; simp, fun x => ?_⟩
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hnn := hrho2_psd.2 x
      rw [Complex.nonneg_iff] at hnn ⊢
      refine ⟨?_, ?_⟩
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg hq_pos.le hnn.1
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hnn.2, mul_zero]
    -- `embedLeft` of `PosSemidef` is `PosSemidef`:
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hPm_psd ⊢
    refine ⟨by rw [Matrix.IsHermitian, embedLeft_conjTranspose, hPm_psd.1.eq], fun x => ?_⟩
    have hquad : star x ⬝ᵥ (embedLeft Pmrs *ᵥ x) =
        ∑ c : Fin q, star (fun p : Fin q × Fin q => x (p, c)) ⬝ᵥ (Pmrs *ᵥ fun p => x (p, c)) := by
      simp only [dotProduct, Matrix.mulVec, embedLeft, Matrix.of_apply, Pi.star_apply,
        Fintype.sum_prod_type]
      calc ∑ p1 : Fin q, ∑ p2 : Fin q, ∑ c : Fin q,
              star (x ((p1, p2), c)) * ∑ q1 : Fin q, ∑ q2 : Fin q, ∑ c2 : Fin q,
                (if c = c2 then Pmrs (p1, p2) (q1, q2) else 0) * x ((q1, q2), c2)
          = ∑ p1 : Fin q, ∑ c : Fin q, ∑ p2 : Fin q,
              star (x ((p1, p2), c)) * ∑ q1 : Fin q, ∑ q2 : Fin q,
                Pmrs (p1, p2) (q1, q2) * x ((q1, q2), c) :=
            Finset.sum_congr rfl fun p1 _ => by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p2 _ => ?_
              congr 1
              refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ => ?_
              rw [Finset.sum_eq_single c]
              · simp
              · intro c2 _ hc2; simp [Ne.symm hc2]
              · intro hm; exact absurd (Finset.mem_univ c) hm
        _ = ∑ c : Fin q, ∑ p1 : Fin q, ∑ p2 : Fin q,
              star (x ((p1, p2), c)) * ∑ q1 : Fin q, ∑ q2 : Fin q,
                Pmrs (p1, p2) (q1, q2) * x ((q1, q2), c) := Finset.sum_comm
    rw [hquad]
    exact Finset.sum_nonneg fun c _ => hPm_psd.2 _
  have hP_rs_R : P_rs * rho3 Ψ r s t u = rho3 Ψ r s t u := by
    have hpos : (P_rs + ((1 : ℝ) : ℂ) • 1).PosDef := posDef_add_eps_one hP_rs_psd one_pos
    have hunit : IsUnit (P_rs + 1) := by simpa using hpos.isUnit
    have hfac : (P_rs + 1) * ((P_rs - 1) * rho3 Ψ r s t u) = 0 := by
      have hmul : (P_rs + 1) * (P_rs - 1) = P_rs * P_rs - 1 := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul]
        abel
      rw [← Matrix.mul_assoc, hmul, hP_rs_sq_R]
    have h0 : (P_rs - 1) * rho3 Ψ r s t u = 0 := by
      rcases hunit with ⟨u_mat, hu_mat⟩
      have hL : (↑u_mat⁻¹ : Matrix _ _ ℂ) * (P_rs + 1) = 1 := by rw [← hu_mat]; exact Units.inv_mul u_mat
      calc (P_rs - 1) * rho3 Ψ r s t u
          = 1 * ((P_rs - 1) * rho3 Ψ r s t u) := (Matrix.one_mul _).symm
        _ = ((↑u_mat⁻¹ : Matrix _ _ ℂ) * (P_rs + 1)) * ((P_rs - 1) * rho3 Ψ r s t u) := by rw [hL]
        _ = (↑u_mat⁻¹ : Matrix _ _ ℂ) * ((P_rs + 1) * ((P_rs - 1) * rho3 Ψ r s t u)) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hfac, Matrix.mul_zero]
    rw [Matrix.sub_mul, Matrix.one_mul] at h0
    exact sub_eq_zero.mp h0
  have htr_sq : (rho2 Ψ r s * rho2 Ψ r s).trace = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
    have htr1 : (P_rs * rho3 Ψ r s t u).trace = (Pmrs * rho2 Ψ r s).trace := by
      rw [← hR_ptrR]
      dsimp only [P_rs]
      rw [Matrix.trace_mul_comm, trace_mul_embedLeft, Matrix.trace_mul_comm]
    have htr2 : (P_rs * rho3 Ψ r s t u).trace = 1 := by rw [hP_rs_R, hR_dm.2]
    rw [htr2] at htr1
    simp only [Pmrs, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at htr1
    calc (rho2 Ψ r s * rho2 Ψ r s).trace
        = (q : ℂ)⁻¹ * ((q : ℂ) * (rho2 Ψ r s * rho2 Ψ r s).trace) := by
          rw [← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
      _ = (q : ℂ)⁻¹ * 1 := by rw [← htr1]
      _ = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  have hrho2_sq : rho2 Ψ r s * rho2 Ψ r s = (((q : ℝ)⁻¹ : ℝ) : ℂ) • rho2 Ψ r s :=
    density_sq_eq_of_vnEntropy_and_trace_sq hrho2_dm hq_pos (hS2 r s hrs) htr_sq
  have hPm_herm : Pmrs.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hrho2_dm.1.isHermitian.eq, star_natCast]
  have hPm_sq : Pmrs * Pmrs = Pmrs := by
    dsimp only [Pmrs]
    rw [Matrix.smul_mul, Matrix.mul_smul, hrho2_sq, smul_smul, smul_smul]
    congr 1; push_cast; field_simp [hq_ne]
  have hPm_ptrR : ptraceRight Pmrs = 1 := by
    dsimp only [Pmrs]
    rw [ptraceRight_smul, ptraceRight_rho2 Ψ hrs, hflat r, smul_smul]
    have : (q : ℂ) * (((q : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by push_cast; exact mul_inv_cancel₀ hq_ne
    rw [this, one_smul]
  have hPm_ptrL : ptraceLeft Pmrs = 1 := by
    dsimp only [Pmrs]
    have hsm : ptraceLeft ((q : ℂ) • rho2 Ψ r s) = (q : ℂ) • ptraceLeft (rho2 Ψ r s) := by
      ext i j; simp [ptraceLeft, Finset.mul_sum]
    rw [hsm, ptraceLeft_rho2 Ψ hrs, hflat s, smul_smul]
    have : (q : ℂ) * (((q : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by push_cast; exact mul_inv_cancel₀ hq_ne
    rw [this, one_smul]
  have hPm_tr : Pmrs.trace = (q : ℂ) := by
    dsimp only [Pmrs]; rw [Matrix.trace_smul, hrho2_dm.2, smul_eq_mul, mul_one]
  exact ⟨⟨hPm_herm, hPm_sq, hPm_ptrR, hPm_ptrL, hPm_tr⟩,
    ⟨hP12.1, hP23.1, hP13.1, hP12.2, hP23.2, hP13.2⟩⟩

/-- Transfer operator `T_{r → s}(X) := Tr_r ((X ⊗ 1) * Pm_{r, s})` sending operators on party `r`
to operators on party `s`. -/
private def transferOp {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) (r s : Fin 4)
    (X : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  ptraceLeft (embedLeft X * ((q : ℂ) • rho2 Ψ r s))

private lemma transferOp_conjTranspose {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) {r s : Fin 4}
    (hH : ((q : ℂ) • rho2 Ψ r s).IsHermitian) (X : Matrix (Fin q) (Fin q) ℂ) :
    (transferOp Ψ r s X)ᴴ = transferOp Ψ r s Xᴴ := by
  ext b1 b2
  simp only [transferOp, ptraceLeft, embedLeft, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.mul_apply, star_sum, star_mul', Fintype.sum_prod_type]
  calc ∑ a1 : Fin q, ∑ a2 : Fin q, ∑ c : Fin q,
          star (if b2 = c then X a1 a2 else 0) * star (((q : ℂ) • rho2 Ψ r s) (a2, c) (a1, b1))
      = ∑ a1 : Fin q, ∑ a2 : Fin q,
          star (X a1 a2) * star (((q : ℂ) • rho2 Ψ r s) (a2, b2) (a1, b1)) :=
        Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by
          rw [Finset.sum_eq_single b2]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hm; exact absurd (Finset.mem_univ b2) hm
    _ = ∑ a2 : Fin q, ∑ a1 : Fin q,
          star (X a1 a2) * ((q : ℂ) • rho2 Ψ r s) (a1, b1) (a2, b2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ => ?_
        have hPm := congrFun (congrFun hH.eq (a1, b1)) (a2, b2)
        simp only [Matrix.conjTranspose_apply] at hPm
        rw [hPm]
    _ = ∑ a2 : Fin q, ∑ a1 : Fin q, ∑ c : Fin q,
          (if b1 = c then star (X a1 a2) else 0) * ((q : ℂ) • rho2 Ψ r s) (a1, c) (a2, b2) :=
        Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ => by
          symm
          rw [Finset.sum_eq_single b1]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hm; exact absurd (Finset.mem_univ b1) hm

private lemma ptraceLeft_embedRight_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix β β ℂ) (M : Matrix (α × β) (α × β) ℂ) :
    ptraceLeft (embedRight A * M) = A * ptraceLeft M := by
  ext b1 b2
  simp only [ptraceLeft, embedRight, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  calc ∑ a : α, ∑ a' : α, ∑ c : β, (if a = a' then A b1 c else 0) * M (a', c) (a, b2)
      = ∑ a : α, ∑ c : β, A b1 c * M (a, c) (a, b2) :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
          · intro hm; exact absurd (Finset.mem_univ a) hm
    _ = ∑ c : β, A b1 c * ∑ a : α, M (a, c) (a, b2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm

private lemma ptraceLeft_mul_embedRight {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (M : Matrix (α × β) (α × β) ℂ) (B : Matrix β β ℂ) :
    ptraceLeft (M * embedRight B) = ptraceLeft M * B := by
  ext b1 b2
  simp only [ptraceLeft, embedRight, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  calc ∑ a : α, ∑ a' : α, ∑ c : β, M (a, b1) (a', c) * (if a' = a then B c b2 else 0)
      = ∑ a : α, ∑ c : β, M (a, b1) (a, c) * B c b2 :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [ha']
          · intro hm; exact absurd (Finset.mem_univ a) hm
    _ = ∑ c : β, (∑ a : α, M (a, b1) (a, c)) * B c b2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm

private lemma embedLeft_mul_embedRight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    embedLeft A * embedRight B = embedRight B * embedLeft A := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.mul_apply, embedLeft, embedRight, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a2]
  · rw [Finset.sum_eq_single b1]
    · simp only [↓reduceIte]
      symm
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single b2]
        · simp [mul_comm]
        · intro b' _ hb'; simp [hb']
        · intro hm; exact absurd (Finset.mem_univ b2) hm
      · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
      · intro hm; exact absurd (Finset.mem_univ a1) hm
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro hm; exact absurd (Finset.mem_univ b1) hm
  · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [ha']
  · intro hm; exact absurd (Finset.mem_univ a2) hm

/-- **Pythagorean Transfer Contraction**:
`hsNormSq ((embedRight Y - embedLeft (T_{s → r} Y)) * Pm_{r, s}) = hsNormSq Y - hsNormSq (T_{s → r} Y)`
for EVERY `q × q` matrix `Y`. -/
private lemma transferOp_pythagoras {q : ℕ} (Ψ : (Fin 4 → Fin q) → ℂ) {r s : Fin 4} (hrs : r ≠ s)
    (hH : ((q : ℂ) • rho2 Ψ r s).IsHermitian)
    (hsq : ((q : ℂ) • rho2 Ψ r s) * ((q : ℂ) • rho2 Ψ r s) = ((q : ℂ) • rho2 Ψ r s))
    (hptrR : ptraceRight ((q : ℂ) • rho2 Ψ r s) = 1)
    (hptrL : ptraceLeft ((q : ℂ) • rho2 Ψ r s) = 1)
    (Y : Matrix (Fin q) (Fin q) ℂ) :
    let Pm := (q : ℂ) • rho2 Ψ r s
    let Z := transferOp Ψ s r Y
    hsNormSq ((embedRight Y - embedLeft Z) * Pm) = hsNormSq Y - hsNormSq Z := by
  intro Pm Z
  have hptrR_Y : ptraceRight (embedRight Y * Pm) = Z := by
    ext a1 a2
    simp only [ptraceRight, embedRight, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Z, transferOp, ptraceLeft, embedLeft, Pm]
    rw [rho2_swap Ψ hrs]
    simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_eq_single a1]
    · refine Finset.sum_congr rfl fun b2 _ => ?_
      symm
      rw [Finset.sum_eq_single a1]
      · simp
      · intro a' _ ha'; simp [Ne.symm ha']
      · intro hm; exact absurd (Finset.mem_univ a1) hm
    · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
    · intro hm; exact absurd (Finset.mem_univ a1) hm
  have hptrR_Yh : ptraceRight (embedRight Yᴴ * Pm) = Zᴴ := by
    have hPmsr_H : ((q : ℂ) • rho2 Ψ s r).IsHermitian := by
      rw [rho2_swap Ψ hrs]
      have hsm : ((q : ℂ) • Matrix.reindex (Equiv.prodComm (Fin q) (Fin q)) (Equiv.prodComm (Fin q) (Fin q))
          (rho2 Ψ r s)) = Matrix.reindex (Equiv.prodComm (Fin q) (Fin q)) (Equiv.prodComm (Fin q) (Fin q)) Pm := by
        ext p1 p2; simp [Pm]
      rw [hsm]
      exact isHermitian_reindex _ hH
    rw [transferOp_conjTranspose Ψ hPmsr_H Y]
    ext a1 a2
    simp only [ptraceRight, embedRight, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      transferOp, ptraceLeft, embedLeft, Pm]
    rw [rho2_swap Ψ hrs]
    simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_eq_single a1]
    · refine Finset.sum_congr rfl fun b2 _ => ?_
      symm
      rw [Finset.sum_eq_single a1]
      · simp
      · intro a' _ ha'; simp [Ne.symm ha']
      · intro hm; exact absurd (Finset.mem_univ a1) hm
    · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
    · intro hm; exact absurd (Finset.mem_univ a1) hm
  have htr_exp : (((embedRight Y - embedLeft Z) * Pm)ᴴ * ((embedRight Y - embedLeft Z) * Pm)).trace =
      (Yᴴ * Y).trace - (Zᴴ * Z).trace := by
    have hconj : ((embedRight Y - embedLeft Z) * Pm)ᴴ = Pm * (embedRight Yᴴ - embedLeft Zᴴ) := by
      rw [Matrix.conjTranspose_mul, hH.eq, Matrix.conjTranspose_sub, embedLeft_conjTranspose]
      congr 2
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;> simp [embedRight, Matrix.conjTranspose_apply, ha, Ne.symm]
    rw [hconj]
    have hcyc : (Pm * (embedRight Yᴴ - embedLeft Zᴴ) * ((embedRight Y - embedLeft Z) * Pm)).trace =
        ((embedRight Yᴴ - embedLeft Zᴴ) * (embedRight Y - embedLeft Z) * Pm).trace := by
      calc (Pm * (embedRight Yᴴ - embedLeft Zᴴ) * ((embedRight Y - embedLeft Z) * Pm)).trace
          = (Pm * ((embedRight Yᴴ - embedLeft Zᴴ) * (embedRight Y - embedLeft Z) * Pm)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((embedRight Yᴴ - embedLeft Zᴴ) * (embedRight Y - embedLeft Z) * (Pm * Pm)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((embedRight Yᴴ - embedLeft Zᴴ) * (embedRight Y - embedLeft Z) * Pm).trace := by rw [hsq]
    rw [hcyc]
    have hexp : (embedRight Yᴴ - embedLeft Zᴴ) * (embedRight Y - embedLeft Z) * Pm =
        embedRight (Yᴴ * Y) * Pm - embedRight Yᴴ * embedLeft Z * Pm -
          embedLeft Zᴴ * embedRight Y * Pm + embedLeft (Zᴴ * Z) * Pm := by
      have hER : embedRight Yᴴ * embedRight Y = embedRight (α := Fin q) (Yᴴ * Y) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.mul_apply, embedRight, Matrix.of_apply, Fintype.sum_prod_type]
        by_cases ha : a1 = a2
        · subst ha
          rw [Finset.sum_eq_single a1]
          · simp
          · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
          · intro hm; exact absurd (Finset.mem_univ a1) hm
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun _ _ => ?_
          by_cases h1 : a1 = a'
          · subst h1; simp [ha]
          · simp [h1]
      have hEL : embedLeft Zᴴ * embedLeft Z = embedLeft (β := Fin q) (Zᴴ * Z) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.mul_apply, embedLeft, Matrix.of_apply, Fintype.sum_prod_type]
        by_cases hb : b1 = b2
        · subst hb
          rw [Finset.sum_comm, Finset.sum_eq_single b1]
          · simp
          · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb']
          · intro hm; exact absurd (Finset.mem_univ b1) hm
        · simp only [hb, ↓reduceIte]
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun b' _ => ?_
          by_cases h1 : b1 = b'
          · subst h1; simp [hb]
          · simp [h1]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.sub_mul, hER, hEL]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : (embedRight (Yᴴ * Y) * Pm).trace = (Yᴴ * Y).trace := by
      rw [Matrix.trace_mul_comm, trace_mul_embedRight, hptrL, Matrix.one_mul]
    have h2 : (embedLeft (Zᴴ * Z) * Pm).trace = (Zᴴ * Z).trace := by
      rw [Matrix.trace_mul_comm, trace_mul_embedLeft, hptrR, Matrix.one_mul]
    have h3 : (embedRight Yᴴ * embedLeft Z * Pm).trace = (Zᴴ * Z).trace := by
      rw [← embedLeft_mul_embedRight, Matrix.mul_assoc, Matrix.trace_mul_comm,
          trace_mul_embedLeft, hptrR_Yh, Matrix.trace_mul_comm]
    have h4 : (embedLeft Zᴴ * embedRight Y * Pm).trace = (Zᴴ * Z).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, trace_mul_embedLeft, hptrR_Y, Matrix.trace_mul_comm]
    rw [h1, h2, h3, h4]
    ring
  unfold hsNormSq hsInner
  rw [htr_exp, Complex.sub_re]

/-- Standard matrix unit `E_{a, b}` on `Fin q`. -/
private def matUnit {q : ℕ} (a b : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

/-- Step A of Supplementary Lemma 10.5: pair-projector properties and pairwise commutativity of
all transfer operators into party `2`. -/
private theorem ghz_intertwine_and_comm {q : ℕ} (hq : 0 < q)
    (Ψ : (Fin 4 → Fin q) → ℂ) (hΨ : IsUnitVec Ψ)
    (hS1' : ∀ i : Fin 4, vnEntropy (rho1 Ψ i) = Real.log q)
    (hS2' : ∀ i j : Fin 4, i ≠ j → vnEntropy (rho2 Ψ i j) = Real.log q) :
    (∀ r s : Fin 4, r ≠ s →
      ((q : ℂ) • rho2 Ψ r s).IsHermitian ∧
      ((q : ℂ) • rho2 Ψ r s) * ((q : ℂ) • rho2 Ψ r s) = (q : ℂ) • rho2 Ψ r s ∧
      ptraceRight ((q : ℂ) • rho2 Ψ r s) = 1 ∧
      ptraceLeft ((q : ℂ) • rho2 Ψ r s) = 1 ∧
      ((q : ℂ) • rho2 Ψ r s).trace = (q : ℂ)) ∧
    (∀ j1 j2 : Fin 4, j1 ≠ 2 → j2 ≠ 2 →
      ∀ X Y : Matrix (Fin q) (Fin q) ℂ,
        transferOp Ψ j1 2 X * transferOp Ψ j2 2 Y = transferOp Ψ j2 2 Y * transferOp Ψ j1 2 X) := by
  have hPm_prop : ∀ r s : Fin 4, r ≠ s →
      ((q : ℂ) • rho2 Ψ r s).IsHermitian ∧
      ((q : ℂ) • rho2 Ψ r s) * ((q : ℂ) • rho2 Ψ r s) = (q : ℂ) • rho2 Ψ r s ∧
      ptraceRight ((q : ℂ) • rho2 Ψ r s) = 1 ∧
      ptraceLeft ((q : ℂ) • rho2 Ψ r s) = 1 ∧
      ((q : ℂ) • rho2 Ψ r s).trace = (q : ℂ) := by
    intro r s hrs
    have hex : ∃ σ : Equiv.Perm (Fin 4), σ 0 = r ∧ σ 1 = s := by
      fin_cases r <;> fin_cases s <;> try exact absurd rfl hrs
      · exact ⟨Equiv.refl _, rfl, rfl⟩
      · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
      · exact ⟨Equiv.swap 1 3, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 3, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 3, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide, by decide⟩
    rcases hex with ⟨σ, hσ0, hσ1⟩
    have hp := (pair_projector_and_triple_comm hq Ψ hΨ hS1' hS2' σ).1
    rwa [hσ0, hσ1] at hp
  have hintertwine : ∀ r s t : Fin 4, r ≠ s → s ≠ t → r ≠ t →
      ∀ X : Matrix (Fin q) (Fin q) ℂ,
        ((q : ℂ) • rho2 Ψ r t) * embedRight (transferOp Ψ s t X) =
          embedLeft (transferOp Ψ s r X) * ((q : ℂ) • rho2 Ψ r t) := by
    intro r s t hrs hst hrt X
    have hex : ∃ σ : Equiv.Perm (Fin 4), σ 0 = r ∧ σ 1 = s ∧ σ 2 = t := by
      have hfin : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
          ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by decide
      rcases hfin r s t hrs hst hrt with ⟨u, hur, hus, hut⟩
      let f : Fin 4 → Fin 4 := fun k => match k with | 0 => r | 1 => s | 2 => t | 3 => u
      have hinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij <;>
          first | rfl | exact absurd hij hrs | exact absurd hij hrt | exact absurd hij hst |
            exact absurd hij.symm hrs | exact absurd hij.symm hrt | exact absurd hij.symm hst |
            exact absurd hij hur | exact absurd hij hus | exact absurd hij hut |
            exact absurd hij.symm hur | exact absurd hij.symm hus | exact absurd hij.symm hut
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl⟩
    rcases hex with ⟨σ, hσ0, hσ1, hσ2⟩
    have htriple := (pair_projector_and_triple_comm hq Ψ hΨ hS1' hS2' σ).2
    rw [hσ0, hσ1, hσ2] at htriple
    -- `htriple.2.1 : P_rt * P_st = q • rho3` and `htriple.2.2.1 : P_rs * P_rt = q • rho3`,
    -- and `htriple.2.2.2.2.2 : P_rs * P_rt = P_rt * P_rs`.
    -- Multiply `(I_r ⊗ X_s ⊗ I_t)` on the right by `P_rt * P_st = P_rs * P_rt` and trace out `s`:
    let M_rt : Matrix ((Fin q × Fin q) × Fin q) ((Fin q × Fin q) × Fin q) ℂ :=
      Matrix.of fun p1 p2 =>
        if p1.1.2 = p2.1.2 then ((q : ℂ) • rho2 Ψ r t) (p1.1.1, p1.2) (p2.1.1, p2.2) else 0
    let M_st : Matrix ((Fin q × Fin q) × Fin q) ((Fin q × Fin q) × Fin q) ℂ :=
      Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
        (embedRight ((q : ℂ) • rho2 Ψ s t))
    let M_rs : Matrix ((Fin q × Fin q) × Fin q) ((Fin q × Fin q) × Fin q) ℂ :=
      embedLeft ((q : ℂ) • rho2 Ψ r s)
    have heq_3 : M_rt * M_st = M_rs * M_rt := htriple.2.1.trans htriple.2.2.1.symm
    ext ⟨a1, c1⟩ ⟨a2, c2⟩
    have hsum : (∑ b1 : Fin q, ∑ b2 : Fin q, X b1 b2 * (M_rt * M_st) ((a1, b2), c1) ((a2, b1), c2)) =
        ∑ b1 : Fin q, ∑ b2 : Fin q, X b1 b2 * (M_rs * M_rt) ((a1, b2), c1) ((a2, b1), c2) :=
      Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
        congrArg (fun z => X b1 b2 * z) (congrFun (congrFun heq_3 ((a1, b2), c1)) ((a2, b1), c2))
    simp only [M_rt, M_st, M_rs, Matrix.mul_apply, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.prodAssoc_apply, embedRight, embedLeft, Fintype.sum_prod_type] at hsum
    -- Simplify LHS of `hsum` to `(Pm_{r,t} * embedRight (T_{s→t} X)) (a1,c1) (a2,c2)`:
    have hLHS : (∑ b1 : Fin q, ∑ b2 : Fin q, X b1 b2 *
        ∑ a' : Fin q, ∑ b' : Fin q, ∑ c' : Fin q,
          (if b2 = b' then ((q : ℂ) • rho2 Ψ r t) (a1, c1) (a', c') else 0) *
          (if a' = a2 then ((q : ℂ) • rho2 Ψ s t) (b', c') (b1, c2) else 0)) =
        (((q : ℂ) • rho2 Ψ r t) * embedRight (α := Fin q) (transferOp Ψ s t X)) (a1, c1) (a2, c2) := by
      have hinner : ∀ b1 b2 : Fin q,
          (∑ a' : Fin q, ∑ b' : Fin q, ∑ c' : Fin q,
            (if b2 = b' then ((q : ℂ) • rho2 Ψ r t) (a1, c1) (a', c') else 0) *
            (if a' = a2 then ((q : ℂ) • rho2 Ψ s t) (b', c') (b1, c2) else 0)) =
          ∑ c' : Fin q, ((q : ℂ) • rho2 Ψ r t) (a1, c1) (a2, c') * ((q : ℂ) • rho2 Ψ s t) (b2, c') (b1, c2) := by
        intro b1 b2
        rw [Finset.sum_eq_single a2]
        · rw [Finset.sum_eq_single b2]
          · simp
          · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb']
          · intro hm; exact absurd (Finset.mem_univ b2) hm
        · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha']
        · intro hm; exact absurd (Finset.mem_univ a2) hm
      simp_rw [hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ c' : Fin q, ((q : ℂ) • rho2 Ψ r t) (a1, c1) (a2, c') *
          ∑ b1 : Fin q, ∑ b2 : Fin q, X b1 b2 * ((q : ℂ) • rho2 Ψ s t) (b2, c') (b1, c2)
      · rw [Finset.sum_comm]
        calc ∑ b1, ∑ b2, ∑ c', X b1 b2 * (((q : ℂ) • rho2 Ψ r t) (a1, c1) (a2, c') * ((q : ℂ) • rho2 Ψ s t) (b2, c') (b1, c2))
            = ∑ b1, ∑ c', ∑ b2, X b1 b2 * (((q : ℂ) • rho2 Ψ r t) (a1, c1) (a2, c') * ((q : ℂ) • rho2 Ψ s t) (b2, c') (b1, c2)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c', ∑ b1, ∑ b2, X b1 b2 * (((q : ℂ) • rho2 Ψ r t) (a1, c1) (a2, c') * ((q : ℂ) • rho2 Ψ s t) (b2, c') (b1, c2)) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun c' _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b2 _ => by ring
      · simp only [Matrix.mul_apply, embedRight, Matrix.of_apply, Fintype.sum_prod_type]
        symm
        rw [Finset.sum_eq_single a2]
        · refine Finset.sum_congr rfl fun c' _ => ?_
          simp only [↓reduceIte]
          congr 1
          simp only [transferOp, ptraceLeft, embedLeft, Matrix.of_apply, Matrix.mul_apply,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [Finset.sum_comm, Finset.sum_eq_single c']
          · simp
          · intro c'' _ hc''; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc'']
          · intro hm; exact absurd (Finset.mem_univ c') hm
        · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [ha']
        · intro hm; exact absurd (Finset.mem_univ a2) hm
    -- Simplify RHS of `hsum` to `(embedLeft (T_{s→r} X) * Pm_{r,t}) (a1,c1) (a2,c2)`:
    have hRHS : (∑ b1 : Fin q, ∑ b2 : Fin q, X b1 b2 *
        ∑ a' : Fin q, ∑ b' : Fin q, ∑ c' : Fin q,
          (if c1 = c' then ((q : ℂ) • rho2 Ψ r s) (a1, b2) (a', b') else 0) *
          (if b' = b1 then ((q : ℂ) • rho2 Ψ r t) (a', c') (a2, c2) else 0)) =
        (embedLeft (β := Fin q) (transferOp Ψ s r X) * ((q : ℂ) • rho2 Ψ r t)) (a1, c1) (a2, c2) := by
      have hinner : ∀ b1 b2 : Fin q,
          (∑ a' : Fin q, ∑ b' : Fin q, ∑ c' : Fin q,
            (if c1 = c' then ((q : ℂ) • rho2 Ψ r s) (a1, b2) (a', b') else 0) *
            (if b' = b1 then ((q : ℂ) • rho2 Ψ r t) (a', c') (a2, c2) else 0)) =
          ∑ a' : Fin q, ((q : ℂ) • rho2 Ψ r s) (a1, b2) (a', b1) * ((q : ℂ) • rho2 Ψ r t) (a', c1) (a2, c2) := by
        intro b1 b2
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b1]
        · rw [Finset.sum_eq_single c1]
          · simp
          · intro c' _ hc'; simp [Ne.symm hc']
          · intro hm; exact absurd (Finset.mem_univ c1) hm
        · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => by simp [hb']
        · intro hm; exact absurd (Finset.mem_univ b1) hm
      simp_rw [hinner, Finset.mul_sum]
      trans ∑ a' : Fin q,
          (∑ b1 : Fin q, ∑ b2 : Fin q, X b1 b2 * ((q : ℂ) • rho2 Ψ r s) (a1, b2) (a', b1)) *
          ((q : ℂ) • rho2 Ψ r t) (a', c1) (a2, c2)
      · calc ∑ b1, ∑ b2, ∑ a', X b1 b2 * (((q : ℂ) • rho2 Ψ r s) (a1, b2) (a', b1) * ((q : ℂ) • rho2 Ψ r t) (a', c1) (a2, c2))
            = ∑ b1, ∑ a', ∑ b2, X b1 b2 * (((q : ℂ) • rho2 Ψ r s) (a1, b2) (a', b1) * ((q : ℂ) • rho2 Ψ r t) (a', c1) (a2, c2)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a', ∑ b1, ∑ b2, X b1 b2 * (((q : ℂ) • rho2 Ψ r s) (a1, b2) (a', b1) * ((q : ℂ) • rho2 Ψ r t) (a', c1) (a2, c2)) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a' _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b1 _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b2 _ => by ring
      · simp only [Matrix.mul_apply, embedLeft, Matrix.of_apply, Fintype.sum_prod_type]
        symm
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single c1]
        · simp only [↓reduceIte]
          congr 1
          simp only [transferOp, ptraceLeft, embedLeft, Matrix.of_apply, Matrix.mul_apply,
            Fintype.sum_prod_type]
          rw [rho2_swap Ψ hrs]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [Finset.sum_comm, Finset.sum_eq_single a1]
          · simp
          · intro a'' _ ha''; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha'']
          · intro hm; exact absurd (Finset.mem_univ a1) hm
        · intro c' _ hc'; simp [Ne.symm hc']
        · intro hm; exact absurd (Finset.mem_univ c1) hm
    rw [← hLHS, ← hRHS]
    exact hsum
  -- Deduce commutation of `embedRight (T_{j → 2} X)` with `Pm_{r, 2}` and commutativity of `{T_{j → 2} X}`:
  have hcomm_emb : ∀ r s : Fin 4, r ≠ s → r ≠ 2 → s ≠ 2 →
      ∀ X : Matrix (Fin q) (Fin q) ℂ,
        ((q : ℂ) • rho2 Ψ r 2) * embedRight (transferOp Ψ s 2 X) =
          embedRight (transferOp Ψ s 2 X) * ((q : ℂ) • rho2 Ψ r 2) := by
    intro r s hrs hr2 hs2 X
    have hPm := hPm_prop r 2 hr2
    have hi1 := hintertwine r s 2 hrs hs2 hr2 X
    have hi2_raw := congrArg Matrix.conjTranspose (hintertwine r s 2 hrs hs2 hr2 Xᴴ)
    simp only [Matrix.conjTranspose_mul, hPm.1.eq, embedLeft_conjTranspose,
      transferOp_conjTranspose Ψ (hPm_prop s r hrs.symm).1,
      Matrix.conjTranspose_conjTranspose] at hi2_raw
    have hi2 : embedRight (transferOp Ψ s 2 X) * ((q : ℂ) • rho2 Ψ r 2) =
        ((q : ℂ) • rho2 Ψ r 2) * embedLeft (transferOp Ψ s r X) := by
      have hERh : (embedRight (α := Fin q) (transferOp Ψ s 2 Xᴴ))ᴴ =
          embedRight (α := Fin q) (transferOp Ψ s 2 X) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2
        · subst ha
          have hc := congrFun (congrFun (transferOp_conjTranspose Ψ (hPm_prop s 2 hs2).1 Xᴴ) b1) b2
          simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply] at hc
          simpa [embedRight, Matrix.conjTranspose_apply] using hc
        · simp [embedRight, Matrix.conjTranspose_apply, ha, Ne.symm ha]
      rw [hERh] at hi2_raw
      exact hi2_raw
    calc ((q : ℂ) • rho2 Ψ r 2) * embedRight (transferOp Ψ s 2 X)
        = (((q : ℂ) • rho2 Ψ r 2) * ((q : ℂ) • rho2 Ψ r 2)) * embedRight (transferOp Ψ s 2 X) := by
          rw [hPm.2.1]
      _ = ((q : ℂ) • rho2 Ψ r 2) * (embedLeft (transferOp Ψ s r X) * ((q : ℂ) • rho2 Ψ r 2)) := by
          rw [Matrix.mul_assoc, hi1]
      _ = (((q : ℂ) • rho2 Ψ r 2) * embedLeft (transferOp Ψ s r X)) * ((q : ℂ) • rho2 Ψ r 2) := by
          simp only [Matrix.mul_assoc]
      _ = embedRight (transferOp Ψ s 2 X) * (((q : ℂ) • rho2 Ψ r 2) * ((q : ℂ) • rho2 Ψ r 2)) := by
          rw [← hi2, Matrix.mul_assoc]
      _ = embedRight (transferOp Ψ s 2 X) * ((q : ℂ) • rho2 Ψ r 2) := by rw [hPm.2.1]
  -- Commutativity of `transferOp Ψ j 2 X` across ALL `j ≠ 2` and ALL `X, Y`:
  have hT_comm : ∀ j1 j2 : Fin 4, j1 ≠ 2 → j2 ≠ 2 →
      ∀ X Y : Matrix (Fin q) (Fin q) ℂ,
        transferOp Ψ j1 2 X * transferOp Ψ j2 2 Y = transferOp Ψ j2 2 Y * transferOp Ψ j1 2 X := by
    intro j1 j2 hj1 hj2 X Y
    -- Pick a 3rd register `r ∈ {0, 1, 3}` distinct from `j1` and `2`:
    have hex_r : ∃ r : Fin 4, r ≠ j1 ∧ r ≠ 2 := by
      fin_cases j1
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact absurd rfl hj1
      · exact ⟨0, by decide, by decide⟩
    rcases hex_r with ⟨r, hrj1, hr2⟩
    -- Notice: if `j2 = r`, we pick `r` distinct from `j1, j2, 2`! Actually `{0, 1, 3}` has 3 elements,
    -- so for ANY `j1, j2 ∈ {0, 1, 3}`, there is `r ∈ {0, 1, 3}` with `r ≠ j1` and `r ≠ j2`!
    have hex_r2 : ∃ r : Fin 4, r ≠ j1 ∧ r ≠ j2 ∧ r ≠ 2 := by
      fin_cases j1 <;> fin_cases j2 <;>
        first | exact absurd rfl hj1 | exact absurd rfl hj2 |
          exact ⟨0, by decide, by decide, by decide⟩ |
          exact ⟨1, by decide, by decide, by decide⟩ |
          exact ⟨3, by decide, by decide, by decide⟩
    rcases hex_r2 with ⟨r, hrj1, hrj2, hr2⟩
    have hPm := hPm_prop r 2 hr2
    let Pm := (q : ℂ) • rho2 Ψ r 2
    let A := transferOp Ψ j1 2 X
    let B := transferOp Ψ j2 2 Y
    have hA_int := hintertwine r j1 2 hrj1 hj1 hr2 X
    have hA_cm := hcomm_emb r j1 hrj1 hr2 hj1 X
    have hB_cm := hcomm_emb r j2 hrj2 hr2 hj2 Y
    have hAB : Pm * embedRight A * embedRight B = embedRight B * embedRight A * Pm := by
      calc Pm * embedRight A * embedRight B
          = embedLeft (transferOp Ψ j1 r X) * Pm * embedRight B := by rw [hA_int]
        _ = embedLeft (transferOp Ψ j1 r X) * (Pm * embedRight B) := by simp only [Matrix.mul_assoc]
        _ = embedLeft (transferOp Ψ j1 r X) * (embedRight B * Pm) := by rw [hB_cm]
        _ = (embedLeft (transferOp Ψ j1 r X) * embedRight B) * Pm := by simp only [Matrix.mul_assoc]
        _ = (embedRight B * embedLeft (transferOp Ψ j1 r X)) * Pm := by rw [embedLeft_mul_embedRight]
        _ = embedRight B * (embedLeft (transferOp Ψ j1 r X) * Pm) := by simp only [Matrix.mul_assoc]
        _ = embedRight B * (Pm * embedRight A) := by rw [← hA_int]
        _ = embedRight B * (embedRight A * Pm) := by rw [hA_cm]
        _ = embedRight B * embedRight A * Pm := by simp only [Matrix.mul_assoc]
    have htr := congrArg ptraceLeft hAB
    rw [ptraceLeft_mul_embedRight, ptraceLeft_mul_embedRight, hPm.2.2.2.1, Matrix.one_mul] at htr
    rw [Matrix.mul_assoc, ptraceLeft_embedRight_mul, ptraceLeft_embedRight_mul, hPm.2.2.2.1,
        Matrix.mul_one] at htr
    exact htr
  exact ⟨hPm_prop, hT_comm⟩

/-- Step B of Supplementary Lemma 10.5: simultaneously diagonalize `{transferOp Ψ j 2 X}` to
produce orthonormal bases `a_raw : Fin 4 → Fin q → Fin q → ℂ` intertwining the pair projectors. -/
private theorem ghz_transfer_pure_bases {q : ℕ} (_hq : 0 < q)
    (Ψ : (Fin 4 → Fin q) → ℂ) (hΨ : IsUnitVec Ψ)
    (hPm_prop : ∀ r s : Fin 4, r ≠ s →
      ((q : ℂ) • rho2 Ψ r s).IsHermitian ∧
      ((q : ℂ) • rho2 Ψ r s) * ((q : ℂ) • rho2 Ψ r s) = (q : ℂ) • rho2 Ψ r s ∧
      ptraceRight ((q : ℂ) • rho2 Ψ r s) = 1 ∧
      ptraceLeft ((q : ℂ) • rho2 Ψ r s) = 1 ∧
      ((q : ℂ) • rho2 Ψ r s).trace = (q : ℂ))
    (hT_comm : ∀ j1 j2 : Fin 4, j1 ≠ 2 → j2 ≠ 2 →
      ∀ X Y : Matrix (Fin q) (Fin q) ℂ,
        transferOp Ψ j1 2 X * transferOp Ψ j2 2 Y = transferOp Ψ j2 2 Y * transferOp Ψ j1 2 X) :
    ∃ a_raw : Fin 4 → Fin q → Fin q → ℂ,
      (∀ r : Fin 4, ∀ m n : Fin q,
        ∑ x : Fin q, star (a_raw r m x) * a_raw r n x = if m = n then 1 else 0) ∧
      (∀ j : Fin 4, j ≠ 2 → ∀ n : Fin q,
        transferOp Ψ 2 j (pureDensity (a_raw 2 n)) = pureDensity (a_raw j n) ∧
        (embedRight (pureDensity (a_raw 2 n)) - embedLeft (pureDensity (a_raw j n))) *
          ((q : ℂ) • rho2 Ψ j 2) = 0) := by
  let idxType := {j : Fin 4 // j ≠ 2} × (Fin q × Fin q) × Bool
  let genH : idxType → Matrix (Fin q) (Fin q) ℂ := fun ⟨⟨j, _⟩, ⟨c, d⟩, b⟩ =>
    if b then
      transferOp Ψ j 2 (matUnit c d + matUnit d c)
    else
      transferOp Ψ j 2 (Complex.I • (matUnit c d - matUnit d c))
  have hgenH_herm : ∀ idx : idxType, (genH idx).IsHermitian := by
    rintro ⟨⟨j, hj⟩, ⟨c, d⟩, b⟩
    have hPmH := (hPm_prop j 2 hj).1
    cases b
    · simp only [genH, Bool.false_eq_true, ↓reduceIte]
      rw [Matrix.IsHermitian, transferOp_conjTranspose Ψ hPmH]
      congr 1
      ext r s
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, matUnit,
        Matrix.of_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I, star_sub]
      by_cases hrc : r = c
      · subst hrc
        by_cases hsd : s = d
        · subst hsd; by_cases hcd : r = s <;> simp [hcd, Ne.symm]
        · by_cases hrd : r = d <;> by_cases hsc : s = r <;> simp [hsd, hrd, hsc]
      · by_cases hrd : r = d
        · subst hrd; by_cases hsc : s = c <;> simp [hrc, hsc, Ne.symm]
        · simp [hrc, hrd]
    · simp only [genH, ↓reduceIte]
      rw [Matrix.IsHermitian, transferOp_conjTranspose Ψ hPmH]
      congr 1
      ext r s
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, matUnit, Matrix.of_apply, star_add]
      by_cases hrc : r = c
      · subst hrc
        by_cases hsd : s = d
        · subst hsd; by_cases hcd : r = s <;> simp [hcd, Ne.symm]
        · by_cases hrd : r = d <;> by_cases hsc : s = r <;> simp [hsd, hrd, hsc]
      · by_cases hrd : r = d
        · subst hrd; by_cases hsc : s = c <;> simp [hrc, hsc, Ne.symm]
        · simp [hrc, hrd]
  have hgenH_comm : ∀ i1 i2 : idxType, genH i1 * genH i2 = genH i2 * genH i1 := by
    rintro ⟨⟨j1, hj1⟩, ⟨c1, d1⟩, b1⟩ ⟨⟨j2, hj2⟩, ⟨c2, d2⟩, b2⟩
    cases b1 <;> cases b2 <;> simp only [genH, Bool.false_eq_true, ↓reduceIte] <;>
      exact hT_comm j1 j2 hj1 hj2 _ _
  rcases simul_diag_commuting_hermitian genH hgenH_herm hgenH_comm with ⟨U2, hU2⟩
  let U2m : Matrix (Fin q) (Fin q) ℂ := U2
  have hU2_L : U2mᴴ * U2m = 1 := Matrix.mem_unitaryGroup_iff'.mp U2.2
  have hU2_R : U2m * U2mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U2.2
  -- Every `transferOp Ψ j 2 X` (`j ≠ 2`) is diagonal in the `U2` basis:
  have hT_diag : ∀ j : Fin 4, j ≠ 2 → ∀ X : Matrix (Fin q) (Fin q) ℂ,
      ∀ r s : Fin q, r ≠ s → (U2mᴴ * transferOp Ψ j 2 X * U2m) r s = 0 := by
    intro j hj X r s hrs
    -- Expand `X = ∑ c d, X c d • matUnit c d`, and `matUnit c d` is a `ℂ`-combination of the two generators:
    have hE_diag : ∀ c d : Fin q, (U2mᴴ * transferOp Ψ j 2 (matUnit c d) * U2m) r s = 0 := by
      intro c d
      have hdecomp : matUnit c d =
          ((2 : ℂ)⁻¹) • (matUnit c d + matUnit d c) +
          (-Complex.I * (2 : ℂ)⁻¹) • (Complex.I • (matUnit c d - matUnit d c)) := by
        ext x y
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have hI2 : (-Complex.I * (2 : ℂ)⁻¹) * Complex.I = (2 : ℂ)⁻¹ := by
          calc (-Complex.I * (2 : ℂ)⁻¹) * Complex.I
              = -(Complex.I * Complex.I) * (2 : ℂ)⁻¹ := by ring
            _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; ring
        calc matUnit c d x y
            = (2 : ℂ)⁻¹ * (matUnit c d x y + matUnit d c x y) +
              (2 : ℂ)⁻¹ * (matUnit c d x y - matUnit d c x y) := by ring
          _ = (2 : ℂ)⁻¹ * (matUnit c d x y + matUnit d c x y) +
              (-Complex.I * (2 : ℂ)⁻¹) * (Complex.I * (matUnit c d x y - matUnit d c x y)) := by
              rw [← mul_assoc, hI2]
      have hlin : transferOp Ψ j 2 (matUnit c d) =
          ((2 : ℂ)⁻¹) • genH ⟨⟨j, hj⟩, ⟨c, d⟩, true⟩ +
          (-Complex.I * (2 : ℂ)⁻¹) • genH ⟨⟨j, hj⟩, ⟨c, d⟩, false⟩ := by
        ext x y
        rw [hdecomp]
        simp only [genH, Bool.false_eq_true, ↓reduceIte, transferOp, ptraceLeft, embedLeft,
          Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul,
          Fintype.sum_prod_type]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b' _ => by
          by_cases hb : x = b' <;> simp [hb]; ring
      rcases hU2 ⟨⟨j, hj⟩, ⟨c, d⟩, true⟩ with ⟨d1, hd1⟩
      rcases hU2 ⟨⟨j, hj⟩, ⟨c, d⟩, false⟩ with ⟨d2, hd2⟩
      have hconj : ∀ (M : Matrix (Fin q) (Fin q) ℂ) (df : Fin q → ℝ),
          M = U2m * Matrix.diagonal (fun k => (df k : ℂ)) * U2mᴴ →
          (U2mᴴ * M * U2m) r s = 0 := by
        intro M df hM
        rw [hM]
        have h1 : U2mᴴ * (U2m * Matrix.diagonal (fun k => (df k : ℂ)) * U2mᴴ) * U2m =
            Matrix.diagonal (fun k => (df k : ℂ)) := by
          calc _ = (U2mᴴ * U2m) * Matrix.diagonal (fun k => (df k : ℂ)) * (U2mᴴ * U2m) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU2_L, Matrix.one_mul, Matrix.mul_one]
        rw [h1, Matrix.diagonal_apply_ne _ hrs]
      rw [hlin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hconj _ d1 hd1, hconj _ d2 hd2]
      ring
    have hX_exp : transferOp Ψ j 2 X = ∑ c : Fin q, ∑ d : Fin q, X c d • transferOp Ψ j 2 (matUnit c d) := by
      ext x y
      simp only [transferOp, ptraceLeft, embedLeft, Matrix.of_apply, Matrix.mul_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        symm
        rw [Finset.mul_sum, Finset.sum_eq_single c]
        · rw [Finset.mul_sum, Finset.sum_eq_single d]
          · rw [Finset.mul_sum, Finset.sum_eq_single x]
            · simp [matUnit]
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro hm; exact absurd (Finset.mem_univ x) hm
          · intro d' _ hd'; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun b' _ => by
              by_cases hb : x = b' <;> simp [matUnit, hb, hd']
          · intro hm; exact absurd (Finset.mem_univ d) hm
        · intro c' _ hc'; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun d' _ => by
            rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun b' _ => by
              by_cases hb : x = b' <;> simp [matUnit, hb, hc']
        · intro hm; exact absurd (Finset.mem_univ c) hm
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro hm; exact absurd (Finset.mem_univ x) hm
    rw [hX_exp]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by rw [hE_diag c d, mul_zero]
  -- Define `a2 n x := U2m x n` (orthonormal basis on party 2) and `P2 n := pureDensity (a2 n) = U2m * E_{n,n} * U2mᴴ`:
  let a2 : Fin q → Fin q → ℂ := fun n x => U2m x n
  have ha2_on : ∀ m n : Fin q, ∑ x : Fin q, star (a2 m x) * a2 n x = if m = n then 1 else 0 := by
    intro m n
    have h := congrFun (congrFun hU2_L m) n
    simpa [a2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  -- For EVERY `j ≠ 2`, compute `∑ r s, hsNormSq (T_{2 → j} (U2m * E_{r, s} * U2mᴴ)) = q` and
  -- show off-diagonal `(r ≠ s)` terms vanish, forcing `hsNormSq (T_{2 → j} (P2 n)) = 1`!
  have hQ_pure : ∀ j : Fin 4, j ≠ 2 →
      ∃ aj : Fin q → Fin q → ℂ,
        (∀ m n : Fin q, ∑ x : Fin q, star (aj m x) * aj n x = if m = n then 1 else 0) ∧
        (∀ n : Fin q,
          transferOp Ψ 2 j (pureDensity (a2 n)) = pureDensity (aj n) ∧
          (embedRight (pureDensity (a2 n)) - embedLeft (pureDensity (aj n))) * ((q : ℂ) • rho2 Ψ j 2) = 0) := by
    intro j hj
    have hPm := hPm_prop j 2 hj
    let Pm := (q : ℂ) • rho2 Ψ j 2
    let B : Fin q → Fin q → Matrix (Fin q) (Fin q) ℂ := fun r s => U2m * matUnit r s * U2mᴴ
    -- Adjoint identity: `hsInner Y (T_{j → 2} (T_{2 → j} Y)) = hsNormSq (T_{2 → j} Y)`:
    have hadj : ∀ Y : Matrix (Fin q) (Fin q) ℂ,
        hsInner Y (transferOp Ψ j 2 (transferOp Ψ 2 j Y)) = hsNormSq (transferOp Ψ 2 j Y) := by
      intro Y
      -- Directly check `Tr(Yᴴ * T_{j → 2} Z) = Tr((T_{2 → j} Y)ᴴ * Z)` for any `Z`:
      have htr_adj : ∀ Z : Matrix (Fin q) (Fin q) ℂ,
          (Yᴴ * transferOp Ψ j 2 Z).trace = ((transferOp Ψ 2 j Y)ᴴ * Z).trace := by
        intro Z
        have hPm2j_H : ((q : ℂ) • rho2 Ψ 2 j).IsHermitian := (hPm_prop 2 j hj.symm).1
        rw [transferOp_conjTranspose Ψ hPm2j_H Y]
        simp only [transferOp, ptraceLeft, embedLeft, Matrix.trace, Matrix.diag_apply,
          Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
        have hLHS_s : (∑ b1 : Fin q, ∑ b2 : Fin q, star (Y b2 b1) *
            ∑ a1 : Fin q, ∑ a2 : Fin q, ∑ b' : Fin q,
              (if b2 = b' then Z a1 a2 else 0) * Pm (a2, b') (a1, b1)) =
            ∑ a1 : Fin q, ∑ a2 : Fin q, ∑ b1 : Fin q, ∑ b2 : Fin q,
              star (Y b2 b1) * Z a1 a2 * Pm (a2, b2) (a1, b1) := by
          trans ∑ b1, ∑ b2, ∑ a1, ∑ a2, star (Y b2 b1) * Z a1 a2 * Pm (a2, b2) (a1, b1)
          · refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 _ => ?_
            rw [Finset.sum_eq_single b2]
            · simp [mul_assoc]
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro hm; exact absurd (Finset.mem_univ b2) hm
          · calc ∑ b1, ∑ b2, ∑ a1, ∑ a2, star (Y b2 b1) * Z a1 a2 * Pm (a2, b2) (a1, b1)
                = ∑ b1, ∑ a1, ∑ b2, ∑ a2, star (Y b2 b1) * Z a1 a2 * Pm (a2, b2) (a1, b1) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a1, ∑ b1, ∑ b2, ∑ a2, star (Y b2 b1) * Z a1 a2 * Pm (a2, b2) (a1, b1) :=
                  Finset.sum_comm
              _ = ∑ a1, ∑ b1, ∑ a2, ∑ b2, star (Y b2 b1) * Z a1 a2 * Pm (a2, b2) (a1, b1) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a1, ∑ a2, ∑ b1, ∑ b2, star (Y b2 b1) * Z a1 a2 * Pm (a2, b2) (a1, b1) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        have hRHS_s : (∑ a2 : Fin q, ∑ a1 : Fin q,
            (∑ b1 : Fin q, ∑ b2 : Fin q, ∑ a' : Fin q,
              (if a2 = a' then star (Y b2 b1) else 0) * ((q : ℂ) • rho2 Ψ 2 j) (b2, a') (b1, a1)) *
            Z a1 a2) =
            ∑ a1 : Fin q, ∑ a2 : Fin q, ∑ b1 : Fin q, ∑ b2 : Fin q,
              star (Y b2 b1) * Z a1 a2 * Pm (a2, b2) (a1, b1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.sum_eq_single a2]
          · simp only [↓reduceIte, rho2_swap Ψ hj, Pm, Matrix.smul_apply, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, smul_eq_mul]
            ring
          · intro a' _ ha'; simp [Ne.symm ha']
          · intro hm; exact absurd (Finset.mem_univ a2) hm
        rw [hLHS_s, hRHS_s]
      unfold hsNormSq hsInner
      rw [htr_adj]
    -- For `r ≠ s`, `hsNormSq (T_{2 → j} (B r s)) = 0`:
    have hoff_zero : ∀ r s : Fin q, r ≠ s → hsNormSq (transferOp Ψ 2 j (B r s)) = 0 := by
      intro r s hrs
      rw [← hadj (B r s)]
      unfold hsInner
      have htr0 : ((B r s)ᴴ * transferOp Ψ j 2 (transferOp Ψ 2 j (B r s))).trace = 0 := by
        let M := transferOp Ψ j 2 (transferOp Ψ 2 j (B r s))
        have h1 : ((B r s)ᴴ * M).trace = ((matUnit r s)ᴴ * (U2mᴴ * M * U2m)).trace := by
          have hBc : (B r s)ᴴ = U2m * (matUnit r s)ᴴ * U2mᴴ := by
            dsimp only [B]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [hBc]
          calc (U2m * (matUnit r s)ᴴ * U2mᴴ * M).trace
              = (U2m * ((matUnit r s)ᴴ * (U2mᴴ * M))).trace := by simp only [Matrix.mul_assoc]
            _ = ((matUnit r s)ᴴ * (U2mᴴ * M * U2m)).trace := by
                rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        rw [h1]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          matUnit, Matrix.of_apply]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single r]
          · simp only [and_self, ↓reduceIte, star_one, one_mul]
            exact hT_diag j hj _ r s hrs
          · intro k _ hkr; simp [hkr]
          · intro hm; exact absurd (Finset.mem_univ r) hm
        · intro k _ hks; refine Finset.sum_eq_zero fun _ _ => by simp [hks]
        · intro hm; exact absurd (Finset.mem_univ s) hm
      rw [htr0, Complex.zero_re]
    -- Total Hilbert-Schmidt sum `∑ r s, hsNormSq (T_{2 → j} (B r s)) = q`:
    have hsum_q : ∑ r : Fin q, ∑ s : Fin q, hsNormSq (transferOp Ψ 2 j (B r s)) = (q : ℝ) := by
      -- First express `transferOp Ψ 2 j (B r s) a1 a2` in terms of `Pm` rotated by `U2`:
      have hentry : ∀ r s a1 a2 : Fin q,
          transferOp Ψ 2 j (B r s) a1 a2 =
          ∑ b1 : Fin q, ∑ b2 : Fin q, U2m b1 r * star (U2m b2 s) * Pm (a1, b2) (a2, b1) := by
        intro r s a1 a2
        simp only [transferOp, ptraceLeft, embedLeft, Matrix.of_apply, Matrix.mul_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.sum_comm, Finset.sum_eq_single a1]
        · refine Finset.sum_congr rfl fun b2 _ => ?_
          simp only [↓reduceIte, rho2_swap Ψ hj, Pm, Matrix.smul_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, smul_eq_mul]
          have hBval : B r s b1 b2 = U2m b1 r * star (U2m b2 s) := by
            simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, matUnit, Matrix.of_apply]
            rw [Finset.sum_eq_single s]
            · rw [Finset.sum_eq_single r]
              · simp
              · intro k _ hk; simp [hk]
              · intro hm; exact absurd (Finset.mem_univ r) hm
            · intro k _ hk
              have h0 : (∑ j : Fin q, U2m b1 j * if j = r ∧ k = s then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun j _ => by simp [hk]
              rw [h0, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ s) hm
          rw [hBval]
        · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
        · intro hm; exact absurd (Finset.mem_univ a1) hm
      -- Using unitarity of `U2`, `∑ r s, hsNormSq (T_{2 → j} (B r s)) = hsNormSq Pm = q`:
      have htotC : (∑ r : Fin q, ∑ s : Fin q, ((hsNormSq (transferOp Ψ 2 j (B r s)) : ℝ) : ℂ)) =
          (Pmᴴ * Pm).trace := by
        have hstep : ∀ a1 a2 : Fin q,
            (∑ r : Fin q, ∑ s : Fin q,
              star (transferOp Ψ 2 j (B r s) a1 a2) * transferOp Ψ 2 j (B r s) a1 a2) =
            ∑ b1 : Fin q, ∑ b2 : Fin q, star (Pm (a1, b2) (a2, b1)) * Pm (a1, b2) (a2, b1) := by
          intro a1 a2
          let M_a : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun b2 b1 => Pm (a1, b2) (a2, b1)
          have hT_eq : ∀ r s : Fin q, transferOp Ψ 2 j (B r s) a1 a2 = (U2mᴴ * M_a * U2m) s r := by
            intro r s
            rw [hentry r s a1 a2]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M_a, Matrix.of_apply]
            refine Finset.sum_congr rfl fun b1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b2 _ => by ring
          simp_rw [hT_eq]
          have htr1 : (∑ r : Fin q, ∑ s : Fin q,
              star ((U2mᴴ * M_a * U2m) s r) * (U2mᴴ * M_a * U2m) s r) =
              ((U2mᴴ * M_a * U2m)ᴴ * (U2mᴴ * M_a * U2m)).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [htr1]
          have htr2 : ((U2mᴴ * M_a * U2m)ᴴ * (U2mᴴ * M_a * U2m)).trace = (M_aᴴ * M_a).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            calc (U2mᴴ * (M_aᴴ * U2m) * (U2mᴴ * M_a * U2m)).trace
                = (U2mᴴ * (M_aᴴ * (U2m * U2mᴴ) * M_a * U2m)).trace := by simp only [Matrix.mul_assoc]
              _ = (M_aᴴ * (M_a * (U2m * U2mᴴ))).trace := by
                  conv_lhs => rw [hU2_R, Matrix.mul_one, Matrix.trace_mul_comm]
                  simp only [Matrix.mul_assoc]
              _ = (M_aᴴ * M_a).trace := by rw [hU2_R, Matrix.mul_one]
          rw [htr2]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            M_a, Matrix.of_apply]
        have hhsC : ∀ M : Matrix (Fin q) (Fin q) ℂ,
            ((hsNormSq M : ℝ) : ℂ) = ∑ a1 : Fin q, ∑ a2 : Fin q, star (M a1 a2) * M a1 a2 := by
          intro M
          rw [hsNormSq_eq_sum]
          push_cast
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
        simp_rw [hhsC]
        calc ∑ r, ∑ s, ∑ a1, ∑ a2, star (transferOp Ψ 2 j (B r s) a1 a2) * transferOp Ψ 2 j (B r s) a1 a2
            = ∑ r, ∑ a1, ∑ s, ∑ a2, star (transferOp Ψ 2 j (B r s) a1 a2) * transferOp Ψ 2 j (B r s) a1 a2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a1, ∑ r, ∑ s, ∑ a2, star (transferOp Ψ 2 j (B r s) a1 a2) * transferOp Ψ 2 j (B r s) a1 a2 :=
              Finset.sum_comm
          _ = ∑ a1, ∑ r, ∑ a2, ∑ s, star (transferOp Ψ 2 j (B r s) a1 a2) * transferOp Ψ 2 j (B r s) a1 a2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a1, ∑ a2, ∑ r, ∑ s, star (transferOp Ψ 2 j (B r s) a1 a2) * transferOp Ψ 2 j (B r s) a1 a2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a1, ∑ a2, ∑ b1, ∑ b2, star (Pm (a1, b2) (a2, b1)) * Pm (a1, b2) (a2, b1) :=
              Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => hstep a1 a2
          _ = (Pmᴴ * Pm).trace := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Fintype.sum_prod_type]
              calc ∑ a1, ∑ a2, ∑ b1, ∑ b2, star (Pm (a1, b2) (a2, b1)) * Pm (a1, b2) (a2, b1)
                  = ∑ a2, ∑ a1, ∑ b1, ∑ b2, star (Pm (a1, b2) (a2, b1)) * Pm (a1, b2) (a2, b1) :=
                    Finset.sum_comm
                _ = ∑ a2, ∑ b1, ∑ a1, ∑ b2, star (Pm (a1, b2) (a2, b1)) * Pm (a1, b2) (a2, b1) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hPm.1.eq, hPm.2.1, hPm.2.2.2.2] at htotC
      have hre := congrArg Complex.re htotC
      simpa using hre
    -- Diagonal terms `B r r = pureDensity (a2 r)` have `hsNormSq (B r r) = 1` and sum to `q`:
    have hB_diag_eq : ∀ r : Fin q, B r r = pureDensity (a2 r) := by
      intro r
      ext x y
      simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, matUnit, Matrix.of_apply,
        pureDensity, a2]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      · intro k _ hk
        have h0 : (∑ j : Fin q, U2m x j * if j = r ∧ k = r then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hk]
        rw [h0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    have hsum_diag : ∑ r : Fin q, hsNormSq (transferOp Ψ 2 j (pureDensity (a2 r))) = (q : ℝ) := by
      rw [← hsum_q]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · rw [hB_diag_eq r]
      · intro s _ hsr; exact hoff_zero r s hsr.symm
      · intro hm; exact absurd (Finset.mem_univ r) hm
    have hle1 : ∀ r : Fin q, hsNormSq (transferOp Ψ 2 j (pureDensity (a2 r))) ≤ 1 := by
      intro r
      have hpy := transferOp_pythagoras Ψ hj hPm.1 hPm.2.1 hPm.2.2.1 hPm.2.2.2.1 (pureDensity (a2 r))
      dsimp only at hpy
      have hhs_a2 : hsNormSq (pureDensity (a2 r)) = 1 := by
        unfold hsNormSq hsInner
        have h1 : ((pureDensity (a2 r))ᴴ * pureDensity (a2 r)).trace = 1 := by
          have hu := ha2_on r r
          simp only [↓reduceIte] at hu
          calc ((pureDensity (a2 r))ᴴ * pureDensity (a2 r)).trace
              = (pureDensity (a2 r) * pureDensity (a2 r)).trace := by rw [(pureDensity_isHermitian _).eq]
            _ = (∑ x, star (a2 r x) * a2 r x) * (∑ y, star (a2 r y) * a2 r y) := by
                simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureDensity,
                  Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
            _ = 1 := by rw [hu, mul_one]
        rw [h1, Complex.one_re]
      linarith [hsNormSq_nonneg ((embedRight (pureDensity (a2 r)) -
        embedLeft (transferOp Ψ 2 j (pureDensity (a2 r)))) * Pm)]
    have heq1 : ∀ r : Fin q, hsNormSq (transferOp Ψ 2 j (pureDensity (a2 r))) = 1 := by
      intro r
      have hdiff0 : ∑ k : Fin q, (1 - hsNormSq (transferOp Ψ 2 j (pureDensity (a2 k)))) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            Fintype.card_fin, hsum_diag, sub_self]
      have hri := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.mpr (hle1 k)).mp
        hdiff0 r (Finset.mem_univ r)
      linarith
    -- Every `Q r := transferOp Ψ 2 j (pureDensity (a2 r))` is a pure density matrix:
    have hQ_dm : ∀ r : Fin q, IsDensityMatrix (transferOp Ψ 2 j (pureDensity (a2 r))) := by
      intro r
      refine ⟨?_, ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · rw [Matrix.IsHermitian, transferOp_conjTranspose Ψ (hPm_prop 2 j hj.symm).1,
              (pureDensity_isHermitian _).eq]
        · have hPm_psd : Pm.PosSemidef := by
            have hre := rho2_eq_reindex_marginal Ψ hj
            dsimp only at hre
            have hm := (marginal_isDensityMatrix (pureDensity_isDensityMatrix hΨ) ({j, 2} : Finset (Fin 4))).1
            have hrho_psd : (rho2 Ψ j 2).PosSemidef := by rw [hre]; exact posSemidef_reindex _ hm
            rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hrho_psd ⊢
            refine ⟨hPm.1, fun w => ?_⟩
            dsimp only [Pm]
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
            have hnn := hrho_psd.2 w
            rw [Complex.nonneg_iff] at hnn ⊢
            refine ⟨?_, ?_⟩
            · simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
              exact mul_nonneg (Nat.cast_nonneg q) hnn.1
            · simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, ← hnn.2, mul_zero]
          let w : Fin q × Fin q → ℂ := fun p => v p.1 * a2 r p.2
          have hq_eq : star v ⬝ᵥ (transferOp Ψ 2 j (pureDensity (a2 r)) *ᵥ v) =
              star w ⬝ᵥ (Pm *ᵥ w) := by
            simp only [dotProduct, Matrix.mulVec, transferOp, ptraceLeft, embedLeft, pureDensity,
              Matrix.of_apply, Matrix.mul_apply, Pi.star_apply, Fintype.sum_prod_type]
            have h1 : ∀ a1 a2' : Fin q,
                (∑ b1 : Fin q, ∑ b2 : Fin q, ∑ a' : Fin q,
                  (if a1 = a' then a2 r b1 * star (a2 r b2) else 0) * ((q : ℂ) • rho2 Ψ 2 j) (b2, a') (b1, a2')) =
                ∑ b1 : Fin q, ∑ b2 : Fin q, a2 r b1 * star (a2 r b2) * Pm (a1, b2) (a2', b1) := by
              intro a1 a2'
              refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
              rw [Finset.sum_eq_single a1]
              · simp [rho2_swap Ψ hj, Pm]
              · intro a' _ ha'; simp [Ne.symm ha']
              · intro hm; exact absurd (Finset.mem_univ a1) hm
            simp_rw [h1]
            simp only [Finset.sum_mul, Finset.mul_sum, w, star_mul']
            calc ∑ a1, ∑ a2', ∑ b1, ∑ b2, star (v a1) * (a2 r b1 * star (a2 r b2) * Pm (a1, b2) (a2', b1) * v a2')
                = ∑ a1, ∑ b1, ∑ a2', ∑ b2, star (v a1) * (a2 r b1 * star (a2 r b2) * Pm (a1, b2) (a2', b1) * v a2') :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a1, ∑ b1, ∑ b2, ∑ a2', star (v a1) * (a2 r b1 * star (a2 r b2) * Pm (a1, b2) (a2', b1) * v a2') :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a1, ∑ b2, ∑ b1, ∑ a2', star (v a1) * (a2 r b1 * star (a2 r b2) * Pm (a1, b2) (a2', b1) * v a2') :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a1, ∑ b2, ∑ a2', ∑ b1, star (v a1) * star (a2 r b2) * (Pm (a1, b2) (a2', b1) * (v a2' * a2 r b1)) :=
                  Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b2 _ => by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun a2' _ => Finset.sum_congr rfl fun b1 _ => by ring
          rw [hq_eq]
          exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPm_psd).2 w
      · have htr_Q : (transferOp Ψ 2 j (pureDensity (a2 r))).trace = (pureDensity (a2 r)).trace := by
          simp only [transferOp, ptraceLeft, embedLeft, Matrix.trace, Matrix.diag_apply,
            Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
          calc ∑ a1, ∑ b1, ∑ b2, ∑ a', (if a1 = a' then pureDensity (a2 r) b1 b2 else 0) * ((q : ℂ) • rho2 Ψ 2 j) (b2, a') (b1, a1)
              = ∑ a1, ∑ b1, ∑ b2, pureDensity (a2 r) b1 b2 * Pm (a1, b2) (a1, b1) :=
                Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
                  Finset.sum_congr rfl fun b2 _ => by
                    rw [Finset.sum_eq_single a1]
                    · simp [rho2_swap Ψ hj, Pm]
                    · intro a' _ ha'; simp [Ne.symm ha']
                    · intro hm; exact absurd (Finset.mem_univ a1) hm
            _ = ∑ b1, ∑ b2, pureDensity (a2 r) b1 b2 * ∑ a1, Pm (a1, b2) (a1, b1) := by
                rw [Finset.sum_comm]
                calc ∑ b1, ∑ a1, ∑ b2, pureDensity (a2 r) b1 b2 * Pm (a1, b2) (a1, b1)
                    = ∑ b1, ∑ b2, ∑ a1, pureDensity (a2 r) b1 b2 * Pm (a1, b2) (a1, b1) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
                      (Finset.mul_sum _ _ _).symm
            _ = ∑ b1, pureDensity (a2 r) b1 b1 := by
                refine Finset.sum_congr rfl fun b1 _ => ?_
                have hpl : ∀ b2 : Fin q, ∑ a1, Pm (a1, b2) (a1, b1) = if b2 = b1 then 1 else 0 := by
                  intro b2
                  have h := congrFun (congrFun hPm.2.2.2.1 b2) b1
                  dsimp only [Pm]
                  simpa [ptraceLeft, Matrix.one_apply] using h
                simp_rw [hpl]
                rw [Finset.sum_eq_single b1]
                · simp
                · intro b2 _ hb2; simp [hb2]
                · intro hm; exact absurd (Finset.mem_univ b1) hm
        rw [htr_Q, pureDensity_trace]
        simpa using ha2_on r r
    have hex_aj : ∀ r : Fin q, ∃ v : Fin q → ℂ, IsUnitVec v ∧
        transferOp Ψ 2 j (pureDensity (a2 r)) = pureDensity v := fun r =>
      pure_of_isDensityMatrix_hsNormSq_one (hQ_dm r) (heq1 r)
    choose aj haj_unit haj_eq using hex_aj
    -- Check `∑ r, pureDensity (aj r) = 1`, forcing `{aj r}` to be an orthonormal basis!
    have hsum_P2 : ∑ r : Fin q, pureDensity (a2 r) = 1 := by
      ext x y
      simp only [Matrix.sum_apply, pureDensity, Matrix.of_apply, a2]
      have h := congrFun (congrFun hU2_R x) y
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hsum_aj : ∑ r : Fin q, pureDensity (aj r) = 1 := by
      have hlin : ∑ r : Fin q, transferOp Ψ 2 j (pureDensity (a2 r)) = transferOp Ψ 2 j 1 := by
        rw [← hsum_P2]
        ext a1 a2'
        simp only [Matrix.sum_apply, transferOp, ptraceLeft, embedLeft, Matrix.of_apply,
          Matrix.mul_apply, Fintype.sum_prod_type]
        calc ∑ r, ∑ b1, ∑ b2, ∑ a', (if a1 = a' then pureDensity (a2 r) b1 b2 else 0) * ((q : ℂ) • rho2 Ψ 2 j) (b2, a') (b1, a2')
            = ∑ b1, ∑ r, ∑ b2, ∑ a', (if a1 = a' then pureDensity (a2 r) b1 b2 else 0) * ((q : ℂ) • rho2 Ψ 2 j) (b2, a') (b1, a2') :=
              Finset.sum_comm
          _ = ∑ b1, ∑ b2, ∑ r, ∑ a', (if a1 = a' then pureDensity (a2 r) b1 b2 else 0) * ((q : ℂ) • rho2 Ψ 2 j) (b2, a') (b1, a2') :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b1, ∑ b2, ∑ a', ∑ r, (if a1 = a' then pureDensity (a2 r) b1 b2 else 0) * ((q : ℂ) • rho2 Ψ 2 j) (b2, a') (b1, a2') :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
              Finset.sum_congr rfl fun a' _ => by
                by_cases ha : a1 = a' <;> simp [ha, Finset.sum_mul]
      have hT1 : transferOp Ψ 2 j 1 = 1 := by
        have h1 : transferOp Ψ 2 j 1 = ptraceLeft ((q : ℂ) • rho2 Ψ 2 j) := by
          unfold transferOp
          have he1 : embedLeft (β := Fin q) (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
            ext ⟨b1, a1⟩ ⟨b2, a2⟩; by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;>
              simp [embedLeft, Matrix.one_apply, h1, h2]
          rw [he1, Matrix.one_mul]
        rw [h1, (hPm_prop 2 j hj.symm).2.2.2.1]
      simp_rw [← haj_eq]
      exact hlin.trans hT1
    have haj_on : ∀ m n : Fin q, ∑ x : Fin q, star (aj m x) * aj n x = if m = n then 1 else 0 := by
      intro m n
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte]; exact haj_unit m
      · simp only [hmn, ↓reduceIte]
        have hquad : star (aj n) ⬝ᵥ ((∑ r : Fin q, pureDensity (aj r)) *ᵥ aj n) =
            ∑ r : Fin q, (Complex.normSq (∑ x : Fin q, star (aj r x) * aj n x) : ℂ) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          have h1 : star (aj n) ⬝ᵥ (pureDensity (aj r) *ᵥ aj n) =
              star (∑ x, star (aj r x) * aj n x) * (∑ y, star (aj r y) * aj n y) := by
            conv_rhs => rw [star_sum, Finset.sum_mul]
            simp only [dotProduct, Matrix.mulVec, pureDensity, Matrix.of_apply, Pi.star_apply,
              star_mul', star_star, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
          rw [h1, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj]
        rw [hsum_aj, Matrix.one_mulVec] at hquad
        have hlhs : star (aj n) ⬝ᵥ aj n = 1 := haj_unit n
        rw [hlhs] at hquad
        have hre := congrArg Complex.re hquad
        simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at hre
        have hmn_n : Complex.normSq (∑ x : Fin q, star (aj n x) * aj n x) = 1 := by
          rw [haj_unit n, Complex.normSq_one]
        have hrest : ∑ r ∈ Finset.univ.erase n,
            Complex.normSq (∑ x : Fin q, star (aj r x) * aj n x) = 0 := by
          have hs := Finset.add_sum_erase Finset.univ
            (fun r => Complex.normSq (∑ x : Fin q, star (aj r x) * aj n x)) (Finset.mem_univ n)
          linarith
        have hm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Complex.normSq_nonneg _).mp
          hrest m (Finset.mem_erase.mpr ⟨hmn, Finset.mem_univ m⟩)
        exact Complex.normSq_eq_zero.mp hm_zero
    refine ⟨aj, haj_on, fun n => ⟨haj_eq n, ?_⟩⟩
    have hpy := transferOp_pythagoras Ψ hj hPm.1 hPm.2.1 hPm.2.2.1 hPm.2.2.2.1 (pureDensity (a2 n))
    dsimp only at hpy
    rw [haj_eq n] at hpy
    have hhs_a2 : hsNormSq (pureDensity (a2 n)) = 1 := by
      unfold hsNormSq hsInner
      have hu := ha2_on n n; simp only [↓reduceIte] at hu
      have h1 : ((pureDensity (a2 n))ᴴ * pureDensity (a2 n)).trace = 1 := by
        rw [(pureDensity_isHermitian _).eq]
        calc (pureDensity (a2 n) * pureDensity (a2 n)).trace
            = (∑ x, star (a2 n x) * a2 n x) * (∑ y, star (a2 n y) * a2 n y) := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureDensity,
                Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
          _ = 1 := by rw [hu, mul_one]
      rw [h1, Complex.one_re]
    have hhs_aj : hsNormSq (pureDensity (aj n)) = 1 := by
      rw [← haj_eq n]; exact heq1 n
    have h0 : hsNormSq ((embedRight (pureDensity (a2 n)) - embedLeft (pureDensity (aj n))) * Pm) = 0 := by
      linarith
    exact (hsNormSq_eq_zero_iff _).mp h0
  rcases hQ_pure 0 (by decide) with ⟨a0, ha0_on, ha0_eq⟩
  rcases hQ_pure 1 (by decide) with ⟨a1, ha1_on, ha1_eq⟩
  rcases hQ_pure 3 (by decide) with ⟨a3_raw, ha3_raw_on, ha3_raw_eq⟩
  let a_raw : Fin 4 → Fin q → Fin q → ℂ := fun r =>
    match r with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3_raw
  have ha_raw_on : ∀ r : Fin 4, ∀ m n : Fin q,
      ∑ x : Fin q, star (a_raw r m x) * a_raw r n x = if m = n then 1 else 0 := by
    intro r; fin_cases r
    · exact ha0_on
    · exact ha1_on
    · exact ha2_on
    · exact ha3_raw_on
  refine ⟨a_raw, ha_raw_on, fun j hj n => ?_⟩
  fin_cases j
  · exact ha0_eq n
  · exact ha1_eq n
  · exact absurd rfl hj
  · exact ha3_raw_eq n

/-- Step C of Supplementary Lemma 10.5: expand `Ψ` in the product basis `a_raw`, prove off-diagonal
coefficients vanish and diagonal coefficients have norm `q^{-1/2}`, and absorb phases into party `3`. -/
private theorem ghz_state_expansion {q : ℕ} (hq : 0 < q)
    (Ψ : (Fin 4 → Fin q) → ℂ)
    (a_raw : Fin 4 → Fin q → Fin q → ℂ)
    (ha_raw_on : ∀ r : Fin 4, ∀ m n : Fin q,
      ∑ x : Fin q, star (a_raw r m x) * a_raw r n x = if m = n then 1 else 0)
    (hQ_eq : ∀ j : Fin 4, j ≠ 2 → ∀ n : Fin q,
      transferOp Ψ 2 j (pureDensity (a_raw 2 n)) = pureDensity (a_raw j n) ∧
      (embedRight (pureDensity (a_raw 2 n)) - embedLeft (pureDensity (a_raw j n))) *
        ((q : ℂ) • rho2 Ψ j 2) = 0) :
    ∃ a : Fin 4 → Fin q → Fin q → ℂ,
      (∀ r : Fin 4, ∀ m n : Fin q,
        ∑ x : Fin q, star (a r m x) * a r n x = if m = n then 1 else 0) ∧
      (∀ x : Fin 4 → Fin q,
        Ψ x = (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ n : Fin q, a 0 n (x 0) * a 1 n (x 1) * a 2 n (x 2) * a 3 n (x 3)) := by
  let a0 := a_raw 0
  let a1 := a_raw 1
  let a2 := a_raw 2
  let a3_raw := a_raw 3
  have ha0_on := ha_raw_on 0
  have ha1_on := ha_raw_on 1
  have ha2_on := ha_raw_on 2
  have ha3_raw_on := ha_raw_on 3
  have ha0_eq := hQ_eq 0 (by decide)
  have ha1_eq := hQ_eq 1 (by decide)
  have ha3_raw_eq := hQ_eq 3 (by decide)
  -- Completeness of each orthonormal basis `{a_raw r n}`: `∑ n, a_raw r n x * star (a_raw r n y) = δ_{xy}`:
  have ha_raw_complete : ∀ r : Fin 4, ∀ x y : Fin q,
      ∑ n : Fin q, a_raw r n x * star (a_raw r n y) = if x = y then 1 else 0 := by
    intro r x y
    let M : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => a_raw r j i
    have hML : Mᴴ * M = 1 := by
      ext m n; simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        ha_raw_on r m n
    have hMR : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hML)
    have h := congrFun (congrFun hMR x) y
    simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  -- Expand `Ψ` in the product basis `a_raw 0 n0 ⊗ a_raw 1 n1 ⊗ a_raw 2 n2 ⊗ a_raw 3 n3`:
  let coeff : (Fin 4 → Fin q) → ℂ := fun n =>
    ∑ x : Fin 4 → Fin q,
      star (a_raw 0 (n 0) (x 0) * a_raw 1 (n 1) (x 1) * a_raw 2 (n 2) (x 2) * a_raw 3 (n 3) (x 3)) * Ψ x
  have hΨ_expand : ∀ x : Fin 4 → Fin q,
      Ψ x = ∑ n : Fin 4 → Fin q,
        coeff n * (a_raw 0 (n 0) (x 0) * a_raw 1 (n 1) (x 1) * a_raw 2 (n 2) (x 2) * a_raw 3 (n 3) (x 3)) := by
    intro x
    simp only [coeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ y : Fin 4 → Fin q,
        (∏ r : Fin 4, ∑ k : Fin q, a_raw r k (x r) * star (a_raw r k (y r))) * Ψ y
    · symm
      rw [Finset.sum_eq_single x]
      · have hp1 : (∏ r : Fin 4, ∑ k : Fin q, a_raw r k (x r) * star (a_raw r k (x r))) = 1 :=
          Finset.prod_eq_one fun r _ => by simpa using ha_raw_complete r (x r) (x r)
        rw [hp1, one_mul]
      · intro y _ hyx
        have hex : ∃ r : Fin 4, x r ≠ y r := by
          by_contra hall; push Not at hall; exact hyx (funext fun r => (hall r).symm)
        rcases hex with ⟨r, hr⟩
        have hz : ∑ k : Fin q, a_raw r k (x r) * star (a_raw r k (y r)) = 0 := by
          simpa [hr] using ha_raw_complete r (x r) (y r)
        rw [Finset.prod_eq_zero (Finset.mem_univ r) hz, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ x) hm
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Fin.prod_univ_four, star_mul']
      ring
  -- For each `j ∈ {0, 1, 3}` and `m, r : Fin q`, relate `∑_{n : n j = m, n 2 = r} |coeff n|^2` to `Pm_{j, 2}`:
  have hdiag_quad : ∀ j : Fin 4, j ≠ 2 → ∀ m r : Fin q,
      (∑ n : Fin 4 → Fin q, if n j = m ∧ n 2 = r then (Complex.normSq (coeff n) : ℂ) else 0) =
      star (fun p : Fin q × Fin q => a_raw j m p.1 * a2 r p.2) ⬝ᵥ
        (rho2 Ψ j 2 *ᵥ fun p : Fin q × Fin q => a_raw j m p.1 * a2 r p.2) := by
    intro j hj m r
    -- Express RHS via `hΨ_expand` and orthogonality of `{a_raw}` on the 2 traced-out registers:
    have hprod_eval : ∀ x : Fin 4 → Fin q,
        (∑ p : Fin q × Fin q, star (a_raw j m p.1 * a2 r p.2) *
          (if x j = p.1 ∧ x 2 = p.2 then 1 else 0)) =
        star (a_raw j m (x j) * a2 r (x 2)) := by
      intro x
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (x j)]
      · rw [Finset.sum_eq_single (x 2)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact absurd (Finset.mem_univ (x 2)) hm
      · intro a _ ha; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
      · intro hm; exact absurd (Finset.mem_univ (x j)) hm
    -- Expand `rho2 Ψ j 2` directly on `v (a, b) = a_raw j m a * a2 r b`:
    let v : Fin q × Fin q → ℂ := fun p => a_raw j m p.1 * a2 r p.2
    have hRHS_eq : star v ⬝ᵥ (rho2 Ψ j 2 *ᵥ v) =
        ∑ w : {k : Fin 4 // k ≠ j ∧ k ≠ 2} → Fin q,
          (Complex.normSq (∑ a : Fin q, ∑ b : Fin q,
            star (a_raw j m a * a2 r b) *
            Ψ (fun k => if hkj : k = j then a else if hk2 : k = 2 then b else w ⟨k, hkj, hk2⟩)) : ℂ) := by
      let eW : (Fin q × Fin q) × ({k : Fin 4 // k ≠ j ∧ k ≠ 2} → Fin q) ≃ (Fin 4 → Fin q) :=
        { toFun := fun p k => if hkj : k = j then p.1.1 else if hk2 : k = 2 then p.1.2 else p.2 ⟨k, hkj, hk2⟩
          invFun := fun x => ((x j, x 2), fun k => x k.1)
          left_inv := fun ⟨⟨a, b⟩, w⟩ => by
            apply Prod.ext
            · apply Prod.ext <;> simp [hj.symm]
            · funext ⟨k, hkj, hk2⟩; simp [hkj, hk2]
          right_inv := fun x => by
            funext k; by_cases hkj : k = j <;> by_cases hk2 : k = 2 <;> simp [hkj, hk2, hj.symm] }
      simp only [dotProduct, Matrix.mulVec, rho2, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      calc ∑ p1 : Fin q × Fin q, ∑ p2 : Fin q × Fin q, star (v p1) *
            ((∑ x : Fin 4 → Fin q, if x j = p1.1 ∧ x 2 = p1.2 then
              Ψ x * star (Ψ (Function.update (Function.update x j p2.1) 2 p2.2)) else 0) * v p2)
          = ∑ p1 : Fin q × Fin q, ∑ p2 : Fin q × Fin q, ∑ w : {k : Fin 4 // k ≠ j ∧ k ≠ 2} → Fin q,
              star (v p1) * (Ψ (eW (p1, w)) * star (Ψ (eW (p2, w))) * v p2) := by
            refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
            have hsum_w : (∑ x : Fin 4 → Fin q, if x j = p1.1 ∧ x 2 = p1.2 then
                Ψ x * star (Ψ (Function.update (Function.update x j p2.1) 2 p2.2)) else 0) =
                ∑ w : {k : Fin 4 // k ≠ j ∧ k ≠ 2} → Fin q, Ψ (eW (p1, w)) * star (Ψ (eW (p2, w))) := by
              rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Finset.sum_eq_single p1]
              · refine Finset.sum_congr rfl fun w _ => ?_
                have h1 : eW (p1, w) j = p1.1 := by simp [eW]
                have h2 : eW (p1, w) 2 = p1.2 := by simp [eW, hj.symm]
                have hupd : Function.update (Function.update (eW (p1, w)) j p2.1) 2 p2.2 = eW (p2, w) := by
                  funext k; by_cases hkj : k = j <;> by_cases hk2 : k = 2 <;>
                    simp [Function.update, eW, hkj, hk2, hj, hj.symm]
                simp [h1, h2, hupd]
              · intro p' _ hp'
                refine Finset.sum_eq_zero fun w _ => ?_
                have h1 : eW (p', w) j = p'.1 := by simp [eW]
                have h2 : eW (p', w) 2 = p'.2 := by simp [eW, hj.symm]
                have hnot : ¬ (p'.1 = p1.1 ∧ p'.2 = p1.2) := fun h => hp' (Prod.ext h.1 h.2)
                simp [h1, h2, hnot]
              · intro hm; exact absurd (Finset.mem_univ p1) hm
            rw [hsum_w, Finset.sum_mul, Finset.mul_sum]
        _ = ∑ w : {k : Fin 4 // k ≠ j ∧ k ≠ 2} → Fin q,
              (∑ p1 : Fin q × Fin q, star (v p1) * Ψ (eW (p1, w))) *
              star (∑ p2 : Fin q × Fin q, star (v p2) * Ψ (eW (p2, w))) := by
            calc _ = ∑ p1, ∑ w, ∑ p2, star (v p1) * (Ψ (eW (p1, w)) * star (Ψ (eW (p2, w))) * v p2) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ w, ∑ p1, ∑ p2, star (v p1) * (Ψ (eW (p1, w)) * star (Ψ (eW (p2, w))) * v p2) :=
                  Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun w _ => by
                  conv_rhs => rw [Finset.sum_mul]
                  simp only [star_sum, star_mul', star_star, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
        _ = _ := Finset.sum_congr rfl fun w _ => by
            rw [Complex.star_def, Complex.mul_conj, Fintype.sum_prod_type]
            rfl
    -- Now use Parseval on `{k : Fin 4 // k ≠ j ∧ k ≠ 2}` to equate the sum over `w` to the sum over `n`:
    rw [hRHS_eq]
    let S := {k : Fin 4 // k ≠ j ∧ k ≠ 2}
    let f : (S → Fin q) → ℂ := fun w =>
      ∑ a : Fin q, ∑ b : Fin q,
        star (a_raw j m a * a2 r b) *
        Ψ (fun k => if hkj : k = j then a else if hk2 : k = 2 then b else w ⟨k, hkj, hk2⟩)
    let f_hat : (S → Fin q) → ℂ := fun u =>
      ∑ w : S → Fin q, (∏ k : S, star (a_raw k.1 (u k) (w k))) * f w
    have hparseval : ∑ u : S → Fin q, (Complex.normSq (f_hat u) : ℂ) =
        ∑ w : S → Fin q, (Complex.normSq (f w) : ℂ) := by
      have hLHS_p : ∀ u : S → Fin q, (Complex.normSq (f_hat u) : ℂ) = f_hat u * star (f_hat u) :=
        fun u => by rw [Complex.star_def, Complex.mul_conj]
      have hRHS_p : ∀ w : S → Fin q, (Complex.normSq (f w) : ℂ) = f w * star (f w) :=
        fun w => by rw [Complex.star_def, Complex.mul_conj]
      simp_rw [hLHS_p, hRHS_p, f_hat]
      calc ∑ u : S → Fin q,
            (∑ w1 : S → Fin q, (∏ k : S, star (a_raw k.1 (u k) (w1 k))) * f w1) *
            star (∑ w2 : S → Fin q, (∏ k : S, star (a_raw k.1 (u k) (w2 k))) * f w2)
          = ∑ w1 : S → Fin q, ∑ w2 : S → Fin q,
              (∏ k : S, ∑ c : Fin q, a_raw k.1 c (w2 k) * star (a_raw k.1 c (w1 k))) * (f w1 * star (f w2)) := by
            trans ∑ u : S → Fin q, ∑ w1 : S → Fin q, ∑ w2 : S → Fin q,
                (∏ k : S, a_raw k.1 (u k) (w2 k) * star (a_raw k.1 (u k) (w1 k))) * (f w1 * star (f w2))
            · refine Finset.sum_congr rfl fun u _ => ?_
              conv_lhs => rw [Finset.sum_mul]
              simp only [star_sum, star_mul', star_prod, star_star, Finset.mul_sum]
              refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
              rw [Finset.prod_mul_distrib]; ring
            · have hsw1 : (∑ u : S → Fin q, ∑ w1 : S → Fin q, ∑ w2 : S → Fin q,
                  (∏ k : S, a_raw k.1 (u k) (w2 k) * star (a_raw k.1 (u k) (w1 k))) * (f w1 * star (f w2))) =
                  ∑ w1 : S → Fin q, ∑ w2 : S → Fin q, ∑ u : S → Fin q,
                    (∏ k : S, a_raw k.1 (u k) (w2 k) * star (a_raw k.1 (u k) (w1 k))) * (f w1 * star (f w2)) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun w1 _ => Finset.sum_comm
              rw [hsw1]
              refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
              rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (k : S) (c : Fin q) => a_raw k.1 c (w2 k) * star (a_raw k.1 c (w1 k)))]
        _ = ∑ w1 : S → Fin q, f w1 * star (f w1) := by
            refine Finset.sum_congr rfl fun w1 _ => ?_
            rw [Finset.sum_eq_single w1]
            · have hp1 : (∏ k : S, ∑ c : Fin q, a_raw k.1 c (w1 k) * star (a_raw k.1 c (w1 k))) = 1 :=
                Finset.prod_eq_one fun k _ => by simpa using ha_raw_complete k.1 (w1 k) (w1 k)
              rw [hp1, one_mul]
            · intro w2 _ hw2
              have hex : ∃ k : S, w2 k ≠ w1 k := by
                by_contra hall; push Not at hall; exact hw2 (funext hall)
              rcases hex with ⟨k, hk⟩
              have hz : ∑ c : Fin q, a_raw k.1 c (w2 k) * star (a_raw k.1 c (w1 k)) = 0 := by
                simpa [hk] using ha_raw_complete k.1 (w2 k) (w1 k)
              rw [Finset.prod_eq_zero (Finset.mem_univ k) hz, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ w1) hm
    rw [← hparseval]
    let eN : (Fin q × Fin q) × (S → Fin q) ≃ (Fin 4 → Fin q) :=
      { toFun := fun p k => if hkj : k = j then p.1.1 else if hk2 : k = 2 then p.1.2 else p.2 ⟨k, hkj, hk2⟩
        invFun := fun n => ((n j, n 2), fun k => n k.1)
        left_inv := fun ⟨⟨a, b⟩, u⟩ => by
          apply Prod.ext
          · apply Prod.ext <;> simp [hj.symm]
          · funext ⟨k, hkj, hk2⟩; simp [hkj, hk2]
        right_inv := fun n => by
          funext k; by_cases hkj : k = j <;> by_cases hk2 : k = 2 <;> simp [hkj, hk2, hj.symm] }
    rw [← Equiv.sum_comp eN, Fintype.sum_prod_type, Finset.sum_eq_single (m, r)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : eN ((m, r), u) j = m := by simp [eN]
      have h2 : eN ((m, r), u) 2 = r := by simp [eN, hj.symm]
      simp only [h1, h2, and_self, ↓reduceIte]
      congr 2
      -- Show `coeff (eN ((m, r), u)) = f_hat u`:
      dsimp only [coeff, f_hat, f]
      rw [← Equiv.sum_comp eN, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      -- Compare the product of 4 conjugated basis factors!
      have h4prod : star (a_raw 0 (eN ((m, r), u) 0) (eN ((a, b), w) 0) *
            a_raw 1 (eN ((m, r), u) 1) (eN ((a, b), w) 1) *
            a_raw 2 (eN ((m, r), u) 2) (eN ((a, b), w) 2) *
            a_raw 3 (eN ((m, r), u) 3) (eN ((a, b), w) 3)) =
          (∏ k : S, star (a_raw k.1 (u k) (w k))) * star (a_raw j m a * a2 r b) := by
        have hmul4 : ∀ g : Fin 4 → ℂ, g 0 * g 1 * g 2 * g 3 = ∏ k : Fin 4, g k := fun g => by
          rw [Fin.prod_univ_four]
        rw [hmul4 (fun k => a_raw k (eN ((m, r), u) k) (eN ((a, b), w) k)), star_prod]
        have hsplit : (∏ k : Fin 4, star (a_raw k (eN ((m, r), u) k) (eN ((a, b), w) k))) =
            (∏ k ∈ (Finset.univ.erase j).erase 2, star (a_raw k (eN ((m, r), u) k) (eN ((a, b), w) k))) *
            (star (a_raw j m a) * star (a_raw 2 r b)) := by
          have h2mem : (2 : Fin 4) ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ 2⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase (Finset.univ.erase j) _ h2mem]
          have hej1 : eN ((m, r), u) j = m := by simp [eN]
          have hej2 : eN ((a, b), w) j = a := by simp [eN]
          have he21 : eN ((m, r), u) 2 = r := by simp [eN, hj.symm]
          have he22 : eN ((a, b), w) 2 = b := by simp [eN, hj.symm]
          rw [hej1, hej2, he21, he22]; ring
        rw [hsplit, star_mul']
        have hS_prod : (∏ k ∈ (Finset.univ.erase j).erase 2,
              star (a_raw k (eN ((m, r), u) k) (eN ((a, b), w) k))) =
            ∏ k : S, star (a_raw k.1 (u k) (w k)) := by
          rw [prod_erase2_eq_subtype j 2]
          refine Finset.prod_congr rfl fun k _ => ?_
          simp [eN, k.2.1, k.2.2]
        rw [hS_prod]
      rw [h4prod]; simp [eN, mul_assoc]
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun u _ => ?_
      have h1 : eN (p', u) j = p'.1 := by simp [eN]
      have h2 : eN (p', u) 2 = p'.2 := by simp [eN, hj.symm]
      have hnot : ¬ (p'.1 = m ∧ p'.2 = r) := fun h => hp' (Prod.ext h.1 h.2)
      simp [h1, h2, hnot]
    · intro hm; exact absurd (Finset.mem_univ (m, r)) hm
  -- Now show `coeff n = 0` unless `n 0 = n 2 ∧ n 1 = n 2 ∧ n 3 = n 2`:
  have hvanish : ∀ j : Fin 4, j ≠ 2 → ∀ m r : Fin q, m ≠ r →
      ∀ n : Fin 4 → Fin q, n j = m → n 2 = r → coeff n = 0 := by
    intro j hj m r hmr n hnj hn2
    have hzero_mat : (embedRight (pureDensity (a2 r)) - embedLeft (pureDensity (a_raw j r))) *
        ((q : ℂ) • rho2 Ψ j 2) = 0 := by
      fin_cases j
      · exact (ha0_eq r).2
      · exact (ha1_eq r).2
      · exact absurd rfl hj
      · exact (ha3_raw_eq r).2
    let v : Fin q × Fin q → ℂ := fun p => a_raw j m p.1 * a2 r p.2
    have hvec0 : star v ⬝ᵥ (((embedRight (pureDensity (a2 r)) - embedLeft (pureDensity (a_raw j r))) *
        ((q : ℂ) • rho2 Ψ j 2)) *ᵥ v) = 0 := by rw [hzero_mat, Matrix.zero_mulVec, dotProduct_zero]
    have hleft_act : star v ᵥ* (embedRight (pureDensity (a2 r)) - embedLeft (pureDensity (a_raw j r))) = star v := by
      ext ⟨a, b⟩
      simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, embedRight, embedLeft, pureDensity,
        Matrix.of_apply, Pi.star_apply, v, star_mul', Fintype.sum_prod_type]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : (∑ a' : Fin q, ∑ b' : Fin q,
          star (a_raw j m a') * star (a2 r b') * (if a' = a then a2 r b' * star (a2 r b) else 0)) =
          star (a_raw j m a) * star (a2 r b) := by
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          have hnorm := ha2_on r r; simp only [↓reduceIte] at hnorm
          calc ∑ b' : Fin q, star (a_raw j m a) * star (a2 r b') * (a2 r b' * star (a2 r b))
              = (∑ b' : Fin q, star (a2 r b') * a2 r b') * (star (a_raw j m a) * star (a2 r b)) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b' _ => by ring
            _ = star (a_raw j m a) * star (a2 r b) := by rw [hnorm, one_mul]
        · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [ha']
        · intro hm; exact absurd (Finset.mem_univ a) hm
      have h2 : (∑ a' : Fin q, ∑ b' : Fin q,
          star (a_raw j m a') * star (a2 r b') * (if b' = b then a_raw j r a' * star (a_raw j r a) else 0)) = 0 := by
        rw [Finset.sum_comm, Finset.sum_eq_single b]
        · simp only [↓reduceIte]
          have horth := ha_raw_on j m r; simp only [hmr, ↓reduceIte] at horth
          calc ∑ a' : Fin q, star (a_raw j m a') * star (a2 r b) * (a_raw j r a' * star (a_raw j r a))
              = (∑ a' : Fin q, star (a_raw j m a') * a_raw j r a') * (star (a2 r b) * star (a_raw j r a)) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
            _ = 0 := by rw [horth, zero_mul]
        · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => by simp [hb']
        · intro hm; exact absurd (Finset.mem_univ b) hm
      rw [h1, h2, sub_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hleft_act, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul] at hvec0
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hquad0 : star v ⬝ᵥ (rho2 Ψ j 2 *ᵥ v) = 0 := (mul_eq_zero.mp hvec0).resolve_left hq_ne
    have hsum0 := (hdiag_quad j hj m r).trans hquad0
    have hre := congrArg Complex.re hsum0
    simp only [Complex.re_sum, Complex.zero_re] at hre
    have hre' : ∑ n' : Fin 4 → Fin q, (if n' j = m ∧ n' 2 = r then Complex.normSq (coeff n') else 0) = 0 := by
      calc ∑ n' : Fin 4 → Fin q, (if n' j = m ∧ n' 2 = r then Complex.normSq (coeff n') else 0)
          = ∑ n' : Fin 4 → Fin q, (if n' j = m ∧ n' 2 = r then (Complex.normSq (coeff n') : ℂ) else 0).re :=
            Finset.sum_congr rfl fun n' _ => by
              by_cases h : n' j = m ∧ n' 2 = r <;> simp [h]
        _ = 0 := hre
    have hn0 := (Finset.sum_eq_zero_iff_of_nonneg fun n' _ => by
      by_cases h : n' j = m ∧ n' 2 = r <;> simp [h, Complex.normSq_nonneg]).mp hre' n (Finset.mem_univ n)
    simp only [hnj, hn2, and_self, ↓reduceIte] at hn0
    exact Complex.normSq_eq_zero.mp hn0
  -- Hence `coeff n` is supported ONLY on diagonal tuples `fun _ => r`, with `normSq (coeff (fun _ => r)) = q⁻¹`:
  have hdiag_norm : ∀ r : Fin q, Complex.normSq (coeff (fun _ => r)) = (q : ℝ)⁻¹ := by
    intro r
    have hq0 := hdiag_quad 0 (by decide) r r
    have hLHS_only : (∑ n : Fin 4 → Fin q, if n 0 = r ∧ n 2 = r then (Complex.normSq (coeff n) : ℂ) else 0) =
        (Complex.normSq (coeff (fun _ => r)) : ℂ) := by
      rw [Finset.sum_eq_single (fun _ => r)]
      · simp
      · intro n _ hne
        by_cases h02 : n 0 = r ∧ n 2 = r
        · simp only [h02, and_self, ↓reduceIte]
          have hdiff : n 1 ≠ r ∨ n 3 ≠ r := by
            by_contra hall; push Not at hall
            apply hne; funext k; fin_cases k <;> simp [h02.1, h02.2, hall.1, hall.2]
          rcases hdiff with h1 | h3
          · rw [hvanish 1 (by decide) (n 1) r h1 n rfl h02.2, Complex.normSq_zero, Complex.ofReal_zero]
          · rw [hvanish 3 (by decide) (n 3) r h3 n rfl h02.2, Complex.normSq_zero, Complex.ofReal_zero]
        · simp [h02]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Compute RHS `star (a0 r ⊗ a2 r) ⬝ᵥ (rho2 Ψ 0 2 *ᵥ (a0 r ⊗ a2 r)) = q⁻¹`:
    have hRHS_val : star (fun p : Fin q × Fin q => a_raw 0 r p.1 * a2 r p.2) ⬝ᵥ
        (rho2 Ψ 0 2 *ᵥ fun p : Fin q × Fin q => a_raw 0 r p.1 * a2 r p.2) = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hQ0 := (ha0_eq r).1
      -- `star a0_r ⬝ᵥ (T_{2 → 0} (P2 r) *ᵥ a0_r) = star (a0_r ⊗ a2_r) ⬝ᵥ (Pm_{0, 2} *ᵥ (a0_r ⊗ a2_r))`:
      have hquad_Pm : star (fun p : Fin q × Fin q => a0 r p.1 * a2 r p.2) ⬝ᵥ
          (((q : ℂ) • rho2 Ψ 0 2) *ᵥ fun p : Fin q × Fin q => a0 r p.1 * a2 r p.2) =
          star (a0 r) ⬝ᵥ (transferOp Ψ 2 0 (pureDensity (a2 r)) *ᵥ a0 r) := by
        simp only [dotProduct, Matrix.mulVec, transferOp, ptraceLeft, embedLeft, pureDensity,
          Matrix.of_apply, Matrix.mul_apply, Pi.star_apply, Fintype.sum_prod_type]
        have h1 : ∀ x1 x2 : Fin q,
            (∑ b1 : Fin q, ∑ b2 : Fin q, ∑ a' : Fin q,
              (if x1 = a' then a2 r b1 * star (a2 r b2) else 0) * ((q : ℂ) • rho2 Ψ 2 0) (b2, a') (b1, x2)) =
            ∑ b1 : Fin q, ∑ b2 : Fin q, a2 r b1 * star (a2 r b2) * ((q : ℂ) • rho2 Ψ 0 2) (x1, b2) (x2, b1) := by
          intro x1 x2
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.sum_eq_single x1]
          · simp [rho2_swap Ψ (by decide : (0 : Fin 4) ≠ 2)]
          · intro a' _ ha'; simp [Ne.symm ha']
          · intro hm; exact absurd (Finset.mem_univ x1) hm
        simp_rw [h1]
        simp only [Finset.sum_mul, Finset.mul_sum, star_mul']
        symm
        calc ∑ x1, ∑ x2, ∑ b1, ∑ b2, star (a0 r x1) * (a2 r b1 * star (a2 r b2) * ((q : ℂ) • rho2 Ψ 0 2) (x1, b2) (x2, b1) * a0 r x2)
            = ∑ x1, ∑ b1, ∑ x2, ∑ b2, star (a0 r x1) * (a2 r b1 * star (a2 r b2) * ((q : ℂ) • rho2 Ψ 0 2) (x1, b2) (x2, b1) * a0 r x2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x1, ∑ b1, ∑ b2, ∑ x2, star (a0 r x1) * (a2 r b1 * star (a2 r b2) * ((q : ℂ) • rho2 Ψ 0 2) (x1, b2) (x2, b1) * a0 r x2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x1, ∑ b2, ∑ b1, ∑ x2, star (a0 r x1) * (a2 r b1 * star (a2 r b2) * ((q : ℂ) • rho2 Ψ 0 2) (x1, b2) (x2, b1) * a0 r x2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x1, ∑ b2, ∑ x2, ∑ b1, star (a0 r x1) * star (a2 r b2) * (((q : ℂ) • rho2 Ψ 0 2) (x1, b2) (x2, b1) * (a0 r x2 * a2 r b1)) :=
              Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun b2 _ => by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun b1 _ => by ring
      have h1 : star (a0 r) ⬝ᵥ (transferOp Ψ 2 0 (pureDensity (a2 r)) *ᵥ a0 r) = 1 := by
        rw [hQ0]
        have hu := ha0_on r r; simp only [↓reduceIte] at hu
        calc star (a0 r) ⬝ᵥ (pureDensity (a0 r) *ᵥ a0 r)
            = (∑ x, star (a0 r x) * a0 r x) * (∑ y, star (a0 r y) * a0 r y) := by
              conv_rhs => rw [Finset.sum_mul]
              simp only [dotProduct, Matrix.mulVec, pureDensity, Matrix.of_apply, Pi.star_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
          _ = 1 := by rw [hu, mul_one]
      rw [h1, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hquad_Pm
      calc star (fun p : Fin q × Fin q => a_raw 0 r p.1 * a2 r p.2) ⬝ᵥ
              (rho2 Ψ 0 2 *ᵥ fun p : Fin q × Fin q => a_raw 0 r p.1 * a2 r p.2)
          = (q : ℂ)⁻¹ * ((q : ℂ) * (star (fun p : Fin q × Fin q => a0 r p.1 * a2 r p.2) ⬝ᵥ
              (rho2 Ψ 0 2 *ᵥ fun p : Fin q × Fin q => a0 r p.1 * a2 r p.2))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
        _ = (q : ℂ)⁻¹ * 1 := by rw [hquad_Pm]
        _ = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hLHS_only, hRHS_val] at hq0
    exact Complex.ofReal_injective hq0
  -- Absorb phase `phase r := √q * coeff (fun _ => r)` (unit modulus!) into party 3:
  let phase : Fin q → ℂ := fun r => ((Real.sqrt (q : ℝ) : ℝ) : ℂ) * coeff (fun _ => r)
  have hphase_unit : ∀ r : Fin q, star (phase r) * phase r = 1 := by
    intro r
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hnm : star (coeff (fun _ => r)) * coeff (fun _ => r) = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, hdiag_norm r]
    dsimp only [phase]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    calc (Real.sqrt (q : ℝ) : ℂ) * starRingEnd ℂ (coeff (fun _ => r)) *
          ((Real.sqrt (q : ℝ) : ℂ) * coeff (fun _ => r))
        = ((Real.sqrt (q : ℝ) : ℂ) * (Real.sqrt (q : ℝ) : ℂ)) *
          (star (coeff (fun _ => r)) * coeff (fun _ => r)) := by
          rw [Complex.star_def]; ring
      _ = (q : ℂ) * (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [hnm]
          congr 1
          exact_mod_cast Real.mul_self_sqrt hq_pos.le
      _ = 1 := by push_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')
  let a : Fin 4 → Fin q → Fin q → ℂ := fun r n x =>
    match r with
    | 0 => a0 n x
    | 1 => a1 n x
    | 2 => a2 n x
    | 3 => phase n * a3_raw n x
  have ha_on : ∀ r : Fin 4, ∀ m n : Fin q,
      ∑ x : Fin q, star (a r m x) * a r n x = if m = n then 1 else 0 := by
    intro r m n
    fin_cases r
    · exact ha0_on m n
    · exact ha1_on m n
    · exact ha2_on m n
    · simp only [a, star_mul']
      calc ∑ x : Fin q, star (phase m) * star (a3_raw m x) * (phase n * a3_raw n x)
          = (star (phase m) * phase n) * ∑ x : Fin q, star (a3_raw m x) * a3_raw n x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = (star (phase m) * phase n) * (if m = n then 1 else 0) := by rw [ha3_raw_on m n]
        _ = if m = n then 1 else 0 := by
            by_cases hmn : m = n
            · subst hmn; simp only [↓reduceIte, mul_one]; exact hphase_unit m
            · simp [hmn]
  have hΨ_ghz : ∀ x : Fin 4 → Fin q,
      Ψ x = (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ n : Fin q, a 0 n (x 0) * a 1 n (x 1) * a 2 n (x 2) * a 3 n (x 3) := by
    intro x
    rw [hΨ_expand x, Finset.mul_sum]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hsqrt_ne : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hq_pos).ne'
    let diag : Fin q → (Fin 4 → Fin q) := fun r _ => r
    have hdiag_inj : Function.Injective diag := fun r1 r2 h => congrFun h 0
    have hsum_diag : (∑ n : Fin 4 → Fin q,
        coeff n * (a_raw 0 (n 0) (x 0) * a_raw 1 (n 1) (x 1) * a_raw 2 (n 2) (x 2) * a_raw 3 (n 3) (x 3))) =
        ∑ r : Fin q, coeff (diag r) * (a_raw 0 r (x 0) * a_raw 1 r (x 1) * a_raw 2 r (x 2) * a_raw 3 r (x 3)) := by
      have hsub : (∑ n ∈ Finset.univ.image diag,
          coeff n * (a_raw 0 (n 0) (x 0) * a_raw 1 (n 1) (x 1) * a_raw 2 (n 2) (x 2) * a_raw 3 (n 3) (x 3))) =
          ∑ n : Fin 4 → Fin q,
            coeff n * (a_raw 0 (n 0) (x 0) * a_raw 1 (n 1) (x 1) * a_raw 2 (n 2) (x 2) * a_raw 3 (n 3) (x 3)) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn => ?_
        have hnot_all : ¬ (n 0 = n 2 ∧ n 1 = n 2 ∧ n 3 = n 2) := by
          intro h
          apply hn
          refine Finset.mem_image.mpr ⟨n 2, Finset.mem_univ _, ?_⟩
          funext k; fin_cases k <;> simp [diag, h.1, h.2.1, h.2.2]
        have hc0 : coeff n = 0 := by
          by_cases h0 : n 0 = n 2
          · by_cases h1 : n 1 = n 2
            · have h3 : n 3 ≠ n 2 := fun h3 => hnot_all ⟨h0, h1, h3⟩
              exact hvanish 3 (by decide) (n 3) (n 2) h3 n rfl rfl
            · exact hvanish 1 (by decide) (n 1) (n 2) h1 n rfl rfl
          · exact hvanish 0 (by decide) (n 0) (n 2) h0 n rfl rfl
        simp [hc0]
      rw [← hsub, Finset.sum_image (fun r1 _ r2 _ h => hdiag_inj h)]
    rw [hsum_diag]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [a, phase, diag]
    have hinv : (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (q : ℝ) : ℂ) = 1 := by
      push_cast; exact inv_mul_cancel₀ hsqrt_ne
    calc coeff (fun _ => r) * (a0 r (x 0) * a1 r (x 1) * a2 r (x 2) * a3_raw r (x 3))
        = ((((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (q : ℝ) : ℂ)) * coeff (fun _ => r) *
            (a0 r (x 0) * a1 r (x 1) * a2 r (x 2) * a3_raw r (x 3)) := by rw [hinv, one_mul]
      _ = (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) *
            (a0 r (x 0) * a1 r (x 1) * a2 r (x 2) * ((Real.sqrt (q : ℝ) : ℂ) * coeff (fun _ => r) * a3_raw r (x 3))) := by
          ring
  exact ⟨a, ha_on, hΨ_ghz⟩

/-- Step D of Supplementary Lemma 10.5: product-vector uniqueness in `supp(rho2 Ψ r s)` directly
from the GHZ expansion `hΨ_ghz` and orthonormality `ha_on`. -/
private theorem ghz_prod_vec_unique {q : ℕ} (hq : 0 < q)
    (Ψ : (Fin 4 → Fin q) → ℂ)
    (a : Fin 4 → Fin q → Fin q → ℂ)
    (ha_on : ∀ r : Fin 4, ∀ m n : Fin q,
      ∑ x : Fin q, star (a r m x) * a r n x = if m = n then 1 else 0)
    (hΨ_ghz : ∀ x : Fin 4 → Fin q,
      Ψ x = (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ n : Fin q, a 0 n (x 0) * a 1 n (x 1) * a 2 n (x 2) * a 3 n (x 3)) :
    ∀ r s : Fin 4, r ≠ s → ∀ u v : Fin q → ℂ, u ≠ 0 → v ≠ 0 →
      ((q : ℂ) • rho2 Ψ r s) *ᵥ (fun p : Fin q × Fin q => u p.1 * v p.2) =
        (fun p : Fin q × Fin q => u p.1 * v p.2) →
      ∃ n : Fin q, ∃ α β : ℂ, u = α • a r n ∧ v = β • a s n := by
  intro r s hrs u v hu hv hsupp
  -- Compute `(q • rho2 Ψ r s) (x1, y1) (x2, y2) = ∑ n, (a r n x1 * a s n y1) * star (a r n x2 * a s n y2)`:
  have hPm_form : ∀ x1 y1 x2 y2 : Fin q,
      ((q : ℂ) • rho2 Ψ r s) (x1, y1) (x2, y2) =
      ∑ n : Fin q, (a r n x1 * a s n y1) * star (a r n x2 * a s n y2) := by
    intro x1 y1 x2 y2
    let S := {k : Fin 4 // k ≠ r ∧ k ≠ s}
    let eW : (Fin q × Fin q) × (S → Fin q) ≃ (Fin 4 → Fin q) :=
      { toFun := fun p k => if hkr : k = r then p.1.1 else if hks : k = s then p.1.2 else p.2 ⟨k, hkr, hks⟩
        invFun := fun x => ((x r, x s), fun k => x k.1)
        left_inv := fun ⟨⟨x, y⟩, w⟩ => by
          apply Prod.ext
          · apply Prod.ext <;> simp [hrs.symm]
          · funext ⟨k, hkr, hks⟩; simp [hkr, hks]
        right_inv := fun x => by
          funext k; by_cases hkr : k = r <;> by_cases hks : k = s <;> simp [hkr, hks, hrs.symm] }
    simp only [Matrix.smul_apply, smul_eq_mul, rho2, Matrix.of_apply]
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Finset.sum_eq_single (x1, y1)]
    · have hterm : ∀ w : S → Fin q,
          (if eW ((x1, y1), w) r = x1 ∧ eW ((x1, y1), w) s = y1 then
            Ψ (eW ((x1, y1), w)) * star (Ψ (Function.update (Function.update (eW ((x1, y1), w)) r x2) s y2))
          else 0) =
          Ψ (eW ((x1, y1), w)) * star (Ψ (eW ((x2, y2), w))) := by
        intro w
        have h1 : eW ((x1, y1), w) r = x1 := by simp [eW]
        have h2 : eW ((x1, y1), w) s = y1 := by simp [eW, hrs.symm]
        have hupd : Function.update (Function.update (eW ((x1, y1), w)) r x2) s y2 = eW ((x2, y2), w) := by
          funext k; by_cases hkr : k = r <;> by_cases hks : k = s <;> simp [Function.update, eW, hkr, hks, hrs, hrs.symm]
        simp [h1, h2, hupd]
      simp_rw [hterm, hΨ_ghz]
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hfac : (q : ℂ) * ((((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) * star (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ)) = 1 := by
        rw [Complex.star_def, Complex.conj_ofReal]
        have h1 : (Real.sqrt (q : ℝ))⁻¹ * (Real.sqrt (q : ℝ))⁻¹ = (q : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hq_pos.le]
        have h2 : (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
          exact_mod_cast h1
        rw [h2]; push_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')
      have hprod_split : ∀ (n : Fin q) (x y : Fin q) (w : S → Fin q),
          a 0 n (eW ((x, y), w) 0) * a 1 n (eW ((x, y), w) 1) *
            a 2 n (eW ((x, y), w) 2) * a 3 n (eW ((x, y), w) 3) =
          (a r n x * a s n y) * ∏ k : S, a k.1 n (w k) := by
        intro n x y w
        have h4 : ∀ g : Fin 4 → ℂ, g 0 * g 1 * g 2 * g 3 = ∏ k : Fin 4, g k := fun g => by
          rw [Fin.prod_univ_four]
        rw [h4 (fun k => a k n (eW ((x, y), w) k))]
        have hsmem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
            ← Finset.mul_prod_erase (Finset.univ.erase r) _ hsmem]
        have her : eW ((x, y), w) r = x := by simp [eW]
        have hes : eW ((x, y), w) s = y := by simp [eW, hrs.symm]
        rw [her, hes, ← mul_assoc]
        congr 1
        rw [prod_erase2_eq_subtype r s]
        refine Finset.prod_congr rfl fun k _ => by simp [eW, k.2.1, k.2.2]
      calc (q : ℂ) * ∑ w : S → Fin q,
            ((((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) * ∑ n : Fin q,
              a 0 n (eW ((x1, y1), w) 0) * a 1 n (eW ((x1, y1), w) 1) *
              a 2 n (eW ((x1, y1), w) 2) * a 3 n (eW ((x1, y1), w) 3)) *
            star ((((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) * ∑ m : Fin q,
              a 0 m (eW ((x2, y2), w) 0) * a 1 m (eW ((x2, y2), w) 1) *
              a 2 m (eW ((x2, y2), w) 2) * a 3 m (eW ((x2, y2), w) 3))
          = ∑ w : S → Fin q, ∑ n : Fin q, ∑ m : Fin q,
              (a r n x1 * a s n y1) * star (a r m x2 * a s m y2) *
              (∏ k : S, star (a k.1 m (w k)) * a k.1 n (w k)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            simp_rw [hprod_split]
            simp only [star_mul', star_sum, star_prod]
            calc (q : ℂ) * ((((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) *
                    (∑ n, a r n x1 * a s n y1 * ∏ k : S, a k.1 n (w k)) *
                  (star (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) *
                    (∑ m, (star (a r m x2) * star (a s m y2)) * (∏ k : S, star (a k.1 m (w k))))))
                = ((q : ℂ) * ((((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) * star (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ))) *
                  ((∑ n, a r n x1 * a s n y1 * ∏ k : S, a k.1 n (w k)) *
                    (∑ m, (star (a r m x2) * star (a s m y2)) * (∏ k : S, star (a k.1 m (w k))))) := by ring
              _ = (∑ n, a r n x1 * a s n y1 * ∏ k : S, a k.1 n (w k)) *
                  (∑ m, (star (a r m x2) * star (a s m y2)) * (∏ k : S, star (a k.1 m (w k)))) := by
                  rw [hfac, one_mul]
              _ = _ := by
                  conv_lhs => rw [Finset.sum_mul]
                  simp only [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
                  rw [Finset.prod_mul_distrib]; ring
        _ = ∑ n : Fin q, ∑ m : Fin q,
              (a r n x1 * a s n y1) * star (a r m x2 * a s m y2) *
              ∏ k : S, ∑ c : Fin q, star (a k.1 m c) * a k.1 n c := by
            have hsw : (∑ w : S → Fin q, ∑ n : Fin q, ∑ m : Fin q,
                (a r n x1 * a s n y1) * star (a r m x2 * a s m y2) *
                (∏ k : S, star (a k.1 m (w k)) * a k.1 n (w k))) =
                ∑ n : Fin q, ∑ m : Fin q, ∑ w : S → Fin q,
                  (a r n x1 * a s n y1) * star (a r m x2 * a s m y2) *
                  (∏ k : S, star (a k.1 m (w k)) * a k.1 n (w k)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun n _ => Finset.sum_comm
            rw [hsw]
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (k : S) (c : Fin q) => star (a k.1 m c) * a k.1 n c)]
        _ = ∑ n : Fin q, (a r n x1 * a s n y1) * star (a r n x2 * a s n y2) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_eq_single n]
            · have hp1 : (∏ k : S, ∑ c : Fin q, star (a k.1 n c) * a k.1 n c) = 1 :=
                Finset.prod_eq_one fun k _ => by simpa using ha_on k.1 n n
              rw [hp1, mul_one]
            · intro m _ hmn
              have hS_ne : Nonempty S := by
                have hfin : ∀ a b : Fin 4, a ≠ b → ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by decide
                rcases hfin r s hrs with ⟨c, hcr, hcs⟩
                exact ⟨⟨c, hcr, hcs⟩⟩
              let k0 : S := Classical.arbitrary S
              have hz : ∑ c : Fin q, star (a k0.1 m c) * a k0.1 n c = 0 := by
                simpa [hmn] using ha_on k0.1 m n
              rw [Finset.prod_eq_zero (Finset.mem_univ k0) hz, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ n) hm
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun w _ => ?_
      have h1 : eW (p', w) r = p'.1 := by simp [eW]
      have h2 : eW (p', w) s = p'.2 := by simp [eW, hrs.symm]
      have hnot : ¬ (p'.1 = x1 ∧ p'.2 = y1) := fun h => hp' (Prod.ext h.1 h.2)
      simp [h1, h2, hnot]
    · intro hm; exact absurd (Finset.mem_univ (x1, y1)) hm
  -- Expand `u`, `v` in the orthonormal bases `{a r m}`, `{a s n}`:
  let uc : Fin q → ℂ := fun m => ∑ x : Fin q, star (a r m x) * u x
  let vc : Fin q → ℂ := fun n => ∑ y : Fin q, star (a s n y) * v y
  have ha_comp : ∀ j : Fin 4, ∀ x y : Fin q,
      ∑ n : Fin q, a j n x * star (a j n y) = if x = y then 1 else 0 := by
    intro j x y
    let M : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i k => a j k i
    have hML : Mᴴ * M = 1 := by
      ext m n; simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using ha_on j m n
    have hMR : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hML)
    simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hMR x) y
  have hu_exp : ∀ x : Fin q, u x = ∑ m : Fin q, uc m * a r m x := by
    intro x
    simp only [uc, Finset.sum_mul]
    rw [Finset.sum_comm]
    symm
    rw [Finset.sum_eq_single x]
    · have h1 := ha_comp r x x; simp only [↓reduceIte] at h1
      calc ∑ m : Fin q, star (a r m x) * u x * a r m x
          = (∑ m : Fin q, a r m x * star (a r m x)) * u x := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
        _ = u x := by rw [h1, one_mul]
    · intro y _ hyx
      have h0 := ha_comp r x y; simp only [Ne.symm hyx, ↓reduceIte] at h0
      calc ∑ m : Fin q, star (a r m y) * u y * a r m x
          = (∑ m : Fin q, a r m x * star (a r m y)) * u y := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
        _ = 0 := by rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ x) hm
  have hv_exp : ∀ y : Fin q, v y = ∑ n : Fin q, vc n * a s n y := by
    intro y
    simp only [vc, Finset.sum_mul]
    rw [Finset.sum_comm]
    symm
    rw [Finset.sum_eq_single y]
    · have h1 := ha_comp s y y; simp only [↓reduceIte] at h1
      calc ∑ n : Fin q, star (a s n y) * v y * a s n y
          = (∑ n : Fin q, a s n y * star (a s n y)) * v y := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
        _ = v y := by rw [h1, one_mul]
    · intro z _ hzy
      have h0 := ha_comp s y z; simp only [Ne.symm hzy, ↓reduceIte] at h0
      calc ∑ n : Fin q, star (a s n z) * v z * a s n y
          = (∑ n : Fin q, a s n y * star (a s n z)) * v z := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
        _ = 0 := by rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ y) hm
  -- Projecting `hsupp` onto `a r m ⊗ a s n` gives `uc m * vc n = 0` for `m ≠ n`:
  have hoff_uv : ∀ m n : Fin q, m ≠ n → uc m * vc n = 0 := by
    intro m n hmn
    have hdot := congrArg (fun w : Fin q × Fin q → ℂ =>
      ∑ p : Fin q × Fin q, star (a r m p.1 * a s n p.2) * w p) hsupp
    have hRHS_d : (∑ p : Fin q × Fin q, star (a r m p.1 * a s n p.2) * (u p.1 * v p.2)) = uc m * vc n := by
      rw [Fintype.sum_prod_type]
      simp only [uc, vc, star_mul']
      conv_rhs => rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hLHS_d : (∑ p : Fin q × Fin q, star (a r m p.1 * a s n p.2) *
        (((q : ℂ) • rho2 Ψ r s) *ᵥ (fun q' : Fin q × Fin q => u q'.1 * v q'.2)) p) = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [hPm_form]
      calc ∑ x1, ∑ y1, star (a r m x1 * a s n y1) *
            ∑ x2, ∑ y2, (∑ k, a r k x1 * a s k y1 * star (a r k x2 * a s k y2)) * (u x2 * v y2)
          = ∑ k : Fin q, (∑ x1, star (a r m x1) * a r k x1) * (∑ y1, star (a s n y1) * a s k y1) *
              (uc k * vc k) := by
            have hstep1 : ∀ x1 y1 : Fin q,
                (∑ x2, ∑ y2, (∑ k, a r k x1 * a s k y1 * star (a r k x2 * a s k y2)) * (u x2 * v y2)) =
                ∑ k : Fin q, a r k x1 * a s k y1 * (uc k * vc k) := by
              intro x1 y1
              simp_rw [Finset.sum_mul]
              calc ∑ x2, ∑ y2, ∑ k, a r k x1 * a s k y1 * star (a r k x2 * a s k y2) * (u x2 * v y2)
                  = ∑ x2, ∑ k, ∑ y2, a r k x1 * a s k y1 * star (a r k x2 * a s k y2) * (u x2 * v y2) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ k, ∑ x2, ∑ y2, a r k x1 * a s k y1 * star (a r k x2 * a s k y2) * (u x2 * v y2) :=
                    Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun k _ => by
                    simp only [uc, vc]
                    conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]; simp only [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2 _ => by
                      simp only [star_mul']; ring
            simp_rw [hstep1, Finset.mul_sum]
            calc ∑ x1, ∑ y1, ∑ k, star (a r m x1 * a s n y1) * (a r k x1 * a s k y1 * (uc k * vc k))
                = ∑ x1, ∑ k, ∑ y1, star (a r m x1 * a s n y1) * (a r k x1 * a s k y1 * (uc k * vc k)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ k, ∑ x1, ∑ y1, star (a r m x1 * a s n y1) * (a r k x1 * a s k y1 * (uc k * vc k)) :=
                  Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun k _ => by
                  generalize uc k * vc k = c
                  calc ∑ x1 : Fin q, ∑ y1 : Fin q, star (a r m x1 * a s n y1) * (a r k x1 * a s k y1 * c)
                      = ∑ x1 : Fin q, (star (a r m x1) * a r k x1) *
                          ((∑ y1 : Fin q, star (a s n y1) * a s k y1) * c) :=
                        Finset.sum_congr rfl fun x1 _ => by
                          rw [Finset.sum_mul, Finset.mul_sum]
                          refine Finset.sum_congr rfl fun y1 _ => by simp only [star_mul']; ring
                    _ = (∑ x1 : Fin q, star (a r m x1) * a r k x1) *
                          (∑ y1 : Fin q, star (a s n y1) * a s k y1) * c := by
                        rw [← Finset.sum_mul, mul_assoc]
                    _ = _ := by rw [Finset.mul_sum]
        _ = 0 := Finset.sum_eq_zero fun k _ => by
            rw [ha_on r m k, ha_on s n k]
            by_cases hmk : m = k
            · subst hmk; simp [Ne.symm hmn]
            · simp [hmk]
    rw [hLHS_d, hRHS_d] at hdot
    exact hdot.symm
  have hex_u : ∃ m0 : Fin q, uc m0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hu; funext x; rw [hu_exp x]; exact Finset.sum_eq_zero fun m _ => by simp [hall m]
  have hex_v : ∃ n0 : Fin q, vc n0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hv; funext y; rw [hv_exp y]; exact Finset.sum_eq_zero fun n _ => by simp [hall n]
  rcases hex_u with ⟨m0, hm0⟩
  rcases hex_v with ⟨n0, hn0⟩
  have hmn_eq : m0 = n0 := by
    by_contra hne
    exact mul_ne_zero hm0 hn0 (hoff_uv m0 n0 hne)
  subst hmn_eq
  refine ⟨m0, uc m0, vc m0, ?_, ?_⟩
  · funext x
    rw [hu_exp x, Finset.sum_eq_single m0]
    · rfl
    · intro m _ hne
      have h0 : uc m = 0 := (mul_eq_zero.mp (hoff_uv m m0 hne)).resolve_right hn0
      simp [h0]
    · intro hm; exact absurd (Finset.mem_univ m0) hm
  · funext y
    rw [hv_exp y, Finset.sum_eq_single m0]
    · rfl
    · intro n _ hne
      have h0 : vc n = 0 := (mul_eq_zero.mp (hoff_uv m0 n hne.symm)).resolve_left hm0
      simp [h0]
    · intro hm; exact absurd (Finset.mem_univ m0) hm

/-- **Supplementary Lemma 10.5 (`lemma10_5_ghz_rigidity`)**:
Any 4-party pure state `|Ψ⟩` on `(ℂ^q)^{⊗ 4}` (`1 ≤ q`) whose 1-party and 2-party marginals all
have von Neumann entropy `log q` is locally unitarily equivalent to the canonical `q`-level 4-party
GHZ state, and every nonzero product vector in the support of any 2-party marginal `ρ_{r, s}`
(`r ≠ s`) is proportional to `|a^r_n⟩ ⊗ |a^s_n⟩`. -/
theorem lemma10_5_ghz_rigidity {q : ℕ} (hq : 0 < q)
    (Ψ : (Fin 4 → Fin q) → ℂ) (hΨ : IsUnitVec Ψ)
    (hS1 : ∀ i : Fin 4, vnEntropy (marginal (d := fun _ : Fin 4 => q) (pureDensity Ψ) {i}) = Real.log q)
    (hS2 : ∀ i j : Fin 4, i ≠ j →
      vnEntropy (marginal (d := fun _ : Fin 4 => q) (pureDensity Ψ) {i, j}) = Real.log q) :
    ∃ a : Fin 4 → Fin q → Fin q → ℂ,
      (∀ r : Fin 4, ∀ m n : Fin q,
        ∑ x : Fin q, star (a r m x) * a r n x = if m = n then 1 else 0) ∧
      (∀ x : Fin 4 → Fin q,
        Ψ x = (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ n : Fin q, a 0 n (x 0) * a 1 n (x 1) * a 2 n (x 2) * a 3 n (x 3)) ∧
      (∀ r s : Fin 4, r ≠ s → ∀ u v : Fin q → ℂ, u ≠ 0 → v ≠ 0 →
        ((q : ℂ) • rho2 Ψ r s) *ᵥ (fun p : Fin q × Fin q => u p.1 * v p.2) =
          (fun p : Fin q × Fin q => u p.1 * v p.2) →
        ∃ n : Fin q, ∃ α β : ℂ, u = α • a r n ∧ v = β • a s n) := by
  have hS1' : ∀ i : Fin 4, vnEntropy (rho1 Ψ i) = Real.log q := by
    intro i
    have hre := rho1_eq_reindex_marginal Ψ i
    dsimp only at hre
    rw [hre, vnEntropy_reindex]
    exact hS1 i
  have hS2' : ∀ i j : Fin 4, i ≠ j → vnEntropy (rho2 Ψ i j) = Real.log q := by
    intro i j hij
    have hre := rho2_eq_reindex_marginal Ψ hij
    dsimp only at hre
    rw [hre, vnEntropy_reindex]
    exact hS2 i j hij
  rcases ghz_intertwine_and_comm hq Ψ hΨ hS1' hS2' with ⟨hPm_prop, hT_comm⟩
  rcases ghz_transfer_pure_bases hq Ψ hΨ hPm_prop hT_comm with ⟨a_raw, ha_raw_on, hQ_eq⟩
  rcases ghz_state_expansion hq Ψ a_raw ha_raw_on hQ_eq with ⟨a, ha_on, hΨ_ghz⟩
  exact ⟨a, ha_on, hΨ_ghz, ghz_prod_vec_unique hq Ψ a ha_on hΨ_ghz⟩

end Lemma10_5

end M1Lean.Quantum
