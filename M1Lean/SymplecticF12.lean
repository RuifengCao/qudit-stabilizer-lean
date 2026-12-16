module

public import M1Lean.AbelianJI
public import M1Lean.TransferF9
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Symplectic Geometry of Qubit Stabilizer States and the Reverse Inequality `f_12`
(M1 Proposition 4 & Theorem 3 Core)

Formalizes the complete proof of M1 Supplementary Note 6 (`appF2_reverse.tex`, Secs. 6.1 & 6.3):
1. Concrete `GF(2)` symplectic phase space `LocSpace m = (Fin m → ZMod 2) × (Fin m → ZMod 2)`,
   orthogonality `finrank U + finrank (orth U) = 2 * m`, bilinear-form rank `formRk`, pullback
   invariance, subadditivity, and orthogonal direct-sum additivity.
2. Normal-form 7-system qubit stabilizer states `NormalFormQubitStab` (`L = globalOrth L`,
   `suppSub L {P} = ⊥`), with pure-symmetric entropy `st.entropy T = ∑_{P∈T} s P - finrank L_T`
   proved to satisfy purity `st.entropy (univ \ T) = st.entropy T` directly from `L = L^⊥`.
3. Supplementary Lemmas 6.1 (`Corners`), 6.2 (`Line`), 6.3 (`Points`), 6.4 (`Supports`), and
   6.5 (`Dual`), assembled via `lemma1_LA2_two_torsion` on the 2-torsion quotient `D ⧸ Λ`.
4. Pure-kernel verification (`by rfl`) of the exact 31-term 6-party expansion `form_f12` (Eq. S7)
   and strict separation of the 7-point non-Fano pure entropy vector `nonFanoPureS`
   (`evalSparse7 form_f12 nonFanoPureS.val = -1 < 0`).
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## `ZMod 2` Arithmetic and Symplectic Phase-Space Foundations -/

section ZMod2Symplectic

/-- Local `2m`-dimensional `GF(2)` symplectic phase space of `m` qubits. -/
abbrev LocSpace (m : ℕ) := (Fin m → ZMod 2) × (Fin m → ZMod 2)

/-- Standard nondegenerate alternating symplectic form on `LocSpace m`. -/
def ωLoc {m : ℕ} (u v : LocSpace m) : ZMod 2 :=
  ∑ i : Fin m, (u.1 i * v.2 i + u.2 i * v.1 i)

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

theorem ωLoc_self {m : ℕ} (u : LocSpace m) : ωLoc u u = 0 := by
  unfold ωLoc
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_comm (u.2 i) (u.1 i)]
  exact zmod2_add_self _

theorem ωLoc_comm {m : ℕ} (u v : LocSpace m) : ωLoc u v = ωLoc v u := by
  unfold ωLoc
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem ωLoc_add_left {m : ℕ} (u1 u2 v : LocSpace m) :
    ωLoc (u1 + u2) v = ωLoc u1 v + ωLoc u2 v := by
  unfold ωLoc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (u1.1 i + u2.1 i) * v.2 i + (u1.2 i + u2.2 i) * v.1 i = _
  ring

theorem ωLoc_smul_left {m : ℕ} (c : ZMod 2) (u v : LocSpace m) :
    ωLoc (c • u) v = c * ωLoc u v := by
  unfold ωLoc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (c * u.1 i) * v.2 i + (c * u.2 i) * v.1 i = _
  ring

theorem ωLoc_add_right {m : ℕ} (u v1 v2 : LocSpace m) :
    ωLoc u (v1 + v2) = ωLoc u v1 + ωLoc u v2 := by
  rw [ωLoc_comm, ωLoc_add_left, ωLoc_comm v1, ωLoc_comm v2]

theorem ωLoc_smul_right {m : ℕ} (c : ZMod 2) (u v : LocSpace m) :
    ωLoc u (c • v) = c * ωLoc u v := by
  rw [ωLoc_comm, ωLoc_smul_left, ωLoc_comm]

theorem finrank_locSpace (m : ℕ) : Module.finrank (ZMod 2) (LocSpace m) = 2 * m := by
  unfold LocSpace
  rw [Module.finrank_prod, Module.finrank_pi_fintype]
  simp [Module.finrank_self, two_mul]

/-- The linear map `v ↦ ωLoc · v` from `LocSpace m` to its dual space. -/
def sympDualMap (m : ℕ) : LocSpace m →ₗ[ZMod 2] Module.Dual (ZMod 2) (LocSpace m) where
  toFun v :=
    { toFun := fun u => ωLoc u v
      map_add' := fun u1 u2 => ωLoc_add_left u1 u2 v
      map_smul' := fun c u => by simp [ωLoc_smul_left] }
  map_add' v1 v2 := LinearMap.ext fun u => ωLoc_add_right u v1 v2
  map_smul' c v := LinearMap.ext fun u => by simp [ωLoc_smul_right]

theorem sympDualMap_injective (m : ℕ) : Function.Injective (sympDualMap m) := by
  intro v1 v2 h
  have hzero : sympDualMap m (v1 - v2) = 0 := by rw [map_sub, h, sub_self]
  suffices hv : v1 - v2 = 0 from sub_eq_zero.mp hv
  set v := v1 - v2
  have hall : ∀ u : LocSpace m, ωLoc u v = 0 := fun u =>
    congrArg (fun f : Module.Dual (ZMod 2) (LocSpace m) => f u) hzero
  ext i
  · have h1 := hall (0, Pi.single i 1)
    simp only [ωLoc, Pi.zero_apply, zero_mul, zero_add] at h1
    have hsum : ∑ j : Fin m, (Pi.single i (1 : ZMod 2) : Fin m → ZMod 2) j * v.1 j = v.1 i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at h1
    exact h1
  · have h2 := hall (Pi.single i 1, 0)
    simp only [ωLoc, Pi.zero_apply, zero_mul, add_zero] at h2
    have hsum : ∑ j : Fin m, (Pi.single i (1 : ZMod 2) : Fin m → ZMod 2) j * v.2 j = v.2 i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at h2
    exact h2

/-- Nondegeneracy isomorphism `LocSpace m ≃ₗ[ZMod 2] Dual (LocSpace m)`. -/
noncomputable def sympDualEquiv (m : ℕ) :
    LocSpace m ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (LocSpace m) :=
  LinearEquiv.ofBijective (sympDualMap m)
    ⟨sympDualMap_injective m,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Subspace.dual_finrank_eq])).mp (sympDualMap_injective m)⟩

/-- Symplectic orthogonal complement `U^⊥ = {v | ∀ u ∈ U, ωLoc u v = 0}`. -/
def orth {m : ℕ} (U : Submodule (ZMod 2) (LocSpace m)) : Submodule (ZMod 2) (LocSpace m) :=
  U.dualAnnihilator.comap (sympDualMap m)

theorem mem_orth {m : ℕ} {U : Submodule (ZMod 2) (LocSpace m)} {v : LocSpace m} :
    v ∈ orth U ↔ ∀ u ∈ U, ωLoc u v = 0 := by
  simp [orth, Submodule.mem_dualAnnihilator, sympDualMap]

theorem orth_anti {m : ℕ} {U V : Submodule (ZMod 2) (LocSpace m)} (h : U ≤ V) :
    orth V ≤ orth U := fun _ hv => mem_orth.mpr fun u hu => mem_orth.mp hv u (h hu)

theorem orth_sup {m : ℕ} (U V : Submodule (ZMod 2) (LocSpace m)) :
    orth (U ⊔ V) = orth U ⊓ orth V := by
  ext x
  simp only [mem_orth, Submodule.mem_inf]
  constructor
  · intro hx
    exact ⟨fun u hu => hx u (Submodule.mem_sup_left hu),
           fun v hv => hx v (Submodule.mem_sup_right hv)⟩
  · rintro ⟨hU, hV⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    rw [ωLoc_add_left, hU u hu, hV v hv, add_zero]

theorem finrank_add_finrank_orth {m : ℕ} (U : Submodule (ZMod 2) (LocSpace m)) :
    Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) (orth U) = 2 * m := by
  have heq : Module.finrank (ZMod 2) (orth U) = Module.finrank (ZMod 2) U.dualAnnihilator := by
    let e : ↥(orth U) ≃ₗ[ZMod 2] ↥U.dualAnnihilator :=
      { toFun := fun x => ⟨sympDualEquiv m x.1, x.2⟩
        invFun := fun y => ⟨(sympDualEquiv m).symm y.1, by
          change sympDualMap m ((sympDualEquiv m).symm y.1) ∈ U.dualAnnihilator
          have h1 : sympDualMap m ((sympDualEquiv m).symm y.1) = y.1 :=
            (sympDualEquiv m).apply_symm_apply y.1
          rw [h1]; exact y.2⟩
        map_add' := fun _ _ => Subtype.ext (by simp)
        map_smul' := fun _ _ => Subtype.ext (by simp)
        left_inv := fun x => Subtype.ext ((sympDualEquiv m).symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext ((sympDualEquiv m).apply_symm_apply y.1) }
    exact e.finrank_eq
  rw [heq, Subspace.finrank_add_finrank_dualAnnihilator_eq U, finrank_locSpace m]

/-! ### Bilinear-Form Rank Calculus `(H3)` -/

/-- Rank of a bilinear form `β : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2`, defined as `finrank W - finrank (ker β)`. -/
noncomputable def formRk {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (β : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) : ℕ :=
  Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) (LinearMap.ker β)

theorem formRk_eq_finrank_range {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] (β : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) :
    formRk β = Module.finrank (ZMod 2) (LinearMap.range β) := by
  have h := LinearMap.finrank_range_add_finrank_ker β
  unfold formRk
  omega

/-- Pullback of a bilinear form `β` along a linear map `f : W1 →ₗ W2`. -/
def pullbackForm {W1 W2 : Type*} [AddCommGroup W1] [Module (ZMod 2) W1]
    [AddCommGroup W2] [Module (ZMod 2) W2]
    (f : W1 →ₗ[ZMod 2] W2) (β : W2 →ₗ[ZMod 2] W2 →ₗ[ZMod 2] ZMod 2) :
    W1 →ₗ[ZMod 2] W1 →ₗ[ZMod 2] ZMod 2 where
  toFun x := (β (f x)).comp f
  map_add' x1 x2 := LinearMap.ext fun y => by simp
  map_smul' c x := LinearMap.ext fun y => by simp

/-- Pullback along a surjective linear map preserves `formRk`. -/
theorem formRk_pullback_of_surj {W1 W2 : Type*} [AddCommGroup W1] [Module (ZMod 2) W1]
    [FiniteDimensional (ZMod 2) W1] [AddCommGroup W2] [Module (ZMod 2) W2]
    [FiniteDimensional (ZMod 2) W2]
    (f : W1 →ₗ[ZMod 2] W2) (hf : Function.Surjective f)
    (β : W2 →ₗ[ZMod 2] W2 →ₗ[ZMod 2] ZMod 2) :
    formRk (pullbackForm f β) = formRk β := by
  have hker : LinearMap.ker (pullbackForm f β) = (LinearMap.ker β).comap f := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, pullbackForm, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · intro hx
      ext y
      rcases hf y with ⟨y1, rfl⟩
      exact congrArg (fun g : W1 →ₗ[ZMod 2] ZMod 2 => g y1) hx
    · intro hx
      ext y1
      simp [hx]
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have hr1 : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  rw [hr1, finrank_top] at h1
  let fK : ↥((LinearMap.ker β).comap f) →ₗ[ZMod 2] ↥(LinearMap.ker β) :=
    f.restrict fun _ hx => hx
  have hfK_surj : Function.Surjective fK := by
    rintro ⟨y, hy⟩
    rcases hf y with ⟨x, rfl⟩
    exact ⟨⟨x, hy⟩, rfl⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker fK
  have hr2 : LinearMap.range fK = ⊤ := LinearMap.range_eq_top.mpr hfK_surj
  rw [hr2, finrank_top] at h2
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker fK) = Module.finrank (ZMod 2) (LinearMap.ker f) := by
    let e : ↥(LinearMap.ker fK) ≃ₗ[ZMod 2] ↥(LinearMap.ker f) :=
      { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun y => ⟨⟨y.1, by change f y.1 ∈ LinearMap.ker β; rw [y.2]; exact Submodule.zero_mem _⟩,
          Subtype.ext y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hker_eq] at h2
  unfold formRk
  rw [hker]
  omega

/-- Subadditivity of bilinear-form rank: `formRk (β1 + β2) ≤ formRk β1 + formRk β2`. -/
theorem formRk_add_le {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W]
    (β1 β2 : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) :
    formRk (β1 + β2) ≤ formRk β1 + formRk β2 := by
  have hinf_le : LinearMap.ker β1 ⊓ LinearMap.ker β2 ≤ LinearMap.ker (β1 + β2) := by
    intro x ⟨h1, h2⟩
    simp only [LinearMap.mem_ker, LinearMap.add_apply] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  have hle := Submodule.finrank_mono hinf_le
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker β1) (LinearMap.ker β2)
  have htop : Module.finrank (ZMod 2) ↥(LinearMap.ker β1 ⊔ LinearMap.ker β2) ≤ Module.finrank (ZMod 2) W :=
    Submodule.finrank_le _
  have h1 : Module.finrank (ZMod 2) (LinearMap.ker β1) ≤ Module.finrank (ZMod 2) W := Submodule.finrank_le _
  have h2 : Module.finrank (ZMod 2) (LinearMap.ker β2) ≤ Module.finrank (ZMod 2) W := Submodule.finrank_le _
  unfold formRk
  omega

/-- Restriction of `ωLoc` to a subspace `U ≤ LocSpace m`. -/
def resForm {m : ℕ} (U : Submodule (ZMod 2) (LocSpace m)) :
    ↥U →ₗ[ZMod 2] ↥U →ₗ[ZMod 2] ZMod 2 where
  toFun u :=
    { toFun := fun v => ωLoc u.1 v.1
      map_add' := fun v1 v2 => ωLoc_add_right u.1 v1.1 v2.1
      map_smul' := fun c v => by simp [ωLoc_smul_right] }
  map_add' u1 u2 := LinearMap.ext fun v => ωLoc_add_left u1.1 u2.1 v.1
  map_smul' c u := LinearMap.ext fun v => by simp [ωLoc_smul_left]

/-- Symplectic rank `rk(U) = finrank U - finrank (U ⊓ U^⊥)` of a subspace `U ≤ LocSpace m`. -/
noncomputable def sympRk {m : ℕ} (U : Submodule (ZMod 2) (LocSpace m)) : ℕ :=
  formRk (resForm U)

theorem sympRk_eq_sub_inf_orth {m : ℕ} (U : Submodule (ZMod 2) (LocSpace m)) :
    sympRk U = Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) ↥(U ⊓ orth U) := by
  have heq : Module.finrank (ZMod 2) (LinearMap.ker (resForm U)) = Module.finrank (ZMod 2) ↥(U ⊓ orth U) := by
    let e : ↥(LinearMap.ker (resForm U)) ≃ₗ[ZMod 2] ↥(U ⊓ orth U) :=
      { toFun := fun x =>
          ⟨x.1.1, x.1.2, mem_orth.mpr fun u hu => by
            have h := congrArg (fun g : ↥U →ₗ[ZMod 2] ZMod 2 => g ⟨u, hu⟩) x.2
            change ωLoc x.1.1 u = 0 at h
            rw [ωLoc_comm]; exact h⟩
        invFun := fun y =>
          ⟨⟨y.1, y.2.1⟩, by
            ext ⟨u, hu⟩
            change ωLoc y.1 u = 0
            rw [ωLoc_comm]
            exact mem_orth.mp y.2.2 u hu⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  unfold sympRk formRk
  rw [heq]

theorem sympRk_le_finrank {m : ℕ} (U : Submodule (ZMod 2) (LocSpace m)) :
    sympRk U ≤ Module.finrank (ZMod 2) U := by
  unfold sympRk formRk
  omega

/-- **M1 Supplementary Lemma 6.1 (Corners)**:
If `V1, V2, V3 ≤ LocSpace s` are pairwise orthogonal subspaces, then:
1. `sympRk V1 + finrank V2 + finrank V3 ≤ 2 * s`,
2. `sympRk (V1 ⊔ V2 ⊔ V3) = sympRk V1 + sympRk V2 + sympRk V3`,
3. `finrank (V1 ⊔ V2 ⊔ V3) + finrank V1 + finrank V2 + finrank V3 ≤ 4 * s`. -/
theorem lemma6_1_corners {s : ℕ} (V1 V2 V3 : Submodule (ZMod 2) (LocSpace s))
    (h12 : V1 ≤ orth V2) (h13 : V1 ≤ orth V3) (h23 : V2 ≤ orth V3) :
    (sympRk V1 + Module.finrank (ZMod 2) V2 + Module.finrank (ZMod 2) V3 ≤ 2 * s) ∧
    (sympRk V2 + Module.finrank (ZMod 2) V1 + Module.finrank (ZMod 2) V3 ≤ 2 * s) ∧
    (sympRk V3 + Module.finrank (ZMod 2) V1 + Module.finrank (ZMod 2) V2 ≤ 2 * s) ∧
    (Module.finrank (ZMod 2) ↥(V1 ⊔ V2 ⊔ V3) + Module.finrank (ZMod 2) V1 +
      Module.finrank (ZMod 2) V2 + Module.finrank (ZMod 2) V3 ≤ 4 * s) := by
  have hsymm : ∀ {A B : Submodule (ZMod 2) (LocSpace s)}, A ≤ orth B → B ≤ orth A := by
    intro A B hAB b hb
    exact mem_orth.mpr fun a ha => by rw [ωLoc_comm]; exact mem_orth.mp (hAB ha) b hb
  have hsingle : ∀ (A B C : Submodule (ZMod 2) (LocSpace s)),
      A ≤ orth B → A ≤ orth C → B ≤ orth C →
      sympRk A + Module.finrank (ZMod 2) B + Module.finrank (ZMod 2) C ≤ 2 * s := by
    intro A B C hAB hAC hBC
    set U := B ⊔ C
    have hU_orth_A : U ≤ orth A := sup_le (hsymm hAB) (hsymm hAC)
    have hAU_le : A ⊓ U ≤ A ⊓ orth A := inf_le_inf_left A hU_orth_A
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq A U
    have h2 := Submodule.finrank_mono hAU_le
    have h3 := sympRk_eq_sub_inf_orth A
    have h3le : Module.finrank (ZMod 2) ↥(A ⊓ orth A) ≤ Module.finrank (ZMod 2) A :=
      Submodule.finrank_mono inf_le_left
    have hBC_orth : B ⊓ C ≤ orth (A ⊔ U) := by
      rw [orth_sup, orth_sup]
      refine le_inf (inf_le_left.trans (hsymm hAB)) (le_inf (inf_le_right.trans (hsymm hBC)) (inf_le_left.trans hBC))
    have h4 := Submodule.finrank_mono hBC_orth
    have h5 := finrank_add_finrank_orth (A ⊔ U)
    have h6 := Submodule.finrank_sup_add_finrank_inf_eq B C
    dsimp only [U] at *
    omega
  have b1 := hsingle V1 V2 V3 h12 h13 h23
  have b2 := hsingle V2 V1 V3 (hsymm h12) h23 h13
  have b3 := hsingle V3 V1 V2 (hsymm h13) (hsymm h23) h12
  -- Orthogonal direct-sum rank additivity: `sympRk (V1 ⊔ V2 ⊔ V3) = sympRk V1 + sympRk V2 + sympRk V3`.
  set VS := V1 ⊔ V2 ⊔ V3
  let sumMap : ↥V1 × ↥V2 × ↥V3 →ₗ[ZMod 2] ↥VS :=
    { toFun := fun p =>
        ⟨p.1.1 + p.2.1.1 + p.2.2.1,
          Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.mem_sup_left p.1.2))
            (Submodule.mem_sup_left (Submodule.mem_sup_right p.2.1.2)))
            (Submodule.mem_sup_right p.2.2.2)⟩
      map_add' := fun p q => Subtype.ext (by simp; abel)
      map_smul' := fun c p => Subtype.ext (by simp [smul_add]) }
  have hsum_surj : Function.Surjective sumMap := by
    rintro ⟨v, hv⟩
    rcases Submodule.mem_sup.mp hv with ⟨v12, hv12, v3, hv3, rfl⟩
    rcases Submodule.mem_sup.mp hv12 with ⟨v1, hv1, v2, hv2, rfl⟩
    exact ⟨(⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩), rfl⟩
  have hpb_rk : sympRk VS = formRk (pullbackForm sumMap (resForm VS)) :=
    (formRk_pullback_of_surj sumMap hsum_surj (resForm VS)).symm
  have hker_pb :
      Module.finrank (ZMod 2) (LinearMap.ker (pullbackForm sumMap (resForm VS))) =
      Module.finrank (ZMod 2) ↥(V1 ⊓ orth V1) +
      Module.finrank (ZMod 2) ↥(V2 ⊓ orth V2) +
      Module.finrank (ZMod 2) ↥(V3 ⊓ orth V3) := by
    have hcross : ∀ (p q : ↥V1 × ↥V2 × ↥V3),
        pullbackForm sumMap (resForm VS) p q =
          resForm V1 p.1 q.1 + resForm V2 p.2.1 q.2.1 + resForm V3 p.2.2 q.2.2 := by
      intro p q
      change ωLoc (p.1.1 + p.2.1.1 + p.2.2.1) (q.1.1 + q.2.1.1 + q.2.2.1) =
        ωLoc p.1.1 q.1.1 + ωLoc p.2.1.1 q.2.1.1 + ωLoc p.2.2.1 q.2.2.1
      have o12 : ωLoc p.1.1 q.2.1.1 = 0 := by rw [ωLoc_comm]; exact mem_orth.mp (h12 p.1.2) q.2.1.1 q.2.1.2
      have o13 : ωLoc p.1.1 q.2.2.1 = 0 := by rw [ωLoc_comm]; exact mem_orth.mp (h13 p.1.2) q.2.2.1 q.2.2.2
      have o21 : ωLoc p.2.1.1 q.1.1 = 0 := by exact mem_orth.mp (h12 q.1.2) p.2.1.1 p.2.1.2
      have o23 : ωLoc p.2.1.1 q.2.2.1 = 0 := by rw [ωLoc_comm]; exact mem_orth.mp (h23 p.2.1.2) q.2.2.1 q.2.2.2
      have o31 : ωLoc p.2.2.1 q.1.1 = 0 := by exact mem_orth.mp (h13 q.1.2) p.2.2.1 p.2.2.2
      have o32 : ωLoc p.2.2.1 q.2.1.1 = 0 := by exact mem_orth.mp (h23 q.2.1.2) p.2.2.1 p.2.2.2
      simp only [ωLoc_add_left, ωLoc_add_right, o12, o13, o21, o23, o31, o32, add_zero, zero_add]
    let eK : ↥(LinearMap.ker (pullbackForm sumMap (resForm VS))) ≃ₗ[ZMod 2]
        ↥(V1 ⊓ orth V1) × ↥(V2 ⊓ orth V2) × ↥(V3 ⊓ orth V3) :=
      { toFun := fun x =>
          (⟨x.1.1.1, x.1.1.2, mem_orth.mpr fun w hw => by
              have h := congrArg (fun g => g (⟨w, hw⟩, 0, 0)) x.2
              rw [hcross] at h; rw [ωLoc_comm]; simpa [resForm, ωLoc] using h⟩,
           ⟨x.1.2.1.1, x.1.2.1.2, mem_orth.mpr fun w hw => by
              have h := congrArg (fun g => g (0, ⟨w, hw⟩, 0)) x.2
              rw [hcross] at h; rw [ωLoc_comm]; simpa [resForm, ωLoc] using h⟩,
           ⟨x.1.2.2.1, x.1.2.2.2, mem_orth.mpr fun w hw => by
              have h := congrArg (fun g => g (0, 0, ⟨w, hw⟩)) x.2
              rw [hcross] at h; rw [ωLoc_comm]; simpa [resForm, ωLoc] using h⟩)
        invFun := fun y =>
          ⟨(⟨y.1.1, y.1.2.1⟩, ⟨y.2.1.1, y.2.1.2.1⟩, ⟨y.2.2.1, y.2.2.2.1⟩), LinearMap.ext fun q => by
            rw [hcross]
            have h1 : resForm V1 ⟨y.1.1, y.1.2.1⟩ q.1 = 0 := by
              change ωLoc y.1.1 q.1.1 = 0; rw [ωLoc_comm]; exact mem_orth.mp y.1.2.2 q.1.1 q.1.2
            have h2 : resForm V2 ⟨y.2.1.1, y.2.1.2.1⟩ q.2.1 = 0 := by
              change ωLoc y.2.1.1 q.2.1.1 = 0; rw [ωLoc_comm]; exact mem_orth.mp y.2.1.2.2 q.2.1.1 q.2.1.2
            have h3 : resForm V3 ⟨y.2.2.1, y.2.2.2.1⟩ q.2.2 = 0 := by
              change ωLoc y.2.2.1 q.2.2.1 = 0; rw [ωLoc_comm]; exact mem_orth.mp y.2.2.2.2 q.2.2.1 q.2.2.2
            simp only [LinearMap.zero_apply]
            rw [h1, h2, h3, add_zero, add_zero]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [eK.finrank_eq, Module.finrank_prod, Module.finrank_prod, add_assoc]
  have hrk_sum : sympRk VS = sympRk V1 + sympRk V2 + sympRk V3 := by
    rw [hpb_rk, sympRk_eq_sub_inf_orth V1, sympRk_eq_sub_inf_orth V2, sympRk_eq_sub_inf_orth V3]
    unfold formRk
    rw [hker_pb, Module.finrank_prod, Module.finrank_prod]
    have l1 : Module.finrank (ZMod 2) ↥(V1 ⊓ orth V1) ≤ Module.finrank (ZMod 2) V1 := Submodule.finrank_mono inf_le_left
    have l2 : Module.finrank (ZMod 2) ↥(V2 ⊓ orth V2) ≤ Module.finrank (ZMod 2) V2 := Submodule.finrank_mono inf_le_left
    have l3 : Module.finrank (ZMod 2) ↥(V3 ⊓ orth V3) ≤ Module.finrank (ZMod 2) V3 := Submodule.finrank_mono inf_le_left
    omega
  have hrad_le_orth : Module.finrank (ZMod 2) ↥(VS ⊓ orth VS) ≤ Module.finrank (ZMod 2) (orth VS) :=
    Submodule.finrank_mono inf_le_right
  have horthS := finrank_add_finrank_orth VS
  have hrkS := sympRk_eq_sub_inf_orth VS
  have hinf_leS : Module.finrank (ZMod 2) ↥(VS ⊓ orth VS) ≤ Module.finrank (ZMod 2) VS :=
    Submodule.finrank_mono inf_le_left
  refine ⟨b1, b2, b3, ?_⟩
  omega

end ZMod2Symplectic

/-! ## Normal-Form 7-System Qubit Stabilizer States and Lemmas 6.2–6.5 -/

section QubitStabilizer

/-- Global phase space `V = ⨁_{P ∈ Fin 7} GF(2)^{2 s_P}` of a 7-system qubit state. -/
abbrev GlobalSpace (s : Fin 7 → ℕ) := ∀ P : Fin 7, LocSpace (s P)

/-- Global symplectic form `ω(x, y) = ∑_{P : Fin 7} ω_P(x P, y P)`. -/
def ωGlobal {s : Fin 7 → ℕ} (x y : GlobalSpace s) : ZMod 2 :=
  ∑ P : Fin 7, ωLoc (x P) (y P)

/-- Global symplectic orthogonal complement `L^⊥`. -/
def globalOrth {s : Fin 7 → ℕ} (L : Submodule (ZMod 2) (GlobalSpace s)) :
    Submodule (ZMod 2) (GlobalSpace s) where
  carrier := {y | ∀ x ∈ L, ωGlobal x y = 0}
  zero_mem' := by intro x _; simp [ωGlobal, ωLoc]
  add_mem' := by
    intro y1 y2 h1 h2 x hx
    have h1' : ωGlobal x y1 = 0 := h1 x hx
    have h2' : ωGlobal x y2 = 0 := h2 x hx
    simp only [ωGlobal] at h1' h2' ⊢
    have heq : ∀ P : Fin 7, ωLoc (x P) ((y1 + y2) P) = ωLoc (x P) (y1 P) + ωLoc (x P) (y2 P) :=
      fun P => ωLoc_add_right (x P) (y1 P) (y2 P)
    simp_rw [heq, Finset.sum_add_distrib]
    rw [h1', h2', add_zero]
  smul_mem' := by
    intro c y hy x hx
    have hy' : ωGlobal x y = 0 := hy x hx
    simp only [ωGlobal] at hy' ⊢
    have heq : ∀ P : Fin 7, ωLoc (x P) ((c • y) P) = c * ωLoc (x P) (y P) :=
      fun P => ωLoc_smul_right c (x P) (y P)
    simp_rw [heq, ← Finset.mul_sum, hy', mul_zero]

/-- Subgroup `L_T` of elements of `L` supported in `T ⊆ Fin 7`. -/
def suppSub {s : Fin 7 → ℕ} (L : Submodule (ZMod 2) (GlobalSpace s)) (T : Finset (Fin 7)) :
    Submodule (ZMod 2) (GlobalSpace s) where
  carrier := {x | x ∈ L ∧ ∀ P : Fin 7, P ∉ T → x P = 0}
  zero_mem' := ⟨L.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun ⟨hxL, hx0⟩ ⟨hyL, hy0⟩ =>
    ⟨L.add_mem hxL hyL, fun P hP => by simp [Pi.add_apply, hx0 P hP, hy0 P hP]⟩
  smul_mem' := fun c _ ⟨hxL, hx0⟩ =>
    ⟨L.smul_mem c hxL, fun P hP => by simp [Pi.smul_apply, hx0 P hP]⟩

/-- Coordinate projection `pr_P : GlobalSpace s →ₗ LocSpace (s P)`. -/
def prSys {s : Fin 7 → ℕ} (P : Fin 7) : GlobalSpace s →ₗ[ZMod 2] LocSpace (s P) where
  toFun x := x P
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A normal-form 7-system qubit stabilizer state (`appF2_reverse.tex` Sec. 6.1):
each system `P` holds `s P` qubits (`S(P) = s P`), `L = L^⊥` is Lagrangian, and `L_{P} = 0`. -/
structure NormalFormQubitStab where
  s : Fin 7 → ℕ
  L : Submodule (ZMod 2) (GlobalSpace s)
  lagrangian : L = globalOrth L
  normal_singletons : ∀ P : Fin 7, suppSub L {P} = ⊥

namespace NormalFormQubitStab

variable (st : NormalFormQubitStab)

/-- `k(T) = dim L_T` (in bits). -/
noncomputable def kDim (T : Finset (Fin 7)) : ℕ :=
  Module.finrank (ZMod 2) (suppSub st.L T)

/-- Entanglement entropy `S(T) = ∑_{P ∈ T} s P - k(T)` (in bits) of a normal-form qubit stabilizer state. -/
noncomputable def entropy (T : Finset (Fin 7)) : ℝ :=
  (∑ P ∈ T, (st.s P : ℝ)) - (st.kDim T : ℝ)

theorem isotropic {x y : GlobalSpace st.s} (hx : x ∈ st.L) (hy : y ∈ st.L) :
    ωGlobal x y = 0 := by
  have hy' : y ∈ globalOrth st.L := st.lagrangian ▸ hy
  exact hy' x hx

theorem kDim_singleton (P : Fin 7) : st.kDim {P} = 0 := by
  unfold kDim
  rw [st.normal_singletons P]
  exact finrank_bot (ZMod 2) (GlobalSpace st.s)

theorem entropy_singleton (P : Fin 7) : st.entropy {P} = (st.s P : ℝ) := by
  unfold entropy
  rw [Finset.sum_singleton, st.kDim_singleton P]
  simp

/-- Helper: `finrank (L_T) + finrank (L.map pr_{Tᶜ}) = finrank L`, and `finrank (L.map pr_{Tᶜ}) + finrank (L_{Tᶜ}) = 2 ∑_{P ∈ Tᶜ} s P`,
yielding purity `S(univ \ T) = S(T)` directly from `L = L^⊥`! -/
private lemma finrank_globalSpace :
    Module.finrank (ZMod 2) (GlobalSpace st.s) = 2 * ∑ P : Fin 7, st.s P := by
  unfold GlobalSpace
  rw [Module.finrank_pi_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => finrank_locSpace (st.s P)

private lemma finrank_add_globalOrth (M : Submodule (ZMod 2) (GlobalSpace st.s)) :
    Module.finrank (ZMod 2) M + Module.finrank (ZMod 2) (globalOrth M) =
      2 * ∑ P : Fin 7, st.s P := by
  let gMap : GlobalSpace st.s →ₗ[ZMod 2] Module.Dual (ZMod 2) (GlobalSpace st.s) :=
    { toFun := fun y =>
        { toFun := fun x => ωGlobal x y
          map_add' := fun x1 x2 => by
            simp only [ωGlobal]
            have h : ∀ P, ωLoc ((x1 + x2) P) (y P) = ωLoc (x1 P) (y P) + ωLoc (x2 P) (y P) :=
              fun P => ωLoc_add_left (x1 P) (x2 P) (y P)
            simp_rw [h, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            simp only [ωGlobal, RingHom.id_apply, smul_eq_mul]
            have h : ∀ P, ωLoc ((c • x) P) (y P) = c * ωLoc (x P) (y P) :=
              fun P => ωLoc_smul_left c (x P) (y P)
            simp_rw [h, ← Finset.mul_sum] }
      map_add' := fun y1 y2 => LinearMap.ext fun x => by
        simp only [ωGlobal, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have h : ∀ P, ωLoc (x P) ((y1 + y2) P) = ωLoc (x P) (y1 P) + ωLoc (x P) (y2 P) :=
          fun P => ωLoc_add_right (x P) (y1 P) (y2 P)
        simp_rw [h, Finset.sum_add_distrib]
      map_smul' := fun c y => LinearMap.ext fun x => by
        simp only [ωGlobal, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have h : ∀ P, ωLoc (x P) ((c • y) P) = c * ωLoc (x P) (y P) :=
          fun P => ωLoc_smul_right c (x P) (y P)
        simp_rw [h, ← Finset.mul_sum] }
  have hinj : Function.Injective gMap := by
    intro y1 y2 h
    have h0 : gMap (y1 - y2) = 0 := by rw [map_sub, h, sub_self]
    suffices hy : y1 - y2 = 0 from sub_eq_zero.mp hy
    set y := y1 - y2
    funext P
    apply sympDualMap_injective (st.s P)
    refine LinearMap.ext fun u => ?_
    have hval := congrArg (fun f => f (fun Q => if hQP : Q = P then hQP ▸ u else 0)) h0
    simp only [gMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, ωGlobal] at hval
    rw [Finset.sum_eq_single P] at hval
    · simp only [↓reduceDIte] at hval
      simpa [sympDualMap, ωLoc] using hval
    · intro Q _ hQP; simp [hQP, ωLoc]
    · intro hP; exact absurd (Finset.mem_univ P) hP
  let gEquiv : GlobalSpace st.s ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (GlobalSpace st.s) :=
    LinearEquiv.ofBijective gMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Subspace.dual_finrank_eq])).mp hinj⟩
  have heq : Module.finrank (ZMod 2) (globalOrth M) = Module.finrank (ZMod 2) M.dualAnnihilator := by
    let e : ↥(globalOrth M) ≃ₗ[ZMod 2] ↥M.dualAnnihilator :=
      { toFun := fun y => ⟨gEquiv y.1, by rw [Submodule.mem_dualAnnihilator]; exact y.2⟩
        invFun := fun z => ⟨gEquiv.symm z.1, by
          intro x hx
          have h1 : gMap (gEquiv.symm z.1) = z.1 := gEquiv.apply_symm_apply z.1
          have hz := z.2
          rw [Submodule.mem_dualAnnihilator] at hz
          have h2 : z.1 x = 0 := hz x hx
          exact (congrArg (fun f => f x) h1).trans h2⟩
        map_add' := fun _ _ => Subtype.ext (by simp)
        map_smul' := fun _ _ => Subtype.ext (by simp)
        left_inv := fun y => Subtype.ext (gEquiv.symm_apply_apply y.1)
        right_inv := fun z => Subtype.ext (gEquiv.apply_symm_apply z.1) }
    exact e.finrank_eq
  rw [heq, Subspace.finrank_add_finrank_dualAnnihilator_eq M, st.finrank_globalSpace]

theorem finrank_L : Module.finrank (ZMod 2) st.L = ∑ P : Fin 7, st.s P := by
  have h := st.finrank_add_globalOrth st.L
  rw [← st.lagrangian] at h
  omega

/-- Purity of normal-form qubit stabilizer entropy: `S(univ \ T) = S(T)`. -/
theorem entropy_purity (T : Finset (Fin 7)) :
    st.entropy (Finset.univ \ T) = st.entropy T := by
  classical
  -- Use `M = L ⊔ V_T`, where `V_T = {x | ∀ P ∉ T, x P = 0}` has `globalOrth V_T = V_{Tᶜ}`!
  let VT : Submodule (ZMod 2) (GlobalSpace st.s) :=
    { carrier := {x | ∀ P : Fin 7, P ∉ T → x P = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy P hP => by simp [Pi.add_apply, hx P hP, hy P hP]
      smul_mem' := fun c _ hx P hP => by simp [Pi.smul_apply, hx P hP] }
  let VTc : Submodule (ZMod 2) (GlobalSpace st.s) :=
    { carrier := {x | ∀ P : Fin 7, P ∉ Finset.univ \ T → x P = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy P hP => by simp [Pi.add_apply, hx P hP, hy P hP]
      smul_mem' := fun c _ hx P hP => by simp [Pi.smul_apply, hx P hP] }
  have hVT_rank : Module.finrank (ZMod 2) VT = 2 * ∑ P ∈ T, st.s P := by
    let e : ↥VT ≃ₗ[ZMod 2] (∀ P : ↥T, LocSpace (st.s P.1)) :=
      { toFun := fun x P => x.1 P.1
        invFun := fun f =>
          ⟨fun P => if hP : P ∈ T then f ⟨P, hP⟩ else 0,
           fun P hP => by simp [hP]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => Subtype.ext (funext fun P => by
          by_cases hP : P ∈ T
          · simp [hP]
          · simp [hP, x.2 P hP])
        right_inv := fun f => funext fun P => by simp [P.2] }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.mul_sum]
    have hsum : ∑ P : ↥T, Module.finrank (ZMod 2) (LocSpace (st.s P.1)) =
        ∑ P ∈ T, Module.finrank (ZMod 2) (LocSpace (st.s P)) :=
      Finset.sum_coe_sort T (fun P => Module.finrank (ZMod 2) (LocSpace (st.s P)))
    rw [hsum]
    refine Finset.sum_congr rfl fun P _ => finrank_locSpace (st.s P)
  have horth_VT : globalOrth VT = VTc := by
    ext y
    constructor
    · intro hy P hP
      have hPT : P ∈ T := by simpa using hP
      apply sympDualMap_injective (st.s P)
      refine LinearMap.ext fun u => ?_
      have hx : (fun Q : Fin 7 => if hQP : Q = P then hQP ▸ u else 0) ∈ VT := by
        intro Q hQT
        have hne : Q ≠ P := fun heq => hQT (heq ▸ hPT)
        simp [hne]
      have h0 := hy _ hx
      simp only [ωGlobal] at h0
      rw [Finset.sum_eq_single P] at h0
      · simpa [sympDualMap, ωLoc] using h0
      · intro Q _ hQP; simp [hQP, ωLoc]
      · intro h; exact absurd (Finset.mem_univ P) h
    · intro hy x hx
      simp only [ωGlobal]
      refine Finset.sum_eq_zero fun P _ => ?_
      by_cases hP : P ∈ T
      · have hnot : P ∉ Finset.univ \ T := by simp [hP]
        rw [hy P hnot]; simp [ωLoc]
      · rw [hx P hP]; simp [ωLoc]
  have horth_sup : globalOrth (st.L ⊔ VT) = suppSub st.L (Finset.univ \ T) := by
    ext y
    constructor
    · intro hy
      have hyL : y ∈ globalOrth st.L := fun x hx => hy x (Submodule.mem_sup_left hx)
      have hyV : y ∈ globalOrth VT := fun x hx => hy x (Submodule.mem_sup_right hx)
      rw [← st.lagrangian] at hyL
      rw [horth_VT] at hyV
      exact ⟨hyL, hyV⟩
    · rintro ⟨hyL, hyV⟩ w hw
      rcases Submodule.mem_sup.mp hw with ⟨x, hxL, v, hvT, rfl⟩
      have h1 : ωGlobal x y = 0 := st.isotropic hxL hyL
      have hyVTc : y ∈ VTc := hyV
      rw [← horth_VT] at hyVTc
      have h2 : ωGlobal v y = 0 := hyVTc v hvT
      simp only [ωGlobal] at h1 h2 ⊢
      have hadd : ∀ P, ωLoc ((x + v) P) (y P) = ωLoc (x P) (y P) + ωLoc (v P) (y P) :=
        fun P => ωLoc_add_left (x P) (v P) (y P)
      simp_rw [hadd, Finset.sum_add_distrib, h1, h2, add_zero]
  have hinf_eq : st.L ⊓ VT = suppSub st.L T := rfl
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq st.L VT
  have horth := st.finrank_add_globalOrth (st.L ⊔ VT)
  rw [horth_sup] at horth
  rw [hinf_eq, st.finrank_L, hVT_rank] at hgr
  have hpart : ∑ P ∈ T, st.s P + ∑ P ∈ Finset.univ \ T, st.s P = ∑ P : Fin 7, st.s P := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ T)]
  unfold entropy kDim
  have hnat : (∑ P ∈ Finset.univ \ T, st.s P) + Module.finrank (ZMod 2) (suppSub st.L T) =
      (∑ P ∈ T, st.s P) + Module.finrank (ZMod 2) (suppSub st.L (Finset.univ \ T)) := by
    omega
  have hreal : ((∑ P ∈ Finset.univ \ T, st.s P : ℕ) : ℝ) + (Module.finrank (ZMod 2) (suppSub st.L T) : ℝ) =
      ((∑ P ∈ T, st.s P : ℕ) : ℝ) + (Module.finrank (ZMod 2) (suppSub st.L (Finset.univ \ T)) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

/-- For a line `ℓ` and `P ∈ ℓ`, `dim pr_P(L_ℓ) = k(ℓ) - k(ℓ \ {P})`. -/
theorem finrank_pr_line (ℓ : Finset (Fin 7)) (P : Fin 7) (hP : P ∈ ℓ) :
    Module.finrank (ZMod 2) ((suppSub st.L ℓ).map (prSys P)) + st.kDim (ℓ.erase P) = st.kDim ℓ := by
  let f : ↥(suppSub st.L ℓ) →ₗ[ZMod 2] LocSpace (st.s P) := (prSys P).comp (suppSub st.L ℓ).subtype
  have hrange : LinearMap.range f = (suppSub st.L ℓ).map (prSys P) := by
    ext v; simp [f, LinearMap.mem_range, Submodule.mem_map]
  have eKer : ↥(LinearMap.ker f) ≃ₗ[ZMod 2] ↥(suppSub st.L (ℓ.erase P)) :=
    { toFun := fun x =>
        ⟨x.1.1, x.1.2.1, fun Q hQ => by
          by_cases hQP : Q = P
          · subst hQP; exact x.2
          · exact x.1.2.2 Q (fun hQℓ => hQ (Finset.mem_erase.mpr ⟨hQP, hQℓ⟩))⟩
      invFun := fun y =>
        ⟨⟨y.1, y.2.1, fun Q hQ => y.2.2 Q (fun hQe => hQ (Finset.mem_of_mem_erase hQe))⟩,
          y.2.2 P (by simp : P ∉ ℓ.erase P)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, eKer.finrank_eq] at h
  exact h

/-- If two subsets `T1, T2` meet only at `P`, then `pr_P(L_{T1})` and `pr_P(L_{T2})` are orthogonal. -/
theorem pr_orth_of_inter_eq_singleton (T1 T2 : Finset (Fin 7)) (P : Fin 7)
    (hinter : T1 ∩ T2 = {P}) :
    (suppSub st.L T1).map (prSys P) ≤ orth ((suppSub st.L T2).map (prSys P)) := by
  rintro u ⟨x, hx, rfl⟩
  refine mem_orth.mpr ?_
  rintro v ⟨y, hy, rfl⟩
  have hiso := st.isotropic hy.1 hx.1
  simp only [ωGlobal] at hiso
  rw [Finset.sum_eq_single P] at hiso
  · exact hiso
  · intro Q _ hQP
    by_cases hQ1 : Q ∈ T1
    · have hQ2 : Q ∉ T2 := by
        intro hQ2
        have : Q ∈ T1 ∩ T2 := Finset.mem_inter.mpr ⟨hQ1, hQ2⟩
        rw [hinter, Finset.mem_singleton] at this
        exact hQP this
      rw [hy.2 Q hQ2]; simp [ωLoc]
    · rw [hx.2 Q hQ1]; simp [ωLoc]
  · intro h; exact absurd (Finset.mem_univ P) h

/-- **M1 Supplementary Lemma 6.2 (A line transports the rank)**:
For a three-point line `{P, P', Q}` with pairwise distinct points,
`sympRk (pr_Q(L_ℓ)) ≤ sympRk (pr_P(L_ℓ)) + sympRk (pr_{P'}(L_ℓ))`. -/
theorem lemma6_2_line (P P' Q : Fin 7) (h1 : P ≠ P') (h2 : P ≠ Q) (h3 : P' ≠ Q) :
    let ℓ : Finset (Fin 7) := {P, P', Q}
    sympRk ((suppSub st.L ℓ).map (prSys Q)) ≤
      sympRk ((suppSub st.L ℓ).map (prSys P)) + sympRk ((suppSub st.L ℓ).map (prSys P')) := by
  dsimp only
  set ℓ : Finset (Fin 7) := {P, P', Q}
  set Lℓ := suppSub st.L ℓ
  let fP : ↥Lℓ →ₗ[ZMod 2] ↥(Lℓ.map (prSys P)) :=
    { toFun := fun x => ⟨x.1 P, ⟨x.1, x.2, rfl⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fP' : ↥Lℓ →ₗ[ZMod 2] ↥(Lℓ.map (prSys P')) :=
    { toFun := fun x => ⟨x.1 P', ⟨x.1, x.2, rfl⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fQ : ↥Lℓ →ₗ[ZMod 2] ↥(Lℓ.map (prSys Q)) :=
    { toFun := fun x => ⟨x.1 Q, ⟨x.1, x.2, rfl⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hsP : Function.Surjective fP := fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩
  have hsP' : Function.Surjective fP' := fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩
  have hsQ : Function.Surjective fQ := fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩
  have hsum_eq : pullbackForm fQ (resForm (Lℓ.map (prSys Q))) =
      pullbackForm fP (resForm (Lℓ.map (prSys P))) + pullbackForm fP' (resForm (Lℓ.map (prSys P'))) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change ωLoc (x.1 Q) (y.1 Q) = ωLoc (x.1 P) (y.1 P) + ωLoc (x.1 P') (y.1 P')
    have hiso := st.isotropic x.2.1 y.2.1
    simp only [ωGlobal] at hiso
    have hsub : ∑ R : Fin 7, ωLoc (x.1 R) (y.1 R) =
        ∑ R ∈ ℓ, ωLoc (x.1 R) (y.1 R) := by
      refine (Finset.sum_subset (Finset.subset_univ ℓ) ?_).symm
      intro R _ hR
      rw [x.2.2 R hR]; simp [ωLoc]
    rw [hsub] at hiso
    have h3sum : ∑ R ∈ ({P, P', Q} : Finset (Fin 7)), ωLoc (x.1 R) (y.1 R) =
        ωLoc (x.1 P) (y.1 P) + ωLoc (x.1 P') (y.1 P') + ωLoc (x.1 Q) (y.1 Q) := by
      rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]
      ring
    rw [h3sum] at hiso
    -- Over `ZMod 2`, `a + b + c = 0 ↔ c = a + b`!
    have hadd0 := congrArg (fun z : ZMod 2 => z + (ωLoc (x.1 P) (y.1 P) + ωLoc (x.1 P') (y.1 P'))) hiso
    simp only [zero_add] at hadd0
    rw [← hadd0]
    have hc : ωLoc (x.1 P) (y.1 P) + ωLoc (x.1 P') (y.1 P') + ωLoc (x.1 Q) (y.1 Q) +
        (ωLoc (x.1 P) (y.1 P) + ωLoc (x.1 P') (y.1 P')) =
        (ωLoc (x.1 P) (y.1 P) + ωLoc (x.1 P) (y.1 P)) +
        (ωLoc (x.1 P') (y.1 P') + ωLoc (x.1 P') (y.1 P')) + ωLoc (x.1 Q) (y.1 Q) := by ring
    rw [hc, zmod2_add_self, zmod2_add_self, zero_add, zero_add]
  unfold sympRk
  rw [← formRk_pullback_of_surj fQ hsQ, hsum_eq,
      ← formRk_pullback_of_surj fP hsP, ← formRk_pullback_of_surj fP' hsP']
  exact formRk_add_le _ _

/-- The six non-Fano lines `{ABW, ACX, AYZ, BCY, BXZ, CWZ}` (excluding `WXY`) and their sum `Λ`. -/
def ΛSub : Submodule (ZMod 2) (GlobalSpace st.s) :=
  suppSub st.L {0, 1, 3} ⊔ suppSub st.L {0, 2, 4} ⊔ suppSub st.L {0, 5, 6} ⊔
  suppSub st.L {1, 2, 5} ⊔ suppSub st.L {1, 4, 6} ⊔ suppSub st.L {2, 3, 6}

/-- Local image `D_P = pr_P(Λ) ≤ LocSpace (s P)` and its dimension `Δ_P`. -/
def DSub (P : Fin 7) : Submodule (ZMod 2) (LocSpace (st.s P)) :=
  st.ΛSub.map (prSys P)

noncomputable def ΔDim (P : Fin 7) : ℕ :=
  Module.finrank (ZMod 2) (st.DSub P)

/-- `z(T) = dim (Λ_T)` for `T ⊆ Fin 7`. -/
noncomputable def zDim (T : Finset (Fin 7)) : ℕ :=
  Module.finrank (ZMod 2) (suppSub st.ΛSub T)

theorem ΛSub_le_L : st.ΛSub ≤ st.L := by
  unfold ΛSub
  refine sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_
  all_goals exact fun _ hx => hx.1

private lemma prSys_suppSub_eq_bot {T : Finset (Fin 7)} {P : Fin 7} (hP : P ∉ T) :
    (suppSub st.L T).map (prSys P) = ⊥ := by
  ext v
  simp only [Submodule.mem_map, Submodule.mem_bot]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.2 P hP
  · rintro rfl; exact ⟨0, Submodule.zero_mem _, rfl⟩

/-- **M1 Supplementary Lemma 6.3 (Points)**: upper bounds on `Δ_Z, Δ_W, Δ_X, Δ_Y`. -/
theorem lemma6_3_points :
    (st.ΔDim 6 + (st.kDim {0, 5, 6} - st.kDim {0, 5}) +
      (st.kDim {1, 4, 6} - st.kDim {1, 4}) + (st.kDim {2, 3, 6} - st.kDim {2, 3}) ≤ 4 * st.s 6) ∧
    (st.ΔDim 3 + (st.kDim {0, 1, 3} - st.kDim {0, 1}) +
      (st.kDim {0, 2, 4} - st.kDim {2, 4}) + (st.kDim {0, 5, 6} - st.kDim {5, 6}) +
      (st.kDim {1, 2, 5} - st.kDim {2, 5}) + (st.kDim {1, 4, 6} - st.kDim {4, 6}) ≤
      2 * st.s 3 + 2 * st.s 0 + 2 * st.s 1) ∧
    (st.ΔDim 4 + (st.kDim {0, 2, 4} - st.kDim {0, 2}) +
      (st.kDim {0, 1, 3} - st.kDim {1, 3}) + (st.kDim {0, 5, 6} - st.kDim {5, 6}) +
      (st.kDim {1, 2, 5} - st.kDim {1, 5}) + (st.kDim {2, 3, 6} - st.kDim {3, 6}) ≤
      2 * st.s 4 + 2 * st.s 0 + 2 * st.s 2) ∧
    (st.ΔDim 5 + (st.kDim {1, 2, 5} - st.kDim {1, 2}) +
      (st.kDim {0, 1, 3} - st.kDim {0, 3}) + (st.kDim {1, 4, 6} - st.kDim {4, 6}) +
      (st.kDim {0, 2, 4} - st.kDim {0, 4}) + (st.kDim {2, 3, 6} - st.kDim {3, 6}) ≤
      2 * st.s 5 + 2 * st.s 1 + 2 * st.s 2) := by
  -- Helper: `U + U' ≤ U + U^⊥` has `finrank (U + U') ≤ 2 s - finrank U + sympRk U`.
  have hpair_orth : ∀ {m : ℕ} (U U' : Submodule (ZMod 2) (LocSpace m)),
      U' ≤ orth U → Module.finrank (ZMod 2) ↥(U ⊔ U') + Module.finrank (ZMod 2) U ≤ 2 * m + sympRk U := by
    intro m U U' hU'
    have hle : U ⊔ U' ≤ U ⊔ orth U := sup_le_sup_left hU' U
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (orth U)
    have h3 := finrank_add_finrank_orth U
    have h4 := sympRk_eq_sub_inf_orth U
    have h5 : Module.finrank (ZMod 2) ↥(U ⊓ orth U) ≤ Module.finrank (ZMod 2) U := Submodule.finrank_mono inf_le_left
    omega
  -- Express `DSub P` as the join of lines through `P`.
  have hDZ : st.DSub 6 = (suppSub st.L {0, 5, 6}).map (prSys 6) ⊔
      (suppSub st.L {1, 4, 6}).map (prSys 6) ⊔ (suppSub st.L {2, 3, 6}).map (prSys 6) := by
    unfold DSub ΛSub
    simp only [Submodule.map_sup,
      st.prSys_suppSub_eq_bot (by decide : (6 : Fin 7) ∉ ({0, 1, 3} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (6 : Fin 7) ∉ ({0, 2, 4} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (6 : Fin 7) ∉ ({1, 2, 5} : Finset (Fin 7))),
      bot_sup_eq, sup_bot_eq]
  have hDW : st.DSub 3 = (suppSub st.L {0, 1, 3}).map (prSys 3) ⊔ (suppSub st.L {2, 3, 6}).map (prSys 3) := by
    unfold DSub ΛSub
    simp only [Submodule.map_sup,
      st.prSys_suppSub_eq_bot (by decide : (3 : Fin 7) ∉ ({0, 2, 4} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (3 : Fin 7) ∉ ({0, 5, 6} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (3 : Fin 7) ∉ ({1, 2, 5} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (3 : Fin 7) ∉ ({1, 4, 6} : Finset (Fin 7))),
      sup_bot_eq]
  have hDX : st.DSub 4 = (suppSub st.L {0, 2, 4}).map (prSys 4) ⊔ (suppSub st.L {1, 4, 6}).map (prSys 4) := by
    unfold DSub ΛSub
    simp only [Submodule.map_sup,
      st.prSys_suppSub_eq_bot (by decide : (4 : Fin 7) ∉ ({0, 1, 3} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (4 : Fin 7) ∉ ({0, 5, 6} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (4 : Fin 7) ∉ ({1, 2, 5} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (4 : Fin 7) ∉ ({2, 3, 6} : Finset (Fin 7))),
      bot_sup_eq, sup_bot_eq]
  have hDY : st.DSub 5 = (suppSub st.L {1, 2, 5}).map (prSys 5) ⊔ (suppSub st.L {0, 5, 6}).map (prSys 5) := by
    unfold DSub ΛSub
    simp only [Submodule.map_sup,
      st.prSys_suppSub_eq_bot (by decide : (5 : Fin 7) ∉ ({0, 1, 3} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (5 : Fin 7) ∉ ({0, 2, 4} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (5 : Fin 7) ∉ ({1, 4, 6} : Finset (Fin 7))),
      st.prSys_suppSub_eq_bot (by decide : (5 : Fin 7) ∉ ({2, 3, 6} : Finset (Fin 7))),
      bot_sup_eq, sup_bot_eq]
    rw [sup_comm]
  -- Projection dimensions `finrank (pr_P L_ℓ) = k(ℓ) - k(ℓ \ P)`.
  have dZ1 := st.finrank_pr_line {0, 5, 6} 6 (by decide)
  have dZ2 := st.finrank_pr_line {1, 4, 6} 6 (by decide)
  have dZ3 := st.finrank_pr_line {2, 3, 6} 6 (by decide)
  have dW1 := st.finrank_pr_line {0, 1, 3} 3 (by decide)
  have dX1 := st.finrank_pr_line {0, 2, 4} 4 (by decide)
  have dY1 := st.finrank_pr_line {1, 2, 5} 5 (by decide)
  have dA1 := st.finrank_pr_line {0, 1, 3} 0 (by decide)
  have dA2 := st.finrank_pr_line {0, 2, 4} 0 (by decide)
  have dA3 := st.finrank_pr_line {0, 5, 6} 0 (by decide)
  have dB1 := st.finrank_pr_line {0, 1, 3} 1 (by decide)
  have dB2 := st.finrank_pr_line {1, 2, 5} 1 (by decide)
  have dB3 := st.finrank_pr_line {1, 4, 6} 1 (by decide)
  have dC1 := st.finrank_pr_line {0, 2, 4} 2 (by decide)
  have dC2 := st.finrank_pr_line {1, 2, 5} 2 (by decide)
  have dC3 := st.finrank_pr_line {2, 3, 6} 2 (by decide)
  have eZ1 : ({0, 5, 6} : Finset (Fin 7)).erase 6 = {0, 5} := by decide
  have eZ2 : ({1, 4, 6} : Finset (Fin 7)).erase 6 = {1, 4} := by decide
  have eZ3 : ({2, 3, 6} : Finset (Fin 7)).erase 6 = {2, 3} := by decide
  have eW1 : ({0, 1, 3} : Finset (Fin 7)).erase 3 = {0, 1} := by decide
  have eX1 : ({0, 2, 4} : Finset (Fin 7)).erase 4 = {0, 2} := by decide
  have eY1 : ({1, 2, 5} : Finset (Fin 7)).erase 5 = {1, 2} := by decide
  have eA1 : ({0, 1, 3} : Finset (Fin 7)).erase 0 = {1, 3} := by decide
  have eA2 : ({0, 2, 4} : Finset (Fin 7)).erase 0 = {2, 4} := by decide
  have eA3 : ({0, 5, 6} : Finset (Fin 7)).erase 0 = {5, 6} := by decide
  have eB1 : ({0, 1, 3} : Finset (Fin 7)).erase 1 = {0, 3} := by decide
  have eB2 : ({1, 2, 5} : Finset (Fin 7)).erase 1 = {2, 5} := by decide
  have eB3 : ({1, 4, 6} : Finset (Fin 7)).erase 1 = {4, 6} := by decide
  have eC1 : ({0, 2, 4} : Finset (Fin 7)).erase 2 = {0, 4} := by decide
  have eC2 : ({1, 2, 5} : Finset (Fin 7)).erase 2 = {1, 5} := by decide
  have eC3 : ({2, 3, 6} : Finset (Fin 7)).erase 2 = {3, 6} := by decide
  rw [eZ1] at dZ1; rw [eZ2] at dZ2; rw [eZ3] at dZ3
  rw [eW1] at dW1; rw [eX1] at dX1; rw [eY1] at dY1
  rw [eA1] at dA1; rw [eA2] at dA2; rw [eA3] at dA3
  rw [eB1] at dB1; rw [eB2] at dB2; rw [eB3] at dB3
  rw [eC1] at dC1; rw [eC2] at dC2; rw [eC3] at dC3
  -- Corners at Z, A, B, C (Lemma 6.1).
  have cZ := (lemma6_1_corners
    ((suppSub st.L {0, 5, 6}).map (prSys 6))
    ((suppSub st.L {1, 4, 6}).map (prSys 6))
    ((suppSub st.L {2, 3, 6}).map (prSys 6))
    (st.pr_orth_of_inter_eq_singleton _ _ 6 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 6 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 6 (by decide))).2.2.2
  have cA := lemma6_1_corners
    ((suppSub st.L {0, 1, 3}).map (prSys 0))
    ((suppSub st.L {0, 2, 4}).map (prSys 0))
    ((suppSub st.L {0, 5, 6}).map (prSys 0))
    (st.pr_orth_of_inter_eq_singleton _ _ 0 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 0 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 0 (by decide))
  have cB := lemma6_1_corners
    ((suppSub st.L {0, 1, 3}).map (prSys 1))
    ((suppSub st.L {1, 2, 5}).map (prSys 1))
    ((suppSub st.L {1, 4, 6}).map (prSys 1))
    (st.pr_orth_of_inter_eq_singleton _ _ 1 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 1 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 1 (by decide))
  have cC := lemma6_1_corners
    ((suppSub st.L {0, 2, 4}).map (prSys 2))
    ((suppSub st.L {1, 2, 5}).map (prSys 2))
    ((suppSub st.L {2, 3, 6}).map (prSys 2))
    (st.pr_orth_of_inter_eq_singleton _ _ 2 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 2 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 2 (by decide))
  -- Rank transport along ABW, ACX, BCY (Lemma 6.2).
  have lW := st.lemma6_2_line 0 1 3 (by decide) (by decide) (by decide)
  have lX := st.lemma6_2_line 0 2 4 (by decide) (by decide) (by decide)
  have lY := st.lemma6_2_line 1 2 5 (by decide) (by decide) (by decide)
  -- Orthogonal pairs at W, X, Y.
  have pW := hpair_orth
    ((suppSub st.L {0, 1, 3}).map (prSys 3)) ((suppSub st.L {2, 3, 6}).map (prSys 3))
    (st.pr_orth_of_inter_eq_singleton _ _ 3 (by decide))
  have pX := hpair_orth
    ((suppSub st.L {0, 2, 4}).map (prSys 4)) ((suppSub st.L {1, 4, 6}).map (prSys 4))
    (st.pr_orth_of_inter_eq_singleton _ _ 4 (by decide))
  have pY := hpair_orth
    ((suppSub st.L {1, 2, 5}).map (prSys 5)) ((suppSub st.L {0, 5, 6}).map (prSys 5))
    (st.pr_orth_of_inter_eq_singleton _ _ 5 (by decide))
  unfold ΔDim
  rw [hDZ, hDW, hDX, hDY]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **M1 Supplementary Lemma 6.4 (Supports in `Λ`)**:
(i) `z(T) ≤ k(T)` (in particular `z(P) = 0`),
(ii) `z(ℓ) = k(ℓ)` for all six lines of `Λ`,
(iii) `k(ABW) + k(CWZ) ≤ z(ABCZ) + Δ_W`. -/
theorem lemma6_4_supports :
    (∀ T : Finset (Fin 7), st.zDim T ≤ st.kDim T) ∧
    (st.zDim {0, 1, 3} = st.kDim {0, 1, 3} ∧ st.zDim {0, 2, 4} = st.kDim {0, 2, 4} ∧
     st.zDim {0, 5, 6} = st.kDim {0, 5, 6} ∧ st.zDim {1, 2, 5} = st.kDim {1, 2, 5} ∧
     st.zDim {1, 4, 6} = st.kDim {1, 4, 6} ∧ st.zDim {2, 3, 6} = st.kDim {2, 3, 6}) ∧
    (st.kDim {0, 1, 3} + st.kDim {2, 3, 6} ≤ st.zDim {0, 1, 2, 6} + st.ΔDim 3) := by
  have hi : ∀ T : Finset (Fin 7), st.zDim T ≤ st.kDim T := fun T =>
    Submodule.finrank_mono fun x ⟨hxΛ, hx0⟩ => ⟨st.ΛSub_le_L hxΛ, hx0⟩
  have heq_line : ∀ T : Finset (Fin 7), suppSub st.L T ≤ st.ΛSub → st.zDim T = st.kDim T := by
    intro T hT
    have hsup : suppSub st.ΛSub T = suppSub st.L T := by
      apply le_antisymm
      · exact fun x ⟨hxΛ, hx0⟩ => ⟨st.ΛSub_le_L hxΛ, hx0⟩
      · exact fun x hx => ⟨hT hx, hx.2⟩
    unfold zDim kDim
    rw [hsup]
  have hle013 : suppSub st.L {0, 1, 3} ≤ st.ΛSub :=
    le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have hle236 : suppSub st.L {2, 3, 6} ≤ st.ΛSub := le_sup_right
  have hii :
      st.zDim {0, 1, 3} = st.kDim {0, 1, 3} ∧ st.zDim {0, 2, 4} = st.kDim {0, 2, 4} ∧
      st.zDim {0, 5, 6} = st.kDim {0, 5, 6} ∧ st.zDim {1, 2, 5} = st.kDim {1, 2, 5} ∧
      st.zDim {1, 4, 6} = st.kDim {1, 4, 6} ∧ st.zDim {2, 3, 6} = st.kDim {2, 3, 6} := by
    refine ⟨heq_line _ hle013,
            heq_line _ (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))),
            heq_line _ (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))),
            heq_line _ (le_sup_right.trans (le_sup_left.trans le_sup_left)),
            heq_line _ (le_sup_right.trans le_sup_left),
            heq_line _ hle236⟩
  -- Part (iii): `L_{ABW} × L_{CWZ} → D_W`, `(s, s') ↦ s(3) + s'(3)`, kernel injects into `Λ_{ABCZ}`.
  have hiii : st.kDim {0, 1, 3} + st.kDim {2, 3, 6} ≤ st.zDim {0, 1, 2, 6} + st.ΔDim 3 := by
    let φ : ↥(suppSub st.L {0, 1, 3}) × ↥(suppSub st.L {2, 3, 6}) →ₗ[ZMod 2] ↥(st.DSub 3) :=
      { toFun := fun p =>
          ⟨p.1.1 3 + p.2.1 3, by
            refine ⟨p.1.1 + p.2.1, ?_, rfl⟩
            exact Submodule.add_mem _ (hle013 p.1.2) (hle236 p.2.2)⟩
        map_add' := fun _ _ => Subtype.ext (by simp; abel)
        map_smul' := fun _ _ => Subtype.ext (by simp [smul_add]) }
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank (ZMod 2) (↥(suppSub st.L {0, 1, 3}) × ↥(suppSub st.L {2, 3, 6})) =
        st.kDim {0, 1, 3} + st.kDim {2, 3, 6} := Module.finrank_prod
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ st.ΔDim 3 := Submodule.finrank_le _
    -- Inject `ker φ` into `suppSub ΛSub {0, 1, 2, 6}` via `(s, s') ↦ s + s'`.
    let ι : ↥(LinearMap.ker φ) →ₗ[ZMod 2] ↥(suppSub st.ΛSub {0, 1, 2, 6}) :=
      { toFun := fun p =>
          ⟨p.1.1.1 + p.1.2.1,
            Submodule.add_mem _ (hle013 p.1.1.2) (hle236 p.1.2.2),
            fun Q hQ => by
              by_cases hQ3 : Q = 3
              · subst hQ3; exact congrArg Subtype.val p.2
              · have h1 : Q ∉ ({0, 1, 3} : Finset (Fin 7)) := by
                  intro hm; fin_cases Q <;> simp_all
                have h2 : Q ∉ ({2, 3, 6} : Finset (Fin 7)) := by
                  intro hm; fin_cases Q <;> simp_all
                change p.1.1.1 Q + p.1.2.1 Q = 0
                rw [p.1.1.2.2 Q h1, p.1.2.2.2 Q h2, add_zero]⟩
        map_add' := fun _ _ => Subtype.ext (funext fun P => by simp [Pi.add_apply]; abel)
        map_smul' := fun _ _ => Subtype.ext (funext fun P => by simp [Pi.smul_apply, smul_add]) }
    have hι_inj : Function.Injective ι := by
      intro p q hpq
      have hpq_val : p.1.1.1 + p.1.2.1 = q.1.1.1 + q.1.2.1 := congrArg Subtype.val hpq
      suffices h : p - q = 0 from sub_eq_zero.mp h
      set d := p - q
      have hsum0 : d.1.1.1 + d.1.2.1 = 0 := by
        change (p.1.1.1 - q.1.1.1) + (p.1.2.1 - q.1.2.1) = 0
        have heq : (p.1.1.1 - q.1.1.1) + (p.1.2.1 - q.1.2.1) =
            (p.1.1.1 + p.1.2.1) - (q.1.1.1 + q.1.2.1) := by abel
        rw [heq, hpq_val, sub_self]
      have hd1_eq : d.1.1.1 = -d.1.2.1 := eq_neg_of_add_eq_zero_left hsum0
      have hmem3 : d.1.1.1 ∈ suppSub st.L {3} := by
        refine ⟨d.1.1.2.1, fun Q hQ => ?_⟩
        by_cases h1 : Q ∈ ({0, 1, 3} : Finset (Fin 7))
        · have h2 : Q ∉ ({2, 3, 6} : Finset (Fin 7)) := by
            intro hm; fin_cases Q <;> simp_all
          rw [hd1_eq]
          change -(d.1.2.1 Q) = 0
          rw [d.1.2.2.2 Q h2, neg_zero]
        · exact d.1.1.2.2 Q h1
      rw [st.normal_singletons 3, Submodule.mem_bot] at hmem3
      have hd2 : d.1.2.1 = 0 := by
        rw [hmem3, zero_add] at hsum0; exact hsum0
      exact Subtype.ext (Prod.ext (Subtype.ext hmem3) (Subtype.ext hd2))
    have hker_le : Module.finrank (ZMod 2) (LinearMap.ker φ) ≤ st.zDim {0, 1, 2, 6} :=
      LinearMap.finrank_le_finrank_of_injective hι_inj
    omega
  exact ⟨hi, hii, hiii⟩

/-- **M1 Supplementary Lemma 6.5 (The dual arrangement in `D ⧸ Λ`)**:
Let `D = {x : GlobalSpace s | ∀ P, x P ∈ D_P}`, `Λ ≤ D`, and `R_P` be the image of `D_P` in `D ⧸ Λ`.
Then `finrank (∑_{P ∈ T} R_P) = ∑_{P ∈ T} Δ_P - z(T)` for every `T ⊆ Fin 7`. -/
def DGlobal : Submodule (ZMod 2) (GlobalSpace st.s) where
  carrier := {x | ∀ P : Fin 7, x P ∈ st.DSub P}
  zero_mem' := fun P => (st.DSub P).zero_mem
  add_mem' := fun hx hy P => (st.DSub P).add_mem (hx P) (hy P)
  smul_mem' := fun c _ hx P => (st.DSub P).smul_mem c (hx P)

theorem ΛSub_le_DGlobal : st.ΛSub ≤ st.DGlobal := fun x hx _ => ⟨x, hx, rfl⟩

def ΛInD : Submodule (ZMod 2) ↥st.DGlobal :=
  st.ΛSub.comap st.DGlobal.subtype

def DCoord (P : Fin 7) : Submodule (ZMod 2) ↥st.DGlobal where
  carrier := {x | ∀ Q : Fin 7, Q ≠ P → x.1 Q = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} hx hy Q hQ => by
    change a.1 Q + b.1 Q = 0
    rw [hx Q hQ, hy Q hQ, add_zero]
  smul_mem' := fun c {a} hx Q hQ => by
    change c • a.1 Q = 0
    rw [hx Q hQ, smul_zero]

/-- Quotient subspace `R_P = (D_P + Λ) / Λ ≤ D / Λ`. -/
def RSub (P : Fin 7) : Submodule (ZMod 2) (↥st.DGlobal ⧸ st.ΛInD) :=
  (st.DCoord P).map st.ΛInD.mkQ

theorem lemma6_5_dual (T : Finset (Fin 7)) :
    Module.finrank (ZMod 2) ↥(T.sup st.RSub) + st.zDim T = ∑ P ∈ T, st.ΔDim P := by
  classical
  let DT : Submodule (ZMod 2) ↥st.DGlobal := T.sup st.DCoord
  have hDT_mem : ∀ x : ↥st.DGlobal, x ∈ DT ↔ ∀ Q : Fin 7, Q ∉ T → x.1 Q = 0 := by
    intro x
    constructor
    · intro hx
      induction T using Finset.induction_on generalizing x with
      | empty =>
        simp only [DT, Finset.sup_empty, Submodule.mem_bot] at hx
        intro Q _; rw [hx]; rfl
      | @insert a s ha ih =>
        simp only [DT, Finset.sup_insert] at hx
        rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
        intro Q hQ
        have hQa : Q ≠ a := fun h => hQ (by simp [h])
        have hQs : Q ∉ s := fun h => hQ (Finset.mem_insert_of_mem h)
        change u.1 Q + v.1 Q = 0
        rw [hu Q hQa, ih v hv Q hQs, add_zero]
    · intro hx
      have hsum : x = ∑ P ∈ T, (⟨fun Q => if hQP : Q = P then hQP ▸ x.1 P else 0,
          fun Q => by
            by_cases hQP : Q = P
            · subst hQP; simpa using x.2 Q
            · simp [hQP]⟩ : ↥st.DGlobal) := by
        apply Subtype.ext
        funext Q
        simp only [Submodule.coe_sum, Finset.sum_apply]
        by_cases hQT : Q ∈ T
        · rw [Finset.sum_eq_single Q]
          · simp
          · intro P _ hPQ; simp [hPQ.symm]
          · intro h; exact absurd hQT h
        · rw [hx Q hQT]
          refine (Finset.sum_eq_zero fun P hP => ?_).symm
          have hne : Q ≠ P := fun h => hQT (h ▸ hP)
          simp [hne]
      rw [hsum]
      refine Submodule.sum_mem DT fun P hP => ?_
      have hmemP : (⟨fun Q => if hQP : Q = P then hQP ▸ x.1 P else 0,
          fun Q => by
            by_cases hQP : Q = P
            · subst hQP; simpa using x.2 Q
            · simp [hQP]⟩ : ↥st.DGlobal) ∈ st.DCoord P := by
        intro Q hQP; simp [hQP]
      exact Finset.le_sup (f := st.DCoord) hP hmemP
  let eDT : ↥DT ≃ₗ[ZMod 2] (∀ P : ↥T, ↥(st.DSub P.1)) :=
    { toFun := fun x P => ⟨x.1.1 P.1, x.1.2 P.1⟩
      invFun := fun f =>
        ⟨⟨fun Q => if hQ : Q ∈ T then (f ⟨Q, hQ⟩).1 else 0,
          fun Q => by
            by_cases hQ : Q ∈ T
            · simp [hQ, (f ⟨Q, hQ⟩).2]
            · simp [hQ]⟩,
         (hDT_mem _).mpr fun Q hQ => by simp [hQ]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (Subtype.ext (funext fun Q => by
        by_cases hQ : Q ∈ T
        · simp [hQ]
        · simp [hQ, (hDT_mem x.1).mp x.2 Q hQ]))
      right_inv := fun f => funext fun P => Subtype.ext (by simp [P.2]) }
  have hDom_rank : Module.finrank (ZMod 2) (∀ P : ↥T, ↥(st.DSub P.1)) = ∑ P ∈ T, st.ΔDim P := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort T st.ΔDim
  have hmap_sup_all : ∀ S : Finset (Fin 7), (S.sup st.DCoord).map st.ΛInD.mkQ = S.sup st.RSub := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Submodule.map_sup, ih]
      rfl
  have hmap_sup : DT.map st.ΛInD.mkQ = T.sup st.RSub := hmap_sup_all T
  let qT : (∀ P : ↥T, ↥(st.DSub P.1)) →ₗ[ZMod 2] (↥st.DGlobal ⧸ st.ΛInD) :=
    st.ΛInD.mkQ.comp (DT.subtype.comp eDT.symm.toLinearMap)
  have hqT_range : LinearMap.range qT = T.sup st.RSub := by
    rw [← hmap_sup]
    ext y
    simp only [qT, LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map, Submodule.coe_subtype]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨(eDT.symm f).1, (eDT.symm f).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨eDT ⟨x, hx⟩, ?_⟩
      change st.ΛInD.mkQ (eDT.symm (eDT ⟨x, hx⟩)).1 = st.ΛInD.mkQ x
      rw [eDT.symm_apply_apply]
  have eKer : ↥(LinearMap.ker qT) ≃ₗ[ZMod 2] ↥(suppSub st.ΛSub T) :=
    { toFun := fun x =>
        ⟨(eDT.symm x.1).1.1,
         (Submodule.Quotient.mk_eq_zero st.ΛInD).mp x.2,
         (hDT_mem (eDT.symm x.1).1).mp (eDT.symm x.1).2⟩
      invFun := fun y =>
        ⟨eDT ⟨⟨y.1, st.ΛSub_le_DGlobal y.2.1⟩, (hDT_mem _).mpr y.2.2⟩, by
          change st.ΛInD.mkQ (eDT.symm (eDT ⟨⟨y.1, st.ΛSub_le_DGlobal y.2.1⟩, (hDT_mem _).mpr y.2.2⟩)).1 = 0
          rw [eDT.symm_apply_apply]
          exact (Submodule.Quotient.mk_eq_zero st.ΛInD).mpr y.2.1⟩
      map_add' := fun a b => Subtype.ext (by
        change (eDT.symm (a.1 + b.1)).1.1 = (eDT.symm a.1).1.1 + (eDT.symm b.1).1.1
        rw [map_add]; rfl)
      map_smul' := fun c a => Subtype.ext (by
        change (eDT.symm (c • a.1)).1.1 = c • (eDT.symm a.1).1.1
        rw [map_smul]; rfl)
      left_inv := fun x => Subtype.ext (by simp [eDT])
      right_inv := fun y => Subtype.ext (by
        change (eDT.symm (eDT ⟨⟨y.1, st.ΛSub_le_DGlobal y.2.1⟩, (hDT_mem _).mpr y.2.2⟩)).1.1 = y.1
        rw [eDT.symm_apply_apply]) }
  have h := LinearMap.finrank_range_add_finrank_ker qT
  rw [hqT_range, eKer.finrank_eq, hDom_rank] at h
  exact h

/-- Cardinality-to-dimension bridge over `ZMod 2`: `subgroupRank H.toAddSubgroup = finrank H * log 2`. -/
private lemma subgroupRank_zmod2_eq_finrank_mul_log2 {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] (H : Submodule (ZMod 2) W) :
    subgroupRank H.toAddSubgroup = (Module.finrank (ZMod 2) H : ℝ) * Real.log 2 := by
  let b := Module.finBasis (ZMod 2) H
  have hcard : Nat.card ↥H.toAddSubgroup = 2 ^ Module.finrank (ZMod 2) H := by
    have e1 : ↥H.toAddSubgroup ≃ ↥H := Equiv.refl _
    have e2 : ↥H ≃ (Fin (Module.finrank (ZMod 2) H) → ZMod 2) := b.equivFun.toEquiv
    rw [Nat.card_congr (e1.trans e2), Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ZMod.card 2, Fintype.card_fin]
  unfold subgroupRank
  rw [hcard]
  push_cast
  rw [Real.log_pow]

/-- Eq. (R-assembly) (`appF2_reverse.tex` Eq. S6): applying `LA_2` to `(R_P)` in the 2-torsion group `D ⧸ Λ`. -/
theorem assembly_LA2 :
    (0 : ℝ) ≤
      5 * (st.ΔDim 6 : ℝ) + (st.ΔDim 3 : ℝ) + (st.ΔDim 4 : ℝ) + (st.ΔDim 5 : ℝ) +
      (st.zDim {3, 4, 5} : ℝ) + 6 * (st.zDim {0, 1, 2} : ℝ) +
      (st.zDim {0, 1} : ℝ) + (st.zDim {0, 2} : ℝ) + (st.zDim {1, 2} : ℝ) +
      (st.zDim {0, 6} : ℝ) + (st.zDim {1, 6} : ℝ) + (st.zDim {2, 6} : ℝ) -
      3 * (st.zDim {0, 1, 2, 6} : ℝ) -
      ((st.kDim {0, 1, 3} : ℝ) + (st.kDim {0, 2, 4} : ℝ) + (st.kDim {0, 5, 6} : ℝ) +
       (st.kDim {1, 2, 5} : ℝ) + (st.kDim {1, 4, 6} : ℝ) + (st.kDim {2, 3, 6} : ℝ)) := by
  classical
  have : Fintype (↥st.DGlobal ⧸ st.ΛInD) := Fintype.ofFinite _
  let U : Fin 7 → AddSubgroup (↥st.DGlobal ⧸ st.ΛInD) := fun P => (st.RSub P).toAddSubgroup
  have h2 : ∀ v : (↥st.DGlobal ⧸ st.ΛInD), (2 : ℕ) • v = 0 := by
    intro v
    have hsmul : (2 : ℕ) • v = ((2 : ℕ) : ZMod 2) • v := (Nat.cast_smul_eq_nsmul (ZMod 2) 2 v).symm
    rw [hsmul]
    have h0 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h0, zero_smul]
  have hLA := lemma1_LA2_two_torsion h2 U
  have hsubsum_eq : ∀ T : Finset (Fin 7),
      (subgroupPolymatroid U).val T =
        ((∑ P ∈ T, (st.ΔDim P : ℝ)) - (st.zDim T : ℝ)) * Real.log 2 := by
    intro T
    have hsup : subsum U T = (T.sup st.RSub).toAddSubgroup := by
      unfold subsum U
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sup_insert, Finset.sup_insert, ih]
        ext x
        simp [Submodule.mem_sup, AddSubgroup.mem_sup]
    change subgroupRank (subsum U T) = _
    rw [hsup, subgroupRank_zmod2_eq_finrank_mul_log2 (T.sup st.RSub)]
    have h65 := st.lemma6_5_dual T
    have hr : (Module.finrank (ZMod 2) ↥(T.sup st.RSub) : ℝ) + (st.zDim T : ℝ) = ∑ P ∈ T, (st.ΔDim P : ℝ) := by
      exact_mod_cast h65
    have hdiff : (Module.finrank (ZMod 2) ↥(T.sup st.RSub) : ℝ) = (∑ P ∈ T, (st.ΔDim P : ℝ)) - (st.zDim T : ℝ) := by
      linarith
    rw [hdiff]
  -- Factor `Real.log 2 > 0` out before expanding `form_la2` so elaboration stays fast.
  let g : Finset (Fin 7) → ℝ := fun T => (∑ P ∈ T, (st.ΔDim P : ℝ)) - (st.zDim T : ℝ)
  have hmul : ∀ (l : List (Nat × Int)),
      evalSparse7 l (fun T => g T * Real.log 2) = evalSparse7 l g * Real.log 2 := by
    intro l
    induction l with
    | nil => simp [evalSparse7]
    | cons hd tl ih =>
      rcases hd with ⟨m, c⟩
      simp only [evalSparse7, ih]
      ring
  have hfn : (subgroupPolymatroid U).val = fun T => g T * Real.log 2 := funext hsubsum_eq
  rw [hfn, hmul] at hLA
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hLA_bits : 0 ≤ evalSparse7 form_la2 g := by nlinarith
  have h64 := st.lemma6_4_supports
  have hzP : ∀ P : Fin 7, st.zDim {P} = 0 := fun P => by
    have h1 := h64.1 {P}
    have h2' := st.kDim_singleton P
    omega
  have m1  : maskToFinset7 1  = {0} := by decide
  have m2  : maskToFinset7 2  = {1} := by decide
  have m3  : maskToFinset7 3  = {0, 1} := by decide
  have m4  : maskToFinset7 4  = {2} := by decide
  have m5  : maskToFinset7 5  = {0, 2} := by decide
  have m6  : maskToFinset7 6  = {1, 2} := by decide
  have m7  : maskToFinset7 7  = {0, 1, 2} := by decide
  have m11 : maskToFinset7 11 = {0, 1, 3} := by decide
  have m21 : maskToFinset7 21 = {0, 2, 4} := by decide
  have m38 : maskToFinset7 38 = {1, 2, 5} := by decide
  have m56 : maskToFinset7 56 = {3, 4, 5} := by decide
  have m64 : maskToFinset7 64 = {6} := by decide
  have m65 : maskToFinset7 65 = {0, 6} := by decide
  have m66 : maskToFinset7 66 = {1, 6} := by decide
  have m68 : maskToFinset7 68 = {2, 6} := by decide
  have m71 : maskToFinset7 71 = {0, 1, 2, 6} := by decide
  have m76 : maskToFinset7 76 = {2, 3, 6} := by decide
  have m82 : maskToFinset7 82 = {1, 4, 6} := by decide
  have m97 : maskToFinset7 97 = {0, 5, 6} := by decide
  dsimp only [form_la2, evalSparse7] at hLA_bits
  rw [m1, m2, m3, m4, m5, m6, m7, m11, m21, m38, m56, m64, m65, m66, m68, m71, m76, m82, m97] at hLA_bits
  dsimp only [g] at hLA_bits
  rw [hzP 0, hzP 1, hzP 2, hzP 6,
      h64.2.1.1, h64.2.1.2.1, h64.2.1.2.2.1, h64.2.1.2.2.2.1, h64.2.1.2.2.2.2.1, h64.2.1.2.2.2.2.2] at hLA_bits
  have hsums :
      (∑ P ∈ ({0} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 0) ∧
      (∑ P ∈ ({1} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 1) ∧
      (∑ P ∈ ({2} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 2) ∧
      (∑ P ∈ ({6} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 6) ∧
      (∑ P ∈ ({0, 1} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 0 + st.ΔDim 1) ∧
      (∑ P ∈ ({0, 2} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 0 + st.ΔDim 2) ∧
      (∑ P ∈ ({1, 2} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 1 + st.ΔDim 2) ∧
      (∑ P ∈ ({0, 6} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 0 + st.ΔDim 6) ∧
      (∑ P ∈ ({1, 6} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 1 + st.ΔDim 6) ∧
      (∑ P ∈ ({2, 6} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 2 + st.ΔDim 6) ∧
      (∑ P ∈ ({0, 1, 2} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 0 + st.ΔDim 1 + st.ΔDim 2) ∧
      (∑ P ∈ ({0, 1, 3} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 0 + st.ΔDim 1 + st.ΔDim 3) ∧
      (∑ P ∈ ({0, 2, 4} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 0 + st.ΔDim 2 + st.ΔDim 4) ∧
      (∑ P ∈ ({1, 2, 5} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 1 + st.ΔDim 2 + st.ΔDim 5) ∧
      (∑ P ∈ ({3, 4, 5} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 3 + st.ΔDim 4 + st.ΔDim 5) ∧
      (∑ P ∈ ({0, 1, 2, 6} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 0 + st.ΔDim 1 + st.ΔDim 2 + st.ΔDim 6) ∧
      (∑ P ∈ ({2, 3, 6} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 2 + st.ΔDim 3 + st.ΔDim 6) ∧
      (∑ P ∈ ({1, 4, 6} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 1 + st.ΔDim 4 + st.ΔDim 6) ∧
      (∑ P ∈ ({0, 5, 6} : Finset (Fin 7)), (st.ΔDim P : ℝ) = st.ΔDim 0 + st.ΔDim 5 + st.ΔDim 6) := by
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp [add_assoc], by simp [add_assoc], by simp [add_assoc], by simp [add_assoc],
      by simp [add_assoc], by simp [add_assoc], by simp [add_assoc], by simp [add_assoc], by simp [add_assoc]⟩
  simp only [hsums] at hLA_bits
  push_cast at hLA_bits
  linarith

end NormalFormQubitStab

end QubitStabilizer

/-! ## Exact 31-Term Expansion `form_f12` (M1 Eq. S7), Proposition 4, and Non-Fano Separation -/

/-- The exact 31-term six-party qubit stabilizer inequality `f_12` of M1 Supplementary Eq. (S7)
(`appF2_reverse.tex` lines 74–78), written in the nonempty subsets of `{A,B,C,W,X,Y}` (`0..5`). -/
def form_f12 : List (Nat × Int) := [
  (1, 3), (2, 3), (4, 3), (8, -3),
  (3, -5), (5, -2), (9, -1), (17, -1), (33, -5), (6, -2),
  (10, -1), (18, -5), (34, -1), (12, -5), (20, -4), (36, -4),
  (7, -6), (11, 10), (21, 7), (38, 7), (56, -1),
  (51, 11), (45, 11), (30, 11),
  (31, -5), (47, -5), (55, -2), (59, -1), (61, -1), (62, -1),
  (63, 2)
]

/-- **M1 Proposition 4 (Validity of `f_12` on all normal-form qubit stabilizer states)**:
For every normal-form 7-system qubit stabilizer state `st`, `0 ≤ evalSparse7 form_f12 st.entropy`. -/
theorem f12_nonneg_of_qubit_stab (st : NormalFormQubitStab) :
    0 ≤ evalSparse7 form_f12 st.entropy := by
  have hA := st.assembly_LA2
  have h63 := st.lemma6_3_points
  have h64 := st.lemma6_4_supports
  -- Cast the natural-number bounds of Lemmas 6.3 and 6.4 into ℝ.
  have hsub_le : ∀ {T1 T2 : Finset (Fin 7)}, T1 ⊆ T2 → st.kDim T1 ≤ st.kDim T2 := fun hsub =>
    Submodule.finrank_mono fun _ hx => ⟨hx.1, fun P hP => hx.2 P fun h1 => hP (hsub h1)⟩
  have hDZ : (st.ΔDim 6 : ℝ) ≤ 4 * (st.s 6 : ℝ) -
      ((st.kDim {0, 5, 6} : ℝ) - (st.kDim {0, 5} : ℝ)) -
      ((st.kDim {1, 4, 6} : ℝ) - (st.kDim {1, 4} : ℝ)) -
      ((st.kDim {2, 3, 6} : ℝ) - (st.kDim {2, 3} : ℝ)) := by
    have l1 := hsub_le (by decide : ({0, 5} : Finset (Fin 7)) ⊆ {0, 5, 6})
    have l2 := hsub_le (by decide : ({1, 4} : Finset (Fin 7)) ⊆ {1, 4, 6})
    have l3 := hsub_le (by decide : ({2, 3} : Finset (Fin 7)) ⊆ {2, 3, 6})
    have hn : (st.ΔDim 6 : ℝ) + ((st.kDim {0, 5, 6} - st.kDim {0, 5} : ℕ) : ℝ) +
        ((st.kDim {1, 4, 6} - st.kDim {1, 4} : ℕ) : ℝ) +
        ((st.kDim {2, 3, 6} - st.kDim {2, 3} : ℕ) : ℝ) ≤ 4 * (st.s 6 : ℝ) := by
      exact_mod_cast h63.1
    rw [Nat.cast_sub l1, Nat.cast_sub l2, Nat.cast_sub l3] at hn
    linarith
  have hDW : (st.ΔDim 3 : ℝ) ≤ 2 * (st.s 3 : ℝ) + 2 * (st.s 0 : ℝ) + 2 * (st.s 1 : ℝ) -
      ((st.kDim {0, 1, 3} : ℝ) - (st.kDim {0, 1} : ℝ)) -
      ((st.kDim {0, 2, 4} : ℝ) - (st.kDim {2, 4} : ℝ)) -
      ((st.kDim {0, 5, 6} : ℝ) - (st.kDim {5, 6} : ℝ)) -
      ((st.kDim {1, 2, 5} : ℝ) - (st.kDim {2, 5} : ℝ)) -
      ((st.kDim {1, 4, 6} : ℝ) - (st.kDim {4, 6} : ℝ)) := by
    have l1 := hsub_le (by decide : ({0, 1} : Finset (Fin 7)) ⊆ {0, 1, 3})
    have l2 := hsub_le (by decide : ({2, 4} : Finset (Fin 7)) ⊆ {0, 2, 4})
    have l3 := hsub_le (by decide : ({5, 6} : Finset (Fin 7)) ⊆ {0, 5, 6})
    have l4 := hsub_le (by decide : ({2, 5} : Finset (Fin 7)) ⊆ {1, 2, 5})
    have l5 := hsub_le (by decide : ({4, 6} : Finset (Fin 7)) ⊆ {1, 4, 6})
    have hn : (st.ΔDim 3 : ℝ) + ((st.kDim {0, 1, 3} - st.kDim {0, 1} : ℕ) : ℝ) +
        ((st.kDim {0, 2, 4} - st.kDim {2, 4} : ℕ) : ℝ) +
        ((st.kDim {0, 5, 6} - st.kDim {5, 6} : ℕ) : ℝ) +
        ((st.kDim {1, 2, 5} - st.kDim {2, 5} : ℕ) : ℝ) +
        ((st.kDim {1, 4, 6} - st.kDim {4, 6} : ℕ) : ℝ) ≤
        2 * (st.s 3 : ℝ) + 2 * (st.s 0 : ℝ) + 2 * (st.s 1 : ℝ) := by
      exact_mod_cast h63.2.1
    rw [Nat.cast_sub l1, Nat.cast_sub l2, Nat.cast_sub l3, Nat.cast_sub l4, Nat.cast_sub l5] at hn
    linarith
  have hDX : (st.ΔDim 4 : ℝ) ≤ 2 * (st.s 4 : ℝ) + 2 * (st.s 0 : ℝ) + 2 * (st.s 2 : ℝ) -
      ((st.kDim {0, 2, 4} : ℝ) - (st.kDim {0, 2} : ℝ)) -
      ((st.kDim {0, 1, 3} : ℝ) - (st.kDim {1, 3} : ℝ)) -
      ((st.kDim {0, 5, 6} : ℝ) - (st.kDim {5, 6} : ℝ)) -
      ((st.kDim {1, 2, 5} : ℝ) - (st.kDim {1, 5} : ℝ)) -
      ((st.kDim {2, 3, 6} : ℝ) - (st.kDim {3, 6} : ℝ)) := by
    have l1 := hsub_le (by decide : ({0, 2} : Finset (Fin 7)) ⊆ {0, 2, 4})
    have l2 := hsub_le (by decide : ({1, 3} : Finset (Fin 7)) ⊆ {0, 1, 3})
    have l3 := hsub_le (by decide : ({5, 6} : Finset (Fin 7)) ⊆ {0, 5, 6})
    have l4 := hsub_le (by decide : ({1, 5} : Finset (Fin 7)) ⊆ {1, 2, 5})
    have l5 := hsub_le (by decide : ({3, 6} : Finset (Fin 7)) ⊆ {2, 3, 6})
    have hn : (st.ΔDim 4 : ℝ) + ((st.kDim {0, 2, 4} - st.kDim {0, 2} : ℕ) : ℝ) +
        ((st.kDim {0, 1, 3} - st.kDim {1, 3} : ℕ) : ℝ) +
        ((st.kDim {0, 5, 6} - st.kDim {5, 6} : ℕ) : ℝ) +
        ((st.kDim {1, 2, 5} - st.kDim {1, 5} : ℕ) : ℝ) +
        ((st.kDim {2, 3, 6} - st.kDim {3, 6} : ℕ) : ℝ) ≤
        2 * (st.s 4 : ℝ) + 2 * (st.s 0 : ℝ) + 2 * (st.s 2 : ℝ) := by
      exact_mod_cast h63.2.2.1
    rw [Nat.cast_sub l1, Nat.cast_sub l2, Nat.cast_sub l3, Nat.cast_sub l4, Nat.cast_sub l5] at hn
    linarith
  have hDY : (st.ΔDim 5 : ℝ) ≤ 2 * (st.s 5 : ℝ) + 2 * (st.s 1 : ℝ) + 2 * (st.s 2 : ℝ) -
      ((st.kDim {1, 2, 5} : ℝ) - (st.kDim {1, 2} : ℝ)) -
      ((st.kDim {0, 1, 3} : ℝ) - (st.kDim {0, 3} : ℝ)) -
      ((st.kDim {1, 4, 6} : ℝ) - (st.kDim {4, 6} : ℝ)) -
      ((st.kDim {0, 2, 4} : ℝ) - (st.kDim {0, 4} : ℝ)) -
      ((st.kDim {2, 3, 6} : ℝ) - (st.kDim {3, 6} : ℝ)) := by
    have l1 := hsub_le (by decide : ({1, 2} : Finset (Fin 7)) ⊆ {1, 2, 5})
    have l2 := hsub_le (by decide : ({0, 3} : Finset (Fin 7)) ⊆ {0, 1, 3})
    have l3 := hsub_le (by decide : ({4, 6} : Finset (Fin 7)) ⊆ {1, 4, 6})
    have l4 := hsub_le (by decide : ({0, 4} : Finset (Fin 7)) ⊆ {0, 2, 4})
    have l5 := hsub_le (by decide : ({3, 6} : Finset (Fin 7)) ⊆ {2, 3, 6})
    have hn : (st.ΔDim 5 : ℝ) + ((st.kDim {1, 2, 5} - st.kDim {1, 2} : ℕ) : ℝ) +
        ((st.kDim {0, 1, 3} - st.kDim {0, 3} : ℕ) : ℝ) +
        ((st.kDim {1, 4, 6} - st.kDim {4, 6} : ℕ) : ℝ) +
        ((st.kDim {0, 2, 4} - st.kDim {0, 4} : ℕ) : ℝ) +
        ((st.kDim {2, 3, 6} - st.kDim {3, 6} : ℕ) : ℝ) ≤
        2 * (st.s 5 : ℝ) + 2 * (st.s 1 : ℝ) + 2 * (st.s 2 : ℝ) := by
      exact_mod_cast h63.2.2.2
    rw [Nat.cast_sub l1, Nat.cast_sub l2, Nat.cast_sub l3, Nat.cast_sub l4, Nat.cast_sub l5] at hn
    linarith
  have hz_le : ∀ T : Finset (Fin 7), (st.zDim T : ℝ) ≤ (st.kDim T : ℝ) := fun T =>
    Nat.cast_le.mpr (h64.1 T)
  have hABCZ : (st.kDim {0, 1, 3} : ℝ) + (st.kDim {2, 3, 6} : ℝ) ≤
      (st.zDim {0, 1, 2, 6} : ℝ) + (st.ΔDim 3 : ℝ) := by
    exact_mod_cast h64.2.2
  have zWXY := hz_le {3, 4, 5}
  have zABC := hz_le {0, 1, 2}
  have zAB  := hz_le {0, 1}
  have zAC  := hz_le {0, 2}
  have zBC  := hz_le {1, 2}
  have zAZ  := hz_le {0, 6}
  have zBZ  := hz_le {1, 6}
  have zCZ  := hz_le {2, 6}
  -- Express every `kDim T` in terms of `s` and `st.entropy T`, using purity for subsets containing `Z = 6`.
  have hk_def : ∀ T : Finset (Fin 7), (st.kDim T : ℝ) = (∑ P ∈ T, (st.s P : ℝ)) - st.entropy T := by
    intro T; unfold NormalFormQubitStab.entropy; ring
  have hp_Z   : st.entropy {6}       = st.entropy {0, 1, 2, 3, 4, 5} := by
    have : Finset.univ \ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) = {6} := by decide
    rw [← this, st.entropy_purity]
  have hp_AZ  : st.entropy {0, 6}    = st.entropy {1, 2, 3, 4, 5} := by
    have : Finset.univ \ ({1, 2, 3, 4, 5} : Finset (Fin 7)) = {0, 6} := by decide
    rw [← this, st.entropy_purity]
  have hp_BZ  : st.entropy {1, 6}    = st.entropy {0, 2, 3, 4, 5} := by
    have : Finset.univ \ ({0, 2, 3, 4, 5} : Finset (Fin 7)) = {1, 6} := by decide
    rw [← this, st.entropy_purity]
  have hp_CZ  : st.entropy {2, 6}    = st.entropy {0, 1, 3, 4, 5} := by
    have : Finset.univ \ ({0, 1, 3, 4, 5} : Finset (Fin 7)) = {2, 6} := by decide
    rw [← this, st.entropy_purity]
  have hp_WZ  : st.entropy {3, 6}    = st.entropy {0, 1, 2, 4, 5} := by
    have : Finset.univ \ ({0, 1, 2, 4, 5} : Finset (Fin 7)) = {3, 6} := by decide
    rw [← this, st.entropy_purity]
  have hp_XZ  : st.entropy {4, 6}    = st.entropy {0, 1, 2, 3, 5} := by
    have : Finset.univ \ ({0, 1, 2, 3, 5} : Finset (Fin 7)) = {4, 6} := by decide
    rw [← this, st.entropy_purity]
  have hp_YZ  : st.entropy {5, 6}    = st.entropy {0, 1, 2, 3, 4} := by
    have : Finset.univ \ ({0, 1, 2, 3, 4} : Finset (Fin 7)) = {5, 6} := by decide
    rw [← this, st.entropy_purity]
  have hp_AYZ : st.entropy {0, 5, 6} = st.entropy {1, 2, 3, 4} := by
    have : Finset.univ \ ({1, 2, 3, 4} : Finset (Fin 7)) = {0, 5, 6} := by decide
    rw [← this, st.entropy_purity]
  have hp_BXZ : st.entropy {1, 4, 6} = st.entropy {0, 2, 3, 5} := by
    have : Finset.univ \ ({0, 2, 3, 5} : Finset (Fin 7)) = {1, 4, 6} := by decide
    rw [← this, st.entropy_purity]
  have hp_CWZ : st.entropy {2, 3, 6} = st.entropy {0, 1, 4, 5} := by
    have : Finset.univ \ ({0, 1, 4, 5} : Finset (Fin 7)) = {2, 3, 6} := by decide
    rw [← this, st.entropy_purity]
  have hs0 := st.entropy_singleton 0
  have hs1 := st.entropy_singleton 1
  have hs2 := st.entropy_singleton 2
  have hs3 := st.entropy_singleton 3
  have hs6 := st.entropy_singleton 6
  -- Decode the 31 masks of `form_f12`.
  have fm1  : maskToFinset7 1  = {0} := by decide
  have fm2  : maskToFinset7 2  = {1} := by decide
  have fm4  : maskToFinset7 4  = {2} := by decide
  have fm8  : maskToFinset7 8  = {3} := by decide
  have fm3  : maskToFinset7 3  = {0, 1} := by decide
  have fm5  : maskToFinset7 5  = {0, 2} := by decide
  have fm9  : maskToFinset7 9  = {0, 3} := by decide
  have fm17 : maskToFinset7 17 = {0, 4} := by decide
  have fm33 : maskToFinset7 33 = {0, 5} := by decide
  have fm6  : maskToFinset7 6  = {1, 2} := by decide
  have fm10 : maskToFinset7 10 = {1, 3} := by decide
  have fm18 : maskToFinset7 18 = {1, 4} := by decide
  have fm34 : maskToFinset7 34 = {1, 5} := by decide
  have fm12 : maskToFinset7 12 = {2, 3} := by decide
  have fm20 : maskToFinset7 20 = {2, 4} := by decide
  have fm36 : maskToFinset7 36 = {2, 5} := by decide
  have fm7  : maskToFinset7 7  = {0, 1, 2} := by decide
  have fm11 : maskToFinset7 11 = {0, 1, 3} := by decide
  have fm21 : maskToFinset7 21 = {0, 2, 4} := by decide
  have fm38 : maskToFinset7 38 = {1, 2, 5} := by decide
  have fm56 : maskToFinset7 56 = {3, 4, 5} := by decide
  have fm51 : maskToFinset7 51 = {0, 1, 4, 5} := by decide
  have fm45 : maskToFinset7 45 = {0, 2, 3, 5} := by decide
  have fm30 : maskToFinset7 30 = {1, 2, 3, 4} := by decide
  have fm31 : maskToFinset7 31 = {0, 1, 2, 3, 4} := by decide
  have fm47 : maskToFinset7 47 = {0, 1, 2, 3, 5} := by decide
  have fm55 : maskToFinset7 55 = {0, 1, 2, 4, 5} := by decide
  have fm59 : maskToFinset7 59 = {0, 1, 3, 4, 5} := by decide
  have fm61 : maskToFinset7 61 = {0, 2, 3, 4, 5} := by decide
  have fm62 : maskToFinset7 62 = {1, 2, 3, 4, 5} := by decide
  have fm63 : maskToFinset7 63 = {0, 1, 2, 3, 4, 5} := by decide
  simp only [form_f12, evalSparse7, fm1, fm2, fm4, fm8, fm3, fm5, fm9, fm17, fm33, fm6, fm10,
    fm18, fm34, fm12, fm20, fm36, fm7, fm11, fm21, fm38, fm56, fm51, fm45, fm30, fm31, fm47,
    fm55, fm59, fm61, fm62, fm63]
  simp only [hk_def, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, hp_AZ, hp_BZ, hp_CZ, hp_WZ, hp_XZ, hp_YZ,
    hp_AYZ, hp_BXZ, hp_CWZ] at hA hDZ hDW hDX hDY hABCZ zWXY zABC zAB zAC zBC zAZ zBZ zCZ
  push_cast
  linarith

/-- Non-Fano pure entropy vector `S_NF` (in bits) of the 7-point `GF(3)` CSS state:
`S_NF(X) = r_NF(X) + r_NF(Xᶜ) - 3`. -/
def nonFanoEntropyInt (m : Nat) : Int :=
  BVec.get rNonFanoBVec m + BVec.get rNonFanoBVec (127 ^^^ m) - 3

def nonFanoPureS : PureEntropy 7 where
  val X := (nonFanoEntropyInt (finsetToMask7 X) : ℝ)
  empty_zero := by
    have h0 : finsetToMask7 (∅ : Finset (Fin 7)) = 0 := rfl
    have he0 : nonFanoEntropyInt 0 = 0 := by rfl
    rw [h0, he0]; simp
  univ_zero := by
    have hu : finsetToMask7 (Finset.univ : Finset (Fin 7)) = 127 := by decide
    have heu : nonFanoEntropyInt 127 = 0 := by rfl
    rw [hu, heu]; simp
  purity := by
    intro X
    rw [finsetToMask7_compl X]
    have hxor : ∀ m : Fin 128, nonFanoEntropyInt (127 ^^^ m.val) = nonFanoEntropyInt m.val := by decide
    have hlt : finsetToMask7 X < 128 := by
      unfold finsetToMask7
      have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin 7 => (1 <<< i.val)) (Finset.subset_univ X)
      have huniv : (∑ i : Fin 7, (1 <<< i.val)) = 127 := by decide
      omega
    rw [hxor ⟨finsetToMask7 X, hlt⟩]

theorem f12_eval_nonFano_int :
    form_f12.foldl (fun acc ⟨m, c⟩ => acc + c * nonFanoEntropyInt m) 0 = -1 := by
  decide

theorem eval_f12_nonFanoPureS :
    evalSparse7 form_f12 nonFanoPureS.val = -1 := by
  have hfold : ∀ (ls : List (Nat × Int)) (acc : Int), sparseChunkValid ls = true →
      ((ls.foldl (fun a ⟨m, c⟩ => a + c * nonFanoEntropyInt m) acc : Int) : ℝ) =
        (acc : ℝ) + evalSparse7 ls nonFanoPureS.val := by
    intro ls
    induction ls with
    | nil => intro acc _; simp [evalSparse7]
    | cons hd tl ih =>
      intro acc hlv
      rcases hd with ⟨m, c⟩
      simp only [sparseChunkValid, List.all_cons, Bool.and_eq_true] at hlv
      have hm : m < 128 := of_decide_eq_true hlv.1
      simp only [List.foldl_cons, evalSparse7]
      have hval : nonFanoPureS.val (maskToFinset7 m) = (nonFanoEntropyInt m : ℝ) := by
        change (nonFanoEntropyInt (finsetToMask7 (maskToFinset7 m)) : ℝ) = _
        rw [finsetToMask7_maskToFinset7 m hm]
      rw [ih _ hlv.2, hval]
      push_cast
      ring
  have hvalid : sparseChunkValid form_f12 = true := by decide
  have h0 := hfold form_f12 0 hvalid
  rw [f12_eval_nonFano_int] at h0
  push_cast at h0
  linarith

/-- **M1 Proposition 4 & Theorem 3 Core (`Stab_6(Z_3) ⊄ Stab_6(Z_2)`)**:
The 31-term inequality `f_12` is nonnegative on every normal-form 7-system qubit stabilizer state
(and hence on their entire conic hull), while taking the strictly negative value `-1` on the
7-point non-Fano pure entropy vector `nonFanoPureS`. -/
theorem prop4_f12_qubit_valid_and_separates_nonFano :
    (∀ st : NormalFormQubitStab, 0 ≤ evalSparse7 form_f12 st.entropy) ∧
    evalSparse7 form_f12 nonFanoPureS.val = -1 ∧
    (∀ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → NormalFormQubitStab),
      (∀ i, 0 ≤ w i) →
      ¬ (∀ X : Finset (Fin 7), nonFanoPureS.val X = ∑ i : Fin k, w i * (sts i).entropy X)) := by
  refine ⟨f12_nonneg_of_qubit_stab, eval_f12_nonFanoPureS, ?_⟩
  intro k w sts hw heq
  have hlin : ∀ l : List (Nat × Int),
      evalSparse7 l nonFanoPureS.val = ∑ i : Fin k, w i * evalSparse7 l (sts i).entropy := by
    intro l
    induction l with
    | nil => simp [evalSparse7]
    | cons hd tl ih =>
      rcases hd with ⟨m, c⟩
      simp only [evalSparse7, heq (maskToFinset7 m), ih]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
  have hnonneg : 0 ≤ ∑ i : Fin k, w i * evalSparse7 form_f12 (sts i).entropy :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (f12_nonneg_of_qubit_stab (sts i))
  have hval := eval_f12_nonFanoPureS
  rw [hlin form_f12] at hval
  linarith

end M1Lean
