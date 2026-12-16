module

public import M1Lean.Polymatroid
public import M1Lean.AbelianPhaseSpace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Dictionary Between Stabilizer States, CSS States, and Subgroup Arrangements
(M1 Proposition 2, Supplementary Note 1 Lemmas 1.1-1.7, Doubling Corollary, and Corollary 3)

This module formalizes the complete algebraic dictionary of M1 Supplementary Note 1
(`appA_reduction.tex`):
1. Elementary `ZMod N` character duality for arbitrary finite abelian groups of exponent dividing
   `N` (`char_extend_zmod`, `nat_card_hom_zmod`, and Supplementary Lemma 1.3 `lemma1_3_proj_vs_sum`).
2. `Z_d`-qudit symplectic phase spaces `ZdPhase d m`, Lagrangian subgroups `ZdStabState d m`,
   the stabilizer entropy formula (Supplementary Lemma 1.1 `lemma1_1_stab_entropy`), self-duality
   of the lift (Supplementary Lemma 1.2 `lemma1_2_selfdual_lift`), and the subgroup-arrangement
   lift (Supplementary Lemma 1.4 `lemma1_4_stab_lift`).
3. CSS states over `Z_d` (Supplementary Lemma 1.5 `lemma1_5_css_entropy`, proved both via the
   Lagrangian subgroup `C × C^⊥` and via explicit complex density-matrix coset orthogonality
   `ρ_X^2 = (|K_X| / |pr_X C|) • ρ_X`), realization of arbitrary exponent-`d` subgroup arrangements
   by classical codes (Supplementary Lemma 1.6 `lemma1_6_subgroup_realize_code`), M1 Proposition 2
   (`prop2_dictionary_reduction`), the CSS doubling corollary (`cor_doubling_css`), rank-cone
   duality (Supplementary Lemma 1.7 `lemma1_7_dual_preserves_rank`), and balanced inequalities
   (M1 Corollary 3 `cor3_balanced_inequalities`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace M1Lean

private noncomputable instance instFiniteAddMonoidHom {A B : Type*} [AddZeroClass A] [AddZeroClass B]
    [Finite A] [Finite B] : Finite (A →+ B) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

private noncomputable instance instFintypeAddMonoidHom {A B : Type*} [AddZeroClass A] [AddZeroClass B]
    [Fintype A] [Fintype B] : Fintype (A →+ B) := by
  classical
  exact Fintype.ofInjective DFunLike.coe DFunLike.coe_injective

/-! ## Elementary `ZMod N` Character Duality -/

section ZModCharacterDuality

/-- If `N = m * q` (`N > 0`) and `q • z = 0` in `ZMod N`, then `z = m • y` for some `y : ZMod N`. -/
theorem zmod_exists_nsmul_eq {N m q : ℕ} [NeZero N] (hN : N = m * q) {z : ZMod N}
    (hqz : q • z = 0) : ∃ y : ZMod N, m • y = z := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp at hN; omega
    · exact h
  have hcast : ((q * z.val : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_mul, ← nsmul_eq_mul, ZMod.natCast_zmod_val]
    exact hqz
  have hdvd : N ∣ q * z.val := (ZMod.natCast_eq_zero_iff (q * z.val) N).mp hcast
  have hdvd' : q * m ∣ q * z.val := by
    have hqm : q * m = N := by rw [hN, mul_comm]
    exact hqm.symm ▸ hdvd
  have hm : m ∣ z.val := Nat.dvd_of_mul_dvd_mul_left hqpos hdvd'
  rcases hm with ⟨r, hr⟩
  refine ⟨(r : ZMod N), ?_⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← hr, ZMod.natCast_zmod_val]

/-- The fiber `{y : ZMod N // m • y = z}` is in bijection with `Fin m` when `N = m * q` and
`q • z = 0`. -/
noncomputable def zmodNsmulFiberEquiv {N m q : ℕ} [NeZero N] (hN : N = m * q) {z : ZMod N}
    (hqz : q • z = 0) : {y : ZMod N // m • y = z} ≃ Fin m := by
  classical
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hN; omega
    · exact h
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp at hN; omega
    · exact h
  let y0 : ZMod N := Classical.choose (zmod_exists_nsmul_eq hN hqz)
  have hy0 : m • y0 = z := Classical.choose_spec (zmod_exists_nsmul_eq hN hqz)
  have hq_dvd : ∀ y : ZMod N, m • y = z → q ∣ (y - y0).val := by
    intro y hy
    have hdiff : m • (y - y0) = 0 := by rw [smul_sub, hy, hy0, sub_self]
    have hcast : ((m * (y - y0).val : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_mul, ← nsmul_eq_mul, ZMod.natCast_zmod_val]
      exact hdiff
    have hdvd : N ∣ m * (y - y0).val := (ZMod.natCast_eq_zero_iff _ N).mp hcast
    have hdvd' : m * q ∣ m * (y - y0).val := hN ▸ hdvd
    exact Nat.dvd_of_mul_dvd_mul_left hmpos hdvd'
  exact
    { toFun := fun y =>
        ⟨(y.1 - y0).val / q, by
          have hlt : (y.1 - y0).val < N := ZMod.val_lt (y.1 - y0)
          have hlt' : (y.1 - y0).val < q * m := by
            have hqm : N = q * m := by rw [hN, mul_comm]
            exact hqm ▸ hlt
          exact Nat.div_lt_of_lt_mul hlt'⟩
      invFun := fun j =>
        ⟨y0 + ((j.1 * q : ℕ) : ZMod N), by
          rw [smul_add, hy0, nsmul_eq_mul, ← Nat.cast_mul]
          have hmul : m * (j.1 * q) = j.1 * N := by rw [hN]; ring
          rw [hmul, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]⟩
      left_inv := fun y => by
        apply Subtype.ext
        have hd : q ∣ (y.1 - y0).val := hq_dvd y.1 y.2
        have hmul : (y.1 - y0).val / q * q = (y.1 - y0).val := Nat.div_mul_cancel hd
        change y0 + (((y.1 - y0).val / q * q : ℕ) : ZMod N) = y.1
        rw [hmul, ZMod.natCast_zmod_val, add_sub_cancel]
      right_inv := fun j => by
        apply Fin.ext
        have hlt : j.1 * q < N := by
          have h1 : j.1 * q < m * q := Nat.mul_lt_mul_of_pos_right j.2 hqpos
          omega
        have hval : (y0 + ((j.1 * q : ℕ) : ZMod N) - y0).val = j.1 * q := by
          rw [add_sub_cancel_left]
          exact ZMod.val_natCast_of_lt hlt
        change (y0 + ((j.1 * q : ℕ) : ZMod N) - y0).val / q = j.1
        rw [hval, Nat.mul_div_cancel _ hqpos] }

/-- Single-step extension from `A` to `A' = A ⊔ zmultiples x` for `ZMod N`-valued characters. -/
private theorem char_step_extend_and_card {B : Type*} [AddCommGroup B] [Fintype B]
    {N : ℕ} [NeZero N] (hExp : ∀ b : B, N • b = 0)
    (A : AddSubgroup B) (x : B) :
    let A' : AddSubgroup B := A ⊔ AddSubgroup.zmultiples x
    let res : (↥A' →+ ZMod N) →+ (↥A →+ ZMod N) :=
      { toFun := fun ψ => ψ.comp (AddSubgroup.inclusion le_sup_left)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    Function.Surjective res ∧
    Nat.card (↥A' →+ ZMod N) * Nat.card ↥A = Nat.card (↥A →+ ZMod N) * Nat.card ↥A' := by
  classical
  intro A' res
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hex : ∃ k : ℕ, 0 < k ∧ k • x ∈ A := ⟨N, hNpos, by rw [hExp x]; exact A.zero_mem⟩
  let m : ℕ := Nat.find hex
  have hm_spec : 0 < m ∧ m • x ∈ A := Nat.find_spec hex
  have hm_pos : 0 < m := hm_spec.1
  have hm_mem : m • x ∈ A := hm_spec.2
  have hA_le : A ≤ A' := le_sup_left
  have hZ_le : AddSubgroup.zmultiples x ≤ A' := le_sup_right
  have hm_dvd_nat : ∀ k : ℕ, k • x ∈ A → m ∣ k := by
    intro k hk
    have hrem : (k % m) • x ∈ A := by
      have hdiv : m * (k / m) + k % m = k := Nat.div_add_mod k m
      have h1 : (m * (k / m)) • x ∈ A := by
        rw [mul_comm, mul_nsmul']
        exact A.nsmul_mem hm_mem (k / m)
      have h2 : (m * (k / m)) • x + (k % m) • x = k • x := by
        rw [← add_nsmul, hdiv]
      have h3 : (k % m) • x = k • x - (m * (k / m)) • x := eq_sub_of_add_eq' h2
      rw [h3]
      exact A.sub_mem hk h1
    rcases Nat.eq_zero_or_pos (k % m) with h0 | hpos
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      exact Nat.find_min hex (Nat.mod_lt k hm_pos) ⟨hpos, hrem⟩
  have hm_dvd_int : ∀ k : ℤ, k • x ∈ A → (m : ℤ) ∣ k := by
    intro k hk
    have hmod_nonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by exact_mod_cast hm_pos.ne')
    have hmod_lt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hm_pos)
    let r : ℕ := (k % (m : ℤ)).toNat
    have hr_cast : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hr_lt : r < m := by omega
    have hdiv : (m : ℤ) * (k / (m : ℤ)) + (r : ℤ) = k := by
      rw [hr_cast]; exact Int.mul_ediv_add_emod k (m : ℤ)
    have h1 : ((m : ℤ) * (k / (m : ℤ))) • x ∈ A := by
      rw [mul_comm, mul_zsmul]
      have hm_z : (m : ℤ) • x ∈ A := by simpa [natCast_zsmul] using hm_mem
      exact A.zsmul_mem hm_z (k / (m : ℤ))
    have h2 : (r : ℕ) • x ∈ A := by
      have hEq : (r : ℤ) • x = k • x - ((m : ℤ) * (k / (m : ℤ))) • x := by
        apply eq_sub_of_add_eq'
        rw [← add_zsmul, hdiv]
      rw [← natCast_zsmul, hEq]
      exact A.sub_mem hk h1
    have hd : m ∣ r := hm_dvd_nat r h2
    have hr0 : r = 0 := by
      rcases hd with ⟨t, ht⟩
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp at ht; exact ht
      · have : m ≤ m * t := Nat.le_mul_of_pos_right m htpos
        omega
    have hmod0 : k % (m : ℤ) = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hmod0
  have hm_dvd_N : m ∣ N := hm_dvd_nat N (by rw [hExp x]; exact A.zero_mem)
  rcases hm_dvd_N with ⟨q, hNq⟩
  have hdecomp : ∀ u : ↥A', ∃! p : ↥A × Fin m, p.1.1 + (p.2.1 : ℕ) • x = u.1 := by
    intro u
    rcases AddSubgroup.mem_sup.mp u.2 with ⟨a, ha, z, hz, hau⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hz with ⟨k, rfl⟩
    let r : ℕ := (k % (m : ℤ)).toNat
    have hmod_nonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by exact_mod_cast hm_pos.ne')
    have hmod_lt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hm_pos)
    have hr_cast : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hr_lt : r < m := by omega
    have hdiv : (m : ℤ) * (k / (m : ℤ)) + (r : ℤ) = k := by
      rw [hr_cast]; exact Int.mul_ediv_add_emod k (m : ℤ)
    have hqmem : (k / (m : ℤ)) • (m • x) ∈ A := A.zsmul_mem hm_mem (k / (m : ℤ))
    refine ⟨(⟨a + (k / (m : ℤ)) • (m • x), A.add_mem ha hqmem⟩, ⟨r, hr_lt⟩), ?_, ?_⟩
    · change a + (k / (m : ℤ)) • (m • x) + r • x = u.1
      rw [← hau, add_assoc]
      congr 1
      rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, mul_comm (k / (m : ℤ)) (m : ℤ),
          ← add_zsmul, hdiv]
    · rintro ⟨⟨a', ha'⟩, ⟨r', hr'⟩⟩ hEq
      have h1 : a' + r' • x = a + (k / (m : ℤ)) • (m • x) + r • x := by
        change a' + r' • x = u.1 at hEq
        rw [hEq, ← hau, add_assoc]
        congr 1
        rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, mul_comm (k / (m : ℤ)) (m : ℤ),
            ← add_zsmul, hdiv]
      have hdiff : ((r' : ℤ) - (r : ℤ)) • x = (a + (k / (m : ℤ)) • (m • x)) - a' := by
        rw [sub_zsmul, natCast_zsmul, natCast_zsmul]
        have h2 : r' • x + a' = a + (k / (m : ℤ)) • (m • x) + r • x := by rw [add_comm, h1]
        apply eq_sub_of_add_eq
        have hstep : r' • x + -(r • x) + a' = (r' • x + a') - r • x := by abel
        rw [hstep, h2]; abel
      have hmem : ((r' : ℤ) - (r : ℤ)) • x ∈ A := by
        rw [hdiff]; exact A.sub_mem (A.add_mem ha hqmem) ha'
      have hdvd : (m : ℤ) ∣ (r' : ℤ) - (r : ℤ) := hm_dvd_int _ hmem
      have hrr : r' = r := by
        rcases hdvd with ⟨t, ht⟩
        have hlt1 : -(m : ℤ) < (r' : ℤ) - (r : ℤ) := by omega
        have hlt2 : (r' : ℤ) - (r : ℤ) < (m : ℤ) := by omega
        have ht0 : t = 0 := by nlinarith
        have hsub0 : (r' : ℤ) - (r : ℤ) = 0 := by rw [ht, ht0, mul_zero]
        omega
      have haa : a' = a + (k / (m : ℤ)) • (m • x) := by
        rw [hrr] at hdiff
        have h0 : ((r : ℤ) - (r : ℤ)) • x = 0 := by simp
        rw [h0] at hdiff
        exact (sub_eq_zero.mp hdiff.symm).symm
      exact Prod.ext (Subtype.ext haa) (Fin.ext hrr)
  let eA' : ↥A' ≃ ↥A × Fin m :=
    { toFun := fun u => Classical.choose (hdecomp u)
      invFun := fun p =>
        ⟨p.1.1 + (p.2.1 : ℕ) • x,
          A'.add_mem (hA_le p.1.2)
            (hZ_le (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x) p.2.1))⟩
      left_inv := fun u => Subtype.ext (Classical.choose_spec (hdecomp u)).1
      right_inv := fun p => by
        let u : ↥A' :=
          ⟨p.1.1 + (p.2.1 : ℕ) • x,
            A'.add_mem (hA_le p.1.2)
              (hZ_le (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x) p.2.1))⟩
        exact ((Classical.choose_spec (hdecomp u)).2 p rfl).symm }
  have hcardA' : Nat.card ↥A' = Nat.card ↥A * m := by
    rw [Nat.card_congr eA', Nat.card_prod]
    simp [Nat.card_eq_fintype_card]
  let xA' : ↥A' := ⟨x, hZ_le (AddSubgroup.mem_zmultiples x)⟩
  let toPair : (↥A' →+ ZMod N) → Σ χ : (↥A →+ ZMod N), {y : ZMod N // m • y = χ ⟨m • x, hm_mem⟩} :=
    fun ψ => ⟨res ψ, ⟨ψ xA', by rw [← map_nsmul]; rfl⟩⟩
  let fromPair : (Σ χ : (↥A →+ ZMod N), {y : ZMod N // m • y = χ ⟨m • x, hm_mem⟩}) → (↥A' →+ ZMod N) :=
    fun ⟨χ, ⟨y, hy⟩⟩ =>
      { toFun := fun u => χ (eA' u).1 + ((eA' u).2.1 : ℕ) • y
        map_zero' := by
          have hz : eA' 0 = (0, ⟨0, hm_pos⟩) :=
            ((Classical.choose_spec (hdecomp 0)).2 (0, ⟨0, hm_pos⟩) (by simp)).symm
          rw [hz]; simp
        map_add' := fun u1 u2 => by
          set p1 := eA' u1
          set p2 := eA' u2
          have hu1 : p1.1.1 + (p1.2.1 : ℕ) • x = u1.1 := (Classical.choose_spec (hdecomp u1)).1
          have hu2 : p2.1.1 + (p2.2.1 : ℕ) • x = u2.1 := (Classical.choose_spec (hdecomp u2)).1
          by_cases hlt : p1.2.1 + p2.2.1 < m
          · have hsum : eA' (u1 + u2) = (p1.1 + p2.1, ⟨p1.2.1 + p2.2.1, hlt⟩) := by
              have hEq : (p1.1 + p2.1).1 + (p1.2.1 + p2.2.1) • x = (u1 + u2).1 := by
                change p1.1.1 + p2.1.1 + (p1.2.1 + p2.2.1) • x = u1.1 + u2.1
                rw [add_nsmul, ← hu1, ← hu2]; abel
              exact ((Classical.choose_spec (hdecomp (u1 + u2))).2 _ hEq).symm
            rw [hsum, map_add, add_nsmul]; abel
          · have hge : m ≤ p1.2.1 + p2.2.1 := Nat.le_of_not_lt hlt
            have hr3 : p1.2.1 + p2.2.1 - m < m := by omega
            have hsum : eA' (u1 + u2) =
                (p1.1 + p2.1 + ⟨m • x, hm_mem⟩, ⟨p1.2.1 + p2.2.1 - m, hr3⟩) := by
              have hEq : (p1.1 + p2.1 + ⟨m • x, hm_mem⟩).1 + (p1.2.1 + p2.2.1 - m) • x = (u1 + u2).1 := by
                change p1.1.1 + p2.1.1 + m • x + (p1.2.1 + p2.2.1 - m) • x = u1.1 + u2.1
                have hadd : m + (p1.2.1 + p2.2.1 - m) = p1.2.1 + p2.2.1 := Nat.add_sub_of_le hge
                rw [add_assoc, ← add_nsmul, hadd, add_nsmul, ← hu1, ← hu2]; abel
              exact ((Classical.choose_spec (hdecomp (u1 + u2))).2 _ hEq).symm
            rw [hsum, map_add, map_add, ← hy]
            have hadd : m + (p1.2.1 + p2.2.1 - m) = p1.2.1 + p2.2.1 := Nat.add_sub_of_le hge
            have hy_add : m • y + (p1.2.1 + p2.2.1 - m) • y = p1.2.1 • y + p2.2.1 • y := by
              rw [← add_nsmul, hadd, add_nsmul]
            calc χ p1.1 + χ p2.1 + m • y + (p1.2.1 + p2.2.1 - m) • y
                = χ p1.1 + χ p2.1 + (m • y + (p1.2.1 + p2.2.1 - m) • y) := by abel
              _ = χ p1.1 + χ p2.1 + (p1.2.1 • y + p2.2.1 • y) := by rw [hy_add]
              _ = (χ p1.1 + p1.2.1 • y) + (χ p2.1 + p2.2.1 • y) := by abel }
  have hres_from : ∀ (χ : ↥A →+ ZMod N) (y : ZMod N) (hy : m • y = χ ⟨m • x, hm_mem⟩),
      res (fromPair ⟨χ, ⟨y, hy⟩⟩) = χ := by
    intro χ y hy
    ext a
    have ha_eq : eA' ⟨a.1, hA_le a.2⟩ = (a, ⟨0, hm_pos⟩) :=
      ((Classical.choose_spec (hdecomp ⟨a.1, hA_le a.2⟩)).2 (a, ⟨0, hm_pos⟩) (by simp)).symm
    change χ (eA' ⟨a.1, hA_le a.2⟩).1 + ((eA' ⟨a.1, hA_le a.2⟩).2.1 : ℕ) • y = χ a
    rw [ha_eq]; simp
  have hx_from : ∀ (χ : ↥A →+ ZMod N) (y : ZMod N) (hy : m • y = χ ⟨m • x, hm_mem⟩),
      fromPair ⟨χ, ⟨y, hy⟩⟩ xA' = y := by
    intro χ y hy
    by_cases hm1 : m = 1
    · have hxA : x ∈ A := by simpa [hm1] using hm_mem
      have hx_eq : eA' xA' = (⟨x, hxA⟩, ⟨0, hm_pos⟩) :=
        ((Classical.choose_spec (hdecomp xA')).2 (⟨x, hxA⟩, ⟨0, hm_pos⟩) (by simp [xA'])).symm
      change χ (eA' xA').1 + ((eA' xA').2.1 : ℕ) • y = y
      rw [hx_eq]
      simp only [zero_smul, add_zero]
      have hEq : (⟨m • x, hm_mem⟩ : ↥A) = ⟨x, hxA⟩ := Subtype.ext (by simp [hm1])
      simpa [hm1, hEq] using hy.symm
    · have h1lt : 1 < m := by omega
      have hx_eq : eA' xA' = (0, ⟨1, h1lt⟩) :=
        ((Classical.choose_spec (hdecomp xA')).2 (0, ⟨1, h1lt⟩) (by simp [xA'])).symm
      change χ (eA' xA').1 + ((eA' xA').2.1 : ℕ) • y = y
      rw [hx_eq]; simp
  have eHom : (↥A' →+ ZMod N) ≃ Σ χ : (↥A →+ ZMod N), {y : ZMod N // m • y = χ ⟨m • x, hm_mem⟩} :=
    { toFun := toPair
      invFun := fromPair
      left_inv := fun ψ => by
        ext u
        set p := eA' u
        have hu : u = ⟨p.1.1, hA_le p.1.2⟩ + (p.2.1 : ℕ) • xA' :=
          Subtype.ext (Classical.choose_spec (hdecomp u)).1.symm
        change ψ ⟨p.1.1, hA_le p.1.2⟩ + p.2.1 • ψ xA' = ψ u
        conv_rhs => rw [hu, map_add, map_nsmul]
      right_inv := fun ⟨χ, ⟨y, hy⟩⟩ => by
        have hmk : ∀ {a1 a2 : ↥A →+ ZMod N} {b1 b2 : ZMod N}
            {h1 : m • b1 = a1 ⟨m • x, hm_mem⟩} {h2 : m • b2 = a2 ⟨m • x, hm_mem⟩},
            a1 = a2 → b1 = b2 →
            (⟨a1, ⟨b1, h1⟩⟩ : Σ a : (↥A →+ ZMod N), {b : ZMod N // m • b = a ⟨m • x, hm_mem⟩}) =
              ⟨a2, ⟨b2, h2⟩⟩ := by
          rintro _ _ _ _ _ _ rfl rfl; rfl
        exact hmk (hres_from χ y hy) (hx_from χ y hy) }
  have hqz_all : ∀ χ : ↥A →+ ZMod N, q • χ ⟨m • x, hm_mem⟩ = 0 := by
    intro χ
    rw [← map_nsmul]
    have h0 : q • (⟨m • x, hm_mem⟩ : ↥A) = 0 := by
      apply Subtype.ext
      change q • (m • x) = 0
      rw [← mul_nsmul', mul_comm, ← hNq, hExp x]
    rw [h0, map_zero]
  have hsurj : Function.Surjective res := by
    intro χ
    rcases zmod_exists_nsmul_eq hNq (hqz_all χ) with ⟨y, hy⟩
    exact ⟨fromPair ⟨χ, ⟨y, hy⟩⟩, hres_from χ y hy⟩
  have eProd : (↥A' →+ ZMod N) ≃ (↥A →+ ZMod N) × Fin m :=
    eHom.trans (Equiv.sigmaEquivProdOfEquiv fun χ => zmodNsmulFiberEquiv hNq (hqz_all χ))
  have hcardHom : Nat.card (↥A' →+ ZMod N) = Nat.card (↥A →+ ZMod N) * m := by
    rw [Nat.card_congr eProd, Nat.card_prod]
    simp [Nat.card_eq_fintype_card]
  refine ⟨hsurj, ?_⟩
  rw [hcardHom, hcardA']
  ring

private theorem char_extend_aux {B : Type*} [AddCommGroup B] [Fintype B]
    {N : ℕ} [NeZero N] (hExp : ∀ b : B, N • b = 0) :
    ∀ (k : ℕ) (A : AddSubgroup B), Fintype.card B - Nat.card ↥A ≤ k →
      (∀ χ : ↥A →+ ZMod N, ∃ ψ : B →+ ZMod N, ψ.comp A.subtype = χ) ∧
      Nat.card (B →+ ZMod N) * Nat.card ↥A = Nat.card (↥A →+ ZMod N) * Nat.card B := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hk
    have hle : Nat.card ↥A ≤ Fintype.card B := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have heq : Nat.card ↥A = Nat.card B := by
      have hcardB : Nat.card B = Fintype.card B := Nat.card_eq_fintype_card
      omega
    have hbij : Function.Bijective A.subtype :=
      bijective_of_injective_of_card_eq Subtype.val_injective heq
    let eTop : ↥A ≃+ B := AddEquiv.ofBijective A.subtype hbij
    refine ⟨?_, ?_⟩
    · intro χ
      refine ⟨χ.comp eTop.symm.toAddMonoidHom, ?_⟩
      ext a
      change χ (eTop.symm (eTop a)) = χ a
      rw [eTop.symm_apply_apply]
    · have eHom : (B →+ ZMod N) ≃ (↥A →+ ZMod N) :=
        { toFun := fun ψ => ψ.comp eTop.toAddMonoidHom
          invFun := fun χ => χ.comp eTop.symm.toAddMonoidHom
          left_inv := fun ψ => by ext b; simp
          right_inv := fun χ => by ext a; simp }
      rw [Nat.card_congr eHom, heq]
  | succ k ih =>
    intro A hk
    by_cases htop : ∀ x : B, x ∈ A
    · have heq : Nat.card ↥A = Nat.card B := by
        have eTop : ↥A ≃ B :=
          { toFun := Subtype.val
            invFun := fun b => ⟨b, htop b⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Nat.card_congr eTop
      have h0 : Fintype.card B - Nat.card ↥A ≤ k := by
        rw [heq, Nat.card_eq_fintype_card, Nat.sub_self]; exact Nat.zero_le k
      exact ih A h0
    · push Not at htop
      rcases htop with ⟨x, hx⟩
      let A' : AddSubgroup B := A ⊔ AddSubgroup.zmultiples x
      have hA_le : A ≤ A' := le_sup_left
      have hZ_le : AddSubgroup.zmultiples x ≤ A' := le_sup_right
      have hstep := char_step_extend_and_card hExp A x
      have hlt : Nat.card ↥A < Nat.card ↥A' := by
        have hle : Nat.card ↥A ≤ Nat.card ↥A' := nat_card_subgroup_mono hA_le
        by_contra hnot
        have heq : Nat.card ↥A = Nat.card ↥A' := by omega
        have hsurj := (bijective_of_injective_of_card_eq
          (AddSubgroup.inclusion_injective hA_le) heq).2
        rcases hsurj ⟨x, hZ_le (AddSubgroup.mem_zmultiples x)⟩ with ⟨⟨a, ha⟩, hEq⟩
        have hxa : a = x := congrArg Subtype.val hEq
        exact hx (hxa ▸ ha)
      have hk' : Fintype.card B - Nat.card ↥A' ≤ k := by omega
      have hih := ih A' hk'
      refine ⟨?_, ?_⟩
      · intro χ
        rcases hstep.1 χ with ⟨χ', hχ'⟩
        rcases hih.1 χ' with ⟨ψ, hψ⟩
        refine ⟨ψ, ?_⟩
        ext a
        have h1 : ψ a.1 = χ' ⟨a.1, hA_le a.2⟩ :=
          congrArg (fun f => f ⟨a.1, hA_le a.2⟩) hψ
        have h2 : χ' ⟨a.1, hA_le a.2⟩ = χ a :=
          congrArg (fun f => f a) hχ'
        exact h1.trans h2
      · have hpos : 0 < Nat.card ↥A' := Nat.card_pos
        have h1 := hih.2
        have h2 := hstep.2
        have hmul : Nat.card (B →+ ZMod N) * Nat.card ↥A * Nat.card ↥A' =
            Nat.card (↥A →+ ZMod N) * Nat.card B * Nat.card ↥A' := by
          calc Nat.card (B →+ ZMod N) * Nat.card ↥A * Nat.card ↥A'
              = (Nat.card (B →+ ZMod N) * Nat.card ↥A') * Nat.card ↥A := by ring
            _ = (Nat.card (↥A' →+ ZMod N) * Nat.card B) * Nat.card ↥A := by rw [h1]
            _ = (Nat.card (↥A' →+ ZMod N) * Nat.card ↥A) * Nat.card B := by ring
            _ = (Nat.card (↥A →+ ZMod N) * Nat.card ↥A') * Nat.card B := by rw [h2]
            _ = Nat.card (↥A →+ ZMod N) * Nat.card B * Nat.card ↥A' := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Every `ZMod N`-valued character on a subgroup `A ≤ B` of a finite abelian group `B` of exponent
dividing `N` extends to `B`. -/
theorem char_extend_zmod {B : Type*} [AddCommGroup B] [Fintype B]
    {N : ℕ} [NeZero N] (hExp : ∀ b : B, N • b = 0) (A : AddSubgroup B) :
    ∀ χ : ↥A →+ ZMod N, ∃ ψ : B →+ ZMod N, ψ.comp A.subtype = χ :=
  (char_extend_aux hExp (Fintype.card B) A (Nat.sub_le _ _)).1

/-- The `ZMod N`-character group of any finite abelian group `B` of exponent dividing `N` has the
same cardinality as `B`. -/
theorem nat_card_hom_zmod {B : Type*} [AddCommGroup B] [Fintype B]
    {N : ℕ} [NeZero N] (hExp : ∀ b : B, N • b = 0) :
    Nat.card (B →+ ZMod N) = Nat.card B := by
  have h := (char_extend_aux hExp (Fintype.card B) ⊥ (Nat.sub_le _ _)).2
  have hbot : Nat.card ↥(⊥ : AddSubgroup B) = 1 := by
    have e : ↥(⊥ : AddSubgroup B) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, AddSubgroup.zero_mem _⟩
        left_inv := fun x => Subtype.ext (AddSubgroup.mem_bot.mp x.2).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  have hhom_bot : Nat.card (↥(⊥ : AddSubgroup B) →+ ZMod N) = 1 := by
    have e : (↥(⊥ : AddSubgroup B) →+ ZMod N) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => 0
        left_inv := fun f => by
          ext x
          have hx : x = 0 := Subtype.ext (AddSubgroup.mem_bot.mp x.2)
          rw [hx]; simp
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  rw [hbot, hhom_bot, mul_one, one_mul] at h
  exact h

/-- `ZMod N`-characters preserve any exponent dividing `N`. -/
theorem hom_zmod_exp {B : Type*} [AddCommGroup B] {N d : ℕ}
    (hExp : ∀ b : B, d • b = 0) (χ : B →+ ZMod N) : d • χ = 0 := by
  ext b
  change d • χ b = 0
  rw [← map_nsmul, hExp b, map_zero]

/-- Cardinality of the dual image `|im (φ^*)| = |im φ|` for `ZMod N`-valued characters. -/
theorem nat_card_dual_range_eq_range {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {N : ℕ} [NeZero N]
    (hExpB : ∀ b : B, N • b = 0) (φ : A →+ B) :
    let dualφ : (B →+ ZMod N) →+ (A →+ ZMod N) :=
      { toFun := fun χ => χ.comp φ
        map_zero' := AddMonoidHom.ext fun _ => rfl
        map_add' := fun _ _ => AddMonoidHom.ext fun _ => rfl }
    Nat.card ↥dualφ.range = Nat.card ↥φ.range := by
  classical
  intro dualφ
  have hExpR : ∀ x : ↥φ.range, N • x = 0 := fun x => Subtype.ext (hExpB x.1)
  let e : ↥dualφ.range ≃ (↥φ.range →+ ZMod N) :=
    { toFun := fun f =>
        { toFun := fun y => f.1 (Classical.choose y.2)
          map_zero' := by
            rcases f.2 with ⟨χ, hχ⟩
            rw [← hχ]
            change χ (φ (Classical.choose (0 : ↥φ.range).2)) = 0
            have ha : φ (Classical.choose (0 : ↥φ.range).2) = 0 :=
              Classical.choose_spec (0 : ↥φ.range).2
            rw [ha, map_zero]
          map_add' := fun y1 y2 => by
            rcases f.2 with ⟨χ, hχ⟩
            rw [← hχ]
            have h1 : φ (Classical.choose y1.2) = y1.1 := Classical.choose_spec y1.2
            have h2 : φ (Classical.choose y2.2) = y2.1 := Classical.choose_spec y2.2
            have h12 : φ (Classical.choose (y1 + y2).2) = y1.1 + y2.1 :=
              Classical.choose_spec (y1 + y2).2
            change χ (φ (Classical.choose (y1 + y2).2)) =
              χ (φ (Classical.choose y1.2)) + χ (φ (Classical.choose y2.2))
            rw [h12, h1, h2, map_add] }
      invFun := fun η =>
        let χ := Classical.choose (char_extend_zmod hExpB φ.range η)
        ⟨dualφ χ, ⟨χ, rfl⟩⟩
      left_inv := fun f => by
        apply Subtype.ext
        rcases f.2 with ⟨χ0, hχ0⟩
        ext a
        let η : ↥φ.range →+ ZMod N :=
          { toFun := fun y => f.1 (Classical.choose y.2)
            map_zero' := by
              rw [← hχ0]
              change χ0 (φ (Classical.choose (0 : ↥φ.range).2)) = 0
              have ha : φ (Classical.choose (0 : ↥φ.range).2) = 0 :=
                Classical.choose_spec (0 : ↥φ.range).2
              rw [ha, map_zero]
            map_add' := fun y1 y2 => by
              rw [← hχ0]
              have h1 : φ (Classical.choose y1.2) = y1.1 := Classical.choose_spec y1.2
              have h2 : φ (Classical.choose y2.2) = y2.1 := Classical.choose_spec y2.2
              have h12 : φ (Classical.choose (y1 + y2).2) = y1.1 + y2.1 :=
                Classical.choose_spec (y1 + y2).2
              change χ0 (φ (Classical.choose (y1 + y2).2)) =
                χ0 (φ (Classical.choose y1.2)) + χ0 (φ (Classical.choose y2.2))
              rw [h12, h1, h2, map_add] }
        have hspec := Classical.choose_spec (char_extend_zmod hExpB φ.range η)
        have hval : (Classical.choose (char_extend_zmod hExpB φ.range η)) (φ a) =
            η ⟨φ a, ⟨a, rfl⟩⟩ :=
          congrArg (fun g => g ⟨φ a, ⟨a, rfl⟩⟩) hspec
        change (Classical.choose (char_extend_zmod hExpB φ.range η)) (φ a) = f.1 a
        rw [hval]
        change f.1 (Classical.choose (⟨φ a, ⟨a, rfl⟩⟩ : ↥φ.range).2) = f.1 a
        rw [← hχ0]
        change χ0 (φ (Classical.choose (⟨φ a, ⟨a, rfl⟩⟩ : ↥φ.range).2)) = χ0 (φ a)
        rw [Classical.choose_spec (⟨φ a, ⟨a, rfl⟩⟩ : ↥φ.range).2]
      right_inv := fun η => by
        ext y
        have hspec := Classical.choose_spec (char_extend_zmod hExpB φ.range η)
        change (Classical.choose (char_extend_zmod hExpB φ.range η))
          (φ (Classical.choose y.2)) = η y
        rw [Classical.choose_spec y.2]
        exact congrArg (fun g => g y) hspec }
  rw [Nat.card_congr e, nat_card_hom_zmod hExpR]

/-- Coordinate projection of `∀ i : Fin n, Q i` onto a subset `X : Finset (Fin n)`. -/
def projCoords {n : ℕ} {Q : Fin n → Type*} [∀ i, AddCommGroup (Q i)]
    (X : Finset (Fin n)) : (∀ i : Fin n, Q i) →+ (∀ i : Fin n, Q i) where
  toFun v i := if i ∈ X then v i else 0
  map_zero' := by funext i; split_ifs <;> rfl
  map_add' u v := by funext i; by_cases h : i ∈ X <;> simp [h]

/-- **M1 Supplementary Lemma 1.3 (`lem:A-proj`, Projections versus sums)**:
For any subgroup `Λ ≤ ∀ i : Fin n, Q i` of finite abelian groups of exponent dividing `d`,
the dual coordinate subgroups `U i = im (φ_i^*) ≤ (↥Λ →+ ZMod d)` satisfy
`|pr_X Λ| = |∑_{i ∈ X} U_i|` for every `X : Finset (Fin n)`. -/
theorem lemma1_3_proj_vs_sum {n d : ℕ} [NeZero d] {Q : Fin n → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Fintype (Q i)]
    (hExp : ∀ i (q : Q i), d • q = 0)
    (Λ : AddSubgroup (∀ i : Fin n, Q i)) :
    let U : Fin n → AddSubgroup (↥Λ →+ ZMod d) := fun i =>
      AddMonoidHom.range
        { toFun := fun χ : Q i →+ ZMod d =>
            { toFun := fun v => χ (v.1 i)
              map_zero' := by simp
              map_add' := fun _ _ => by simp }
          map_zero' := AddMonoidHom.ext fun _ => rfl
          map_add' := fun _ _ => AddMonoidHom.ext fun _ => rfl }
    ∀ X : Finset (Fin n),
      Nat.card ↥(Λ.map (projCoords X)) = Nat.card ↥(subsum U X) := by
  classical
  intro U X
  let φX : ↥Λ →+ (∀ i : Fin n, Q i) := (projCoords X).comp Λ.subtype
  have hExpAll : ∀ v : (∀ i : Fin n, Q i), d • v = 0 := fun v => by ext i; exact hExp i (v i)
  have hrange_eq : φX.range = Λ.map (projCoords X) := by
    ext v; simp [φX, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  let dualφX : ((∀ i : Fin n, Q i) →+ ZMod d) →+ (↥Λ →+ ZMod d) :=
    { toFun := fun χ => χ.comp φX
      map_zero' := AddMonoidHom.ext fun _ => rfl
      map_add' := fun _ _ => AddMonoidHom.ext fun _ => rfl }
  have hdual_range : dualφX.range = subsum U X := by
    ext ψ
    constructor
    · rintro ⟨χ, rfl⟩
      have hdecomp : dualφX χ = ∑ i ∈ X,
          ({ toFun := fun v : ↥Λ => χ (Pi.single i (v.1 i))
             map_zero' := by simp
             map_add' := fun _ _ => by simp [Pi.single_add] } : ↥Λ →+ ZMod d) := by
        ext v
        have hsum_app : ∀ (S : Finset (Fin n)) (F : Fin n → (↥Λ →+ ZMod d)) (x : ↥Λ),
            (∑ i ∈ S, F i) x = ∑ i ∈ S, F i x := by
          intro S F x
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hsum_app]
        change χ (projCoords X v.1) = ∑ i ∈ X, χ (Pi.single i (v.1 i))
        have hv : projCoords X v.1 = ∑ i ∈ X, Pi.single i (v.1 i) := by
          ext j
          rw [Finset.sum_apply]
          change (if j ∈ X then v.1 j else 0) = ∑ i ∈ X, Pi.single i (v.1 i) j
          by_cases hj : j ∈ X
          · simp only [hj, ↓reduceIte]
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
            · intro h; exact absurd hj h
          · simp only [hj, ↓reduceIte]
            rw [Finset.sum_eq_zero]
            intro i hi
            have hij : j ≠ i := fun h => hj (h ▸ hi)
            simp [Pi.single_eq_of_ne hij]
        rw [hv, map_sum]
      rw [hdecomp]
      refine AddSubgroup.sum_mem _ fun i hi => ?_
      have hmemUi : ({ toFun := fun v : ↥Λ => χ (Pi.single i (v.1 i))
                       map_zero' := by simp
                       map_add' := fun _ _ => by simp [Pi.single_add] } : ↥Λ →+ ZMod d) ∈ U i :=
        ⟨{ toFun := fun q => χ (Pi.single i q)
           map_zero' := by simp
           map_add' := fun _ _ => by simp [Pi.single_add] }, rfl⟩
      exact (Finset.le_sup hi : U i ≤ subsum U X) hmemUi
    · intro hψ
      have hle : subsum U X ≤ dualφX.range := by
        refine Finset.sup_le fun i hi => ?_
        rintro _ ⟨χi, rfl⟩
        refine ⟨{ toFun := fun w => χi (w i)
                  map_zero' := by simp
                  map_add' := fun _ _ => by simp }, ?_⟩
        ext v
        change χi (if i ∈ X then v.1 i else 0) = χi (v.1 i)
        simp only [hi, ↓reduceIte]
      exact hle hψ
  have hcard : Nat.card ↥dualφX.range = Nat.card ↥φX.range :=
    nat_card_dual_range_eq_range hExpAll φX
  rw [hrange_eq, hdual_range] at hcard
  exact hcard.symm

end ZModCharacterDuality

/-! ## `Z_d`-Qudit Symplectic Phase Spaces and Stabilizer Entropy Formula -/

section ZdStabilizerPhaseSpace

/-- Local symplectic phase space `(ZMod d)^m × (ZMod d)^m` of `m` qudits of dimension `d`. -/
abbrev LocZd (d m : ℕ) := (Fin m → ZMod d) × (Fin m → ZMod d)

/-- Global phase space of `n` systems where system `i` holds `m i` qudits of dimension `d`. -/
abbrev ZdPhase (d : ℕ) {n : ℕ} (m : Fin n → ℕ) := ∀ i : Fin n, LocZd d (m i)

/-- Standard local symplectic form on `LocZd d m`. -/
def ωLocZd {d m : ℕ} (u v : LocZd d m) : ZMod d :=
  ∑ j : Fin m, (u.1 j * v.2 j - u.2 j * v.1 j)

/-- Global symplectic form on `ZdPhase d m`. -/
def ωZd {d n : ℕ} {m : Fin n → ℕ} (u v : ZdPhase d m) : ZMod d :=
  ∑ i : Fin n, ωLocZd (u i) (v i)

theorem ωLocZd_self {d m : ℕ} (u : LocZd d m) : ωLocZd u u = 0 := by
  unfold ωLocZd
  exact Finset.sum_eq_zero fun j _ => by ring

theorem ωLocZd_add_left {d m : ℕ} (u1 u2 v : LocZd d m) :
    ωLocZd (u1 + u2) v = ωLocZd u1 v + ωLocZd u2 v := by
  unfold ωLocZd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (u1.1 j + u2.1 j) * v.2 j - (u1.2 j + u2.2 j) * v.1 j = _
  ring

theorem ωLocZd_add_right {d m : ℕ} (u v1 v2 : LocZd d m) :
    ωLocZd u (v1 + v2) = ωLocZd u v1 + ωLocZd u v2 := by
  unfold ωLocZd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change u.1 j * (v1.2 j + v2.2 j) - u.2 j * (v1.1 j + v2.1 j) = _
  ring

theorem ωLocZd_skew {d m : ℕ} (u v : LocZd d m) : ωLocZd u v = -ωLocZd v u := by
  unfold ωLocZd
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem ωZd_self {d n : ℕ} {m : Fin n → ℕ} (u : ZdPhase d m) : ωZd u u = 0 :=
  Finset.sum_eq_zero fun i _ => ωLocZd_self (u i)

theorem ωZd_add_left {d n : ℕ} {m : Fin n → ℕ} (u1 u2 v : ZdPhase d m) :
    ωZd (u1 + u2) v = ωZd u1 v + ωZd u2 v := by
  unfold ωZd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ωLocZd_add_left (u1 i) (u2 i) (v i)

theorem ωZd_add_right {d n : ℕ} {m : Fin n → ℕ} (u v1 v2 : ZdPhase d m) :
    ωZd u (v1 + v2) = ωZd u v1 + ωZd u v2 := by
  unfold ωZd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ωLocZd_add_right (u i) (v1 i) (v2 i)

theorem ωZd_zero_left {d n : ℕ} {m : Fin n → ℕ} (v : ZdPhase d m) : ωZd 0 v = 0 := by
  unfold ωZd ωLocZd; simp

theorem ωZd_zero_right {d n : ℕ} {m : Fin n → ℕ} (u : ZdPhase d m) : ωZd u 0 = 0 := by
  unfold ωZd ωLocZd; simp

theorem ωZd_neg_right {d n : ℕ} {m : Fin n → ℕ} (u v : ZdPhase d m) : ωZd u (-v) = -ωZd u v := by
  have h := ωZd_add_right u v (-v)
  rw [add_neg_cancel, ωZd_zero_right] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Symplectic dual homomorphism `v ↦ (u ↦ ωZd u v)` from `ZdPhase d m` to `ZdPhase d m →+ ZMod d`. -/
def sympCharMap {d n : ℕ} (m : Fin n → ℕ) :
    ZdPhase d m →+ (ZdPhase d m →+ ZMod d) where
  toFun v :=
    { toFun := fun u => ωZd u v
      map_zero' := ωZd_zero_left v
      map_add' := fun u1 u2 => ωZd_add_left u1 u2 v }
  map_zero' := AddMonoidHom.ext fun u => ωZd_zero_right u
  map_add' v1 v2 := AddMonoidHom.ext fun u => ωZd_add_right u v1 v2

theorem sympCharMap_injective {d n : ℕ} [NeZero d] (m : Fin n → ℕ) :
    Function.Injective (sympCharMap (d := d) m) := by
  classical
  intro v1 v2 h
  have hsub : sympCharMap m (v1 - v2) = 0 := by rw [map_sub, h, sub_self]
  set v := v1 - v2
  suffices hv : v = 0 from sub_eq_zero.mp hv
  have hall : ∀ u : ZdPhase d m, ωZd u v = 0 := fun u =>
    congrArg (fun f : ZdPhase d m →+ ZMod d => f u) hsub
  funext i
  apply Prod.ext
  · funext j
    have h1 := hall (Pi.single i (0, Pi.single j 1))
    unfold ωZd at h1
    rw [Finset.sum_eq_single i] at h1
    · simp only [Pi.single_eq_same, ωLocZd, Pi.zero_apply, zero_mul, zero_sub] at h1
      rw [Finset.sum_eq_single j] at h1
      · simp at h1; exact h1
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'; simp [Pi.single_eq_of_ne hi', ωLocZd]
    · intro h; exact absurd (Finset.mem_univ i) h
  · funext j
    have h2 := hall (Pi.single i (Pi.single j 1, 0))
    unfold ωZd at h2
    rw [Finset.sum_eq_single i] at h2
    · simp only [Pi.single_eq_same, ωLocZd, Pi.zero_apply, zero_mul, sub_zero] at h2
      rw [Finset.sum_eq_single j] at h2
      · simp at h2; exact h2
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'; simp [Pi.single_eq_of_ne hi', ωLocZd]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem zdPhase_exp {d n : ℕ} [NeZero d] (m : Fin n → ℕ) (v : ZdPhase d m) : d • v = 0 := by
  funext i
  apply Prod.ext
  · funext j; change d • (v i).1 j = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · funext j; change d • (v i).2 j = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem card_zdPhase {d n : ℕ} [NeZero d] (m : Fin n → ℕ) :
    Nat.card (ZdPhase d m) = d ^ (2 * ∑ i : Fin n, m i) := by
  unfold ZdPhase
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  have hloc : ∀ i : Fin n, Fintype.card (LocZd d (m i)) = d ^ (2 * m i) := by
    intro i
    unfold LocZd
    rw [Fintype.card_prod, Fintype.card_fun]
    simp [ZMod.card, pow_add, two_mul]
  simp_rw [hloc, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

/-- Symplectic orthogonal complement of a subgroup `U ≤ ZdPhase d m`. -/
def orthZd {d n : ℕ} {m : Fin n → ℕ} (U : AddSubgroup (ZdPhase d m)) :
    AddSubgroup (ZdPhase d m) where
  carrier := {v | ∀ u ∈ U, ωZd u v = 0}
  zero_mem' u _ := ωZd_zero_right u
  add_mem' {v1 v2} h1 h2 u hu := by rw [ωZd_add_right, h1 u hu, h2 u hu, add_zero]
  neg_mem' {v} hv u hu := by rw [ωZd_neg_right, hv u hu, neg_zero]

theorem card_orthZd_mul_card {d n : ℕ} [NeZero d] {m : Fin n → ℕ}
    (U : AddSubgroup (ZdPhase d m)) :
    Nat.card ↥(orthZd U) * Nat.card ↥U = Nat.card (ZdPhase d m) := by
  classical
  have hbij : Function.Bijective (sympCharMap (d := d) m) :=
    bijective_of_injective_of_card_eq (sympCharMap_injective m)
      (nat_card_hom_zmod (zdPhase_exp m)).symm
  let res : ZdPhase d m →+ (↥U →+ ZMod d) :=
    { toFun := fun v => (sympCharMap m v).comp U.subtype
      map_zero' := AddMonoidHom.ext fun u => ωZd_zero_right u.1
      map_add' := fun v1 v2 => AddMonoidHom.ext fun u => ωZd_add_right u.1 v1 v2 }
  have hsurj : Function.Surjective res := by
    intro χ
    rcases char_extend_zmod (zdPhase_exp m) U χ with ⟨ψ, hψ⟩
    rcases hbij.2 ψ with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    ext u
    change sympCharMap m v u.1 = χ u
    rw [hv]
    exact congrArg (fun f => f u) hψ
  have hker : res.ker = orthZd U := by
    ext v
    simp only [AddMonoidHom.mem_ker, orthZd, AddSubgroup.mem_mk]
    constructor
    · intro h u hu; exact congrArg (fun f => f ⟨u, hu⟩) h
    · intro h; ext u; exact h u.1 u.2
  have hrange : Nat.card ↥res.range = Nat.card (↥U →+ ZMod d) := by
    have e : ↥res.range ≃ (↥U →+ ZMod d) :=
      { toFun := Subtype.val
        invFun := fun χ => ⟨χ, hsurj χ⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  have hUexp : ∀ u : ↥U, d • u = 0 := fun u => Subtype.ext (zdPhase_exp m u.1)
  have hcard := nat_card_eq_range_mul_ker res
  rw [hrange, nat_card_hom_zmod hUexp, hker, mul_comm] at hcard
  exact hcard.symm

/-- Subgroup of elements of `L ≤ ZdPhase d m` supported inside `X : Finset (Fin n)`. -/
def suppPhase {d n : ℕ} {m : Fin n → ℕ} (L : AddSubgroup (ZdPhase d m))
    (X : Finset (Fin n)) : AddSubgroup (ZdPhase d m) where
  carrier := {v ∈ L | ∀ i : Fin n, i ∉ X → v i = 0}
  zero_mem' := ⟨L.zero_mem, fun _ _ => rfl⟩
  add_mem' {u v} hu hv := ⟨L.add_mem hu.1 hv.1, fun i hi => by
    change u i + v i = 0; rw [hu.2 i hi, hv.2 i hi, add_zero]⟩
  neg_mem' {u} hu := ⟨L.neg_mem hu.1, fun i hi => by
    change -(u i) = 0; rw [hu.2 i hi, neg_zero]⟩

/-- A `Z_d`-qudit stabilizer state on `n` systems (represented by its Lagrangian subgroup
`L = L^⊥` of `ZdPhase d m`). -/
structure ZdStabState (d n : ℕ) [NeZero d] where
  hd : 2 ≤ d
  m : Fin n → ℕ
  L : AddSubgroup (ZdPhase d m)
  lagrangian : L = orthZd L

namespace ZdStabState

variable {d n : ℕ} [NeZero d]

theorem card_L (st : ZdStabState d n) :
    Nat.card ↥st.L = d ^ (∑ i : Fin n, st.m i) := by
  have h := card_orthZd_mul_card st.L
  rw [← st.lagrangian, card_zdPhase] at h
  have hsq : (Nat.card ↥st.L) ^ 2 = (d ^ (∑ i : Fin n, st.m i)) ^ 2 := by
    rw [sq, h, ← pow_mul, mul_comm 2]
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

theorem card_proj_mul_supp_compl (st : ZdStabState d n) (X : Finset (Fin n)) :
    Nat.card ↥(st.L.map (projCoords X)) * Nat.card ↥(suppPhase st.L (Finset.univ \ X)) =
      Nat.card ↥st.L := by
  let φ : ↥st.L →+ ZdPhase d st.m := (projCoords X).comp st.L.subtype
  have hrange : φ.range = st.L.map (projCoords X) := by
    ext v; simp [φ, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  have eKer : ↥φ.ker ≃ ↥(suppPhase st.L (Finset.univ \ X)) :=
    { toFun := fun v =>
        ⟨v.1.1, v.1.2, fun i hi => by
          have hiX : i ∈ X := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
            exact hi
          have hv0 : projCoords X v.1.1 i = 0 := congrFun v.2 i
          simpa [projCoords, hiX] using hv0⟩
      invFun := fun v =>
        ⟨⟨v.1, v.2.1⟩, by
          funext i
          change (if i ∈ X then v.1 i else 0) = 0
          split_ifs with hi
          · exact v.2.2 i (by simp [hi])
          · rfl⟩
      left_inv := fun v => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun v => by apply Subtype.ext; rfl }
  have h := nat_card_eq_range_mul_ker φ
  rw [hrange, Nat.card_congr eKer] at h
  exact h.symm

/-- Entropy of a subset `X` of systems (in nats, `Real.log`):
`S(X) = log |pr_X L| - m_X log d`. -/
noncomputable def entropy (st : ZdStabState d n) (X : Finset (Fin n)) : ℝ :=
  Real.log (Nat.card ↥(st.L.map (projCoords X))) - (∑ i ∈ X, st.m i : ℝ) * Real.log d

/-- **M1 Supplementary Lemma 1.1 (`lem:A-entropy`)**:
`S(X) = m_X log d - log |L_X| = log |pr_X L| - m_X log d`, and purity `S(Xᶜ) = S(X)`. -/
theorem entropy_eq_supp (st : ZdStabState d n) (X : Finset (Fin n)) :
    st.entropy X = (∑ i ∈ X, st.m i : ℝ) * Real.log d - Real.log (Nat.card ↥(suppPhase st.L X)) := by
  classical
  let Vc : AddSubgroup (ZdPhase d st.m) :=
    { carrier := {v | ∀ i ∈ X, v i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb i hi => by
        show a i + b i = 0; rw [ha i hi, hb i hi, add_zero]
      neg_mem' := fun {a} ha i hi => by
        show -(a i) = 0; rw [ha i hi, neg_zero] }
  have hL_le : st.L ≤ st.L ⊔ Vc := le_sup_left
  have hVc_le : Vc ≤ st.L ⊔ Vc := le_sup_right
  have horth_sup : orthZd (st.L ⊔ Vc) = suppPhase st.L X := by
    ext v
    constructor
    · intro hv
      have hvL : v ∈ st.L := by
        rw [st.lagrangian]
        intro u hu
        exact hv u (hL_le hu)
      refine ⟨hvL, fun i hiX => ?_⟩
      have hloc : ∀ w : LocZd d (st.m i), ωLocZd w (v i) = 0 := by
        intro w
        have hw : Pi.single i w ∈ Vc := fun j hj => by
          have hij : j ≠ i := fun h => hiX (h ▸ hj)
          simp [Pi.single_eq_of_ne hij]
        have h0 := hv (Pi.single i w) (hVc_le hw)
        unfold ωZd at h0
        rw [Finset.sum_eq_single i] at h0
        · simpa using h0
        · intro j _ hj; simp [Pi.single_eq_of_ne hj, ωLocZd]
        · intro h; exact absurd (Finset.mem_univ i) h
      apply Prod.ext
      · funext j
        have h1 := hloc (0, Pi.single j 1)
        simp only [ωLocZd, Pi.zero_apply, zero_mul, zero_sub] at h1
        rw [Finset.sum_eq_single j] at h1
        · simp at h1; exact h1
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · funext j
        have h2 := hloc (Pi.single j 1, 0)
        simp only [ωLocZd, Pi.zero_apply, zero_mul, sub_zero] at h2
        rw [Finset.sum_eq_single j] at h2
        · simp at h2; exact h2
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
        · intro h; exact absurd (Finset.mem_univ j) h
    · rintro ⟨hvL, hvsupp⟩ u hu
      rcases AddSubgroup.mem_sup.mp hu with ⟨l, hl, c, hc, rfl⟩
      rw [ωZd_add_left]
      have h1 : ωZd l v = 0 := by
        rw [st.lagrangian] at hvL
        exact hvL l hl
      have h2 : ωZd c v = 0 := by
        unfold ωZd
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ X
        · rw [hc i hi]; unfold ωLocZd; simp
        · rw [hvsupp i hi]; unfold ωLocZd; simp
      rw [h1, h2, add_zero]
  let φ : ↥(st.L ⊔ Vc) →+ ZdPhase d st.m := (projCoords X).comp (st.L ⊔ Vc).subtype
  have hφ_range : φ.range = st.L.map (projCoords X) := by
    ext v
    simp only [φ, AddMonoidHom.mem_range, AddSubgroup.mem_map, Subtype.exists]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases AddSubgroup.mem_sup.mp hu with ⟨l, hl, c, hc, rfl⟩
      refine ⟨l, hl, ?_⟩
      funext i
      change (if i ∈ X then l i else 0) = if i ∈ X then l i + c i else 0
      split_ifs with hi
      · rw [hc i hi, add_zero]
      · rfl
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, hL_le hl, rfl⟩
  have eφ_ker : ↥φ.ker ≃ ↥Vc :=
    { toFun := fun u =>
        ⟨u.1.1, fun i hi => by
          have h0 : projCoords X u.1.1 i = 0 := congrFun u.2 i
          simpa [projCoords, hi] using h0⟩
      invFun := fun c =>
        ⟨⟨c.1, hVc_le c.2⟩, by
          funext i
          change (if i ∈ X then c.1 i else 0) = 0
          split_ifs with hi
          · exact c.2 i hi
          · rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_sup : Nat.card ↥(st.L ⊔ Vc) = Nat.card ↥(st.L.map (projCoords X)) * Nat.card ↥Vc := by
    have h := nat_card_eq_range_mul_ker φ
    rw [hφ_range, Nat.card_congr eφ_ker] at h
    exact h
  have hcard_Vc : Nat.card ↥Vc = d ^ (2 * ∑ i ∈ Finset.univ \ X, st.m i) := by
    have eVc : ↥Vc ≃ ∀ i : ↥(Finset.univ \ X), LocZd d (st.m i.1) :=
      { toFun := fun c i => c.1 i.1
        invFun := fun f =>
          ⟨fun i => if hi : i ∈ Finset.univ \ X then f ⟨i, hi⟩ else 0,
            fun i hi => by simp [hi]⟩
        left_inv := fun c => by
          apply Subtype.ext; funext i
          by_cases hi : i ∈ X
          · simp [hi, c.2 i hi]
          · simp [hi]
        right_inv := fun f => by funext i; simp }
    rw [Nat.card_congr eVc, Nat.card_eq_fintype_card, Fintype.card_pi]
    have hloc : ∀ i : ↥(Finset.univ \ X), Fintype.card (LocZd d (st.m i.1)) = d ^ (2 * st.m i.1) := by
      intro i
      unfold LocZd
      rw [Fintype.card_prod, Fintype.card_fun]
      simp [ZMod.card, pow_add, two_mul]
    simp_rw [hloc]
    rw [Finset.prod_coe_sort (s := Finset.univ \ X) (f := fun i => d ^ (2 * st.m i)),
        Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  have hmain := card_orthZd_mul_card (st.L ⊔ Vc)
  rw [horth_sup, hcard_sup, hcard_Vc, card_zdPhase] at hmain
  have hsum_split : ∑ i ∈ X, st.m i + ∑ i ∈ Finset.univ \ X, st.m i = ∑ i : Fin n, st.m i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
  have hpow_split : d ^ (2 * ∑ i : Fin n, st.m i) =
      d ^ (2 * ∑ i ∈ X, st.m i) * d ^ (2 * ∑ i ∈ Finset.univ \ X, st.m i) := by
    rw [← pow_add, ← mul_add, hsum_split]
  rw [hpow_split, ← mul_assoc] at hmain
  have hVc_pos : 0 < d ^ (2 * ∑ i ∈ Finset.univ \ X, st.m i) :=
    pow_pos (by have := st.hd; omega) _
  have hcancel : Nat.card ↥(suppPhase st.L X) * Nat.card ↥(st.L.map (projCoords X)) =
      d ^ (2 * ∑ i ∈ X, st.m i) :=
    Nat.eq_of_mul_eq_mul_right hVc_pos hmain
  have hlog : Real.log (Nat.card ↥(suppPhase st.L X)) +
      Real.log (Nat.card ↥(st.L.map (projCoords X))) =
      2 * (∑ i ∈ X, st.m i : ℝ) * Real.log d := by
    rw [← Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _))
          (ne_of_gt (nat_card_subgroup_cast_pos _))]
    have hcast : ((Nat.card ↥(suppPhase st.L X) : ℝ) *
        (Nat.card ↥(st.L.map (projCoords X)) : ℝ)) =
        (d : ℝ) ^ (2 * ∑ i ∈ X, st.m i) := by exact_mod_cast hcancel
    rw [hcast, Real.log_pow]
    push_cast
    ring
  unfold entropy
  linarith

theorem entropy_purity (st : ZdStabState d n) (X : Finset (Fin n)) :
    st.entropy (Finset.univ \ X) = st.entropy X := by
  classical
  have hsum_split : ∑ i ∈ X, st.m i + ∑ i ∈ Finset.univ \ X, st.m i = ∑ i : Fin n, st.m i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
  have hmul := st.card_proj_mul_supp_compl X
  rw [st.card_L] at hmul
  have hlog : Real.log (Nat.card ↥(st.L.map (projCoords X))) +
      Real.log (Nat.card ↥(suppPhase st.L (Finset.univ \ X))) =
      (∑ i : Fin n, st.m i : ℝ) * Real.log d := by
    rw [← Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _))
          (ne_of_gt (nat_card_subgroup_cast_pos _))]
    have hcast : ((Nat.card ↥(st.L.map (projCoords X)) : ℝ) *
        (Nat.card ↥(suppPhase st.L (Finset.univ \ X)) : ℝ)) =
        (d : ℝ) ^ (∑ i : Fin n, st.m i) := by exact_mod_cast hmul
    rw [hcast, Real.log_pow]
    push_cast
    rfl
  rw [st.entropy_eq_supp (Finset.univ \ X)]
  unfold entropy
  have hsumR : (∑ i ∈ X, st.m i : ℝ) + (∑ i ∈ Finset.univ \ X, st.m i : ℝ) =
      (∑ i : Fin n, st.m i : ℝ) := by exact_mod_cast hsum_split
  have hmul_sum : (∑ i ∈ X, st.m i : ℝ) * Real.log d +
      (∑ i ∈ Finset.univ \ X, st.m i : ℝ) * Real.log d =
      (∑ i : Fin n, st.m i : ℝ) * Real.log d := by
    rw [← add_mul, hsumR]
  linarith

/-- Package `st.entropy` as a `PureEntropy n`. -/
noncomputable def pureEntropy (st : ZdStabState d n) : PureEntropy n where
  val := st.entropy
  empty_zero := by
    unfold entropy
    have h0 : st.L.map (projCoords (∅ : Finset (Fin n))) = ⊥ := by
      ext v
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨_, _, rfl⟩; funext i; simp [projCoords]
      · rintro rfl; exact ⟨0, st.L.zero_mem, by funext i; simp [projCoords]⟩
    rw [h0]
    have hbot : Real.log (Nat.card ↥(⊥ : AddSubgroup (ZdPhase d st.m))) = 0 := subgroupRank_bot
    rw [hbot]; simp
  univ_zero := by
    have h := st.entropy_purity ∅
    have hc : Finset.univ \ (∅ : Finset (Fin n)) = Finset.univ := Finset.sdiff_empty
    rw [hc] at h
    rw [h]
    unfold entropy
    have h0 : st.L.map (projCoords (∅ : Finset (Fin n))) = ⊥ := by
      ext v
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨_, _, rfl⟩; funext i; simp [projCoords]
      · rintro rfl; exact ⟨0, st.L.zero_mem, by funext i; simp [projCoords]⟩
    rw [h0]
    have hbot : Real.log (Nat.card ↥(⊥ : AddSubgroup (ZdPhase d st.m))) = 0 := subgroupRank_bot
    rw [hbot]; simp
  purity := st.entropy_purity

end ZdStabState

end ZdStabilizerPhaseSpace

/-! ## Self-Dual Lift, Connectivity Map, and Supplementary Lemmas 1.2, 1.4 -/

section SelfDualAndLift

/-- The connectivity function `λ_h(X) = h(X) + h(Xᶜ) - h(univ)` of a set function `h`. -/
def connFun {n : ℕ} (h : Finset (Fin n) → ℝ) (X : Finset (Fin n)) : ℝ :=
  h X + h (Finset.univ \ X) - h Finset.univ

/-- **M1 Supplementary Lemma 1.2 (`lem:A-selfdual`, Fact (c))**:
`S ↦ h_S` and `h ↦ (1/2) λ_h` are inverse bijections between pure-symmetric vectors and
self-dual set functions with `h(∅) = 0`. -/
theorem lemma1_2_selfdual_lift {n : ℕ} :
    (∀ S : PureEntropy n,
      (∀ X, (∑ i ∈ X, liftS S {i}) + liftS S (Finset.univ \ X) - liftS S Finset.univ = liftS S X) ∧
      (∀ X, connFun (liftS S) X = 2 * S.val X)) ∧
    (∀ (h : Finset (Fin n) → ℝ),
      h ∅ = 0 →
      (∀ X, (∑ i ∈ X, h {i}) + h (Finset.univ \ X) - h Finset.univ = h X) →
      ∃ S : PureEntropy n,
        (∀ X, S.val X = (1 / 2 : ℝ) * connFun h X) ∧
        (∀ X, liftS S X = h X)) := by
  classical
  constructor
  · intro S
    refine ⟨liftS_selfDual_eq S, fun X => ?_⟩
    unfold connFun liftS
    have hsum :
        (∑ i ∈ X, S.val {i}) + (∑ i ∈ Finset.univ \ X, S.val {i}) =
          ∑ i : Fin n, S.val {i} := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
    rw [S.univ_zero, S.purity X]
    linarith
  · intro h h0 hsd
    have hconn : ∀ X : Finset (Fin n), connFun h X = 2 * h X - ∑ i ∈ X, h {i} := by
      intro X
      have hX := hsd X
      unfold connFun
      linarith
    let S : PureEntropy n :=
      { val := fun X => (1 / 2 : ℝ) * connFun h X
        empty_zero := by
          unfold connFun
          rw [Finset.sdiff_empty, h0]; ring
        univ_zero := by
          unfold connFun
          rw [Finset.sdiff_self, h0]; ring
        purity := fun X => by
          unfold connFun
          rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)]
          ring }
    refine ⟨S, fun _ => rfl, fun X => ?_⟩
    unfold liftS
    change (1 / 2 : ℝ) * connFun h X + ∑ i ∈ X, (1 / 2 : ℝ) * connFun h {i} = h X
    have hsing : ∀ i : Fin n, connFun h {i} = h {i} := by
      intro i
      rw [hconn {i}, Finset.sum_singleton]; ring
    simp_rw [hsing, ← Finset.mul_sum]
    rw [hconn X]
    ring

/-- **M1 Supplementary Lemma 1.4 (`lem:A-lift`, Fact (a))**:
For every `Z_d`-qudit stabilizer state `st`, there exists a finite abelian group `V` of exponent
dividing `d` and a subgroup arrangement `U : Fin n → AddSubgroup V` whose rank polymatroid equals
the self-dual lift `liftS st.pureEntropy`. -/
theorem lemma1_4_stab_lift {d n : ℕ} [NeZero d] (st : ZdStabState d n) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Fintype V) (U : Fin n → AddSubgroup V),
      (∀ v : V, d • v = 0) ∧
      ∀ X : Finset (Fin n), (subgroupPolymatroid U).val X = liftS st.pureEntropy X := by
  classical
  let Li : ∀ i : Fin n, AddSubgroup (LocZd d (st.m i)) := fun i =>
    { carrier := {w | Pi.single i w ∈ st.L}
      zero_mem' := by simp [st.L.zero_mem]
      add_mem' := fun {a b} ha hb => by
        change Pi.single i (a + b) ∈ st.L
        rw [Pi.single_add]; exact st.L.add_mem ha hb
      neg_mem' := fun {a} ha => by
        change Pi.single i (-a) ∈ st.L
        rw [Pi.single_neg]; exact st.L.neg_mem ha }
  let Q : Fin n → Type := fun i => LocZd d (st.m i) ⧸ Li i
  let qMap : ZdPhase d st.m →+ ∀ i : Fin n, Q i :=
    { toFun := fun v i => QuotientAddGroup.mk' (Li i) (v i)
      map_zero' := by funext i; exact map_zero _
      map_add' := fun u v => by funext i; exact map_add _ (u i) (v i) }
  let Λ : AddSubgroup (∀ i : Fin n, Q i) := st.L.map qMap
  have hQexp : ∀ i (x : Q i), d • x = 0 := by
    intro i x
    rcases QuotientAddGroup.mk'_surjective (Li i) x with ⟨w, rfl⟩
    rw [← map_nsmul]
    have hw : d • w = 0 := by
      have h0 := zdPhase_exp st.m (Pi.single i w)
      have hi := congrFun h0 i
      simpa using hi
    rw [hw, map_zero]
  let V := (↥Λ →+ ZMod d)
  let U : Fin n → AddSubgroup V := fun i =>
    AddMonoidHom.range
      { toFun := fun χ : Q i →+ ZMod d =>
          { toFun := fun v => χ (v.1 i)
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        map_zero' := AddMonoidHom.ext fun _ => rfl
        map_add' := fun _ _ => AddMonoidHom.ext fun _ => rfl }
  have hVexp : ∀ χ : V, d • χ = 0 := fun χ => hom_zmod_exp (fun v => by
    apply Subtype.ext; funext i; exact hQexp i (v.1 i)) χ
  refine ⟨V, inferInstance, inferInstance, U, hVexp, fun X => ?_⟩
  have hproj := lemma1_3_proj_vs_sum hQexp Λ X
  let ψX : ↥(st.L.map (projCoords X)) →+ (∀ i : Fin n, Q i) :=
    qMap.comp (st.L.map (projCoords X)).subtype
  have hψX_range : ψX.range = Λ.map (projCoords X) := by
    ext z
    simp only [ψX, Λ, AddMonoidHom.mem_range, AddSubgroup.mem_map, Subtype.exists]
    constructor
    · rintro ⟨w, ⟨l, hl, rfl⟩, rfl⟩
      refine ⟨qMap l, ⟨l, hl, rfl⟩, ?_⟩
      funext i
      change (if i ∈ X then QuotientAddGroup.mk' (Li i) (l i) else 0) =
        QuotientAddGroup.mk' (Li i) (if i ∈ X then l i else 0)
      split_ifs <;> simp
    · rintro ⟨y, ⟨l, hl, rfl⟩, rfl⟩
      refine ⟨projCoords X l, ⟨l, hl, rfl⟩, ?_⟩
      funext i
      change QuotientAddGroup.mk' (Li i) (if i ∈ X then l i else 0) =
        if i ∈ X then QuotientAddGroup.mk' (Li i) (l i) else 0
      split_ifs <;> simp
  have eKerX : ↥ψX.ker ≃ ∀ i : ↥X, ↥(Li i.1) :=
    { toFun := fun w i =>
        ⟨w.1.1 i.1, by
          have h0 : QuotientAddGroup.mk' (Li i.1) (w.1.1 i.1) = 0 := congrFun w.2 i.1
          exact (QuotientAddGroup.eq_zero_iff (w.1.1 i.1)).mp h0⟩
      invFun := fun f =>
        ⟨⟨fun i => if hi : i ∈ X then (f ⟨i, hi⟩).1 else 0, by
            refine ⟨∑ i ∈ X, Pi.single i (if hi : i ∈ X then (f ⟨i, hi⟩).1 else 0), ?_, ?_⟩
            · refine AddSubgroup.sum_mem _ fun i hi => ?_
              simp only [hi, ↓reduceDIte]
              exact (f ⟨i, hi⟩).2
            · funext j
              change (if j ∈ X then (∑ i ∈ X, Pi.single (M := fun i => LocZd d (st.m i)) i
                  (if hi : i ∈ X then (f ⟨i, hi⟩).1 else 0)) j else 0) =
                if hj : j ∈ X then (f ⟨j, hj⟩).1 else 0
              by_cases hj : j ∈ X
              · simp only [hj, ↓reduceIte, ↓reduceDIte]
                rw [Finset.sum_apply, Finset.sum_eq_single j]
                · simp [hj]
                · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
                · intro h; exact absurd hj h
              · simp only [hj, ↓reduceIte, ↓reduceDIte]⟩, by
          funext i
          change QuotientAddGroup.mk' (Li i) (if hi : i ∈ X then (f ⟨i, hi⟩).1 else 0) = 0
          split_ifs with hi
          · exact (QuotientAddGroup.eq_zero_iff _).mpr (f ⟨i, hi⟩).2
          · exact map_zero _⟩
      left_inv := fun w => by
        apply Subtype.ext; apply Subtype.ext; funext i
        rcases w.1.2 with ⟨l, _, hl⟩
        by_cases hi : i ∈ X
        · simp [hi]
        · have h0 : w.1.1 i = 0 := by rw [← hl]; simp [projCoords, hi]
          simp [hi, h0]
      right_inv := fun f => by funext i; simp }
  have hcard_ψX := nat_card_eq_range_mul_ker ψX
  have hker_pi : Nat.card ↥ψX.ker = ∏ i : ↥X, Fintype.card ↥(Li i.1) := by
    rw [Nat.card_congr eKerX, Nat.card_eq_fintype_card, Fintype.card_pi]
  rw [hψX_range, hker_pi] at hcard_ψX
  have hLi_card : ∀ i : Fin n, Nat.card ↥(Li i) = Nat.card ↥(suppPhase st.L {i}) := by
    intro i
    have e : ↥(Li i) ≃ ↥(suppPhase st.L {i}) :=
      { toFun := fun w => ⟨Pi.single i w.1, w.2, fun j hj => by
          have hji : j ≠ i := fun h => hj (by simp [h])
          simp [Pi.single_eq_of_ne hji]⟩
        invFun := fun v => ⟨v.1 i, by
          change Pi.single i (v.1 i) ∈ st.L
          have hEq : Pi.single i (v.1 i) = v.1 := by
            funext j
            by_cases hji : j = i
            · subst hji; simp
            · rw [Pi.single_eq_of_ne hji, v.2.2 j (by simp [hji])]
          rw [hEq]; exact v.2.1⟩
        left_inv := fun w => by apply Subtype.ext; simp
        right_inv := fun v => by
          apply Subtype.ext; funext j
          change (Pi.single i (v.1 i) : ZdPhase d st.m) j = v.1 j
          by_cases hji : j = i
          · subst hji; simp
          · rw [Pi.single_eq_of_ne hji, v.2.2 j (by simp [hji])] }
    exact Nat.card_congr e
  have hlog_prod : Real.log (Nat.card ↥(st.L.map (projCoords X))) =
      Real.log (Nat.card ↥(Λ.map (projCoords X))) +
        ∑ i ∈ X, Real.log (Nat.card ↥(suppPhase st.L {i})) := by
    have hprod_eq : (∏ i : ↥X, Fintype.card ↥(Li i.1)) =
        ∏ i ∈ X, Nat.card ↥(suppPhase st.L {i}) := by
      rw [Finset.prod_coe_sort (s := X) (f := fun i => Fintype.card ↥(Li i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Nat.card_eq_fintype_card, hLi_card i]
    rw [hprod_eq] at hcard_ψX
    have hpos_prod : (0 : ℝ) < (∏ i ∈ X, (Nat.card ↥(suppPhase st.L {i}) : ℝ)) :=
      Finset.prod_pos fun i _ => nat_card_subgroup_cast_pos _
    have hcast : (Nat.card ↥(st.L.map (projCoords X)) : ℝ) =
        (Nat.card ↥(Λ.map (projCoords X)) : ℝ) *
          ∏ i ∈ X, (Nat.card ↥(suppPhase st.L {i}) : ℝ) := by
      exact_mod_cast hcard_ψX
    rw [hcast, Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _)) (ne_of_gt hpos_prod),
        Real.log_prod (fun i _ => ne_of_gt (nat_card_subgroup_cast_pos _))]
  change subgroupRank (subsum U X) = st.entropy X + ∑ i ∈ X, st.entropy {i}
  unfold subgroupRank
  rw [← hproj]
  have hsing : ∀ i : Fin n,
      st.entropy {i} = (st.m i : ℝ) * Real.log d - Real.log (Nat.card ↥(suppPhase st.L {i})) := by
    intro i
    rw [st.entropy_eq_supp {i}, Finset.sum_singleton]
  simp_rw [hsing, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold ZdStabState.entropy
  have hmcast : (∑ i ∈ X, (st.m i : ℝ)) = ((∑ i ∈ X, st.m i : ℕ) : ℝ) := by push_cast; rfl
  rw [hmcast]
  linarith

end SelfDualAndLift

/-! ## CSS States (Supplementary Lemma 1.5), Code Realization (Lemma 1.6), Proposition 2 & Corollary 3 -/

section CSSAndDictionary

/-- Ambient classical code space `∀ i : Fin n, Fin (m i) → ZMod d`. -/
abbrev CodeSpace (d : ℕ) {n : ℕ} (m : Fin n → ℕ) := ∀ i : Fin n, Fin (m i) → ZMod d

/-- Standard dot product on `CodeSpace d m`. -/
def codeDot {d n : ℕ} {m : Fin n → ℕ} (x y : CodeSpace d m) : ZMod d :=
  ∑ i : Fin n, ∑ j : Fin (m i), x i j * y i j

theorem codeDot_add_left {d n : ℕ} {m : Fin n → ℕ} (x1 x2 y : CodeSpace d m) :
    codeDot (x1 + x2) y = codeDot x1 y + codeDot x2 y := by
  unfold codeDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (x1 i j + x2 i j) * y i j = _; ring

theorem codeDot_add_right {d n : ℕ} {m : Fin n → ℕ} (x y1 y2 : CodeSpace d m) :
    codeDot x (y1 + y2) = codeDot x y1 + codeDot x y2 := by
  unfold codeDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x i j * (y1 i j + y2 i j) = _; ring

/-- Dual code `C^⊥ = {z | ∀ x ∈ C, x · z = 0}` inside `CodeSpace d m`. -/
def dualCode {d n : ℕ} {m : Fin n → ℕ} (C : AddSubgroup (CodeSpace d m)) :
    AddSubgroup (CodeSpace d m) where
  carrier := {z | ∀ x ∈ C, codeDot x z = 0}
  zero_mem' x _ := by unfold codeDot; simp
  add_mem' {z1 z2} h1 h2 x hx := by rw [codeDot_add_right, h1 x hx, h2 x hx, add_zero]
  neg_mem' {z} hz x hx := by
    have h := codeDot_add_right x z (-z)
    rw [add_neg_cancel] at h
    have h0 : codeDot x 0 = 0 := by unfold codeDot; simp
    rw [h0, hz x hx, zero_add] at h
    exact h.symm

/-- Projection of a code vector onto coordinates in `X : Finset (Fin n)`. -/
def projCode {d n : ℕ} {m : Fin n → ℕ} (X : Finset (Fin n)) :
    CodeSpace d m →+ CodeSpace d m :=
  projCoords (Q := fun i => Fin (m i) → ZMod d) X

/-- Rank function `r_C(X) = log |pr_X C|` of a classical `Z_d` code `C`. -/
noncomputable def codeRank {d n : ℕ} {m : Fin n → ℕ} (C : AddSubgroup (CodeSpace d m))
    (X : Finset (Fin n)) : ℝ :=
  Real.log (Nat.card ↥(C.map (projCode X)))

/-- Fiber kernel `K_X = {c ∈ C | ∀ i ∉ X, c i = 0}` (codewords supported in `X`). -/
def codeSupp {d n : ℕ} {m : Fin n → ℕ} (C : AddSubgroup (CodeSpace d m))
    (X : Finset (Fin n)) : AddSubgroup (CodeSpace d m) where
  carrier := {c ∈ C | ∀ i : Fin n, i ∉ X → c i = 0}
  zero_mem' := ⟨C.zero_mem, fun _ _ => rfl⟩
  add_mem' {u v} hu hv := ⟨C.add_mem hu.1 hv.1, fun i hi => by
    show u i + v i = 0; rw [hu.2 i hi, hv.2 i hi, add_zero]⟩
  neg_mem' {u} hu := ⟨C.neg_mem hu.1, fun i hi => by
    show -(u i) = 0; rw [hu.2 i hi, neg_zero]⟩

theorem card_codeProj_mul_supp_compl {d n : ℕ} {m : Fin n → ℕ}
    (C : AddSubgroup (CodeSpace d m)) (X : Finset (Fin n)) :
    Nat.card ↥(C.map (projCode X)) * Nat.card ↥(codeSupp C (Finset.univ \ X)) = Nat.card ↥C := by
  let φ : ↥C →+ CodeSpace d m := (projCode X).comp C.subtype
  have hrange : φ.range = C.map (projCode X) := by
    ext v; simp [φ, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  have eKer : ↥φ.ker ≃ ↥(codeSupp C (Finset.univ \ X)) :=
    { toFun := fun v =>
        ⟨v.1.1, v.1.2, fun i hi => by
          have hiX : i ∈ X := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi; exact hi
          have hv0 : projCode X v.1.1 i = 0 := congrFun v.2 i
          simpa [projCode, projCoords, hiX] using hv0⟩
      invFun := fun v =>
        ⟨⟨v.1, v.2.1⟩, by
          funext i
          change (if i ∈ X then v.1 i else 0) = 0
          split_ifs with hi
          · exact v.2.2 i (by simp [hi])
          · rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := nat_card_eq_range_mul_ker φ
  rw [hrange, Nat.card_congr eKer] at h
  exact h.symm

/-- The CSS Lagrangian subgroup `L_C = {(x, z) | x ∈ C, z ∈ C^⊥}` inside `ZdPhase d m`. -/
def cssLagrangian {d n : ℕ} {m : Fin n → ℕ} (C : AddSubgroup (CodeSpace d m)) :
    AddSubgroup (ZdPhase d m) where
  carrier := {v | (fun i => (v i).1) ∈ C ∧ (fun i => (v i).2) ∈ dualCode C}
  zero_mem' := ⟨C.zero_mem, (dualCode C).zero_mem⟩
  add_mem' hu hv := ⟨C.add_mem hu.1 hv.1, (dualCode C).add_mem hu.2 hv.2⟩
  neg_mem' hu := ⟨C.neg_mem hu.1, (dualCode C).neg_mem hu.2⟩

theorem dualCode_dualCode {d n : ℕ} [NeZero d] {m : Fin n → ℕ}
    (C : AddSubgroup (CodeSpace d m)) : dualCode (dualCode C) = C := by
  classical
  have hCexp : ∀ v : CodeSpace d m, d • v = 0 := fun v => by
    funext i j; change d • v i j = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let dotMap : CodeSpace d m →+ (CodeSpace d m →+ ZMod d) :=
    { toFun := fun y =>
        { toFun := fun x => codeDot x y
          map_zero' := by unfold codeDot; simp
          map_add' := fun x1 x2 => codeDot_add_left x1 x2 y }
      map_zero' := AddMonoidHom.ext fun x => by change codeDot x 0 = 0; unfold codeDot; simp
      map_add' := fun y1 y2 => AddMonoidHom.ext fun x => codeDot_add_right x y1 y2 }
  have hinj : Function.Injective dotMap := by
    intro y1 y2 h
    have hsub : dotMap (y1 - y2) = 0 := by rw [map_sub, h, sub_self]
    set y := y1 - y2
    suffices hy : y = 0 from sub_eq_zero.mp hy
    funext i j
    have h0 := congrArg (fun f : CodeSpace d m →+ ZMod d => f (Pi.single i (Pi.single j 1))) hsub
    change codeDot (Pi.single i (Pi.single j 1)) y = 0 at h0
    unfold codeDot at h0
    rw [Finset.sum_eq_single i] at h0
    · simp only [Pi.single_eq_same] at h0
      rw [Finset.sum_eq_single j] at h0
      · simp at h0; exact h0
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
      · intro h'; exact absurd (Finset.mem_univ j) h'
    · intro i' _ hi'; simp [Pi.single_eq_of_ne hi']
    · intro h'; exact absurd (Finset.mem_univ i) h'
  have hbij : Function.Bijective dotMap :=
    bijective_of_injective_of_card_eq hinj (nat_card_hom_zmod hCexp).symm
  have hcard_dual : ∀ A : AddSubgroup (CodeSpace d m),
      Nat.card ↥(dualCode A) * Nat.card ↥A = Nat.card (CodeSpace d m) := by
    intro A
    let res : CodeSpace d m →+ (↥A →+ ZMod d) :=
      { toFun := fun y => (dotMap y).comp A.subtype
        map_zero' := AddMonoidHom.ext fun x => by change codeDot x.1 0 = 0; unfold codeDot; simp
        map_add' := fun y1 y2 => AddMonoidHom.ext fun x => codeDot_add_right x.1 y1 y2 }
    have hsurj : Function.Surjective res := by
      intro χ
      rcases char_extend_zmod hCexp A χ with ⟨ψ, hψ⟩
      rcases hbij.2 ψ with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      ext x; change dotMap y x.1 = χ x; rw [hy]; exact congrArg (fun f => f x) hψ
    have hker : res.ker = dualCode A := by
      ext y
      simp only [AddMonoidHom.mem_ker, dualCode, AddSubgroup.mem_mk]
      constructor
      · intro h x hx; exact congrArg (fun f => f ⟨x, hx⟩) h
      · intro h; ext x; exact h x.1 x.2
    have hrange : Nat.card ↥res.range = Nat.card (↥A →+ ZMod d) := by
      have e : ↥res.range ≃ (↥A →+ ZMod d) :=
        { toFun := Subtype.val
          invFun := fun χ => ⟨χ, hsurj χ⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    have hAexp : ∀ a : ↥A, d • a = 0 := fun a => Subtype.ext (hCexp a.1)
    have h := nat_card_eq_range_mul_ker res
    rw [hrange, nat_card_hom_zmod hAexp, hker, mul_comm] at h
    exact h.symm
  have hle : C ≤ dualCode (dualCode C) := fun x hx z hz => by
    have hcomm : codeDot z x = codeDot x z := by
      unfold codeDot
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm]; exact hz x hx
  have h1 := hcard_dual C
  have h2 := hcard_dual (dualCode C)
  have hpos : 0 < Nat.card ↥(dualCode C) := Nat.card_pos
  have hcard_eq : Nat.card ↥C = Nat.card ↥(dualCode (dualCode C)) :=
    Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  have hsurj := (bijective_of_injective_of_card_eq (AddSubgroup.inclusion_injective hle) hcard_eq).2
  ext x
  constructor
  · intro hx
    rcases hsurj ⟨x, hx⟩ with ⟨⟨y, hy⟩, hEq⟩
    have hyx : y = x := congrArg Subtype.val hEq
    exact hyx ▸ hy
  · exact fun hx => hle hx

/-- Construct the `ZdStabState` of the CSS state `|C⟩` for any additive code `C ≤ CodeSpace d m`. -/
def cssStabState {d n : ℕ} [NeZero d] (hd : 2 ≤ d) {m : Fin n → ℕ}
    (C : AddSubgroup (CodeSpace d m)) : ZdStabState d n where
  hd := hd
  m := m
  L := cssLagrangian C
  lagrangian := by
    ext v
    constructor
    · rintro ⟨hv1, hv2⟩ u ⟨hu1, hu2⟩
      have h1 : codeDot (fun i => (u i).1) (fun i => (v i).2) = 0 := hv2 _ hu1
      have h2 : codeDot (fun i => (v i).1) (fun i => (u i).2) = 0 := hu2 _ hv1
      unfold ωZd ωLocZd
      have hsplit : (∑ i : Fin n, ∑ j : Fin (m i), ((u i).1 j * (v i).2 j - (u i).2 j * (v i).1 j)) =
          codeDot (fun i => (u i).1) (fun i => (v i).2) -
          codeDot (fun i => (v i).1) (fun i => (u i).2) := by
        unfold codeDot
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, h1, h2, sub_zero]
    · intro hv
      constructor
      · rw [← dualCode_dualCode C]
        intro z hz
        have h0 := hv (fun i => (0, z i)) ⟨C.zero_mem, hz⟩
        have hneg : codeDot (fun i => (v i).1) z = 0 := by
          have hEq : ωZd (fun i => (0, z i)) v = - codeDot (fun i => (v i).1) z := by
            unfold ωZd ωLocZd codeDot
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
          rw [hEq] at h0
          exact neg_eq_zero.mp h0
        have hcomm : codeDot z (fun i => (v i).1) = codeDot (fun i => (v i).1) z := by
          unfold codeDot
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hcomm, hneg]
      · intro x hx
        have h0 := hv (fun i => (x i, 0)) ⟨hx, (dualCode C).zero_mem⟩
        have hEq : ωZd (fun i => (x i, 0)) v = codeDot x (fun i => (v i).2) := by
          unfold ωZd ωLocZd codeDot
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
        rw [hEq] at h0
        exact h0

open Classical in
/-- The explicit reduced density matrix `ρ_X` of the CSS state `|C⟩ = |C|^{-1/2} ∑_{c ∈ C} |c⟩`
on `CodeSpace d m`, indexed by `X`-supported configurations (entries in `ℂ`). -/
noncomputable def cssReducedDensityMatrix {d n : ℕ} [NeZero d] {m : Fin n → ℕ}
    (C : AddSubgroup (CodeSpace d m)) (X : Finset (Fin n)) :
    Matrix (CodeSpace d m) (CodeSpace d m) ℂ :=
  fun a b =>
    if a ∈ C.map (projCode X) ∧ b ∈ C.map (projCode X) ∧ a - b ∈ codeSupp C X then
      (Nat.card ↥(codeSupp C (Finset.univ \ X)) : ℂ) / (Nat.card ↥C : ℂ)
    else 0

/-- **M1 Supplementary Lemma 1.5 (`lem:A-css`, Fact (b))**:
For any additive code `C ≤ CodeSpace d m` (`d ≥ 2`),
1. Its CSS stabilizer state `cssStabState hd C` has entropy vector equal to `λ_{r_C}`
   (`S(X) = r_C(X) + r_C(Xᶜ) - r_C(univ)`), and
2. Its explicit complex reduced density matrix `ρ_X` is Hermitian, unit-trace, and proportional to
   a projector: `ρ_X * ρ_X = (|K_X| / |pr_X C|) • ρ_X` (so its nonzero eigenvalues are all equal to
   `|K_X| / |pr_X C| = |C| / (|pr_X C| * |pr_{Xᶜ} C|)` with rank `|pr_X C| * |pr_{Xᶜ} C| / |C|`). -/
theorem lemma1_5_css_entropy {d n : ℕ} [NeZero d] (hd : 2 ≤ d) {m : Fin n → ℕ}
    (C : AddSubgroup (CodeSpace d m)) (X : Finset (Fin n)) :
    (cssStabState hd C).entropy X = connFun (codeRank C) X ∧
    (cssReducedDensityMatrix C X)ᴴ = cssReducedDensityMatrix C X ∧
    Matrix.trace (cssReducedDensityMatrix C X) = 1 ∧
    cssReducedDensityMatrix C X * cssReducedDensityMatrix C X =
      ((Nat.card ↥(codeSupp C X) : ℂ) / (Nat.card ↥(C.map (projCode X)) : ℂ)) •
        cssReducedDensityMatrix C X := by
  classical
  have hpart1 : (cssStabState hd C).entropy X = connFun (codeRank C) X := by
    have eProj : ↥((cssLagrangian C).map (projCoords X)) ≃
        ↥(C.map (projCode X)) × ↥((dualCode C).map (projCode X)) :=
      { toFun := fun v =>
          ⟨⟨fun i => (v.1 i).1, by
            rcases v.2 with ⟨w, hw, hwe⟩
            refine ⟨fun i => (w i).1, hw.1, ?_⟩
            funext i
            rw [← hwe]
            change (if i ∈ X then (w i).1 else 0) = ((if i ∈ X then w i else 0).1)
            split_ifs <;> rfl⟩,
           ⟨fun i => (v.1 i).2, by
            rcases v.2 with ⟨w, hw, hwe⟩
            refine ⟨fun i => (w i).2, hw.2, ?_⟩
            funext i
            rw [← hwe]
            change (if i ∈ X then (w i).2 else 0) = ((if i ∈ X then w i else 0).2)
            split_ifs <;> rfl⟩⟩
        invFun := fun p =>
          ⟨fun i => (p.1.1 i, p.2.1 i), by
            rcases p.1.2 with ⟨x, hx, hxe⟩
            rcases p.2.2 with ⟨z, hz, hze⟩
            refine ⟨fun i => (x i, z i), ⟨hx, hz⟩, ?_⟩
            funext i
            apply Prod.ext
            · change ((if i ∈ X then (x i, z i) else 0).1) = p.1.1 i
              rw [← hxe]; change _ = (if i ∈ X then x i else 0); split_ifs <;> rfl
            · change ((if i ∈ X then (x i, z i) else 0).2) = p.2.1 i
              rw [← hze]; change _ = (if i ∈ X then z i else 0); split_ifs <;> rfl⟩
        left_inv := fun v => by apply Subtype.ext; funext i; exact Prod.eta (v.1 i)
        right_inv := fun p => by apply Prod.ext <;> (apply Subtype.ext; funext i; rfl) }
    let CompSpace := ∀ i : ↥(Finset.univ \ X), Fin (m i.1) → ZMod d
    let toComp : CodeSpace d m →+ CompSpace :=
      { toFun := fun c i => c i.1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let Ccomp : AddSubgroup CompSpace := C.map toComp
    have eCcomp : ↥Ccomp ≃ ↥(C.map (projCode (Finset.univ \ X))) :=
      { toFun := fun v =>
          ⟨fun i => if hi : i ∈ Finset.univ \ X then v.1 ⟨i, hi⟩ else 0, by
            rcases v.2 with ⟨c, hc, hce⟩
            refine ⟨c, hc, ?_⟩
            funext i
            change (if i ∈ Finset.univ \ X then c i else 0) =
              if hi : i ∈ Finset.univ \ X then v.1 ⟨i, hi⟩ else 0
            split_ifs with hi
            · rw [← hce]; rfl
            · rfl⟩
        invFun := fun v =>
          ⟨fun i => v.1 i.1, by
            rcases v.2 with ⟨c, hc, hce⟩
            refine ⟨c, hc, ?_⟩
            funext i
            rw [← hce]
            change c i.1 = if i.1 ∈ Finset.univ \ X then c i.1 else 0
            simp [i.2]⟩
        left_inv := fun v => by apply Subtype.ext; funext i; simp
        right_inv := fun v => by
          apply Subtype.ext; funext i
          rcases v.2 with ⟨c, _, hce⟩
          change (if hi : i ∈ Finset.univ \ X then v.1 i else 0) = v.1 i
          rw [← hce]
          by_cases hmem : i ∈ Finset.univ \ X
          · simp only [projCode, projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hmem, ↓reduceIte, ↓reduceDIte]
          · simp only [projCode, projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hmem, ↓reduceIte, ↓reduceDIte] }
    have hExpComp : ∀ v : CompSpace, d • v = 0 :=
      fun v => by funext i j; change d • v i j = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    let dotComp : CompSpace →+ (CompSpace →+ ZMod d) :=
      { toFun := fun y =>
          { toFun := fun x => ∑ i : ↥(Finset.univ \ X), ∑ j : Fin (m i.1), x i j * y i j
            map_zero' := by
              refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
              change (0 : ZMod d) * y i j = 0; exact zero_mul _
            map_add' := fun x1 x2 => by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by change (x1 i j + x2 i j) * y i j = _; ring }
        map_zero' := AddMonoidHom.ext fun x => by
          change (∑ i : ↥(Finset.univ \ X), ∑ j : Fin (m i.1), x i j * (0 : ZMod d)) = 0
          simp
        map_add' := fun y1 y2 => AddMonoidHom.ext fun x => by
          change (∑ i, ∑ j, x i j * (y1 i j + y2 i j)) =
            (∑ i, ∑ j, x i j * y1 i j) + (∑ i, ∑ j, x i j * y2 i j)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring }
    have hdot_inj : Function.Injective dotComp := by
      intro y1 y2 h
      have hsub : dotComp (y1 - y2) = 0 := by rw [map_sub, h, sub_self]
      set y := y1 - y2
      suffices hy : y = 0 from sub_eq_zero.mp hy
      funext i j
      let eij : CompSpace := fun i' => if h' : i' = i then h' ▸ Pi.single j (1 : ZMod d) else 0
      have h0 := congrArg (fun f : CompSpace →+ ZMod d => f eij) hsub
      change (∑ i', ∑ j', eij i' j' * y i' j') = 0 at h0
      rw [Finset.sum_eq_single i] at h0
      · simp only [eij, ↓reduceDIte] at h0
        rw [Finset.sum_eq_single j] at h0
        · simp at h0; exact h0
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
        · intro h'; exact absurd (Finset.mem_univ j) h'
      · intro i' _ hi'; simp [eij, hi']
      · intro h'; exact absurd (Finset.mem_univ i) h'
    have hdot_bij : Function.Bijective dotComp :=
      bijective_of_injective_of_card_eq hdot_inj (nat_card_hom_zmod hExpComp).symm
    let resComp : CompSpace →+ (↥Ccomp →+ ZMod d) :=
      { toFun := fun y => (dotComp y).comp Ccomp.subtype
        map_zero' := AddMonoidHom.ext fun x => by
          change (∑ i : ↥(Finset.univ \ X), ∑ j : Fin (m i.1), x.1 i j * (0 : ZMod d)) = 0
          simp
        map_add' := fun y1 y2 => AddMonoidHom.ext fun x =>
          congrArg (fun f : CompSpace →+ ZMod d => f x.1) (dotComp.map_add y1 y2) }
    have hres_surj : Function.Surjective resComp := by
      intro χ
      rcases char_extend_zmod hExpComp Ccomp χ with ⟨ψ, hψ⟩
      rcases hdot_bij.2 ψ with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      ext x; change dotComp y x.1 = χ x; rw [hy]; exact congrArg (fun f => f x) hψ
    have eKerComp : ↥resComp.ker ≃ ↥(codeSupp (dualCode C) (Finset.univ \ X)) :=
      { toFun := fun y =>
          ⟨fun i => if hi : i ∈ Finset.univ \ X then y.1 ⟨i, hi⟩ else 0,
            ⟨fun c hc => by
              have h0 := congrArg (fun f : ↥Ccomp →+ ZMod d => f ⟨toComp c, ⟨c, hc, rfl⟩⟩) y.2
              change (∑ i : ↥(Finset.univ \ X), ∑ j : Fin (m i.1), c i.1 j * y.1 i j) = 0 at h0
              let yext : CodeSpace d m := fun i => if hi : i ∈ Finset.univ \ X then y.1 ⟨i, hi⟩ else 0
              change codeDot c yext = 0
              unfold codeDot
              have hsplit : (∑ i : Fin n, ∑ j : Fin (m i), c i j * yext i j) =
                ∑ i ∈ Finset.univ \ X, ∑ j : Fin (m i), c i j * yext i j := by
                refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
                simp only [yext, hi, ↓reduceDIte, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
              rw [hsplit, ← Finset.sum_coe_sort (s := Finset.univ \ X)
                    (f := fun i => ∑ j : Fin (m i), c i j * yext i j)]
              refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans h0
              simp only [yext, i.2, ↓reduceDIte],
            fun i hi => by simp [hi]⟩⟩
        invFun := fun z =>
          ⟨fun i => z.1 i.1, by
            ext w
            rcases w.2 with ⟨c, hc, hce⟩
            have hEqW : w = ⟨toComp c, ⟨c, hc, rfl⟩⟩ := Subtype.ext hce.symm
            rw [hEqW]
            change (∑ i : ↥(Finset.univ \ X), ∑ j : Fin (m i.1), c i.1 j * z.1 i.1 j) = 0
            have h0 := z.2.1 c hc
            unfold codeDot at h0
            have hsplit : (∑ i : Fin n, ∑ j : Fin (m i), c i j * z.1 i j) =
                ∑ i ∈ Finset.univ \ X, ∑ j : Fin (m i), c i j * z.1 i j := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
              rw [z.2.2 i hi]; simp
            rw [hsplit, ← Finset.sum_coe_sort (s := Finset.univ \ X)] at h0
            exact h0⟩
        left_inv := fun y => by apply Subtype.ext; funext i; simp
        right_inv := fun z => by
          apply Subtype.ext; funext i
          by_cases hi : i ∈ Finset.univ \ X
          · simp [hi]
          · simp [hi, z.2.2 i hi] }
    have hcard_comp_tot :
        Nat.card CompSpace = d ^ (∑ i ∈ Finset.univ \ X, m i) := by
      unfold CompSpace
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      simp_rw [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_coe_sort (s := Finset.univ \ X) (f := fun i => d ^ m i),
          Finset.prod_pow_eq_pow_sum]
    have hcard_res := nat_card_eq_range_mul_ker resComp
    have hres_range : Nat.card ↥resComp.range = Nat.card (↥Ccomp →+ ZMod d) := by
      have e : ↥resComp.range ≃ (↥Ccomp →+ ZMod d) :=
        { toFun := Subtype.val
          invFun := fun χ => ⟨χ, hres_surj χ⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    have hCcomp_exp : ∀ c : ↥Ccomp, d • c = 0 := fun c => Subtype.ext (hExpComp c.1)
    rw [hres_range, nat_card_hom_zmod hCcomp_exp, Nat.card_congr eCcomp,
        Nat.card_congr eKerComp, hcard_comp_tot] at hcard_res
    have h1 := card_codeProj_mul_supp_compl (dualCode C) X
    have hcard_C_dual : Nat.card ↥(dualCode C) * Nat.card ↥C = d ^ (∑ i : Fin n, m i) := by
      have htot : Nat.card ↥(cssLagrangian C) = d ^ (∑ i : Fin n, m i) := (cssStabState hd C).card_L
      have eL : ↥(cssLagrangian C) ≃ ↥C × ↥(dualCode C) :=
        { toFun := fun v => (⟨fun i => (v.1 i).1, v.2.1⟩, ⟨fun i => (v.1 i).2, v.2.2⟩)
          invFun := fun p => ⟨fun i => (p.1.1 i, p.2.1 i), ⟨p.1.2, p.2.2⟩⟩
          left_inv := fun v => by apply Subtype.ext; funext i; exact Prod.eta (v.1 i)
          right_inv := fun p => by apply Prod.ext <;> (apply Subtype.ext; funext i; rfl) }
      rw [Nat.card_congr eL, Nat.card_prod, mul_comm] at htot
      exact htot
    have hsum_split : ∑ i ∈ X, m i + ∑ i ∈ Finset.univ \ X, m i = ∑ i : Fin n, m i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
    have hmul_id :
        Nat.card ↥((dualCode C).map (projCode X)) * Nat.card ↥C *
          Nat.card ↥(codeSupp (dualCode C) (Finset.univ \ X)) =
        d ^ (∑ i ∈ X, m i) * Nat.card ↥(C.map (projCode (Finset.univ \ X))) *
          Nat.card ↥(codeSupp (dualCode C) (Finset.univ \ X)) := by
      calc Nat.card ↥((dualCode C).map (projCode X)) * Nat.card ↥C *
            Nat.card ↥(codeSupp (dualCode C) (Finset.univ \ X))
          = (Nat.card ↥((dualCode C).map (projCode X)) *
              Nat.card ↥(codeSupp (dualCode C) (Finset.univ \ X))) * Nat.card ↥C := by ring
        _ = Nat.card ↥(dualCode C) * Nat.card ↥C := by rw [h1]
        _ = d ^ (∑ i : Fin n, m i) := hcard_C_dual
        _ = d ^ (∑ i ∈ X, m i) * d ^ (∑ i ∈ Finset.univ \ X, m i) := by rw [← pow_add, hsum_split]
        _ = d ^ (∑ i ∈ X, m i) * (Nat.card ↥(C.map (projCode (Finset.univ \ X))) *
              Nat.card ↥(codeSupp (dualCode C) (Finset.univ \ X))) := by rw [hcard_res]
        _ = d ^ (∑ i ∈ X, m i) * Nat.card ↥(C.map (projCode (Finset.univ \ X))) *
              Nat.card ↥(codeSupp (dualCode C) (Finset.univ \ X)) := by ring
    have hdual_proj : Nat.card ↥((dualCode C).map (projCode X)) * Nat.card ↥C =
        d ^ (∑ i ∈ X, m i) * Nat.card ↥(C.map (projCode (Finset.univ \ X))) :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul_id
    have hproj_card : Nat.card ↥((cssLagrangian C).map (projCoords X)) * Nat.card ↥C =
        d ^ (∑ i ∈ X, m i) * Nat.card ↥(C.map (projCode X)) *
          Nat.card ↥(C.map (projCode (Finset.univ \ X))) := by
      rw [Nat.card_congr eProj, Nat.card_prod]
      calc Nat.card ↥(C.map (projCode X)) * Nat.card ↥((dualCode C).map (projCode X)) * Nat.card ↥C
          = Nat.card ↥(C.map (projCode X)) *
              (Nat.card ↥((dualCode C).map (projCode X)) * Nat.card ↥C) := by ring
        _ = Nat.card ↥(C.map (projCode X)) *
              (d ^ (∑ i ∈ X, m i) * Nat.card ↥(C.map (projCode (Finset.univ \ X)))) := by
            rw [hdual_proj]
        _ = _ := by ring
    have hCuniv : C.map (projCode (Finset.univ : Finset (Fin n))) = C := by
      ext c
      simp only [AddSubgroup.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hEq : projCode Finset.univ x = x := by funext i; simp [projCode, projCoords]
        rwa [hEq]
      · intro hc
        exact ⟨c, hc, by funext i; simp [projCode, projCoords]⟩
    have hpos_d : (0 : ℝ) < (d : ℝ) ^ (∑ i ∈ X, m i) := pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hlog : Real.log (Nat.card ↥((cssLagrangian C).map (projCoords X))) +
        Real.log (Nat.card ↥C) =
        (∑ i ∈ X, m i : ℝ) * Real.log d + Real.log (Nat.card ↥(C.map (projCode X))) +
          Real.log (Nat.card ↥(C.map (projCode (Finset.univ \ X)))) := by
      rw [← Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _))
            (ne_of_gt (nat_card_subgroup_cast_pos _))]
      have hcast : ((Nat.card ↥((cssLagrangian C).map (projCoords X)) : ℝ) * (Nat.card ↥C : ℝ)) =
          ((d : ℝ) ^ (∑ i ∈ X, m i) * (Nat.card ↥(C.map (projCode X)) : ℝ)) *
            (Nat.card ↥(C.map (projCode (Finset.univ \ X))) : ℝ) := by
        exact_mod_cast hproj_card
      rw [hcast,
          Real.log_mul (ne_of_gt (mul_pos hpos_d (nat_card_subgroup_cast_pos _)))
            (ne_of_gt (nat_card_subgroup_cast_pos _)),
          Real.log_mul (ne_of_gt hpos_d) (ne_of_gt (nat_card_subgroup_cast_pos _)),
          Real.log_pow]
      push_cast
      ring
    unfold ZdStabState.entropy connFun codeRank
    change Real.log (Nat.card ↥((cssLagrangian C).map (projCoords X))) -
        (∑ i ∈ X, m i : ℝ) * Real.log d =
      Real.log (Nat.card ↥(C.map (projCode X))) +
        Real.log (Nat.card ↥(C.map (projCode (Finset.univ \ X)))) -
        Real.log (Nat.card ↥(C.map (projCode Finset.univ)))
    rw [hCuniv]
    linarith
  have hHerm : (cssReducedDensityMatrix C X)ᴴ = cssReducedDensityMatrix C X := by
    ext a b
    simp only [Matrix.conjTranspose_apply, cssReducedDensityMatrix]
    have hdiff : b - a ∈ codeSupp C X ↔ a - b ∈ codeSupp C X := by
      constructor
      · intro h; simpa using (codeSupp C X).neg_mem h
      · intro h; simpa using (codeSupp C X).neg_mem h
    by_cases h1 : b ∈ C.map (projCode X) ∧ a ∈ C.map (projCode X) ∧ b - a ∈ codeSupp C X
    · have h2 : a ∈ C.map (projCode X) ∧ b ∈ C.map (projCode X) ∧ a - b ∈ codeSupp C X :=
        ⟨h1.2.1, h1.1, hdiff.mp h1.2.2⟩
      simp only [eq_true h1, eq_true h2, ↓reduceIte, star_div₀, star_natCast]
    · have h2 : ¬ (a ∈ C.map (projCode X) ∧ b ∈ C.map (projCode X) ∧ a - b ∈ codeSupp C X) :=
        fun h => h1 ⟨h.2.1, h.1, hdiff.mpr h.2.2⟩
      simp only [eq_false h1, eq_false h2, ↓reduceIte, star_zero]
  have hCpos : (Nat.card ↥C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Nat.card_pos)
  have hPXpos : (Nat.card ↥(C.map (projCode X)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Nat.card_pos)
  have hTr : Matrix.trace (cssReducedDensityMatrix C X) = 1 := by
    unfold Matrix.trace Matrix.diag cssReducedDensityMatrix
    have hdiag : ∀ a : CodeSpace d m,
        (if a ∈ C.map (projCode X) ∧ a ∈ C.map (projCode X) ∧ a - a ∈ codeSupp C X then
          (Nat.card ↥(codeSupp C (Finset.univ \ X)) : ℂ) / (Nat.card ↥C : ℂ)
        else 0) =
        if a ∈ C.map (projCode X) then
          (Nat.card ↥(codeSupp C (Finset.univ \ X)) : ℂ) / (Nat.card ↥C : ℂ)
        else 0 := by
      intro a
      by_cases h2 : a ∈ C.map (projCode X)
      · simp [h2]
      · simp [h2]
    simp_rw [hdiag, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_filt : (Finset.univ.filter (fun a : CodeSpace d m => a ∈ C.map (projCode X))).card =
        Nat.card ↥(C.map (projCode X)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_filt, ← mul_div_assoc]
    have hmul : (Nat.card ↥(C.map (projCode X)) : ℂ) *
        (Nat.card ↥(codeSupp C (Finset.univ \ X)) : ℂ) = (Nat.card ↥C : ℂ) := by
      exact_mod_cast card_codeProj_mul_supp_compl C X
    rw [hmul, div_self hCpos]
  have hSq : cssReducedDensityMatrix C X * cssReducedDensityMatrix C X =
      ((Nat.card ↥(codeSupp C X) : ℂ) / (Nat.card ↥(C.map (projCode X)) : ℂ)) •
        cssReducedDensityMatrix C X := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, cssReducedDensityMatrix]
    split_ifs with hcond
    · have hterm : ∀ c : CodeSpace d m,
          (if a ∈ C.map (projCode X) ∧ c ∈ C.map (projCode X) ∧ a - c ∈ codeSupp C X then
            (Nat.card ↥(codeSupp C (Finset.univ \ X)) : ℂ) / (Nat.card ↥C : ℂ) else 0) *
          (if c ∈ C.map (projCode X) ∧ b ∈ C.map (projCode X) ∧ c - b ∈ codeSupp C X then
            (Nat.card ↥(codeSupp C (Finset.univ \ X)) : ℂ) / (Nat.card ↥C : ℂ) else 0) =
          if a - c ∈ codeSupp C X then
            ((Nat.card ↥(codeSupp C (Finset.univ \ X)) : ℂ) / (Nat.card ↥C : ℂ)) ^ 2 else 0 := by
        intro c
        by_cases hac : a - c ∈ codeSupp C X
        · have hc_in : c ∈ C.map (projCode X) := by
            have hle : codeSupp C X ≤ C.map (projCode X) := by
              intro k hk
              refine ⟨k, hk.1, ?_⟩
              funext i
              change (if i ∈ X then k i else 0) = k i
              split_ifs with hi
              · rfl
              · exact (hk.2 i hi).symm
            have hsub : a - (a - c) = c := by abel
            rw [← hsub]
            exact (C.map (projCode X)).sub_mem hcond.1 (hle hac)
          have hcb : c - b ∈ codeSupp C X := by
            have hEq : c - b = (a - b) - (a - c) := by abel
            rw [hEq]
            exact (codeSupp C X).sub_mem hcond.2.2 hac
          have h1 : a ∈ C.map (projCode X) ∧ c ∈ C.map (projCode X) ∧ a - c ∈ codeSupp C X :=
            ⟨hcond.1, hc_in, hac⟩
          have h2 : c ∈ C.map (projCode X) ∧ b ∈ C.map (projCode X) ∧ c - b ∈ codeSupp C X :=
            ⟨hc_in, hcond.2.1, hcb⟩
          simp only [eq_true h1, eq_true h2, ↓reduceIte]
          simp only [eq_true hac, ↓reduceIte]
          ring
        · have h1 : ¬ (a ∈ C.map (projCode X) ∧ c ∈ C.map (projCode X) ∧ a - c ∈ codeSupp C X) :=
            fun h => hac h.2.2
          simp only [eq_false h1, ↓reduceIte, zero_mul]
          simp only [eq_false hac, ↓reduceIte]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcoset : (Finset.univ.filter (fun c : CodeSpace d m => a - c ∈ codeSupp C X)).card =
          Nat.card ↥(codeSupp C X) := by
        rw [Nat.card_eq_fintype_card]
        let eCoset : ↥(Finset.univ.filter (fun c : CodeSpace d m => a - c ∈ codeSupp C X)) ≃
            ↥(codeSupp C X) :=
          { toFun := fun c => ⟨a - c.1, (Finset.mem_filter.mp c.2).2⟩
            invFun := fun k => ⟨a - k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have : a - (a - k.1) = k.1 := by abel
              rw [this]; exact k.2⟩⟩
            left_inv := fun c => by apply Subtype.ext; change a - (a - c.1) = c.1; abel
            right_inv := fun k => by apply Subtype.ext; change a - (a - k.1) = k.1; abel }
        rw [← Fintype.card_coe]
        exact Fintype.card_congr eCoset
      rw [hcoset]
      have hmul : (Nat.card ↥(C.map (projCode X)) : ℂ) *
          (Nat.card ↥(codeSupp C (Finset.univ \ X)) : ℂ) = (Nat.card ↥C : ℂ) := by
        exact_mod_cast card_codeProj_mul_supp_compl C X
      have hdiv_eq : (Nat.card ↥(codeSupp C (Finset.univ \ X)) : ℂ) / (Nat.card ↥C : ℂ) =
          1 / (Nat.card ↥(C.map (projCode X)) : ℂ) := by
        rw [← hmul]; field_simp [hPXpos, hCpos]
      rw [hdiv_eq]
      field_simp [hPXpos]
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : a ∈ C.map (projCode X) ∧ c ∈ C.map (projCode X) ∧ a - c ∈ codeSupp C X
      · by_cases h2 : c ∈ C.map (projCode X) ∧ b ∈ C.map (projCode X) ∧ c - b ∈ codeSupp C X
        · exfalso
          apply hcond
          refine ⟨h1.1, h2.2.1, ?_⟩
          have hEq : a - b = (a - c) + (c - b) := by abel
          rw [hEq]
          exact (codeSupp C X).add_mem h1.2.2 h2.2.2
        · simp only [eq_true h1, eq_false h2, ↓reduceIte, mul_zero]
      · simp only [eq_false h1, ↓reduceIte, zero_mul]
  exact ⟨hpart1, hHerm, hTr, hSq⟩

/-- **M1 Supplementary Lemma 1.6 (`lem:A-realize`)**:
Every subgroup arrangement `U : Fin n → AddSubgroup V` in a finite abelian group `V` of exponent
dividing `d` (`d ≥ 2`) is realized by a classical additive code `C ≤ CodeSpace d m` with
`codeRank C X = (subgroupPolymatroid U).val X` for every `X : Finset (Fin n)`. -/
theorem lemma1_6_subgroup_realize_code {V : Type*} [AddCommGroup V] [Fintype V]
    {n d : ℕ} [NeZero d] (hExp : ∀ v : V, d • v = 0) (U : Fin n → AddSubgroup V) :
    ∃ (m : Fin n → ℕ) (C : AddSubgroup (CodeSpace d m)),
      ∀ X : Finset (Fin n), codeRank C X = (subgroupPolymatroid U).val X := by
  classical
  let m : Fin n → ℕ := fun i => Fintype.card ↥(U i)
  let eqU : ∀ i : Fin n, Fin (m i) ≃ ↥(U i) := fun i => (Fintype.equivFin ↥(U i)).symm
  let codeMap : (V →+ ZMod d) →+ CodeSpace d m :=
    { toFun := fun χ i j => χ (eqU i j).1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let C : AddSubgroup (CodeSpace d m) := codeMap.range
  refine ⟨m, C, fun X => ?_⟩
  let φX : (V →+ ZMod d) →+ CodeSpace d m := (projCode X).comp codeMap
  let resX : (V →+ ZMod d) →+ (↥(subsum U X) →+ ZMod d) :=
    { toFun := fun χ => χ.comp (subsum U X).subtype
      map_zero' := AddMonoidHom.ext fun _ => rfl
      map_add' := fun _ _ => AddMonoidHom.ext fun _ => rfl }
  have hφ_range : φX.range = C.map (projCode X) := by
    ext w
    simp only [φX, C, AddMonoidHom.mem_range, AddSubgroup.mem_map]
    constructor
    · rintro ⟨χ, rfl⟩; exact ⟨codeMap χ, ⟨χ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨χ, rfl⟩, rfl⟩; exact ⟨χ, rfl⟩
  have hker_eq : φX.ker = resX.ker := by
    ext χ
    simp only [AddMonoidHom.mem_ker]
    constructor
    · intro h
      ext ⟨v, hv⟩
      have hle : subsum U X ≤ χ.ker := by
        refine Finset.sup_le fun i hi => ?_
        intro u hu
        let j : Fin (m i) := (eqU i).symm ⟨u, hu⟩
        have h0 : (if i ∈ X then (fun j => χ (eqU i j).1) else 0) j = 0 :=
          congrFun (congrFun h i) j
        simp only [hi, ↓reduceIte] at h0
        have heq : eqU i j = ⟨u, hu⟩ := (eqU i).apply_symm_apply ⟨u, hu⟩
        rw [heq] at h0
        exact h0
      exact hle hv
    · intro h
      funext i j
      change (if i ∈ X then (fun j => χ (eqU i j).1) else 0) j = 0
      split_ifs with hi
      · have hmem : (eqU i j).1 ∈ subsum U X := (Finset.le_sup hi : U i ≤ subsum U X) (eqU i j).2
        exact congrArg (fun f : ↥(subsum U X) →+ ZMod d => f ⟨(eqU i j).1, hmem⟩) h
      · rfl
  have hres_surj : Function.Surjective resX := char_extend_zmod hExp (subsum U X)
  have hres_range : Nat.card ↥resX.range = Nat.card (↥(subsum U X) →+ ZMod d) := by
    have e : ↥resX.range ≃ (↥(subsum U X) →+ ZMod d) :=
      { toFun := Subtype.val
        invFun := fun η => ⟨η, hres_surj η⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  have hsubExp : ∀ u : ↥(subsum U X), d • u = 0 := fun u => Subtype.ext (hExp u.1)
  have h1 := nat_card_eq_range_mul_ker φX
  have h2 := nat_card_eq_range_mul_ker resX
  rw [hφ_range, hker_eq] at h1
  rw [hres_range, nat_card_hom_zmod hsubExp] at h2
  have hcard : Nat.card ↥(C.map (projCode X)) = Nat.card ↥(subsum U X) :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.symm.trans h2)
  unfold codeRank subgroupPolymatroid subgroupRank
  rw [hcard]

/-- **M1 Proposition 2 (`thm:reduction`, Facts (a), (b), (c))**:
(a) Every `Z_d` stabilizer state's self-dual lift `h_S` is the rank polymatroid of a subgroup
    arrangement of exponent dividing `d`.
(b) Every subgroup arrangement `U` of exponent dividing `d` has connectivity vector `λ_{h_U}`
    realized by an explicit `Z_d` CSS stabilizer state. -/
theorem prop2_dictionary_reduction {d n : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (∀ st : ZdStabState d n,
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Fintype V) (U : Fin n → AddSubgroup V),
        (∀ v : V, d • v = 0) ∧
        ∀ X : Finset (Fin n), (subgroupPolymatroid U).val X = liftS st.pureEntropy X) ∧
    (∀ (V : Type) [AddCommGroup V] [Fintype V] (U : Fin n → AddSubgroup V),
      (∀ v : V, d • v = 0) →
      ∃ st : ZdStabState d n,
        ∀ X : Finset (Fin n), st.entropy X = connFun (subgroupPolymatroid U).val X) := by
  refine ⟨fun st => lemma1_4_stab_lift st, fun V _ _ U hExp => ?_⟩
  rcases lemma1_6_subgroup_realize_code hExp U with ⟨m, C, hC⟩
  refine ⟨cssStabState hd C, fun X => ?_⟩
  rw [(lemma1_5_css_entropy hd C X).1]
  unfold connFun
  rw [hC X, hC (Finset.univ \ X), hC Finset.univ]

/-- **M1 Doubling Corollary (`cor:doubling`)**:
For every `Z_d`-qudit stabilizer state `st`, viewing its Lagrangian subgroup `st.L` as a classical
code of length `2 * m i` per system yields a `Z_d` CSS state whose entropy vector equals
`2 • st.entropy`. -/
theorem cor_doubling_css {d n : ℕ} [NeZero d] (st : ZdStabState d n) :
    ∃ (m2 : Fin n → ℕ) (C : AddSubgroup (CodeSpace d m2)),
      (∀ i, m2 i = 2 * st.m i) ∧
      ∀ X : Finset (Fin n), (cssStabState st.hd C).entropy X = 2 * st.entropy X := by
  let m2 : Fin n → ℕ := fun i => 2 * st.m i
  let flattenLoc : ∀ i : Fin n, LocZd d (st.m i) ≃+ (Fin (m2 i) → ZMod d) := fun i =>
    { toFun := fun p j =>
        if h : j.1 < st.m i then p.1 ⟨j.1, h⟩
        else p.2 ⟨j.1 - st.m i, by have := j.2; dsimp only [m2] at this; omega⟩
      invFun := fun f =>
        (fun j => f ⟨j.1, by have := j.2; dsimp only [m2]; omega⟩,
         fun j => f ⟨j.1 + st.m i, by have := j.2; dsimp only [m2]; omega⟩)
      left_inv := fun p => by
        apply Prod.ext
        · funext j; simp [j.2]
        · funext j
          have hnot : ¬ (j.1 + st.m i < st.m i) := by omega
          simp [hnot]
      right_inv := fun f => by
        funext j
        by_cases h : j.1 < st.m i
        · simp [h]
        · have hEq : j.1 - st.m i + st.m i = j.1 := Nat.sub_add_cancel (Nat.le_of_not_lt h)
          simp [h, hEq]
      map_add' := fun p q => by funext j; by_cases h : j.1 < st.m i <;> simp [h] }
  let flatten : ZdPhase d st.m ≃+ CodeSpace d m2 :=
    { toFun := fun v i => flattenLoc i (v i)
      invFun := fun w i => (flattenLoc i).symm (w i)
      left_inv := fun v => by funext i; exact (flattenLoc i).symm_apply_apply (v i)
      right_inv := fun w => by funext i; exact (flattenLoc i).apply_symm_apply (w i)
      map_add' := fun u v => by funext i; exact (flattenLoc i).map_add (u i) (v i) }
  let C : AddSubgroup (CodeSpace d m2) := st.L.map flatten.toAddMonoidHom
  refine ⟨m2, C, fun _ => rfl, fun X => ?_⟩
  rw [(lemma1_5_css_entropy st.hd C X).1]
  have hproj_card : ∀ Y : Finset (Fin n),
      Nat.card ↥(C.map (projCode Y)) = Nat.card ↥(st.L.map (projCoords Y)) := by
    intro Y
    have e : ↥(st.L.map (projCoords Y)) ≃ ↥(C.map (projCode Y)) :=
      { toFun := fun v =>
          ⟨flatten v.1, by
            rcases v.2 with ⟨l, hl, hle⟩
            refine ⟨flatten l, ⟨l, hl, rfl⟩, ?_⟩
            funext i
            rw [← hle]
            change (if i ∈ Y then flattenLoc i (l i) else 0) =
              flattenLoc i (if i ∈ Y then l i else 0)
            split_ifs <;> simp⟩
        invFun := fun w =>
          ⟨flatten.symm w.1, by
            rcases w.2 with ⟨_, ⟨l, hl, rfl⟩, hwe⟩
            refine ⟨l, hl, ?_⟩
            funext i
            rw [← hwe]
            change (if i ∈ Y then l i else 0) =
              (flattenLoc i).symm (if i ∈ Y then flattenLoc i (l i) else 0)
            split_ifs <;> simp⟩
        left_inv := fun v => Subtype.ext (flatten.symm_apply_apply v.1)
        right_inv := fun w => Subtype.ext (flatten.apply_symm_apply w.1) }
    exact (Nat.card_congr e).symm
  have hrank : ∀ Y : Finset (Fin n),
      codeRank C Y = st.entropy Y + (∑ i ∈ Y, st.m i : ℝ) * Real.log d := by
    intro Y
    unfold codeRank ZdStabState.entropy
    rw [hproj_card Y]; ring
  have hsum_split : (∑ i ∈ X, st.m i : ℝ) + (∑ i ∈ Finset.univ \ X, st.m i : ℝ) =
      (∑ i : Fin n, st.m i : ℝ) := by
    have hN : ∑ i ∈ X, st.m i + ∑ i ∈ Finset.univ \ X, st.m i = ∑ i : Fin n, st.m i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
    exact_mod_cast hN
  unfold connFun
  rw [hrank X, hrank (Finset.univ \ X), hrank Finset.univ, st.entropy_purity X]
  have huniv0 : st.entropy Finset.univ = 0 := st.pureEntropy.univ_zero
  rw [huniv0]
  have hmul_sum : (∑ i ∈ X, st.m i : ℝ) * Real.log d +
      (∑ i ∈ Finset.univ \ X, st.m i : ℝ) * Real.log d =
      (∑ i : Fin n, st.m i : ℝ) * Real.log d := by
    rw [← add_mul, hsum_split]
  linarith

/-- **M1 Supplementary Lemma 1.7 (`lem:A-dual`, Duality preserves rank cones)**:
For any subgroup arrangement `U : Fin n → AddSubgroup V` in a finite abelian group `V` of exponent
dividing `d`, its dual polymatroid `(subgroupPolymatroid U).dual` is again the rank polymatroid of
a subgroup arrangement of exponent dividing `d`. -/
theorem lemma1_7_dual_preserves_rank {V : Type} [AddCommGroup V] [Fintype V]
    {n d : ℕ} [NeZero d] (hExp : ∀ v : V, d • v = 0) (U : Fin n → AddSubgroup V) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Fintype W) (U' : Fin n → AddSubgroup W),
      (∀ w : W, d • w = 0) ∧
      ∀ X : Finset (Fin n), (subgroupPolymatroid U').val X = (subgroupPolymatroid U).dual.val X := by
  classical
  let Q : Fin n → Type := fun i => ↥(U i)
  let σ : (∀ i : Fin n, Q i) →+ V :=
    { toFun := fun f => ∑ i : Fin n, (f i).1
      map_zero' := by simp
      map_add' := fun f g => by
        change (∑ i : Fin n, ((f i).1 + (g i).1)) = (∑ i : Fin n, (f i).1) + ∑ i : Fin n, (g i).1
        exact Finset.sum_add_distrib }
  let K : AddSubgroup (∀ i : Fin n, Q i) := σ.ker
  have hQexp : ∀ i (q : Q i), d • q = 0 := fun i q => Subtype.ext (hExp q.1)
  let W := (↥K →+ ZMod d)
  let U' : Fin n → AddSubgroup W := fun i =>
    AddMonoidHom.range
      { toFun := fun χ : Q i →+ ZMod d =>
          { toFun := fun v => χ (v.1 i)
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        map_zero' := AddMonoidHom.ext fun _ => rfl
        map_add' := fun _ _ => AddMonoidHom.ext fun _ => rfl }
  have hWexp : ∀ χ : W, d • χ = 0 := fun χ => hom_zmod_exp (fun v => by
    apply Subtype.ext; funext i; exact hQexp i (v.1 i)) χ
  refine ⟨W, inferInstance, inferInstance, U', hWexp, fun X => ?_⟩
  have hproj := lemma1_3_proj_vs_sum hQexp K X
  have hsum_card : ∀ Y : Finset (Fin n),
      Nat.card ↥(K.map (projCoords (Finset.univ \ Y))) * (∏ i ∈ Y, Nat.card ↥(U i)) =
      Nat.card ↥K * Nat.card ↥(subsum U Y) := by
    intro Y
    let σY : (∀ i : ↥Y, Q i.1) →+ V :=
      { toFun := fun f => ∑ i : ↥Y, (f i).1
        map_zero' := by simp
        map_add' := fun f g => by
          change (∑ i : ↥Y, ((f i).1 + (g i).1)) = (∑ i : ↥Y, (f i).1) + ∑ i : ↥Y, (g i).1
          exact Finset.sum_add_distrib }
    have hσY_range : σY.range = subsum U Y := by
      ext v
      simp only [σY, AddMonoidHom.mem_range]
      constructor
      · rintro ⟨f, rfl⟩
        change (∑ i : ↥Y, (f i).1) ∈ subsum U Y
        have hEq : (∑ i : ↥Y, (f i).1) = ∑ i ∈ Y, if hi : i ∈ Y then (f ⟨i, hi⟩).1 else 0 := by
          rw [← Finset.sum_coe_sort (s := Y)]
          refine Finset.sum_congr rfl fun i _ => by simp [i.2]
        rw [hEq]
        refine AddSubgroup.sum_mem _ fun i hi => ?_
        simp only [hi, ↓reduceDIte]
        exact (Finset.le_sup hi : U i ≤ subsum U Y) (f ⟨i, hi⟩).2
      · intro hv
        have hex : ∀ (S : Finset (Fin n)) (x : V), x ∈ subsum U S →
            ∃ f : ∀ i : ↥S, Q i.1, ∑ i : ↥S, (f i).1 = x := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro x hx
            rw [subsum_empty, AddSubgroup.mem_bot] at hx
            subst hx
            exact ⟨fun i => (Finset.notMem_empty i.1 i.2).elim, by simp⟩
          | @insert a s ha ih =>
            intro x hx
            have hsup : subsum U (insert a s) = U a ⊔ subsum U s := by
              unfold subsum; exact Finset.sup_insert
            rw [hsup] at hx
            rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, y, hy, rfl⟩
            rcases ih y hy with ⟨f, rfl⟩
            refine ⟨fun i =>
              if hia : i.1 = a then ⟨u, by rw [hia]; exact hu⟩
              else f ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩, ?_⟩
            let g : Fin n → V := fun j =>
              if hja : j = a then u
              else if hjs : j ∈ s then (f ⟨j, hjs⟩).1 else 0
            have h1 : (∑ i : ↥(insert a s),
                (if hia : i.1 = a then (⟨u, by rw [hia]; exact hu⟩ : Q i.1)
                 else f ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩).1) =
                ∑ j ∈ insert a s, g j := by
              rw [← Finset.sum_coe_sort (s := insert a s) (f := g)]
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [g]
              by_cases hia : i.1 = a
              · simp [hia]
              · have his : i.1 ∈ s := (Finset.mem_insert.mp i.2).resolve_left hia
                simp [hia, his]
            rw [h1, Finset.sum_insert ha]
            have hga : g a = u := by simp [g]
            rw [hga]
            congr 1
            rw [← Finset.sum_coe_sort (s := s) (f := g)]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp [g, hne, i.2]
        exact hex Y v hv
    let prC : ↥K →+ (∀ i : Fin n, Q i) := (projCoords (Finset.univ \ Y)).comp K.subtype
    have hprC_range : prC.range = K.map (projCoords (Finset.univ \ Y)) := by
      ext w; simp [prC, AddMonoidHom.mem_range, AddSubgroup.mem_map]
    have eKer : ↥prC.ker ≃ ↥σY.ker :=
      { toFun := fun k =>
          ⟨fun i => k.1.1 i.1, by
            change ∑ i : ↥Y, (k.1.1 i.1).1 = 0
            have h0 : ∑ i : Fin n, (k.1.1 i).1 = 0 := k.1.2
            have hzero : ∀ i ∉ Y, (k.1.1 i).1 = 0 := fun i hi => by
              have hk2 : projCoords (Finset.univ \ Y) k.1.1 = 0 := k.2
              have hki := congrFun hk2 i
              have hi' : i ∈ Finset.univ \ Y := by simp [hi]
              change (if i ∈ Finset.univ \ Y then k.1.1 i else 0) = 0 at hki
              simp only [hi', ↓reduceIte] at hki
              exact congrArg Subtype.val hki
            have hsub : ∑ i ∈ Y, (k.1.1 i).1 = ∑ i : Fin n, (k.1.1 i).1 :=
              Finset.sum_subset (Finset.subset_univ Y) (fun i _ hi => hzero i hi)
            rw [← Finset.sum_coe_sort (s := Y)] at hsub
            exact hsub.trans h0⟩
        invFun := fun f =>
          ⟨⟨fun i => if hi : i ∈ Y then f.1 ⟨i, hi⟩ else (0 : Q i), by
            change ∑ i : Fin n, (if hi : i ∈ Y then f.1 ⟨i, hi⟩ else (0 : Q i)).1 = 0
            have hEq : ∑ i : Fin n, (if hi : i ∈ Y then f.1 ⟨i, hi⟩ else (0 : Q i)).1 =
                ∑ i ∈ Y, (if hi : i ∈ Y then f.1 ⟨i, hi⟩ else (0 : Q i)).1 := by
              refine (Finset.sum_subset (Finset.subset_univ Y) fun i _ hi => ?_).symm
              simp [hi]
            rw [hEq, ← Finset.sum_coe_sort (s := Y)
                  (f := fun i => (if hi : i ∈ Y then f.1 ⟨i, hi⟩ else (0 : Q i)).1)]
            refine (Finset.sum_congr rfl fun i _ => ?_).trans f.2
            simp [i.2]⟩, by
            funext i
            change (if i ∈ Finset.univ \ Y then (if hi : i ∈ Y then f.1 ⟨i, hi⟩ else (0 : Q i)) else 0) = 0
            split_ifs with h1 h2
            · exact absurd h2 (Finset.mem_sdiff.mp h1).2
            · rfl
            · rfl⟩
        left_inv := fun k => by
          apply Subtype.ext; apply Subtype.ext; funext i
          by_cases hi : i ∈ Y
          · simp [hi]
          · have hk2 : projCoords (Finset.univ \ Y) k.1.1 = 0 := k.2
            have hki := congrFun hk2 i
            have hi' : i ∈ Finset.univ \ Y := by simp [hi]
            change (if i ∈ Finset.univ \ Y then k.1.1 i else 0) = 0 at hki
            simp only [hi', ↓reduceIte] at hki
            simp [hi, hki]
        right_inv := fun f => by apply Subtype.ext; funext i; simp }
    have hcard_σY := nat_card_eq_range_mul_ker σY
    have hcard_prC := nat_card_eq_range_mul_ker prC
    rw [hσY_range] at hcard_σY
    rw [hprC_range, Nat.card_congr eKer] at hcard_prC
    have hprod_Y : Nat.card (∀ i : ↥Y, Q i.1) = ∏ i ∈ Y, Nat.card ↥(U i) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      dsimp only [Q]
      rw [Finset.prod_coe_sort (s := Y) (f := fun i => Fintype.card ↥(U i))]
      refine Finset.prod_congr rfl fun i _ => (Nat.card_eq_fintype_card).symm
    rw [hprod_Y] at hcard_σY
    calc Nat.card ↥(K.map (projCoords (Finset.univ \ Y))) * (∏ i ∈ Y, Nat.card ↥(U i))
        = Nat.card ↥(K.map (projCoords (Finset.univ \ Y))) *
            (Nat.card ↥(subsum U Y) * Nat.card ↥σY.ker) := by rw [hcard_σY]
      _ = (Nat.card ↥(K.map (projCoords (Finset.univ \ Y))) * Nat.card ↥σY.ker) *
            Nat.card ↥(subsum U Y) := by ring
      _ = Nat.card ↥K * Nat.card ↥(subsum U Y) := by rw [← hcard_prC]
  have h1 := hsum_card (Finset.univ \ X)
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)] at h1
  have h2 := hsum_card Finset.univ
  have hKempty : Nat.card ↥(K.map (projCoords (Finset.univ \ (Finset.univ : Finset (Fin n))))) = 1 := by
    rw [Finset.sdiff_self]
    have hbot : K.map (projCoords (∅ : Finset (Fin n))) = ⊥ := by
      ext v
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨_, _, rfl⟩; funext i; simp [projCoords]
      · rintro rfl; exact ⟨0, K.zero_mem, by funext i; simp [projCoords]⟩
    rw [hbot]
    have e : ↥(⊥ : AddSubgroup (∀ i : Fin n, Q i)) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, AddSubgroup.zero_mem _⟩
        left_inv := fun x => Subtype.ext (AddSubgroup.mem_bot.mp x.2).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  rw [hKempty, one_mul] at h2
  have hprod_split : (∏ i ∈ X, Nat.card ↥(U i)) * (∏ i ∈ Finset.univ \ X, Nat.card ↥(U i)) =
      ∏ i : Fin n, Nat.card ↥(U i) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
  have hpos_prod : 0 < ∏ i ∈ Finset.univ \ X, Nat.card ↥(U i) :=
    Finset.prod_pos fun i _ => Nat.card_pos
  have hcard_dual : Nat.card ↥(K.map (projCoords X)) * Nat.card ↥(subsum U Finset.univ) =
      (∏ i ∈ X, Nat.card ↥(U i)) * Nat.card ↥(subsum U (Finset.univ \ X)) := by
    refine Nat.eq_of_mul_eq_mul_right hpos_prod ?_
    calc Nat.card ↥(K.map (projCoords X)) * Nat.card ↥(subsum U Finset.univ) *
          (∏ i ∈ Finset.univ \ X, Nat.card ↥(U i))
        = (Nat.card ↥(K.map (projCoords X)) * (∏ i ∈ Finset.univ \ X, Nat.card ↥(U i))) *
            Nat.card ↥(subsum U Finset.univ) := by ring
      _ = (Nat.card ↥K * Nat.card ↥(subsum U (Finset.univ \ X))) *
            Nat.card ↥(subsum U Finset.univ) := by rw [h1]
      _ = (Nat.card ↥K * Nat.card ↥(subsum U Finset.univ)) *
            Nat.card ↥(subsum U (Finset.univ \ X)) := by ring
      _ = (∏ i : Fin n, Nat.card ↥(U i)) * Nat.card ↥(subsum U (Finset.univ \ X)) := by rw [← h2]
      _ = (∏ i ∈ X, Nat.card ↥(U i)) * (∏ i ∈ Finset.univ \ X, Nat.card ↥(U i)) *
            Nat.card ↥(subsum U (Finset.univ \ X)) := by rw [← hprod_split]
      _ = _ := by ring
  have hpos_X : (0 : ℝ) < ∏ i ∈ X, (Nat.card ↥(U i) : ℝ) :=
    Finset.prod_pos fun i _ => nat_card_subgroup_cast_pos _
  have hlog : Real.log (Nat.card ↥(K.map (projCoords X))) +
      Real.log (Nat.card ↥(subsum U Finset.univ)) =
      (∑ i ∈ X, Real.log (Nat.card ↥(U i))) +
        Real.log (Nat.card ↥(subsum U (Finset.univ \ X))) := by
    rw [← Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _))
          (ne_of_gt (nat_card_subgroup_cast_pos _))]
    have hcast : ((Nat.card ↥(K.map (projCoords X)) : ℝ) *
        (Nat.card ↥(subsum U Finset.univ) : ℝ)) =
        (∏ i ∈ X, (Nat.card ↥(U i) : ℝ)) *
          (Nat.card ↥(subsum U (Finset.univ \ X)) : ℝ) := by exact_mod_cast hcard_dual
    rw [hcast, Real.log_mul (ne_of_gt hpos_X) (ne_of_gt (nat_card_subgroup_cast_pos _)),
        Real.log_prod (fun i _ => ne_of_gt (nat_card_subgroup_cast_pos _))]
  change subgroupRank (subsum U' X) =
    (∑ i ∈ X, (subgroupPolymatroid U).val {i}) +
      (subgroupPolymatroid U).val (Finset.univ \ X) -
      (subgroupPolymatroid U).val Finset.univ
  simp only [subgroupPolymatroid, subsum_singleton]
  unfold subgroupRank
  rw [← hproj]
  linarith

/-- Indicator set function `1_i(X) = 1` if `i ∈ X` else `0`. -/
def indSet {n : ℕ} (i : Fin n) (X : Finset (Fin n)) : ℝ :=
  if i ∈ X then 1 else 0

/-- Balanced form `f_bal(h) = f(h) - ∑_i f(1_i) (h(N) - h(N \ {i}))` of a linear functional `f`
(M1 Corollary 3 / Supplementary Note 1.6). -/
def balancedForm {n : ℕ} (f : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ) (h : Finset (Fin n) → ℝ) : ℝ :=
  f h - ∑ i : Fin n, f (indSet i) * (h Finset.univ - h (Finset.univ.erase i))

/-- Single-coordinate coloop stripping on a subgroup arrangement `U : Fin n → AddSubgroup V`:
replacing `U i` by `U i ⊓ subsum U (univ.erase i)` subtracts `h(i | univ \ {i}) • 1_i`. -/
theorem subgroup_strip_single {V : Type*} [AddCommGroup V] [Fintype V] {n : ℕ}
    (U : Fin n → AddSubgroup V) (i : Fin n) :
    let U' : Fin n → AddSubgroup V := fun j =>
      if j = i then U i ⊓ subsum U (Finset.univ.erase i) else U j
    ∀ X : Finset (Fin n),
      (subgroupPolymatroid U').val X =
        (subgroupPolymatroid U).val X -
          ((subgroupPolymatroid U).val Finset.univ -
            (subgroupPolymatroid U).val (Finset.univ.erase i)) * indSet i X := by
  classical
  intro U' X
  by_cases hi : i ∈ X
  · have hind : indSet i X = 1 := by simp [indSet, hi]
    rw [hind, mul_one]
    let A : AddSubgroup V := subsum U (X.erase i)
    have hA_le : A ≤ subsum U (Finset.univ.erase i) :=
      subsum_mono U (Finset.erase_subset_erase i (Finset.subset_univ X))
    have hUX : subsum U X = U i ⊔ A := by
      have hins : insert i (X.erase i) = X := Finset.insert_erase hi
      conv_lhs => rw [← hins]
      unfold subsum A; exact Finset.sup_insert
    have hU'X : subsum U' X = U' i ⊔ A := by
      have hins : insert i (X.erase i) = X := Finset.insert_erase hi
      conv_lhs => rw [← hins]
      unfold subsum A
      rw [Finset.sup_insert]
      congr 1
      refine Finset.sup_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [U', hne]
    have hUi' : U' i = U i ⊓ subsum U (Finset.univ.erase i) := by simp [U']
    have hinf_eq : U' i ⊓ A = U i ⊓ A := by
      rw [hUi', inf_assoc, inf_eq_right.mpr hA_le]
    have hmod1 := subgroupRank_modular (U i) A
    have hmod2 := subgroupRank_modular (U' i) A
    have hmod_univ := subgroupRank_modular (U i) (subsum U (Finset.univ.erase i))
    have huniv : U i ⊔ subsum U (Finset.univ.erase i) = subsum U Finset.univ := by
      have hins : insert i (Finset.univ.erase i) = Finset.univ :=
        Finset.insert_erase (Finset.mem_univ i)
      conv_rhs => rw [← hins]
      unfold subsum; exact Finset.sup_insert.symm
    rw [huniv] at hmod_univ
    rw [hinf_eq] at hmod2
    change subgroupRank (subsum U' X) =
      subgroupRank (subsum U X) - (subgroupRank (subsum U Finset.univ) -
        subgroupRank (subsum U (Finset.univ.erase i)))
    rw [hUX, hU'X]
    rw [← hUi'] at hmod_univ
    linarith
  · have hind : indSet i X = 0 := by simp [indSet, hi]
    rw [hind, mul_zero, sub_zero]
    change subgroupRank (subsum U' X) = subgroupRank (subsum U X)
    congr 1
    unfold subsum
    refine Finset.sup_congr rfl fun j hj => ?_
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    simp [U', hne]

/-- Iterated coloop stripping across all coordinates `i : Fin n` inside the same group `V`. -/
theorem subgroup_strip_all {V : Type*} [AddCommGroup V] [Fintype V] {n : ℕ}
    (U : Fin n → AddSubgroup V) :
    ∃ U_bal : Fin n → AddSubgroup V,
      ∀ X : Finset (Fin n),
        (subgroupPolymatroid U_bal).val X =
          (subgroupPolymatroid U).val X -
            ∑ i : Fin n,
              ((subgroupPolymatroid U).val Finset.univ -
                (subgroupPolymatroid U).val (Finset.univ.erase i)) * indSet i X := by
  classical
  suffices hS : ∀ S : Finset (Fin n),
      ∃ U' : Fin n → AddSubgroup V,
        ∀ X : Finset (Fin n),
          (subgroupPolymatroid U').val X =
            (subgroupPolymatroid U).val X -
              ∑ i ∈ S,
                ((subgroupPolymatroid U).val Finset.univ -
                  (subgroupPolymatroid U).val (Finset.univ.erase i)) * indSet i X by
    exact hS Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨U, fun X => by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨Us, hUs⟩
    let U' : Fin n → AddSubgroup V := fun j =>
      if j = a then Us a ⊓ subsum Us (Finset.univ.erase a) else Us j
    refine ⟨U', fun X => ?_⟩
    have hstep := subgroup_strip_single Us a X
    have hgap : (subgroupPolymatroid Us).val Finset.univ -
        (subgroupPolymatroid Us).val (Finset.univ.erase a) =
        (subgroupPolymatroid U).val Finset.univ -
        (subgroupPolymatroid U).val (Finset.univ.erase a) := by
      rw [hUs Finset.univ, hUs (Finset.univ.erase a)]
      have hsame : ∀ i ∈ s, indSet i (Finset.univ.erase a) = indSet i Finset.univ := by
        intro i hi
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [indSet, hne]
      have hsum_eq :
          (∑ i ∈ s, ((subgroupPolymatroid U).val Finset.univ -
            (subgroupPolymatroid U).val (Finset.univ.erase i)) * indSet i (Finset.univ.erase a)) =
          (∑ i ∈ s, ((subgroupPolymatroid U).val Finset.univ -
            (subgroupPolymatroid U).val (Finset.univ.erase i)) * indSet i Finset.univ) :=
        Finset.sum_congr rfl fun i hi => by rw [hsame i hi]
      linarith
    rw [hstep, hUs X, hgap, Finset.sum_insert ha]
    ring

/-- **M1 Corollary 3 (`cor:balanced`, Balanced inequalities)**:
1. `balancedForm f` vanishes on every indicator `indSet j`.
2. If a linear functional `f` is nonnegative on every subgroup arrangement of exponent dividing `d`,
   then `balancedForm f` is also nonnegative on every subgroup arrangement of exponent dividing `d`.
3. On every pure-symmetric vector `S : PureEntropy n`, `balancedForm f S.val = f (liftS S)`;
   in particular, `balancedForm f st.entropy ≥ 0` for every `Z_d`-qudit stabilizer state `st`. -/
theorem cor3_balanced_inequalities {n d : ℕ} [NeZero d]
    (f : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ (V : Type) [AddCommGroup V] [Fintype V] (U : Fin n → AddSubgroup V),
      (∀ v : V, d • v = 0) → 0 ≤ f (subgroupPolymatroid U).val) :
    (∀ j : Fin n, balancedForm f (indSet j) = 0) ∧
    (∀ (V : Type) [AddCommGroup V] [Fintype V] (U : Fin n → AddSubgroup V),
      (∀ v : V, d • v = 0) → 0 ≤ balancedForm f (subgroupPolymatroid U).val) ∧
    (∀ S : PureEntropy n, balancedForm f S.val = f (liftS S)) ∧
    (∀ st : ZdStabState d n, 0 ≤ balancedForm f st.entropy) := by
  classical
  have hbal_ind : ∀ j : Fin n, balancedForm f (indSet j) = 0 := by
    intro j
    unfold balancedForm
    rw [Finset.sum_eq_single j]
    · have h1 : indSet j Finset.univ = 1 := by simp [indSet]
      have h2 : indSet j (Finset.univ.erase j) = 0 := by simp [indSet]
      rw [h1, h2]; ring
    · intro i _ hij
      have h1 : indSet j Finset.univ = 1 := by simp [indSet]
      have h2 : indSet j (Finset.univ.erase i) = 1 := by simp [indSet, hij.symm]
      rw [h1, h2]; ring
    · intro h; exact absurd (Finset.mem_univ j) h
  have hbal_sub : ∀ (V : Type) [AddCommGroup V] [Fintype V] (U : Fin n → AddSubgroup V),
      (∀ v : V, d • v = 0) → 0 ≤ balancedForm f (subgroupPolymatroid U).val := by
    intro V _ _ U hExp
    rcases subgroup_strip_all U with ⟨U_bal, hU_bal⟩
    have hfun : (subgroupPolymatroid U_bal).val =
        (subgroupPolymatroid U).val -
          ∑ i : Fin n,
            ((subgroupPolymatroid U).val Finset.univ -
              (subgroupPolymatroid U).val (Finset.univ.erase i)) • indSet i := by
      ext X
      rw [hU_bal X]
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hEval : balancedForm f (subgroupPolymatroid U).val = f (subgroupPolymatroid U_bal).val := by
      rw [hfun, map_sub, map_sum]
      unfold balancedForm
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hEval]
    exact hf V U_bal hExp
  have hbal_pure : ∀ S : PureEntropy n, balancedForm f S.val = f (liftS S) := by
    intro S
    have hlift_eq : liftS S = S.val + ∑ i : Fin n, S.val {i} • indSet i := by
      ext X
      unfold liftS
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indSet]
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hgap : ∀ i : Fin n, liftS S Finset.univ - liftS S (Finset.univ.erase i) = 0 := by
      intro i
      unfold liftS
      have hcompl : Finset.univ \ ({i} : Finset (Fin n)) = Finset.univ.erase i := by
        ext j; simp [and_comm]
      have hp : S.val (Finset.univ.erase i) = S.val {i} := by
        rw [← hcompl, S.purity {i}]
      have hsum : ∑ j ∈ Finset.univ, S.val {j} =
          S.val {i} + ∑ j ∈ Finset.univ.erase i, S.val {j} :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      rw [S.univ_zero, hp, hsum]; ring
    have h1 : balancedForm f (liftS S) = f (liftS S) := by
      unfold balancedForm
      simp_rw [hgap, mul_zero, Finset.sum_const_zero, sub_zero]
    have hlin : balancedForm f (liftS S) = balancedForm f S.val := by
      rw [hlift_eq]
      unfold balancedForm
      rw [map_add, map_sum]
      have h2 : ∑ i : Fin n, f (indSet i) *
          ((S.val + ∑ j : Fin n, S.val {j} • indSet j) Finset.univ -
           (S.val + ∑ j : Fin n, S.val {j} • indSet j) (Finset.univ.erase i)) =
          (∑ i : Fin n, f (indSet i) * (S.val Finset.univ - S.val (Finset.univ.erase i))) +
          ∑ j : Fin n, S.val {j} * f (indSet j) := by
        have hterm : ∀ i : Fin n,
            (S.val + ∑ j : Fin n, S.val {j} • indSet j) Finset.univ -
            (S.val + ∑ j : Fin n, S.val {j} • indSet j) (Finset.univ.erase i) =
            (S.val Finset.univ - S.val (Finset.univ.erase i)) + S.val {i} := by
          intro i
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hsub : (∑ j : Fin n, S.val {j} * indSet j Finset.univ) -
              (∑ j : Fin n, S.val {j} * indSet j (Finset.univ.erase i)) = S.val {i} := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
            · simp [indSet]
            · intro j _ hji; simp [indSet, hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          linarith
        simp_rw [hterm, mul_add, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h2]
      have hsum_smul : (∑ j : Fin n, f (S.val {j} • indSet j)) =
          ∑ j : Fin n, S.val {j} * f (indSet j) :=
        Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      rw [hsum_smul]
      ring
    exact hlin.symm.trans h1
  refine ⟨hbal_ind, hbal_sub, hbal_pure, fun st => ?_⟩
  rcases lemma1_4_stab_lift st with ⟨V, _, _, U, hExp, hU⟩
  have h1 := hbal_pure st.pureEntropy
  change balancedForm f st.entropy = f (liftS st.pureEntropy) at h1
  have hfun : liftS st.pureEntropy = (subgroupPolymatroid U).val := by
    ext X; exact (hU X).symm
  rw [h1, hfun]
  exact hf V U hExp

end CSSAndDictionary

end M1Lean
