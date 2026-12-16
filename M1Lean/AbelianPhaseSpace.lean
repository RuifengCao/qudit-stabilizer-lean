module

public import M1Lean.Polymatroid
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Abelian Secret-Sharing and Phase-Space Dichotomy (M1 Supplementary Lemmas 10.1 & 10.4)

This module formalizes the two discrete algebraic core theorems of M1's quantum secret sharing
analysis (`appK_qss.tex`):
1. **Supplementary Lemma 10.1 (`lemma10_1_fano_odd_qss`)**: for every subgroup arrangement
   `T : Fin 7 → AddSubgroup V` in a finite abelian group `V` of odd order, the strengthened
   odd-order Fano port inequality holds, implying the `4/3` share-size lower bound of
   M1 Proposition 1(i).
2. **Supplementary Lemma 10.4 (`lemma10_4_ag32_two_torsion`, `lemma10_4_r8_odd_card`)**:
   for any finite abelian phase space `V` carrying a subgroup `L ≤ V_R × (Fin 7 → V)` whose
   projection orders match the matroid `AG(3,2)` or `R_8`, `AG(3,2)` forces `2 • x = 0` for
   all `x ∈ V` while `R_8` forces `V[2] = {0}` and `Odd (Fintype.card V)`. This locks the
   abelian phase-space half of M1 Proposition 1(iv) and Theorem 1 Step 6.
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

/-! ## Odd-Order Multiplication by 2 and Basic Subgroup Cardinality Lemmas -/

section OddAbelianHelpers

variable {V : Type*} [AddCommGroup V]

/-- On a finite abelian group of odd order, multiplication by `2` is injective. -/
theorem two_smul_injective_of_odd [Fintype V] (hodd : Odd (Fintype.card V)) :
    Function.Injective (fun v : V => (2 : ℕ) • v) := by
  intro x y hxy
  have hzero : (2 : ℕ) • (x - y) = 0 := by
    rw [smul_sub]
    exact sub_eq_zero.mpr hxy
  rcases hodd with ⟨k, hk⟩
  have hcard : (Fintype.card V) • (x - y) = 0 := card_nsmul_eq_zero
  rw [hk, add_smul, one_smul, mul_comm, mul_nsmul', hzero, smul_zero, zero_add] at hcard
  exact sub_eq_zero.mp hcard

/-- If `V` is a finite abelian group with no elements of order `2`, then `|V|` is odd. -/
theorem odd_card_of_two_torsion_trivial [Fintype V] (h2 : ∀ x : V, (2 : ℕ) • x = 0 → x = 0) :
    Odd (Fintype.card V) := by
  by_contra hnot
  have heven : Even (Fintype.card V) := Nat.not_odd_iff_even.mp hnot
  have hdvd : 2 ∣ Fintype.card V := even_iff_two_dvd.mp heven
  have hprime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases @exists_prime_addOrderOf_dvd_card V _ _ 2 hprime2 hdvd with ⟨x, hx⟩
  have h2x : (2 : ℕ) • x = 0 := by
    rw [← hx]
    exact @addOrderOf_nsmul_eq_zero V _ x
  have hx0 : x = 0 := h2 x h2x
  rw [hx0, addOrderOf_zero (G := V)] at hx
  omega

theorem bijective_of_injective_of_card_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hfc : Fintype.card α = Fintype.card β := by
    simpa [Nat.card_eq_fintype_card] using hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hfc⟩

theorem bijective_of_surjective_of_card_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hsurj : Function.Surjective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hfc : Fintype.card α = Fintype.card β := by
    simpa [Nat.card_eq_fintype_card] using hcard
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hfc⟩

/-- First isomorphism cardinality identity `|G| = |f.range| * |f.ker|`. -/
theorem nat_card_eq_range_mul_ker {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) :
    Nat.card G = Nat.card ↥f.range * Nat.card ↥f.ker := by
  have hq := AddSubgroup.card_mul_index f.ker
  have eQ : G ⧸ f.ker ≃ ↥f.range := (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  have hind : f.ker.index = Nat.card (G ⧸ f.ker) := rfl
  rw [hind, Nat.card_congr eQ] at hq
  linarith

/-- Submultiplicativity of subgroup sums: `|A ⊔ B| ≤ |A| * |B|`. -/
theorem nat_card_sup_le_mul [Fintype V] (A B : AddSubgroup V) :
    Nat.card ↥(A ⊔ B) ≤ Nat.card ↥A * Nat.card ↥B := by
  have h := card_sup_mul_card_inf A B
  have hpos : 1 ≤ Nat.card ↥(A ⊓ B) := Nat.card_pos
  calc Nat.card ↥(A ⊔ B)
      = Nat.card ↥(A ⊔ B) * 1 := (Nat.mul_one _).symm
    _ ≤ Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) := Nat.mul_le_mul_left _ hpos
    _ = Nat.card ↥A * Nat.card ↥B := h

/-- Exact intersection rank identity `I(A; B) = log |A ⊓ B|` for subgroup arrangements. -/
theorem subgroup_cmi_empty_eq_inf [Fintype V] {n : ℕ} (U : Fin n → AddSubgroup V)
    (P Q : Finset (Fin n)) :
    (subgroupPolymatroid U).cmi P Q ∅ = subgroupRank (subsum U P ⊓ subsum U Q) := by
  simp only [Polymatroid.cmi, Finset.union_empty, subgroupPolymatroid, subsum_empty,
    subgroupRank_bot, subsum_union]
  have hmod := subgroupRank_modular (subsum U P) (subsum U Q)
  linarith

end OddAbelianHelpers

/-! ## M1 Supplementary Lemma 10.1 (`fano-odd`) -/

section Lemma10_1

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- **M1 Supplementary Lemma 10.1 (Strong form, Eq. K-fano-strong)**:
For any seven subgroups `T 0, ..., T 6` of a finite abelian group `V` of odd order,
`I(0; 123) ≤ h(1|04) + h(2|05) + h(3|06) + I(0; 234) + I(0; 135) + I(0; 126) + I(0; 456)`. -/
theorem lemma10_1_fano_odd_strong (hodd : Odd (Fintype.card V)) (T : Fin 7 → AddSubgroup V) :
    let h := subgroupPolymatroid T
    h.cmi {0} {1, 2, 3} ∅ ≤
      h.hCond {1} {0, 4} + h.hCond {2} {0, 5} + h.hCond {3} {0, 6} +
      h.cmi {0} {2, 3, 4} ∅ + h.cmi {0} {1, 3, 5} ∅ +
      h.cmi {0} {1, 2, 6} ∅ + h.cmi {0} {4, 5, 6} ∅ := by
  classical
  -- Step 1: Define `D = {(a1, a2, a3) ∈ T1 × T2 × T3 : a1 + a2 + a3 ∈ T0}` and `σ : D → T0 ∩ (T1+T2+T3)`.
  let sumMap : ↥(T 1) × ↥(T 2) × ↥(T 3) →+ V :=
    { toFun := fun p => p.1.1 + p.2.1.1 + p.2.2.1
      map_zero' := by simp
      map_add' := fun p q => by
        change (p.1.1 + q.1.1) + (p.2.1.1 + q.2.1.1) + (p.2.2.1 + q.2.2.1) =
          (p.1.1 + p.2.1.1 + p.2.2.1) + (q.1.1 + q.2.1.1 + q.2.2.1)
        abel }
  let D : AddSubgroup (↥(T 1) × ↥(T 2) × ↥(T 3)) := (T 0).comap sumMap
  let target : AddSubgroup V := T 0 ⊓ (T 1 ⊔ T 2 ⊔ T 3)
  let σ : ↥D →+ ↥target :=
    { toFun := fun p =>
        ⟨p.1.1.1 + p.1.2.1.1 + p.1.2.2.1, p.2, by
          refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_
          · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left p.1.1.2)
          · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right p.1.2.1.2)
          · exact AddSubgroup.mem_sup_right p.1.2.2.2⟩
      map_zero' := by ext; simp
      map_add' := fun p q => by
        ext
        change (p.1.1.1 + q.1.1.1) + (p.1.2.1.1 + q.1.2.1.1) + (p.1.2.2.1 + q.1.2.2.1) =
          (p.1.1.1 + p.1.2.1.1 + p.1.2.2.1) + (q.1.1.1 + q.1.2.1.1 + q.1.2.2.1)
        abel }
  have hσ_surj : Function.Surjective σ := by
    rintro ⟨x, hx0, hx123⟩
    rcases AddSubgroup.mem_sup.mp hx123 with ⟨a12, ha12, a3, ha3, hx_eq⟩
    rcases AddSubgroup.mem_sup.mp ha12 with ⟨a1, ha1, a2, ha2, ha12_eq⟩
    have hx_sum : a1 + a2 + a3 = x := by rw [ha12_eq, hx_eq]
    have hmemD : (⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩) ∈ D := by
      change a1 + a2 + a3 ∈ T 0
      rw [hx_sum]; exact hx0
    exact ⟨⟨(⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩), hmemD⟩, Subtype.ext hx_sum⟩
  have hσ_range_card : Nat.card ↥σ.range = Nat.card ↥target := by
    have hr : σ.range = ⊤ := AddMonoidHom.range_eq_top.mpr hσ_surj
    rw [hr]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  have hD_eq : Nat.card ↥D = Nat.card ↥target * Nat.card ↥σ.ker := by
    rw [nat_card_eq_range_mul_ker σ, hσ_range_card]
  -- Step 2: Quotient maps `q1, q2, q3` measuring `[T_i : T_i ∩ (T_0 + T_{i+3})]`.
  let q1 : ↥(T 1) →+ V ⧸ (T 0 ⊔ T 4) := (QuotientAddGroup.mk' (T 0 ⊔ T 4)).comp (T 1).subtype
  let q2 : ↥(T 2) →+ V ⧸ (T 0 ⊔ T 5) := (QuotientAddGroup.mk' (T 0 ⊔ T 5)).comp (T 2).subtype
  let q3 : ↥(T 3) →+ V ⧸ (T 0 ⊔ T 6) := (QuotientAddGroup.mk' (T 0 ⊔ T 6)).comp (T 3).subtype
  have hq_card : ∀ (A B : AddSubgroup V),
      let q := (QuotientAddGroup.mk' B).comp A.subtype
      Nat.card ↥q.range * Nat.card ↥B = Nat.card ↥(A ⊔ B) := by
    intro A B q
    have h1 := nat_card_eq_range_mul_ker q
    have eKer : ↥q.ker ≃ ↥(A ⊓ B) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, (QuotientAddGroup.eq_zero_iff x.1.1).mp x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, (QuotientAddGroup.eq_zero_iff x.1).mpr x.2.2⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun x => by ext; rfl }
    rw [Nat.card_congr eKer] at h1
    have hmod := card_sup_mul_card_inf A B
    have hpos : 0 < Nat.card ↥(A ⊓ B) := Nat.card_pos
    have hmul : (Nat.card ↥q.range * Nat.card ↥B) * Nat.card ↥(A ⊓ B) =
        Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) := by
      calc (Nat.card ↥q.range * Nat.card ↥B) * Nat.card ↥(A ⊓ B)
          = (Nat.card ↥q.range * Nat.card ↥(A ⊓ B)) * Nat.card ↥B := by ring
        _ = Nat.card ↥A * Nat.card ↥B := by rw [← h1]
        _ = Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) := hmod.symm
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hq1_mul : Nat.card ↥q1.range * Nat.card ↥(T 0 ⊔ T 4) = Nat.card ↥(T 1 ⊔ (T 0 ⊔ T 4)) :=
    hq_card (T 1) (T 0 ⊔ T 4)
  have hq2_mul : Nat.card ↥q2.range * Nat.card ↥(T 0 ⊔ T 5) = Nat.card ↥(T 2 ⊔ (T 0 ⊔ T 5)) :=
    hq_card (T 2) (T 0 ⊔ T 5)
  have hq3_mul : Nat.card ↥q3.range * Nat.card ↥(T 0 ⊔ T 6) = Nat.card ↥(T 3 ⊔ (T 0 ⊔ T 6)) :=
    hq_card (T 3) (T 0 ⊔ T 6)
  -- Define `qD : D →+ q1.range × q2.range × q3.range` whose kernel is `D_0`.
  let qD : ↥D →+ ↥q1.range × ↥q2.range × ↥q3.range :=
    { toFun := fun p =>
        (⟨q1 p.1.1, ⟨p.1.1, rfl⟩⟩,
         ⟨q2 p.1.2.1, ⟨p.1.2.1, rfl⟩⟩,
         ⟨q3 p.1.2.2, ⟨p.1.2.2, rfl⟩⟩)
      map_zero' := by ext <;> simp
      map_add' := fun p q => by ext <;> simp [map_add] }
  have hD_le_D0 : Nat.card ↥D ≤
      (Nat.card ↥q1.range * Nat.card ↥q2.range * Nat.card ↥q3.range) * Nat.card ↥qD.ker := by
    rw [nat_card_eq_range_mul_ker qD]
    have hle : Nat.card ↥qD.range ≤ Nat.card (↥q1.range × ↥q2.range × ↥q3.range) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Nat.card_prod, Nat.card_prod, ← Nat.mul_assoc] at hle
    exact Nat.mul_le_mul_right _ hle
  -- Step 3: Restrict `σ` to `qD.ker` (`D_0`) and show `2 • σ(D_0) ⊆ K`.
  let K1 : AddSubgroup V := T 0 ⊓ (T 2 ⊔ T 3 ⊔ T 4)
  let K2 : AddSubgroup V := T 0 ⊓ (T 1 ⊔ T 3 ⊔ T 5)
  let K3 : AddSubgroup V := T 0 ⊓ (T 1 ⊔ T 2 ⊔ T 6)
  let K4 : AddSubgroup V := T 0 ⊓ (T 4 ⊔ T 5 ⊔ T 6)
  let K : AddSubgroup V := K1 ⊔ K2 ⊔ K3 ⊔ K4
  let σ0 : ↥qD.ker →+ ↥target := σ.comp qD.ker.subtype
  have hker0_le : Nat.card ↥σ0.ker ≤ Nat.card ↥σ.ker := by
    let incl : ↥σ0.ker → ↥σ.ker := fun x => ⟨x.1.1, x.2⟩
    refine Nat.card_le_card_of_injective incl ?_
    intro x y hxy
    have hval : (incl x).1 = (incl y).1 := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext hval)
  have h2σ0_mem_K : ∀ x : ↥σ0.range, (2 : ℕ) • x.1.1 ∈ K := by
    rintro ⟨y, ⟨p, hp_ker⟩, rfl⟩
    have hq1_zero : q1 p.1.1 = 0 := by
      have := congrArg (fun z : ↥q1.range × ↥q2.range × ↥q3.range => z.1.1) hp_ker
      exact this
    have hq2_zero : q2 p.1.2.1 = 0 := by
      have := congrArg (fun z : ↥q1.range × ↥q2.range × ↥q3.range => z.2.1.1) hp_ker
      exact this
    have hq3_zero : q3 p.1.2.2 = 0 := by
      have := congrArg (fun z : ↥q1.range × ↥q2.range × ↥q3.range => z.2.2.1) hp_ker
      exact this
    have ha1_mem : p.1.1.1 ∈ T 0 ⊔ T 4 := (QuotientAddGroup.eq_zero_iff _).mp hq1_zero
    have ha2_mem : p.1.2.1.1 ∈ T 0 ⊔ T 5 := (QuotientAddGroup.eq_zero_iff _).mp hq2_zero
    have ha3_mem : p.1.2.2.1 ∈ T 0 ⊔ T 6 := (QuotientAddGroup.eq_zero_iff _).mp hq3_zero
    rcases AddSubgroup.mem_sup.mp ha1_mem with ⟨s1, hs1, b4, hb4, ha1_eq⟩
    rcases AddSubgroup.mem_sup.mp ha2_mem with ⟨s2, hs2, b5, hb5, ha2_eq⟩
    rcases AddSubgroup.mem_sup.mp ha3_mem with ⟨s3, hs3, b6, hb6, ha3_eq⟩
    set a1 := p.1.1.1
    set a2 := p.1.2.1.1
    set a3 := p.1.2.2.1
    set s := a1 + a2 + a3
    have hs0 : s ∈ T 0 := p.2
    have hk1 : s - s1 ∈ K1 := by
      refine ⟨(T 0).sub_mem hs0 hs1, ?_⟩
      have heq : s - s1 = a2 + a3 + b4 := by
        calc s - s1 = a1 + a2 + a3 - s1 := rfl
          _ = (s1 + b4) + a2 + a3 - s1 := by rw [← ha1_eq]
          _ = a2 + a3 + b4 := by abel
      rw [heq]
      refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_
      · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left p.1.2.1.2)
      · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right p.1.2.2.2)
      · exact AddSubgroup.mem_sup_right hb4
    have hk2 : s - s2 ∈ K2 := by
      refine ⟨(T 0).sub_mem hs0 hs2, ?_⟩
      have heq : s - s2 = a1 + a3 + b5 := by
        calc s - s2 = a1 + a2 + a3 - s2 := rfl
          _ = a1 + (s2 + b5) + a3 - s2 := by rw [← ha2_eq]
          _ = a1 + a3 + b5 := by abel
      rw [heq]
      refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_
      · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left p.1.1.2)
      · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right p.1.2.2.2)
      · exact AddSubgroup.mem_sup_right hb5
    have hk3 : s - s3 ∈ K3 := by
      refine ⟨(T 0).sub_mem hs0 hs3, ?_⟩
      have heq : s - s3 = a1 + a2 + b6 := by
        calc s - s3 = a1 + a2 + a3 - s3 := rfl
          _ = a1 + a2 + (s3 + b6) - s3 := by rw [← ha3_eq]
          _ = a1 + a2 + b6 := by abel
      rw [heq]
      refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_
      · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left p.1.1.2)
      · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right p.1.2.1.2)
      · exact AddSubgroup.mem_sup_right hb6
    have hk4 : b4 + b5 + b6 ∈ K4 := by
      refine ⟨?_, ?_⟩
      · have heq : b4 + b5 + b6 = s - s1 - s2 - s3 := by
          have : s = (s1 + b4) + (s2 + b5) + (s3 + b6) := by rw [ha1_eq, ha2_eq, ha3_eq]
          rw [this]; abel
        rw [heq]
        exact (T 0).sub_mem ((T 0).sub_mem ((T 0).sub_mem hs0 hs1) hs2) hs3
      · refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_
        · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left hb4)
        · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right hb5)
        · exact AddSubgroup.mem_sup_right hb6
    have h2s : (2 : ℕ) • s = (s - s1) + (s - s2) + (s - s3) - (b4 + b5 + b6) := by
      have : s = (s1 + b4) + (s2 + b5) + (s3 + b6) := by rw [ha1_eq, ha2_eq, ha3_eq]
      rw [two_nsmul]
      calc s + s = (s - s1) + (s - s2) + (s - s3) - (s - s1 - s2 - s3) := by abel
        _ = (s - s1) + (s - s2) + (s - s3) - (b4 + b5 + b6) := by
          congr 1; rw [this]; abel
    change (2 : ℕ) • s ∈ K
    rw [h2s]
    refine K.sub_mem (K.add_mem (K.add_mem ?_ ?_) ?_) ?_
    · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left hk1))
    · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right hk2))
    · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right hk3)
    · exact AddSubgroup.mem_sup_right hk4
  have hσ0_range_le_K : Nat.card ↥σ0.range ≤ Nat.card ↥K := by
    refine Nat.card_le_card_of_injective
      (fun x : ↥σ0.range => (⟨(2 : ℕ) • x.1.1, h2σ0_mem_K x⟩ : ↥K)) ?_
    intro x y hxy
    have hval : (2 : ℕ) • x.1.1 = (2 : ℕ) • y.1.1 := congrArg Subtype.val hxy
    have heq : x.1.1 = y.1.1 := two_smul_injective_of_odd hodd hval
    exact Subtype.ext (Subtype.ext heq)
  have hK_le : Nat.card ↥K ≤ Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3 * Nat.card ↥K4 := by
    calc Nat.card ↥K
        ≤ Nat.card ↥(K1 ⊔ K2 ⊔ K3) * Nat.card ↥K4 := nat_card_sup_le_mul _ _
      _ ≤ (Nat.card ↥(K1 ⊔ K2) * Nat.card ↥K3) * Nat.card ↥K4 :=
          Nat.mul_le_mul_right _ (nat_card_sup_le_mul _ _)
      _ ≤ (Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3) * Nat.card ↥K4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nat_card_sup_le_mul _ _))
  -- Step 4: Combine cardinality inequalities and cancel `|σ.ker| > 0`.
  have hD0_le : Nat.card ↥qD.ker ≤ Nat.card ↥K * Nat.card ↥σ.ker := by
    rw [nat_card_eq_range_mul_ker σ0]
    exact Nat.mul_le_mul hσ0_range_le_K hker0_le
  have hmain_nat : Nat.card ↥target ≤
      Nat.card ↥q1.range * Nat.card ↥q2.range * Nat.card ↥q3.range *
        (Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3 * Nat.card ↥K4) := by
    have h1 : Nat.card ↥target * Nat.card ↥σ.ker ≤
        (Nat.card ↥q1.range * Nat.card ↥q2.range * Nat.card ↥q3.range *
          (Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3 * Nat.card ↥K4)) * Nat.card ↥σ.ker := by
      calc Nat.card ↥target * Nat.card ↥σ.ker
          = Nat.card ↥D := hD_eq.symm
        _ ≤ (Nat.card ↥q1.range * Nat.card ↥q2.range * Nat.card ↥q3.range) * Nat.card ↥qD.ker := hD_le_D0
        _ ≤ (Nat.card ↥q1.range * Nat.card ↥q2.range * Nat.card ↥q3.range) *
            (Nat.card ↥K * Nat.card ↥σ.ker) := Nat.mul_le_mul_left _ hD0_le
        _ ≤ (Nat.card ↥q1.range * Nat.card ↥q2.range * Nat.card ↥q3.range) *
            ((Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3 * Nat.card ↥K4) * Nat.card ↥σ.ker) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK_le)
        _ = (Nat.card ↥q1.range * Nat.card ↥q2.range * Nat.card ↥q3.range *
            (Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3 * Nat.card ↥K4)) * Nat.card ↥σ.ker := by ring
    exact Nat.le_of_mul_le_mul_right h1 Nat.card_pos
  -- Multiply both sides by `|T0⊔T4| * |T0⊔T5| * |T0⊔T6|` to eliminate quotients.
  have hprod_nat :
      Nat.card ↥target * Nat.card ↥(T 0 ⊔ T 4) * Nat.card ↥(T 0 ⊔ T 5) * Nat.card ↥(T 0 ⊔ T 6) ≤
      Nat.card ↥(T 1 ⊔ (T 0 ⊔ T 4)) * Nat.card ↥(T 2 ⊔ (T 0 ⊔ T 5)) * Nat.card ↥(T 3 ⊔ (T 0 ⊔ T 6)) *
        (Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3 * Nat.card ↥K4) := by
    calc Nat.card ↥target * Nat.card ↥(T 0 ⊔ T 4) * Nat.card ↥(T 0 ⊔ T 5) * Nat.card ↥(T 0 ⊔ T 6)
        = Nat.card ↥target * (Nat.card ↥(T 0 ⊔ T 4) * Nat.card ↥(T 0 ⊔ T 5) * Nat.card ↥(T 0 ⊔ T 6)) := by ring
      _ ≤ (Nat.card ↥q1.range * Nat.card ↥q2.range * Nat.card ↥q3.range *
            (Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3 * Nat.card ↥K4)) *
          (Nat.card ↥(T 0 ⊔ T 4) * Nat.card ↥(T 0 ⊔ T 5) * Nat.card ↥(T 0 ⊔ T 6)) :=
          Nat.mul_le_mul_right _ hmain_nat
      _ = (Nat.card ↥q1.range * Nat.card ↥(T 0 ⊔ T 4)) *
          (Nat.card ↥q2.range * Nat.card ↥(T 0 ⊔ T 5)) *
          (Nat.card ↥q3.range * Nat.card ↥(T 0 ⊔ T 6)) *
          (Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3 * Nat.card ↥K4) := by ring
      _ = Nat.card ↥(T 1 ⊔ (T 0 ⊔ T 4)) * Nat.card ↥(T 2 ⊔ (T 0 ⊔ T 5)) *
          Nat.card ↥(T 3 ⊔ (T 0 ⊔ T 6)) *
          (Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3 * Nat.card ↥K4) := by
          rw [hq1_mul, hq2_mul, hq3_mul]
  -- Step 5: Take logarithms and identify each subsum.
  have hlog :
      subgroupRank target + subgroupRank (T 0 ⊔ T 4) + subgroupRank (T 0 ⊔ T 5) + subgroupRank (T 0 ⊔ T 6) ≤
      subgroupRank (T 1 ⊔ (T 0 ⊔ T 4)) + subgroupRank (T 2 ⊔ (T 0 ⊔ T 5)) + subgroupRank (T 3 ⊔ (T 0 ⊔ T 6)) +
        subgroupRank K1 + subgroupRank K2 + subgroupRank K3 + subgroupRank K4 := by
    have hcast :
        ((Nat.card ↥target : ℝ) * (Nat.card ↥(T 0 ⊔ T 4) : ℝ) *
          (Nat.card ↥(T 0 ⊔ T 5) : ℝ) * (Nat.card ↥(T 0 ⊔ T 6) : ℝ)) ≤
        ((Nat.card ↥(T 1 ⊔ (T 0 ⊔ T 4)) : ℝ) * (Nat.card ↥(T 2 ⊔ (T 0 ⊔ T 5)) : ℝ) *
          (Nat.card ↥(T 3 ⊔ (T 0 ⊔ T 6)) : ℝ) *
          ((Nat.card ↥K1 : ℝ) * (Nat.card ↥K2 : ℝ) * (Nat.card ↥K3 : ℝ) * (Nat.card ↥K4 : ℝ))) := by
      exact_mod_cast hprod_nat
    have hpos : ∀ A : AddSubgroup V, (0 : ℝ) < (Nat.card ↥A : ℝ) := nat_card_subgroup_cast_pos
    have hposL : (0 : ℝ) <
        (Nat.card ↥target : ℝ) * (Nat.card ↥(T 0 ⊔ T 4) : ℝ) *
          (Nat.card ↥(T 0 ⊔ T 5) : ℝ) * (Nat.card ↥(T 0 ⊔ T 6) : ℝ) :=
      mul_pos (mul_pos (mul_pos (hpos _) (hpos _)) (hpos _)) (hpos _)
    have hlog_raw := Real.log_le_log hposL hcast
    have hp : ∀ A : AddSubgroup V, (Nat.card ↥A : ℝ) ≠ 0 :=
      fun A => ne_of_gt (nat_card_subgroup_cast_pos A)
    unfold subgroupRank
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero (hp _) (hp _)) (hp _)) (hp _),
        Real.log_mul (mul_ne_zero (hp _) (hp _)) (hp _),
        Real.log_mul (hp _) (hp _),
        Real.log_mul (mul_ne_zero (mul_ne_zero (hp _) (hp _)) (hp _))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (hp _) (hp _)) (hp _)) (hp _)),
        Real.log_mul (mul_ne_zero (hp _) (hp _)) (hp _),
        Real.log_mul (hp _) (hp _),
        Real.log_mul (mul_ne_zero (mul_ne_zero (hp _) (hp _)) (hp _)) (hp _),
        Real.log_mul (mul_ne_zero (hp _) (hp _)) (hp _),
        Real.log_mul (hp _) (hp _)] at hlog_raw
    linarith
  -- Match `subsum` expressions cleanly.
  have e0 : subsum T {0} = T 0 := subsum_singleton T 0
  have e123 : subsum T {1, 2, 3} = T 1 ⊔ T 2 ⊔ T 3 := by
    simp [subsum, sup_assoc]
  have e234 : subsum T {2, 3, 4} = T 2 ⊔ T 3 ⊔ T 4 := by
    simp [subsum, sup_assoc]
  have e135 : subsum T {1, 3, 5} = T 1 ⊔ T 3 ⊔ T 5 := by
    simp [subsum, sup_assoc]
  have e126 : subsum T {1, 2, 6} = T 1 ⊔ T 2 ⊔ T 6 := by
    simp [subsum, sup_assoc]
  have e456 : subsum T {4, 5, 6} = T 4 ⊔ T 5 ⊔ T 6 := by
    simp [subsum, sup_assoc]
  have e04 : subsum T {0, 4} = T 0 ⊔ T 4 := by simp [subsum]
  have e05 : subsum T {0, 5} = T 0 ⊔ T 5 := by simp [subsum]
  have e06 : subsum T {0, 6} = T 0 ⊔ T 6 := by simp [subsum]
  have e104 : subsum T ({1} ∪ {0, 4}) = T 1 ⊔ (T 0 ⊔ T 4) := by
    rw [subsum_union, subsum_singleton, e04]
  have e205 : subsum T ({2} ∪ {0, 5}) = T 2 ⊔ (T 0 ⊔ T 5) := by
    rw [subsum_union, subsum_singleton, e05]
  have e306 : subsum T ({3} ∪ {0, 6}) = T 3 ⊔ (T 0 ⊔ T 6) := by
    rw [subsum_union, subsum_singleton, e06]
  dsimp only
  rw [subgroup_cmi_empty_eq_inf, subgroup_cmi_empty_eq_inf, subgroup_cmi_empty_eq_inf,
      subgroup_cmi_empty_eq_inf, subgroup_cmi_empty_eq_inf]
  simp only [Polymatroid.hCond, subgroupPolymatroid,
    e0, e123, e234, e135, e126, e456, e04, e05, e06, e104, e205, e306]
  change subgroupRank target ≤
    (subgroupRank (T 1 ⊔ (T 0 ⊔ T 4)) - subgroupRank (T 0 ⊔ T 4)) +
    (subgroupRank (T 2 ⊔ (T 0 ⊔ T 5)) - subgroupRank (T 0 ⊔ T 5)) +
    (subgroupRank (T 3 ⊔ (T 0 ⊔ T 6)) - subgroupRank (T 0 ⊔ T 6)) +
    subgroupRank K1 + subgroupRank K2 + subgroupRank K3 + subgroupRank K4
  linarith

/-- **M1 Supplementary Lemma 10.1 (`fano-odd`)**:
For any seven subgroups `T 0, ..., T 6` of a finite abelian group `V` of odd order,
the odd-order Fano port inequality holds (implying the `4/3` bound of M1 Proposition 1(i)). -/
theorem lemma10_1_fano_odd_qss (hodd : Odd (Fintype.card V)) (T : Fin 7 → AddSubgroup V) :
    let h := subgroupPolymatroid T
    h.cmi {0} {1, 2, 3} ∅ + h.cmi {0} {1, 4} ∅ + h.cmi {0} {2, 5} ∅ + h.cmi {0} {3, 6} ∅ -
      h.cmi {0} {4} ∅ - h.cmi {0} {5} ∅ - h.cmi {0} {6} ∅ -
      h.cmi {0} {2, 3, 4} ∅ - h.cmi {0} {1, 3, 5} ∅ -
      h.cmi {0} {1, 2, 6} ∅ - h.cmi {0} {4, 5, 6} ∅ ≤
    h.val {1} + h.val {2} + h.val {3} := by
  dsimp only
  set h := subgroupPolymatroid T
  have hstrong := lemma10_1_fano_odd_strong hodd T
  have hI14 : 0 ≤ h.cmi {1} {4} ∅ := h.cmi_nonneg {1} {4} ∅
  have hI25 : 0 ≤ h.cmi {2} {5} ∅ := h.cmi_nonneg {2} {5} ∅
  have hI36 : 0 ≤ h.cmi {3} {6} ∅ := h.cmi_nonneg {3} {6} ∅
  have u14 : ({1} : Finset (Fin 7)) ∪ {0, 4} = {0} ∪ {1, 4} := by decide
  have u25 : ({2} : Finset (Fin 7)) ∪ {0, 5} = {0} ∪ {2, 5} := by decide
  have u36 : ({3} : Finset (Fin 7)) ∪ {0, 6} = {0} ∪ {3, 6} := by decide
  have u04 : ({0} : Finset (Fin 7)) ∪ {4} = {0, 4} := by decide
  have u05 : ({0} : Finset (Fin 7)) ∪ {5} = {0, 5} := by decide
  have u06 : ({0} : Finset (Fin 7)) ∪ {6} = {0, 6} := by decide
  have u14' : ({1} : Finset (Fin 7)) ∪ {4} = {1, 4} := by decide
  have u25' : ({2} : Finset (Fin 7)) ∪ {5} = {2, 5} := by decide
  have u36' : ({3} : Finset (Fin 7)) ∪ {6} = {3, 6} := by decide
  have hId1 : h.hCond {1} {0, 4} = h.val {1} - h.cmi {0} {1, 4} ∅ + h.cmi {0} {4} ∅ - h.cmi {1} {4} ∅ := by
    simp only [Polymatroid.hCond, Polymatroid.cmi, Finset.union_empty, h.empty_zero, u14, u04, u14']
    ring
  have hId2 : h.hCond {2} {0, 5} = h.val {2} - h.cmi {0} {2, 5} ∅ + h.cmi {0} {5} ∅ - h.cmi {2} {5} ∅ := by
    simp only [Polymatroid.hCond, Polymatroid.cmi, Finset.union_empty, h.empty_zero, u25, u05, u25']
    ring
  have hId3 : h.hCond {3} {0, 6} = h.val {3} - h.cmi {0} {3, 6} ∅ + h.cmi {0} {6} ∅ - h.cmi {3} {6} ∅ := by
    simp only [Polymatroid.hCond, Polymatroid.cmi, Finset.union_empty, h.empty_zero, u36, u06, u36']
    ring
  dsimp only at hstrong
  linarith

end Lemma10_1

/-! ## M1 Supplementary Lemma 10.4 (`lem:K-two`, Abelian Phase Spaces for `AG(3,2)` & `R_8`) -/

section Lemma10_4

/-- Projection of `V_R × (Fin 7 → V)` onto `V_R` and the player coordinates in `T`. -/
def prRT {V_R V : Type*} [AddCommGroup V_R] [AddCommGroup V] (T : Finset (Fin 7)) :
    V_R × (Fin 7 → V) →+ V_R × (↥T → V) where
  toFun p := (p.1, fun i => p.2 i.1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Projection of `Fin 7 → V` onto the coordinates in `T`. -/
def projPlayers {V : Type*} [AddCommGroup V] (T : Finset (Fin 7)) :
    (Fin 7 → V) →+ (↥T → V) where
  toFun f := fun i => f i.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Projection of `Fin 7 → V` onto a triple `(i, j, k)` of players. -/
def coord3 {V : Type*} [AddCommGroup V] (i j k : Fin 7) :
    (Fin 7 → V) →+ V × V × V where
  toFun f := (f i, f j, f k)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Core hypotheses shared by `AG(3,2)` and `R_8` on the 17 projection subsets used in
M1 Supplementary Lemma 10.4 (players indexed `0=A, 1=B, 2=C, 3=W, 4=X, 5=Y, 6=Z`):
- `R ∪ {A,B,C,W,X,Y,Z}` and `R ∪ {A,B,C}` have rank `4`;
- the three planes `RABW`, `RACX`, `RBCY` have rank `3`;
- the nine non-planes `R ∪ ({A,B,C}\I) ∪ {P}` (`P ∈ {W,X,Y,Z}`) have rank `4`;
- the three planes `RAYZ`, `RBXZ`, `RCWZ` have rank `3`. -/
structure AbelianPhaseSpaceCommon (V_R V : Type*) [AddCommGroup V_R] [AddCommGroup V]
    (L : AddSubgroup (V_R × (Fin 7 → V))) : Prop where
  card_univ : Nat.card ↥(L.map (prRT Finset.univ)) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_ABC : Nat.card ↥(L.map (prRT {0, 1, 2})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_ABW : Nat.card ↥(L.map (prRT {0, 1, 3})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 2
  card_ACX : Nat.card ↥(L.map (prRT {0, 2, 4})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 2
  card_BCY : Nat.card ↥(L.map (prRT {1, 2, 5})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 2
  card_BCW : Nat.card ↥(L.map (prRT {1, 2, 3})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_ACW : Nat.card ↥(L.map (prRT {0, 2, 3})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_BCX : Nat.card ↥(L.map (prRT {1, 2, 4})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_ABX : Nat.card ↥(L.map (prRT {0, 1, 4})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_ACY : Nat.card ↥(L.map (prRT {0, 2, 5})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_ABY : Nat.card ↥(L.map (prRT {0, 1, 5})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_BCZ : Nat.card ↥(L.map (prRT {1, 2, 6})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_ACZ : Nat.card ↥(L.map (prRT {0, 2, 6})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_ABZ : Nat.card ↥(L.map (prRT {0, 1, 6})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3
  card_AYZ : Nat.card ↥(L.map (prRT {0, 5, 6})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 2
  card_BXZ : Nat.card ↥(L.map (prRT {1, 4, 6})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 2
  card_CWZ : Nat.card ↥(L.map (prRT {2, 3, 6})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 2

private lemma card_L2_proj {V_R V : Type*} [AddCommGroup V_R] [AddCommGroup V]
    [Fintype V_R] [Fintype V] (L : AddSubgroup (V_R × (Fin 7 → V)))
    (T : Finset (Fin 7)) (k : ℕ)
    (hT : Nat.card ↥(L.map (prRT T)) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ k) :
    Nat.card ↥((L.comap (AddMonoidHom.inr V_R (Fin 7 → V))).map (projPlayers T)) =
      (Nat.card V) ^ k := by
  classical
  let L2 : AddSubgroup (Fin 7 → V) := L.comap (AddMonoidHom.inr V_R (Fin 7 → V))
  let res : ↥(L.map (prRT T)) →+ ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) :=
    { toFun := fun p =>
        ⟨p.1.1, by
          rcases p.2 with ⟨⟨r, f⟩, hrf, heq⟩
          have hr : r = p.1.1 := congrArg Prod.fst heq
          exact ⟨(r, f), hrf, hr⟩⟩
      map_zero' := by ext; rfl
      map_add' := fun _ _ => by ext; rfl }
  have hsurj : Function.Surjective res := by
    rintro ⟨r0, ⟨⟨r', f⟩, hrf, hr'⟩⟩
    dsimp at hr'
    subst hr'
    exact ⟨⟨(r', fun i => f i.1), ⟨(r', f), hrf, rfl⟩⟩, rfl⟩
  have hrange : Nat.card ↥res.range = Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) := by
    rw [AddMonoidHom.range_eq_top.mpr hsurj]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  have eKer : ↥res.ker ≃ ↥(L2.map (projPlayers T)) :=
    { toFun := fun x =>
        ⟨x.1.1.2, by
          have hx0 : x.1.1.1 = 0 := congrArg Subtype.val x.2
          rcases x.1.2 with ⟨⟨r, f⟩, hrf, heq⟩
          have hr : r = 0 := by
            have := congrArg Prod.fst heq
            dsimp [prRT] at this
            rw [this, hx0]
          subst hr
          refine ⟨f, hrf, ?_⟩
          exact congrArg Prod.snd heq⟩
      invFun := fun y =>
        ⟨⟨(0, y.1), by
          rcases y.2 with ⟨f, hf, hfy⟩
          refine ⟨(0, f), hf, ?_⟩
          exact Prod.ext rfl hfy⟩, by ext; rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · exact (congrArg Subtype.val x.2).symm
        · rfl
      right_inv := fun y => by ext; rfl }
  have hcard := nat_card_eq_range_mul_ker res
  rw [hrange, Nat.card_congr eKer, hT] at hcard
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hcard.symm

private lemma card_L2_coord3 {V : Type*} [AddCommGroup V] [Fintype V]
    (L2 : AddSubgroup (Fin 7 → V)) (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Nat.card ↥(L2.map (coord3 i j k)) = Nat.card ↥(L2.map (projPlayers {i, j, k})) := by
  classical
  have hi : i ∈ ({i, j, k} : Finset (Fin 7)) := by simp
  have hj : j ∈ ({i, j, k} : Finset (Fin 7)) := by simp
  have hk : k ∈ ({i, j, k} : Finset (Fin 7)) := by simp
  let e : ↥(L2.map (projPlayers {i, j, k})) ≃ ↥(L2.map (coord3 i j k)) :=
    { toFun := fun p =>
        ⟨(p.1 ⟨i, hi⟩, p.1 ⟨j, hj⟩, p.1 ⟨k, hk⟩), by
          rcases p.2 with ⟨f, hf, hfp⟩
          refine ⟨f, hf, ?_⟩
          rw [← hfp]; rfl⟩
      invFun := fun q =>
        ⟨fun x =>
          if x.1 = i then q.1.1 else if x.1 = j then q.1.2.1 else q.1.2.2, by
          rcases q.2 with ⟨f, hf, hfq⟩
          refine ⟨f, hf, ?_⟩
          rw [← hfq]
          funext x
          have hx := x.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx
          · simp [projPlayers, coord3, hx]
          · simp [projPlayers, coord3, hx, hij.symm]
          · simp [projPlayers, coord3, hx, hik.symm, hjk.symm]⟩
      left_inv := fun p => by
        rcases p with ⟨g, ⟨f, hf, rfl⟩⟩
        apply Subtype.ext
        funext x
        have hx := x.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx | hx
        · simp [projPlayers, hx]
        · simp [projPlayers, hx, hij.symm]
        · simp [projPlayers, hx, hik.symm, hjk.symm]
      right_inv := fun q => by
        rcases q with ⟨⟨a, b, c⟩, hq⟩
        apply Subtype.ext
        simp [hij.symm, hik.symm, hjk.symm] }
  exact (Nat.card_congr e).symm

/-- Core identity of M1 Supplementary Lemma 10.4: under `AbelianPhaseSpaceCommon`,
the projection of `L'' = {f : (0, f) ∈ L}` onto `(W, X, Y)` has cardinality `|V|^3 / |V[2]|`,
i.e. `|pr_{WXY}(L'')| * |{x : V // 2 • x = 0}| = |V|^3`. -/
theorem lemma10_4_core_WXY_card {V_R V : Type*} [AddCommGroup V_R] [AddCommGroup V]
    [Fintype V_R] [Fintype V] (L : AddSubgroup (V_R × (Fin 7 → V)))
    (hc : AbelianPhaseSpaceCommon V_R V L) :
    Nat.card ↥((L.comap (AddMonoidHom.inr V_R (Fin 7 → V))).map (projPlayers {3, 4, 5})) *
      Nat.card {x : V // (2 : ℕ) • x = 0} = (Nat.card V) ^ 3 := by
  classical
  let L2 : AddSubgroup (Fin 7 → V) := L.comap (AddMonoidHom.inr V_R (Fin 7 → V))
  have hL2_card : Nat.card ↥L2 = (Nat.card V) ^ 3 := by
    have h1 := card_L2_proj L Finset.univ 3 hc.card_univ
    have eU : ↥L2 ≃ ↥(L2.map (projPlayers Finset.univ)) :=
      { toFun := fun f => ⟨fun i => f.1 i.1, ⟨f.1, f.2, rfl⟩⟩
        invFun := fun g =>
          ⟨fun i => g.1 ⟨i, Finset.mem_univ i⟩, by
            rcases g.2 with ⟨f, hf, hfg⟩
            have heq : (fun i : Fin 7 => g.1 ⟨i, Finset.mem_univ i⟩) = f := by
              rw [← hfg]; rfl
            rw [heq]; exact hf⟩
        left_inv := fun f => by ext i; rfl
        right_inv := fun g => by ext i; rfl }
    rw [Nat.card_congr eU]
    exact h1
  have hcard3 : ∀ (i j k : Fin 7) (m : ℕ), i ≠ j → i ≠ k → j ≠ k →
      Nat.card ↥(L.map (prRT {i, j, k})) =
        Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ m →
      Nat.card ↥(L2.map (coord3 i j k)) = (Nat.card V) ^ m := by
    intro i j k m hij hik hjk hT
    rw [card_L2_coord3 L2 i j k hij hik hjk]
    exact card_L2_proj L {i, j, k} m hT
  -- Step (1): `pABC : L2 →+ V × V × V` is an isomorphism (`eABC : V × V × V ≃+ L2`).
  let pABC : ↥L2 →+ V × V × V := (coord3 0 1 2).comp L2.subtype
  have hpABC_range_card : Nat.card ↥pABC.range = (Nat.card V) ^ 3 := by
    have hr : pABC.range = L2.map (coord3 0 1 2) := by
      ext x; simp [pABC, AddMonoidHom.mem_range, AddSubgroup.mem_map]
    rw [hr]
    exact hcard3 0 1 2 3 (by decide) (by decide) (by decide) hc.card_ABC
  have hpABC_bij : Function.Bijective pABC := by
    have hker : Nat.card ↥pABC.ker = 1 := by
      have h1 := nat_card_eq_range_mul_ker pABC
      rw [hL2_card, hpABC_range_card] at h1
      have hpos : 0 < (Nat.card V) ^ 3 := pow_pos Nat.card_pos 3
      exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
    have hinj : Function.Injective pABC := by
      intro x y hxy
      have hsub : x - y ∈ pABC.ker := by
        change pABC (x - y) = 0
        rw [map_sub, hxy, sub_self]
      have h1eq : (⟨x - y, hsub⟩ : ↥pABC.ker) = 0 := by
        have hsubsing := Nat.card_eq_one_iff_exists.mp hker
        rcases hsubsing with ⟨a, ha⟩
        have h0 := ha 0
        have hx := ha ⟨x - y, hsub⟩
        exact hx.trans h0.symm
      exact sub_eq_zero.mp (congrArg Subtype.val h1eq)
    have hcard_eq : Nat.card ↥L2 = Nat.card (V × V × V) := by
      rw [hL2_card, Nat.card_prod, Nat.card_prod]; ring
    exact bijective_of_injective_of_card_eq hinj hcard_eq
  let eABC : V × V × V ≃+ ↥L2 := (AddEquiv.ofBijective pABC hpABC_bij).symm
  have heABC_0 : ∀ u v w : V, (eABC (u, v, w)).1 0 = u := fun u v w =>
    congrArg Prod.fst ((AddEquiv.ofBijective pABC hpABC_bij).apply_symm_apply (u, v, w))
  have heABC_1 : ∀ u v w : V, (eABC (u, v, w)).1 1 = v := fun u v w =>
    congrArg (fun p => p.2.1) ((AddEquiv.ofBijective pABC hpABC_bij).apply_symm_apply (u, v, w))
  have heABC_2 : ∀ u v w : V, (eABC (u, v, w)).1 2 = w := fun u v w =>
    congrArg (fun p => p.2.2) ((AddEquiv.ofBijective pABC hpABC_bij).apply_symm_apply (u, v, w))
  -- Define endomorphisms `ΦA P`, `ΦB P`, `ΦC P : V →+ V`.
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
  have heABC_coord : ∀ (P : Fin 7) (u v w : V),
      (eABC (u, v, w)).1 P = ΦA P u + ΦB P v + ΦC P w := by
    intro P u v w
    have hsplit : (u, v, w) = (u, 0, 0) + (0, v, 0) + (0, 0, w) := by simp
    rw [hsplit, map_add, map_add]; rfl
  -- Helper: if `|L2.map (coord3 i j k)| = |V|^2` and `(i, j)` covers `V × V`, then `k` is uniquely determined by `(i, j)`.
  have hfunc_of_rank3 : ∀ (i j k : Fin 7),
      Nat.card ↥(L2.map (coord3 i j k)) = (Nat.card V) ^ 2 →
      (∀ a b : V, ∃ f ∈ L2, f i = a ∧ f j = b) →
      ∀ f ∈ L2, f i = 0 → f j = 0 → f k = 0 := by
    intro i j k hcard hcov f hf hfi hfj
    let proj12 : ↥(L2.map (coord3 i j k)) →+ V × V :=
      { toFun := fun p => (p.1.1, p.1.2.1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hsurj12 : Function.Surjective proj12 := by
      rintro ⟨a, b⟩
      rcases hcov a b with ⟨g, hg, hgi, hgj⟩
      exact ⟨⟨(g i, g j, g k), ⟨g, hg, rfl⟩⟩, Prod.ext hgi hgj⟩
    have hcard_eq : Nat.card ↥(L2.map (coord3 i j k)) = Nat.card (V × V) := by
      rw [hcard, Nat.card_prod]; ring
    have hinj12 : Function.Injective proj12 :=
      (bijective_of_surjective_of_card_eq hsurj12 hcard_eq).1
    have heq := hinj12 (a₁ := ⟨(f i, f j, f k), ⟨f, hf, rfl⟩⟩) (a₂ := 0) (by
      change (f i, f j) = (0, 0); exact Prod.ext hfi hfj)
    exact congrArg (fun p => p.1.2.2) heq
  -- Step (2): Zero blocks `ΦC 3 = 0`, `ΦB 4 = 0`, `ΦA 5 = 0`.
  have hΦC3 : ∀ w : V, ΦC 3 w = 0 := fun w =>
    hfunc_of_rank3 0 1 3
      (hcard3 0 1 3 2 (by decide) (by decide) (by decide) hc.card_ABW)
      (fun a b => ⟨(eABC (a, b, 0)).1, (eABC (a, b, 0)).2, heABC_0 a b 0, heABC_1 a b 0⟩)
      (eABC (0, 0, w)).1 (eABC (0, 0, w)).2 (heABC_0 0 0 w) (heABC_1 0 0 w)
  have hΦB4 : ∀ v : V, ΦB 4 v = 0 := fun v =>
    hfunc_of_rank3 0 2 4
      (hcard3 0 2 4 2 (by decide) (by decide) (by decide) hc.card_ACX)
      (fun a c => ⟨(eABC (a, 0, c)).1, (eABC (a, 0, c)).2, heABC_0 a 0 c, heABC_2 a 0 c⟩)
      (eABC (0, v, 0)).1 (eABC (0, v, 0)).2 (heABC_0 0 v 0) (heABC_2 0 v 0)
  have hΦA5 : ∀ u : V, ΦA 5 u = 0 := fun u =>
    hfunc_of_rank3 1 2 5
      (hcard3 1 2 5 2 (by decide) (by decide) (by decide) hc.card_BCY)
      (fun b c => ⟨(eABC (0, b, c)).1, (eABC (0, b, c)).2, heABC_1 0 b c, heABC_2 0 b c⟩)
      (eABC (u, 0, 0)).1 (eABC (u, 0, 0)).2 (heABC_1 u 0 0) (heABC_2 u 0 0)
  -- Helper: if `|L2.map (coord3 i j k)| = |V|^3`, then `coord3 i j k` is injective on `L2`.
  have hinj_of_rank4 : ∀ (i j k : Fin 7),
      Nat.card ↥(L2.map (coord3 i j k)) = (Nat.card V) ^ 3 →
      ∀ f ∈ L2, f i = 0 → f j = 0 → f k = 0 → f = 0 := by
    intro i j k hcard f hf hfi hfj hfk
    let p : ↥L2 →+ V × V × V := (coord3 i j k).comp L2.subtype
    have hr : p.range = L2.map (coord3 i j k) := by
      ext x; simp [p, AddMonoidHom.mem_range, AddSubgroup.mem_map]
    have hker : Nat.card ↥p.ker = 1 := by
      have h1 := nat_card_eq_range_mul_ker p
      rw [hL2_card, hr, hcard] at h1
      exact Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos 3) (by linarith)
    have hmem : (⟨f, hf⟩ : ↥L2) ∈ p.ker := by
      change (f i, f j, f k) = (0, 0, 0)
      exact Prod.ext hfi (Prod.ext hfj hfk)
    rcases Nat.card_eq_one_iff_exists.mp hker with ⟨a, ha⟩
    have heq : (⟨⟨f, hf⟩, hmem⟩ : ↥p.ker) = 0 := (ha _).trans (ha 0).symm
    exact congrArg (fun x => x.1.1) heq
  -- Step (3): All nine remaining blocks are bijective (`AddEquiv`).
  let mkAuto : ∀ (φ : V →+ V), (∀ x, φ x = 0 → x = 0) → V ≃+ V := fun φ hφ =>
    AddEquiv.ofBijective φ (Finite.injective_iff_bijective.mp fun x y hxy =>
      sub_eq_zero.mp (hφ (x - y) (by rw [map_sub, hxy, sub_self])))
  let eA3 : V ≃+ V := mkAuto (ΦA 3) fun u hu => by
    have hf := hinj_of_rank4 1 2 3 (hcard3 1 2 3 3 (by decide) (by decide) (by decide) hc.card_BCW)
      (eABC (u, 0, 0)).1 (eABC (u, 0, 0)).2 (heABC_1 u 0 0) (heABC_2 u 0 0) hu
    have := congrFun hf 0; rw [heABC_0] at this; exact this
  let eB3 : V ≃+ V := mkAuto (ΦB 3) fun v hv => by
    have hf := hinj_of_rank4 0 2 3 (hcard3 0 2 3 3 (by decide) (by decide) (by decide) hc.card_ACW)
      (eABC (0, v, 0)).1 (eABC (0, v, 0)).2 (heABC_0 0 v 0) (heABC_2 0 v 0) hv
    have := congrFun hf 1; rw [heABC_1] at this; exact this
  let eA4 : V ≃+ V := mkAuto (ΦA 4) fun u hu => by
    have hf := hinj_of_rank4 1 2 4 (hcard3 1 2 4 3 (by decide) (by decide) (by decide) hc.card_BCX)
      (eABC (u, 0, 0)).1 (eABC (u, 0, 0)).2 (heABC_1 u 0 0) (heABC_2 u 0 0) hu
    have := congrFun hf 0; rw [heABC_0] at this; exact this
  let eC4 : V ≃+ V := mkAuto (ΦC 4) fun w hw => by
    have hf := hinj_of_rank4 0 1 4 (hcard3 0 1 4 3 (by decide) (by decide) (by decide) hc.card_ABX)
      (eABC (0, 0, w)).1 (eABC (0, 0, w)).2 (heABC_0 0 0 w) (heABC_1 0 0 w) hw
    have := congrFun hf 2; rw [heABC_2] at this; exact this
  let eB5 : V ≃+ V := mkAuto (ΦB 5) fun v hv => by
    have hf := hinj_of_rank4 0 2 5 (hcard3 0 2 5 3 (by decide) (by decide) (by decide) hc.card_ACY)
      (eABC (0, v, 0)).1 (eABC (0, v, 0)).2 (heABC_0 0 v 0) (heABC_2 0 v 0) hv
    have := congrFun hf 1; rw [heABC_1] at this; exact this
  let eC5 : V ≃+ V := mkAuto (ΦC 5) fun w hw => by
    have hf := hinj_of_rank4 0 1 5 (hcard3 0 1 5 3 (by decide) (by decide) (by decide) hc.card_ABY)
      (eABC (0, 0, w)).1 (eABC (0, 0, w)).2 (heABC_0 0 0 w) (heABC_1 0 0 w) hw
    have := congrFun hf 2; rw [heABC_2] at this; exact this
  let eA6 : V ≃+ V := mkAuto (ΦA 6) fun u hu => by
    have hf := hinj_of_rank4 1 2 6 (hcard3 1 2 6 3 (by decide) (by decide) (by decide) hc.card_BCZ)
      (eABC (u, 0, 0)).1 (eABC (u, 0, 0)).2 (heABC_1 u 0 0) (heABC_2 u 0 0) hu
    have := congrFun hf 0; rw [heABC_0] at this; exact this
  let eB6 : V ≃+ V := mkAuto (ΦB 6) fun v hv => by
    have hf := hinj_of_rank4 0 2 6 (hcard3 0 2 6 3 (by decide) (by decide) (by decide) hc.card_ACZ)
      (eABC (0, v, 0)).1 (eABC (0, v, 0)).2 (heABC_0 0 v 0) (heABC_2 0 v 0) hv
    have := congrFun hf 1; rw [heABC_1] at this; exact this
  let eC6 : V ≃+ V := mkAuto (ΦC 6) fun w hw => by
    have hf := hinj_of_rank4 0 1 6 (hcard3 0 1 6 3 (by decide) (by decide) (by decide) hc.card_ABZ)
      (eABC (0, 0, w)).1 (eABC (0, 0, w)).2 (heABC_0 0 0 w) (heABC_1 0 0 w) hw
    have := congrFun hf 2; rw [heABC_2] at this; exact this
  -- Step (4+5): The three planes `RCWZ`, `RBXZ`, `RAYZ` directly link `(W, X, Y)` to `Z`:
  have hAB : ∀ u v : V, eA3 u + eB3 v = 0 ↔ eA6 u + eB6 v = 0 := by
    have hCWZ := hfunc_of_rank3 2 3 6
      (hcard3 2 3 6 2 (by decide) (by decide) (by decide) hc.card_CWZ)
      (fun c w0 => by
        let u0 := eA3.symm w0
        refine ⟨(eABC (u0, 0, c)).1, (eABC (u0, 0, c)).2, heABC_2 u0 0 c, ?_⟩
        rw [heABC_coord 3 u0 0 c, map_zero, hΦC3 c, add_zero, add_zero]
        exact eA3.apply_symm_apply w0)
    have hfwd : ∀ u v : V, eA3 u + eB3 v = 0 → eA6 u + eB6 v = 0 := by
      intro u v huv
      have hz := hCWZ (eABC (u, v, 0)).1 (eABC (u, v, 0)).2 (heABC_2 u v 0) (by
        rw [heABC_coord 3 u v 0, hΦC3 0, add_zero]; exact huv)
      rw [heABC_coord 6 u v 0, map_zero, add_zero] at hz
      exact hz
    intro u v
    constructor
    · exact hfwd u v
    · intro h6
      let v' := eB3.symm (-(eA3 u))
      have h3' : eA3 u + eB3 v' = 0 := by simp [v']
      have h6' : eA6 u + eB6 v' = 0 := hfwd u v' h3'
      have hBv1 : eB6 v = -(eA6 u) := eq_neg_of_add_eq_zero_right h6
      have hBv2 : eB6 v' = -(eA6 u) := eq_neg_of_add_eq_zero_right h6'
      have hv_eq : v = v' := eB6.injective (hBv1.trans hBv2.symm)
      rw [hv_eq]; exact h3'
  have hAC : ∀ u w : V, eA4 u + eC4 w = 0 ↔ eA6 u + eC6 w = 0 := by
    have hBXZ := hfunc_of_rank3 1 4 6
      (hcard3 1 4 6 2 (by decide) (by decide) (by decide) hc.card_BXZ)
      (fun b x0 => by
        let u0 := eA4.symm x0
        refine ⟨(eABC (u0, b, 0)).1, (eABC (u0, b, 0)).2, heABC_1 u0 b 0, ?_⟩
        rw [heABC_coord 4 u0 b 0, hΦB4 b, map_zero, add_zero, add_zero]
        exact eA4.apply_symm_apply x0)
    have hfwd : ∀ u w : V, eA4 u + eC4 w = 0 → eA6 u + eC6 w = 0 := by
      intro u w huw
      have hz := hBXZ (eABC (u, 0, w)).1 (eABC (u, 0, w)).2 (heABC_1 u 0 w) (by
        rw [heABC_coord 4 u 0 w, hΦB4 0, add_zero]; exact huw)
      rw [heABC_coord 6 u 0 w, map_zero, add_zero] at hz
      exact hz
    intro u w
    constructor
    · exact hfwd u w
    · intro h6
      let w' := eC4.symm (-(eA4 u))
      have h4' : eA4 u + eC4 w' = 0 := by simp [w']
      have h6' : eA6 u + eC6 w' = 0 := hfwd u w' h4'
      have hCw1 : eC6 w = -(eA6 u) := eq_neg_of_add_eq_zero_right h6
      have hCw2 : eC6 w' = -(eA6 u) := eq_neg_of_add_eq_zero_right h6'
      have hw_eq : w = w' := eC6.injective (hCw1.trans hCw2.symm)
      rw [hw_eq]; exact h4'
  have hBC : ∀ v w : V, eB5 v + eC5 w = 0 ↔ eB6 v + eC6 w = 0 := by
    have hAYZ := hfunc_of_rank3 0 5 6
      (hcard3 0 5 6 2 (by decide) (by decide) (by decide) hc.card_AYZ)
      (fun a y0 => by
        let v0 := eB5.symm y0
        refine ⟨(eABC (a, v0, 0)).1, (eABC (a, v0, 0)).2, heABC_0 a v0 0, ?_⟩
        rw [heABC_coord 5 a v0 0, hΦA5 a, map_zero, zero_add, add_zero]
        exact eB5.apply_symm_apply y0)
    have hfwd : ∀ v w : V, eB5 v + eC5 w = 0 → eB6 v + eC6 w = 0 := by
      intro v w hvw
      have hz := hAYZ (eABC (0, v, w)).1 (eABC (0, v, w)).2 (heABC_0 0 v w) (by
        rw [heABC_coord 5 0 v w, hΦA5 0, zero_add]; exact hvw)
      rw [heABC_coord 6 0 v w, map_zero, zero_add] at hz
      exact hz
    intro v w
    constructor
    · exact hfwd v w
    · intro h6
      let w' := eC5.symm (-(eB5 v))
      have h5' : eB5 v + eC5 w' = 0 := by simp [w']
      have h6' : eB6 v + eC6 w' = 0 := hfwd v w' h5'
      have hCw1 : eC6 w = -(eB6 v) := eq_neg_of_add_eq_zero_right h6
      have hCw2 : eC6 w' = -(eB6 v) := eq_neg_of_add_eq_zero_right h6'
      have hw_eq : w = w' := eC6.injective (hCw1.trans hCw2.symm)
      rw [hw_eq]; exact h5'
  -- Step (6): Compute `ker (coord3 3 4 5 : L2 →+ V × V × V) ≃ {x : V // 2 • x = 0}`.
  let pWXY : ↥L2 →+ V × V × V := (coord3 3 4 5).comp L2.subtype
  have hpWXY_range : Nat.card ↥pWXY.range = Nat.card ↥(L2.map (projPlayers {3, 4, 5})) := by
    have hr : pWXY.range = L2.map (coord3 3 4 5) := by
      ext x; simp [pWXY, AddMonoidHom.mem_range, AddSubgroup.mem_map]
    rw [hr, card_L2_coord3 L2 3 4 5 (by decide) (by decide) (by decide)]
  have eKerWXY : ↥pWXY.ker ≃ {x : V // (2 : ℕ) • x = 0} :=
    { toFun := fun p =>
        let uvw := eABC.symm p.1
        ⟨eA6 uvw.1, by
          have hp_eq : p.1 = eABC uvw := (eABC.apply_symm_apply p.1).symm
          have h3 : p.1.1 3 = 0 := congrArg Prod.fst p.2
          have h4 : p.1.1 4 = 0 := congrArg (fun q => q.2.1) p.2
          have h5 : p.1.1 5 = 0 := congrArg (fun q => q.2.2) p.2
          rw [hp_eq, heABC_coord 3, hΦC3, add_zero] at h3
          rw [hp_eq, heABC_coord 4, hΦB4, add_zero] at h4
          rw [hp_eq, heABC_coord 5, hΦA5, zero_add] at h5
          have h6AB : eA6 uvw.1 + eB6 uvw.2.1 = 0 := (hAB _ _).mp h3
          have h6AC : eA6 uvw.1 + eC6 uvw.2.2 = 0 := (hAC _ _).mp h4
          have h6BC : eB6 uvw.2.1 + eC6 uvw.2.2 = 0 := (hBC _ _).mp h5
          have hB : eB6 uvw.2.1 = -(eA6 uvw.1) := eq_neg_of_add_eq_zero_right h6AB
          have hC : eC6 uvw.2.2 = -(eA6 uvw.1) := eq_neg_of_add_eq_zero_right h6AC
          rw [hB, hC] at h6BC
          rw [two_nsmul]
          exact neg_eq_zero.mp (by rw [neg_add]; exact h6BC)⟩
      invFun := fun x =>
        let u := eA6.symm x.1
        let v := eB6.symm (-x.1)
        let w := eC6.symm (-x.1)
        ⟨eABC (u, v, w), by
          have h6AB : eA6 u + eB6 v = 0 := by simp [u, v]
          have h6AC : eA6 u + eC6 w = 0 := by simp [u, w]
          have h6BC : eB6 v + eC6 w = 0 := by
            simp only [v, w, AddEquiv.apply_symm_apply]
            have h2 : x.1 + x.1 = 0 := by rw [← two_nsmul]; exact x.2
            rw [← neg_add, h2, neg_zero]
          have h3 : eA3 u + eB3 v = 0 := (hAB u v).mpr h6AB
          have h4 : eA4 u + eC4 w = 0 := (hAC u w).mpr h6AC
          have h5 : eB5 v + eC5 w = 0 := (hBC v w).mpr h6BC
          change ((eABC (u, v, w)).1 3, (eABC (u, v, w)).1 4, (eABC (u, v, w)).1 5) = (0, 0, 0)
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rw [heABC_coord 3, hΦC3, add_zero]; exact h3
          · rw [heABC_coord 4, hΦB4, add_zero]; exact h4
          · rw [heABC_coord 5, hΦA5, zero_add]; exact h5⟩
      left_inv := fun p => by
        apply Subtype.ext
        set uvw := eABC.symm p.1
        have hp_eq : p.1 = eABC uvw := (eABC.apply_symm_apply p.1).symm
        have h3 : p.1.1 3 = 0 := congrArg Prod.fst p.2
        have h4 : p.1.1 4 = 0 := congrArg (fun q => q.2.1) p.2
        rw [hp_eq, heABC_coord 3, hΦC3, add_zero] at h3
        rw [hp_eq, heABC_coord 4, hΦB4, add_zero] at h4
        have h6AB : eA6 uvw.1 + eB6 uvw.2.1 = 0 := (hAB _ _).mp h3
        have h6AC : eA6 uvw.1 + eC6 uvw.2.2 = 0 := (hAC _ _).mp h4
        have hB : -(eA6 uvw.1) = eB6 uvw.2.1 := (eq_neg_of_add_eq_zero_right h6AB).symm
        have hC : -(eA6 uvw.1) = eC6 uvw.2.2 := (eq_neg_of_add_eq_zero_right h6AC).symm
        change eABC (eA6.symm (eA6 uvw.1), eB6.symm (-(eA6 uvw.1)), eC6.symm (-(eA6 uvw.1))) = p.1
        have h1 : eA6.symm (eA6 uvw.1) = uvw.1 := eA6.symm_apply_apply uvw.1
        have h2 : eB6.symm (-(eA6 uvw.1)) = uvw.2.1 := by rw [hB, eB6.symm_apply_apply]
        have h3' : eC6.symm (-(eA6 uvw.1)) = uvw.2.2 := by rw [hC, eC6.symm_apply_apply]
        rw [h1, h2, h3']
        exact hp_eq.symm
      right_inv := fun x => by
        apply Subtype.ext
        change eA6 (eABC.symm (eABC (eA6.symm x.1, eB6.symm (-x.1), eC6.symm (-x.1)))).1 = x.1
        rw [eABC.symm_apply_apply]
        exact eA6.apply_symm_apply x.1 }
  have hfinal := nat_card_eq_range_mul_ker pWXY
  rw [hL2_card, hpWXY_range, Nat.card_congr eKerWXY] at hfinal
  exact hfinal.symm

/-- **M1 Supplementary Lemma 10.4 (`AG(3,2)` branch)**:
If the projection orders of `L ≤ V_R × (Fin 7 → V)` match `AG(3,2)` (where `RWXY` has rank `3`),
then `2 • x = 0` for every `x ∈ V`. -/
theorem lemma10_4_ag32_two_torsion {V_R V : Type*} [AddCommGroup V_R] [AddCommGroup V]
    [Fintype V_R] [Fintype V] (L : AddSubgroup (V_R × (Fin 7 → V)))
    (hc : AbelianPhaseSpaceCommon V_R V L)
    (hWXY : Nat.card ↥(L.map (prRT {3, 4, 5})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 2) :
    ∀ x : V, (2 : ℕ) • x = 0 := by
  have hcore := lemma10_4_core_WXY_card L hc
  have hWXY2 := card_L2_proj L {3, 4, 5} 2 hWXY
  rw [hWXY2] at hcore
  have hpos : 0 < (Nat.card V) ^ 2 := pow_pos Nat.card_pos 2
  have hcard_eq : Nat.card {x : V // (2 : ℕ) • x = 0} = Nat.card V := by
    have hpow : (Nat.card V) ^ 3 = (Nat.card V) ^ 2 * Nat.card V := by ring
    rw [hpow] at hcore
    exact Nat.eq_of_mul_eq_mul_left hpos hcore
  have hsurj : Function.Surjective (Subtype.val : {x : V // (2 : ℕ) • x = 0} → V) :=
    (bijective_of_injective_of_card_eq Subtype.val_injective hcard_eq).2
  intro x
  rcases hsurj x with ⟨⟨y, hy⟩, rfl⟩
  exact hy

/-- **M1 Supplementary Lemma 10.4 (`R_8` branch)**:
If the projection orders of `L ≤ V_R × (Fin 7 → V)` match `R_8` (where `RWXY` has rank `4`),
then `V` has trivial 2-torsion and `|V|` is odd. -/
theorem lemma10_4_r8_odd_card {V_R V : Type*} [AddCommGroup V_R] [AddCommGroup V]
    [Fintype V_R] [Fintype V] (L : AddSubgroup (V_R × (Fin 7 → V)))
    (hc : AbelianPhaseSpaceCommon V_R V L)
    (hWXY : Nat.card ↥(L.map (prRT {3, 4, 5})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3) :
    (∀ x : V, (2 : ℕ) • x = 0 → x = 0) ∧ Odd (Fintype.card V) := by
  have hcore := lemma10_4_core_WXY_card L hc
  have hWXY3 := card_L2_proj L {3, 4, 5} 3 hWXY
  rw [hWXY3] at hcore
  have hpos : 0 < (Nat.card V) ^ 3 := pow_pos Nat.card_pos 3
  have hcard1 : Nat.card {x : V // (2 : ℕ) • x = 0} = 1 :=
    Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  have htriv : ∀ x : V, (2 : ℕ) • x = 0 → x = 0 := by
    intro x hx
    rcases Nat.card_eq_one_iff_exists.mp hcard1 with ⟨a, ha⟩
    have h0 : (⟨0, smul_zero 2⟩ : {x : V // (2 : ℕ) • x = 0}) = a := ha _
    have hx' : (⟨x, hx⟩ : {x : V // (2 : ℕ) • x = 0}) = a := ha _
    exact congrArg Subtype.val (hx'.trans h0.symm)
  exact ⟨htriv, odd_card_of_two_torsion_trivial htriv⟩

end Lemma10_4

end M1Lean
