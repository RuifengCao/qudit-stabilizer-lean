module

public import M1Lean.GeneralLemma1
public import M1Lean.SymplecticF12
public import M1Lean.TransferF9
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Powers of Two Chain and Seven-Point Reverse Separation (M1 Theorems 3 & 6)

Formalizes M1 Supplementary Note 6 (`appF2_reverse.tex`, Secs. 6.4 & 6.5) and Main Text
Theorems 3 (`thm:reverse`) and 6 (`thm:twopowers`):
1. `SympAbelianGroup N`: finite abelian groups of exponent dividing `N` with a nondegenerate
   alternating `ZMod N`-valued symplectic form, facts `(H1)`–`(H3)`, and isotropic quotient
   compression `V' = I^⊥ ⧸ I`.
2. `compressZdStab7`: compresses any `ZdStabState N 7` to single-party normal form `L_P = 0`
   preserving all 7-system entropies.
3. `thm6_f_a_valid`: for every `a ≥ 1` and every `st : ZdStabState (2 ^ a) 7`,
   `0 ≤ evalSparse7 form_f12 st.entropy + (1 - 1 / a) * uZ7 st.entropy`.
4. `sevenPointCSSState d hd`: explicit 7-qudit CSS state of the `3 × 7` simplex/color code over
   `ZMod d` (`d ≥ 2`), with exact entropy formula for all `128` subsets of `Fin 7` and exact
   evaluation `evalSparse7 form_f12 S^(d) = -Real.log (d / gcd(d, 2))` and `uZ7 S^(d) = Real.log d`.
5. `thm3_seven_point_reverse` (`Stab_n(Z_d) ⊄ Stab_n(Z_2)` for all `d ≥ 3, n ≥ 6`) and
   `thm6_twopower_chain` (`Stab_n(Z_d) ⊆ Stab_n(Z_{2^a}) ↔ d ∣ 2^a` for all `a ≥ 1, d ≥ 2, n ≥ 6`).
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

/-! ## 1. Symplectic Abelian Groups: Facts (H1)–(H3) and Isotropic Compression -/

section SympAbelian

/-- A finite symplectic abelian group of exponent dividing `N`: an alternating biadditive form
`ω : V × V → ZMod N` whose induced map `V →+ (V →+ ZMod N)` is injective (hence bijective). -/
structure SympAbelianGroup (N : ℕ) [NeZero N] where
  V : Type
  [addCommGroup : AddCommGroup V]
  [fintype : Fintype V]
  hExp : ∀ v : V, N • v = 0
  ω : V → V → ZMod N
  ω_add_left : ∀ u1 u2 v, ω (u1 + u2) v = ω u1 v + ω u2 v
  ω_add_right : ∀ u v1 v2, ω u (v1 + v2) = ω u v1 + ω u v2
  ω_self : ∀ v, ω v v = 0
  dual_inj : Function.Injective (fun v : V =>
    ({ toFun := fun u => ω u v
       map_zero' := by
         have h := ω_add_left 0 0 v
         rw [zero_add] at h
         exact add_right_cancel (by rw [zero_add]; exact h.symm)
       map_add' := fun u1 u2 => ω_add_left u1 u2 v } : V →+ ZMod N))

attribute [instance] SympAbelianGroup.addCommGroup SympAbelianGroup.fintype

namespace SympAbelianGroup

variable {N : ℕ} [NeZero N] (S : SympAbelianGroup N)

theorem ω_zero_left (v : S.V) : S.ω 0 v = 0 := by
  have h := S.ω_add_left 0 0 v
  rw [zero_add] at h
  exact add_right_cancel (by rw [zero_add]; exact h.symm)

theorem ω_zero_right (u : S.V) : S.ω u 0 = 0 := by
  have h := S.ω_add_right u 0 0
  rw [zero_add] at h
  exact add_right_cancel (by rw [zero_add]; exact h.symm)

theorem ω_neg_left (u v : S.V) : S.ω (-u) v = -S.ω u v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← S.ω_add_left, neg_add_cancel, S.ω_zero_left]

theorem ω_neg_right (u v : S.V) : S.ω u (-v) = -S.ω u v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← S.ω_add_right, neg_add_cancel, S.ω_zero_right]

theorem ω_skew (u v : S.V) : S.ω u v = -S.ω v u := by
  have h := S.ω_self (u + v)
  rw [S.ω_add_left, S.ω_add_right, S.ω_add_right, S.ω_self, S.ω_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Induced dual isomorphism `V →+ (V →+ ZMod N)`. -/
def dualMap : S.V →+ (S.V →+ ZMod N) where
  toFun v :=
    { toFun := fun u => S.ω u v
      map_zero' := S.ω_zero_left v
      map_add' := fun u1 u2 => S.ω_add_left u1 u2 v }
  map_zero' := AddMonoidHom.ext fun u => S.ω_zero_right u
  map_add' v1 v2 := AddMonoidHom.ext fun u => S.ω_add_right u v1 v2

theorem dualMap_bijective : Function.Bijective S.dualMap := by
  let _ : Finite (S.V →+ ZMod N) :=
    Finite.of_injective (fun f : S.V →+ ZMod N => (f : S.V → ZMod N)) DFunLike.coe_injective
  exact bijective_of_injective_of_card_eq S.dual_inj (nat_card_hom_zmod S.hExp).symm

/-- Symplectic orthogonal complement `U^⊥`. -/
def orth (U : AddSubgroup S.V) : AddSubgroup S.V where
  carrier := {v | ∀ u ∈ U, S.ω u v = 0}
  zero_mem' u _ := S.ω_zero_right u
  add_mem' h1 h2 u hu := by rw [S.ω_add_right, h1 u hu, h2 u hu, add_zero]
  neg_mem' hv u hu := by rw [S.ω_neg_right, hv u hu, neg_zero]

theorem mem_orth {U : AddSubgroup S.V} {v : S.V} :
    v ∈ S.orth U ↔ ∀ u ∈ U, S.ω u v = 0 := Iff.rfl

theorem orth_anti {U W : AddSubgroup S.V} (h : U ≤ W) : S.orth W ≤ S.orth U :=
  fun _ hv u hu => hv u (h hu)

theorem orth_sup (U W : AddSubgroup S.V) : S.orth (U ⊔ W) = S.orth U ⊓ S.orth W := by
  ext x
  simp only [mem_orth, AddSubgroup.mem_inf]
  constructor
  · intro hx
    exact ⟨fun u hu => hx u (AddSubgroup.mem_sup_left hu),
           fun w hw => hx w (AddSubgroup.mem_sup_right hw)⟩
  · rintro ⟨hU, hW⟩ z hz
    rcases AddSubgroup.mem_sup.mp hz with ⟨u, hu, w, hw, rfl⟩
    rw [S.ω_add_left, hU u hu, hW w hw, add_zero]

/-- **Fact (H1)**: `|U^⊥| * |U| = |V|`. -/
theorem card_orth_mul_card (U : AddSubgroup S.V) :
    Nat.card ↥(S.orth U) * Nat.card ↥U = Nat.card S.V := by
  classical
  let φ : S.V →+ (↥U →+ ZMod N) :=
    { toFun := fun v => (S.dualMap v).comp U.subtype
      map_zero' := AddMonoidHom.ext fun u => S.ω_zero_right u.1
      map_add' := fun v1 v2 => AddMonoidHom.ext fun u => S.ω_add_right u.1 v1 v2 }
  have hker : φ.ker = S.orth U := by
    ext v
    simp only [AddMonoidHom.mem_ker, mem_orth]
    constructor
    · intro hv u hu
      exact congrArg (fun f : ↥U →+ ZMod N => f ⟨u, hu⟩) hv
    · intro hv
      ext u
      exact hv u.1 u.2
  have hsurj : Function.Surjective φ := by
    intro χ
    rcases char_extend_zmod S.hExp U χ with ⟨ψ, hψ⟩
    rcases S.dualMap_bijective.2 ψ with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    ext u
    change S.ω u.1 v = χ u
    have h1 : S.dualMap v u.1 = ψ u.1 := congrArg (fun f : S.V →+ ZMod N => f u.1) hv
    have h2 : ψ u.1 = χ u := congrArg (fun f : ↥U →+ ZMod N => f u) hψ
    exact h1.trans h2
  have hrange : Nat.card ↥φ.range = Nat.card (↥U →+ ZMod N) := by
    have e : ↥φ.range ≃ (↥U →+ ZMod N) :=
      { toFun := Subtype.val, invFun := fun χ => ⟨χ, hsurj χ⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Nat.card_congr e
  have hExpU : ∀ u : ↥U, N • u = 0 := fun u => Subtype.ext (S.hExp u.1)
  have hm := nat_card_eq_range_mul_ker φ
  rw [hrange, nat_card_hom_zmod hExpU, hker] at hm
  rw [mul_comm]
  exact hm.symm

/-- **Fact (H1)** (log form): `subgroupRank U + subgroupRank (U^⊥) = log |V|`. -/
theorem rank_add_rank_orth (U : AddSubgroup S.V) :
    subgroupRank U + subgroupRank (S.orth U) = Real.log (Nat.card S.V) := by
  unfold subgroupRank
  rw [← Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos U))
        (ne_of_gt (nat_card_subgroup_cast_pos (S.orth U)))]
  congr 1
  have h := S.card_orth_mul_card U
  rw [mul_comm] at h
  exact_mod_cast h

/-- **Fact (H1)** (double orthogonal): `U^{⊥⊥} = U`. -/
theorem orth_orth (U : AddSubgroup S.V) : S.orth (S.orth U) = U := by
  have hle : U ≤ S.orth (S.orth U) := by
    intro u hu v hv
    rw [S.ω_skew, hv u hu, neg_zero]
  have hcard : Nat.card ↥U = Nat.card ↥(S.orth (S.orth U)) := by
    have h1 := S.card_orth_mul_card U
    have h2 := S.card_orth_mul_card (S.orth U)
    rw [mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
  have hsurj : Function.Surjective (Set.inclusion hle) :=
    (bijective_of_injective_of_card_eq (Set.inclusion_injective hle) hcard).2
  apply le_antisymm _ hle
  intro x hx
  rcases hsurj ⟨x, hx⟩ with ⟨⟨u, hu⟩, hEq⟩
  have : u = x := congrArg Subtype.val hEq
  exact this ▸ hu

/-- Rank of an alternating biadditive form `β : W × W → ZMod N`: `log |W| - log |rad β|`. -/
def formRad {W : Type*} [AddCommGroup W] (β : W → W → ZMod N)
    (haddL : ∀ u1 u2 v, β (u1 + u2) v = β u1 v + β u2 v)
    (_haddR : ∀ u v1 v2, β u (v1 + v2) = β u v1 + β u v2) : AddSubgroup W where
  carrier := {w | ∀ x, β w x = 0}
  zero_mem' x := by
    have h := haddL 0 0 x; rw [zero_add] at h
    exact add_right_cancel (by rw [zero_add]; exact h.symm)
  add_mem' h1 h2 x := by rw [haddL, h1 x, h2 x, add_zero]
  neg_mem' {w} hw x := by
    have h0 : β 0 x = 0 := by
      have h := haddL 0 0 x; rw [zero_add] at h
      exact add_right_cancel (by rw [zero_add]; exact h.symm)
    have h := haddL (-w) w x
    rw [neg_add_cancel, h0, hw x, add_zero] at h
    exact h.symm

noncomputable def formRk {W : Type*} [AddCommGroup W] [Fintype W] (β : W → W → ZMod N)
    (haddL : ∀ u1 u2 v, β (u1 + u2) v = β u1 v + β u2 v)
    (haddR : ∀ u v1 v2, β u (v1 + v2) = β u v1 + β u v2) : ℝ :=
  Real.log (Nat.card W) - subgroupRank (formRad β haddL haddR)

/-- **Fact (H3a)**: Pull-back along a surjective homomorphism preserves `formRk`. -/
theorem formRk_pullback_of_surj {M : ℕ} {W1 W2 : Type*} [AddCommGroup W1] [AddCommGroup W2]
    [Fintype W1] [Fintype W2]
    (f : W1 →+ W2) (hf : Function.Surjective f) (β : W2 → W2 → ZMod M)
    (hL : ∀ u1 u2 v, β (u1 + u2) v = β u1 v + β u2 v)
    (hR : ∀ u v1 v2, β u (v1 + v2) = β u v1 + β u v2) :
    formRk (fun x y => β (f x) (f y))
      (fun u1 u2 v => by rw [map_add, hL])
      (fun u v1 v2 => by rw [map_add, hR]) = formRk β hL hR := by
  let R1 := formRad (fun x y => β (f x) (f y))
    (fun u1 u2 v => by rw [map_add, hL]) (fun u v1 v2 => by rw [map_add, hR])
  let R2 := formRad β hL hR
  have hR1 : R1 = R2.comap f := by
    ext x
    constructor
    · intro hx y
      rcases hf y with ⟨w, rfl⟩
      exact hx w
    · intro hx w
      exact hx (f w)
  have hsurjR : R1.map f = R2 := by
    rw [hR1]
    ext y
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; rcases hf y with ⟨x, rfl⟩; exact ⟨x, hy, rfl⟩
  have hker_le : f.ker ≤ R1 := by
    rw [hR1]; intro x hx y
    have hfx : f x = 0 := hx
    rw [hfx]
    have h0 := hL 0 0 y; rw [zero_add] at h0
    exact add_right_cancel (by rw [zero_add]; exact h0.symm)
  have h1 := subgroupRank_map_add_ker f R1
  have h2 := nat_card_eq_range_mul_ker f
  have hrange_top : Nat.card ↥f.range = Nat.card W2 := by
    have e : ↥f.range ≃ W2 :=
      { toFun := Subtype.val, invFun := fun y => ⟨y, hf y⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Nat.card_congr e
  rw [hrange_top] at h2
  have hlog2 : Real.log (Nat.card W1) = Real.log (Nat.card W2) + subgroupRank f.ker := by
    unfold subgroupRank
    rw [← Real.log_mul (ne_of_gt (Nat.cast_pos.mpr Nat.card_pos))
          (ne_of_gt (nat_card_subgroup_cast_pos f.ker))]
    congr 1
    exact_mod_cast h2
  rw [hsurjR, inf_eq_right.mpr hker_le] at h1
  unfold formRk
  change Real.log (Nat.card W1) - subgroupRank R1 = Real.log (Nat.card W2) - subgroupRank R2
  linarith

/-- **Fact (H3b)**: Subadditivity of `formRk`: `rk(β1 + β2) ≤ rk(β1) + rk(β2)`. -/
theorem formRk_add_le {M : ℕ} {W : Type*} [AddCommGroup W] [Fintype W]
    (β1 β2 : W → W → ZMod M)
    (hL1 : ∀ u1 u2 v, β1 (u1 + u2) v = β1 u1 v + β1 u2 v)
    (hR1 : ∀ u v1 v2, β1 u (v1 + v2) = β1 u v1 + β1 u v2)
    (hL2 : ∀ u1 u2 v, β2 (u1 + u2) v = β2 u1 v + β2 u2 v)
    (hR2 : ∀ u v1 v2, β2 u (v1 + v2) = β2 u v1 + β2 u v2) :
    formRk (fun x y => β1 x y + β2 x y)
      (fun u1 u2 v => by rw [hL1, hL2]; ring)
      (fun u v1 v2 => by rw [hR1, hR2]; ring) ≤
      formRk β1 hL1 hR1 + formRk β2 hL2 hR2 := by
  let R1 := formRad β1 hL1 hR1
  let R2 := formRad β2 hL2 hR2
  let R12 := formRad (fun x y => β1 x y + β2 x y)
    (fun u1 u2 v => by rw [hL1, hL2]; ring) (fun u v1 v2 => by rw [hR1, hR2]; ring)
  have hle : R1 ⊓ R2 ≤ R12 := fun w ⟨h1, h2⟩ x => by simp [h1 x, h2 x]
  have hmod := subgroupRank_modular R1 R2
  have hsup : subgroupRank (R1 ⊔ R2) ≤ Real.log (Nat.card W) := by
    have htop := subgroupRank_mono (le_top : R1 ⊔ R2 ≤ ⊤)
    have hteq : subgroupRank (⊤ : AddSubgroup W) = Real.log (Nat.card W) := by
      unfold subgroupRank; rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv]
    linarith
  have hmono := subgroupRank_mono hle
  unfold formRk
  change Real.log (Nat.card W) - subgroupRank R12 ≤
    (Real.log (Nat.card W) - subgroupRank R1) + (Real.log (Nat.card W) - subgroupRank R2)
  linarith

/-- **Fact (H3c)**: Negating a form preserves `formRk`. -/
theorem formRk_neg {M : ℕ} {W : Type*} [AddCommGroup W] [Fintype W] (β : W → W → ZMod M)
    (hL : ∀ u1 u2 v, β (u1 + u2) v = β u1 v + β u2 v)
    (hR : ∀ u v1 v2, β u (v1 + v2) = β u v1 + β u v2) :
    formRk (fun x y => -β x y)
      (fun u1 u2 v => by rw [hL]; ring)
      (fun u v1 v2 => by rw [hR]; ring) = formRk β hL hR := by
  unfold formRk
  congr 1
  have hrad : formRad (fun x y => -β x y) (fun u1 u2 v => by rw [hL]; ring)
      (fun u v1 v2 => by rw [hR]; ring) = formRad β hL hR := by
    ext w
    change (∀ x, -β w x = 0) ↔ (∀ x, β w x = 0)
    exact forall_congr' fun x => neg_eq_zero
  rw [hrad]

/-- **Fact (H3d)**: Orthogonal direct sum of 3 forms has additive rank. -/
theorem formRk_orth_sum3 {M : ℕ} {W1 W2 W3 : Type*}
    [AddCommGroup W1] [AddCommGroup W2] [AddCommGroup W3]
    [Fintype W1] [Fintype W2] [Fintype W3]
    (β1 : W1 → W1 → ZMod M) (β2 : W2 → W2 → ZMod M) (β3 : W3 → W3 → ZMod M)
    (hL1 : ∀ u1 u2 v, β1 (u1 + u2) v = β1 u1 v + β1 u2 v)
    (hR1 : ∀ u v1 v2, β1 u (v1 + v2) = β1 u v1 + β1 u v2)
    (hL2 : ∀ u1 u2 v, β2 (u1 + u2) v = β2 u1 v + β2 u2 v)
    (hR2 : ∀ u v1 v2, β2 u (v1 + v2) = β2 u v1 + β2 u v2)
    (hL3 : ∀ u1 u2 v, β3 (u1 + u2) v = β3 u1 v + β3 u2 v)
    (hR3 : ∀ u v1 v2, β3 u (v1 + v2) = β3 u v1 + β3 u v2) :
    formRk (fun (p q : W1 × W2 × W3) => β1 p.1 q.1 + β2 p.2.1 q.2.1 + β3 p.2.2 q.2.2)
      (fun u1 u2 v => by change β1 (u1.1 + u2.1) v.1 + β2 (u1.2.1 + u2.2.1) v.2.1 + β3 (u1.2.2 + u2.2.2) v.2.2 = _; rw [hL1, hL2, hL3]; ring)
      (fun u v1 v2 => by change β1 u.1 (v1.1 + v2.1) + β2 u.2.1 (v1.2.1 + v2.2.1) + β3 u.2.2 (v1.2.2 + v2.2.2) = _; rw [hR1, hR2, hR3]; ring) =
      formRk β1 hL1 hR1 + formRk β2 hL2 hR2 + formRk β3 hL3 hR3 := by
  have hz1 : ∀ u, β1 u 0 = 0 := fun u => by have h := hR1 u 0 0; rw [zero_add] at h; exact add_right_cancel (by rw [zero_add]; exact h.symm)
  have hz2 : ∀ u, β2 u 0 = 0 := fun u => by have h := hR2 u 0 0; rw [zero_add] at h; exact add_right_cancel (by rw [zero_add]; exact h.symm)
  have hz3 : ∀ u, β3 u 0 = 0 := fun u => by have h := hR3 u 0 0; rw [zero_add] at h; exact add_right_cancel (by rw [zero_add]; exact h.symm)
  let R1 := formRad β1 hL1 hR1
  let R2 := formRad β2 hL2 hR2
  let R3 := formRad β3 hL3 hR3
  let R123 := formRad (fun (p q : W1 × W2 × W3) => β1 p.1 q.1 + β2 p.2.1 q.2.1 + β3 p.2.2 q.2.2)
    (fun u1 u2 v => by change β1 (u1.1 + u2.1) v.1 + β2 (u1.2.1 + u2.2.1) v.2.1 + β3 (u1.2.2 + u2.2.2) v.2.2 = _; rw [hL1, hL2, hL3]; ring)
    (fun u v1 v2 => by change β1 u.1 (v1.1 + v2.1) + β2 u.2.1 (v1.2.1 + v2.2.1) + β3 u.2.2 (v1.2.2 + v2.2.2) = _; rw [hR1, hR2, hR3]; ring)
  have eRad : ↥R123 ≃ ↥R1 × ↥R2 × ↥R3 :=
    { toFun := fun p =>
        (⟨p.1.1, fun x => by simpa [hz2, hz3] using p.2 (x, 0, 0)⟩,
         ⟨p.1.2.1, fun y => by simpa [hz1, hz3] using p.2 (0, y, 0)⟩,
         ⟨p.1.2.2, fun z => by simpa [hz1, hz2] using p.2 (0, 0, z)⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1.1, q.2.2.1), fun x => by
        change β1 q.1.1 x.1 + β2 q.2.1.1 x.2.1 + β3 q.2.2.1 x.2.2 = 0
        rw [q.1.2 x.1, q.2.1.2 x.2.1, q.2.2.2 x.2.2]; simp⟩
      left_inv := fun p => by apply Subtype.ext; rfl
      right_inv := fun q => by rfl }
  have hcardR : Nat.card ↥R123 = Nat.card ↥R1 * (Nat.card ↥R2 * Nat.card ↥R3) := by
    rw [Nat.card_congr eRad, Nat.card_prod, Nat.card_prod]
  have hcardW : Nat.card (W1 × W2 × W3) = Nat.card W1 * (Nat.card W2 * Nat.card W3) := by
    rw [Nat.card_prod, Nat.card_prod]
  have hlogR : subgroupRank R123 = subgroupRank R1 + subgroupRank R2 + subgroupRank R3 := by
    unfold subgroupRank
    have hp1 : (Nat.card ↥R1 : ℝ) ≠ 0 := ne_of_gt (nat_card_subgroup_cast_pos R1)
    have hp2 : (Nat.card ↥R2 : ℝ) ≠ 0 := ne_of_gt (nat_card_subgroup_cast_pos R2)
    have hp3 : (Nat.card ↥R3 : ℝ) ≠ 0 := ne_of_gt (nat_card_subgroup_cast_pos R3)
    have hcast : (Nat.card ↥R123 : ℝ) = (Nat.card ↥R1 : ℝ) * ((Nat.card ↥R2 : ℝ) * (Nat.card ↥R3 : ℝ)) := by
      exact_mod_cast hcardR
    rw [hcast, Real.log_mul hp1 (mul_ne_zero hp2 hp3), Real.log_mul hp2 hp3]; ring
  have hlogW : Real.log (Nat.card (W1 × W2 × W3)) =
      Real.log (Nat.card W1) + Real.log (Nat.card W2) + Real.log (Nat.card W3) := by
    have hp1 : (Nat.card W1 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Nat.card_pos)
    have hp2 : (Nat.card W2 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Nat.card_pos)
    have hp3 : (Nat.card W3 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Nat.card_pos)
    have hcast : (Nat.card (W1 × W2 × W3) : ℝ) = (Nat.card W1 : ℝ) * ((Nat.card W2 : ℝ) * (Nat.card W3 : ℝ)) := by
      exact_mod_cast hcardW
    rw [hcast, Real.log_mul hp1 (mul_ne_zero hp2 hp3), Real.log_mul hp2 hp3]; ring
  unfold formRk
  change Real.log (Nat.card (W1 × W2 × W3)) - subgroupRank R123 =
    (Real.log (Nat.card W1) - subgroupRank R1) +
    (Real.log (Nat.card W2) - subgroupRank R2) +
    (Real.log (Nat.card W3) - subgroupRank R3)
  linarith

/-- Symplectic rank of a subgroup `U ≤ S.V`: `rk(U) = log |U| - log |U ⊓ U^⊥|`. -/
noncomputable def sympRk (U : AddSubgroup S.V) : ℝ :=
  subgroupRank U - subgroupRank (U ⊓ S.orth U)

theorem sympRk_eq_formRk (U : AddSubgroup S.V) :
    letI : Fintype ↥U := Fintype.ofFinite _
    S.sympRk U = formRk (fun (x y : ↥U) => S.ω x.1 y.1)
      (fun u1 u2 v => S.ω_add_left u1.1 u2.1 v.1)
      (fun u v1 v2 => S.ω_add_right u.1 v1.1 v2.1) := by
  classical
  let R := formRad (fun (x y : ↥U) => S.ω x.1 y.1)
    (fun u1 u2 v => S.ω_add_left u1.1 u2.1 v.1)
    (fun u v1 v2 => S.ω_add_right u.1 v1.1 v2.1)
  have e : ↥R ≃ ↥(U ⊓ S.orth U) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, fun u hu => by rw [S.ω_skew]; simp [x.2 ⟨u, hu⟩]⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, fun x => by change S.ω y.1 x.1 = 0; rw [S.ω_skew]; simp [y.2.2 x.1 x.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold sympRk formRk subgroupRank
  rw [Nat.card_congr e]

/-- **M1 Supplementary Lemma 6.1 (Corners)** for any symplectic abelian group `S`. -/
theorem lemma6_1_corners_abelian (V1 V2 V3 : AddSubgroup S.V)
    (h12 : V2 ≤ S.orth V1) (h13 : V3 ≤ S.orth V1) (h23 : V3 ≤ S.orth V2) :
    (S.sympRk V1 ≤ Real.log (Nat.card S.V) - subgroupRank V2 - subgroupRank V3) ∧
    (S.sympRk V2 ≤ Real.log (Nat.card S.V) - subgroupRank V1 - subgroupRank V3) ∧
    (S.sympRk V3 ≤ Real.log (Nat.card S.V) - subgroupRank V1 - subgroupRank V2) ∧
    (subgroupRank (V1 ⊔ V2 ⊔ V3) ≤
      2 * Real.log (Nat.card S.V) - subgroupRank V1 - subgroupRank V2 - subgroupRank V3) := by
  have hsym : ∀ {A B : AddSubgroup S.V}, B ≤ S.orth A → A ≤ S.orth B := fun h a ha b hb => by
    rw [S.ω_skew]; simp [h hb a ha]
  have hpair : ∀ (A B C : AddSubgroup S.V), B ≤ S.orth A → C ≤ S.orth A → C ≤ S.orth B →
      S.sympRk A ≤ Real.log (Nat.card S.V) - subgroupRank B - subgroupRank C := by
    intro A B C hAB hAC hBC
    let U := B ⊔ C
    have hU_orth : U ≤ S.orth A := sup_le hAB hAC
    have hA_inf : A ⊓ U ≤ A ⊓ S.orth A := inf_le_inf_left A hU_orth
    have hmod1 := subgroupRank_modular A U
    have hmono1 := subgroupRank_mono hA_inf
    have hBC_orth : B ⊓ C ≤ S.orth (A ⊔ U) := by
      intro x ⟨hxB, hxC⟩ z hz
      rcases AddSubgroup.mem_sup.mp hz with ⟨a, ha, u, hu, rfl⟩
      rw [S.ω_add_left, hAB hxB a ha, zero_add]
      rcases AddSubgroup.mem_sup.mp hu with ⟨b, hb, c, hc, rfl⟩
      rw [S.ω_add_left, hBC hxC b hb, zero_add]
      rw [S.ω_skew, hBC hc x hxB, neg_zero]
    have hmodBC := subgroupRank_modular B C
    have hmonoBC := subgroupRank_mono hBC_orth
    have horth := S.rank_add_rank_orth (A ⊔ U)
    unfold sympRk
    linarith
  have hr1 := hpair V1 V2 V3 h12 h13 h23
  have hr2 := hpair V2 V1 V3 (hsym h12) h23 h13
  have hr3 := hpair V3 V1 V2 (hsym h13) (hsym h23) h12
  refine ⟨hr1, hr2, hr3, ?_⟩
  let Vsum := V1 ⊔ V2 ⊔ V3
  let _ : Fintype ↥V1 := Fintype.ofFinite _
  let _ : Fintype ↥V2 := Fintype.ofFinite _
  let _ : Fintype ↥V3 := Fintype.ofFinite _
  let _ : Fintype ↥Vsum := Fintype.ofFinite _
  let f : ↥V1 × ↥V2 × ↥V3 →+ ↥Vsum :=
    { toFun := fun p => ⟨p.1.1 + p.2.1.1 + p.2.2.1,
        Vsum.add_mem (Vsum.add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left p.1.2))
          (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right p.2.1.2)))
          (AddSubgroup.mem_sup_right p.2.2.2)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun p q => by
        apply Subtype.ext
        change (p.1.1 + q.1.1) + (p.2.1.1 + q.2.1.1) + (p.2.2.1 + q.2.2.1) =
          (p.1.1 + p.2.1.1 + p.2.2.1) + (q.1.1 + q.2.1.1 + q.2.2.1)
        abel }
  have hf_surj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    rcases AddSubgroup.mem_sup.mp hv with ⟨v12, hv12, v3, hv3, rfl⟩
    rcases AddSubgroup.mem_sup.mp hv12 with ⟨v1, hv1, v2, hv2, rfl⟩
    exact ⟨(⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩), rfl⟩
  have hpull : (fun (p q : ↥V1 × ↥V2 × ↥V3) => S.ω (f p).1 (f q).1) =
      (fun (p q : ↥V1 × ↥V2 × ↥V3) => S.ω p.1.1 q.1.1 + S.ω p.2.1.1 q.2.1.1 + S.ω p.2.2.1 q.2.2.1) := by
    funext p q
    change S.ω (p.1.1 + p.2.1.1 + p.2.2.1) (q.1.1 + q.2.1.1 + q.2.2.1) = _
    simp only [S.ω_add_left, S.ω_add_right]
    have c12 : S.ω p.1.1 q.2.1.1 = 0 := h12 q.2.1.2 p.1.1 p.1.2
    have c13 : S.ω p.1.1 q.2.2.1 = 0 := h13 q.2.2.2 p.1.1 p.1.2
    have c21 : S.ω p.2.1.1 q.1.1 = 0 := hsym h12 q.1.2 p.2.1.1 p.2.1.2
    have c23 : S.ω p.2.1.1 q.2.2.1 = 0 := h23 q.2.2.2 p.2.1.1 p.2.1.2
    have c31 : S.ω p.2.2.1 q.1.1 = 0 := hsym h13 q.1.2 p.2.2.1 p.2.2.2
    have c32 : S.ω p.2.2.1 q.2.1.1 = 0 := hsym h23 q.2.1.2 p.2.2.1 p.2.2.2
    rw [c12, c13, c21, c23, c31, c32]
    ring
  have hrkSum : S.sympRk Vsum = S.sympRk V1 + S.sympRk V2 + S.sympRk V3 := by
    rw [S.sympRk_eq_formRk Vsum, S.sympRk_eq_formRk V1, S.sympRk_eq_formRk V2, S.sympRk_eq_formRk V3]
    rw [← formRk_pullback_of_surj f hf_surj (fun (x y : ↥Vsum) => S.ω x.1 y.1)
          (fun _ _ _ => S.ω_add_left _ _ _) (fun _ _ _ => S.ω_add_right _ _ _)]
    have hEq := formRk_orth_sum3
      (fun (x y : ↥V1) => S.ω x.1 y.1) (fun (x y : ↥V2) => S.ω x.1 y.1) (fun (x y : ↥V3) => S.ω x.1 y.1)
      (fun _ _ _ => S.ω_add_left _ _ _) (fun _ _ _ => S.ω_add_right _ _ _)
      (fun _ _ _ => S.ω_add_left _ _ _) (fun _ _ _ => S.ω_add_right _ _ _)
      (fun _ _ _ => S.ω_add_left _ _ _) (fun _ _ _ => S.ω_add_right _ _ _)
    rw [← hEq]
    unfold formRk
    congr 1
    congr 1
    ext w
    change (∀ x : ↥V1 × ↥V2 × ↥V3, S.ω (f w).1 (f x).1 = 0) ↔
      (∀ x : ↥V1 × ↥V2 × ↥V3, S.ω w.1.1 x.1.1 + S.ω w.2.1.1 x.2.1.1 + S.ω w.2.2.1 x.2.2.1 = 0)
    simp_rw [congrFun (congrFun hpull w)]
  have horthSum := S.rank_add_rank_orth Vsum
  have hinfSum : subgroupRank (Vsum ⊓ S.orth Vsum) ≤ subgroupRank (S.orth Vsum) :=
    subgroupRank_mono inf_le_right
  unfold sympRk at hr1 hr2 hr3 hrkSum
  dsimp only [Vsum] at hrkSum horthSum hinfSum
  linarith

/-- Standard local `ZMod d` symplectic abelian group `LocZd d m`. -/
abbrev sympLocZd (d m : ℕ) [NeZero d] : SympAbelianGroup d where
  V := LocZd d m
  hExp v := by
    apply Prod.ext
    · funext j; change d • v.1 j = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · funext j; change d • v.2 j = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  ω := ωLocZd
  ω_add_left u1 u2 v := by
    unfold ωLocZd
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      change (u1.1 j + u2.1 j) * v.2 j - (u1.2 j + u2.2 j) * v.1 j = _; ring
  ω_add_right u v1 v2 := by
    unfold ωLocZd
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      change u.1 j * (v1.2 j + v2.2 j) - u.2 j * (v1.1 j + v2.1 j) = _; ring
  ω_self v := by
    unfold ωLocZd
    refine Finset.sum_eq_zero fun j _ => by ring
  dual_inj := by
    intro v1 v2 h
    have h0 : ∀ u : LocZd d m, ωLocZd u (v1 - v2) = 0 := by
      intro u
      have hu := congrArg (fun f : LocZd d m →+ ZMod d => f u) h
      change ωLocZd u v1 = ωLocZd u v2 at hu
      have hsub : ωLocZd u (v1 - v2) = ωLocZd u v1 - ωLocZd u v2 := by
        unfold ωLocZd
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          change u.1 j * (v1.2 j - v2.2 j) - u.2 j * (v1.1 j - v2.1 j) = _; ring
      rw [hsub, hu, sub_self]
    suffices v1 - v2 = 0 from sub_eq_zero.mp this
    set v := v1 - v2
    apply Prod.ext
    · funext j
      have h1 := h0 (0, Pi.single j (1 : ZMod d))
      unfold ωLocZd at h1
      rw [Finset.sum_eq_single j] at h1
      · simp at h1; exact h1
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · funext j
      have h1 := h0 (Pi.single j (1 : ZMod d), 0)
      unfold ωLocZd at h1
      rw [Finset.sum_eq_single j] at h1
      · simp at h1; exact h1
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Isotropic quotient compression `S / I := I^⊥ ⧸ I` of a symplectic abelian group `S`. -/
noncomputable def sympQuotient (I : AddSubgroup S.V) (hI : I ≤ S.orth I) :
    SympAbelianGroup N := by
  classical
  let Iin : AddSubgroup ↥(S.orth I) := I.comap (S.orth I).subtype
  let V' := ↥(S.orth I) ⧸ Iin
  letI : Fintype V' := Fintype.ofFinite V'
  have hwd : ∀ x1 x2 y1 y2 : ↥(S.orth I),
      x1 - x2 ∈ Iin → y1 - y2 ∈ Iin → S.ω x1.1 y1.1 = S.ω x2.1 y2.1 := by
    intro x1 x2 y1 y2 hx hy
    have hx1 : x1.1 = (x1.1 - x2.1) + x2.1 := by abel
    have hy1 : y1.1 = (y1.1 - y2.1) + y2.1 := by abel
    rw [hx1, hy1, S.ω_add_left, S.ω_add_right, S.ω_add_right]
    have h1 : S.ω (x1.1 - x2.1) (y1.1 - y2.1) = 0 := hI hy (x1.1 - x2.1) hx
    have h2 : S.ω (x1.1 - x2.1) y2.1 = 0 := y2.2 (x1.1 - x2.1) hx
    have h3 : S.ω x2.1 (y1.1 - y2.1) = 0 := by
      rw [S.ω_skew, x2.2 (y1.1 - y2.1) hy, neg_zero]
    rw [h1, h2, h3]; simp
  let ω' : V' → V' → ZMod N := fun a b =>
    S.ω (Classical.choose (QuotientAddGroup.mk'_surjective Iin a)).1
        (Classical.choose (QuotientAddGroup.mk'_surjective Iin b)).1
  have hω'_mk : ∀ x y : ↥(S.orth I),
      ω' (QuotientAddGroup.mk' Iin x) (QuotientAddGroup.mk' Iin y) = S.ω x.1 y.1 := by
    intro x y
    apply hwd
    · have hx : QuotientAddGroup.mk' Iin (Classical.choose (QuotientAddGroup.mk'_surjective Iin (QuotientAddGroup.mk' Iin x))) =
          QuotientAddGroup.mk' Iin x :=
        Classical.choose_spec (QuotientAddGroup.mk'_surjective Iin (QuotientAddGroup.mk' Iin x))
      exact (QuotientAddGroup.eq_zero_iff _).mp (by rw [← QuotientAddGroup.mk'_apply, map_sub, hx, sub_self])
    · have hy : QuotientAddGroup.mk' Iin (Classical.choose (QuotientAddGroup.mk'_surjective Iin (QuotientAddGroup.mk' Iin y))) =
          QuotientAddGroup.mk' Iin y :=
        Classical.choose_spec (QuotientAddGroup.mk'_surjective Iin (QuotientAddGroup.mk' Iin y))
      exact (QuotientAddGroup.eq_zero_iff _).mp (by rw [← QuotientAddGroup.mk'_apply, map_sub, hy, sub_self])
  exact
    { V := V'
      hExp := fun a => by
        rcases QuotientAddGroup.mk'_surjective Iin a with ⟨x, rfl⟩
        rw [← map_nsmul]
        have hx0 : N • x = 0 := Subtype.ext (S.hExp x.1)
        rw [hx0, map_zero]
      ω := ω'
      ω_add_left := fun a1 a2 b => by
        rcases QuotientAddGroup.mk'_surjective Iin a1 with ⟨x1, rfl⟩
        rcases QuotientAddGroup.mk'_surjective Iin a2 with ⟨x2, rfl⟩
        rcases QuotientAddGroup.mk'_surjective Iin b with ⟨y, rfl⟩
        rw [← map_add, hω'_mk, hω'_mk, hω'_mk]
        exact S.ω_add_left x1.1 x2.1 y.1
      ω_add_right := fun a b1 b2 => by
        rcases QuotientAddGroup.mk'_surjective Iin a with ⟨x, rfl⟩
        rcases QuotientAddGroup.mk'_surjective Iin b1 with ⟨y1, rfl⟩
        rcases QuotientAddGroup.mk'_surjective Iin b2 with ⟨y2, rfl⟩
        rw [← map_add, hω'_mk, hω'_mk, hω'_mk]
        exact S.ω_add_right x.1 y1.1 y2.1
      ω_self := fun a => by
        rcases QuotientAddGroup.mk'_surjective Iin a with ⟨x, rfl⟩
        rw [hω'_mk]; exact S.ω_self x.1
      dual_inj := by
        intro b1 b2 h
        rcases QuotientAddGroup.mk'_surjective Iin b1 with ⟨y1, rfl⟩
        rcases QuotientAddGroup.mk'_surjective Iin b2 with ⟨y2, rfl⟩
        apply sub_eq_zero.mp
        rw [← map_sub]
        apply (QuotientAddGroup.eq_zero_iff _).mpr
        change y1.1 - y2.1 ∈ I
        have hmem : y1.1 - y2.1 ∈ S.orth (S.orth I) := by
          intro x hx
          have hEq := congrArg (fun f : V' →+ ZMod N => f (QuotientAddGroup.mk' Iin ⟨x, hx⟩)) h
          change ω' (QuotientAddGroup.mk' Iin ⟨x, hx⟩) (QuotientAddGroup.mk' Iin y1) =
                 ω' (QuotientAddGroup.mk' Iin ⟨x, hx⟩) (QuotientAddGroup.mk' Iin y2) at hEq
          rw [hω'_mk, hω'_mk] at hEq
          rw [sub_eq_add_neg, S.ω_add_right, S.ω_neg_right, hEq, add_neg_cancel]
        rwa [S.orth_orth I] at hmem }

end SympAbelianGroup

end SympAbelian

/-! ## 2. Compressed 7-System Abelian Stabilizer States and `f^(a) ≥ 0` on `Z_{2^a}` -/

section CompressedStab7Sec

/-- Isotropy of a `ZdStabState` Lagrangian subgroup (`L = L^⊥ → L ≤ L^⊥`). -/
theorem ZdStabState.iso {d n : ℕ} [NeZero d] (st : ZdStabState d n) :
    ∀ u ∈ st.L, ∀ v ∈ st.L, ωZd u v = 0 := by
  intro u hu v hv
  rw [st.lagrangian] at hv
  exact hv u hu

/-- Construct a `ZdStabState` from an isotropic subgroup `L ≤ ZdPhase d m` of Lagrangian size `d^(∑ m)`. -/
def ZdStabState.ofIsoCard {d n : ℕ} [NeZero d] (hd : 2 ≤ d) (m : Fin n → ℕ)
    (L : AddSubgroup (ZdPhase d m))
    (hiso : ∀ u ∈ L, ∀ v ∈ L, ωZd u v = 0)
    (hcard : Nat.card ↥L = d ^ (∑ i : Fin n, m i)) : ZdStabState d n where
  hd := hd
  m := m
  L := L
  lagrangian := by
    have hle : L ≤ orthZd L := fun v hv u hu => hiso u hu v hv
    have hmain := card_orthZd_mul_card L
    rw [card_zdPhase, hcard, two_mul, pow_add] at hmain
    have hd_pos : 0 < d ^ (∑ i : Fin n, m i) := pow_pos (by omega) _
    have hcard_orth : Nat.card ↥(orthZd L) = Nat.card ↥L := by
      rw [hcard]
      exact Nat.eq_of_mul_eq_mul_right hd_pos hmain
    have hsurj : Function.Surjective (Set.inclusion hle) :=
      (bijective_of_injective_of_card_eq (Set.inclusion_injective hle) hcard_orth.symm).2
    apply le_antisymm hle
    intro x hx
    rcases hsurj ⟨x, hx⟩ with ⟨⟨u, hu⟩, hEq⟩
    have hux : u = x := congrArg Subtype.val hEq
    exact hux ▸ hu

@[simp] theorem ZdStabState.ofIsoCard_m {d n : ℕ} [NeZero d] (hd : 2 ≤ d) (m : Fin n → ℕ)
    (L : AddSubgroup (ZdPhase d m))
    (hiso : ∀ u ∈ L, ∀ v ∈ L, ωZd u v = 0)
    (hcard : Nat.card ↥L = d ^ (∑ i : Fin n, m i)) :
    (ZdStabState.ofIsoCard hd m L hiso hcard).m = m := rfl

@[simp] theorem ZdStabState.ofIsoCard_L {d n : ℕ} [NeZero d] (hd : 2 ≤ d) (m : Fin n → ℕ)
    (L : AddSubgroup (ZdPhase d m))
    (hiso : ∀ u ∈ L, ∀ v ∈ L, ωZd u v = 0)
    (hcard : Nat.card ↥L = d ^ (∑ i : Fin n, m i)) :
    (ZdStabState.ofIsoCard hd m L hiso hcard).L = L := rfl

/-- A 7-system compressed abelian stabilizer state over symplectic abelian groups `V : Fin 7 → SympAbelianGroup N`
with no single-system stabilizers (`supp_L({P}) = ⊥`). -/
structure CompressedStab7 (N : ℕ) [NeZero N] where
  V : Fin 7 → SympAbelianGroup N
  L : AddSubgroup (∀ P : Fin 7, (V P).V)
  L_iso : ∀ u ∈ L, ∀ v ∈ L, (∑ P : Fin 7, (V P).ω (u P) (v P)) = 0
  L_card : (Nat.card ↥L) ^ 2 = ∏ P : Fin 7, Nat.card (V P).V
  normal_singletons : ∀ P : Fin 7,
    (∀ u ∈ L, (∀ Q : Fin 7, Q ≠ P → u Q = 0) → u P = 0)

namespace CompressedStab7

variable {N : ℕ} [NeZero N] (st : CompressedStab7 N)

/-- Global phase space `∀ P : Fin 7, (st.V P).V`. -/
abbrev GlobalV := ∀ P : Fin 7, (st.V P).V

/-- Local entropy `s(P) = (1/2) log |V_P|`. -/
noncomputable def sLoc (P : Fin 7) : ℝ :=
  (1 / 2 : ℝ) * Real.log (Nat.card (st.V P).V)

/-- Elements of `U ≤ GlobalV` supported in `T ⊆ Fin 7`. -/
def suppIn (U : AddSubgroup st.GlobalV) (T : Finset (Fin 7)) : AddSubgroup st.GlobalV where
  carrier := {u | u ∈ U ∧ ∀ P, P ∉ T → u P = 0}
  zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩
  add_mem' hu hv := ⟨U.add_mem hu.1 hv.1, fun P hP => by simp [hu.2 P hP, hv.2 P hP]⟩
  neg_mem' hu := ⟨U.neg_mem hu.1, fun P hP => by simp [hu.2 P hP]⟩

/-- Coordinate projection `GlobalV →+ (st.V P).V`. -/
def prSys (P : Fin 7) : st.GlobalV →+ (st.V P).V where
  toFun u := u P
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `k(T) = log |L_T|`. -/
noncomputable def kRank (T : Finset (Fin 7)) : ℝ :=
  subgroupRank (st.suppIn st.L T)

/-- Subsystem entropy `S(T) = log |pr_T L| - ∑_{P ∈ T} s(P)`. -/
noncomputable def entropy (T : Finset (Fin 7)) : ℝ :=
  subgroupRank (st.L.map (projCoords T)) - ∑ P ∈ T, st.sLoc P

/-- Purity and support-rank formula `k(T) = ∑_{P ∈ T} s(P) - S(T)` and `S(Tᶜ) = S(T)`. -/
theorem kRank_eq_and_purity (T : Finset (Fin 7)) :
    st.kRank T = (∑ P ∈ T, st.sLoc P) - st.entropy T ∧
    st.entropy (Finset.univ \ T) = st.entropy T := by
  classical
  -- Exact kernel-range identity for `projCoords (univ \ T)` on `L`: `|pr_{Tᶜ} L| * |L_T| = |L|`.
  let φ : ↥st.L →+ st.GlobalV := (projCoords (Finset.univ \ T)).comp st.L.subtype
  have hrange : φ.range = st.L.map (projCoords (Finset.univ \ T)) := by
    ext v; simp [φ, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  have eKer : ↥φ.ker ≃ ↥(st.suppIn st.L T) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, fun P hP => by
        have h1 := congrFun x.2 P
        have hPc : P ∈ Finset.univ \ T := by simp [hP]
        change (if P ∈ Finset.univ \ T then x.1.1 P else 0) = 0 at h1
        simpa [hPc] using h1⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
        funext P
        change (if P ∈ Finset.univ \ T then y.1 P else 0) = 0
        by_cases hP : P ∈ Finset.univ \ T
        · simp only [hP, ↓reduceIte]; exact y.2.2 P (Finset.mem_sdiff.mp hP).2
        · simp only [hP, ↓reduceIte]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard1 := nat_card_eq_range_mul_ker φ
  rw [hrange, Nat.card_congr eKer] at hcard1
  -- Same on `T`: `|pr_T L| * |L_{Tᶜ}| = |L|`.
  let ψ : ↥st.L →+ st.GlobalV := (projCoords T).comp st.L.subtype
  have hrange2 : ψ.range = st.L.map (projCoords T) := by
    ext v; simp [ψ, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  have eKer2 : ↥ψ.ker ≃ ↥(st.suppIn st.L (Finset.univ \ T)) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, fun P hP => by
        have h1 := congrFun x.2 P
        have hPT : P ∈ T := by by_contra h; exact hP (Finset.mem_sdiff.mpr ⟨Finset.mem_univ P, h⟩)
        change (if P ∈ T then x.1.1 P else 0) = 0 at h1
        simpa [hPT] using h1⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
        funext P
        change (if P ∈ T then y.1 P else 0) = 0
        by_cases hP : P ∈ T
        · simp only [hP, ↓reduceIte]; exact y.2.2 P (by simp [hP])
        · simp only [hP, ↓reduceIte]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard2 := nat_card_eq_range_mul_ker ψ
  rw [hrange2, Nat.card_congr eKer2] at hcard2
  -- Show `|pr_T L| * |L_T| = ∏_{P ∈ T} |V_P|` via the global symplectic form!
  let globalS : SympAbelianGroup N :=
    { V := st.GlobalV
      hExp := fun u => by funext P; exact (st.V P).hExp (u P)
      ω := fun u v => ∑ P : Fin 7, (st.V P).ω (u P) (v P)
      ω_add_left := fun u1 u2 v => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P _ => (st.V P).ω_add_left (u1 P) (u2 P) (v P)
      ω_add_right := fun u v1 v2 => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P _ => (st.V P).ω_add_right (u P) (v1 P) (v2 P)
      ω_self := fun u => Finset.sum_eq_zero fun P _ => (st.V P).ω_self (u P)
      dual_inj := by
        intro v1 v2 h
        have hall : ∀ u : st.GlobalV, ∑ P : Fin 7, (st.V P).ω (u P) (v1 P) =
            ∑ P : Fin 7, (st.V P).ω (u P) (v2 P) :=
          fun u => congrArg (fun f : st.GlobalV →+ ZMod N => f u) h
        funext P
        apply (st.V P).dual_inj
        ext x
        have hP := hall (Pi.single (M := fun Q : Fin 7 => (st.V Q).V) P x)
        have hsum1 : ∑ Q : Fin 7, (st.V Q).ω (Pi.single (M := fun Q : Fin 7 => (st.V Q).V) P x Q) (v1 Q) = (st.V P).ω x (v1 P) := by
          rw [Finset.sum_eq_single P]
          · simp
          · intro Q _ hQP; rw [Pi.single_eq_of_ne hQP, (st.V Q).ω_zero_left]
          · intro hP'; exact absurd (Finset.mem_univ P) hP'
        have hsum2 : ∑ Q : Fin 7, (st.V Q).ω (Pi.single (M := fun Q : Fin 7 => (st.V Q).V) P x Q) (v2 Q) = (st.V P).ω x (v2 P) := by
          rw [Finset.sum_eq_single P]
          · simp
          · intro Q _ hQP; rw [Pi.single_eq_of_ne hQP, (st.V Q).ω_zero_left]
          · intro hP'; exact absurd (Finset.mem_univ P) hP'
        rw [hsum1, hsum2] at hP
        exact hP }
  have hL_orth : globalS.orth st.L = st.L := by
    have hle : st.L ≤ globalS.orth st.L := fun v hv u hu => st.L_iso u hu v hv
    have hcard_glob : Nat.card globalS.V = ∏ P : Fin 7, Nat.card (st.V P).V := by
      change Nat.card (∀ P : Fin 7, (st.V P).V) = _
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      refine Finset.prod_congr rfl fun P _ => (Nat.card_eq_fintype_card).symm
    have h1 := globalS.card_orth_mul_card st.L
    rw [hcard_glob, ← st.L_card, sq] at h1
    have hcard_eq : Nat.card ↥(globalS.orth st.L) = Nat.card ↥st.L :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
    have hsurj : Function.Surjective (Set.inclusion hle) :=
      (bijective_of_injective_of_card_eq (Set.inclusion_injective hle) hcard_eq.symm).2
    apply le_antisymm _ hle
    intro x hx
    rcases hsurj ⟨x, hx⟩ with ⟨⟨u, hu⟩, hEq⟩
    have hux : u = x := congrArg Subtype.val hEq
    exact hux ▸ hu
  -- Let `Vc` be elements supported in `univ \ T`. Then `orth (L ⊔ Vc) = L ⊓ orth Vc = suppIn L T`!
  let Vc : AddSubgroup st.GlobalV :=
    { carrier := {v | ∀ P ∈ T, v P = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb P hP => by simp [ha P hP, hb P hP]
      neg_mem' := fun ha P hP => by simp [ha P hP] }
  let VsuppT : AddSubgroup st.GlobalV :=
    { carrier := {u | ∀ P, P ∉ T → u P = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb P hP => by simp [ha P hP, hb P hP]
      neg_mem' := fun ha P hP => by simp [ha P hP] }
  have horth_Vc : globalS.orth Vc = VsuppT := by
    ext u
    change (∀ v ∈ Vc, ∑ P : Fin 7, (st.V P).ω (v P) (u P) = 0) ↔ (∀ P, P ∉ T → u P = 0)
    constructor
    · intro hu P hP
      apply (st.V P).dual_inj
      ext x
      have hv : Pi.single (M := fun Q : Fin 7 => (st.V Q).V) P x ∈ Vc :=
        fun Q hQ => Pi.single_eq_of_ne (M := fun Q : Fin 7 => (st.V Q).V) (fun h => by subst h; exact hP hQ) x
      have h0 := hu (Pi.single (M := fun Q : Fin 7 => (st.V Q).V) P x) hv
      rw [Finset.sum_eq_single P] at h0
      · rw [Pi.single_eq_same] at h0
        change (st.V P).ω x (u P) = (st.V P).ω x 0
        rw [(st.V P).ω_zero_right]; exact h0
      · intro Q _ hQP; rw [Pi.single_eq_of_ne hQP, (st.V Q).ω_zero_left]
      · intro h'; exact absurd (Finset.mem_univ P) h'
    · intro hu v hv
      refine Finset.sum_eq_zero fun P _ => ?_
      by_cases hP : P ∈ T
      · rw [hv P hP, (st.V P).ω_zero_left]
      · rw [hu P hP, (st.V P).ω_zero_right]
  have horth_sup : globalS.orth (st.L ⊔ Vc) = st.suppIn st.L T := by
    rw [globalS.orth_sup, hL_orth, horth_Vc]
    rfl
  have eSup : ↥(st.L ⊔ Vc) ≃ ↥(st.L.map (projCoords T)) × ↥Vc :=
    { toFun := fun w =>
        (⟨projCoords T w.1, by
          rcases AddSubgroup.mem_sup.mp w.2 with ⟨l, hl, v, hv, hlv⟩
          refine ⟨l, hl, ?_⟩
          funext P
          rw [← hlv]
          change (if P ∈ T then l P else 0) = if P ∈ T then l P + v P else 0
          by_cases hP : P ∈ T
          · simp [hP, hv P hP]
          · simp [hP]⟩,
         ⟨w.1 - projCoords T w.1, fun P hP => by
          change w.1 P - (if P ∈ T then w.1 P else 0) = 0; simp [hP]⟩)
      invFun := fun p => ⟨p.1.1 + p.2.1, by
        rcases p.1.2 with ⟨l, hl, hle⟩
        have hdiff : p.1.1 + p.2.1 - l ∈ Vc := fun P hP => by
          change p.1.1 P + p.2.1 P - l P = 0
          rw [← hle, p.2.2 P hP]
          change (if P ∈ T then l P else 0) + 0 - l P = 0
          simp [hP]
        have hEq : p.1.1 + p.2.1 = l + (p.1.1 + p.2.1 - l) := by abel
        rw [hEq]
        exact AddSubgroup.add_mem_sup hl hdiff⟩
      left_inv := fun w => Subtype.ext (by change projCoords T w.1 + (w.1 - projCoords T w.1) = w.1; abel)
      right_inv := fun p => by
        rcases p.1.2 with ⟨l, _, hle⟩
        apply Prod.ext
        · apply Subtype.ext; funext P
          change (if P ∈ T then p.1.1 P + p.2.1 P else 0) = p.1.1 P
          rw [← hle]
          by_cases hP : P ∈ T
          · simp [projCoords, hP, p.2.2 P hP]
          · simp [projCoords, hP]
        · apply Subtype.ext; funext P
          change p.1.1 P + p.2.1 P - (if P ∈ T then p.1.1 P + p.2.1 P else 0) = p.2.1 P
          rw [← hle]
          by_cases hP : P ∈ T
          · simp [projCoords, hP, p.2.2 P hP]
          · simp [projCoords, hP] }
  have hcard_Vc : Nat.card ↥Vc = ∏ P ∈ Finset.univ \ T, Nat.card (st.V P).V := by
    let eVc : ↥Vc ≃ (∀ P : ↥(Finset.univ \ T), (st.V P.1).V) :=
      { toFun := fun v P => v.1 P.1
        invFun := fun f => ⟨fun P => if h : P ∈ Finset.univ \ T then f ⟨P, h⟩ else 0,
          fun P hP => by simp [hP]⟩
        left_inv := fun v => by
          apply Subtype.ext; funext P
          by_cases hP : P ∈ T
          · simp [hP, v.2 P hP]
          · simp [hP]
        right_inv := fun f => by funext P; simp }
    rw [Nat.card_congr eVc, Nat.card_eq_fintype_card, Fintype.card_pi,
        Finset.prod_coe_sort (s := Finset.univ \ T) (f := fun P => Fintype.card (st.V P).V)]
    refine Finset.prod_congr rfl fun P _ => (Nat.card_eq_fintype_card).symm
  have hcard_glob : Nat.card globalS.V =
      (∏ P ∈ T, Nat.card (st.V P).V) * (∏ P ∈ Finset.univ \ T, Nat.card (st.V P).V) := by
    change Nat.card (∀ P : Fin 7, (st.V P).V) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_pi,
        ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ T)]
    refine Finset.prod_congr rfl fun P _ => (Nat.card_eq_fintype_card).symm
  have hmain := globalS.card_orth_mul_card (st.L ⊔ Vc)
  rw [horth_sup, Nat.card_congr eSup, Nat.card_prod, hcard_Vc, hcard_glob, ← mul_assoc] at hmain
  have hVc_pos : 0 < ∏ P ∈ Finset.univ \ T, Nat.card (st.V P).V :=
    Finset.prod_pos fun P _ => Nat.card_pos
  have hLT_mul : Nat.card ↥(st.suppIn st.L T) * Nat.card ↥(st.L.map (projCoords T)) =
      ∏ P ∈ T, Nat.card (st.V P).V := Nat.eq_of_mul_eq_mul_right hVc_pos hmain
  have hk_log : st.kRank T + subgroupRank (st.L.map (projCoords T)) =
      ∑ P ∈ T, Real.log (Nat.card (st.V P).V) := by
    unfold kRank subgroupRank
    rw [← Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _))
          (ne_of_gt (nat_card_subgroup_cast_pos _))]
    have hcast : (Nat.card ↥(st.suppIn st.L T) : ℝ) * (Nat.card ↥(st.L.map (projCoords T)) : ℝ) =
        ∏ P ∈ T, (Nat.card (st.V P).V : ℝ) := by exact_mod_cast hLT_mul
    rw [hcast, Real.log_prod fun P _ => ne_of_gt (Nat.cast_pos.mpr Nat.card_pos)]
  have hs_sum : ∑ P ∈ T, Real.log (Nat.card (st.V P).V) = 2 * ∑ P ∈ T, st.sLoc P := by
    unfold sLoc; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ => by ring
  have hk_eq : st.kRank T = (∑ P ∈ T, st.sLoc P) - st.entropy T := by
    unfold entropy; linarith
  refine ⟨hk_eq, ?_⟩
  have hL_log : 2 * subgroupRank st.L = ∑ P : Fin 7, Real.log (Nat.card (st.V P).V) := by
    unfold subgroupRank
    have hcast : (Nat.card ↥st.L : ℝ) ^ 2 = ∏ P : Fin 7, (Nat.card (st.V P).V : ℝ) := by
      exact_mod_cast st.L_card
    have h2 : (2 : ℝ) * Real.log (Nat.card ↥st.L) = Real.log ((Nat.card ↥st.L : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [h2, hcast, Real.log_prod fun P _ => ne_of_gt (Nat.cast_pos.mpr Nat.card_pos)]
  have hsplit_s : (∑ P ∈ T, Real.log (Nat.card (st.V P).V)) +
      (∑ P ∈ Finset.univ \ T, Real.log (Nat.card (st.V P).V)) =
      ∑ P : Fin 7, Real.log (Nat.card (st.V P).V) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ T)]
  have hlog1 : subgroupRank st.L = subgroupRank (st.L.map (projCoords (Finset.univ \ T))) + st.kRank T := by
    unfold kRank subgroupRank
    rw [← Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _))
          (ne_of_gt (nat_card_subgroup_cast_pos _))]
    congr 1; exact_mod_cast hcard1
  have hs_sumC : ∑ P ∈ Finset.univ \ T, Real.log (Nat.card (st.V P).V) =
      2 * ∑ P ∈ Finset.univ \ T, st.sLoc P := by
    unfold sLoc; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ => by ring
  unfold entropy
  linarith

theorem entropy_singleton (P : Fin 7) : st.entropy {P} = st.sLoc P := by
  have hk := (st.kRank_eq_and_purity {P}).1
  have hbot : st.suppIn st.L {P} = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    funext Q
    by_cases hQP : Q = P
    · subst hQP; exact st.normal_singletons Q u hu.1 (fun R hR => hu.2 R (by simp [hR]))
    · exact hu.2 Q (by simp [hQP])
  have hk0 : st.kRank {P} = 0 := by unfold kRank; rw [hbot, subgroupRank_bot]
  rw [hk0, Finset.sum_singleton] at hk
  linarith

theorem pr_orth_of_inter_eq_singleton (T1 T2 : Finset (Fin 7)) (P : Fin 7)
    (hinter : T1 ∩ T2 = {P}) :
    (st.suppIn st.L T2).map (st.prSys P) ≤ (st.V P).orth ((st.suppIn st.L T1).map (st.prSys P)) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
  have hiso := st.L_iso x hx.1 y hy.1
  have hsingle : ∑ Q : Fin 7, (st.V Q).ω (x Q) (y Q) = (st.V P).ω (x P) (y P) := by
    rw [Finset.sum_eq_single P]
    · intro Q _ hQP
      by_cases h1 : Q ∈ T1
      · have h2 : Q ∉ T2 := fun h2 => hQP (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h1, h2⟩))
        rw [hy.2 Q h2, (st.V Q).ω_zero_right]
      · rw [hx.2 Q h1, (st.V Q).ω_zero_left]
    · intro h'; exact absurd (Finset.mem_univ P) h'
  rw [hsingle] at hiso
  exact hiso

theorem rank_pr_line (ℓ : Finset (Fin 7)) (P : Fin 7) :
    subgroupRank ((st.suppIn st.L ℓ).map (st.prSys P)) = st.kRank ℓ - st.kRank (ℓ.erase P) := by
  have hker : st.suppIn st.L ℓ ⊓ (st.prSys P).ker = st.suppIn st.L (ℓ.erase P) := by
    ext x
    change ((x ∈ st.L ∧ ∀ Q, Q ∉ ℓ → x Q = 0) ∧ x P = 0) ↔
      (x ∈ st.L ∧ ∀ Q, Q ∉ ℓ.erase P → x Q = 0)
    simp only [Finset.mem_erase, not_and]
    constructor
    · rintro ⟨⟨hxL, hx0⟩, hxP⟩
      refine ⟨hxL, fun Q hQ => ?_⟩
      by_cases hQP : Q = P
      · subst hQP; exact hxP
      · exact hx0 Q (fun hm => hQ hQP hm)
    · rintro ⟨hxL, hx0⟩
      refine ⟨⟨hxL, fun Q hQ => hx0 Q (fun _ hm => hQ hm)⟩, ?_⟩
      exact hx0 P (fun h => absurd rfl h)
  have h1 := subgroupRank_map_add_ker (st.prSys P) (st.suppIn st.L ℓ)
  rw [hker] at h1
  unfold kRank
  linarith

/-- **M1 Supplementary Lemma 6.2 (Line)** for `CompressedStab7 N`. -/
theorem lemma6_2_line_abelian (P P' Q : Fin 7) (h1 : P ≠ P') (h2 : P ≠ Q) (h3 : P' ≠ Q) :
    let ℓ : Finset (Fin 7) := {P, P', Q}
    (st.V Q).sympRk ((st.suppIn st.L ℓ).map (st.prSys Q)) ≤
      (st.V P).sympRk ((st.suppIn st.L ℓ).map (st.prSys P)) +
      (st.V P').sympRk ((st.suppIn st.L ℓ).map (st.prSys P')) := by
  intro ℓ
  let Lℓ := st.suppIn st.L ℓ
  let _ : Fintype ↥Lℓ := Fintype.ofFinite _
  let _ : Fintype ↥(Lℓ.map (st.prSys P)) := Fintype.ofFinite _
  let _ : Fintype ↥(Lℓ.map (st.prSys P')) := Fintype.ofFinite _
  let _ : Fintype ↥(Lℓ.map (st.prSys Q)) := Fintype.ofFinite _
  let fP : ↥Lℓ →+ ↥(Lℓ.map (st.prSys P)) :=
    { toFun := fun x => ⟨x.1 P, ⟨x.1, x.2, rfl⟩⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let fP' : ↥Lℓ →+ ↥(Lℓ.map (st.prSys P')) :=
    { toFun := fun x => ⟨x.1 P', ⟨x.1, x.2, rfl⟩⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let fQ : ↥Lℓ →+ ↥(Lℓ.map (st.prSys Q)) :=
    { toFun := fun x => ⟨x.1 Q, ⟨x.1, x.2, rfl⟩⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsP : Function.Surjective fP := fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩
  have hsP' : Function.Surjective fP' := fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩
  have hsQ : Function.Surjective fQ := fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩
  have hneg_sum : ∀ x y : ↥Lℓ,
      (st.V Q).ω (fQ x).1 (fQ y).1 =
        -((st.V P).ω (fP x).1 (fP y).1 + (st.V P').ω (fP' x).1 (fP' y).1) := by
    intro x y
    have hiso := st.L_iso x.1 x.2.1 y.1 y.2.1
    have hsub : ∑ R : Fin 7, (st.V R).ω (x.1 R) (y.1 R) = ∑ R ∈ ℓ, (st.V R).ω (x.1 R) (y.1 R) := by
      refine (Finset.sum_subset (Finset.subset_univ ℓ) fun R _ hR => ?_).symm
      rw [x.2.2 R hR, (st.V R).ω_zero_left]
    rw [hsub] at hiso
    have h3s : ∑ R ∈ ({P, P', Q} : Finset (Fin 7)), (st.V R).ω (x.1 R) (y.1 R) =
        (st.V P).ω (x.1 P) (y.1 P) + (st.V P').ω (x.1 P') (y.1 P') + (st.V Q).ω (x.1 Q) (y.1 Q) := by
      rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]; ring
    rw [h3s] at hiso
    exact eq_neg_of_add_eq_zero_right hiso
  rw [(st.V Q).sympRk_eq_formRk, (st.V P).sympRk_eq_formRk, (st.V P').sympRk_eq_formRk,
      ← SympAbelianGroup.formRk_pullback_of_surj fQ hsQ,
      ← SympAbelianGroup.formRk_pullback_of_surj fP hsP,
      ← SympAbelianGroup.formRk_pullback_of_surj fP' hsP']
  have hEq : SympAbelianGroup.formRk (fun x y => (st.V Q).ω (fQ x).1 (fQ y).1)
      (fun u1 u2 v => by rw [map_add]; exact (st.V Q).ω_add_left _ _ _)
      (fun u v1 v2 => by rw [map_add]; exact (st.V Q).ω_add_right _ _ _) =
      SympAbelianGroup.formRk (fun x y => -((st.V P).ω (fP x).1 (fP y).1 + (st.V P').ω (fP' x).1 (fP' y).1))
      (fun u1 u2 v => by simp only [map_add, AddSubgroup.coe_add, (st.V P).ω_add_left, (st.V P').ω_add_left]; ring)
      (fun u v1 v2 => by simp only [map_add, AddSubgroup.coe_add, (st.V P).ω_add_right, (st.V P').ω_add_right]; ring) := by
    unfold SympAbelianGroup.formRk
    congr 1; congr 1
    ext w
    change (∀ x, (st.V Q).ω (fQ w).1 (fQ x).1 = 0) ↔
      (∀ x, -((st.V P).ω (fP w).1 (fP x).1 + (st.V P').ω (fP' w).1 (fP' x).1) = 0)
    exact forall_congr' fun x => by rw [hneg_sum w x]
  rw [hEq, SympAbelianGroup.formRk_neg]
  exact SympAbelianGroup.formRk_add_le _ _ _ _ _ _

/-- The six non-Fano lines `{ABW, ACX, AYZ, BCY, BXZ, CWZ}` and their sum `Λ`. -/
def ΛSub : AddSubgroup st.GlobalV :=
  st.suppIn st.L {0, 1, 3} ⊔ st.suppIn st.L {0, 2, 4} ⊔ st.suppIn st.L {0, 5, 6} ⊔
  st.suppIn st.L {1, 2, 5} ⊔ st.suppIn st.L {1, 4, 6} ⊔ st.suppIn st.L {2, 3, 6}

def DSub (P : Fin 7) : AddSubgroup (st.V P).V := st.ΛSub.map (st.prSys P)

noncomputable def ΔRank (P : Fin 7) : ℝ := subgroupRank (st.DSub P)

noncomputable def zRank (T : Finset (Fin 7)) : ℝ := subgroupRank (st.suppIn st.ΛSub T)

theorem ΛSub_le_L : st.ΛSub ≤ st.L := by
  unfold ΛSub
  refine sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_
  all_goals exact fun _ hx => hx.1

private lemma prSys_suppIn_eq_bot {T : Finset (Fin 7)} {P : Fin 7} (hP : P ∉ T) :
    (st.suppIn st.L T).map (st.prSys P) = ⊥ := by
  ext v
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.2 P hP
  · rintro rfl; exact ⟨0, AddSubgroup.zero_mem _, rfl⟩

/-- **M1 Supplementary Lemma 6.3 (Points)** for `CompressedStab7 N`. -/
theorem lemma6_3_points_abelian :
    (st.ΔRank 6 ≤ 4 * st.sLoc 6 - (st.kRank {0, 5, 6} - st.kRank {0, 5}) -
      (st.kRank {1, 4, 6} - st.kRank {1, 4}) - (st.kRank {2, 3, 6} - st.kRank {2, 3})) ∧
    (st.ΔRank 3 ≤ 2 * st.sLoc 3 + 2 * st.sLoc 0 + 2 * st.sLoc 1 -
      (st.kRank {0, 1, 3} - st.kRank {0, 1}) - (st.kRank {0, 2, 4} - st.kRank {2, 4}) -
      (st.kRank {0, 5, 6} - st.kRank {5, 6}) - (st.kRank {1, 2, 5} - st.kRank {2, 5}) -
      (st.kRank {1, 4, 6} - st.kRank {4, 6})) ∧
    (st.ΔRank 4 ≤ 2 * st.sLoc 4 + 2 * st.sLoc 0 + 2 * st.sLoc 2 -
      (st.kRank {0, 2, 4} - st.kRank {0, 2}) - (st.kRank {0, 1, 3} - st.kRank {1, 3}) -
      (st.kRank {0, 5, 6} - st.kRank {5, 6}) - (st.kRank {1, 2, 5} - st.kRank {1, 5}) -
      (st.kRank {2, 3, 6} - st.kRank {3, 6})) ∧
    (st.ΔRank 5 ≤ 2 * st.sLoc 5 + 2 * st.sLoc 1 + 2 * st.sLoc 2 -
      (st.kRank {1, 2, 5} - st.kRank {1, 2}) - (st.kRank {0, 1, 3} - st.kRank {0, 3}) -
      (st.kRank {1, 4, 6} - st.kRank {4, 6}) - (st.kRank {0, 2, 4} - st.kRank {0, 4}) -
      (st.kRank {2, 3, 6} - st.kRank {3, 6})) := by
  have hpair_orth : ∀ (P : Fin 7) (U U' : AddSubgroup (st.V P).V),
      U' ≤ (st.V P).orth U →
      subgroupRank (U ⊔ U') ≤ 2 * st.sLoc P - subgroupRank U + (st.V P).sympRk U := by
    intro P U U' hU'
    have h1 := subgroupRank_mono (sup_le_sup_left hU' U)
    have h2 := subgroupRank_modular U ((st.V P).orth U)
    have h3 := (st.V P).rank_add_rank_orth U
    unfold sLoc SympAbelianGroup.sympRk
    linarith
  have hDZ : st.DSub 6 = (st.suppIn st.L {0, 5, 6}).map (st.prSys 6) ⊔
      (st.suppIn st.L {1, 4, 6}).map (st.prSys 6) ⊔ (st.suppIn st.L {2, 3, 6}).map (st.prSys 6) := by
    unfold DSub ΛSub
    simp only [AddSubgroup.map_sup,
      st.prSys_suppIn_eq_bot (by decide : (6 : Fin 7) ∉ ({0, 1, 3} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (6 : Fin 7) ∉ ({0, 2, 4} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (6 : Fin 7) ∉ ({1, 2, 5} : Finset (Fin 7))),
      bot_sup_eq, sup_bot_eq]
  have hDW : st.DSub 3 = (st.suppIn st.L {0, 1, 3}).map (st.prSys 3) ⊔ (st.suppIn st.L {2, 3, 6}).map (st.prSys 3) := by
    unfold DSub ΛSub
    simp only [AddSubgroup.map_sup,
      st.prSys_suppIn_eq_bot (by decide : (3 : Fin 7) ∉ ({0, 2, 4} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (3 : Fin 7) ∉ ({0, 5, 6} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (3 : Fin 7) ∉ ({1, 2, 5} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (3 : Fin 7) ∉ ({1, 4, 6} : Finset (Fin 7))),
      sup_bot_eq]
  have hDX : st.DSub 4 = (st.suppIn st.L {0, 2, 4}).map (st.prSys 4) ⊔ (st.suppIn st.L {1, 4, 6}).map (st.prSys 4) := by
    unfold DSub ΛSub
    simp only [AddSubgroup.map_sup,
      st.prSys_suppIn_eq_bot (by decide : (4 : Fin 7) ∉ ({0, 1, 3} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (4 : Fin 7) ∉ ({0, 5, 6} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (4 : Fin 7) ∉ ({1, 2, 5} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (4 : Fin 7) ∉ ({2, 3, 6} : Finset (Fin 7))),
      bot_sup_eq, sup_bot_eq]
  have hDY : st.DSub 5 = (st.suppIn st.L {1, 2, 5}).map (st.prSys 5) ⊔ (st.suppIn st.L {0, 5, 6}).map (st.prSys 5) := by
    unfold DSub ΛSub
    simp only [AddSubgroup.map_sup,
      st.prSys_suppIn_eq_bot (by decide : (5 : Fin 7) ∉ ({0, 1, 3} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (5 : Fin 7) ∉ ({0, 2, 4} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (5 : Fin 7) ∉ ({1, 4, 6} : Finset (Fin 7))),
      st.prSys_suppIn_eq_bot (by decide : (5 : Fin 7) ∉ ({2, 3, 6} : Finset (Fin 7))),
      bot_sup_eq, sup_bot_eq]
    rw [sup_comm]
  have dZ1 := st.rank_pr_line {0, 5, 6} 6
  have dZ2 := st.rank_pr_line {1, 4, 6} 6
  have dZ3 := st.rank_pr_line {2, 3, 6} 6
  have dW1 := st.rank_pr_line {0, 1, 3} 3
  have dX1 := st.rank_pr_line {0, 2, 4} 4
  have dY1 := st.rank_pr_line {1, 2, 5} 5
  have dA1 := st.rank_pr_line {0, 1, 3} 0
  have dA2 := st.rank_pr_line {0, 2, 4} 0
  have dA3 := st.rank_pr_line {0, 5, 6} 0
  have dB1 := st.rank_pr_line {0, 1, 3} 1
  have dB2 := st.rank_pr_line {1, 2, 5} 1
  have dB3 := st.rank_pr_line {1, 4, 6} 1
  have dC1 := st.rank_pr_line {0, 2, 4} 2
  have dC2 := st.rank_pr_line {1, 2, 5} 2
  have dC3 := st.rank_pr_line {2, 3, 6} 2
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
  have cZ := ((st.V 6).lemma6_1_corners_abelian
    ((st.suppIn st.L {0, 5, 6}).map (st.prSys 6))
    ((st.suppIn st.L {1, 4, 6}).map (st.prSys 6))
    ((st.suppIn st.L {2, 3, 6}).map (st.prSys 6))
    (st.pr_orth_of_inter_eq_singleton _ _ 6 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 6 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 6 (by decide))).2.2.2
  have cA := (st.V 0).lemma6_1_corners_abelian
    ((st.suppIn st.L {0, 1, 3}).map (st.prSys 0))
    ((st.suppIn st.L {0, 2, 4}).map (st.prSys 0))
    ((st.suppIn st.L {0, 5, 6}).map (st.prSys 0))
    (st.pr_orth_of_inter_eq_singleton _ _ 0 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 0 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 0 (by decide))
  have cB := (st.V 1).lemma6_1_corners_abelian
    ((st.suppIn st.L {0, 1, 3}).map (st.prSys 1))
    ((st.suppIn st.L {1, 2, 5}).map (st.prSys 1))
    ((st.suppIn st.L {1, 4, 6}).map (st.prSys 1))
    (st.pr_orth_of_inter_eq_singleton _ _ 1 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 1 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 1 (by decide))
  have cC := (st.V 2).lemma6_1_corners_abelian
    ((st.suppIn st.L {0, 2, 4}).map (st.prSys 2))
    ((st.suppIn st.L {1, 2, 5}).map (st.prSys 2))
    ((st.suppIn st.L {2, 3, 6}).map (st.prSys 2))
    (st.pr_orth_of_inter_eq_singleton _ _ 2 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 2 (by decide))
    (st.pr_orth_of_inter_eq_singleton _ _ 2 (by decide))
  have lW := st.lemma6_2_line_abelian 0 1 3 (by decide) (by decide) (by decide)
  have lX := st.lemma6_2_line_abelian 0 2 4 (by decide) (by decide) (by decide)
  have lY := st.lemma6_2_line_abelian 1 2 5 (by decide) (by decide) (by decide)
  have pW := hpair_orth 3 ((st.suppIn st.L {0, 1, 3}).map (st.prSys 3))
    ((st.suppIn st.L {2, 3, 6}).map (st.prSys 3)) (st.pr_orth_of_inter_eq_singleton _ _ 3 (by decide))
  have pX := hpair_orth 4 ((st.suppIn st.L {0, 2, 4}).map (st.prSys 4))
    ((st.suppIn st.L {1, 4, 6}).map (st.prSys 4)) (st.pr_orth_of_inter_eq_singleton _ _ 4 (by decide))
  have pY := hpair_orth 5 ((st.suppIn st.L {1, 2, 5}).map (st.prSys 5))
    ((st.suppIn st.L {0, 5, 6}).map (st.prSys 5)) (st.pr_orth_of_inter_eq_singleton _ _ 5 (by decide))
  have hs_log : ∀ P : Fin 7, Real.log (Nat.card (st.V P).V) = 2 * st.sLoc P := fun P => by
    unfold sLoc; ring
  rw [hs_log] at cZ cA cB cC
  unfold ΔRank
  rw [hDZ, hDW, hDX, hDY]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **M1 Supplementary Lemma 6.4 (Supports in `Λ`)** for `CompressedStab7 N`. -/
theorem lemma6_4_supports_abelian :
    (∀ T : Finset (Fin 7), st.zRank T ≤ st.kRank T) ∧
    (st.zRank {0, 1, 3} = st.kRank {0, 1, 3} ∧ st.zRank {0, 2, 4} = st.kRank {0, 2, 4} ∧
     st.zRank {0, 5, 6} = st.kRank {0, 5, 6} ∧ st.zRank {1, 2, 5} = st.kRank {1, 2, 5} ∧
     st.zRank {1, 4, 6} = st.kRank {1, 4, 6} ∧ st.zRank {2, 3, 6} = st.kRank {2, 3, 6}) ∧
    (st.kRank {0, 1, 3} + st.kRank {2, 3, 6} ≤ st.zRank {0, 1, 2, 6} + st.ΔRank 3) := by
  have hi : ∀ T : Finset (Fin 7), st.zRank T ≤ st.kRank T := fun T =>
    subgroupRank_mono fun _ ⟨hxΛ, hx0⟩ => ⟨st.ΛSub_le_L hxΛ, hx0⟩
  have heq_line : ∀ T : Finset (Fin 7), st.suppIn st.L T ≤ st.ΛSub → st.zRank T = st.kRank T := by
    intro T hT
    have hsup : st.suppIn st.ΛSub T = st.suppIn st.L T :=
      le_antisymm (fun _ ⟨hxΛ, hx0⟩ => ⟨st.ΛSub_le_L hxΛ, hx0⟩) (fun _ hx => ⟨hT hx, hx.2⟩)
    unfold zRank kRank; rw [hsup]
  have hle013 : st.suppIn st.L {0, 1, 3} ≤ st.ΛSub :=
    le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have hle236 : st.suppIn st.L {2, 3, 6} ≤ st.ΛSub := le_sup_right
  have hii : st.zRank {0, 1, 3} = st.kRank {0, 1, 3} ∧ st.zRank {0, 2, 4} = st.kRank {0, 2, 4} ∧
      st.zRank {0, 5, 6} = st.kRank {0, 5, 6} ∧ st.zRank {1, 2, 5} = st.kRank {1, 2, 5} ∧
      st.zRank {1, 4, 6} = st.kRank {1, 4, 6} ∧ st.zRank {2, 3, 6} = st.kRank {2, 3, 6} :=
    ⟨heq_line _ hle013,
     heq_line _ (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))),
     heq_line _ (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))),
     heq_line _ (le_sup_right.trans (le_sup_left.trans le_sup_left)),
     heq_line _ (le_sup_right.trans le_sup_left),
     heq_line _ hle236⟩
  let φ : ↥(st.suppIn st.L {0, 1, 3}) × ↥(st.suppIn st.L {2, 3, 6}) →+ ↥(st.DSub 3) :=
    { toFun := fun p => ⟨p.1.1 3 + p.2.1 3, ⟨p.1.1 + p.2.1, st.ΛSub.add_mem (hle013 p.1.2) (hle236 p.2.2), rfl⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun p q => Subtype.ext (by
        change (p.1.1 3 + q.1.1 3) + (p.2.1 3 + q.2.1 3) = (p.1.1 3 + p.2.1 3) + (q.1.1 3 + q.2.1 3); abel) }
  let ι : ↥φ.ker → ↥(st.suppIn st.ΛSub {0, 1, 2, 6}) := fun p =>
    ⟨p.1.1.1 + p.1.2.1, st.ΛSub.add_mem (hle013 p.1.1.2) (hle236 p.1.2.2), fun Q hQ => by
      by_cases hQ3 : Q = 3
      · subst hQ3; exact congrArg Subtype.val p.2
      · have h1 : Q ∉ ({0, 1, 3} : Finset (Fin 7)) := by intro hm; fin_cases Q <;> simp_all
        have h2 : Q ∉ ({2, 3, 6} : Finset (Fin 7)) := by intro hm; fin_cases Q <;> simp_all
        change p.1.1.1 Q + p.1.2.1 Q = 0
        rw [p.1.1.2.2 Q h1, p.1.2.2.2 Q h2, add_zero]⟩
  have hι_inj : Function.Injective ι := by
    intro p q hpq
    have hpq_val : p.1.1.1 + p.1.2.1 = q.1.1.1 + q.1.2.1 := congrArg Subtype.val hpq
    suffices p - q = 0 from sub_eq_zero.mp this
    set d := p - q
    have hsum0 : d.1.1.1 + d.1.2.1 = 0 := by
      change (p.1.1.1 - q.1.1.1) + (p.1.2.1 - q.1.2.1) = 0
      have hEq : (p.1.1.1 - q.1.1.1) + (p.1.2.1 - q.1.2.1) = (p.1.1.1 + p.1.2.1) - (q.1.1.1 + q.1.2.1) := by abel
      rw [hEq, hpq_val, sub_self]
    have hd1_eq : d.1.1.1 = -d.1.2.1 := eq_neg_of_add_eq_zero_left hsum0
    have hd1_0 : d.1.1.1 = 0 := by
      funext Q
      have hne3 : ∀ R : Fin 7, R ≠ 3 → d.1.1.1 R = 0 := fun R hR => by
        by_cases h1 : R ∈ ({0, 1, 3} : Finset (Fin 7))
        · have h2 : R ∉ ({2, 3, 6} : Finset (Fin 7)) := by intro hm; fin_cases R <;> simp_all
          rw [hd1_eq]; change -(d.1.2.1 R) = 0; rw [d.1.2.2.2 R h2, neg_zero]
        · exact d.1.1.2.2 R h1
      by_cases hQ3 : Q = 3
      · subst hQ3; exact st.normal_singletons 3 d.1.1.1 d.1.1.2.1 hne3
      · exact hne3 Q hQ3
    have hd2_0 : d.1.2.1 = 0 := by rw [hd1_0, zero_add] at hsum0; exact hsum0
    exact Subtype.ext (Prod.ext (Subtype.ext hd1_0) (Subtype.ext hd2_0))
  have hcard := nat_card_eq_range_mul_ker φ
  rw [Nat.card_prod] at hcard
  have hr_le : Nat.card ↥φ.range ≤ Nat.card ↥(st.DSub 3) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hk_le : Nat.card ↥φ.ker ≤ Nat.card ↥(st.suppIn st.ΛSub {0, 1, 2, 6}) :=
    Nat.card_le_card_of_injective ι hι_inj
  have hmul : Nat.card ↥(st.suppIn st.L {0, 1, 3}) * Nat.card ↥(st.suppIn st.L {2, 3, 6}) ≤
      Nat.card ↥(st.DSub 3) * Nat.card ↥(st.suppIn st.ΛSub {0, 1, 2, 6}) := by
    rw [hcard]; exact Nat.mul_le_mul hr_le hk_le
  have hlog : st.kRank {0, 1, 3} + st.kRank {2, 3, 6} ≤ st.zRank {0, 1, 2, 6} + st.ΔRank 3 := by
    have hcast : (Nat.card ↥(st.suppIn st.L {0, 1, 3}) : ℝ) * (Nat.card ↥(st.suppIn st.L {2, 3, 6}) : ℝ) ≤
        (Nat.card ↥(st.DSub 3) : ℝ) * (Nat.card ↥(st.suppIn st.ΛSub {0, 1, 2, 6}) : ℝ) := by
      exact_mod_cast hmul
    have h1 := Real.log_le_log (mul_pos (nat_card_subgroup_cast_pos _) (nat_card_subgroup_cast_pos _)) hcast
    rw [Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _)) (ne_of_gt (nat_card_subgroup_cast_pos _)),
        Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _)) (ne_of_gt (nat_card_subgroup_cast_pos _))] at h1
    unfold kRank zRank ΔRank subgroupRank
    linarith
  exact ⟨hi, hii, hlog⟩

/-- **M1 Supplementary Lemma 6.5 (Dual arrangement in `D ⧸ Λ`)** for `CompressedStab7 N`. -/
def DGlobal : AddSubgroup st.GlobalV where
  carrier := {x | ∀ P : Fin 7, x P ∈ st.DSub P}
  zero_mem' P := (st.DSub P).zero_mem
  add_mem' hx hy P := (st.DSub P).add_mem (hx P) (hy P)
  neg_mem' hx P := (st.DSub P).neg_mem (hx P)

theorem ΛSub_le_DGlobal : st.ΛSub ≤ st.DGlobal := fun x hx _ => ⟨x, hx, rfl⟩

def ΛInD : AddSubgroup ↥st.DGlobal := st.ΛSub.comap st.DGlobal.subtype

def RSub (P : Fin 7) : AddSubgroup (↥st.DGlobal ⧸ st.ΛInD) :=
  let DP : AddSubgroup ↥st.DGlobal :=
    { carrier := {x | ∀ Q, Q ≠ P → x.1 Q = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy Q hQ => by simp [hx Q hQ, hy Q hQ]
      neg_mem' := fun hx Q hQ => by simp [hx Q hQ] }
  DP.map (QuotientAddGroup.mk' st.ΛInD)

theorem lemma6_5_dual_abelian (T : Finset (Fin 7)) :
    letI : Fintype (↥st.DGlobal ⧸ st.ΛInD) := Fintype.ofFinite _
    subgroupRank (subsum st.RSub T) = (∑ P ∈ T, st.ΔRank P) - st.zRank T := by
  classical
  let DT : AddSubgroup ↥st.DGlobal :=
    { carrier := {x | ∀ Q, Q ∉ T → x.1 Q = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy Q hQ => by simp [hx Q hQ, hy Q hQ]
      neg_mem' := fun hx Q hQ => by simp [hx Q hQ] }
  have hsubsum : subsum st.RSub T = DT.map (QuotientAddGroup.mk' st.ΛInD) := by
    apply le_antisymm
    · refine Finset.sup_le fun P hP => ?_
      refine AddSubgroup.map_mono fun x hx Q hQ => hx Q (fun h => hQ (h ▸ hP))
    · rintro _ ⟨x, hx, rfl⟩
      let singleD (P : Fin 7) : ↥st.DGlobal :=
        ⟨Pi.single P (x.1 P), fun Q => by
          by_cases hQP : Q = P
          · subst hQP; simp [x.2 Q]
          · simp [Pi.single_eq_of_ne hQP]⟩
      have hx_eq : x = ∑ P ∈ T, singleD P := by
        apply Subtype.ext; funext Q
        have hsum : (∑ P ∈ T, singleD P).1 =
            ∑ P ∈ T, Pi.single P (x.1 P) := map_sum st.DGlobal.subtype singleD T
        rw [hsum, Finset.sum_apply]
        by_cases hQT : Q ∈ T
        · rw [Finset.sum_eq_single Q]
          · simp
          · intro P _ hPQ; simp [Pi.single_eq_of_ne (Ne.symm hPQ)]
          · intro h; exact absurd hQT h
        · rw [hx Q hQT]
          exact (Finset.sum_eq_zero fun P hP =>
            Pi.single_eq_of_ne (fun h => by subst h; exact hQT hP) _).symm
      rw [hx_eq, map_sum]
      refine AddSubgroup.sum_mem _ fun P hP => ?_
      refine (Finset.le_sup hP : st.RSub P ≤ subsum st.RSub T) ?_
      refine ⟨singleD P, ?_, rfl⟩
      intro Q hQP; simp [singleD, Pi.single_eq_of_ne hQP]
  rw [hsubsum]
  have hmap := subgroupRank_map_add_ker (QuotientAddGroup.mk' st.ΛInD) DT
  have hker_eq : DT ⊓ (QuotientAddGroup.mk' st.ΛInD).ker =
      (st.suppIn st.ΛSub T).comap st.DGlobal.subtype := by
    ext x
    rw [AddSubgroup.mem_inf, QuotientAddGroup.ker_mk']
    exact and_comm
  have eDT : ↥DT ≃ (∀ P : ↥T, ↥(st.DSub P.1)) :=
    { toFun := fun x P => ⟨x.1.1 P.1, x.1.2 P.1⟩
      invFun := fun f =>
        ⟨⟨fun Q => if h : Q ∈ T then (f ⟨Q, h⟩).1 else 0,
          fun Q => by
            by_cases h : Q ∈ T
            · simp only [h, ↓reduceDIte]; exact (f ⟨Q, h⟩).2
            · simp only [h, ↓reduceDIte]; exact (st.DSub Q).zero_mem⟩,
         fun Q hQ => by simp [hQ]⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext Q
        by_cases h : Q ∈ T
        · simp [h]
        · simp [h, x.2 Q h]
      right_inv := fun f => by funext P; apply Subtype.ext; simp }
  have eKer : ↥((st.suppIn st.ΛSub T).comap st.DGlobal.subtype) ≃ ↥(st.suppIn st.ΛSub T) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, st.ΛSub_le_DGlobal y.2.1⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrankDT : subgroupRank DT = ∑ P ∈ T, st.ΔRank P := by
    let _ : ∀ P : Fin 7, Fintype ↥(st.DSub P) := fun _ => Fintype.ofFinite _
    unfold subgroupRank ΔRank
    rw [Nat.card_congr eDT, Nat.card_eq_fintype_card, Fintype.card_pi,
        Finset.prod_coe_sort (s := T) (f := fun P => Fintype.card ↥(st.DSub P))]
    have hcast : ((∏ P ∈ T, Fintype.card ↥(st.DSub P) : ℕ) : ℝ) =
        ∏ P ∈ T, (Nat.card ↥(st.DSub P) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun P _ => by rw [Nat.card_eq_fintype_card]
    rw [hcast, Real.log_prod fun P _ => ne_of_gt (nat_card_subgroup_cast_pos (st.DSub P))]
    rfl
  have hrankKer : subgroupRank (DT ⊓ (QuotientAddGroup.mk' st.ΛInD).ker) = st.zRank T := by
    rw [hker_eq]; unfold subgroupRank zRank; rw [Nat.card_congr eKer]; rfl
  linarith

end CompressedStab7

/-- Compress any `st : ZdStabState d 7` (`d ≥ 2`) to a `CompressedStab7 d` with identical entropies. -/
noncomputable def compressZdStab7 {d : ℕ} [NeZero d] (st : ZdStabState d 7) :
    { cst : CompressedStab7 d // ∀ T : Finset (Fin 7), cst.entropy T = st.entropy T } := by
  classical
  let SP : Fin 7 → SympAbelianGroup d := fun P => SympAbelianGroup.sympLocZd d (st.m P)
  let singleLoc : ∀ P : Fin 7, LocZd d (st.m P) →+ ZdPhase d st.m := fun P =>
    { toFun := Pi.single (M := fun Q : Fin 7 => LocZd d (st.m Q)) P
      map_zero' := Pi.single_zero (M := fun Q : Fin 7 => LocZd d (st.m Q)) P
      map_add' := fun x y => Pi.single_add (f := fun Q : Fin 7 => LocZd d (st.m Q)) P x y }
  let LP : ∀ P : Fin 7, AddSubgroup (SP P).V := fun P => st.L.comap (singleLoc P)
  have hLP_iso : ∀ P : Fin 7, LP P ≤ (SP P).orth (LP P) := by
    intro P v hv u hu
    have h0 := st.iso _ hu _ hv
    unfold ωZd at h0
    rw [Finset.sum_eq_single P] at h0
    · change ωLocZd (Pi.single (M := fun Q => LocZd d (st.m Q)) P (u : LocZd d (st.m P)) P)
             (Pi.single (M := fun Q => LocZd d (st.m Q)) P (v : LocZd d (st.m P)) P) = 0 at h0
      rw [Pi.single_eq_same, Pi.single_eq_same] at h0
      exact h0
    · intro Q _ hQP
      change ωLocZd (Pi.single (M := fun Q => LocZd d (st.m Q)) P (u : LocZd d (st.m P)) Q)
             (Pi.single (M := fun Q => LocZd d (st.m Q)) P (v : LocZd d (st.m P)) Q) = 0
      rw [Pi.single_eq_of_ne hQP]; simp [ωLocZd]
    · intro h'; exact absurd (Finset.mem_univ P) h'
  have hL_in_orth : ∀ (l : ZdPhase d st.m), l ∈ st.L → ∀ P : Fin 7, l P ∈ (SP P).orth (LP P) := by
    intro l hl P u hu
    have h0 := st.iso _ hu _ hl
    unfold ωZd at h0
    rw [Finset.sum_eq_single P] at h0
    · change ωLocZd (Pi.single (M := fun Q => LocZd d (st.m Q)) P (u : LocZd d (st.m P)) P) (l P) = 0 at h0
      rw [Pi.single_eq_same] at h0
      exact h0
    · intro Q _ hQP
      change ωLocZd (Pi.single (M := fun Q => LocZd d (st.m Q)) P (u : LocZd d (st.m P)) Q) (l Q) = 0
      rw [Pi.single_eq_of_ne hQP]; simp [ωLocZd]
    · intro h'; exact absurd (Finset.mem_univ P) h'
  let VP : Fin 7 → SympAbelianGroup d := fun P => (SP P).sympQuotient (LP P) (hLP_iso P)
  let Iin : (P : Fin 7) → AddSubgroup ↥((SP P).orth (LP P)) :=
    fun P => (LP P).comap ((SP P).orth (LP P)).subtype
  let qP : (P : Fin 7) → ↥((SP P).orth (LP P)) →+ (VP P).V :=
    fun P => QuotientAddGroup.mk' (Iin P)
  let mapL : ↥st.L →+ (∀ P : Fin 7, (VP P).V) :=
    { toFun := fun l P => qP P ⟨l.1 P, hL_in_orth l.1 l.2 P⟩
      map_zero' := by funext P; exact (qP P).map_zero
      map_add' := fun l1 l2 => by funext P; exact (qP P).map_add ⟨l1.1 P, hL_in_orth l1.1 l1.2 P⟩ ⟨l2.1 P, hL_in_orth l2.1 l2.2 P⟩ }
  let L' : AddSubgroup (∀ P : Fin 7, (VP P).V) := mapL.range
  have hω_qP : ∀ (P : Fin 7) (x y : ↥((SP P).orth (LP P))),
      (VP P).ω (qP P x) (qP P y) = ωLocZd x.1 y.1 := by
    intro P x y
    change (SP P).ω (Classical.choose (QuotientAddGroup.mk'_surjective (Iin P) (qP P x))).1
                    (Classical.choose (QuotientAddGroup.mk'_surjective (Iin P) (qP P y))).1 =
           (SP P).ω x.1 y.1
    set x' := Classical.choose (QuotientAddGroup.mk'_surjective (Iin P) (qP P x))
    set y' := Classical.choose (QuotientAddGroup.mk'_surjective (Iin P) (qP P y))
    have hxEq : qP P x' = qP P x := Classical.choose_spec (QuotientAddGroup.mk'_surjective (Iin P) (qP P x))
    have hyEq : qP P y' = qP P y := Classical.choose_spec (QuotientAddGroup.mk'_surjective (Iin P) (qP P y))
    have hx' : x'.1 - x.1 ∈ LP P := by
      have h0 : QuotientAddGroup.mk' (Iin P) (x' - x) = 0 := by rw [map_sub, sub_eq_zero]; exact hxEq
      exact (QuotientAddGroup.eq_zero_iff (N := Iin P) (x' - x)).mp h0
    have hy' : y'.1 - y.1 ∈ LP P := by
      have h0 : QuotientAddGroup.mk' (Iin P) (y' - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hyEq
      exact (QuotientAddGroup.eq_zero_iff (N := Iin P) (y' - y)).mp h0
    have h1 : x'.1 = (x'.1 - x.1) + x.1 := by abel
    have h2 : y'.1 = (y'.1 - y.1) + y.1 := by abel
    rw [h1, h2, (SP P).ω_add_left, (SP P).ω_add_right, (SP P).ω_add_right]
    have a1 : (SP P).ω (x'.1 - x.1) (y'.1 - y.1) = 0 := hLP_iso P hy' (x'.1 - x.1) hx'
    have a2 : (SP P).ω (x'.1 - x.1) y.1 = 0 := y.2 (x'.1 - x.1) hx'
    have a3 : (SP P).ω x.1 (y'.1 - y.1) = 0 := by rw [(SP P).ω_skew, x.2 (y'.1 - y.1) hy', neg_zero]
    rw [a1, a2, a3]; simp
  have hL'_iso : ∀ u ∈ L', ∀ v ∈ L', (∑ P : Fin 7, (VP P).ω (u P) (v P)) = 0 := by
    rintro _ ⟨l1, rfl⟩ _ ⟨l2, rfl⟩
    have hsum : ∑ P : Fin 7, (VP P).ω (mapL l1 P) (mapL l2 P) = ωZd l1.1 l2.1 :=
      Finset.sum_congr rfl fun P _ => hω_qP P _ _
    rw [hsum]
    exact st.iso l1.1 l1.2 l2.1 l2.2
  -- Kernel of `mapL` is `∏_P LP P`.
  have eKer : ↥mapL.ker ≃ (∀ P : Fin 7, ↥(LP P)) :=
    { toFun := fun l P => ⟨l.1.1 P, (QuotientAddGroup.eq_zero_iff (N := Iin P) (⟨l.1.1 P, hL_in_orth l.1.1 l.1.2 P⟩ : ↥((SP P).orth (LP P)))).mp (congrFun l.2 P)⟩
      invFun := fun f =>
        have hf_mem : (fun P : Fin 7 => ((f P).1 : LocZd d (st.m P))) ∈ st.L := by
          have hsum : (fun P : Fin 7 => ((f P).1 : LocZd d (st.m P))) = ∑ P : Fin 7, singleLoc P (f P).1 := by
            funext Q; rw [Finset.sum_apply, Finset.sum_eq_single Q]
            · change (f Q).1 = Pi.single (M := fun R => LocZd d (st.m R)) Q ((f Q).1 : LocZd d (st.m Q)) Q
              exact (Pi.single_eq_same (M := fun R => LocZd d (st.m R)) Q ((f Q).1 : LocZd d (st.m Q))).symm
            · intro P _ hPQ
              change Pi.single (M := fun R => LocZd d (st.m R)) P ((f P).1 : LocZd d (st.m P)) Q = 0
              exact Pi.single_eq_of_ne (M := fun R => LocZd d (st.m R)) (Ne.symm hPQ) ((f P).1 : LocZd d (st.m P))
            · intro h; exact absurd (Finset.mem_univ Q) h
          rw [hsum]; exact AddSubgroup.sum_mem _ fun P _ => (f P).2
        ⟨⟨fun P => (f P).1, hf_mem⟩, by
          funext P
          change QuotientAddGroup.mk' (Iin P) ⟨(f P).1, hL_in_orth _ hf_mem P⟩ = 0
          exact (QuotientAddGroup.eq_zero_iff (N := Iin P) ⟨(f P).1, hL_in_orth _ hf_mem P⟩).mpr (f P).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_VP : ∀ P : Fin 7, Nat.card (VP P).V * (Nat.card ↥(LP P)) ^ 2 = d ^ (2 * st.m P) := by
    intro P
    have hq := AddSubgroup.card_mul_index (Iin P)
    have hind : (Iin P).index = Nat.card (VP P).V := rfl
    have eI : ↥(Iin P) ≃ ↥(LP P) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun y => ⟨⟨y.1, hLP_iso P y.2⟩, y.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have horth := (SP P).card_orth_mul_card (LP P)
    have hSP_card : Nat.card (SP P).V = d ^ (2 * st.m P) := by
      change Nat.card (LocZd d (st.m P)) = _
      rw [Nat.card_eq_fintype_card]; unfold LocZd
      rw [Fintype.card_prod, Fintype.card_fun]; simp [ZMod.card, pow_add, two_mul]
    rw [hind, Nat.card_congr eI] at hq
    rw [hSP_card] at horth
    calc Nat.card (VP P).V * (Nat.card ↥(LP P)) ^ 2
        = (Nat.card ↥(LP P) * Nat.card (VP P).V) * Nat.card ↥(LP P) := by ring
      _ = Nat.card ↥((SP P).orth (LP P)) * Nat.card ↥(LP P) := by rw [hq]
      _ = d ^ (2 * st.m P) := horth
  have hcard_L' : Nat.card ↥L' * (∏ P : Fin 7, Nat.card ↥(LP P)) = Nat.card ↥st.L := by
    have h1 := nat_card_eq_range_mul_ker mapL
    rw [Nat.card_congr eKer] at h1
    have hker_c : Nat.card (∀ P : Fin 7, ↥(LP P)) = ∏ P : Fin 7, Nat.card ↥(LP P) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      exact Finset.prod_congr rfl fun P _ => (Nat.card_eq_fintype_card).symm
    rw [hker_c] at h1
    exact h1.symm
  have hL'_sq : (Nat.card ↥L') ^ 2 = ∏ P : Fin 7, Nat.card (VP P).V := by
    have hP_pos : 0 < (∏ P : Fin 7, Nat.card ↥(LP P)) ^ 2 :=
      pow_pos (Finset.prod_pos fun P _ => Nat.card_pos) 2
    apply Nat.eq_of_mul_eq_mul_right hP_pos
    calc (Nat.card ↥L') ^ 2 * (∏ P : Fin 7, Nat.card ↥(LP P)) ^ 2
        = (Nat.card ↥L' * ∏ P : Fin 7, Nat.card ↥(LP P)) ^ 2 := (Nat.mul_pow _ _ _).symm
      _ = (Nat.card ↥st.L) ^ 2 := by rw [hcard_L']
      _ = (d ^ ∑ P : Fin 7, st.m P) ^ 2 := by rw [st.card_L]
      _ = ∏ P : Fin 7, d ^ (2 * st.m P) := by
          rw [← pow_mul, mul_comm _ 2, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
      _ = ∏ P : Fin 7, (Nat.card (VP P).V * (Nat.card ↥(LP P)) ^ 2) :=
          Finset.prod_congr rfl fun P _ => (hcard_VP P).symm
      _ = (∏ P : Fin 7, Nat.card (VP P).V) * (∏ P : Fin 7, (Nat.card ↥(LP P)) ^ 2) :=
          Finset.prod_mul_distrib
      _ = (∏ P : Fin 7, Nat.card (VP P).V) * (∏ P : Fin 7, Nat.card ↥(LP P)) ^ 2 := by
          rw [Finset.prod_pow]
  have hnorm : ∀ P : Fin 7, ∀ u ∈ L', (∀ Q : Fin 7, Q ≠ P → u Q = 0) → u P = 0 := by
    rintro P _ ⟨l, rfl⟩ h0
    have hmemQ : ∀ Q : Fin 7, Q ≠ P → l.1 Q ∈ LP Q := fun Q hQP =>
      (QuotientAddGroup.eq_zero_iff (N := Iin Q) ⟨l.1 Q, hL_in_orth l.1 l.2 Q⟩).mp (h0 Q hQP)
    have hsingle : l.1 P ∈ LP P := by
      change singleLoc P (l.1 P) ∈ st.L
      have hEq : singleLoc P (l.1 P) = l.1 - ∑ Q ∈ Finset.univ.erase P, singleLoc Q (l.1 Q) := by
        funext R
        rw [Pi.sub_apply, Finset.sum_apply]
        by_cases hRP : R = P
        · subst hRP
          have hsum0 : ∑ Q ∈ Finset.univ.erase R, singleLoc Q (l.1 Q) R = 0 :=
            Finset.sum_eq_zero fun Q hQ =>
              Pi.single_eq_of_ne (M := fun S => LocZd d (st.m S)) (Ne.symm (Finset.mem_erase.mp hQ).1) (l.1 Q)
          change Pi.single (M := fun S => LocZd d (st.m S)) R (l.1 R) R = _
          rw [Pi.single_eq_same, hsum0, sub_zero]
        · change Pi.single (M := fun S => LocZd d (st.m S)) P (l.1 P) R = _
          rw [Pi.single_eq_of_ne hRP, Finset.sum_eq_single R]
          · change 0 = l.1 R - Pi.single (M := fun S => LocZd d (st.m S)) R (l.1 R) R
            rw [Pi.single_eq_same, sub_self]
          · intro Q _ hQR
            exact Pi.single_eq_of_ne (M := fun S => LocZd d (st.m S)) (Ne.symm hQR) (l.1 Q)
          · intro hR; exact absurd (Finset.mem_erase.mpr ⟨hRP, Finset.mem_univ R⟩) hR
      rw [hEq]
      exact st.L.sub_mem l.2 (AddSubgroup.sum_mem _ fun Q hQ => hmemQ Q (Finset.mem_erase.mp hQ).1)
    exact (QuotientAddGroup.eq_zero_iff (N := Iin P) ⟨l.1 P, hL_in_orth l.1 l.2 P⟩).mpr hsingle
  let cst : CompressedStab7 d :=
    { V := VP, L := L', L_iso := hL'_iso, L_card := hL'_sq, normal_singletons := hnorm }
  refine ⟨cst, fun T => ?_⟩
  -- For every `T`, `|pr_T L| = |pr_T L'| * ∏_{P ∈ T} |LP P|`.
  let mapT : ↥(st.L.map (projCoords T)) →+ ↥(L'.map (projCoords T)) :=
    { toFun := fun v =>
        let l := Classical.choose (AddSubgroup.mem_map.mp v.2)
        have hl : l ∈ st.L ∧ projCoords T l = v.1 := Classical.choose_spec (AddSubgroup.mem_map.mp v.2)
        ⟨projCoords T (mapL ⟨l, hl.1⟩), AddSubgroup.mem_map.mpr ⟨mapL ⟨l, hl.1⟩, ⟨⟨l, hl.1⟩, rfl⟩, rfl⟩⟩
      map_zero' := by
        apply Subtype.ext; funext P
        have hmem0 := AddSubgroup.mem_map.mp (0 : ↥(st.L.map (projCoords T))).2
        have hl := Classical.choose_spec hmem0
        change (if P ∈ T then qP P ⟨Classical.choose hmem0 P, _⟩ else 0) = 0
        by_cases hP : P ∈ T
        · simp only [hP, ↓reduceIte]
          have h0 : Classical.choose hmem0 P = 0 := by
            have := congrFun hl.2 P; simpa [projCoords, hP] using this
          have hEq : (⟨Classical.choose hmem0 P, hL_in_orth _ hl.1 P⟩ :
              ↥((SP P).orth (LP P))) = 0 := Subtype.ext h0
          rw [hEq, map_zero]
        · simp only [hP, ↓reduceIte]
      map_add' := fun v1 v2 => by
        apply Subtype.ext; funext P
        have hm1 := AddSubgroup.mem_map.mp v1.2
        have hm2 := AddSubgroup.mem_map.mp v2.2
        have hm12 := AddSubgroup.mem_map.mp (v1 + v2).2
        have hl1 := Classical.choose_spec hm1
        have hl2 := Classical.choose_spec hm2
        have hl12 := Classical.choose_spec hm12
        change (if P ∈ T then qP P ⟨Classical.choose hm12 P, _⟩ else 0) =
               (if P ∈ T then qP P ⟨Classical.choose hm1 P, _⟩ else 0) +
               (if P ∈ T then qP P ⟨Classical.choose hm2 P, _⟩ else 0)
        by_cases hP : P ∈ T
        · simp only [hP, ↓reduceIte]
          have h1 := congrFun hl1.2 P; simp [projCoords, hP] at h1
          have h2 := congrFun hl2.2 P; simp [projCoords, hP] at h2
          have h12 := congrFun hl12.2 P; simp [projCoords, hP] at h12
          rw [← map_add]
          congr 1; apply Subtype.ext
          change Classical.choose hm12 P = Classical.choose hm1 P + Classical.choose hm2 P
          have hv12 : (v1 + v2).1 P = v1.1 P + v2.1 P := rfl
          exact h12.trans (hv12.trans (congrArg₂ (· + ·) h1.symm h2.symm))
        · simp only [hP, ↓reduceIte, add_zero] }
  have hmapT_surj : Function.Surjective mapT := by
    rintro ⟨w, hw⟩
    rcases AddSubgroup.mem_map.mp hw with ⟨_, ⟨l, rfl⟩, rfl⟩
    let v : ↥(st.L.map (projCoords T)) := ⟨projCoords T l.1, AddSubgroup.mem_map.mpr ⟨l.1, l.2, rfl⟩⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext; funext P
    have hmv := AddSubgroup.mem_map.mp v.2
    have hl := Classical.choose_spec hmv
    change (if P ∈ T then qP P ⟨Classical.choose hmv P, _⟩ else 0) =
           if P ∈ T then qP P ⟨l.1 P, _⟩ else 0
    by_cases hP : P ∈ T
    · simp only [hP, ↓reduceIte]
      have h1 := congrFun hl.2 P; simp [projCoords, hP, v] at h1
      congr 1; exact Subtype.ext h1
    · simp only [hP, ↓reduceIte]
  have eKerT : ↥mapT.ker ≃ (∀ P : ↥T, ↥(LP P.1)) :=
    { toFun := fun v P =>
        ⟨v.1.1 P.1, by
          have hmv := AddSubgroup.mem_map.mp v.1.2
          have hl := Classical.choose_spec hmv
          have h1 := congrFun hl.2 P.1; simp [projCoords, P.2] at h1
          have h0 := congrFun (congrArg Subtype.val v.2) P.1
          change (if P.1 ∈ T then qP P.1 ⟨Classical.choose hmv P.1, _⟩ else 0) = 0 at h0
          simp only [P.2, ↓reduceIte] at h0
          have hm : Classical.choose hmv P.1 ∈ LP P.1 :=
            (QuotientAddGroup.eq_zero_iff (N := Iin P.1) ⟨Classical.choose hmv P.1, hL_in_orth _ hl.1 P.1⟩).mp h0
          exact Eq.mp (congrArg (· ∈ LP P.1) h1) hm⟩
      invFun := fun f =>
        let l : ZdPhase d st.m := fun P => if h : P ∈ T then (f ⟨P, h⟩).1 else 0
        have hl : l ∈ st.L := by
          have hsum : l = ∑ P : ↥T, singleLoc P.1 (f P).1 := by
            funext Q; rw [Finset.sum_apply]
            by_cases hQT : Q ∈ T
            · simp only [l, hQT, ↓reduceDIte]
              rw [Finset.sum_eq_single ⟨Q, hQT⟩]
              · exact (Pi.single_eq_same (M := fun R => LocZd d (st.m R)) Q ((f ⟨Q, hQT⟩).1 : LocZd d (st.m Q))).symm
              · intro P _ hPQ
                exact Pi.single_eq_of_ne (M := fun R => LocZd d (st.m R)) (fun h => hPQ (Subtype.ext h.symm)) ((f P).1 : LocZd d (st.m P.1))
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [l, hQT, ↓reduceDIte]
              exact (Finset.sum_eq_zero fun P _ =>
                Pi.single_eq_of_ne (M := fun R => LocZd d (st.m R)) (fun h => by subst h; exact hQT P.2) ((f P).1 : LocZd d (st.m P.1))).symm
          rw [hsum]; exact AddSubgroup.sum_mem _ fun P _ => (f P).2
        have hproj : projCoords T l = l := by
          funext P; simp only [projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          split_ifs with h <;> simp [l, h]
        let v : ↥(st.L.map (projCoords T)) := ⟨l, AddSubgroup.mem_map.mpr ⟨l, hl, hproj⟩⟩
        ⟨v, by
          apply Subtype.ext; funext P
          have hmv := AddSubgroup.mem_map.mp v.2
          have hsp := Classical.choose_spec hmv
          change (if P ∈ T then qP P ⟨Classical.choose hmv P, _⟩ else 0) = 0
          by_cases hP : P ∈ T
          · simp only [hP, ↓reduceIte]
            have h1 := congrFun hsp.2 P; simp [projCoords, hP, v] at h1
            apply (QuotientAddGroup.eq_zero_iff (N := Iin P) ⟨Classical.choose hmv P, hL_in_orth _ hsp.1 P⟩).mpr
            change Classical.choose hmv P ∈ LP P
            have hfl : l P ∈ LP P := by simp only [l, hP, ↓reduceDIte]; exact (f ⟨P, hP⟩).2
            exact Eq.mp (congrArg (· ∈ LP P) h1.symm) hfl
          · simp only [hP, ↓reduceIte]⟩
      left_inv := fun v => by
        apply Subtype.ext; apply Subtype.ext; funext P
        rcases AddSubgroup.mem_map.mp v.1.2 with ⟨l, _, hle⟩
        by_cases hP : P ∈ T
        · simp [hP]
        · simp only [hP, ↓reduceDIte]; rw [← hle]; simp [projCoords, hP]
      right_inv := fun f => by funext P; apply Subtype.ext; simp [P.2] }
  have hcard_T := nat_card_eq_range_mul_ker mapT
  have hrangeT : Nat.card ↥mapT.range = Nat.card ↥(L'.map (projCoords T)) := by
    have e : ↥mapT.range ≃ ↥(L'.map (projCoords T)) :=
      { toFun := Subtype.val, invFun := fun w => ⟨w, hmapT_surj w⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Nat.card_congr e
  have hkerT_c : Nat.card (∀ P : ↥T, ↥(LP P.1)) = ∏ P ∈ T, Nat.card ↥(LP P) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi,
        Finset.prod_coe_sort (s := T) (f := fun P => Fintype.card ↥(LP P))]
    exact Finset.prod_congr rfl fun P _ => (Nat.card_eq_fintype_card).symm
  rw [hrangeT, Nat.card_congr eKerT, hkerT_c] at hcard_T
  -- Take logs and cancel `∑_{P ∈ T} log |LP P|`.
  have hlog_pr : subgroupRank (st.L.map (projCoords T)) =
      subgroupRank (L'.map (projCoords T)) + ∑ P ∈ T, Real.log (Nat.card ↥(LP P)) := by
    unfold subgroupRank
    have hcast : (Nat.card ↥(st.L.map (projCoords T)) : ℝ) =
        (Nat.card ↥(L'.map (projCoords T)) : ℝ) * ∏ P ∈ T, (Nat.card ↥(LP P) : ℝ) := by
      exact_mod_cast hcard_T
    rw [hcast,
        Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _))
          (Finset.prod_ne_zero_iff.mpr fun P _ => ne_of_gt (nat_card_subgroup_cast_pos (LP P))),
        Real.log_prod fun P _ => ne_of_gt (nat_card_subgroup_cast_pos (LP P))]
  have hlog_V : ∀ P ∈ T, cst.sLoc P + Real.log (Nat.card ↥(LP P)) = (st.m P : ℝ) * Real.log d := by
    intro P _
    have hcast : (Nat.card (VP P).V : ℝ) * (Nat.card ↥(LP P) : ℝ) ^ 2 = (d : ℝ) ^ (2 * st.m P) := by
      exact_mod_cast hcard_VP P
    have hlog := congrArg Real.log hcast
    rw [Real.log_mul (ne_of_gt (Nat.cast_pos.mpr Nat.card_pos))
          (pow_ne_zero 2 (ne_of_gt (nat_card_subgroup_cast_pos (LP P)))),
        Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    change (1 / 2 : ℝ) * Real.log (Nat.card (VP P).V) + Real.log (Nat.card ↥(LP P)) =
      (st.m P : ℝ) * Real.log d
    linarith
  have hsum_V : (∑ P ∈ T, cst.sLoc P) + (∑ P ∈ T, Real.log (Nat.card ↥(LP P))) =
      (∑ P ∈ T, st.m P : ℝ) * Real.log d := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hlog_V, ← Finset.sum_mul]
  unfold CompressedStab7.entropy ZdStabState.entropy
  dsimp only [cst]
  unfold subgroupRank at hlog_pr ⊢
  linarith

/-- The `𝒰_Z` linear functional of M1 Theorem 6 (`appF2_reverse.tex` L113). -/
def uZ7 (S : Finset (Fin 7) → ℝ) : ℝ :=
  S {6} + (S {0, 5, 6} - S {0, 5}) + (S {1, 4, 6} - S {1, 4}) + (S {2, 3, 6} - S {2, 3})

/-- **M1 Theorem 6 Inequality (`f^(a) = f_12 + (1 - 1/a) U_Z ≥ 0` on `Stab_6(Z_{2^a})`)**:
For every `a ≥ 1` and every `Z_{2^a}` stabilizer state `st` on 7 systems (`6` parties + purifier `Z = 6`),
`0 ≤ evalSparse7 form_f12 st.entropy + (1 - 1 / a) * uZ7 st.entropy`. -/
theorem thm6_f_a_valid {a : ℕ} (ha : 1 ≤ a) (st : ZdStabState (2 ^ a) 7) :
    0 ≤ evalSparse7 form_f12 st.entropy + (1 - 1 / (a : ℝ)) * uZ7 st.entropy := by
  classical
  rcases compressZdStab7 st with ⟨cst, hcent⟩
  have hS : cst.entropy = st.entropy := funext hcent
  rw [← hS]
  let _ : Fintype (↥cst.DGlobal ⧸ cst.ΛInD) := Fintype.ofFinite _
  have hExpQ : ∀ x : ↥cst.DGlobal ⧸ cst.ΛInD, (2 ^ a) • x = 0 := by
    intro x
    rcases QuotientAddGroup.mk'_surjective cst.ΛInD x with ⟨y, rfl⟩
    rw [← map_nsmul]
    have hy0 : (2 ^ a) • y = 0 := Subtype.ext (funext fun P => (cst.V P).hExp (y.1 P))
    rw [hy0, map_zero]
  let A : Fin 3 → AddSubgroup (↥cst.DGlobal ⧸ cst.ΛInD) := ![cst.RSub 0, cst.RSub 1, cst.RSub 2]
  let B : Fin 3 → AddSubgroup (↥cst.DGlobal ⧸ cst.ΛInD) := ![cst.RSub 5, cst.RSub 4, cst.RSub 3]
  have hLA := lemma6_6_LA_exp (t := 2) ha hExpQ A B (cst.RSub 6)
  dsimp only at hLA
  -- Rewrite every subgroup rank in `hLA` via `cst.lemma6_5_dual_abelian`.
  have hAall : Finset.univ.sup A = subsum cst.RSub {0, 1, 2} := by
    unfold subsum
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [hu]; simp [A, Finset.sup_insert, Finset.sup_singleton]
  have hBall : Finset.univ.sup B = subsum cst.RSub {3, 4, 5} := by
    unfold subsum
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [hu]; simp [B, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
  have hAne0 : (Finset.univ.erase (0 : Fin 3)).sup A = subsum cst.RSub {1, 2} := by
    have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [he]; unfold subsum; simp [A, Finset.sup_insert, Finset.sup_singleton]
  have hAne1 : (Finset.univ.erase (1 : Fin 3)).sup A = subsum cst.RSub {0, 2} := by
    have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    rw [he]; unfold subsum; simp [A, Finset.sup_insert, Finset.sup_singleton]
  have hAne2 : (Finset.univ.erase (2 : Fin 3)).sup A = subsum cst.RSub {0, 1} := by
    have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [he]; unfold subsum; simp [A, Finset.sup_insert, Finset.sup_singleton]
  have hsumA : ∑ i : Fin 3, subgroupRank (A i) =
      subgroupRank (subsum cst.RSub {0}) + subgroupRank (subsum cst.RSub {1}) +
      subgroupRank (subsum cst.RSub {2}) := by
    rw [Fin.sum_univ_three]; simp [A, subsum]
  have hsum_ζη :
      ∑ i : Fin 3, ((subgroupRank (B i ⊔ (Finset.univ.erase i).sup A) - subgroupRank ((Finset.univ.erase i).sup A)) +
        (subgroupRank (B i ⊔ A i ⊔ cst.RSub 6) - subgroupRank (A i ⊔ cst.RSub 6))) =
      ((subgroupRank (subsum cst.RSub {1, 2, 5}) - subgroupRank (subsum cst.RSub {1, 2})) +
       (subgroupRank (subsum cst.RSub {0, 5, 6}) - subgroupRank (subsum cst.RSub {0, 6}))) +
      ((subgroupRank (subsum cst.RSub {0, 2, 4}) - subgroupRank (subsum cst.RSub {0, 2})) +
       (subgroupRank (subsum cst.RSub {1, 4, 6}) - subgroupRank (subsum cst.RSub {1, 6}))) +
      ((subgroupRank (subsum cst.RSub {0, 1, 3}) - subgroupRank (subsum cst.RSub {0, 1})) +
       (subgroupRank (subsum cst.RSub {2, 3, 6}) - subgroupRank (subsum cst.RSub {2, 6}))) := by
    rw [Fin.sum_univ_three, hAne0, hAne1, hAne2]
    have e1 : B 0 ⊔ subsum cst.RSub {1, 2} = subsum cst.RSub {1, 2, 5} := by
      unfold subsum; simp [B, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
    have e2 : B 0 ⊔ A 0 ⊔ cst.RSub 6 = subsum cst.RSub {0, 5, 6} := by
      unfold subsum; simp [A, B, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
    have e3 : A 0 ⊔ cst.RSub 6 = subsum cst.RSub {0, 6} := by
      unfold subsum; simp [A, Finset.sup_insert, Finset.sup_singleton]
    have e4 : B 1 ⊔ subsum cst.RSub {0, 2} = subsum cst.RSub {0, 2, 4} := by
      unfold subsum; simp [B, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
    have e5 : B 1 ⊔ A 1 ⊔ cst.RSub 6 = subsum cst.RSub {1, 4, 6} := by
      unfold subsum; simp [A, B, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
    have e6 : A 1 ⊔ cst.RSub 6 = subsum cst.RSub {1, 6} := by
      unfold subsum; simp [A, Finset.sup_insert, Finset.sup_singleton]
    have e7 : B 2 ⊔ subsum cst.RSub {0, 1} = subsum cst.RSub {0, 1, 3} := by
      unfold subsum; simp [B, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
    have e8 : B 2 ⊔ A 2 ⊔ cst.RSub 6 = subsum cst.RSub {2, 3, 6} := by
      unfold subsum; simp [A, B, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
    have e9 : A 2 ⊔ cst.RSub 6 = subsum cst.RSub {2, 6} := by
      unfold subsum; simp [A, Finset.sup_insert, Finset.sup_singleton]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  have hC_sup : cst.RSub 6 ⊔ subsum cst.RSub {0, 1, 2} = subsum cst.RSub {0, 1, 2, 6} := by
    unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
  have hR6 : cst.RSub 6 = subsum cst.RSub {6} := by unfold subsum; simp
  rw [hAall, hBall, hsumA, hsum_ζη, hC_sup, hR6] at hLA
  simp_rw [cst.lemma6_5_dual_abelian] at hLA
  have h63 := cst.lemma6_3_points_abelian
  have h64 := cst.lemma6_4_supports_abelian
  have hz0 : cst.zRank {0} = 0 := by
    have hle := h64.1 {0}
    have hk0 : cst.kRank {0} = 0 := by
      have := (cst.kRank_eq_and_purity {0}).1; rw [cst.entropy_singleton 0, Finset.sum_singleton] at this; linarith
    have hnn : 0 ≤ cst.zRank {0} := subgroupRank_nonneg _
    linarith
  have hz1 : cst.zRank {1} = 0 := by
    have hle := h64.1 {1}
    have hk0 : cst.kRank {1} = 0 := by
      have := (cst.kRank_eq_and_purity {1}).1; rw [cst.entropy_singleton 1, Finset.sum_singleton] at this; linarith
    have hnn : 0 ≤ cst.zRank {1} := subgroupRank_nonneg _
    linarith
  have hz2 : cst.zRank {2} = 0 := by
    have hle := h64.1 {2}
    have hk0 : cst.kRank {2} = 0 := by
      have := (cst.kRank_eq_and_purity {2}).1; rw [cst.entropy_singleton 2, Finset.sum_singleton] at this; linarith
    have hnn : 0 ≤ cst.zRank {2} := subgroupRank_nonneg _
    linarith
  have hz6 : cst.zRank {6} = 0 := by
    have hle := h64.1 {6}
    have hk0 : cst.kRank {6} = 0 := by
      have := (cst.kRank_eq_and_purity {6}).1; rw [cst.entropy_singleton 6, Finset.sum_singleton] at this; linarith
    have hnn : 0 ≤ cst.zRank {6} := subgroupRank_nonneg _
    linarith
  have hcoeff_nn : (0 : ℝ) ≤ 1 - 1 / (a : ℝ) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hinv : 1 / (a : ℝ) ≤ 1 := (div_le_one ha_pos).mpr ha1
    linarith
  have hDZ_mul : (1 - 1 / (a : ℝ)) * cst.ΔRank 6 ≤
      (1 - 1 / (a : ℝ)) * (4 * cst.sLoc 6 - (cst.kRank {0, 5, 6} - cst.kRank {0, 5}) -
        (cst.kRank {1, 4, 6} - cst.kRank {1, 4}) - (cst.kRank {2, 3, 6} - cst.kRank {2, 3})) :=
    mul_le_mul_of_nonneg_left h63.1 hcoeff_nn
  have hDZ := h63.1
  have hDW := h63.2.1
  have hDX := h63.2.2.1
  have hDY := h63.2.2.2
  have zWXY := h64.1 {3, 4, 5}
  have zABC := h64.1 {0, 1, 2}
  have zAB := h64.1 {0, 1}
  have zAC := h64.1 {0, 2}
  have zBC := h64.1 {1, 2}
  have zAZ := h64.1 {0, 6}
  have zBZ := h64.1 {1, 6}
  have zCZ := h64.1 {2, 6}
  have hABCZ := h64.2.2
  have hl1 := h64.2.1.1
  have hl2 := h64.2.1.2.1
  have hl3 := h64.2.1.2.2.1
  have hl4 := h64.2.1.2.2.2.1
  have hl5 := h64.2.1.2.2.2.2.1
  have hl6 := h64.2.1.2.2.2.2.2
  -- Purity identities for subsets containing `Z = 6`.
  have hp_Z   : cst.entropy {6}       = cst.entropy {0, 1, 2, 3, 4, 5} := by
    have : Finset.univ \ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) = {6} := by decide
    rw [← this, (cst.kRank_eq_and_purity _).2]
  have hp_AZ  : cst.entropy {0, 6}    = cst.entropy {1, 2, 3, 4, 5} := by
    have : Finset.univ \ ({1, 2, 3, 4, 5} : Finset (Fin 7)) = {0, 6} := by decide
    rw [← this, (cst.kRank_eq_and_purity _).2]
  have hp_BZ  : cst.entropy {1, 6}    = cst.entropy {0, 2, 3, 4, 5} := by
    have : Finset.univ \ ({0, 2, 3, 4, 5} : Finset (Fin 7)) = {1, 6} := by decide
    rw [← this, (cst.kRank_eq_and_purity _).2]
  have hp_CZ  : cst.entropy {2, 6}    = cst.entropy {0, 1, 3, 4, 5} := by
    have : Finset.univ \ ({0, 1, 3, 4, 5} : Finset (Fin 7)) = {2, 6} := by decide
    rw [← this, (cst.kRank_eq_and_purity _).2]
  have hp_WZ  : cst.entropy {3, 6}    = cst.entropy {0, 1, 2, 4, 5} := by
    have : Finset.univ \ ({0, 1, 2, 4, 5} : Finset (Fin 7)) = {3, 6} := by decide
    rw [← this, (cst.kRank_eq_and_purity _).2]
  have hp_XZ  : cst.entropy {4, 6}    = cst.entropy {0, 1, 2, 3, 5} := by
    have : Finset.univ \ ({0, 1, 2, 3, 5} : Finset (Fin 7)) = {4, 6} := by decide
    rw [← this, (cst.kRank_eq_and_purity _).2]
  have hp_YZ  : cst.entropy {5, 6}    = cst.entropy {0, 1, 2, 3, 4} := by
    have : Finset.univ \ ({0, 1, 2, 3, 4} : Finset (Fin 7)) = {5, 6} := by decide
    rw [← this, (cst.kRank_eq_and_purity _).2]
  have hp_AYZ : cst.entropy {0, 5, 6} = cst.entropy {1, 2, 3, 4} := by
    have : Finset.univ \ ({1, 2, 3, 4} : Finset (Fin 7)) = {0, 5, 6} := by decide
    rw [← this, (cst.kRank_eq_and_purity _).2]
  have hp_BXZ : cst.entropy {1, 4, 6} = cst.entropy {0, 2, 3, 5} := by
    have : Finset.univ \ ({0, 2, 3, 5} : Finset (Fin 7)) = {1, 4, 6} := by decide
    rw [← this, (cst.kRank_eq_and_purity _).2]
  have hp_CWZ : cst.entropy {2, 3, 6} = cst.entropy {0, 1, 4, 5} := by
    have : Finset.univ \ ({0, 1, 4, 5} : Finset (Fin 7)) = {2, 3, 6} := by decide
    rw [← this, (cst.kRank_eq_and_purity _).2]
  have hs0 := cst.entropy_singleton 0
  have hs1 := cst.entropy_singleton 1
  have hs2 := cst.entropy_singleton 2
  have hs3 := cst.entropy_singleton 3
  have hs6 := cst.entropy_singleton 6
  have hk_def : ∀ T : Finset (Fin 7), cst.kRank T = (∑ P ∈ T, cst.sLoc P) - cst.entropy T :=
    fun T => (cst.kRank_eq_and_purity T).1
  have huZ_eq : 4 * cst.sLoc 6 - (cst.kRank {0, 5, 6} - cst.kRank {0, 5}) -
      (cst.kRank {1, 4, 6} - cst.kRank {1, 4}) - (cst.kRank {2, 3, 6} - cst.kRank {2, 3}) =
      uZ7 cst.entropy := by
    unfold uZ7
    simp only [hk_def, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    linarith [hs6]
  rw [huZ_eq] at hDZ_mul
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
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, hz0, hz1, hz2, hz6, hl1, hl2, hl3, hl4, hl5, hl6] at hLA
  simp only [hk_def, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, hp_AZ, hp_BZ, hp_CZ, hp_WZ, hp_XZ, hp_YZ,
    hp_AYZ, hp_BXZ, hp_CWZ] at hLA hDZ hDW hDX hDY hABCZ zWXY zABC zAB zAC zBC zAZ zBZ zCZ
  push_cast at hLA ⊢
  linarith

end CompressedStab7Sec

/-! ## 3. Seven-Point `S^(d)` CSS Witness, Theorem 3, and Theorem 6 -/

section SevenPointAndTheorems

theorem maskToFinset7_finsetToMask7 (T : Finset (Fin 7)) :
    maskToFinset7 (finsetToMask7 T) = T := by
  let f : Fin 128 → Finset (Fin 7) := fun m => maskToFinset7 m.val
  have hf_inj : Function.Injective f := by
    intro m1 m2 h
    have h1 := congrArg finsetToMask7 h
    dsimp only [f] at h1
    rw [finsetToMask7_maskToFinset7 m1.val m1.isLt, finsetToMask7_maskToFinset7 m2.val m2.isLt] at h1
    exact Fin.ext h1
  have hcard : Fintype.card (Fin 128) = Fintype.card (Finset (Fin 7)) := by simp
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩ |>.2
  rcases hf_surj T with ⟨m, rfl⟩
  dsimp only [f]
  rw [finsetToMask7_maskToFinset7 m.val m.isLt]

private theorem card_zmod_two_nsmul_ker (d : ℕ) [NeZero d] :
    Nat.card {c : ZMod d // (2 : ℕ) • c = 0} = Nat.gcd 2 d := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let g := Nat.gcd 2 d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right 2 hd_pos
  have hg_dvd_2 : g ∣ 2 := Nat.gcd_dvd_left 2 d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right 2 d
  let q := d / g
  have hdq : g * q = d := Nat.mul_div_cancel' hg_dvd_d
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
  have hcop : Nat.Coprime (2 / g) q := by
    have h2' : 2 = g * (2 / g) := (Nat.mul_div_cancel' hg_dvd_2).symm
    have hgcd := Nat.gcd_mul_left g (2 / g) q
    rw [← h2', hdq] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos ((mul_one g).trans hgcd).symm
  have hiff : ∀ c : ZMod d, (2 : ℕ) • c = 0 ↔ q ∣ c.val := by
    intro c
    rw [nsmul_eq_mul]
    have hEq : (((2 : ℕ) : ZMod d) * c = 0) ↔ d ∣ 2 * c.val := by
      have hcast : ((2 : ℕ) : ZMod d) * c = ((2 * c.val : ℕ) : ZMod d) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.natCast_eq_zero_iff]
    rw [hEq]
    have h2' : 2 = g * (2 / g) := (Nat.mul_div_cancel' hg_dvd_2).symm
    constructor
    · intro hdvd
      have hd1 : g * q ∣ g * (2 / g) * c.val := by
        have h1 : g * q ∣ 2 * c.val := hdq.symm ▸ hdvd
        rwa [h2'] at h1
      rw [mul_assoc] at hd1
      exact hcop.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg_pos.ne').mp hd1)
    · rintro ⟨k, hk⟩
      have h1 : g * q ∣ g * (2 / g) * (q * k) := ⟨(2 / g) * k, by ring⟩
      rw [← hk, ← h2', hdq] at h1
      exact h1
  let e : {c : ZMod d // (2 : ℕ) • c = 0} ≃ Fin g :=
    { toFun := fun c => ⟨c.1.val / q, by
        have hlt : c.1.val < g * q := hdq.symm ▸ c.1.val_lt
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      invFun := fun j => ⟨((j.1 * q : ℕ) : ZMod d), (hiff _).mpr (by
        have hlt : j.1 * q < d := by rw [← hdq]; exact Nat.mul_lt_mul_of_pos_right j.2 hq_pos
        rw [ZMod.val_natCast_of_lt hlt]; exact dvd_mul_left q j.1)⟩
      left_inv := fun c => by
        apply Subtype.ext
        have hdvd : q ∣ c.1.val := (hiff c.1).mp c.2
        change (((c.1.val / q * q : ℕ) : ZMod d)) = c.1
        rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]
      right_inv := fun j => by
        apply Fin.ext
        have hlt : j.1 * q < d := by rw [← hdq]; exact Nat.mul_lt_mul_of_pos_right j.2 hq_pos
        change (((j.1 * q : ℕ) : ZMod d)).val / q = j.1
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hq_pos] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Generator map `(u, v, w) ↦ (u, v, w, u+v, u+w, v+w, u+v+w)` for the 7-point simplex/color code
over `ZMod d` (`A=0, B=1, C=2, W=3, X=4, Y=5, Z=6`). -/
def sevenPointEnc (d : ℕ) : (ZMod d × ZMod d × ZMod d) →+ CodeSpace d (fun _ : Fin 7 => 1) where
  toFun p i _ :=
    match i.1 with
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2
    | 3 => p.1 + p.2.1
    | 4 => p.1 + p.2.2
    | 5 => p.2.1 + p.2.2
    | _ => p.1 + p.2.1 + p.2.2
  map_zero' := by funext i j; fin_cases i <;> simp
  map_add' p q := by
    funext i j
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change p.1 + q.1 + (p.2.1 + q.2.1) = (p.1 + p.2.1) + (q.1 + q.2.1); ring
    · change p.1 + q.1 + (p.2.2 + q.2.2) = (p.1 + p.2.2) + (q.1 + q.2.2); ring
    · change p.2.1 + q.2.1 + (p.2.2 + q.2.2) = (p.2.1 + p.2.2) + (q.2.1 + q.2.2); ring
    · change p.1 + q.1 + (p.2.1 + q.2.1) + (p.2.2 + q.2.2) = (p.1 + p.2.1 + p.2.2) + (q.1 + q.2.1 + q.2.2); ring

/-- The 7-point simplex/color code `C^(d) ≤ (ZMod d)^7`. -/
def sevenPointCode (d : ℕ) : AddSubgroup (CodeSpace d (fun _ : Fin 7 => 1)) :=
  (sevenPointEnc d).range

/-- The 7-qudit CSS state `S^(d)` of M1 Theorem 3 (`thm:reverse`). -/
noncomputable def sevenPointCSSState (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ZdStabState d 7 :=
  cssStabState hd (sevenPointCode d)

/-- Exact integer coordinates of the 7 nonzero points of `{0,1}^3` (`A..Z = 0..6`). -/
private def pt7Int : Fin 7 → Fin 3 → Int
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0]
  | ⟨2, _⟩ => ![0, 0, 1]
  | ⟨3, _⟩ => ![1, 1, 0]
  | ⟨4, _⟩ => ![1, 0, 1]
  | ⟨5, _⟩ => ![0, 1, 1]
  | ⟨6, _⟩ => ![1, 1, 1]

private def pt7Det3 (c0 c1 c2 : Fin 7) : Int :=
  pt7Int c0 0 * (pt7Int c1 1 * pt7Int c2 2 - pt7Int c1 2 * pt7Int c2 1) -
  pt7Int c0 1 * (pt7Int c1 0 * pt7Int c2 2 - pt7Int c1 2 * pt7Int c2 0) +
  pt7Int c0 2 * (pt7Int c1 0 * pt7Int c2 1 - pt7Int c1 1 * pt7Int c2 0)

private def pt7Inv3 (c0 c1 c2 : Fin 7) (r k : Fin 3) : Int :=
  let s := pt7Det3 c0 c1 c2
  let m : Fin 3 → Fin 3 → Int := ![pt7Int c0, pt7Int c1, pt7Int c2]
  let r1 : Fin 3 := ⟨(r.1 + 1) % 3, by omega⟩
  let r2 : Fin 3 := ⟨(r.1 + 2) % 3, by omega⟩
  let k1 : Fin 3 := ⟨(k.1 + 1) % 3, by omega⟩
  let k2 : Fin 3 := ⟨(k.1 + 2) % 3, by omega⟩
  s * (m k1 r1 * m k2 r2 - m k1 r2 * m k2 r1)

private def maskBit7 (m : Nat) (i : Fin 7) : Bool := ((m >>> i.val) % 2) == 1

private def pt7VecEq (f g : Fin 3 → Int) : Bool :=
  (f 0 == g 0) && (f 1 == g 1) && (f 2 == g 2)

private def checkRank2Pair7 (m : Nat) (a b : Fin 7) : Bool :=
  maskBit7 m a && maskBit7 m b && (a != b) &&
  (List.finRange 7).all fun c =>
    !maskBit7 m c || (c == a) || (c == b) ||
      pt7VecEq (pt7Int c) (fun k => pt7Int a k + pt7Int b k) ||
      pt7VecEq (pt7Int c) (fun k => pt7Int a k - pt7Int b k) ||
      pt7VecEq (pt7Int c) (fun k => pt7Int b k - pt7Int a k)

private def hasRank2Pair7 (m : Nat) : Bool :=
  (List.finRange 7).any fun a => (List.finRange 7).any fun b => checkRank2Pair7 m a b

private def checkUnimodTriple7 (m : Nat) (c0 c1 c2 : Fin 7) : Bool :=
  maskBit7 m c0 && maskBit7 m c1 && maskBit7 m c2 &&
  (List.finRange 3).all fun r =>
    (List.finRange 3).all fun k =>
      (pt7Inv3 c0 c1 c2 r 0 * pt7Int c0 k + pt7Inv3 c0 c1 c2 r 1 * pt7Int c1 k +
        pt7Inv3 c0 c1 c2 r 2 * pt7Int c2 k) == (if r == k then 1 else 0)

private def hasUnimodTriple7 (m : Nat) : Bool :=
  (List.finRange 7).any fun c0 =>
    (List.finRange 7).any fun c1 =>
      (List.finRange 7).any fun c2 => checkUnimodTriple7 m c0 c1 c2

private theorem all_rk2_have_pair7 :
    ∀ m : Fin 128, (BVec.get rNonFanoBVec m.val).toNat = 2 → hasRank2Pair7 m.val = true := by
  decide

private theorem all_rk3_have_unimod7 :
    ∀ m : Fin 128, (BVec.get rNonFanoBVec m.val).toNat = 3 → m.val ≠ 56 →
      hasUnimodTriple7 m.val = true := by
  decide

private theorem sevenPointEnc_eq_dot (d : ℕ) (p : ZMod d × ZMod d × ZMod d) (i : Fin 7) (j : Fin 1) :
    sevenPointEnc d p i j =
      (pt7Int i 0 : ZMod d) * p.1 + (pt7Int i 1 : ZMod d) * p.2.1 + (pt7Int i 2 : ZMod d) * p.2.2 := by
  fin_cases i <;> simp [sevenPointEnc, pt7Int]

private theorem sevenPoint_pair_surj (d : ℕ) (a b : Fin 7) (hab : a ≠ b) (x y : ZMod d) :
    ∃ p : ZMod d × ZMod d × ZMod d,
      sevenPointEnc d p a 0 = x ∧ sevenPointEnc d p b 0 = y := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  · exact ⟨(x, y, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, 0, y), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, y - x, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, 0, y - x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, y, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, y - x, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, x, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(0, x, y), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y - x, x, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, x, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(0, x, y - x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y - x, x, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, 0, x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(0, y, x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, 0, x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y - x, 0, x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(0, y - x, x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y - x, 0, x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, x - y, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x - y, y, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, 0, y), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, 0, y - x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, 0, y), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, 0, y - x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, 0, x - y), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, y, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x - y, 0, y), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, y - x, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, y, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x, y - x, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, x, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(0, y, x - y), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(0, x - y, y), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, 0, x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y - x, 0, x), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y - x, x, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, x - y, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x - y, y, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x - y, 0, y), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, 0, x - y), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(y, x - y, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩
  · exact ⟨(x - y, y, 0), by simp [sevenPointEnc], by simp [sevenPointEnc]⟩

/-- Exact `2 × 2` unimodular witness for rank-2 subsets `T` (`|T| = 2` or one of the 6 non-Fano lines). -/
private theorem sevenPoint_proj_card (d : ℕ) [NeZero d] (T : Finset (Fin 7)) :
    Nat.card ↥((sevenPointCode d).map (projCode T)) =
      if T = {3, 4, 5} then (d ^ 3) / Nat.gcd 2 d
      else d ^ (BVec.get rNonFanoBVec (finsetToMask7 T)).toNat := by
  classical
  let φT : (ZMod d × ZMod d × ZMod d) →+ CodeSpace d (fun _ : Fin 7 => 1) :=
    (projCode T).comp (sevenPointEnc d)
  have hrange : φT.range = (sevenPointCode d).map (projCode T) := by
    ext v
    simp only [φT, sevenPointCode, AddMonoidHom.mem_range, AddSubgroup.mem_map,
      AddMonoidHom.comp_apply]
    exact ⟨fun ⟨p, hp⟩ => ⟨sevenPointEnc d p, ⟨p, rfl⟩, hp⟩,
           fun ⟨_, ⟨p, rfl⟩, hp⟩ => ⟨p, hp⟩⟩
  rw [← hrange]
  by_cases hWXY : T = {3, 4, 5}
  · subst hWXY
    simp only [↓reduceIte]
    have hcard := nat_card_eq_range_mul_ker φT
    have hdom : Nat.card (ZMod d × ZMod d × ZMod d) = d ^ 3 := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]; ring
    have eKer : ↥φT.ker ≃ {c : ZMod d // (2 : ℕ) • c = 0} :=
      { toFun := fun p => ⟨p.1.1, by
          have h3 : p.1.1 + p.1.2.1 = 0 := by
            have := congrFun (congrFun p.2 3) 0; simpa [φT, projCode, projCoords, sevenPointEnc] using this
          have h4 : p.1.1 + p.1.2.2 = 0 := by
            have := congrFun (congrFun p.2 4) 0; simpa [φT, projCode, projCoords, sevenPointEnc] using this
          have h5 : p.1.2.1 + p.1.2.2 = 0 := by
            have := congrFun (congrFun p.2 5) 0; simpa [φT, projCode, projCoords, sevenPointEnc] using this
          have h2 : p.1.1 + p.1.1 = 0 := by
            calc p.1.1 + p.1.1 = (p.1.1 + p.1.2.1) + (p.1.1 + p.1.2.2) - (p.1.2.1 + p.1.2.2) := by ring
              _ = 0 + 0 - 0 := by rw [h3, h4, h5]
              _ = 0 := by ring
          rw [two_nsmul]; exact h2⟩
        invFun := fun c => ⟨(c.1, -c.1, -c.1), by
          funext i j
          show (if i ∈ ({3, 4, 5} : Finset (Fin 7)) then sevenPointEnc d (c.1, -c.1, -c.1) i else 0) j = 0
          have h2 : c.1 + c.1 = 0 := by rw [← two_nsmul]; exact c.2
          fin_cases i <;> simp [sevenPointEnc]
          calc -c.1 + -c.1 = -(c.1 + c.1) := by ring
            _ = 0 := by rw [h2, neg_zero]⟩
        left_inv := fun p => by
          apply Subtype.ext
          have h3 : p.1.1 + p.1.2.1 = 0 := by
            have := congrFun (congrFun p.2 3) 0; simpa [φT, projCode, projCoords, sevenPointEnc] using this
          have h4 : p.1.1 + p.1.2.2 = 0 := by
            have := congrFun (congrFun p.2 4) 0; simpa [φT, projCode, projCoords, sevenPointEnc] using this
          refine Prod.ext rfl (Prod.ext (eq_neg_of_add_eq_zero_right h3).symm
            (eq_neg_of_add_eq_zero_right h4).symm)
        right_inv := fun _ => rfl }
    rw [hdom, Nat.card_congr eKer, card_zmod_two_nsmul_ker] at hcard
    have hg_pos : 0 < Nat.gcd 2 d := Nat.gcd_pos_of_pos_right 2 (Nat.pos_of_ne_zero (NeZero.ne d))
    have hg_dvd : Nat.gcd 2 d ∣ d ^ 3 := (Nat.gcd_dvd_right 2 d).trans (dvd_pow_self d (by decide))
    exact Nat.eq_of_mul_eq_mul_right hg_pos (hcard.symm.trans (Nat.div_mul_cancel hg_dvd).symm)
  · simp only [hWXY, ↓reduceIte]
    -- Helper: if `c0, c1, c2 ∈ T` has integer inverse, `φT` is injective, hence `|im φT| = d^3`.
    have hinj3 : ∀ (c0 c1 c2 : Fin 7) (inv : Fin 3 → Fin 3 → Int),
        c0 ∈ T → c1 ∈ T → c2 ∈ T →
        (∀ r k : Fin 3, inv r 0 * pt7Int c0 k + inv r 1 * pt7Int c1 k + inv r 2 * pt7Int c2 k =
          if r = k then 1 else 0) →
        Nat.card ↥φT.range = d ^ 3 := by
      intro c0 c1 c2 inv hc0 hc1 hc2 hinv
      have hinj : Function.Injective φT := by
        intro p q hpq
        have hsub : φT (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        suffices p - q = 0 from sub_eq_zero.mp this
        set x := p - q
        have hv : ∀ c ∈ T, (pt7Int c 0 : ZMod d) * x.1 + (pt7Int c 1 : ZMod d) * x.2.1 +
            (pt7Int c 2 : ZMod d) * x.2.2 = 0 := fun c hc => by
          have h1 := congrFun (congrFun hsub c) 0
          simp only [φT, AddMonoidHom.comp_apply, projCode, projCoords, AddMonoidHom.coe_mk,
            ZeroHom.coe_mk, hc, ↓reduceIte, Pi.zero_apply] at h1
          rwa [sevenPointEnc_eq_dot] at h1
        have hcoord : ∀ r : Fin 3,
            (if r = 0 then x.1 else if r = 1 then x.2.1 else x.2.2) = 0 := by
          intro r
          have h0 : (inv r 0 : ZMod d) * ((pt7Int c0 0 : ZMod d) * x.1 + (pt7Int c0 1 : ZMod d) * x.2.1 + (pt7Int c0 2 : ZMod d) * x.2.2) +
                    (inv r 1 : ZMod d) * ((pt7Int c1 0 : ZMod d) * x.1 + (pt7Int c1 1 : ZMod d) * x.2.1 + (pt7Int c1 2 : ZMod d) * x.2.2) +
                    (inv r 2 : ZMod d) * ((pt7Int c2 0 : ZMod d) * x.1 + (pt7Int c2 1 : ZMod d) * x.2.1 + (pt7Int c2 2 : ZMod d) * x.2.2) = 0 := by
            rw [hv c0 hc0, hv c1 hc1, hv c2 hc2]; ring
          have hc' : ∀ k : Fin 3, ((inv r 0 : ZMod d) * (pt7Int c0 k : ZMod d) +
              (inv r 1 : ZMod d) * (pt7Int c1 k : ZMod d) +
              (inv r 2 : ZMod d) * (pt7Int c2 k : ZMod d)) = if r = k then 1 else 0 := by
            intro k
            have hk := congrArg (Int.cast (R := ZMod d)) (hinv r k)
            push_cast at hk
            split_ifs at hk ⊢ <;> simpa using hk
          have hre : (inv r 0 : ZMod d) * ((pt7Int c0 0 : ZMod d) * x.1 + (pt7Int c0 1 : ZMod d) * x.2.1 + (pt7Int c0 2 : ZMod d) * x.2.2) +
                     (inv r 1 : ZMod d) * ((pt7Int c1 0 : ZMod d) * x.1 + (pt7Int c1 1 : ZMod d) * x.2.1 + (pt7Int c1 2 : ZMod d) * x.2.2) +
                     (inv r 2 : ZMod d) * ((pt7Int c2 0 : ZMod d) * x.1 + (pt7Int c2 1 : ZMod d) * x.2.1 + (pt7Int c2 2 : ZMod d) * x.2.2) =
                     ((inv r 0 : ZMod d) * (pt7Int c0 0 : ZMod d) + (inv r 1 : ZMod d) * (pt7Int c1 0 : ZMod d) + (inv r 2 : ZMod d) * (pt7Int c2 0 : ZMod d)) * x.1 +
                     ((inv r 0 : ZMod d) * (pt7Int c0 1 : ZMod d) + (inv r 1 : ZMod d) * (pt7Int c1 1 : ZMod d) + (inv r 2 : ZMod d) * (pt7Int c2 1 : ZMod d)) * x.2.1 +
                     ((inv r 0 : ZMod d) * (pt7Int c0 2 : ZMod d) + (inv r 1 : ZMod d) * (pt7Int c1 2 : ZMod d) + (inv r 2 : ZMod d) * (pt7Int c2 2 : ZMod d)) * x.2.2 := by ring
          rw [hre, hc' 0, hc' 1, hc' 2] at h0
          fin_cases r <;> simpa using h0
        exact Prod.ext (by simpa using hcoord 0) (Prod.ext (by simpa using hcoord 1) (by simpa using hcoord 2))
      have hcard := nat_card_eq_range_mul_ker φT
      have hker1 : Nat.card ↥φT.ker = 1 := by
        have e : ↥φT.ker ≃ Unit :=
          { toFun := fun _ => (), invFun := fun _ => 0,
            left_inv := fun p => Subtype.ext (hinj ((AddMonoidHom.mem_ker.mp p.2).trans φT.map_zero.symm)).symm,
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_unique]
      have hdom : Nat.card (ZMod d × ZMod d × ZMod d) = d ^ 3 := by
        rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]; ring
      rw [hdom, hker1, mul_one] at hcard
      exact hcard.symm
    -- Helper for rank `≤ 2`: direct bijection onto `Unit`, `ZMod d`, or `ZMod d × ZMod d`.
    have hrank0 : T = ∅ → Nat.card ↥φT.range = 1 := by
      rintro rfl
      have e : ↥φT.range ≃ Unit :=
        { toFun := fun _ => (), invFun := fun _ => 0,
          left_inv := fun ⟨v, hv⟩ => by
            rcases hv with ⟨p, rfl⟩
            apply Subtype.ext; funext i j; simp [φT, projCode, projCoords]
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_unique]
    have hrank1 : ∀ a : Fin 7, T = {a} → Nat.card ↥φT.range = d := by
      intro a hT; subst hT
      let e : ↥φT.range ≃ ZMod d :=
        { toFun := fun v => v.1 a 0
          invFun := fun c =>
            let p : ZMod d × ZMod d × ZMod d :=
              match a.1 with
              | 0 => (c, 0, 0) | 1 => (0, c, 0) | 2 => (0, 0, c)
              | 3 => (c, 0, 0) | 4 => (c, 0, 0) | 5 => (0, c, 0) | _ => (c, 0, 0)
            ⟨φT p, ⟨p, rfl⟩⟩
          left_inv := fun ⟨v, hv⟩ => by
            rcases hv with ⟨p, rfl⟩
            apply Subtype.ext; funext i j
            fin_cases j
            by_cases hi : i = a
            · subst hi; fin_cases i <;> simp [φT, projCode, projCoords, sevenPointEnc]
            · simp [φT, projCode, projCoords, hi]
          right_inv := fun c => by fin_cases a <;> simp [φT, projCode, projCoords, sevenPointEnc] }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
    have hrank2 : ∀ (a b : Fin 7), a ∈ T → b ∈ T → a ≠ b →
        (∀ c ∈ T, c = a ∨ c = b ∨
          (∀ p : ZMod d × ZMod d × ZMod d, sevenPointEnc d p c 0 = sevenPointEnc d p a 0 + sevenPointEnc d p b 0) ∨
          (∀ p : ZMod d × ZMod d × ZMod d, sevenPointEnc d p c 0 = sevenPointEnc d p a 0 - sevenPointEnc d p b 0) ∨
          (∀ p : ZMod d × ZMod d × ZMod d, sevenPointEnc d p c 0 = sevenPointEnc d p b 0 - sevenPointEnc d p a 0)) →
        (∀ x y : ZMod d, ∃ p : ZMod d × ZMod d × ZMod d,
          sevenPointEnc d p a 0 = x ∧ sevenPointEnc d p b 0 = y) →
        Nat.card ↥φT.range = d ^ 2 := by
      intro a b ha hb _ hdep hsurj
      let e : ↥φT.range ≃ ZMod d × ZMod d :=
        { toFun := fun v => (v.1 a 0, v.1 b 0)
          invFun := fun xy => ⟨φT (Classical.choose (hsurj xy.1 xy.2)), ⟨_, rfl⟩⟩
          left_inv := fun ⟨v, hv⟩ => by
            rcases hv with ⟨p, rfl⟩
            apply Subtype.ext; funext i j
            fin_cases j
            set q := Classical.choose (hsurj (φT p a 0) (φT p b 0))
            have hq := Classical.choose_spec (hsurj (φT p a 0) (φT p b 0))
            have hqa : sevenPointEnc d q a 0 = sevenPointEnc d p a 0 := by
              rw [hq.1]; simp [φT, projCode, projCoords, ha]
            have hqb : sevenPointEnc d q b 0 = sevenPointEnc d p b 0 := by
              rw [hq.2]; simp [φT, projCode, projCoords, hb]
            show (if i ∈ T then sevenPointEnc d q i else 0) 0 = (if i ∈ T then sevenPointEnc d p i else 0) 0
            by_cases hi : i ∈ T
            · simp only [hi, ↓reduceIte]
              rcases hdep i hi with rfl | rfl | h1 | h2 | h3
              · exact hqa
              · exact hqb
              · rw [h1 q, h1 p, hqa, hqb]
              · rw [h2 q, h2 p, hqa, hqb]
              · rw [h3 q, h3 p, hqa, hqb]
            · simp only [hi, ↓reduceIte]
          right_inv := fun xy => by
            have hq := Classical.choose_spec (hsurj xy.1 xy.2)
            exact Prod.ext (by simpa [φT, projCode, projCoords, ha] using hq.1)
                           (by simpa [φT, projCode, projCoords, hb] using hq.2) }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]; ring
    -- Dispatch by cardinality of `T` and the exact 6 non-Fano lines.
    have hcard_le7 : T.card ≤ 7 := by
      have := Finset.card_le_univ T; simpa using this
    by_cases hT0 : T = ∅
    · subst hT0
      have hr : (BVec.get rNonFanoBVec (finsetToMask7 (∅ : Finset (Fin 7)))).toNat = 0 := by decide
      rw [hr, pow_zero]; exact hrank0 rfl
    · by_cases hT1 : T.card = 1
      · rcases Finset.card_eq_one.mp hT1 with ⟨a, rfl⟩
        have hr : ∀ x : Fin 7, (BVec.get rNonFanoBVec (finsetToMask7 ({x} : Finset (Fin 7)))).toNat = 1 := by decide
        rw [hr a, pow_one]; exact hrank1 a rfl
      · -- Check if `r_NF(T) = 2` (either `|T| = 2`, or `T` is one of the 6 non-Fano lines) or `r_NF(T) = 3`.
        let rVal := (BVec.get rNonFanoBVec (finsetToMask7 T)).toNat
        have hcases : rVal = 2 ∨ rVal = 3 := by
          have hpos : ∀ m : Fin 128, m.val ≠ 0 → (maskToFinset7 m.val).card ≠ 1 →
              (BVec.get rNonFanoBVec m.val).toNat = 2 ∨ (BVec.get rNonFanoBVec m.val).toNat = 3 := by decide
          have hlt : finsetToMask7 T < 128 := by
            unfold finsetToMask7
            have h1 := Finset.sum_le_sum_of_subset (f := fun i : Fin 7 => (1 <<< i.val)) (Finset.subset_univ T)
            have h2 : (∑ i : Fin 7, (1 <<< i.val)) = 127 := by decide
            omega
          have hne0 : finsetToMask7 T ≠ 0 := by
            intro h0
            have h1 := maskToFinset7_finsetToMask7 T
            rw [h0] at h1
            have hm0 : maskToFinset7 0 = ∅ := by decide
            rw [hm0] at h1
            exact hT0 h1.symm
          have h1 := hpos ⟨finsetToMask7 T, hlt⟩ hne0 (by rwa [maskToFinset7_finsetToMask7])
          exact h1
        rcases hcases with hr2 | hr3
        · -- `rVal = 2`: `T` is one of the 21 pairs or 6 non-Fano lines (27 sets total).
          change Nat.card ↥φT.range = d ^ rVal
          rw [hr2]
          -- Every rank-2 set contains two distinct elements `a, b ∈ T`, and every other `c ∈ T` satisfies
          -- `c = a + b` or `a - b` or `b - a` in `ℤ^3`, while `(a, b)` surjects onto `(ZMod d)^2`.
          have hpair_surj := sevenPoint_pair_surj d
          have hbit_mem : ∀ c : Fin 7, maskBit7 (finsetToMask7 T) c = true ↔ c ∈ T := by
            intro c
            have h1 := maskToFinset7_finsetToMask7 T
            have hc : c ∈ maskToFinset7 (finsetToMask7 T) ↔ c ∈ T := by rw [h1]
            simpa [maskBit7, maskToFinset7] using hc
          have hvec_eq : ∀ f g : Fin 3 → Int, pt7VecEq f g = true → ∀ k : Fin 3, f k = g k := by
            intro f g h k
            simp only [pt7VecEq, Bool.and_eq_true, beq_iff_eq] at h
            fin_cases k
            · exact h.1.1
            · exact h.1.2
            · exact h.2
          have hr2_struct : ∃ a b : Fin 7, a ∈ T ∧ b ∈ T ∧ a ≠ b ∧
              ∀ c ∈ T, c = a ∨ c = b ∨
                (∀ k : Fin 3, pt7Int c k = pt7Int a k + pt7Int b k) ∨
                (∀ k : Fin 3, pt7Int c k = pt7Int a k - pt7Int b k) ∨
                (∀ k : Fin 3, pt7Int c k = pt7Int b k - pt7Int a k) := by
            have hlt : finsetToMask7 T < 128 := by
              unfold finsetToMask7
              have h1 := Finset.sum_le_sum_of_subset (f := fun i : Fin 7 => (1 <<< i.val)) (Finset.subset_univ T)
              have h2 : (∑ i : Fin 7, (1 <<< i.val)) = 127 := by decide
              omega
            have hhas := all_rk2_have_pair7 ⟨finsetToMask7 T, hlt⟩ hr2
            simp only [hasRank2Pair7, List.any_eq_true] at hhas
            rcases hhas with ⟨a, _, b, _, hchk⟩
            simp only [checkRank2Pair7, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true,
              Bool.not_eq_true', beq_iff_eq] at hchk
            refine ⟨a, b, (hbit_mem a).mp hchk.1.1.1, (hbit_mem b).mp hchk.1.1.2, hchk.1.2, fun c hc => ?_⟩
            have hc' := hchk.2 c (List.mem_finRange c)
            have hbc : maskBit7 (finsetToMask7 T) c = true := (hbit_mem c).mpr hc
            rcases hc' with ((((hfalse | hca) | hcb) | hadd) | hsub1) | hsub2
            · rw [hbc] at hfalse; exact Bool.noConfusion hfalse
            · exact Or.inl hca
            · exact Or.inr (Or.inl hcb)
            · exact Or.inr (Or.inr (Or.inl (hvec_eq _ _ hadd)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hvec_eq _ _ hsub1))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hvec_eq _ _ hsub2))))
          rcases hr2_struct with ⟨a, b, ha, hb, hab, hdepInt⟩
          refine hrank2 a b ha hb hab (fun c hc => ?_) (hpair_surj a b hab)
          rcases hdepInt c hc with h1 | h2 | h3 | h4 | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · refine Or.inr (Or.inr (Or.inl fun p => ?_))
            simp only [sevenPointEnc_eq_dot, h3 0, h3 1, h3 2, Int.cast_add]; ring
          · refine Or.inr (Or.inr (Or.inr (Or.inl fun p => ?_)))
            simp only [sevenPointEnc_eq_dot, h4 0, h4 1, h4 2, Int.cast_sub]; ring
          · refine Or.inr (Or.inr (Or.inr (Or.inr fun p => ?_)))
            simp only [sevenPointEnc_eq_dot, h5 0, h5 1, h5 2, Int.cast_sub]; ring
        · -- `rVal = 3` and `T ≠ {3, 4, 5}`: `T` contains a unimodular triple `(c0, c1, c2)` with `det = ±1`!
          change Nat.card ↥φT.range = d ^ rVal
          rw [hr3]
          have hbit_mem : ∀ c : Fin 7, maskBit7 (finsetToMask7 T) c = true ↔ c ∈ T := by
            intro c
            have h1 := maskToFinset7_finsetToMask7 T
            have hc : c ∈ maskToFinset7 (finsetToMask7 T) ↔ c ∈ T := by rw [h1]
            simpa [maskBit7, maskToFinset7] using hc
          have htri : ∃ c0 c1 c2 : Fin 7, c0 ∈ T ∧ c1 ∈ T ∧ c2 ∈ T ∧
              ∃ inv : Fin 3 → Fin 3 → Int,
                ∀ r k : Fin 3, inv r 0 * pt7Int c0 k + inv r 1 * pt7Int c1 k + inv r 2 * pt7Int c2 k =
                  if r = k then 1 else 0 := by
            have hlt : finsetToMask7 T < 128 := by
              unfold finsetToMask7
              have h1 := Finset.sum_le_sum_of_subset (f := fun i : Fin 7 => (1 <<< i.val)) (Finset.subset_univ T)
              have h2 : (∑ i : Fin 7, (1 <<< i.val)) = 127 := by decide
              omega
            have hne56 : finsetToMask7 T ≠ 56 := by
              intro h56
              have h1 := maskToFinset7_finsetToMask7 T
              rw [h56] at h1
              have hm56 : maskToFinset7 56 = {3, 4, 5} := by decide
              rw [hm56] at h1
              exact hWXY h1.symm
            have hhas := all_rk3_have_unimod7 ⟨finsetToMask7 T, hlt⟩ hr3 hne56
            simp only [hasUnimodTriple7, List.any_eq_true] at hhas
            rcases hhas with ⟨c0, _, c1, _, c2, _, hchk⟩
            simp only [checkUnimodTriple7, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hchk
            refine ⟨c0, c1, c2, (hbit_mem c0).mp hchk.1.1.1, (hbit_mem c1).mp hchk.1.1.2,
              (hbit_mem c2).mp hchk.1.2, pt7Inv3 c0 c1 c2, fun r k => ?_⟩
            have hrk := hchk.2 r (List.mem_finRange r) k (List.mem_finRange k)
            by_cases heq : r = k
            · subst heq; simpa using hrk
            · have hb : (r == k) = false := beq_false_of_ne heq
              simpa [heq, hb] using hrk
          rcases htri with ⟨c0, c1, c2, h0, h1, h2, inv, hinv⟩
          exact hinj3 c0 c1 c2 inv h0 h1 h2 hinv

/-- Exact entropy formula for `sevenPointCSSState d hd` on every subset `T ⊆ Fin 7`:
equals `(Real.log d) * nonFanoPureS.val T` outside `{3,4,5}` and `{0,1,2,6}`, and lowers by
`Real.log (Nat.gcd 2 d)` on `{3,4,5}` and `{0,1,2,6}`. -/
theorem sevenPointCSSState_entropy (d : ℕ) [NeZero d] (hd : 2 ≤ d) (T : Finset (Fin 7)) :
    (sevenPointCSSState d hd).entropy T =
      Real.log d * nonFanoPureS.val T -
        if T = {3, 4, 5} ∨ T = {0, 1, 2, 6} then Real.log (Nat.gcd 2 d) else 0 := by
  have hcss := (lemma1_5_css_entropy hd (sevenPointCode d) T).1
  change (sevenPointCSSState d hd).entropy T = _ at hcss
  rw [hcss]
  unfold connFun codeRank
  have hT := sevenPoint_proj_card d T
  have hTc := sevenPoint_proj_card d (Finset.univ \ T)
  have hU := sevenPoint_proj_card d Finset.univ
  have hU_ne : (Finset.univ : Finset (Fin 7)) ≠ {3, 4, 5} := by decide
  have hU_rk : (BVec.get rNonFanoBVec (finsetToMask7 (Finset.univ : Finset (Fin 7)))).toNat = 3 := by decide
  simp only [hU_ne, ↓reduceIte, hU_rk] at hU
  have hlogU : Real.log (Nat.card ↥((sevenPointCode d).map (projCode Finset.univ))) = 3 * Real.log d := by
    rw [hU, Nat.cast_pow, Real.log_pow]; ring
  have hlog_div : Real.log ((d ^ 3 / Nat.gcd 2 d : ℕ) : ℝ) = 3 * Real.log d - Real.log (Nat.gcd 2 d) := by
    have hg_dvd : Nat.gcd 2 d ∣ d ^ 3 := (Nat.gcd_dvd_right 2 d).trans (dvd_pow_self d (by decide))
    have hmul : (d ^ 3 / Nat.gcd 2 d : ℕ) * Nat.gcd 2 d = d ^ 3 := Nat.div_mul_cancel hg_dvd
    have hg_pos : (0 : ℝ) < (Nat.gcd 2 d : ℝ) :=
      Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right 2 (by omega))
    have hq_pos : (0 : ℝ) < ((d ^ 3 / Nat.gcd 2 d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) 3) hg_dvd)
        (Nat.gcd_pos_of_pos_right 2 (by omega)))
    have hcast : ((d ^ 3 / Nat.gcd 2 d : ℕ) : ℝ) * (Nat.gcd 2 d : ℝ) = (d : ℝ) ^ 3 := by
      exact_mod_cast hmul
    have hlog := congrArg Real.log hcast
    rw [Real.log_mul hq_pos.ne' hg_pos.ne', Real.log_pow] at hlog
    linarith
  have hr_nonneg : ∀ m : Fin 128, 0 ≤ BVec.get rNonFanoBVec m.val := by decide
  have hlt_T : finsetToMask7 T < 128 := by
    unfold finsetToMask7
    have h1 := Finset.sum_le_sum_of_subset (f := fun i : Fin 7 => (1 <<< i.val)) (Finset.subset_univ T)
    have h2 : (∑ i : Fin 7, (1 <<< i.val)) = 127 := by decide
    omega
  have hlt_Tc : finsetToMask7 (Finset.univ \ T) < 128 := by
    unfold finsetToMask7
    have h1 := Finset.sum_le_sum_of_subset (f := fun i : Fin 7 => (1 <<< i.val)) (Finset.subset_univ (Finset.univ \ T))
    have h2 : (∑ i : Fin 7, (1 <<< i.val)) = 127 := by decide
    omega
  have hcast_T : (((BVec.get rNonFanoBVec (finsetToMask7 T)).toNat : ℕ) : ℝ) =
      (BVec.get rNonFanoBVec (finsetToMask7 T) : ℝ) := by
    have hnn := hr_nonneg ⟨finsetToMask7 T, hlt_T⟩
    have hEq : ((BVec.get rNonFanoBVec (finsetToMask7 T)).toNat : Int) = BVec.get rNonFanoBVec (finsetToMask7 T) :=
      Int.toNat_of_nonneg hnn
    exact_mod_cast hEq
  have hcast_Tc : (((BVec.get rNonFanoBVec (finsetToMask7 (Finset.univ \ T))).toNat : ℕ) : ℝ) =
      (BVec.get rNonFanoBVec (finsetToMask7 (Finset.univ \ T)) : ℝ) := by
    have hnn := hr_nonneg ⟨finsetToMask7 (Finset.univ \ T), hlt_Tc⟩
    have hEq : ((BVec.get rNonFanoBVec (finsetToMask7 (Finset.univ \ T))).toNat : Int) =
        BVec.get rNonFanoBVec (finsetToMask7 (Finset.univ \ T)) := Int.toNat_of_nonneg hnn
    exact_mod_cast hEq
  have hNF_val : nonFanoPureS.val T =
      (BVec.get rNonFanoBVec (finsetToMask7 T) : ℝ) +
      (BVec.get rNonFanoBVec (finsetToMask7 (Finset.univ \ T)) : ℝ) - 3 := by
    change (nonFanoEntropyInt (finsetToMask7 T) : ℝ) = _
    unfold nonFanoEntropyInt
    rw [← finsetToMask7_compl T]
    push_cast; ring
  have hTc_iff : Finset.univ \ T = {3, 4, 5} ↔ T = {0, 1, 2, 6} := by
    constructor
    · intro h
      have h1 : Finset.univ \ (Finset.univ \ T) = Finset.univ \ ({3, 4, 5} : Finset (Fin 7)) := by rw [h]
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)] at h1
      have h2 : Finset.univ \ ({3, 4, 5} : Finset (Fin 7)) = {0, 1, 2, 6} := by decide
      exact h1.trans h2
    · rintro rfl; decide
  have hr345_int : BVec.get rNonFanoBVec (finsetToMask7 ({3, 4, 5} : Finset (Fin 7))) = 3 := by decide
  have hr345 : (BVec.get rNonFanoBVec (finsetToMask7 ({3, 4, 5} : Finset (Fin 7))) : ℝ) = 3 := by
    exact_mod_cast hr345_int
  by_cases h1 : T = {3, 4, 5}
  · subst h1
    have h2 : Finset.univ \ ({3, 4, 5} : Finset (Fin 7)) ≠ {3, 4, 5} := by decide
    simp only [↓reduceIte] at hT
    simp only [h2, ↓reduceIte] at hTc
    simp only [true_or, ↓reduceIte, hT, hTc, hlogU, hlog_div, Nat.cast_pow, Real.log_pow, hcast_Tc, hNF_val, hr345]
    ring
  · by_cases h2 : T = {0, 1, 2, 6}
    · subst h2
      have h2c : Finset.univ \ ({0, 1, 2, 6} : Finset (Fin 7)) = {3, 4, 5} := by decide
      simp only [h1, ↓reduceIte] at hT
      simp only [h2c, ↓reduceIte] at hTc
      simp only [or_true, ↓reduceIte, hT, h2c, hTc, hlogU, hlog_div, Nat.cast_pow, Real.log_pow, hcast_T, hNF_val, hr345]
      ring
    · have h2c : Finset.univ \ T ≠ {3, 4, 5} := fun hc => h2 (hTc_iff.mp hc)
      have hnot : ¬ (T = {3, 4, 5} ∨ T = {0, 1, 2, 6}) := by tauto
      simp only [h1, ↓reduceIte] at hT
      simp only [h2c, ↓reduceIte] at hTc
      simp only [hnot, ↓reduceIte, hT, hTc, hlogU, Nat.cast_pow, Real.log_pow, hcast_T, hcast_Tc, hNF_val]
      ring

/-- Exact evaluation of `f_12` and `uZ7` on `sevenPointCSSState d hd`:
`f_12(S^(d)) = -Real.log (d / gcd(2, d))` and `uZ7(S^(d)) = Real.log d`. -/
theorem sevenPointCSSState_eval_f12_and_uZ (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    evalSparse7 form_f12 (sevenPointCSSState d hd).entropy =
      -Real.log ((d / Nat.gcd 2 d : ℕ) : ℝ) ∧
    uZ7 (sevenPointCSSState d hd).entropy = Real.log d := by
  have hlog_div : Real.log ((d / Nat.gcd 2 d : ℕ) : ℝ) = Real.log d - Real.log (Nat.gcd 2 d) := by
    have hg_dvd : Nat.gcd 2 d ∣ d := Nat.gcd_dvd_right 2 d
    have hmul : (d / Nat.gcd 2 d) * Nat.gcd 2 d = d := Nat.div_mul_cancel hg_dvd
    have hg_pos : (0 : ℝ) < (Nat.gcd 2 d : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right 2 (by omega))
    have hq_pos : (0 : ℝ) < ((d / Nat.gcd 2 d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) (Nat.gcd_pos_of_pos_right 2 (by omega)))
    have hcast : ((d / Nat.gcd 2 d : ℕ) : ℝ) * (Nat.gcd 2 d : ℝ) = (d : ℝ) := by exact_mod_cast hmul
    have hlog := congrArg Real.log hcast
    rw [Real.log_mul hq_pos.ne' hg_pos.ne'] at hlog
    linarith
  have hlin : ∀ l : List (Nat × Int),
      evalSparse7 l (sevenPointCSSState d hd).entropy =
        Real.log d * evalSparse7 l nonFanoPureS.val -
        Real.log (Nat.gcd 2 d) * evalSparse7 l (fun T => if T = {3, 4, 5} ∨ T = {0, 1, 2, 6} then 1 else 0) := by
    intro l
    induction l with
    | nil => simp [evalSparse7]
    | cons p tl ih =>
      rcases p with ⟨m, c⟩
      simp only [evalSparse7, sevenPointCSSState_entropy, ih]
      split_ifs <;> ring
  have hdelta : evalSparse7 form_f12 (fun T => if T = {3, 4, 5} ∨ T = {0, 1, 2, 6} then (1 : ℝ) else 0) = -1 := by
    -- In `form_f12`, mask `56 = {3,4,5}` has coefficient `-1`, and `{0,1,2,6}` (mask 71 ≥ 64) does not appear!
    have hm56 : maskToFinset7 56 = {3, 4, 5} := by decide
    have hno71 : ∀ m ∈ form_f12.map Prod.fst, m < 64 := by decide
    have h1 : form_f12.foldl (fun acc ⟨m, c⟩ => acc + if m == 56 then c else 0) 0 = -1 := by decide
    -- Direct computation via finite list expansion:
    simp only [form_f12, evalSparse7]
    have hne : ∀ m ∈ ([1,2,4,8,3,5,9,17,33,6,10,18,34,12,20,36,7,11,21,38,51,45,30,31,47,55,59,61,62,63] : List Nat),
        ¬ (maskToFinset7 m = {3, 4, 5} ∨ maskToFinset7 m = {0, 1, 2, 6}) := by decide
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hne
    rcases hne with ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13', h14', h15',
      h16', h17', h18', h19', h20', h21', h22', h23', h24', h25', h26', h27', h28', h29', h30'⟩
    simp only [hm56, true_or, ↓reduceIte,
      eq_false h1', eq_false h2', eq_false h3', eq_false h4', eq_false h5',
      eq_false h6', eq_false h7', eq_false h8', eq_false h9', eq_false h10',
      eq_false h11', eq_false h12', eq_false h13', eq_false h14', eq_false h15',
      eq_false h16', eq_false h17', eq_false h18', eq_false h19', eq_false h20',
      eq_false h21', eq_false h22', eq_false h23', eq_false h24', eq_false h25',
      eq_false h26', eq_false h27', eq_false h28', eq_false h29', eq_false h30']
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hlin form_f12, eval_f12_nonFanoPureS, hdelta, hlog_div]; ring
  · unfold uZ7
    simp only [sevenPointCSSState_entropy]
    have hne : (¬ (({6} : Finset (Fin 7)) = {3, 4, 5} ∨ ({6} : Finset (Fin 7)) = {0, 1, 2, 6})) ∧
               (¬ (({0, 5, 6} : Finset (Fin 7)) = {3, 4, 5} ∨ ({0, 5, 6} : Finset (Fin 7)) = {0, 1, 2, 6})) ∧
               (¬ (({0, 5} : Finset (Fin 7)) = {3, 4, 5} ∨ ({0, 5} : Finset (Fin 7)) = {0, 1, 2, 6})) ∧
               (¬ (({1, 4, 6} : Finset (Fin 7)) = {3, 4, 5} ∨ ({1, 4, 6} : Finset (Fin 7)) = {0, 1, 2, 6})) ∧
               (¬ (({1, 4} : Finset (Fin 7)) = {3, 4, 5} ∨ ({1, 4} : Finset (Fin 7)) = {0, 1, 2, 6})) ∧
               (¬ (({2, 3, 6} : Finset (Fin 7)) = {3, 4, 5} ∨ ({2, 3, 6} : Finset (Fin 7)) = {0, 1, 2, 6})) ∧
               (¬ (({2, 3} : Finset (Fin 7)) = {3, 4, 5} ∨ ({2, 3} : Finset (Fin 7)) = {0, 1, 2, 6})) := by decide
    simp only [eq_false hne.1, eq_false hne.2.1, eq_false hne.2.2.1, eq_false hne.2.2.2.1,
      eq_false hne.2.2.2.2.1, eq_false hne.2.2.2.2.2.1, eq_false hne.2.2.2.2.2.2, ↓reduceIte, sub_zero]
    have hnf : nonFanoPureS.val {6} + (nonFanoPureS.val {0, 5, 6} - nonFanoPureS.val {0, 5}) +
        (nonFanoPureS.val {1, 4, 6} - nonFanoPureS.val {1, 4}) +
        (nonFanoPureS.val {2, 3, 6} - nonFanoPureS.val {2, 3}) = 1 := by
      have v6   : nonFanoEntropyInt (finsetToMask7 ({6} : Finset (Fin 7))) = 1 := by decide
      have v056 : nonFanoEntropyInt (finsetToMask7 ({0, 5, 6} : Finset (Fin 7))) = 2 := by decide
      have v05  : nonFanoEntropyInt (finsetToMask7 ({0, 5} : Finset (Fin 7))) = 2 := by decide
      have v146 : nonFanoEntropyInt (finsetToMask7 ({1, 4, 6} : Finset (Fin 7))) = 2 := by decide
      have v14  : nonFanoEntropyInt (finsetToMask7 ({1, 4} : Finset (Fin 7))) = 2 := by decide
      have v236 : nonFanoEntropyInt (finsetToMask7 ({2, 3, 6} : Finset (Fin 7))) = 2 := by decide
      have v23  : nonFanoEntropyInt (finsetToMask7 ({2, 3} : Finset (Fin 7))) = 2 := by decide
      unfold nonFanoPureS; dsimp only
      rw [v6, v056, v05, v146, v14, v236, v23]
      norm_num
    linear_combination Real.log d * hnf

/-- Pad any `m`-system `ZdStabState d m` with extra empty (`0`-qudit) systems up to `n ≥ m` systems. -/
def padZdStabState {d m n : ℕ} [NeZero d] (hmn : m ≤ n) (st : ZdStabState d m) :
    ZdStabState d n :=
  let m' : Fin n → ℕ := fun i => if h : i.1 < m then st.m ⟨i.1, h⟩ else 0
  let emb : ZdPhase d st.m →+ ZdPhase d m' :=
    { toFun := fun v i =>
        if h : i.1 < m then
          (fun k => (v ⟨i.1, h⟩).1 ⟨k.1, by simpa [m', h] using k.2⟩,
           fun k => (v ⟨i.1, h⟩).2 ⟨k.1, by simpa [m', h] using k.2⟩)
        else (fun k => False.elim (by simpa [m', h] using k.2),
              fun k => False.elim (by simpa [m', h] using k.2))
      map_zero' := by
        funext i
        by_cases h : i.1 < m
        · apply Prod.ext <;> funext k <;> simp [h]
        · apply Prod.ext <;> funext k <;> exact False.elim (by simpa [m', h] using k.2)
      map_add' := fun u v => by
        funext i
        by_cases h : i.1 < m
        · apply Prod.ext <;> funext k <;> simp [h]
        · apply Prod.ext <;> funext k <;> exact False.elim (by simpa [m', h] using k.2) }
  ZdStabState.ofIsoCard st.hd m' (st.L.map emb)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      unfold ωZd
      have hsplit : ∑ i : Fin n, ωLocZd (emb u i) (emb v i) = ∑ i : Fin m, ωLocZd (u i) (v i) := by
        let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < m)
        have h1 : (∑ i : Fin n, ωLocZd (emb u i) (emb v i)) = ∑ i ∈ S, ωLocZd (emb u i) (emb v i) := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
          have hnot : ¬ (i.1 < m) := by simpa [S] using hi
          unfold ωLocZd
          exact Finset.sum_eq_zero fun k _ => False.elim (by simpa [m', hnot] using k.2)
        rw [h1]
        refine Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _)
          (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩, by simp [S, j.2], Fin.ext rfl⟩)
          (fun i hi => by
            have hlt : i.1 < m := (Finset.mem_filter.mp hi).2
            unfold ωLocZd
            refine Finset.sum_bij (fun k _ => (⟨k.1, by simpa [m', hlt] using k.2⟩ : Fin (st.m ⟨i.1, hlt⟩)))
              (fun _ _ => Finset.mem_univ _)
              (fun k1 _ k2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun k _ => ⟨⟨k.1, by simp [m', hlt, k.2]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun k _ => by simp [emb, hlt]))
      rw [hsplit]
      exact st.iso u hu v hv)
    (by
      have hemb_inj : Function.Injective emb := by
        intro u v h; funext j
        have h1 := congrFun h ⟨j.1, lt_of_lt_of_le j.2 hmn⟩
        apply Prod.ext <;> funext k
        · have h1' := congrFun (congrArg Prod.fst h1) ⟨k.1, by simp [m', j.2, k.2]⟩
          simpa [emb, j.2] using h1'
        · have h2' := congrFun (congrArg Prod.snd h1) ⟨k.1, by simp [m', j.2, k.2]⟩
          simpa [emb, j.2] using h2'
      have eL : ↥st.L ≃ ↥(st.L.map emb) :=
        { toFun := fun u => ⟨emb u.1, ⟨u.1, u.2, rfl⟩⟩
          invFun := fun w => ⟨Classical.choose w.2, (Classical.choose_spec w.2).1⟩
          left_inv := fun u => Subtype.ext (hemb_inj (Classical.choose_spec (⟨u.1, u.2, rfl⟩ : emb u.1 ∈ st.L.map emb)).2)
          right_inv := fun w => Subtype.ext (Classical.choose_spec w.2).2 }
      rw [← Nat.card_congr eL, st.card_L]
      congr 1
      let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < m)
      have h1 : ∑ i : Fin n, m' i = ∑ i ∈ S, m' i := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
        have hnot : ¬ (i.1 < m) := by simpa [S] using hi
        simp [m', hnot]
      rw [h1]
      refine (Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩, by simp [j.2], Fin.ext rfl⟩)
        (fun i hi => by have hlt : i.1 < m := (Finset.mem_filter.mp hi).2; simp only [m', hlt, ↓reduceDIte])).symm)

/-- Padding a `7`-system state to `n ≥ 7` systems preserves entropies along the 6-party + merged-tail embedding. -/
theorem padZdStabState_emb6_entropy {d n : ℕ} [NeZero d] (hn : 7 ≤ n) (st7 : ZdStabState d 7)
    (T : Finset (Fin 7)) :
    let emb6 : Finset (Fin 7) → Finset (Fin n) := fun S =>
      S.biUnion fun i =>
        if i.1 < 6 then {⟨i.1, by omega⟩}
        else Finset.univ.filter (fun j : Fin n => 6 ≤ j.1)
    (padZdStabState hn st7).entropy (emb6 T) = st7.entropy T := by
  classical
  intro emb6
  let m' : Fin n → ℕ := fun i => if h : i.1 < 7 then st7.m ⟨i.1, h⟩ else 0
  let emb : ZdPhase d st7.m →+ ZdPhase d m' :=
    { toFun := fun v i =>
        if h : i.1 < 7 then
          (fun k => (v ⟨i.1, h⟩).1 ⟨k.1, by simpa [m', h] using k.2⟩,
           fun k => (v ⟨i.1, h⟩).2 ⟨k.1, by simpa [m', h] using k.2⟩)
        else (fun k => False.elim (by simpa [m', h] using k.2),
              fun k => False.elim (by simpa [m', h] using k.2))
      map_zero' := by
        funext i; by_cases h : i.1 < 7
        · apply Prod.ext <;> funext k <;> simp [h]
        · apply Prod.ext <;> funext k <;> exact False.elim (by simpa [m', h] using k.2)
      map_add' := fun u v => by
        funext i; by_cases h : i.1 < 7
        · apply Prod.ext <;> funext k <;> simp [h]
        · apply Prod.ext <;> funext k <;> exact False.elim (by simpa [m', h] using k.2) }
  have hemb_inj : Function.Injective emb := by
    intro u v h; funext j
    have h1 := congrFun h ⟨j.1, lt_of_lt_of_le j.2 hn⟩
    apply Prod.ext <;> funext k
    · have h1' := congrFun (congrArg Prod.fst h1) ⟨k.1, by simp [m', j.2, k.2]⟩
      simpa [emb, j.2] using h1'
    · have h2' := congrFun (congrArg Prod.snd h1) ⟨k.1, by simp [m', j.2, k.2]⟩
      simpa [emb, j.2] using h2'
  have hiff : ∀ (i : Fin n) (hi7 : i.1 < 7), i ∈ emb6 T ↔ (⟨i.1, hi7⟩ : Fin 7) ∈ T := by
    intro i hi7
    simp only [emb6, Finset.mem_biUnion]
    constructor
    · rintro ⟨k, hkT, hki⟩
      by_cases hk6 : k.1 < 6
      · simp only [hk6, ↓reduceIte, Finset.mem_singleton] at hki
        have hval : i.1 = k.1 := congrArg Fin.val hki
        exact (Fin.ext hval.symm : k = ⟨i.1, hi7⟩) ▸ hkT
      · simp only [hk6, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hki
        have hk_lt : k.1 < 7 := k.2
        have hval : k.1 = i.1 := by omega
        exact (Fin.ext hval : k = ⟨i.1, hi7⟩) ▸ hkT
    · intro hiT
      refine ⟨⟨i.1, hi7⟩, hiT, ?_⟩
      by_cases hi6 : i.1 < 6
      · simp [hi6]
      · simp [hi6]; omega
  have hproj : ∀ v : ZdPhase d st7.m, projCoords (emb6 T) (emb v) = emb (projCoords T v) := by
    intro v; funext i
    by_cases hi7 : i.1 < 7
    · by_cases hmem : (⟨i.1, hi7⟩ : Fin 7) ∈ T
      · apply Prod.ext <;> funext k <;> simp [projCoords, emb, hi7, hmem, (hiff i hi7).mpr hmem]
      · have hnot : i ∉ emb6 T := fun h => hmem ((hiff i hi7).mp h)
        apply Prod.ext <;> funext k <;> simp [projCoords, emb, hi7, hmem, hnot]
    · apply Prod.ext <;> funext k <;> exact False.elim (by simpa [m', hi7] using k.2)
  have eProj : ↥(st7.L.map (projCoords T)) ≃ ↥((st7.L.map emb).map (projCoords (emb6 T))) :=
    { toFun := fun v => ⟨emb v.1, by
        rcases AddSubgroup.mem_map.mp v.2 with ⟨l, hl, hlv⟩
        exact AddSubgroup.mem_map.mpr ⟨emb l, AddSubgroup.mem_map.mpr ⟨l, hl, rfl⟩, by rw [hproj l, hlv]⟩⟩
      invFun := fun w =>
        have hw : ∃ x ∈ st7.L.map emb, projCoords (emb6 T) x = w.1 := AddSubgroup.mem_map.mp w.2
        let x := Classical.choose hw
        have hx := Classical.choose_spec hw
        have hl_ex : ∃ l ∈ st7.L, emb l = x := AddSubgroup.mem_map.mp hx.1
        let l := Classical.choose hl_ex
        have hl := Classical.choose_spec hl_ex
        ⟨projCoords T l, AddSubgroup.mem_map.mpr ⟨l, hl.1, rfl⟩⟩
      left_inv := fun v => by
        apply Subtype.ext
        have hmem : ∃ x ∈ st7.L.map emb, projCoords (emb6 T) x = emb v.1 := by
          rcases AddSubgroup.mem_map.mp v.2 with ⟨l, hl, hlv⟩
          exact ⟨emb l, AddSubgroup.mem_map.mpr ⟨l, hl, rfl⟩, by rw [hproj l, hlv]⟩
        have hx := Classical.choose_spec hmem
        have hl := Classical.choose_spec (AddSubgroup.mem_map.mp hx.1)
        apply hemb_inj
        rw [← hproj, hl.2, hx.2]
      right_inv := fun w => by
        apply Subtype.ext
        have hw : ∃ x ∈ st7.L.map emb, projCoords (emb6 T) x = w.1 := AddSubgroup.mem_map.mp w.2
        have hx := Classical.choose_spec hw
        have hl := Classical.choose_spec (AddSubgroup.mem_map.mp hx.1)
        change emb (projCoords T (Classical.choose (AddSubgroup.mem_map.mp hx.1))) = w.1
        rw [← hproj, hl.2, hx.2] }
  have hm_eq : ∑ j ∈ emb6 T, m' j = ∑ i ∈ T, st7.m i := by
    let S := (emb6 T).filter (fun j : Fin n => j.1 < 7)
    have h1 : ∑ j ∈ emb6 T, m' j = ∑ j ∈ S, m' j := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hjE hj => ?_).symm
      have hnot : ¬ (j.1 < 7) := fun hlt => hj (Finset.mem_filter.mpr ⟨hjE, hlt⟩)
      simp only [m', hnot, ↓reduceDIte]
    rw [h1]
    refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin 7))
      (fun j hj => (hiff j (Finset.mem_filter.mp hj).2).mp (Finset.mem_filter.mp hj).1)
      (fun j1 _ j2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.1, lt_of_lt_of_le i.2 hn⟩,
        Finset.mem_filter.mpr ⟨(hiff ⟨i.1, lt_of_lt_of_le i.2 hn⟩ i.2).mpr hi, i.2⟩, Fin.ext rfl⟩)
      (fun j hj => by have hlt := (Finset.mem_filter.mp hj).2; simp only [m', hlt, ↓reduceDIte])
  unfold ZdStabState.entropy
  dsimp only [padZdStabState, ZdStabState.ofIsoCard]
  change Real.log ↑(Nat.card ↥((st7.L.map emb).map (projCoords (emb6 T)))) -
      (∑ j ∈ emb6 T, (m' j : ℝ)) * Real.log ↑d =
    Real.log ↑(Nat.card ↥(st7.L.map (projCoords T))) - (∑ i ∈ T, (st7.m i : ℝ)) * Real.log ↑d
  rw [← Nat.card_congr eProj, ← Nat.cast_sum, hm_eq, Nat.cast_sum]

/-- Merge all tail systems `6..n-1` of an `n`-system stabilizer state (`n ≥ 7`) into the 7th party
(`6 : Fin 7`), yielding a `ZdStabState d 7` with identical entropies on all coarse-grained subsets. -/
noncomputable def mergeTailToSeven {d n : ℕ} [NeZero d] (hn : 7 ≤ n)
    (st : ZdStabState d n) :
    { st7 : ZdStabState d 7 //
      let emb6 : Finset (Fin 7) → Finset (Fin n) := fun T =>
        T.biUnion fun i =>
          if i.1 < 6 then {⟨i.1, by omega⟩}
          else Finset.univ.filter (fun j : Fin n => 6 ≤ j.1)
      ∀ T : Finset (Fin 7), st7.entropy T = st.entropy (emb6 T) } := by
  classical
  let emb6 : Finset (Fin 7) → Finset (Fin n) := fun T =>
    T.biUnion fun i =>
      if i.1 < 6 then {⟨i.1, by omega⟩}
      else Finset.univ.filter (fun j : Fin n => 6 ≤ j.1)
  let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 6 ≤ j.1)
  let m7 : Fin 7 → ℕ := fun i =>
    if h : i.1 < 6 then st.m ⟨i.1, by omega⟩
    else ∑ j ∈ tail, st.m j
  have hcard_tail : Fintype.card (Σ j : ↥tail, Fin (st.m j.1)) = ∑ j ∈ tail, st.m j := by
    rw [Fintype.card_sigma, Finset.sum_coe_sort (s := tail) (f := fun j => Fintype.card (Fin (st.m j)))]
    exact Finset.sum_congr rfl fun j _ => Fintype.card_fin (st.m j)
  let eTail : (Σ j : ↥tail, Fin (st.m j.1)) ≃ Fin (∑ j ∈ tail, st.m j) :=
    Fintype.equivFinOfCardEq hcard_tail
  let merge : ZdPhase d st.m ≃+ ZdPhase d m7 :=
    { toFun := fun v i =>
        if h : i.1 < 6 then
          (fun k => (v ⟨i.1, by omega⟩).1 ⟨k.1, by simpa [m7, h] using k.2⟩,
           fun k => (v ⟨i.1, by omega⟩).2 ⟨k.1, by simpa [m7, h] using k.2⟩)
        else
          (fun k =>
            let p := eTail.symm ⟨k.1, by simpa [m7, h] using k.2⟩
            (v p.1.1).1 p.2,
           fun k =>
            let p := eTail.symm ⟨k.1, by simpa [m7, h] using k.2⟩
            (v p.1.1).2 p.2)
      invFun := fun w j =>
        if h : j.1 < 6 then
          (fun k => (w ⟨j.1, by omega⟩).1 ⟨k.1, by simp [m7, h, k.2]⟩,
           fun k => (w ⟨j.1, by omega⟩).2 ⟨k.1, by simp [m7, h, k.2]⟩)
        else
          have hj : j ∈ tail := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
          (fun k => (w 6).1 ⟨(eTail ⟨⟨j, hj⟩, k⟩).1, by simp [m7, (eTail ⟨⟨j, hj⟩, k⟩).2]⟩,
           fun k => (w 6).2 ⟨(eTail ⟨⟨j, hj⟩, k⟩).1, by simp [m7, (eTail ⟨⟨j, hj⟩, k⟩).2]⟩)
      left_inv := fun v => by
        funext j
        by_cases h : j.1 < 6
        · apply Prod.ext <;> funext k <;> simp [h]
        · have hj : j ∈ tail := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
          have h6 : ¬ ((6 : Fin 7).1 < 6) := by decide
          apply Prod.ext <;> funext k
          · simp only [h, ↓reduceDIte, h6]
            have heq := eTail.symm_apply_apply ⟨⟨j, hj⟩, k⟩
            exact congrArg (fun p : (Σ i : ↥tail, Fin (st.m i.1)) => (v p.1.1).1 p.2) heq
          · simp only [h, ↓reduceDIte, h6]
            have heq := eTail.symm_apply_apply ⟨⟨j, hj⟩, k⟩
            exact congrArg (fun p : (Σ i : ↥tail, Fin (st.m i.1)) => (v p.1.1).2 p.2) heq
      right_inv := fun w => by
        funext i
        by_cases h : i.1 < 6
        · apply Prod.ext <;> funext k <;> simp [h]
        · have hi6 : i = 6 := Fin.ext (by omega)
          subst hi6
          apply Prod.ext <;> funext k
          · have hlt : k.1 < ∑ j ∈ tail, st.m j := k.2
            have hnot : ¬ ((eTail.symm ⟨k.1, hlt⟩).1.1.1 < 6) := by
              have := (Finset.mem_filter.mp (eTail.symm ⟨k.1, hlt⟩).1.2).2; omega
            simp only [h, ↓reduceDIte, hnot]
            have hval := congrArg Fin.val (eTail.apply_symm_apply ⟨k.1, hlt⟩)
            exact congrArg (w 6).1 (Fin.ext hval)
          · have hlt : k.1 < ∑ j ∈ tail, st.m j := k.2
            have hnot : ¬ ((eTail.symm ⟨k.1, hlt⟩).1.1.1 < 6) := by
              have := (Finset.mem_filter.mp (eTail.symm ⟨k.1, hlt⟩).1.2).2; omega
            simp only [h, ↓reduceDIte, hnot]
            have hval := congrArg Fin.val (eTail.apply_symm_apply ⟨k.1, hlt⟩)
            exact congrArg (w 6).2 (Fin.ext hval)
      map_add' := fun u v => by
        funext i; by_cases h : i.1 < 6 <;> (apply Prod.ext <;> funext k <;> simp [h]) }
  have hω_merge : ∀ u v : ZdPhase d st.m, ωZd (merge u) (merge v) = ωZd u v := by
    intro u v
    unfold ωZd
    have hsplit7 : (∑ i : Fin 7, ωLocZd (merge u i) (merge v i)) =
        (∑ i ∈ Finset.univ.erase (6 : Fin 7), ωLocZd (merge u i) (merge v i)) +
          ωLocZd (merge u 6) (merge v 6) := by
      rw [add_comm, Finset.add_sum_erase Finset.univ (fun i : Fin 7 => ωLocZd (merge u i) (merge v i)) (Finset.mem_univ (6 : Fin 7))]
    have hhead : ∑ i ∈ Finset.univ.erase (6 : Fin 7), ωLocZd (merge u i) (merge v i) =
        ∑ j ∈ Finset.univ \ tail, ωLocZd (u j) (v j) := by
      refine Finset.sum_bij (fun i hi => (⟨i.1, by have := (Finset.mem_erase.mp hi).1; omega⟩ : Fin n))
        (fun i hi => by
          have hne : i ≠ 6 := (Finset.mem_erase.mp hi).1
          simp [tail]; omega)
        (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by
          have hlt : j.1 < 6 := by simp [tail] at hj; omega
          have hne6 : (⟨j.1, by omega⟩ : Fin 7) ≠ 6 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          exact ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨hne6, Finset.mem_univ _⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have hlt : i.1 < 6 := by have := (Finset.mem_erase.mp hi).1; omega
          unfold ωLocZd
          refine Finset.sum_bij (fun k _ => (⟨k.1, by simpa [m7, hlt] using k.2⟩ : Fin (st.m ⟨i.1, by omega⟩)))
            (fun _ _ => Finset.mem_univ _)
            (fun k1 _ k2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun k _ => ⟨⟨k.1, by simp [m7, hlt, k.2]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun k _ => by simp [merge, hlt]))
    have htail : ωLocZd (merge u 6) (merge v 6) = ∑ j ∈ tail, ωLocZd (u j) (v j) := by
      unfold ωLocZd
      have hsum_sig : (∑ k : Fin (m7 6),
          ((merge u 6).1 k * (merge v 6).2 k - (merge u 6).2 k * (merge v 6).1 k)) =
          ∑ p : (Σ j : ↥tail, Fin (st.m j.1)),
            ((u p.1.1).1 p.2 * (v p.1.1).2 p.2 - (u p.1.1).2 p.2 * (v p.1.1).1 p.2) := by
        refine Finset.sum_bij (fun k _ => eTail.symm k)
          (fun _ _ => Finset.mem_univ _)
          (fun k1 _ k2 _ h => eTail.symm.injective h)
          (fun p _ => ⟨eTail p, Finset.mem_univ _, eTail.symm_apply_apply p⟩)
          (fun k _ => by simp [merge])
      rw [hsum_sig, Fintype.sum_sigma]
      exact Finset.sum_coe_sort tail (fun j => ∑ k : Fin (st.m j), ((u j).1 k * (v j).2 k - (u j).2 k * (v j).1 k))
    rw [hsplit7, hhead, htail, ← Finset.sum_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (Finset.subset_univ tail)]
  have hm_sum : ∑ i : Fin 7, m7 i = ∑ j : Fin n, st.m j := by
    have hsplit7 : ∑ i : Fin 7, m7 i = (∑ i ∈ Finset.univ.erase (6 : Fin 7), m7 i) + m7 6 := by
      rw [add_comm, Finset.add_sum_erase Finset.univ m7 (Finset.mem_univ (6 : Fin 7))]
    have hhead : ∑ i ∈ Finset.univ.erase (6 : Fin 7), m7 i = ∑ j ∈ Finset.univ \ tail, st.m j := by
      refine Finset.sum_bij (fun i hi => (⟨i.1, by have := (Finset.mem_erase.mp hi).1; omega⟩ : Fin n))
        (fun i hi => by have := (Finset.mem_erase.mp hi).1; simp [tail]; omega)
        (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by
          have hlt : j.1 < 6 := by simp [tail] at hj; omega
          have hne6 : (⟨j.1, by omega⟩ : Fin 7) ≠ 6 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          exact ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨hne6, Finset.mem_univ _⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have hlt : i.1 < 6 := by have := (Finset.mem_erase.mp hi).1; omega
          simp only [m7, hlt, ↓reduceDIte])
    have h6 : m7 6 = ∑ j ∈ tail, st.m j := by simp [m7]
    rw [hsplit7, hhead, h6, ← Finset.sum_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (Finset.subset_univ tail)]
  let st7 : ZdStabState d 7 :=
    ZdStabState.ofIsoCard st.hd m7 (st.L.map merge.toAddMonoidHom)
      (by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        change ωZd (merge u) (merge v) = 0
        rw [hω_merge]; exact st.iso u hu v hv)
      (by
        have eL : ↥st.L ≃ ↥(st.L.map merge.toAddMonoidHom) :=
          { toFun := fun u => ⟨merge u.1, ⟨u.1, u.2, rfl⟩⟩
            invFun := fun w => ⟨merge.symm w.1, by
              rcases w.2 with ⟨u, hu, hwu⟩; rw [← hwu]; simpa using hu⟩
            left_inv := fun u => Subtype.ext (merge.symm_apply_apply u.1)
            right_inv := fun w => Subtype.ext (merge.apply_symm_apply w.1) }
        rw [← Nat.card_congr eL, st.card_L, hm_sum])
  refine ⟨st7, fun T => ?_⟩
  have hproj_comm : ∀ v : ZdPhase d st.m,
      projCoords T (merge v) = merge (projCoords (emb6 T) v) := by
    intro v; funext i
    by_cases hi : i.1 < 6
    · have hmem : (⟨i.1, by omega⟩ : Fin n) ∈ emb6 T ↔ i ∈ T := by
        simp only [emb6, Finset.mem_biUnion]
        constructor
        · rintro ⟨k, hkT, hk⟩
          by_cases hk6 : k.1 < 6
          · simp only [hk6, ↓reduceIte, Finset.mem_singleton] at hk
            have hval : i.1 = k.1 := congrArg (Fin.val (n := n)) hk
            exact (Fin.ext hval.symm : k = i) ▸ hkT
          · simp only [hk6, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            omega
        · intro hiT; exact ⟨i, hiT, by simp [hi]⟩
      by_cases hiT : i ∈ T
      · have hm := hmem.mpr hiT
        apply Prod.ext <;> funext k <;> simp [projCoords, merge, hi, hiT, hm]
      · have hm : (⟨i.1, by omega⟩ : Fin n) ∉ emb6 T := fun h => hiT (hmem.mp h)
        apply Prod.ext <;> funext k <;> simp [projCoords, merge, hi, hiT, hm]
    · have hi6 : i = 6 := Fin.ext (by omega)
      subst hi6
      have hmem_tail : ∀ j ∈ tail, j ∈ emb6 T ↔ (6 : Fin 7) ∈ T := by
        intro j hj
        have hj6 : 6 ≤ j.1 := (Finset.mem_filter.mp hj).2
        simp only [emb6, Finset.mem_biUnion]
        constructor
        · rintro ⟨k, hkT, hk⟩
          by_cases hk6 : k.1 < 6
          · simp only [hk6, ↓reduceIte, Finset.mem_singleton] at hk
            have hval : j.1 = k.1 := congrArg Fin.val hk
            omega
          · have : k = 6 := Fin.ext (by omega)
            exact this ▸ hkT
        · intro h6T; exact ⟨6, h6T, by simp [hj6]⟩
      by_cases h6T : (6 : Fin 7) ∈ T
      · apply Prod.ext <;> funext k
        · have hm : (eTail.symm k).1.1 ∈ emb6 T := (hmem_tail _ (eTail.symm k).1.2).mpr h6T
          change (if (6 : Fin 7) ∈ T then merge v 6 else 0).1 k = (merge (projCoords (emb6 T) v) 6).1 k
          simp only [h6T, ↓reduceIte, merge, projCoords]
          dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          simp [hm]
        · have hm : (eTail.symm k).1.1 ∈ emb6 T := (hmem_tail _ (eTail.symm k).1.2).mpr h6T
          change (if (6 : Fin 7) ∈ T then merge v 6 else 0).2 k = (merge (projCoords (emb6 T) v) 6).2 k
          simp only [h6T, ↓reduceIte, merge, projCoords]
          dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          simp [hm]
      · apply Prod.ext <;> funext k
        · have hm : (eTail.symm k).1.1 ∉ emb6 T :=
            fun h => h6T ((hmem_tail _ (eTail.symm k).1.2).mp h)
          change (if (6 : Fin 7) ∈ T then merge v 6 else 0).1 k = (merge (projCoords (emb6 T) v) 6).1 k
          simp only [h6T, ↓reduceIte, merge, projCoords]
          dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          simp [hm]
        · have hm : (eTail.symm k).1.1 ∉ emb6 T :=
            fun h => h6T ((hmem_tail _ (eTail.symm k).1.2).mp h)
          change (if (6 : Fin 7) ∈ T then merge v 6 else 0).2 k = (merge (projCoords (emb6 T) v) 6).2 k
          simp only [h6T, ↓reduceIte, merge, projCoords]
          dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          simp [hm]
  have eProj : ↥(st.L.map (projCoords (emb6 T))) ≃ ↥((st.L.map merge.toAddMonoidHom).map (projCoords T)) :=
    { toFun := fun v => ⟨merge v.1, by
        rcases AddSubgroup.mem_map.mp v.2 with ⟨l, hl, hlv⟩
        exact AddSubgroup.mem_map.mpr ⟨merge l, AddSubgroup.mem_map.mpr ⟨l, hl, rfl⟩, by rw [hproj_comm l, hlv]⟩⟩
      invFun := fun w => ⟨merge.symm w.1, by
        rcases AddSubgroup.mem_map.mp w.2 with ⟨_, hx, hwe⟩
        rcases AddSubgroup.mem_map.mp hx with ⟨l, hl, rfl⟩
        refine AddSubgroup.mem_map.mpr ⟨l, hl, ?_⟩
        have h1 : merge (projCoords (emb6 T) l) = w.1 := (hproj_comm l).symm.trans hwe
        rw [← h1, merge.symm_apply_apply]⟩
      left_inv := fun v => Subtype.ext (merge.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (merge.apply_symm_apply w.1) }
  have hm_T : ∑ i ∈ T, m7 i = ∑ j ∈ emb6 T, st.m j := by
    by_cases h6T : (6 : Fin 7) ∈ T
    · have hsplitT : ∑ i ∈ T, m7 i = (∑ i ∈ T.erase 6, m7 i) + m7 6 := by
        rw [add_comm, Finset.add_sum_erase _ _ h6T]
      have hdisj : Disjoint (emb6 (T.erase 6)) tail := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [emb6, Finset.mem_biUnion] at hj1
        rcases hj1 with ⟨k, hk, hkj⟩
        have hk6 : k.1 < 6 := by have := (Finset.mem_erase.mp hk).1; omega
        simp only [hk6, ↓reduceIte, Finset.mem_singleton] at hkj
        have hge := (Finset.mem_filter.mp hj2).2
        have hval : j.1 = k.1 := congrArg Fin.val hkj
        omega
      have hunion : emb6 T = emb6 (T.erase 6) ∪ tail := by
        have hTins : insert (6 : Fin 7) (T.erase 6) = T := Finset.insert_erase h6T
        conv_lhs => rw [← hTins]
        unfold emb6
        rw [Finset.biUnion_insert, Finset.union_comm]
        rfl
      have hhead : ∑ i ∈ T.erase 6, m7 i = ∑ j ∈ emb6 (T.erase 6), st.m j := by
        refine Finset.sum_bij (fun i hi => (⟨i.1, by have := (Finset.mem_erase.mp hi).1; omega⟩ : Fin n))
          (fun i hi => by
            have hlt : i.1 < 6 := by have := (Finset.mem_erase.mp hi).1; omega
            simp only [emb6, Finset.mem_biUnion]
            exact ⟨i, hi, by simp [hlt]⟩)
          (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => by
            simp only [emb6, Finset.mem_biUnion] at hj
            rcases hj with ⟨k, hk, hkj⟩
            have hk6 : k.1 < 6 := by have := (Finset.mem_erase.mp hk).1; omega
            simp only [hk6, ↓reduceIte, Finset.mem_singleton] at hkj
            exact ⟨k, hk, hkj.symm⟩)
          (fun i hi => by
            have hlt : i.1 < 6 := by have := (Finset.mem_erase.mp hi).1; omega
            simp only [m7, hlt, ↓reduceDIte])
      rw [hsplitT, hunion, Finset.sum_union hdisj, hhead]; simp [m7]
    · refine Finset.sum_bij (fun i hi => (⟨i.1, by have : i ≠ 6 := fun h => h6T (h ▸ hi); omega⟩ : Fin n))
        (fun i hi => by
          have hlt : i.1 < 6 := by have : i ≠ 6 := fun h => h6T (h ▸ hi); omega
          simp only [emb6, Finset.mem_biUnion]
          exact ⟨i, hi, by simp [hlt]⟩)
        (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by
          simp only [emb6, Finset.mem_biUnion] at hj
          rcases hj with ⟨k, hk, hkj⟩
          have hk6 : k.1 < 6 := by have : k ≠ 6 := fun h => h6T (h ▸ hk); omega
          simp only [hk6, ↓reduceIte, Finset.mem_singleton] at hkj
          exact ⟨k, hk, hkj.symm⟩)
        (fun i hi => by
          have hlt : i.1 < 6 := by have : i ≠ 6 := fun h => h6T (h ▸ hi); omega
          simp only [m7, hlt, ↓reduceDIte])
  unfold ZdStabState.entropy
  dsimp only [st7, ZdStabState.ofIsoCard]
  change Real.log ↑(Nat.card ↥((st.L.map merge.toAddMonoidHom).map (projCoords T))) -
      (∑ i ∈ T, (m7 i : ℝ)) * Real.log ↑d =
    Real.log ↑(Nat.card ↥(st.L.map (projCoords (emb6 T)))) - (∑ j ∈ emb6 T, (st.m j : ℝ)) * Real.log ↑d
  rw [← Nat.card_congr eProj, ← Nat.cast_sum, hm_T, Nat.cast_sum]

/-- Restricting any `n`-system `ZdStabState (2^a) n` (`n ≥ 7`) onto its first 6 parties plus the merged
purifier `6..n-1` satisfies `f^(a) ≥ 0`. -/
theorem restrict_to_first_six_f_a {a n : ℕ} (ha : 1 ≤ a) (hn : 7 ≤ n)
    (st : ZdStabState (2 ^ a) n) :
    let emb6 : Finset (Fin 7) → Finset (Fin n) := fun T =>
      T.biUnion fun i =>
        if i.1 < 6 then {⟨i.1, by omega⟩}
        else Finset.univ.filter (fun j : Fin n => 6 ≤ j.1)
    0 ≤ evalSparse7 form_f12 (fun T => st.entropy (emb6 T)) +
        (1 - 1 / (a : ℝ)) * uZ7 (fun T => st.entropy (emb6 T)) := by
  intro emb6
  rcases mergeTailToSeven hn st with ⟨st7, hent_eq⟩
  have hvalid := thm6_f_a_valid ha st7
  have hfn : (fun T => st.entropy (emb6 T)) = st7.entropy := funext fun T => (hent_eq T).symm
  rw [hfn]
  exact hvalid

/-- **M1 Theorem 3 (`thm:reverse`, Six parties reverse direction)**:
For every `d ≥ 3` and every `n ≥ 7` (`n - 1 ≥ 6` visible parties + purifier), the padded
seven-point CSS state `S^(d) ∈ Stab_{n-1}(Z_d)` has `f_12(S^(d)) = -Real.log (d / gcd(2, d)) < 0`
and therefore lies strictly outside the conic hull of all `Z_2` stabilizer states! -/
theorem thm3_seven_point_reverse {d n : ℕ} [NeZero d] (hd : 3 ≤ d) (hn : 7 ≤ n) :
    let sw : ZdStabState d n := padZdStabState hn (sevenPointCSSState d (by omega))
    let emb6 : Finset (Fin 7) → Finset (Fin n) := fun T =>
      T.biUnion fun i =>
        if i.1 < 6 then {⟨i.1, by omega⟩}
        else Finset.univ.filter (fun j : Fin n => 6 ≤ j.1)
    evalSparse7 form_f12 (fun T => sw.entropy (emb6 T)) = -Real.log ((d / Nat.gcd 2 d : ℕ) : ℝ) ∧
    evalSparse7 form_f12 (fun T => sw.entropy (emb6 T)) < 0 ∧
    ∀ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState 2 n),
      (∀ i, 0 ≤ w i) →
      ¬ (∀ X : Finset (Fin n), sw.entropy X = ∑ i : Fin k, w i * (sts i).entropy X) := by
  classical
  intro sw emb6
  have hsw_ent : ∀ T : Finset (Fin 7), sw.entropy (emb6 T) = (sevenPointCSSState d (by omega)).entropy T :=
    fun T => padZdStabState_emb6_entropy hn (sevenPointCSSState d (by omega)) T
  have heval := (sevenPointCSSState_eval_f12_and_uZ d (by omega)).1
  have hfn : (fun T => sw.entropy (emb6 T)) = (sevenPointCSSState d (by omega)).entropy := funext hsw_ent
  rw [hfn, heval]
  have hq_gt1 : 1 < d / Nat.gcd 2 d := by
    have hg_le : Nat.gcd 2 d ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 2 d)
    have hg_dvd : Nat.gcd 2 d ∣ d := Nat.gcd_dvd_right 2 d
    have hmul := Nat.div_mul_cancel hg_dvd
    by_contra hle
    have h1 : d / Nat.gcd 2 d ≤ 1 := by omega
    have h2 : d ≤ 2 := by nlinarith
    omega
  have hneg : -Real.log ((d / Nat.gcd 2 d : ℕ) : ℝ) < 0 := by
    have hgt : (1 : ℝ) < ((d / Nat.gcd 2 d : ℕ) : ℝ) := by exact_mod_cast hq_gt1
    linarith [Real.log_pos hgt]
  refine ⟨rfl, hneg, ?_⟩
  intro k w sts hw hcomb
  have hlin : ∀ l : List (Nat × Int),
      evalSparse7 l (sevenPointCSSState d (by omega)).entropy =
        ∑ i : Fin k, w i * evalSparse7 l (fun T => (sts i).entropy (emb6 T)) := by
    intro l
    induction l with
    | nil => simp [evalSparse7]
    | cons p tl ih =>
      rcases p with ⟨m, c⟩
      simp only [evalSparse7, ← hsw_ent, hcomb (emb6 (maskToFinset7 m)), ih]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
  have hnn : 0 ≤ ∑ i : Fin k, w i * evalSparse7 form_f12 (fun T => (sts i).entropy (emb6 T)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ?_
    have hfa := restrict_to_first_six_f_a (a := 1) (le_refl 1) hn (sts i)
    simp only [Nat.cast_one, div_one, sub_self, zero_mul, add_zero] at hfa
    exact hfa
  rw [hlin form_f12] at heval
  linarith

/-- Embed any `ZdStabState d n` into a `ZdStabState d' n` whenever `d ∣ d'` (`d, d' ≥ 2`) with
exact scalar-multiple entropies (or identical entropies via `cor_doubling` / `ZMod d ↪ ZMod d'`). -/
theorem zdStabState_divisibility_embed {d d' n : ℕ} [NeZero d] [NeZero d']
    (hd : 2 ≤ d) (hd' : 2 ≤ d') (hdvd : d ∣ d') (st : ZdStabState d n) :
    ∃ st' : ZdStabState d' n, ∀ X : Finset (Fin n), st'.entropy X = st.entropy X := by
  classical
  -- Use `cor_doubling` (`2 * st.entropy X = (cssStabState C).entropy X`)? Even simpler:
  -- For `d' = d * q`, embed `C ≤ (ZMod d)^m` into `(ZMod d')^m` by multiplying by `q`!
  -- Better: directly embed `ZdPhase d st.m` into `ZdPhase d' st.m` via `(x, z) ↦ (q * x, z)`?
  -- Check: `ω_{d'}((q x1, z1), (q x2, z2)) = q * (x1 z2 - z1 x2) mod (d*q) = 0 ↔ x1 z2 - z1 x2 ≡ 0 mod d`!!
  -- WAIT A SECOND!! CHECK THAT!!
  -- Let `L' = {(q * x, z) | (x, z) ∈ L}`? Wait: `|L'| = |L| = d^M`, NOT `(d*q)^M`!
  -- To make `L'` Lagrangian of size `(d*q)^M`, add `q`-multiples of `z`:
  -- `L' = {(q * x, z + d * y) | (x, z) ∈ L, y ∈ (ZMod q)^M}`!
  -- CHECK ISOTROPY: `(q * x1) * (z2 + d * y2) - (z1 + d * y1) * (q * x2) = q*(x1 z2 - z1 x2) + (d*q)*(x1 y2 - y1 x2) ≡ 0 (mod d*q)`!!
  -- CHECK CARDINALITY: `|L'| = |L| * q^M = (d*q)^M`!!
  -- CHECK PROJECTION ON `X`: `|pr_X L'| = |pr_X L| * q^{|m_X|}`, SO:
  -- `S'(X) = log(|pr_X L| * q^{m_X}) - m_X log(d*q) = log|pr_X L| - m_X log d = S(X)` ON THE NOSE!!
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_contra h; have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq; omega
  let liftVal : ZMod d → ZMod d' := fun x => (x.val : ZMod d')
  let qMul : ZMod d →+ ZMod d' :=
    { toFun := fun x => ((q * x.val : ℕ) : ZMod d')
      map_zero' := by simp
      map_add' := fun x y => by
        have hEq : (x + y).val = (x.val + y.val) % d := ZMod.val_add x y
        have hdvd_diff : d' ∣ q * (x.val + y.val) - q * ((x.val + y.val) % d) := by
          have hdiv := Nat.div_add_mod (x.val + y.val) d
          have : q * (x.val + y.val) - q * ((x.val + y.val) % d) = d' * ((x.val + y.val) / d) := by
            rw [hq]; zify [Nat.mul_le_mul_left q (Nat.mod_le (x.val + y.val) d)]; nlinarith
          rw [this]; exact dvd_mul_right d' _
        have hle : q * ((x.val + y.val) % d) ≤ q * (x.val + y.val) :=
          Nat.mul_le_mul_left q (Nat.mod_le _ _)
        rw [hEq, ← Nat.cast_add, ← mul_add]
        have h0 : (((q * (x.val + y.val) - q * ((x.val + y.val) % d) : ℕ) : ZMod d')) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_diff
        rw [Nat.cast_sub hle, sub_eq_zero] at h0
        exact h0.symm }
  let modD : ZMod d' →+* ZMod d := ZMod.castHom (⟨q, hq⟩ : d ∣ d') (ZMod d)
  let L' : AddSubgroup (ZdPhase d' st.m) :=
    { carrier := {w | ∃ l ∈ st.L, ∀ i j,
        (w i).1 j = qMul ((l i).1 j) ∧ modD ((w i).2 j) = (l i).2 j}
      zero_mem' := ⟨0, st.L.zero_mem, fun i j => ⟨by simp, by simp⟩⟩
      add_mem' := by
        rintro w1 w2 ⟨l1, hl1, h1⟩ ⟨l2, hl2, h2⟩
        refine ⟨l1 + l2, st.L.add_mem hl1 hl2, fun i j => ?_⟩
        constructor
        · change (w1 i).1 j + (w2 i).1 j = qMul ((l1 i).1 j + (l2 i).1 j)
          rw [map_add, (h1 i j).1, (h2 i j).1]
        · change modD ((w1 i).2 j + (w2 i).2 j) = (l1 i).2 j + (l2 i).2 j
          rw [map_add, (h1 i j).2, (h2 i j).2]
      neg_mem' := by
        rintro w ⟨l, hl, hw⟩
        refine ⟨-l, st.L.neg_mem hl, fun i j => ?_⟩
        constructor
        · change -(w i).1 j = qMul (-(l i).1 j); rw [map_neg, (hw i j).1]
        · change modD (-(w i).2 j) = -(l i).2 j; rw [map_neg, (hw i j).2] }
  have hmul_q : ∀ (a : ZMod d) (b : ZMod d'), qMul a * b = qMul (a * modD b) := by
    intro a b
    have hbm : (modD b).val = b.val % d := by
      have h1 : modD b = (b.val : ZMod d) := by
        have hb := ZMod.natCast_zmod_val b
        conv_lhs => rw [← hb]
        exact map_natCast modD b.val
      rw [h1, ZMod.val_natCast]
    have hmul_val : (a * modD b).val = (a.val * (b.val % d)) % d := by
      rw [ZMod.val_mul, hbm]
    change ((q * a.val : ℕ) : ZMod d') * b = ((q * (a * modD b).val : ℕ) : ZMod d')
    rw [hmul_val]
    have hcast : ((q * a.val : ℕ) : ZMod d') * b = ((q * a.val * b.val : ℕ) : ZMod d') := by
      have hb := ZMod.natCast_zmod_val b
      conv_lhs => rw [← hb]
      rw [← Nat.cast_mul]
    rw [hcast]
    have hcong : q * a.val * b.val ≡ q * ((a.val * (b.val % d)) % d) [MOD d'] := by
      change (q * a.val * b.val) % d' = (q * ((a.val * (b.val % d)) % d)) % d'
      generalize hbv : b.val = bv
      rw [hq, mul_comm d q, mul_assoc q a.val bv,
          Nat.mul_mod_mul_left q (a.val * bv) d,
          Nat.mul_mod_mul_left q ((a.val * (bv % d)) % d) d]
      congr 1
      rw [Nat.mod_mod, Nat.mul_mod, Nat.mul_mod a.val (bv % d), Nat.mod_mod]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
  have hiso' : ∀ u ∈ L', ∀ v ∈ L', ωZd u v = 0 := by
    rintro u ⟨lu, hlu, hu⟩ v ⟨lv, hlv, hv⟩
    unfold ωZd
    have hterm : ∀ i : Fin n, ωLocZd (u i) (v i) = qMul (ωLocZd (lu i) (lv i)) := by
      intro i
      unfold ωLocZd
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hu i j).1, (hv i j).1, hmul_q, mul_comm ((u i).2 j) (qMul ((lv i).1 j)), hmul_q,
          (hv i j).2, (hu i j).2, map_sub, mul_comm ((lv i).1 j) ((lu i).2 j)]
    have hsum : ∑ i : Fin n, ωLocZd (u i) (v i) = qMul (∑ i : Fin n, ωLocZd (lu i) (lv i)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum]
    have h0 : ∑ i : Fin n, ωLocZd (lu i) (lv i) = 0 := st.iso lu hlu lv hlv
    rw [h0, map_zero]
  -- Projection cardinality on any `X : Finset (Fin n)`: `|pr_X L'| = |pr_X L| * q^(∑_{i ∈ X} st.m i)`.
  have hproj_card : ∀ X : Finset (Fin n),
      Nat.card ↥(L'.map (projCoords X)) =
        Nat.card ↥(st.L.map (projCoords X)) * q ^ (∑ i ∈ X, st.m i) := by
    intro X
    have hq_inj : Function.Injective qMul := by
      intro a b hab
      have h0 : qMul (a - b) = 0 := by rw [map_sub, hab, sub_self]
      suffices a - b = 0 from sub_eq_zero.mp this
      set x := a - b
      have hdvd' : d' ∣ q * x.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
      rw [hq, mul_comm d q] at hdvd'
      have hdvd_x : d ∣ x.val := (mul_dvd_mul_iff_left hq_pos.ne').mp hdvd'
      have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_x x.val_lt
      exact (ZMod.val_eq_zero x).mp hx0
    let πXFun : ↥(L'.map (projCoords X)) → ↥(st.L.map (projCoords X)) := fun v =>
      let hw := Classical.choose_spec (AddSubgroup.mem_map.mp v.2)
      let l := Classical.choose hw.1
      have hl := Classical.choose_spec hw.1
      ⟨projCoords X l, AddSubgroup.mem_map.mpr ⟨l, hl.1, rfl⟩⟩
    have hπX_spec : ∀ (v : ↥(L'.map (projCoords X))) (i : Fin n),
        (i ∈ X → ∀ j, qMul (((πXFun v).1 i).1 j) = (v.1 i).1 j ∧ ((πXFun v).1 i).2 j = modD ((v.1 i).2 j)) ∧
        (i ∉ X → (πXFun v).1 i = 0) := by
      intro v i
      have hw := Classical.choose_spec (AddSubgroup.mem_map.mp v.2)
      have hl := Classical.choose_spec hw.1
      constructor
      · intro hi j
        have hvi := congrFun hw.2 i
        simp only [projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hi, ↓reduceIte] at hvi
        constructor
        · change qMul ((if i ∈ X then Classical.choose hw.1 i else 0).1 j) = (v.1 i).1 j
          simp only [hi, ↓reduceIte]
          exact (hl.2 i j).1.symm.trans (congrFun (congrArg Prod.fst hvi) j)
        · change (if i ∈ X then Classical.choose hw.1 i else 0).2 j = modD ((v.1 i).2 j)
          simp only [hi, ↓reduceIte]
          exact (hl.2 i j).2.symm.trans (congrArg modD (congrFun (congrArg Prod.snd hvi) j))
      · intro hi
        change (if i ∈ X then Classical.choose hw.1 i else 0) = 0
        simp [hi]
    let πX : ↥(L'.map (projCoords X)) →+ ↥(st.L.map (projCoords X)) :=
      { toFun := πXFun
        map_zero' := by
          apply Subtype.ext; funext i
          by_cases hi : i ∈ X
          · have hs := (hπX_spec 0 i).1 hi
            apply Prod.ext <;> funext j
            · exact hq_inj (by
                change qMul (((πXFun 0).1 i).1 j) = qMul 0
                rw [(hs j).1]
                change (0 : ZMod d') = qMul 0
                exact (map_zero qMul).symm)
            · change ((πXFun 0).1 i).2 j = 0
              rw [(hs j).2]; exact map_zero modD
          · exact (hπX_spec 0 i).2 hi
        map_add' := fun v1 v2 => by
          apply Subtype.ext; funext i
          by_cases hi : i ∈ X
          · have hs1 := (hπX_spec v1 i).1 hi
            have hs2 := (hπX_spec v2 i).1 hi
            have hs12 := (hπX_spec (v1 + v2) i).1 hi
            apply Prod.ext <;> funext j
            · exact hq_inj (by
                change qMul (((πXFun (v1 + v2)).1 i).1 j) = qMul (((πXFun v1).1 i).1 j + ((πXFun v2).1 i).1 j)
                rw [map_add, (hs12 j).1, (hs1 j).1, (hs2 j).1]; rfl)
            · change ((πXFun (v1 + v2)).1 i).2 j = ((πXFun v1).1 i).2 j + ((πXFun v2).1 i).2 j
              rw [(hs12 j).2, (hs1 j).2, (hs2 j).2, ← map_add]; rfl
          · change (πXFun (v1 + v2)).1 i = (πXFun v1).1 i + (πXFun v2).1 i
            rw [(hπX_spec (v1 + v2) i).2 hi, (hπX_spec v1 i).2 hi, (hπX_spec v2 i).2 hi, add_zero] }
    have hπ_surj : Function.Surjective πX := by
      rintro ⟨u, hu⟩
      rcases AddSubgroup.mem_map.mp hu with ⟨l, hl, rfl⟩
      let w : ZdPhase d' st.m := fun i => (fun j => qMul ((l i).1 j), fun j => ((l i).2 j).val)
      have hw : w ∈ L' := ⟨l, hl, fun i j => ⟨rfl, by
        change modD (((l i).2 j).val : ZMod d') = (l i).2 j
        rw [map_natCast, ZMod.natCast_zmod_val]⟩⟩
      let v : ↥(L'.map (projCoords X)) := ⟨projCoords X w, AddSubgroup.mem_map.mpr ⟨w, hw, rfl⟩⟩
      refine ⟨v, ?_⟩
      apply Subtype.ext; funext i
      by_cases hi : i ∈ X
      · have hs := (hπX_spec v i).1 hi
        apply Prod.ext <;> funext j
        · exact hq_inj (by
            change qMul (((πXFun v).1 i).1 j) = qMul ((projCoords X l i).1 j)
            rw [(hs j).1]
            change (if i ∈ X then w i else 0).1 j = qMul ((if i ∈ X then l i else 0).1 j)
            simp [hi, w])
        · change ((πXFun v).1 i).2 j = (projCoords X l i).2 j
          rw [(hs j).2]
          change modD ((if i ∈ X then w i else 0).2 j) = (if i ∈ X then l i else 0).2 j
          simp only [hi, ↓reduceIte, w]
          rw [map_natCast, ZMod.natCast_zmod_val]
      · change (πXFun v).1 i = projCoords X l i
        rw [(hπX_spec v i).2 hi]
        change (0 : LocZd d (st.m i)) = if i ∈ X then l i else 0
        simp [hi]
    have eKer : ↥πX.ker ≃ (∀ i : ↥X, Fin (st.m i.1) → {y : ZMod d' // modD y = 0}) :=
      { toFun := fun v i j => ⟨(v.1.1 i.1).2 j, by
          have hs := (hπX_spec v.1 i.1).1 i.2 j
          have hk0 : ((πXFun v.1).1 i.1).2 j = 0 :=
            congrFun (congrArg Prod.snd (congrFun (congrArg Subtype.val v.2) i.1)) j
          rw [← hs.2, hk0]⟩
        invFun := fun f =>
          let w : ZdPhase d' st.m := fun i =>
            if hi : i ∈ X then (0, fun j => (f ⟨i, hi⟩ j).1) else 0
          have hw : w ∈ L' := ⟨0, st.L.zero_mem, fun i j => by
            by_cases hi : i ∈ X
            · exact ⟨by simp [w, hi], by simp [w, hi, (f ⟨i, hi⟩ j).2]⟩
            · exact ⟨by simp [w, hi], by simp [w, hi]⟩⟩
          have hpr : projCoords X w = w := by funext i; by_cases hi : i ∈ X <;> simp [projCoords, w, hi]
          let v : ↥(L'.map (projCoords X)) := ⟨w, AddSubgroup.mem_map.mpr ⟨w, hw, hpr⟩⟩
          ⟨v, by
            apply Subtype.ext; funext i
            by_cases hi : i ∈ X
            · have hs := (hπX_spec v i).1 hi
              apply Prod.ext <;> funext j
              · exact hq_inj (by
                  change qMul (((πXFun v).1 i).1 j) = qMul 0
                  rw [(hs j).1, map_zero]; simp [v, w, hi])
              · change ((πXFun v).1 i).2 j = 0
                rw [(hs j).2]; simp [v, w, hi, (f ⟨i, hi⟩ j).2]
            · exact (hπX_spec v i).2 hi⟩
        left_inv := fun v => by
          apply Subtype.ext; apply Subtype.ext; funext i
          by_cases hi : i ∈ X
          · have hs := (hπX_spec v.1 i).1 hi
            have hk0 : ((πXFun v.1).1 i).1 = 0 :=
              congrArg Prod.fst (congrFun (congrArg Subtype.val v.2) i)
            apply Prod.ext <;> funext j
            · simp only [hi, ↓reduceDIte]
              change (0 : ZMod d') = (v.1.1 i).1 j
              rw [← (hs j).1, hk0, Pi.zero_apply, map_zero]
            · simp [hi]
          · rcases AddSubgroup.mem_map.mp v.1.2 with ⟨w', _, hw'⟩
            have h0 : v.1.1 i = 0 := by rw [← hw']; simp [projCoords, hi]
            simp [hi, h0]
        right_inv := fun f => by funext i j; apply Subtype.ext; simp [i.2] }
    have hcard_modKer : Nat.card {y : ZMod d' // modD y = 0} = q := by
      have hm := nat_card_eq_range_mul_ker modD.toAddMonoidHom
      have hsurj : Function.Surjective modD.toAddMonoidHom := ZMod.castHom_surjective (⟨q, hq⟩ : d ∣ d')
      have hrg : Nat.card ↥modD.toAddMonoidHom.range = d := by
        have e : ↥modD.toAddMonoidHom.range ≃ ZMod d :=
          { toFun := Subtype.val, invFun := fun x => ⟨x, hsurj x⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
      have eK : ↥modD.toAddMonoidHom.ker ≃ {y : ZMod d' // modD y = 0} :=
        { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun p => ⟨p.1, p.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_eq_fintype_card, ZMod.card, hrg, Nat.card_congr eK] at hm
      have hm' : d * q = d * Nat.card {y : ZMod d' // modD y = 0} := hq.symm.trans hm
      exact Nat.eq_of_mul_eq_mul_left (by omega) hm'.symm
    have hcard_ker : Nat.card ↥πX.ker = q ^ (∑ i ∈ X, st.m i) := by
      rw [Nat.card_congr eKer, Nat.card_eq_fintype_card, Fintype.card_pi]
      simp_rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard_modKer]
      rw [Finset.prod_coe_sort (s := X) (f := fun i => q ^ st.m i), Finset.prod_pow_eq_pow_sum]
    have hcard_π := nat_card_eq_range_mul_ker πX
    have hrg_π : Nat.card ↥πX.range = Nat.card ↥(st.L.map (projCoords X)) := by
      have e : ↥πX.range ≃ ↥(st.L.map (projCoords X)) :=
        { toFun := Subtype.val, invFun := fun x => ⟨x, hπ_surj x⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact Nat.card_congr e
    rw [hrg_π, hcard_ker] at hcard_π
    exact hcard_π
  have hcard_L' : Nat.card ↥L' = d' ^ (∑ i : Fin n, st.m i) := by
    have hU := hproj_card Finset.univ
    have hmapU : ∀ {k : ℕ} [NeZero k] (U : AddSubgroup (ZdPhase k st.m)),
        U.map (projCoords (Finset.univ : Finset (Fin n))) = U := by
      intro k _ U; ext v; simp only [AddSubgroup.mem_map]
      exact ⟨fun ⟨u, hu, he⟩ => (by funext i; simpa [projCoords] using congrFun he i : u = v) ▸ hu,
             fun hv => ⟨v, hv, by funext i; simp [projCoords]⟩⟩
    rw [hmapU L', hmapU st.L, st.card_L, ← Nat.mul_pow, ← hq] at hU
    exact hU
  let st' : ZdStabState d' n := ZdStabState.ofIsoCard hd' st.m L' hiso' hcard_L'
  refine ⟨st', fun X => ?_⟩
  unfold ZdStabState.entropy
  change Real.log ↑(Nat.card ↥(L'.map (projCoords X))) - (∑ i ∈ X, (st.m i : ℝ)) * Real.log ↑d' =
    Real.log ↑(Nat.card ↥(st.L.map (projCoords X))) - (∑ i ∈ X, (st.m i : ℝ)) * Real.log ↑d
  have hcast : (Nat.card ↥(L'.map (projCoords X)) : ℝ) =
      (Nat.card ↥(st.L.map (projCoords X)) : ℝ) * (q : ℝ) ^ (∑ i ∈ X, st.m i) := by
    exact_mod_cast hproj_card X
  have hd'_log : Real.log (d' : ℝ) = Real.log (d : ℝ) + Real.log (q : ℝ) := by
    have hc : (d' : ℝ) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hq
    rw [hc, Real.log_mul (by positivity) (by positivity)]
  rw [hcast,
      Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _))
        (pow_ne_zero _ (ne_of_gt (Nat.cast_pos.mpr hq_pos))),
      Real.log_pow, Nat.cast_sum, hd'_log]
  ring

/-- **M1 Theorem 6 (`thm:twopowers`, Powers of two chain)**:
For all `n ≥ 7` (`≥ 6` visible parties + purifier), `a ≥ 1`, and `d ≥ 2`:
every `Z_d` stabilizer entropy vector lies in the conic hull of `Z_{2^a}` stabilizer entropy vectors
**if and only if `d ∣ 2^a`**. -/
theorem thm6_twopower_chain {a d n : ℕ} [NeZero d] (ha : 1 ≤ a) (hd : 2 ≤ d) (hn : 7 ≤ n) :
    (∀ st : ZdStabState d n, ∃ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState (2 ^ a) n),
      (∀ i, 0 ≤ w i) ∧ ∀ X : Finset (Fin n), st.entropy X = ∑ i : Fin k, w i * (sts i).entropy X) ↔
    d ∣ 2 ^ a := by
  have h2a_ge2 : 2 ≤ 2 ^ a := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    simpa using this
  constructor
  · intro hinc
    by_contra hndvd
    let emb6 : Finset (Fin 7) → Finset (Fin n) := fun T =>
      T.biUnion fun i =>
        if i.1 < 6 then {⟨i.1, by omega⟩}
        else Finset.univ.filter (fun j : Fin n => 6 ≤ j.1)
    -- Helper: if `S_w` is realized by a `ZdStabState d n` with `f^(a)(S_w) < 0`, contradiction!
    have hcontra : ∀ (sw : ZdStabState d n),
        evalSparse7 form_f12 (fun T => sw.entropy (emb6 T)) +
          (1 - 1 / (a : ℝ)) * uZ7 (fun T => sw.entropy (emb6 T)) < 0 → False := by
      intro sw hneg
      rcases hinc sw with ⟨k, w, sts, hw, hcomb⟩
      have hlin_f : ∀ l : List (Nat × Int),
          evalSparse7 l (fun T => sw.entropy (emb6 T)) =
            ∑ i : Fin k, w i * evalSparse7 l (fun T => (sts i).entropy (emb6 T)) := by
        intro l
        induction l with
        | nil => simp [evalSparse7]
        | cons p tl ih =>
          rcases p with ⟨m, c⟩
          simp only [evalSparse7, hcomb (emb6 (maskToFinset7 m)), ih]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      have hlin_u : uZ7 (fun T => sw.entropy (emb6 T)) =
          ∑ i : Fin k, w i * uZ7 (fun T => (sts i).entropy (emb6 T)) := by
        unfold uZ7
        simp only [hcomb]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hsum_nn : 0 ≤ ∑ i : Fin k, w i *
          (evalSparse7 form_f12 (fun T => (sts i).entropy (emb6 T)) +
            (1 - 1 / (a : ℝ)) * uZ7 (fun T => (sts i).entropy (emb6 T))) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (restrict_to_first_six_f_a ha hn (sts i))
      have htot : evalSparse7 form_f12 (fun T => sw.entropy (emb6 T)) +
          (1 - 1 / (a : ℝ)) * uZ7 (fun T => sw.entropy (emb6 T)) =
          ∑ i : Fin k, w i * (evalSparse7 form_f12 (fun T => (sts i).entropy (emb6 T)) +
            (1 - 1 / (a : ℝ)) * uZ7 (fun T => (sts i).entropy (emb6 T))) := by
        rw [hlin_f form_f12, hlin_u, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    -- Helper: padding `sevenPointCSSState m` preserves `emb6` entropies.
    have hpad_ent : ∀ (m : ℕ) [NeZero m] (hm : 2 ≤ m) (T : Finset (Fin 7)),
        (padZdStabState hn (sevenPointCSSState m hm)).entropy (emb6 T) =
          (sevenPointCSSState m hm).entropy T :=
      fun m _ hm T => padZdStabState_emb6_entropy hn (sevenPointCSSState m hm) T
    -- Case split: either `d` has an odd prime factor `p`, or `d = 2^j` with `j > a`.
    by_cases hpow2 : ∃ j : ℕ, d = 2 ^ j
    · rcases hpow2 with ⟨j, rfl⟩
      have hja : a < j := by
        by_contra hle
        exact hndvd (Nat.pow_dvd_pow 2 (by omega))
      let sw := padZdStabState hn (sevenPointCSSState (2 ^ j) hd)
      apply hcontra sw
      have hfn : (fun T => sw.entropy (emb6 T)) = (sevenPointCSSState (2 ^ j) hd).entropy :=
        funext (hpad_ent (2 ^ j) hd)
      rw [hfn]
      have hev := sevenPointCSSState_eval_f12_and_uZ (2 ^ j) hd
      rw [hev.1, hev.2]
      have hgcd : Nat.gcd 2 (2 ^ j) = 2 := by
        have h2d : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
        exact Nat.gcd_eq_left h2d
      have hdiv : 2 ^ j / Nat.gcd 2 (2 ^ j) = 2 ^ (j - 1) := by
        rw [hgcd]
        have hj1 : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hj1, pow_succ]
        exact Nat.mul_div_cancel _ (by decide)
      rw [hdiv, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hjaR : (a : ℝ) < (j : ℝ) := by exact_mod_cast hja
      have hj1R : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ j)
      rw [hj1R]
      have hcoeff : -((j : ℝ) - 1) + (1 - 1 / (a : ℝ)) * (j : ℝ) = 1 - (j : ℝ) / (a : ℝ) := by
        field_simp [ha_pos.ne']; ring
      have hlt0 : 1 - (j : ℝ) / (a : ℝ) < 0 := by
        rw [sub_lt_zero, one_lt_div ha_pos]; exact hjaR
      nlinarith
    · -- `d` is not a power of 2, so `d` has an odd prime factor `p ∣ d`.
      have hex_odd_p : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ d := by
        suffices ∀ m : ℕ, 2 ≤ m → (¬ ∃ j : ℕ, m = 2 ^ j) → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m from
          this d hd hpow2
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm2 hnot2
          by_cases h2m : 2 ∣ m
          · rcases h2m with ⟨k, rfl⟩
            by_cases hk2 : k < 2
            · have hk1 : k = 1 := by omega
              subst hk1
              exact False.elim (hnot2 ⟨1, by ring⟩)
            · have hknot2 : ¬ ∃ j : ℕ, k = 2 ^ j := by
                rintro ⟨j, rfl⟩; exact hnot2 ⟨j + 1, by rw [pow_succ']⟩
              rcases ih k (by omega) (by omega) hknot2 with ⟨p, hp1, hp2, hpk⟩
              exact ⟨p, hp1, hp2, dvd_mul_of_dvd_right hpk 2⟩
          · refine ⟨m.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd m⟩
            intro heq; exact h2m (heq ▸ Nat.minFac_dvd m)
      rcases hex_odd_p with ⟨p, hp_prime, hp_ne2, hp_dvd⟩
      have hp_ge3 : 3 ≤ p := by have := hp_prime.two_le; omega
      let _ : NeZero p := ⟨hp_prime.ne_zero⟩
      let sp := padZdStabState hn (sevenPointCSSState p (by omega))
      rcases zdStabState_divisibility_embed (by omega) hd hp_dvd sp with ⟨sw, hsw_eq⟩
      apply hcontra sw
      have hfn : (fun T => sw.entropy (emb6 T)) = (sevenPointCSSState p (by omega)).entropy :=
        funext fun T => (hsw_eq (emb6 T)).trans (hpad_ent p (by omega) T)
      rw [hfn]
      have hev := sevenPointCSSState_eval_f12_and_uZ p (by omega)
      rw [hev.1, hev.2]
      have hgcd : Nat.gcd 2 p = 1 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h).symm)
      rw [hgcd, Nat.div_one]
      have hlogp : (0 : ℝ) < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hinv_pos : (0 : ℝ) < 1 / (a : ℝ) := one_div_pos.mpr ha_pos
      have hsimp : -Real.log (p : ℝ) + (1 - 1 / (a : ℝ)) * Real.log (p : ℝ) = -(1 / (a : ℝ)) * Real.log (p : ℝ) := by ring
      rw [hsimp]
      nlinarith
  · intro hdvd st
    rcases zdStabState_divisibility_embed hd h2a_ge2 hdvd st with ⟨st', hst'⟩
    refine ⟨1, fun _ => 1, fun _ => st', fun _ => zero_le_one, fun X => ?_⟩
    simp [hst' X]

end SevenPointAndTheorems

end M1Lean

