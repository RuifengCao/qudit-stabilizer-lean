module

public import M1Lean.Blindness
public import M1Lean.AbelianPhaseSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# M1 Lemma 1 at `t = 2, M = 3` for Finite Abelian Subgroup Arrangements (`LB_2` and `LA_2`)

Formalizes the proof of M1 Lemma 1 (`appC_lemma1.tex`, Steps 0–5 for `LB` and Steps 1–4 for `LA`)
at `t = 2, M = 3` for arbitrary finite abelian groups `V` and arbitrary subgroup arrangements
`U : Fin 7 → AddSubgroup V`:
- `lemma1_LB2_odd`: if `Odd (Fintype.card V)`, then `0 ≤ evalSparse7 form_lb2 (subgroupPolymatroid U).val`.
- `lemma1_LA2_two_torsion`: if `∀ v : V, (2 : ℕ) • v = 0`, then `0 ≤ evalSparse7 form_la2 (subgroupPolymatroid U).val`.
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

section SubgroupRankCalculus

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]

theorem subgroupRank_nonneg (A : AddSubgroup V) : 0 ≤ subgroupRank A := by
  have := subgroupRank_mono (bot_le : (⊥ : AddSubgroup V) ≤ A)
  linarith [subgroupRank_bot (V := V)]

theorem subgroupRank_sup_le (A B : AddSubgroup V) :
    subgroupRank (A ⊔ B) ≤ subgroupRank A + subgroupRank B := by
  have h1 := subgroupRank_modular A B
  have h2 := subgroupRank_nonneg (A ⊓ B)
  linarith

/-- `(F1)` for two subgroups: `rank X - rank (X ⊓ W1 ⊓ W2) ≤ (rank X - rank (X ⊓ W1)) + (rank X - rank (X ⊓ W2))`. -/
theorem subgroupRank_F1_two (X W1 W2 : AddSubgroup V) :
    subgroupRank X - subgroupRank (X ⊓ W1 ⊓ W2) ≤
      (subgroupRank X - subgroupRank (X ⊓ W1)) + (subgroupRank X - subgroupRank (X ⊓ W2)) := by
  have hmod := subgroupRank_modular (X ⊓ W1) (X ⊓ W2)
  have hsup : (X ⊓ W1) ⊔ (X ⊓ W2) ≤ X := sup_le inf_le_left inf_le_left
  have hinf : (X ⊓ W1) ⊓ (X ⊓ W2) = X ⊓ W1 ⊓ W2 := by
    ext v; simp [and_assoc, and_left_comm]
  have hle := subgroupRank_mono hsup
  rw [hinf] at hmod
  linarith

/-- `(F1)` for three subgroups. -/
theorem subgroupRank_F1_three (X W1 W2 W3 : AddSubgroup V) :
    subgroupRank X - subgroupRank (X ⊓ W1 ⊓ W2 ⊓ W3) ≤
      (subgroupRank X - subgroupRank (X ⊓ W1)) +
      (subgroupRank X - subgroupRank (X ⊓ W2)) +
      (subgroupRank X - subgroupRank (X ⊓ W3)) := by
  have h1 := subgroupRank_F1_two X (W1 ⊓ W2) W3
  have h2 := subgroupRank_F1_two X W1 W2
  have heq1 : X ⊓ (W1 ⊓ W2) = X ⊓ W1 ⊓ W2 := (inf_assoc X W1 W2).symm
  rw [heq1] at h1
  linarith

/-- `(F2)`: if `W1 ≤ W2`, then `rank X - rank (X ⊓ W1) ≤ (rank X - rank (X ⊓ W2)) + (rank W2 - rank W1)`. -/
theorem subgroupRank_F2 (X : AddSubgroup V) {W1 W2 : AddSubgroup V} (hW : W1 ≤ W2) :
    subgroupRank X - subgroupRank (X ⊓ W1) ≤
      (subgroupRank X - subgroupRank (X ⊓ W2)) + (subgroupRank W2 - subgroupRank W1) := by
  have hmod := subgroupRank_modular (X ⊓ W2) W1
  have hsup : (X ⊓ W2) ⊔ W1 ≤ W2 := sup_le inf_le_right hW
  have hinf : (X ⊓ W2) ⊓ W1 = X ⊓ W1 := by
    rw [inf_assoc, inf_eq_right.mpr hW]
  have hle := subgroupRank_mono hsup
  rw [hinf] at hmod
  linarith

/-- Replacing a summand `X` by a subgroup `X' ≤ X` reduces the rank of `X ⊔ Y` by at most `rank X - rank X'`. -/
theorem subgroupRank_sup_sub_le {X' X : AddSubgroup V} (hX : X' ≤ X) (Y : AddSubgroup V) :
    subgroupRank (X ⊔ Y) - subgroupRank (X' ⊔ Y) ≤ subgroupRank X - subgroupRank X' := by
  have hmod := subgroupRank_modular X (X' ⊔ Y)
  have hsup : X ⊔ (X' ⊔ Y) = X ⊔ Y := by
    rw [← sup_assoc, sup_eq_left.mpr hX]
  have hinf : X' ≤ X ⊓ (X' ⊔ Y) := le_inf hX le_sup_left
  have hle := subgroupRank_mono hinf
  rw [hsup] at hmod
  linarith

/-- Exact rank-nullity for additive homomorphisms: `rank (H.map f) + rank (H ⊓ f.ker) = rank H`. -/
theorem subgroupRank_map_add_ker (f : V →+ W) (H : AddSubgroup V) :
    subgroupRank (H.map f) + subgroupRank (H ⊓ f.ker) = subgroupRank H := by
  let g : ↥H →+ W := f.comp H.subtype
  have hrange : g.range = H.map f := by
    ext w; simp [g, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  have eKer : ↥g.ker ≃ ↥(H ⊓ f.ker) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by ext; rfl }
  have hcard := nat_card_eq_range_mul_ker g
  rw [hrange, Nat.card_congr eKer] at hcard
  unfold subgroupRank
  rw [← Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos (H.map f)))
        (ne_of_gt (nat_card_subgroup_cast_pos (H ⊓ f.ker)))]
  congr 1
  exact_mod_cast hcard.symm

theorem subgroupRank_map_le (f : V →+ W) (H : AddSubgroup V) :
    subgroupRank (H.map f) ≤ subgroupRank H := by
  have h1 := subgroupRank_map_add_ker f H
  have h2 := subgroupRank_nonneg (H ⊓ f.ker)
  linarith

theorem subgroupRank_le_map_add_ker (f : V →+ W) (H : AddSubgroup V) :
    subgroupRank H ≤ subgroupRank (H.map f) + subgroupRank f.ker := by
  have h1 := subgroupRank_map_add_ker f H
  have h2 := subgroupRank_mono (inf_le_right : H ⊓ f.ker ≤ f.ker)
  linarith

/-- Quotients of odd-order finite abelian groups have odd order (by Lagrange's theorem). -/
theorem odd_card_quotient_of_odd (hodd : Odd (Fintype.card V)) (O : AddSubgroup V)
    [Fintype (V ⧸ O)] :
    Odd (Fintype.card (V ⧸ O)) := by
  classical
  have hcard := AddSubgroup.card_mul_index O
  have h1 : Nat.card (V ⧸ O) = Fintype.card (V ⧸ O) := Nat.card_eq_fintype_card
  have h2 : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hmul : Fintype.card ↥O * Fintype.card (V ⧸ O) = Fintype.card V := by
    have hind : O.index = Nat.card (V ⧸ O) := rfl
    rw [hind, h1, h2, Nat.card_eq_fintype_card] at hcard
    exact hcard
  rw [← hmul] at hodd
  exact (Nat.odd_mul.mp hodd).2

end SubgroupRankCalculus

/-! ## Step 0: Separating `A1, A2, A3` modulo `O = O1 ⊔ O2 ⊔ O3` -/

section Step0

variable {V : Type*} [AddCommGroup V]

/-- Setup for Step 0 of M1 Lemma 1 at `M = 3`: the overlap subgroup `O = O1 ⊔ O2 ⊔ O3`,
the quotient map `q : V →+ V ⧸ O`, and the direct-sum decomposition of `A.map q`. -/
private structure Step0Data (A1 A2 A3 : AddSubgroup V) where
  O : AddSubgroup V
  hO_le_1 : O ≤ A2 ⊔ A3
  hO_le_2 : O ≤ A1 ⊔ A3
  hO_le_3 : O ≤ A1 ⊔ A2
  hO_rank : subgroupRank O ≤ 3 * (subgroupRank A1 + subgroupRank A2 + subgroupRank A3 - subgroupRank (A1 ⊔ A2 ⊔ A3))
  eDir : ↥(A1.map (QuotientAddGroup.mk' O)) × ↥(A2.map (QuotientAddGroup.mk' O)) ×
      ↥(A3.map (QuotientAddGroup.mk' O)) ≃+ ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' O))
  heDir_apply : ∀ p, (eDir p).1 = p.1.1 + p.2.1.1 + p.2.2.1

private lemma exists_step0 [Fintype V] (A1 A2 A3 : AddSubgroup V) :
    Nonempty (Step0Data A1 A2 A3) := by
  classical
  let O1 : AddSubgroup V := A1 ⊓ (A2 ⊔ A3)
  let O2 : AddSubgroup V := A2 ⊓ (A1 ⊔ A3)
  let O3 : AddSubgroup V := A3 ⊓ (A1 ⊔ A2)
  let O : AddSubgroup V := O1 ⊔ O2 ⊔ O3
  let q : V →+ V ⧸ O := QuotientAddGroup.mk' O
  have hO_le_1 : O ≤ A2 ⊔ A3 :=
    sup_le (sup_le inf_le_right (inf_le_left.trans le_sup_left)) (inf_le_left.trans le_sup_right)
  have hO_le_2 : O ≤ A1 ⊔ A3 :=
    sup_le (sup_le (inf_le_left.trans le_sup_left) inf_le_right) (inf_le_left.trans le_sup_right)
  have hO_le_3 : O ≤ A1 ⊔ A2 :=
    sup_le (sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)) inf_le_right
  have hO_rank : subgroupRank O ≤
      3 * (subgroupRank A1 + subgroupRank A2 + subgroupRank A3 - subgroupRank (A1 ⊔ A2 ⊔ A3)) := by
    have h1 := subgroupRank_modular A1 (A2 ⊔ A3)
    have h1' : A1 ⊔ (A2 ⊔ A3) = A1 ⊔ A2 ⊔ A3 := (sup_assoc A1 A2 A3).symm
    have h1s := subgroupRank_sup_le A2 A3
    have h2 := subgroupRank_modular A2 (A1 ⊔ A3)
    have h2' : A2 ⊔ (A1 ⊔ A3) = A1 ⊔ A2 ⊔ A3 := by rw [sup_left_comm, sup_assoc]
    have h2s := subgroupRank_sup_le A1 A3
    have h3 := subgroupRank_modular A3 (A1 ⊔ A2)
    have h3' : A3 ⊔ (A1 ⊔ A2) = A1 ⊔ A2 ⊔ A3 := sup_comm A3 (A1 ⊔ A2)
    have h3s := subgroupRank_sup_le A1 A2
    have hO12 := subgroupRank_sup_le (O1 ⊔ O2) O3
    have hO12' := subgroupRank_sup_le O1 O2
    rw [h1'] at h1; rw [h2'] at h2; rw [h3'] at h3
    linarith
  let addSum : ↥(A1.map q) × ↥(A2.map q) × ↥(A3.map q) →+ ↥((A1 ⊔ A2 ⊔ A3).map q) :=
    { toFun := fun p =>
        ⟨p.1.1 + p.2.1.1 + p.2.2.1, by
          rcases p.1.2 with ⟨a1, ha1, h1⟩
          rcases p.2.1.2 with ⟨a2, ha2, h2⟩
          rcases p.2.2.2 with ⟨a3, ha3, h3⟩
          refine ⟨a1 + a2 + a3, AddSubgroup.add_mem _ (AddSubgroup.add_mem _
            (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left ha1))
            (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ha2)))
            (AddSubgroup.mem_sup_right ha3), ?_⟩
          rw [map_add, map_add, h1, h2, h3]⟩
      map_zero' := by ext; simp
      map_add' := fun p1 p2 => by
        ext
        change (p1.1.1 + p2.1.1) + (p1.2.1.1 + p2.2.1.1) + (p1.2.2.1 + p2.2.2.1) =
          (p1.1.1 + p1.2.1.1 + p1.2.2.1) + (p2.1.1 + p2.2.1.1 + p2.2.2.1)
        abel }
  have hsurj : Function.Surjective addSum := by
    rintro ⟨y, ⟨a, ha, rfl⟩⟩
    rcases AddSubgroup.mem_sup.mp ha with ⟨a12, ha12, a3, ha3, ha_eq⟩
    rcases AddSubgroup.mem_sup.mp ha12 with ⟨a1, ha1, a2, ha2, ha12_eq⟩
    refine ⟨(⟨q a1, ⟨a1, ha1, rfl⟩⟩, ⟨q a2, ⟨a2, ha2, rfl⟩⟩, ⟨q a3, ⟨a3, ha3, rfl⟩⟩), ?_⟩
    apply Subtype.ext
    change q a1 + q a2 + q a3 = q a
    rw [← map_add, ← map_add, ha12_eq, ha_eq]
  have hinj : Function.Injective addSum := by
    intro p1 p2 hpeq
    have hzero : addSum (p1 - p2) = 0 := by rw [map_sub, hpeq, sub_self]
    suffices h0 : p1 - p2 = 0 from sub_eq_zero.mp h0
    set p := p1 - p2
    have hsum0 : p.1.1 + p.2.1.1 + p.2.2.1 = 0 := congrArg Subtype.val hzero
    rcases p.1.2 with ⟨a1, ha1, h1⟩
    rcases p.2.1.2 with ⟨a2, ha2, h2⟩
    rcases p.2.2.2 with ⟨a3, ha3, h3⟩
    have ha_mem_O : a1 + a2 + a3 ∈ O := by
      have : q (a1 + a2 + a3) = 0 := by rw [map_add, map_add, h1, h2, h3, hsum0]
      exact (QuotientAddGroup.eq_zero_iff _).mp this
    rcases AddSubgroup.mem_sup.mp ha_mem_O with ⟨o12, ho12, o3, ho3, ho_eq⟩
    rcases AddSubgroup.mem_sup.mp ho12 with ⟨o1, ho1, o2, ho2, ho12_eq⟩
    have heq_all : a1 + a2 + a3 = o1 + o2 + o3 := by rw [← ho_eq, ← ho12_eq]
    have ha1_O : a1 ∈ O := by
      have hdiff : a1 - o1 = (o2 - a2) + (o3 - a3) := by
        have := congrArg (fun x => x - o1 - a2 - a3) heq_all
        calc a1 - o1 = (a1 + a2 + a3) - o1 - a2 - a3 := by abel
          _ = (o1 + o2 + o3) - o1 - a2 - a3 := this
          _ = (o2 - a2) + (o3 - a3) := by abel
      have hmemO1 : a1 - o1 ∈ O1 := by
        refine ⟨A1.sub_mem ha1 ho1.1, ?_⟩
        rw [hdiff]
        exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (A2.sub_mem ho2.1 ha2))
          (AddSubgroup.mem_sup_right (A3.sub_mem ho3.1 ha3))
      have : a1 = (a1 - o1) + o1 := by abel
      rw [this]
      exact O.add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left hmemO1))
        (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left ho1))
    have ha2_O : a2 ∈ O := by
      have hdiff : a2 - o2 = (o1 - a1) + (o3 - a3) := by
        have := congrArg (fun x => x - o2 - a1 - a3) heq_all
        calc a2 - o2 = (a1 + a2 + a3) - o2 - a1 - a3 := by abel
          _ = (o1 + o2 + o3) - o2 - a1 - a3 := this
          _ = (o1 - a1) + (o3 - a3) := by abel
      have hmemO2 : a2 - o2 ∈ O2 := by
        refine ⟨A2.sub_mem ha2 ho2.1, ?_⟩
        rw [hdiff]
        exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (A1.sub_mem ho1.1 ha1))
          (AddSubgroup.mem_sup_right (A3.sub_mem ho3.1 ha3))
      have : a2 = (a2 - o2) + o2 := by abel
      rw [this]
      exact O.add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right hmemO2))
        (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ho2))
    have ha3_O : a3 ∈ O := by
      have hdiff : a3 - o3 = (o1 - a1) + (o2 - a2) := by
        have := congrArg (fun x => x - o3 - a1 - a2) heq_all
        calc a3 - o3 = (a1 + a2 + a3) - o3 - a1 - a2 := by abel
          _ = (o1 + o2 + o3) - o3 - a1 - a2 := this
          _ = (o1 - a1) + (o2 - a2) := by abel
      have hmemO3 : a3 - o3 ∈ O3 := by
        refine ⟨A3.sub_mem ha3 ho3.1, ?_⟩
        rw [hdiff]
        exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (A1.sub_mem ho1.1 ha1))
          (AddSubgroup.mem_sup_right (A2.sub_mem ho2.1 ha2))
      have : a3 = (a3 - o3) + o3 := by abel
      rw [this]
      exact O.add_mem (AddSubgroup.mem_sup_right hmemO3) (AddSubgroup.mem_sup_right ho3)
    have hq1 : p.1.1 = 0 := by rw [← h1]; exact (QuotientAddGroup.eq_zero_iff a1).mpr ha1_O
    have hq2 : p.2.1.1 = 0 := by rw [← h2]; exact (QuotientAddGroup.eq_zero_iff a2).mpr ha2_O
    have hq3 : p.2.2.1 = 0 := by rw [← h3]; exact (QuotientAddGroup.eq_zero_iff a3).mpr ha3_O
    exact Prod.ext (Subtype.ext hq1) (Prod.ext (Subtype.ext hq2) (Subtype.ext hq3))
  exact ⟨⟨O, hO_le_1, hO_le_2, hO_le_3, hO_rank, AddEquiv.ofBijective addSum ⟨hinj, hsurj⟩, fun _ => rfl⟩⟩

/-- Coordinates `π1, π2, π3` of the direct-sum decomposition `barA ≃ barA1 × barA2 × barA3`. -/
private def proj1 {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) :
    ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O)) →+
    ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O)) where
  toFun y := d.eDir ((d.eDir.symm y).1, 0, 0)
  map_zero' := by simp
  map_add' x y := by
    have hsplit : ((d.eDir.symm (x + y)).1, (0 : ↥(A2.map (QuotientAddGroup.mk' d.O))),
        (0 : ↥(A3.map (QuotientAddGroup.mk' d.O)))) =
        ((d.eDir.symm x).1, 0, 0) + ((d.eDir.symm y).1, 0, 0) := by
      simp [map_add]
    rw [hsplit, map_add]

private def proj2 {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) :
    ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O)) →+
    ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O)) where
  toFun y := d.eDir (0, (d.eDir.symm y).2.1, 0)
  map_zero' := by simp
  map_add' x y := by
    have hsplit : ((0 : ↥(A1.map (QuotientAddGroup.mk' d.O))), (d.eDir.symm (x + y)).2.1,
        (0 : ↥(A3.map (QuotientAddGroup.mk' d.O)))) =
        (0, (d.eDir.symm x).2.1, 0) + (0, (d.eDir.symm y).2.1, 0) := by
      simp [map_add]
    rw [hsplit, map_add]

private def proj3 {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) :
    ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O)) →+
    ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O)) where
  toFun y := d.eDir (0, 0, (d.eDir.symm y).2.2)
  map_zero' := by simp
  map_add' x y := by
    have hsplit : ((0 : ↥(A1.map (QuotientAddGroup.mk' d.O))),
        (0 : ↥(A2.map (QuotientAddGroup.mk' d.O))), (d.eDir.symm (x + y)).2.2) =
        (0, 0, (d.eDir.symm x).2.2) + (0, 0, (d.eDir.symm y).2.2) := by
      simp [map_add]
    rw [hsplit, map_add]

private lemma proj_sum {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3)
    (y : ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O))) :
    proj1 d y + proj2 d y + proj3 d y = y := by
  simp only [proj1, proj2, proj3, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← map_add, ← map_add]
  have h : ((d.eDir.symm y).1, 0, 0) + (0, (d.eDir.symm y).2.1, 0) + (0, 0, (d.eDir.symm y).2.2) =
      d.eDir.symm y := by ext <;> simp
  rw [h, d.eDir.apply_symm_apply]

private lemma proj_twist {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3)
    (y : ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O))) :
    (y - proj1 d y) + (y - proj2 d y) + (y - proj3 d y) = (2 : ℕ) • y := by
  have hs := proj_sum d y
  rw [two_nsmul]
  calc (y - proj1 d y) + (y - proj2 d y) + (y - proj3 d y)
      = (y + y + y) - (proj1 d y + proj2 d y + proj3 d y) := by abel
    _ = (y + y + y) - y := by rw [hs]
    _ = y + y := by abel

private lemma proj1_idem {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) (y) :
    proj1 d (proj1 d y) = proj1 d y := by
  simp [proj1]

private lemma proj1_proj2 {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) (y) :
    proj1 d (proj2 d y) = 0 := by
  simp [proj1, proj2]

private lemma proj1_proj3 {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) (y) :
    proj1 d (proj3 d y) = 0 := by
  simp [proj1, proj3]

private lemma proj2_idem {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) (y) :
    proj2 d (proj2 d y) = proj2 d y := by
  simp [proj2]

private lemma proj2_proj1 {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) (y) :
    proj2 d (proj1 d y) = 0 := by
  simp [proj2, proj1]

private lemma proj2_proj3 {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) (y) :
    proj2 d (proj3 d y) = 0 := by
  simp [proj2, proj3]

private lemma proj3_idem {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) (y) :
    proj3 d (proj3 d y) = proj3 d y := by
  simp [proj3]

private lemma proj3_proj1 {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) (y) :
    proj3 d (proj1 d y) = 0 := by
  simp [proj3, proj1]

private lemma proj3_proj2 {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3) (y) :
    proj3 d (proj2 d y) = 0 := by
  simp [proj3, proj2]

private lemma proj1_split {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3)
    {a1 b : V} (ha1 : a1 ∈ A1) (hb : b ∈ A2 ⊔ A3)
    (hx : QuotientAddGroup.mk' d.O (a1 + b) ∈ (A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O)) :
    (⟨QuotientAddGroup.mk' d.O (a1 + b), hx⟩ - proj1 d ⟨QuotientAddGroup.mk' d.O (a1 + b), hx⟩).1 =
      QuotientAddGroup.mk' d.O b := by
  let q := QuotientAddGroup.mk' d.O
  rcases AddSubgroup.mem_sup.mp hb with ⟨a2, ha2, a3, ha3, rfl⟩
  let p : ↥(A1.map q) × ↥(A2.map q) × ↥(A3.map q) :=
    (⟨q a1, ⟨a1, ha1, rfl⟩⟩, ⟨q a2, ⟨a2, ha2, rfl⟩⟩, ⟨q a3, ⟨a3, ha3, rfl⟩⟩)
  have heq : d.eDir p = ⟨q (a1 + (a2 + a3)), hx⟩ := by
    apply Subtype.ext
    rw [d.heDir_apply p]
    change q a1 + q a2 + q a3 = q (a1 + (a2 + a3))
    rw [map_add, map_add, add_assoc]
  have hsymm : d.eDir.symm ⟨q (a1 + (a2 + a3)), hx⟩ = p := by
    rw [← heq, d.eDir.symm_apply_apply]
  have hp1 : (proj1 d ⟨q (a1 + (a2 + a3)), hx⟩).1 = q a1 := by
    change (d.eDir ((d.eDir.symm ⟨q (a1 + (a2 + a3)), hx⟩).1, 0, 0)).1 = q a1
    rw [hsymm, d.heDir_apply]
    simp [p]
  change q (a1 + (a2 + a3)) - (proj1 d ⟨q (a1 + (a2 + a3)), hx⟩).1 = q (a2 + a3)
  rw [hp1, map_add]
  abel

private lemma proj2_split {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3)
    {a2 b : V} (ha2 : a2 ∈ A2) (hb : b ∈ A1 ⊔ A3)
    (hx : QuotientAddGroup.mk' d.O (a2 + b) ∈ (A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O)) :
    (⟨QuotientAddGroup.mk' d.O (a2 + b), hx⟩ - proj2 d ⟨QuotientAddGroup.mk' d.O (a2 + b), hx⟩).1 =
      QuotientAddGroup.mk' d.O b := by
  let q := QuotientAddGroup.mk' d.O
  rcases AddSubgroup.mem_sup.mp hb with ⟨a1, ha1, a3, ha3, rfl⟩
  let p : ↥(A1.map q) × ↥(A2.map q) × ↥(A3.map q) :=
    (⟨q a1, ⟨a1, ha1, rfl⟩⟩, ⟨q a2, ⟨a2, ha2, rfl⟩⟩, ⟨q a3, ⟨a3, ha3, rfl⟩⟩)
  have heq : d.eDir p = ⟨q (a2 + (a1 + a3)), hx⟩ := by
    apply Subtype.ext
    rw [d.heDir_apply p]
    change q a1 + q a2 + q a3 = q (a2 + (a1 + a3))
    rw [map_add, map_add]; abel
  have hsymm : d.eDir.symm ⟨q (a2 + (a1 + a3)), hx⟩ = p := by
    rw [← heq, d.eDir.symm_apply_apply]
  have hp2 : (proj2 d ⟨q (a2 + (a1 + a3)), hx⟩).1 = q a2 := by
    change (d.eDir (0, (d.eDir.symm ⟨q (a2 + (a1 + a3)), hx⟩).2.1, 0)).1 = q a2
    rw [hsymm, d.heDir_apply]
    simp [p]
  change q (a2 + (a1 + a3)) - (proj2 d ⟨q (a2 + (a1 + a3)), hx⟩).1 = q (a1 + a3)
  rw [hp2, map_add]
  abel

private lemma proj3_split {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3)
    {a3 b : V} (ha3 : a3 ∈ A3) (hb : b ∈ A1 ⊔ A2)
    (hx : QuotientAddGroup.mk' d.O (a3 + b) ∈ (A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O)) :
    (⟨QuotientAddGroup.mk' d.O (a3 + b), hx⟩ - proj3 d ⟨QuotientAddGroup.mk' d.O (a3 + b), hx⟩).1 =
      QuotientAddGroup.mk' d.O b := by
  let q := QuotientAddGroup.mk' d.O
  rcases AddSubgroup.mem_sup.mp hb with ⟨a1, ha1, a2, ha2, rfl⟩
  let p : ↥(A1.map q) × ↥(A2.map q) × ↥(A3.map q) :=
    (⟨q a1, ⟨a1, ha1, rfl⟩⟩, ⟨q a2, ⟨a2, ha2, rfl⟩⟩, ⟨q a3, ⟨a3, ha3, rfl⟩⟩)
  have heq : d.eDir p = ⟨q (a3 + (a1 + a2)), hx⟩ := by
    apply Subtype.ext
    rw [d.heDir_apply p]
    change q a1 + q a2 + q a3 = q (a3 + (a1 + a2))
    rw [map_add, map_add]; abel
  have hsymm : d.eDir.symm ⟨q (a3 + (a1 + a2)), hx⟩ = p := by
    rw [← heq, d.eDir.symm_apply_apply]
  have hp3 : (proj3 d ⟨q (a3 + (a1 + a2)), hx⟩).1 = q a3 := by
    change (d.eDir (0, 0, (d.eDir.symm ⟨q (a3 + (a1 + a2)), hx⟩).2.2)).1 = q a3
    rw [hsymm, d.heDir_apply]
    simp [p]
  change q (a3 + (a1 + a2)) - (proj3 d ⟨q (a3 + (a1 + a2)), hx⟩).1 = q (a1 + a2)
  rw [hp3, map_add]
  abel

private lemma mem_Ane1_of_proj1_eq_zero {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3)
    {y : ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O))} (hy : proj1 d y = 0) :
    y.1 ∈ (A2 ⊔ A3).map (QuotientAddGroup.mk' d.O) := by
  have hsum := proj_sum d y
  rw [hy, zero_add] at hsum
  have hval : y.1 = (proj2 d y).1 + (proj3 d y).1 := (congrArg Subtype.val hsum).symm
  have h2 : (proj2 d y).1 ∈ A2.map (QuotientAddGroup.mk' d.O) := by
    change (d.eDir (0, (d.eDir.symm y).2.1, 0)).1 ∈ _
    rw [d.heDir_apply]; simp [(d.eDir.symm y).2.1.2]
  have h3 : (proj3 d y).1 ∈ A3.map (QuotientAddGroup.mk' d.O) := by
    change (d.eDir (0, 0, (d.eDir.symm y).2.2)).1 ∈ _
    rw [d.heDir_apply]; simp [(d.eDir.symm y).2.2.2]
  rcases h2 with ⟨a2, ha2, ha2_eq⟩
  rcases h3 with ⟨a3, ha3, ha3_eq⟩
  refine ⟨a2 + a3, AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ha2) (AddSubgroup.mem_sup_right ha3), ?_⟩
  rw [map_add, ha2_eq, ha3_eq, hval]

private lemma mem_Ane2_of_proj2_eq_zero {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3)
    {y : ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O))} (hy : proj2 d y = 0) :
    y.1 ∈ (A1 ⊔ A3).map (QuotientAddGroup.mk' d.O) := by
  have hsum := proj_sum d y
  rw [hy, add_zero] at hsum
  have hval : y.1 = (proj1 d y).1 + (proj3 d y).1 := (congrArg Subtype.val hsum).symm
  have h1 : (proj1 d y).1 ∈ A1.map (QuotientAddGroup.mk' d.O) := by
    change (d.eDir ((d.eDir.symm y).1, 0, 0)).1 ∈ _
    rw [d.heDir_apply]; simp [(d.eDir.symm y).1.2]
  have h3 : (proj3 d y).1 ∈ A3.map (QuotientAddGroup.mk' d.O) := by
    change (d.eDir (0, 0, (d.eDir.symm y).2.2)).1 ∈ _
    rw [d.heDir_apply]; simp [(d.eDir.symm y).2.2.2]
  rcases h1 with ⟨a1, ha1, ha1_eq⟩
  rcases h3 with ⟨a3, ha3, ha3_eq⟩
  refine ⟨a1 + a3, AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ha1) (AddSubgroup.mem_sup_right ha3), ?_⟩
  rw [map_add, ha1_eq, ha3_eq, hval]

private lemma mem_Ane3_of_proj3_eq_zero {A1 A2 A3 : AddSubgroup V} (d : Step0Data A1 A2 A3)
    {y : ↥((A1 ⊔ A2 ⊔ A3).map (QuotientAddGroup.mk' d.O))} (hy : proj3 d y = 0) :
    y.1 ∈ (A1 ⊔ A2).map (QuotientAddGroup.mk' d.O) := by
  have hsum := proj_sum d y
  rw [hy, add_zero] at hsum
  have hval : y.1 = (proj1 d y).1 + (proj2 d y).1 := (congrArg Subtype.val hsum).symm
  have h1 : (proj1 d y).1 ∈ A1.map (QuotientAddGroup.mk' d.O) := by
    change (d.eDir ((d.eDir.symm y).1, 0, 0)).1 ∈ _
    rw [d.heDir_apply]; simp [(d.eDir.symm y).1.2]
  have h2 : (proj2 d y).1 ∈ A2.map (QuotientAddGroup.mk' d.O) := by
    change (d.eDir (0, (d.eDir.symm y).2.1, 0)).1 ∈ _
    rw [d.heDir_apply]; simp [(d.eDir.symm y).2.1.2]
  rcases h1 with ⟨a1, ha1, ha1_eq⟩
  rcases h2 with ⟨a2, ha2, ha2_eq⟩
  refine ⟨a1 + a2, AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ha1) (AddSubgroup.mem_sup_right ha2), ?_⟩
  rw [map_add, ha1_eq, ha2_eq, hval]

end Step0

/-! ## M1 Lemma 1 (`LB_2` for Odd-Order Groups and `LA_2` for 2-Torsion Groups) -/

section Lemma1Core

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- **M1 Lemma 1 (`LB_2`, odd-order case, subgroup form)**:
For any subgroups `A1, A2, A3, B1, B2, B3, C` of a finite abelian group `V` of odd order,
the inequality `LB_2` holds. -/
theorem lemma1_LB2_subgroups (hodd : Odd (Fintype.card V))
    (A1 A2 A3 B1 B2 B3 C : AddSubgroup V) :
    let A := A1 ⊔ A2 ⊔ A3
    let Ane1 := A2 ⊔ A3
    let Ane2 := A1 ⊔ A3
    let Ane3 := A1 ⊔ A2
    let α := subgroupRank A1 + subgroupRank A2 + subgroupRank A3 - subgroupRank A
    let γ := subgroupRank (C ⊔ A) - subgroupRank A
    let δ1 := subgroupRank C + subgroupRank Ane1 - subgroupRank (C ⊔ Ane1)
    let δ2 := subgroupRank C + subgroupRank Ane2 - subgroupRank (C ⊔ Ane2)
    let δ3 := subgroupRank C + subgroupRank Ane3 - subgroupRank (C ⊔ Ane3)
    let ε1 := subgroupRank (C ⊔ A1 ⊔ B1) - subgroupRank (A1 ⊔ B1)
    let ε2 := subgroupRank (C ⊔ A2 ⊔ B2) - subgroupRank (A2 ⊔ B2)
    let ε3 := subgroupRank (C ⊔ A3 ⊔ B3) - subgroupRank (A3 ⊔ B3)
    let ζ1 := subgroupRank (B1 ⊔ Ane1) - subgroupRank Ane1
    let ζ2 := subgroupRank (B2 ⊔ Ane2) - subgroupRank Ane2
    let ζ3 := subgroupRank (B3 ⊔ Ane3) - subgroupRank Ane3
    3 * subgroupRank C ≤
      subgroupRank (B1 ⊔ B2 ⊔ B3) +
      3 * (γ + 3 * α + (δ1 + δ2 + δ3) + (ε1 + ε2 + ε3) + (ζ1 + ζ2 + ζ3)) := by
  classical
  dsimp only
  rcases exists_step0 A1 A2 A3 with ⟨d⟩
  let q : V →+ V ⧸ d.O := QuotientAddGroup.mk' d.O
  let _ : Fintype (V ⧸ d.O) := Fintype.ofFinite (V ⧸ d.O)
  have hoddQ : Odd (Fintype.card (V ⧸ d.O)) := odd_card_quotient_of_odd hodd d.O
  have h2injQ : Function.Injective (fun x : V ⧸ d.O => (2 : ℕ) • x) :=
    two_smul_injective_of_odd hoddQ
  let A := A1 ⊔ A2 ⊔ A3
  let Ane1 := A2 ⊔ A3
  let Ane2 := A1 ⊔ A3
  let Ane3 := A1 ⊔ A2
  let B1' := B1 ⊓ Ane1
  let B2' := B2 ⊓ Ane2
  let B3' := B3 ⊓ Ane3
  let C1 := C ⊓ (A1 ⊔ B1') ⊓ (A2 ⊔ B2') ⊓ (A3 ⊔ B3')
  have hC1_le_A : C1 ≤ A := by
    have h1 : C1 ≤ A1 ⊔ B1' := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have h2 : A1 ⊔ B1' ≤ A1 ⊔ Ane1 := sup_le_sup_left inf_le_right A1
    have h3 : A1 ⊔ Ane1 = A := (sup_assoc A1 A2 A3).symm
    exact h1.trans (h2.trans (le_of_eq h3))
  -- Step 1: lower bound on `subgroupRank C1`.
  have hstep1_i : ∀ (Ai Bi Ane : AddSubgroup V),
      subgroupRank C - subgroupRank (C ⊓ (Ai ⊔ (Bi ⊓ Ane))) ≤
        (subgroupRank (C ⊔ Ai ⊔ Bi) - subgroupRank (Ai ⊔ Bi)) +
        (subgroupRank (Bi ⊔ Ane) - subgroupRank Ane) := by
    intro Ai Bi Ane
    have hF2 := subgroupRank_F2 C (sup_le_sup_left (inf_le_left : Bi ⊓ Ane ≤ Bi) Ai)
    have hF3_eps := subgroupRank_modular C (Ai ⊔ Bi)
    have hF3_zeta := subgroupRank_modular Bi Ane
    have hsup_sub := subgroupRank_sup_sub_le (inf_le_left : Bi ⊓ Ane ≤ Bi) Ai
    have hcomm1 : Ai ⊔ Bi = Bi ⊔ Ai := sup_comm Ai Bi
    have hcomm2 : Ai ⊔ (Bi ⊓ Ane) = (Bi ⊓ Ane) ⊔ Ai := sup_comm Ai (Bi ⊓ Ane)
    have hassoc : C ⊔ (Ai ⊔ Bi) = C ⊔ Ai ⊔ Bi := (sup_assoc C Ai Bi).symm
    rw [hassoc] at hF3_eps
    rw [← hcomm1, ← hcomm2] at hsup_sub
    linarith
  have hC1_lb : subgroupRank C -
      ((subgroupRank (C ⊔ A1 ⊔ B1) - subgroupRank (A1 ⊔ B1)) +
       (subgroupRank (C ⊔ A2 ⊔ B2) - subgroupRank (A2 ⊔ B2)) +
       (subgroupRank (C ⊔ A3 ⊔ B3) - subgroupRank (A3 ⊔ B3)) +
       (subgroupRank (B1 ⊔ Ane1) - subgroupRank Ane1) +
       (subgroupRank (B2 ⊔ Ane2) - subgroupRank Ane2) +
       (subgroupRank (B3 ⊔ Ane3) - subgroupRank Ane3)) ≤ subgroupRank C1 := by
    have hF1 := subgroupRank_F1_three C (A1 ⊔ B1') (A2 ⊔ B2') (A3 ⊔ B3')
    have h1 := hstep1_i A1 B1 Ane1
    have h2 := hstep1_i A2 B2 Ane2
    have h3 := hstep1_i A3 B3 Ane3
    linarith
  -- Step 2 & 3: define `Y ≤ barA` corresponding to `C1.map q`, and kernels `K1, K2, K3`.
  let barA := A.map q
  let Y : AddSubgroup ↥barA := (C1.map q).comap barA.subtype
  have hY_card : Nat.card ↥Y = Nat.card ↥(C1.map q) := by
    have eY : ↥Y ≃ ↥(C1.map q) :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun z => ⟨⟨z.1, AddSubgroup.map_mono hC1_le_A z.2⟩, z.2⟩
        left_inv := fun y => by ext; rfl
        right_inv := fun z => by ext; rfl }
    exact Nat.card_congr eY
  let K1 : AddSubgroup ↥Y := (proj1 d).ker.comap Y.subtype
  let K2 : AddSubgroup ↥Y := (proj2 d).ker.comap Y.subtype
  let K3 : AddSubgroup ↥Y := (proj3 d).ker.comap Y.subtype
  have hK1_le : Nat.card ↥K1 ≤ Nat.card ↥(C ⊓ Ane1) := by
    have hmem : ∀ y : ↥K1, y.1.1.1 ∈ (C ⊓ Ane1).map q := by
      intro y
      rcases y.1.2 with ⟨c, hcC1, hqc⟩
      have hcC : c ∈ C := hcC1.1.1.1
      have hAne : y.1.1.1 ∈ Ane1.map q := mem_Ane1_of_proj1_eq_zero d y.2
      rcases hAne with ⟨a, haAne, hqa⟩
      have hdiff : c - a ∈ d.O := by
        have hqc' : q c = y.1.1.1 := hqc
        have : q (c - a) = 0 := by rw [map_sub, hqc', hqa, sub_self]
        exact (QuotientAddGroup.eq_zero_iff _).mp this
      have hcAne : c ∈ Ane1 := by
        have : c = (c - a) + a := by abel
        rw [this]
        exact Ane1.add_mem (d.hO_le_1 hdiff) haAne
      exact ⟨c, ⟨hcC, hcAne⟩, hqc⟩
    let injK1 : ↥K1 → ↥((C ⊓ Ane1).map q) := fun y => ⟨y.1.1.1, hmem y⟩
    have h1 : Nat.card ↥K1 ≤ Nat.card ↥((C ⊓ Ane1).map q) :=
      Nat.card_le_card_of_injective injK1 fun y1 y2 h => by
        have hv : (injK1 y1).1 = (injK1 y2).1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (Subtype.ext hv))
    have h2 : Nat.card ↥((C ⊓ Ane1).map q) ≤ Nat.card ↥(C ⊓ Ane1) := by
      have hle := subgroupRank_map_le q (C ⊓ Ane1)
      unfold subgroupRank at hle
      have hcast := (Real.log_le_log_iff (nat_card_subgroup_cast_pos _) (nat_card_subgroup_cast_pos _)).mp hle
      exact_mod_cast hcast
    exact h1.trans h2
  have hK2_le : Nat.card ↥K2 ≤ Nat.card ↥(C ⊓ Ane2) := by
    have hmem : ∀ y : ↥K2, y.1.1.1 ∈ (C ⊓ Ane2).map q := by
      intro y
      rcases y.1.2 with ⟨c, hcC1, hqc⟩
      have hcC : c ∈ C := hcC1.1.1.1
      have hAne : y.1.1.1 ∈ Ane2.map q := mem_Ane2_of_proj2_eq_zero d y.2
      rcases hAne with ⟨a, haAne, hqa⟩
      have hdiff : c - a ∈ d.O := by
        have hqc' : q c = y.1.1.1 := hqc
        have : q (c - a) = 0 := by rw [map_sub, hqc', hqa, sub_self]
        exact (QuotientAddGroup.eq_zero_iff _).mp this
      have hcAne : c ∈ Ane2 := by
        have : c = (c - a) + a := by abel
        rw [this]
        exact Ane2.add_mem (d.hO_le_2 hdiff) haAne
      exact ⟨c, ⟨hcC, hcAne⟩, hqc⟩
    let injK2 : ↥K2 → ↥((C ⊓ Ane2).map q) := fun y => ⟨y.1.1.1, hmem y⟩
    have h1 : Nat.card ↥K2 ≤ Nat.card ↥((C ⊓ Ane2).map q) :=
      Nat.card_le_card_of_injective injK2 fun y1 y2 h => by
        have hv : (injK2 y1).1 = (injK2 y2).1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (Subtype.ext hv))
    have h2 : Nat.card ↥((C ⊓ Ane2).map q) ≤ Nat.card ↥(C ⊓ Ane2) := by
      have hle := subgroupRank_map_le q (C ⊓ Ane2)
      unfold subgroupRank at hle
      have hcast := (Real.log_le_log_iff (nat_card_subgroup_cast_pos _) (nat_card_subgroup_cast_pos _)).mp hle
      exact_mod_cast hcast
    exact h1.trans h2
  have hK3_le : Nat.card ↥K3 ≤ Nat.card ↥(C ⊓ Ane3) := by
    have hmem : ∀ y : ↥K3, y.1.1.1 ∈ (C ⊓ Ane3).map q := by
      intro y
      rcases y.1.2 with ⟨c, hcC1, hqc⟩
      have hcC : c ∈ C := hcC1.1.1.1
      have hAne : y.1.1.1 ∈ Ane3.map q := mem_Ane3_of_proj3_eq_zero d y.2
      rcases hAne with ⟨a, haAne, hqa⟩
      have hdiff : c - a ∈ d.O := by
        have hqc' : q c = y.1.1.1 := hqc
        have : q (c - a) = 0 := by rw [map_sub, hqc', hqa, sub_self]
        exact (QuotientAddGroup.eq_zero_iff _).mp this
      have hcAne : c ∈ Ane3 := by
        have : c = (c - a) + a := by abel
        rw [this]
        exact Ane3.add_mem (d.hO_le_3 hdiff) haAne
      exact ⟨c, ⟨hcC, hcAne⟩, hqc⟩
    let injK3 : ↥K3 → ↥((C ⊓ Ane3).map q) := fun y => ⟨y.1.1.1, hmem y⟩
    have h1 : Nat.card ↥K3 ≤ Nat.card ↥((C ⊓ Ane3).map q) :=
      Nat.card_le_card_of_injective injK3 fun y1 y2 h => by
        have hv : (injK3 y1).1 = (injK3 y2).1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (Subtype.ext hv))
    have h2 : Nat.card ↥((C ⊓ Ane3).map q) ≤ Nat.card ↥(C ⊓ Ane3) := by
      have hle := subgroupRank_map_le q (C ⊓ Ane3)
      unfold subgroupRank at hle
      have hcast := (Real.log_le_log_iff (nat_card_subgroup_cast_pos _) (nat_card_subgroup_cast_pos _)).mp hle
      exact_mod_cast hcast
    exact h1.trans h2
  -- Step 4: Twist map `Φ : Y × Y × Y →+ barA`.
  let Φ : ↥Y × ↥Y × ↥Y →+ ↥barA :=
    { toFun := fun p => (p.1.1 - proj1 d p.1.1) + (p.2.1.1 - proj2 d p.2.1.1) + (p.2.2.1 - proj3 d p.2.2.1)
      map_zero' := by simp
      map_add' := fun p1 p2 => by
        change ((p1.1.1 + p2.1.1) - proj1 d (p1.1.1 + p2.1.1)) +
               ((p1.2.1.1 + p2.2.1.1) - proj2 d (p1.2.1.1 + p2.2.1.1)) +
               ((p1.2.2.1 + p2.2.2.1) - proj3 d (p1.2.2.1 + p2.2.2.1)) =
               ((p1.1.1 - proj1 d p1.1.1) + (p1.2.1.1 - proj2 d p1.2.1.1) + (p1.2.2.1 - proj3 d p1.2.2.1)) +
               ((p2.1.1 - proj1 d p2.1.1) + (p2.2.1.1 - proj2 d p2.2.1.1) + (p2.2.2.1 - proj3 d p2.2.2.1))
        simp only [map_add]
        abel }
  have hΦ_range_mem : ∀ z : ↥Φ.range, z.1.1 ∈ (B1 ⊔ B2 ⊔ B3).map q := by
    rintro ⟨z, ⟨y1, y2, y3⟩, rfl⟩
    have hm1 : (y1.1 - proj1 d y1.1).1 ∈ B1.map q := by
      rcases y1.2 with ⟨c, hcC1, hqc⟩
      have hc1 : c ∈ A1 ⊔ B1' := hcC1.1.1.2
      rcases AddSubgroup.mem_sup.mp hc1 with ⟨a1, ha1, b1, hb1, rfl⟩
      have hx : q (a1 + b1) ∈ A.map q := by rw [hqc]; exact y1.1.2
      have hsp := proj1_split d ha1 hb1.2 hx
      have hy1_eq : y1.1 = ⟨q (a1 + b1), hx⟩ := Subtype.ext hqc.symm
      rw [hy1_eq, hsp]
      exact ⟨b1, hb1.1, rfl⟩
    have hm2 : (y2.1 - proj2 d y2.1).1 ∈ B2.map q := by
      rcases y2.2 with ⟨c, hcC1, hqc⟩
      have hc2 : c ∈ A2 ⊔ B2' := hcC1.1.2
      rcases AddSubgroup.mem_sup.mp hc2 with ⟨a2, ha2, b2, hb2, rfl⟩
      have hx : q (a2 + b2) ∈ A.map q := by rw [hqc]; exact y2.1.2
      have hsp := proj2_split d ha2 hb2.2 hx
      have hy2_eq : y2.1 = ⟨q (a2 + b2), hx⟩ := Subtype.ext hqc.symm
      rw [hy2_eq, hsp]
      exact ⟨b2, hb2.1, rfl⟩
    have hm3 : (y3.1 - proj3 d y3.1).1 ∈ B3.map q := by
      rcases y3.2 with ⟨c, hcC1, hqc⟩
      have hc3 : c ∈ A3 ⊔ B3' := hcC1.2
      rcases AddSubgroup.mem_sup.mp hc3 with ⟨a3, ha3, b3, hb3, rfl⟩
      have hx : q (a3 + b3) ∈ A.map q := by rw [hqc]; exact y3.1.2
      have hsp := proj3_split d ha3 hb3.2 hx
      have hy3_eq : y3.1 = ⟨q (a3 + b3), hx⟩ := Subtype.ext hqc.symm
      rw [hy3_eq, hsp]
      exact ⟨b3, hb3.1, rfl⟩
    rcases hm1 with ⟨b1, hb1, h1⟩
    rcases hm2 with ⟨b2, hb2, h2⟩
    rcases hm3 with ⟨b3, hb3, h3⟩
    refine ⟨b1 + b2 + b3, AddSubgroup.add_mem _ (AddSubgroup.add_mem _
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left hb1))
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right hb2)))
      (AddSubgroup.mem_sup_right hb3), ?_⟩
    rw [map_add, map_add, h1, h2, h3]; rfl
  have hΦ_range_le : Nat.card ↥Φ.range ≤ Nat.card ↥(B1 ⊔ B2 ⊔ B3) := by
    let injR : ↥Φ.range → ↥((B1 ⊔ B2 ⊔ B3).map q) := fun z => ⟨z.1.1, hΦ_range_mem z⟩
    have h1 : Nat.card ↥Φ.range ≤ Nat.card ↥((B1 ⊔ B2 ⊔ B3).map q) :=
      Nat.card_le_card_of_injective injR fun z1 z2 h => by
        have hv : (injR z1).1 = (injR z2).1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext hv)
    have h2 : Nat.card ↥((B1 ⊔ B2 ⊔ B3).map q) ≤ Nat.card ↥(B1 ⊔ B2 ⊔ B3) := by
      have hle := subgroupRank_map_le q (B1 ⊔ B2 ⊔ B3)
      unfold subgroupRank at hle
      have hcast := (Real.log_le_log_iff (nat_card_subgroup_cast_pos _) (nat_card_subgroup_cast_pos _)).mp hle
      exact_mod_cast hcast
    exact h1.trans h2
  have hΦ_ker_le : Nat.card ↥Φ.ker ≤ Nat.card ↥K1 * Nat.card ↥K2 * Nat.card ↥K3 := by
    let toK : ↥Φ.ker → ↥K1 × ↥K2 × ↥K3 := fun p =>
      let y1 := p.1.1
      let y2 := p.1.2.1
      let y3 := p.1.2.2
      let s := y1 + y2 + y3
      (⟨s - y1, by
        have h0 : Φ p.1 = 0 := p.2
        have hp := congrArg (proj1 d) h0
        simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_sub, map_zero,
          proj1_idem, proj1_proj2, proj1_proj3, sub_self, sub_zero, zero_add] at hp
        change proj1 d (s - y1).1 = 0
        have heq : (s - y1).1 = y2.1 + y3.1 := by
          change (y1.1 + y2.1 + y3.1) - y1.1 = y2.1 + y3.1; abel
        rw [heq, map_add]; exact hp⟩,
       ⟨s - y2, by
        have h0 : Φ p.1 = 0 := p.2
        have hp := congrArg (proj2 d) h0
        simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_sub, map_zero,
          proj2_idem, proj2_proj1, proj2_proj3, sub_self, sub_zero, add_zero] at hp
        change proj2 d (s - y2).1 = 0
        have heq : (s - y2).1 = y1.1 + y3.1 := by
          change (y1.1 + y2.1 + y3.1) - y2.1 = y1.1 + y3.1; abel
        rw [heq, map_add]; exact hp⟩,
       ⟨s - y3, by
        have h0 : Φ p.1 = 0 := p.2
        have hp := congrArg (proj3 d) h0
        simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_sub, map_zero,
          proj3_idem, proj3_proj1, proj3_proj2, sub_self, sub_zero, add_zero] at hp
        change proj3 d (s - y3).1 = 0
        have heq : (s - y3).1 = y1.1 + y2.1 := by
          change (y1.1 + y2.1 + y3.1) - y3.1 = y1.1 + y2.1; abel
        rw [heq, map_add]; exact hp⟩)
    have htoK_inj : Function.Injective toK := by
      intro p q' hpq
      have h1 : (p.1.1 + p.1.2.1 + p.1.2.2) - p.1.1 = (q'.1.1 + q'.1.2.1 + q'.1.2.2) - q'.1.1 :=
        congrArg (fun x => x.1.1) hpq
      have h2 : (p.1.1 + p.1.2.1 + p.1.2.2) - p.1.2.1 = (q'.1.1 + q'.1.2.1 + q'.1.2.2) - q'.1.2.1 :=
        congrArg (fun x => x.2.1.1) hpq
      have h3 : (p.1.1 + p.1.2.1 + p.1.2.2) - p.1.2.2 = (q'.1.1 + q'.1.2.1 + q'.1.2.2) - q'.1.2.2 :=
        congrArg (fun x => x.2.2.1) hpq
      set sp := p.1.1 + p.1.2.1 + p.1.2.2
      set sq := q'.1.1 + q'.1.2.1 + q'.1.2.2
      have h2s : (2 : ℕ) • sp.1.1 = (2 : ℕ) • sq.1.1 := by
        have hsum : (sp - p.1.1) + (sp - p.1.2.1) + (sp - p.1.2.2) =
            (sq - q'.1.1) + (sq - q'.1.2.1) + (sq - q'.1.2.2) := by rw [h1, h2, h3]
        have hlhs : (sp - p.1.1) + (sp - p.1.2.1) + (sp - p.1.2.2) = (2 : ℕ) • sp := by
          rw [two_nsmul]; dsimp only [sp]; abel
        have hrhs : (sq - q'.1.1) + (sq - q'.1.2.1) + (sq - q'.1.2.2) = (2 : ℕ) • sq := by
          rw [two_nsmul]; dsimp only [sq]; abel
        rw [hlhs, hrhs] at hsum
        exact congrArg (fun x : ↥Y => x.1.1) hsum
      have hs_eq : sp = sq := Subtype.ext (Subtype.ext (h2injQ h2s))
      have hy1 : p.1.1 = q'.1.1 := by
        have := congrArg (fun x => sp - x) h1
        rw [hs_eq] at this
        have hl : sq - (sq - p.1.1) = p.1.1 := by abel
        have hr : sq - (sq - q'.1.1) = q'.1.1 := by abel
        rw [← hs_eq] at this
        calc p.1.1 = sp - (sp - p.1.1) := by abel
          _ = sq - (sq - q'.1.1) := by rw [h1, hs_eq]
          _ = q'.1.1 := by abel
      have hy2 : p.1.2.1 = q'.1.2.1 := by
        calc p.1.2.1 = sp - (sp - p.1.2.1) := by abel
          _ = sq - (sq - q'.1.2.1) := by rw [h2, hs_eq]
          _ = q'.1.2.1 := by abel
      have hy3 : p.1.2.2 = q'.1.2.2 := by
        calc p.1.2.2 = sp - (sp - p.1.2.2) := by abel
          _ = sq - (sq - q'.1.2.2) := by rw [h3, hs_eq]
          _ = q'.1.2.2 := by abel
      exact Subtype.ext (Prod.ext hy1 (Prod.ext hy2 hy3))
    have hcard := Nat.card_le_card_of_injective toK htoK_inj
    rw [Nat.card_prod, Nat.card_prod, ← Nat.mul_assoc] at hcard
    exact hcard
  -- Step 5: Combine cardinalities and take logarithms.
  have hY3_le : (Nat.card ↥(C1.map q)) ^ 3 ≤
      Nat.card ↥(B1 ⊔ B2 ⊔ B3) * (Nat.card ↥(C ⊓ Ane1) * Nat.card ↥(C ⊓ Ane2) * Nat.card ↥(C ⊓ Ane3)) := by
    have hΦ := nat_card_eq_range_mul_ker Φ
    rw [Nat.card_prod, Nat.card_prod, hY_card] at hΦ
    have hpow : Nat.card ↥(C1.map q) * (Nat.card ↥(C1.map q) * Nat.card ↥(C1.map q)) =
        (Nat.card ↥(C1.map q)) ^ 3 := by ring
    rw [hpow] at hΦ
    rw [hΦ]
    refine Nat.mul_le_mul hΦ_range_le ?_
    exact hΦ_ker_le.trans (Nat.mul_le_mul (Nat.mul_le_mul hK1_le hK2_le) hK3_le)
  have hlogY : 3 * subgroupRank (C1.map q) ≤
      subgroupRank (B1 ⊔ B2 ⊔ B3) + subgroupRank (C ⊓ Ane1) + subgroupRank (C ⊓ Ane2) + subgroupRank (C ⊓ Ane3) := by
    have hcast : ((Nat.card ↥(C1.map q) : ℝ) ^ 3) ≤
        (Nat.card ↥(B1 ⊔ B2 ⊔ B3) : ℝ) *
          ((Nat.card ↥(C ⊓ Ane1) : ℝ) * (Nat.card ↥(C ⊓ Ane2) : ℝ) * (Nat.card ↥(C ⊓ Ane3) : ℝ)) := by
      exact_mod_cast hY3_le
    have hposL : (0 : ℝ) < (Nat.card ↥(C1.map q) : ℝ) ^ 3 :=
      pow_pos (nat_card_subgroup_cast_pos _) 3
    have hlog := Real.log_le_log hposL hcast
    have hp : ∀ H : AddSubgroup V, (Nat.card ↥H : ℝ) ≠ 0 :=
      fun H => ne_of_gt (nat_card_subgroup_cast_pos H)
    unfold subgroupRank
    rw [Real.log_pow,
        Real.log_mul (hp _) (mul_ne_zero (mul_ne_zero (hp _) (hp _)) (hp _)),
        Real.log_mul (mul_ne_zero (hp _) (hp _)) (hp _),
        Real.log_mul (hp _) (hp _)] at hlog
    push_cast at hlog
    linarith
  have hC1_map : subgroupRank C1 ≤ subgroupRank (C1.map q) + subgroupRank d.O := by
    have h := subgroupRank_le_map_add_ker q C1
    have hker : q.ker = d.O := QuotientAddGroup.ker_mk' d.O
    rwa [hker] at h
  have hγ_nonneg : 0 ≤ subgroupRank (C ⊔ A) - subgroupRank A := by
    have := subgroupRank_mono (le_sup_right : A ≤ C ⊔ A); linarith
  have hδ1_eq : subgroupRank (C ⊓ Ane1) = subgroupRank C + subgroupRank Ane1 - subgroupRank (C ⊔ Ane1) := by
    linarith [subgroupRank_modular C Ane1]
  have hδ2_eq : subgroupRank (C ⊓ Ane2) = subgroupRank C + subgroupRank Ane2 - subgroupRank (C ⊔ Ane2) := by
    linarith [subgroupRank_modular C Ane2]
  have hδ3_eq : subgroupRank (C ⊓ Ane3) = subgroupRank C + subgroupRank Ane3 - subgroupRank (C ⊔ Ane3) := by
    linarith [subgroupRank_modular C Ane3]
  have hδ1_nn : 0 ≤ subgroupRank (C ⊓ Ane1) := subgroupRank_nonneg _
  have hδ2_nn : 0 ≤ subgroupRank (C ⊓ Ane2) := subgroupRank_nonneg _
  have hδ3_nn : 0 ≤ subgroupRank (C ⊓ Ane3) := subgroupRank_nonneg _
  have hO_rank := d.hO_rank
  linarith

/-- **M1 Lemma 1 (`LA_2`, 2-torsion case, subgroup form)**:
For any subgroups `A1, A2, A3, B1, B2, B3, C` of a finite abelian group `V` with `2 • v = 0` for all `v`,
the inequality `LA_2` holds. -/
theorem lemma1_LA2_subgroups (h2 : ∀ v : V, (2 : ℕ) • v = 0)
    (A1 A2 A3 B1 B2 B3 C : AddSubgroup V) :
    let A := A1 ⊔ A2 ⊔ A3
    let Ane1 := A2 ⊔ A3
    let Ane2 := A1 ⊔ A3
    let Ane3 := A1 ⊔ A2
    let α := subgroupRank A1 + subgroupRank A2 + subgroupRank A3 - subgroupRank A
    let γ := subgroupRank (C ⊔ A) - subgroupRank A
    let ζ1 := subgroupRank (B1 ⊔ Ane1) - subgroupRank Ane1
    let ζ2 := subgroupRank (B2 ⊔ Ane2) - subgroupRank Ane2
    let ζ3 := subgroupRank (B3 ⊔ Ane3) - subgroupRank Ane3
    let η1 := subgroupRank (B1 ⊔ A1 ⊔ C) - subgroupRank (A1 ⊔ C)
    let η2 := subgroupRank (B2 ⊔ A2 ⊔ C) - subgroupRank (A2 ⊔ C)
    let η3 := subgroupRank (B3 ⊔ A3 ⊔ C) - subgroupRank (A3 ⊔ C)
    subgroupRank (B1 ⊔ B2 ⊔ B3) ≤
      2 * subgroupRank C + 3 * α + 3 * γ + (ζ1 + ζ2 + ζ3) + (η1 + η2 + η3) := by
  classical
  dsimp only
  rcases exists_step0 A1 A2 A3 with ⟨d⟩
  let q : V →+ V ⧸ d.O := QuotientAddGroup.mk' d.O
  let _ : Fintype (V ⧸ d.O) := Fintype.ofFinite (V ⧸ d.O)
  have h2Q : ∀ x : V ⧸ d.O, (2 : ℕ) • x = 0 := by
    intro x
    rcases QuotientAddGroup.mk'_surjective d.O x with ⟨v, rfl⟩
    rw [← map_nsmul, h2 v, map_zero]
  let A := A1 ⊔ A2 ⊔ A3
  let Ane1 := A2 ⊔ A3
  let Ane2 := A1 ⊔ A3
  let Ane3 := A1 ⊔ A2
  let CA := C ⊓ A
  let B1'' := B1 ⊓ Ane1 ⊓ (A1 ⊔ CA)
  let B2'' := B2 ⊓ Ane2 ⊓ (A2 ⊔ CA)
  let B3'' := B3 ⊓ Ane3 ⊓ (A3 ⊔ CA)
  -- Step 1: upper bound on `subgroupRank Bi - subgroupRank Bi''`.
  have hstep1_i : ∀ (Ai Bi Ane : AddSubgroup V),
      subgroupRank Bi - subgroupRank (Bi ⊓ Ane ⊓ (Ai ⊔ CA)) ≤
        (subgroupRank (Bi ⊔ Ane) - subgroupRank Ane) +
        (subgroupRank (Bi ⊔ Ai ⊔ C) - subgroupRank (Ai ⊔ C)) +
        (subgroupRank (C ⊔ A) - subgroupRank A) := by
    intro Ai Bi Ane
    have hF1 := subgroupRank_F1_two Bi Ane (Ai ⊔ CA)
    have hF2 := subgroupRank_F2 Bi (sup_le_sup_left (inf_le_left : CA ≤ C) Ai)
    have hF3_zeta := subgroupRank_modular Bi Ane
    have hF3_eta := subgroupRank_modular Bi (Ai ⊔ C)
    have hF3_gamma := subgroupRank_modular C A
    have hsup_sub := subgroupRank_sup_sub_le (inf_le_left : CA ≤ C) Ai
    have hc1 : Ai ⊔ C = C ⊔ Ai := sup_comm Ai C
    have hc2 : Ai ⊔ CA = CA ⊔ Ai := sup_comm Ai CA
    have hassoc : Bi ⊔ (Ai ⊔ C) = Bi ⊔ Ai ⊔ C := (sup_assoc Bi Ai C).symm
    rw [hassoc] at hF3_eta
    rw [← hc1, ← hc2] at hsup_sub
    linarith
  -- Step 2 & 3: `Y = CA.map q ≤ barA`, `Φ : Y × Y × Y →+ barA`, `B'' ⊆ Φ.range`, diagonal ⊆ `Φ.ker`.
  let barA := A.map q
  let Y : AddSubgroup ↥barA := (CA.map q).comap barA.subtype
  have hY_card : Nat.card ↥Y = Nat.card ↥(CA.map q) := by
    have eY : ↥Y ≃ ↥(CA.map q) :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun z => ⟨⟨z.1, AddSubgroup.map_mono (inf_le_right : CA ≤ A) z.2⟩, z.2⟩
        left_inv := fun y => by ext; rfl
        right_inv := fun z => by ext; rfl }
    exact Nat.card_congr eY
  let Φ : ↥Y × ↥Y × ↥Y →+ ↥barA :=
    { toFun := fun p => (p.1.1 - proj1 d p.1.1) + (p.2.1.1 - proj2 d p.2.1.1) + (p.2.2.1 - proj3 d p.2.2.1)
      map_zero' := by simp
      map_add' := fun p1 p2 => by
        change ((p1.1.1 + p2.1.1) - proj1 d (p1.1.1 + p2.1.1)) +
               ((p1.2.1.1 + p2.2.1.1) - proj2 d (p1.2.1.1 + p2.2.1.1)) +
               ((p1.2.2.1 + p2.2.2.1) - proj3 d (p1.2.2.1 + p2.2.2.1)) =
               ((p1.1.1 - proj1 d p1.1.1) + (p1.2.1.1 - proj2 d p1.2.1.1) + (p1.2.2.1 - proj3 d p1.2.2.1)) +
               ((p2.1.1 - proj1 d p2.1.1) + (p2.2.1.1 - proj2 d p2.2.1.1) + (p2.2.2.1 - proj3 d p2.2.2.1))
        simp only [map_add]
        abel }
  have hB1_in : ∀ b ∈ B1'', ∃ y : ↥Y, (y.1 - proj1 d y.1).1 = q b := by
    intro b hb
    rcases AddSubgroup.mem_sup.mp hb.2 with ⟨a1, ha1, x, hxCA, hax⟩
    have hxA : q x ∈ A.map q := ⟨x, hxCA.2, rfl⟩
    let y : ↥Y := ⟨⟨q x, hxA⟩, ⟨x, hxCA, rfl⟩⟩
    refine ⟨y, ?_⟩
    have hxa : (-a1) + b = x := by rw [← hax]; abel
    have hx' : q ((-a1) + b) ∈ A.map q := by rw [hxa]; exact hxA
    have hsp := proj1_split d (A1.neg_mem ha1) hb.1.2 hx'
    have hy_eq : y.1 = ⟨q ((-a1) + b), hx'⟩ := Subtype.ext (by change q x = q ((-a1) + b); rw [hxa])
    rw [hy_eq, hsp]
  have hB2_in : ∀ b ∈ B2'', ∃ y : ↥Y, (y.1 - proj2 d y.1).1 = q b := by
    intro b hb
    rcases AddSubgroup.mem_sup.mp hb.2 with ⟨a2, ha2, x, hxCA, hax⟩
    have hxA : q x ∈ A.map q := ⟨x, hxCA.2, rfl⟩
    let y : ↥Y := ⟨⟨q x, hxA⟩, ⟨x, hxCA, rfl⟩⟩
    refine ⟨y, ?_⟩
    have hxa : (-a2) + b = x := by rw [← hax]; abel
    have hx' : q ((-a2) + b) ∈ A.map q := by rw [hxa]; exact hxA
    have hsp := proj2_split d (A2.neg_mem ha2) hb.1.2 hx'
    have hy_eq : y.1 = ⟨q ((-a2) + b), hx'⟩ := Subtype.ext (by change q x = q ((-a2) + b); rw [hxa])
    rw [hy_eq, hsp]
  have hB3_in : ∀ b ∈ B3'', ∃ y : ↥Y, (y.1 - proj3 d y.1).1 = q b := by
    intro b hb
    rcases AddSubgroup.mem_sup.mp hb.2 with ⟨a3, ha3, x, hxCA, hax⟩
    have hxA : q x ∈ A.map q := ⟨x, hxCA.2, rfl⟩
    let y : ↥Y := ⟨⟨q x, hxA⟩, ⟨x, hxCA, rfl⟩⟩
    refine ⟨y, ?_⟩
    have hxa : (-a3) + b = x := by rw [← hax]; abel
    have hx' : q ((-a3) + b) ∈ A.map q := by rw [hxa]; exact hxA
    have hsp := proj3_split d (A3.neg_mem ha3) hb.1.2 hx'
    have hy_eq : y.1 = ⟨q ((-a3) + b), hx'⟩ := Subtype.ext (by change q x = q ((-a3) + b); rw [hxa])
    rw [hy_eq, hsp]
  have hBsum_le_A : B1'' ⊔ B2'' ⊔ B3'' ≤ A := by
    refine sup_le (sup_le ?_ ?_) ?_
    · exact (inf_le_left.trans inf_le_right).trans (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
    · exact (inf_le_left.trans inf_le_right).trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    · exact (inf_le_left.trans inf_le_right).trans le_sup_left
  have hBsum_in_range : ∀ z : ↥((B1'' ⊔ B2'' ⊔ B3'').map q),
      (⟨z.1, AddSubgroup.map_mono hBsum_le_A z.2⟩ : ↥barA) ∈ Φ.range := by
    rintro ⟨z, ⟨b, hb, rfl⟩⟩
    rcases AddSubgroup.mem_sup.mp hb with ⟨b12, hb12, b3, hb3, rfl⟩
    rcases AddSubgroup.mem_sup.mp hb12 with ⟨b1, hb1, b2, hb2, rfl⟩
    rcases hB1_in b1 hb1 with ⟨y1, hy1⟩
    rcases hB2_in b2 hb2 with ⟨y2, hy2⟩
    rcases hB3_in b3 hb3 with ⟨y3, hy3⟩
    refine ⟨(y1, y2, y3), ?_⟩
    apply Subtype.ext
    change (y1.1 - proj1 d y1.1).1 + (y2.1 - proj2 d y2.1).1 + (y3.1 - proj3 d y3.1).1 = q (b1 + b2 + b3)
    rw [hy1, hy2, hy3, map_add, map_add]
  have hBsum_le_range : Nat.card ↥((B1'' ⊔ B2'' ⊔ B3'').map q) ≤ Nat.card ↥Φ.range :=
    Nat.card_le_card_of_injective
      (fun z => ⟨⟨z.1, AddSubgroup.map_mono hBsum_le_A z.2⟩, hBsum_in_range z⟩)
      fun z1 z2 h => Subtype.ext (congrArg (fun x => x.1.1) h)
  have hY_le_ker : Nat.card ↥Y ≤ Nat.card ↥Φ.ker := by
    refine Nat.card_le_card_of_injective (fun y : ↥Y => (⟨(y, y, y), ?_⟩ : ↥Φ.ker)) ?_
    · change (y.1 - proj1 d y.1) + (y.1 - proj2 d y.1) + (y.1 - proj3 d y.1) = 0
      rw [proj_twist d y.1]
      apply Subtype.ext
      change (2 : ℕ) • y.1.1 = 0
      exact h2Q y.1.1
    · intro y1 y2 h
      exact congrArg (fun x => x.1.1) h
  have hBsum_nat : Nat.card ↥((B1'' ⊔ B2'' ⊔ B3'').map q) ≤ (Nat.card ↥(CA.map q)) ^ 2 := by
    have hΦ := nat_card_eq_range_mul_ker Φ
    rw [Nat.card_prod, Nat.card_prod, hY_card] at hΦ
    have h1 : Nat.card ↥((B1'' ⊔ B2'' ⊔ B3'').map q) * Nat.card ↥(CA.map q) ≤
        ((Nat.card ↥(CA.map q)) ^ 2) * Nat.card ↥(CA.map q) := by
      calc Nat.card ↥((B1'' ⊔ B2'' ⊔ B3'').map q) * Nat.card ↥(CA.map q)
          = Nat.card ↥((B1'' ⊔ B2'' ⊔ B3'').map q) * Nat.card ↥Y := by rw [hY_card]
        _ ≤ Nat.card ↥Φ.range * Nat.card ↥Φ.ker := Nat.mul_le_mul hBsum_le_range hY_le_ker
        _ = Nat.card ↥(CA.map q) * (Nat.card ↥(CA.map q) * Nat.card ↥(CA.map q)) := hΦ.symm
        _ = ((Nat.card ↥(CA.map q)) ^ 2) * Nat.card ↥(CA.map q) := by ring
    exact Nat.le_of_mul_le_mul_right h1 Nat.card_pos
  have hBsum_map_rank : subgroupRank ((B1'' ⊔ B2'' ⊔ B3'').map q) ≤ 2 * subgroupRank C := by
    have hcast : (Nat.card ↥((B1'' ⊔ B2'' ⊔ B3'').map q) : ℝ) ≤ (Nat.card ↥(CA.map q) : ℝ) ^ 2 := by
      exact_mod_cast hBsum_nat
    have hlog := Real.log_le_log (nat_card_subgroup_cast_pos _) hcast
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hCA_le : subgroupRank (CA.map q) ≤ subgroupRank C :=
      (subgroupRank_map_le q CA).trans (subgroupRank_mono inf_le_left)
    unfold subgroupRank at hCA_le ⊢
    linarith
  -- Step 4: Lift back from `B1'' ⊔ B2'' ⊔ B3''` to `B1 ⊔ B2 ⊔ B3`.
  have hB_lift : subgroupRank (B1 ⊔ B2 ⊔ B3) - subgroupRank (B1'' ⊔ B2'' ⊔ B3'') ≤
      (subgroupRank B1 - subgroupRank B1'') +
      (subgroupRank B2 - subgroupRank B2'') +
      (subgroupRank B3 - subgroupRank B3'') := by
    have s1 := subgroupRank_sup_sub_le (inf_le_left.trans inf_le_left : B1'' ≤ B1) (B2 ⊔ B3)
    have s2 := subgroupRank_sup_sub_le (inf_le_left.trans inf_le_left : B2'' ≤ B2) (B1'' ⊔ B3)
    have s3 := subgroupRank_sup_sub_le (inf_le_left.trans inf_le_left : B3'' ≤ B3) (B1'' ⊔ B2'')
    have e1 : B1 ⊔ (B2 ⊔ B3) = B1 ⊔ B2 ⊔ B3 := (sup_assoc B1 B2 B3).symm
    have e2 : B1'' ⊔ (B2 ⊔ B3) = B2 ⊔ (B1'' ⊔ B3) := by rw [sup_left_comm]
    have e3 : B2'' ⊔ (B1'' ⊔ B3) = B3 ⊔ (B1'' ⊔ B2'') := by ac_rfl
    have e4 : B3'' ⊔ (B1'' ⊔ B2'') = B1'' ⊔ B2'' ⊔ B3'' := sup_comm B3'' (B1'' ⊔ B2'')
    rw [e1, e2] at s1
    rw [e3] at s2
    rw [e4] at s3
    linarith
  have hBsum_O : subgroupRank (B1'' ⊔ B2'' ⊔ B3'') ≤
      subgroupRank ((B1'' ⊔ B2'' ⊔ B3'').map q) + subgroupRank d.O := by
    have h := subgroupRank_le_map_add_ker q (B1'' ⊔ B2'' ⊔ B3'')
    have hker : q.ker = d.O := QuotientAddGroup.ker_mk' d.O
    rwa [hker] at h
  have h1 := hstep1_i A1 B1 Ane1
  have h2' := hstep1_i A2 B2 Ane2
  have h3 := hstep1_i A3 B3 Ane3
  have hO_rank := d.hO_rank
  linarith

/-! ## Bridging to `evalSparse7 form_lb2` and `evalSparse7 form_la2` -/

omit [Fintype V] in
private lemma subsum_eval_helper (U : Fin 7 → AddSubgroup V) :
    (subsum U (maskToFinset7 1) = U 0) ∧
    (subsum U (maskToFinset7 2) = U 1) ∧
    (subsum U (maskToFinset7 4) = U 2) ∧
    (subsum U (maskToFinset7 3) = U 0 ⊔ U 1) ∧
    (subsum U (maskToFinset7 5) = U 0 ⊔ U 2) ∧
    (subsum U (maskToFinset7 6) = U 1 ⊔ U 2) ∧
    (subsum U (maskToFinset7 7) = U 0 ⊔ U 1 ⊔ U 2) ∧
    (subsum U (maskToFinset7 11) = U 3 ⊔ (U 0 ⊔ U 1)) ∧
    (subsum U (maskToFinset7 12) = U 2 ⊔ U 3) ∧
    (subsum U (maskToFinset7 18) = U 1 ⊔ U 4) ∧
    (subsum U (maskToFinset7 21) = U 4 ⊔ (U 0 ⊔ U 2)) ∧
    (subsum U (maskToFinset7 33) = U 0 ⊔ U 5) ∧
    (subsum U (maskToFinset7 38) = U 5 ⊔ (U 1 ⊔ U 2)) ∧
    (subsum U (maskToFinset7 56) = U 5 ⊔ U 4 ⊔ U 3) ∧
    (subsum U (maskToFinset7 64) = U 6) ∧
    (subsum U (maskToFinset7 65) = U 0 ⊔ U 6) ∧
    (subsum U (maskToFinset7 66) = U 1 ⊔ U 6) ∧
    (subsum U (maskToFinset7 68) = U 2 ⊔ U 6) ∧
    (subsum U (maskToFinset7 67) = U 6 ⊔ (U 0 ⊔ U 1)) ∧
    (subsum U (maskToFinset7 69) = U 6 ⊔ (U 0 ⊔ U 2)) ∧
    (subsum U (maskToFinset7 70) = U 6 ⊔ (U 1 ⊔ U 2)) ∧
    (subsum U (maskToFinset7 71) = U 6 ⊔ (U 0 ⊔ U 1 ⊔ U 2)) ∧
    (subsum U (maskToFinset7 76) = U 6 ⊔ U 2 ⊔ U 3) ∧
    (subsum U (maskToFinset7 82) = U 6 ⊔ U 1 ⊔ U 4) ∧
    (subsum U (maskToFinset7 97) = U 6 ⊔ U 0 ⊔ U 5) := by
  have m1  : maskToFinset7 1  = {0} := by decide
  have m2  : maskToFinset7 2  = {1} := by decide
  have m4  : maskToFinset7 4  = {2} := by decide
  have m3  : maskToFinset7 3  = {0, 1} := by decide
  have m5  : maskToFinset7 5  = {0, 2} := by decide
  have m6  : maskToFinset7 6  = {1, 2} := by decide
  have m7  : maskToFinset7 7  = {0, 1, 2} := by decide
  have m11 : maskToFinset7 11 = {0, 1, 3} := by decide
  have m12 : maskToFinset7 12 = {2, 3} := by decide
  have m18 : maskToFinset7 18 = {1, 4} := by decide
  have m21 : maskToFinset7 21 = {0, 2, 4} := by decide
  have m33 : maskToFinset7 33 = {0, 5} := by decide
  have m38 : maskToFinset7 38 = {1, 2, 5} := by decide
  have m56 : maskToFinset7 56 = {3, 4, 5} := by decide
  have m64 : maskToFinset7 64 = {6} := by decide
  have m65 : maskToFinset7 65 = {0, 6} := by decide
  have m66 : maskToFinset7 66 = {1, 6} := by decide
  have m68 : maskToFinset7 68 = {2, 6} := by decide
  have m67 : maskToFinset7 67 = {0, 1, 6} := by decide
  have m69 : maskToFinset7 69 = {0, 2, 6} := by decide
  have m70 : maskToFinset7 70 = {1, 2, 6} := by decide
  have m71 : maskToFinset7 71 = {0, 1, 2, 6} := by decide
  have m76 : maskToFinset7 76 = {2, 3, 6} := by decide
  have m82 : maskToFinset7 82 = {1, 4, 6} := by decide
  have m97 : maskToFinset7 97 = {0, 5, 6} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [m1, m2, m4, m3, m5, m6, m7, m11, m12, m18, m21, m33, m38, m56,
      m64, m65, m66, m68, m67, m69, m70, m71, m76, m82, m97, subsum, Finset.sup_insert,
      Finset.sup_singleton]
  all_goals ac_rfl

/-- **M1 Lemma 1 (`LB_2`, odd-order groups)**:
For every finite abelian group `V` of odd order and every seven subgroups `U : Fin 7 → AddSubgroup V`,
`0 ≤ evalSparse7 form_lb2 (subgroupPolymatroid U).val`. -/
theorem lemma1_LB2_odd (hodd : Odd (Fintype.card V)) (U : Fin 7 → AddSubgroup V) :
    0 ≤ evalSparse7 form_lb2 (subgroupPolymatroid U).val := by
  have h := lemma1_LB2_subgroups hodd (U 0) (U 1) (U 2) (U 5) (U 4) (U 3) (U 6)
  have hm := subsum_eval_helper U
  simp only [form_lb2, evalSparse7, subgroupPolymatroid, hm.1, hm.2.1, hm.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  dsimp only at h
  norm_num
  linarith

/-- **M1 Lemma 1 (`LA_2`, 2-torsion groups)**:
For every finite abelian group `V` of exponent dividing `2` and every seven subgroups
`U : Fin 7 → AddSubgroup V`, `0 ≤ evalSparse7 form_la2 (subgroupPolymatroid U).val`. -/
theorem lemma1_LA2_two_torsion (h2 : ∀ v : V, (2 : ℕ) • v = 0) (U : Fin 7 → AddSubgroup V) :
    0 ≤ evalSparse7 form_la2 (subgroupPolymatroid U).val := by
  have h := lemma1_LA2_subgroups h2 (U 0) (U 1) (U 2) (U 5) (U 4) (U 3) (U 6)
  have hm := subsum_eval_helper U
  have e76 : U 3 ⊔ U 2 ⊔ U 6 = U 6 ⊔ U 2 ⊔ U 3 := by ac_rfl
  have e82 : U 4 ⊔ U 1 ⊔ U 6 = U 6 ⊔ U 1 ⊔ U 4 := by ac_rfl
  have e97 : U 5 ⊔ U 0 ⊔ U 6 = U 6 ⊔ U 0 ⊔ U 5 := by ac_rfl
  dsimp only at h
  rw [e76, e82, e97] at h
  simp only [form_la2, evalSparse7, subgroupPolymatroid, hm.1, hm.2.1, hm.2.2.1,
    hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  norm_num
  linarith

end Lemma1Core

end M1Lean
