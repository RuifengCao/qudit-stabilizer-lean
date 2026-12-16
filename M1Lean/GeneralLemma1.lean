module

public import M1Lean.AbelianJI
public import M1Lean.DictionaryCSS
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# General `t ≥ 2` Lemma 1 (`LB_t`, `LA_t`), Exponent-`t^a` Lemma 6.6, Derived-`C` Lemma C.2,
# and Exact Evaluation on the `J - I` Configuration

Formalizes M1 Supplementary Note 3 (`appC_lemma1.tex`) and Supplementary Lemma 6.6
(`appF2_reverse.tex` L89-100) for arbitrary `t ≥ 2` (`M = t + 1`) and arbitrary finite abelian
groups `V`:
1. `lemma1_LB_general`: `M h(C) ≤ h(B_1⋯B_M) + M [γ + M α + ∑_i (δ_i + ε_i + ζ_i)]` when
   multiplication by `t` is injective on `V`.
2. `card_torsion_pow_ge` & `lemma6_6_LA_exp`: for any `a ≥ 1`, if `(t^a) • V = 0`, then
   `h(B_1⋯B_M) ≤ (M - 1 / a) h(C) + M α + M γ + ∑_i (ζ_i + η_i)`.
3. `lemma1_LA_general`: the `a = 1` specialization (`t • V = 0`).
4. `lemmaC2_LB_star` & `lemmaC2_LA_star`: the derived-`C` inequalities `LB_t^*` and `LA_t^*` in
   `2M` subgroup variables (`appC_lemma1.tex` Lemma C.2).
5. `jiConfig_eval`: exact evaluation of `|B_1 + ⋯ + B_M| = (N / gcd(t, N)) * N^t` and vanishing
   of all error terms (plus coloop-freeness) on the `J - I` configuration over `ZMod N`.
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

/-! ## Finite-Index Subgroup Rank Calculus -/

section FinsetSubgroupRank

variable {V : Type*} [AddCommGroup V] [Fintype V]

theorem subgroupRank_sup_finset_le {ι : Type*} (S : Finset ι) (F : ι → AddSubgroup V) :
    subgroupRank (S.sup F) ≤ ∑ i ∈ S, subgroupRank (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [subgroupRank_bot]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have h1 := subgroupRank_sup_le (F a) (s.sup F)
    linarith

theorem subgroupRank_F1_finset {ι : Type*} (S : Finset ι) (X : AddSubgroup V)
    (W : ι → AddSubgroup V) :
    subgroupRank X - subgroupRank (X ⊓ S.inf W) ≤
      ∑ i ∈ S, (subgroupRank X - subgroupRank (X ⊓ W i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have h1 := subgroupRank_F1_two X (W a) (s.inf W)
    have hinf : X ⊓ (W a ⊓ s.inf W) = X ⊓ W a ⊓ s.inf W := (inf_assoc _ _ _).symm
    rw [hinf]
    linarith

theorem subgroupRank_sup_sub_finset_le {ι : Type*} (S : Finset ι) (F F' : ι → AddSubgroup V)
    (hle : ∀ i ∈ S, F' i ≤ F i) :
    subgroupRank (S.sup F) - subgroupRank (S.sup F') ≤
      ∑ i ∈ S, (subgroupRank (F i) - subgroupRank (F' i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert ha]
    have ha_le : F' a ≤ F a := hle a (Finset.mem_insert_self a s)
    have hs_le : ∀ i ∈ s, F' i ≤ F i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    have hsup_le : s.sup F' ≤ s.sup F := Finset.sup_mono_fun hs_le
    have h1 := subgroupRank_sup_sub_le ha_le (s.sup F)
    have h2 := subgroupRank_sup_sub_le hsup_le (F' a)
    rw [sup_comm (s.sup F) (F' a), sup_comm (s.sup F') (F' a)] at h2
    have h3 := ih hs_le
    linarith

/-- If `v ↦ t • v` is injective on a finite abelian group `V`, it is also injective on `V ⧸ O`. -/
theorem nsmul_injective_quotient {t : ℕ} (ht : Function.Injective (fun v : V => t • v))
    (O : AddSubgroup V) :
    Function.Injective (fun x : V ⧸ O => t • x) := by
  -- First show `o ↦ t • o` maps `O` bijectively onto `O`.
  let fO : ↥O → ↥O := fun o => ⟨t • o.1, O.nsmul_mem o.2 t⟩
  have hfO_inj : Function.Injective fO := fun a b h =>
    Subtype.ext (ht (congrArg Subtype.val h))
  have hfO_surj : Function.Surjective fO := Finite.injective_iff_surjective.mp hfO_inj
  intro x y hxy
  rcases QuotientAddGroup.mk'_surjective O x with ⟨vx, rfl⟩
  rcases QuotientAddGroup.mk'_surjective O y with ⟨vy, rfl⟩
  have h0 : QuotientAddGroup.mk' O (t • (vx - vy)) = 0 := by
    rw [map_nsmul, map_sub, smul_sub, sub_eq_zero]
    exact hxy
  have hmem : t • (vx - vy) ∈ O := (QuotientAddGroup.eq_zero_iff _).mp h0
  rcases hfO_surj ⟨t • (vx - vy), hmem⟩ with ⟨⟨o, ho⟩, ho_eq⟩
  have heq : t • o = t • (vx - vy) := congrArg Subtype.val ho_eq
  have hv : vx - vy = o := (ht heq).symm
  have hvmem : vx - vy ∈ O := hv ▸ ho
  exact sub_eq_zero.mp (by rw [← map_sub]; exact (QuotientAddGroup.eq_zero_iff _).mpr hvmem)

/-- Elementary 6-line torsion cardinality bound: if `(t^a) • Y = 0` (`a ≥ 1`) in a finite abelian
group `Y`, then `|Y| ≤ |Y[t]| ^ a`. -/
theorem card_torsion_pow_ge {Y : Type*} [AddCommGroup Y] [Fintype Y] {t : ℕ} :
    ∀ {a : ℕ}, 1 ≤ a → (∀ y : Y, (t ^ a) • y = 0) →
      Nat.card Y ≤ (Nat.card {y : Y // t • y = 0}) ^ a := by
  intro a ha
  induction a generalizing Y with
  | zero => omega
  | succ k ih =>
    intro hExp
    cases k with
    | zero =>
      have h1 : ∀ y : Y, t • y = 0 := fun y => by simpa using hExp y
      have e : {y : Y // t • y = 0} ≃ Y :=
        { toFun := Subtype.val
          invFun := fun y => ⟨y, h1 y⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [pow_one, Nat.card_congr e]
    | succ k' =>
      let μ : Y →+ Y :=
        { toFun := fun y => t • y
          map_zero' := smul_zero t
          map_add' := fun x y => smul_add t x y }
      have hY'exp : ∀ y' : ↥μ.range, (t ^ (k' + 1)) • y' = 0 := by
        rintro ⟨_, ⟨y, rfl⟩⟩
        apply Subtype.ext
        change (t ^ (k' + 1)) • (t • y) = 0
        rw [← mul_nsmul', ← pow_succ]
        exact hExp y
      have hih := @ih ↥μ.range _ (Fintype.ofFinite _) (by omega) hY'exp
      have hker_le : Nat.card {y' : ↥μ.range // t • y' = 0} ≤ Nat.card {y : Y // t • y = 0} := by
        let incl : {y' : ↥μ.range // t • y' = 0} → {y : Y // t • y = 0} :=
          fun p => ⟨p.1.1, congrArg Subtype.val p.2⟩
        refine Nat.card_le_card_of_injective incl ?_
        intro a b h
        have h1 : (incl a).1 = (incl b).1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h1)
      have eKer : ↥μ.ker ≃ {y : Y // t • y = 0} :=
        { toFun := fun p => ⟨p.1, p.2⟩
          invFun := fun p => ⟨p.1, p.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hcard := nat_card_eq_range_mul_ker μ
      rw [Nat.card_congr eKer] at hcard
      calc Nat.card Y = Nat.card ↥μ.range * Nat.card {y : Y // t • y = 0} := hcard
        _ ≤ (Nat.card {y' : ↥μ.range // t • y' = 0}) ^ (k' + 1) * Nat.card {y : Y // t • y = 0} :=
          Nat.mul_le_mul_right _ hih
        _ ≤ (Nat.card {y : Y // t • y = 0}) ^ (k' + 1) * Nat.card {y : Y // t • y = 0} :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hker_le _)
        _ = (Nat.card {y : Y // t • y = 0}) ^ (k' + 2) := (pow_succ _ _).symm

end FinsetSubgroupRank

/-! ## General `t ≥ 2` Step-0 Direct-Sum Quotient and Projections -/

section GeneralLemma1Proof

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- Setup data for M1 Lemma 1 at general `t ≥ 2`, `M = t + 1`:
separates `A : Fin (t + 1) → AddSubgroup V` in `V ⧸ O` with projections `π_k` satisfying
the twist identity `∑_k (y - π_k y) = t • y`. -/
private structure Step0Data (V : Type*) [AddCommGroup V] [Fintype V] (t : ℕ)
    (A : Fin (t + 1) → AddSubgroup V) where
  O : AddSubgroup V
  hO_le_Ane : ∀ i : Fin (t + 1), O ≤ (Finset.univ.erase i).sup A
  hO_rank : subgroupRank O ≤
    ((t + 1 : ℕ) : ℝ) * ((∑ i : Fin (t + 1), subgroupRank (A i)) - subgroupRank (Finset.univ.sup A))
  Abar : AddSubgroup (V ⧸ O)
  hAbar : Abar = (Finset.univ.sup A).map (QuotientAddGroup.mk' O)
  π : Fin (t + 1) → ↥Abar →+ ↥Abar
  hπ_sum : ∀ y : ↥Abar, ∑ k : Fin (t + 1), π k y = y
  hπ_Ai : ∀ (k : Fin (t + 1)) (a : V) (_ha : a ∈ A k) (hmem : QuotientAddGroup.mk' O a ∈ Abar),
    π k ⟨QuotientAddGroup.mk' O a, hmem⟩ = ⟨QuotientAddGroup.mk' O a, hmem⟩
  hπ_Ane : ∀ (k : Fin (t + 1)) (a : V) (_ha : a ∈ (Finset.univ.erase k).sup A)
      (hmem : QuotientAddGroup.mk' O a ∈ Abar),
    π k ⟨QuotientAddGroup.mk' O a, hmem⟩ = 0
  hπ_twist : ∀ y : ↥Abar, ∑ k : Fin (t + 1), (y - π k y) = t • y
  hπ_comp : ∀ (k i : Fin (t + 1)) (z : ↥Abar), π k (π i z) = if i = k then π k z else 0
  hker_pre : ∀ (k : Fin (t + 1)) (x : V) (hx : QuotientAddGroup.mk' O x ∈ Abar),
    π k ⟨QuotientAddGroup.mk' O x, hx⟩ = 0 → x ∈ (Finset.univ.erase k).sup A

private noncomputable def mkStep0Data (t : ℕ) (A : Fin (t + 1) → AddSubgroup V) :
    Step0Data V t A := by
  classical
  let M := t + 1
  let Aall : AddSubgroup V := Finset.univ.sup A
  let Ane : Fin M → AddSubgroup V := fun i => (Finset.univ.erase i).sup A
  let Oi : Fin M → AddSubgroup V := fun i => A i ⊓ Ane i
  let O : AddSubgroup V := Finset.univ.sup Oi
  have hO_le_Ane : ∀ i : Fin M, O ≤ Ane i := by
    intro i
    refine Finset.sup_le fun j _ => ?_
    by_cases hji : j = i
    · subst hji; exact inf_le_right
    · exact le_trans inf_le_left (Finset.le_sup (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
  have hOi_rank : ∀ i : Fin M,
      subgroupRank (Oi i) ≤ (∑ j : Fin M, subgroupRank (A j)) - subgroupRank Aall := by
    intro i
    have hsup : A i ⊔ Ane i = Aall := by
      have hins : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
      unfold Ane Aall
      conv_rhs => rw [← hins, Finset.sup_insert]
    have hmod := subgroupRank_modular (A i) (Ane i)
    rw [hsup] at hmod
    have hAne_le := subgroupRank_sup_finset_le (Finset.univ.erase i) A
    have hsum : subgroupRank (A i) + ∑ j ∈ Finset.univ.erase i, subgroupRank (A j) =
        ∑ j : Fin M, subgroupRank (A j) :=
      Finset.add_sum_erase (f := fun j => subgroupRank (A j)) Finset.univ (Finset.mem_univ i)
    linarith
  have hO_rank : subgroupRank O ≤ (M : ℝ) * ((∑ j : Fin M, subgroupRank (A j)) - subgroupRank Aall) := by
    have h1 := subgroupRank_sup_finset_le Finset.univ Oi
    have h2 : ∑ i : Fin M, subgroupRank (Oi i) ≤
        ∑ _i : Fin M, ((∑ j : Fin M, subgroupRank (A j)) - subgroupRank Aall) :=
      Finset.sum_le_sum fun i _ => hOi_rank i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith
  let q := QuotientAddGroup.mk' O
  let Abar : AddSubgroup (V ⧸ O) := Aall.map q
  -- Direct sum map `sumA : (∀ i, ↥((A i).map q)) →+ ↥Abar`.
  let sumA : (∀ i : Fin M, ↥((A i).map q)) →+ ↥Abar :=
    { toFun := fun f =>
        ⟨∑ i : Fin M, (f i).1, AddSubgroup.sum_mem _ fun i _ =>
          AddSubgroup.map_mono (Finset.le_sup (Finset.mem_univ i) : A i ≤ Aall) (f i).2⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun f g => by apply Subtype.ext; simp [Finset.sum_add_distrib] }
  have hsumA_inj : Function.Injective sumA := by
    intro f g hfg
    suffices h0 : ∀ h : (∀ i : Fin M, ↥((A i).map q)), sumA h = 0 → h = 0 by
      have hsub : sumA (f - g) = 0 := by rw [map_sub, hfg, sub_self]
      exact sub_eq_zero.mp (h0 (f - g) hsub)
    intro h hh
    have hrep : ∀ i : Fin M, ∃ a : V, a ∈ A i ∧ q a = (h i).1 := fun i => (h i).2
    let a : Fin M → V := fun i => Classical.choose (hrep i)
    have ha_mem : ∀ i, a i ∈ A i := fun i => (Classical.choose_spec (hrep i)).1
    have ha_q : ∀ i, q (a i) = (h i).1 := fun i => (Classical.choose_spec (hrep i)).2
    have hsum_O : ∑ i : Fin M, a i ∈ O := by
      have hq0 : q (∑ i : Fin M, a i) = 0 := by
        rw [map_sum]
        simp_rw [ha_q]
        exact congrArg Subtype.val hh
      exact (QuotientAddGroup.eq_zero_iff _).mp hq0
    -- Write `∑ i, a i = ∑ i, o i` with `o i ∈ Oi i`.
    have hexO : ∀ (S : Finset (Fin M)) (x : V), x ∈ S.sup Oi →
        ∃ o : Fin M → V, (∀ i, o i ∈ Oi i) ∧ ∑ i ∈ S, o i = x := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro x hx; rw [Finset.sup_empty, AddSubgroup.mem_bot] at hx; subst hx
        exact ⟨fun _ => 0, fun i => (Oi i).zero_mem, by simp⟩
      | @insert k s hk ih =>
        intro x hx
        rw [Finset.sup_insert] at hx
        rcases AddSubgroup.mem_sup.mp hx with ⟨ok, hok, y, hy, rfl⟩
        rcases ih y hy with ⟨o, ho, rfl⟩
        refine ⟨fun i => if i = k then ok else o i,
          fun i => by dsimp only; split_ifs with hi; subst hi; exact hok; exact ho i, ?_⟩
        rw [Finset.sum_insert hk]; simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ k := fun h => hk (h ▸ hi)
        simp [hne]
    rcases hexO Finset.univ (∑ i : Fin M, a i) hsum_O with ⟨o, ho, ho_sum⟩
    funext k
    apply Subtype.ext
    rw [← ha_q k]
    have hak_mem : a k - o k ∈ Oi k := by
      refine ⟨(A k).sub_mem (ha_mem k) (ho k).1, ?_⟩
      have hdiff_sum : ∑ i : Fin M, (a i - o i) = 0 := by
        rw [Finset.sum_sub_distrib, ho_sum, sub_self]
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => a i - o i) (Finset.mem_univ k)
      rw [hdiff_sum] at hsplit
      have hEq : a k - o k = - ∑ i ∈ Finset.univ.erase k, (a i - o i) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [hEq]
      refine (Ane k).neg_mem (AddSubgroup.sum_mem _ fun i hi => ?_)
      have hle : A i ≤ Ane k := Finset.le_sup hi
      exact hle ((A i).sub_mem (ha_mem i) (ho i).1)
    have hak_O : a k ∈ O := by
      have h1 : a k - o k ∈ O := (Finset.le_sup (Finset.mem_univ k) : Oi k ≤ O) hak_mem
      have h2 : o k ∈ O := (Finset.le_sup (Finset.mem_univ k) : Oi k ≤ O) (ho k)
      have hadd : (a k - o k) + o k = a k := sub_add_cancel _ _
      rw [← hadd]
      exact O.add_mem h1 h2
    exact (QuotientAddGroup.eq_zero_iff (a k)).mpr hak_O
  have hsumA_surj : Function.Surjective sumA := by
    rintro ⟨y, ⟨v, hv, rfl⟩⟩
    have hexA : ∀ (S : Finset (Fin M)) (x : V), x ∈ S.sup A →
        ∃ a : Fin M → V, (∀ i, a i ∈ A i) ∧ ∑ i ∈ S, a i = x := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro x hx; rw [Finset.sup_empty, AddSubgroup.mem_bot] at hx; subst hx
        exact ⟨fun _ => 0, fun i => (A i).zero_mem, by simp⟩
      | @insert k s hk ih =>
        intro x hx
        rw [Finset.sup_insert] at hx
        rcases AddSubgroup.mem_sup.mp hx with ⟨ak, hak, w, hw, rfl⟩
        rcases ih w hw with ⟨a, ha, rfl⟩
        refine ⟨fun i => if i = k then ak else a i,
          fun i => by dsimp only; split_ifs with hi; subst hi; exact hak; exact ha i, ?_⟩
        rw [Finset.sum_insert hk]; simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ k := fun h => hk (h ▸ hi)
        simp [hne]
    rcases hexA Finset.univ v hv with ⟨a, ha, rfl⟩
    refine ⟨fun i => ⟨q (a i), ⟨a i, ha i, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change ∑ i : Fin M, q (a i) = q (∑ i : Fin M, a i)
    exact (map_sum q a Finset.univ).symm
  let eSum : (∀ i : Fin M, ↥((A i).map q)) ≃+ ↥Abar :=
    AddEquiv.ofBijective sumA ⟨hsumA_inj, hsumA_surj⟩
  let π : Fin M → ↥Abar →+ ↥Abar := fun k =>
    { toFun := fun y =>
        ⟨(eSum.symm y k).1,
          AddSubgroup.map_mono (Finset.le_sup (Finset.mem_univ k) : A k ≤ Aall) (eSum.symm y k).2⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun y1 y2 => by apply Subtype.ext; simp }
  have hπ_sum : ∀ y : ↥Abar, ∑ k : Fin M, π k y = y := by
    intro y
    apply Subtype.ext
    have h1 := congrArg Subtype.val (eSum.apply_symm_apply y)
    have h2 : (∑ k : Fin M, π k y).1 = ∑ k : Fin M, (π k y).1 := map_sum Abar.subtype _ _
    rw [h2]
    exact h1
  have hπ_Ai : ∀ (k : Fin M) (a : V) (ha : a ∈ A k) (hmem : q a ∈ Abar),
      π k ⟨q a, hmem⟩ = ⟨q a, hmem⟩ := by
    intro k a ha hmem
    let f : ∀ i : Fin M, ↥((A i).map q) := fun i =>
      if h : i = k then ⟨q a, ⟨a, h ▸ ha, rfl⟩⟩ else 0
    have hsf : eSum f = ⟨q a, hmem⟩ := by
      apply Subtype.ext
      change ∑ i : Fin M, (f i).1 = q a
      rw [Finset.sum_eq_single k]
      · simp [f]
      · intro i _ hik; simp [f, hik]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsym : eSum.symm ⟨q a, hmem⟩ = f := by rw [← hsf, eSum.symm_apply_apply]
    apply Subtype.ext
    change (eSum.symm ⟨q a, hmem⟩ k).1 = q a
    rw [hsym]; simp [f]
  have hπ_Ane : ∀ (k : Fin M) (a : V) (ha : a ∈ Ane k) (hmem : q a ∈ Abar),
      π k ⟨q a, hmem⟩ = 0 := by
    intro k a ha hmem
    have hexA : ∀ (S : Finset (Fin M)) (x : V), x ∈ S.sup A →
        ∃ b : Fin M → V, (∀ i, b i ∈ A i) ∧ (∀ i ∉ S, b i = 0) ∧ ∑ i ∈ S, b i = x := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro x hx; rw [Finset.sup_empty, AddSubgroup.mem_bot] at hx; subst hx
        exact ⟨fun _ => 0, fun i => (A i).zero_mem, fun _ _ => rfl, by simp⟩
      | @insert j s hj ih =>
        intro x hx
        rw [Finset.sup_insert] at hx
        rcases AddSubgroup.mem_sup.mp hx with ⟨bj, hbj, w, hw, rfl⟩
        rcases ih w hw with ⟨b, hb, hb0, rfl⟩
        refine ⟨fun i => if i = j then bj else b i,
          fun i => by dsimp only; split_ifs with hi; subst hi; exact hbj; exact hb i,
          fun i hi => by
            have hne : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j s)
            have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
            simp [hne, hb0 i his], ?_⟩
        rw [Finset.sum_insert hj]; simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [hne]
    rcases hexA (Finset.univ.erase k) a ha with ⟨b, hb, hb0, hsum_b⟩
    let f : ∀ i : Fin M, ↥((A i).map q) := fun i => ⟨q (b i), ⟨b i, hb i, rfl⟩⟩
    have hsf : eSum f = ⟨q a, hmem⟩ := by
      apply Subtype.ext
      change ∑ i : Fin M, q (b i) = q a
      rw [← map_sum, ← hsum_b]
      congr 1
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      exact hb0 i hi
    have hsym : eSum.symm ⟨q a, hmem⟩ = f := by rw [← hsf, eSum.symm_apply_apply]
    apply Subtype.ext
    change (eSum.symm ⟨q a, hmem⟩ k).1 = 0
    rw [hsym]
    have hbk : b k = 0 := hb0 k (Finset.notMem_erase k Finset.univ)
    change q (b k) = 0
    rw [hbk, map_zero]
  have hπ_twist : ∀ y : ↥Abar, ∑ k : Fin M, (y - π k y) = t • y := by
    intro y
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hπ_sum y]
    change (t + 1) • y - y = t • y
    rw [add_nsmul, one_nsmul, add_sub_cancel_right]
  have hker_pre : ∀ (k : Fin M) (x : V) (hx : q x ∈ Abar),
      π k ⟨q x, hx⟩ = 0 → x ∈ Ane k := by
    intro k x hx hπ0
    let f := eSum.symm ⟨q x, hx⟩
    have hfk : (f k).1 = 0 := congrArg Subtype.val hπ0
    have hrep : ∀ i : Fin M, ∃ b : V, b ∈ A i ∧ q b = (f i).1 := fun i => (f i).2
    let b : Fin M → V := fun i => Classical.choose (hrep i)
    have hb_mem : ∀ i, b i ∈ A i := fun i => (Classical.choose_spec (hrep i)).1
    have hb_q : ∀ i, q (b i) = (f i).1 := fun i => (Classical.choose_spec (hrep i)).2
    have hsum_eq : q x = ∑ i ∈ Finset.univ.erase k, q (b i) := by
      have h1 := congrArg Subtype.val (eSum.apply_symm_apply ⟨q x, hx⟩)
      change ∑ i : Fin M, (f i).1 = q x at h1
      rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hfk, zero_add]
      exact Finset.sum_congr rfl fun i _ => (hb_q i).symm
    have hdiff_O : x - ∑ i ∈ Finset.univ.erase k, b i ∈ O := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change q (x - ∑ i ∈ Finset.univ.erase k, b i) = 0
      rw [map_sub, map_sum, hsum_eq, sub_self]
    have hsum_Ane : ∑ i ∈ Finset.univ.erase k, b i ∈ Ane k :=
      AddSubgroup.sum_mem _ fun i hi => (Finset.le_sup hi : A i ≤ Ane k) (hb_mem i)
    have hx_eq : x = (x - ∑ i ∈ Finset.univ.erase k, b i) + ∑ i ∈ Finset.univ.erase k, b i := by abel
    rw [hx_eq]
    exact (Ane k).add_mem (hO_le_Ane k hdiff_O) hsum_Ane
  have hπ_comp : ∀ (k i : Fin M) (z : ↥Abar), π k (π i z) = if i = k then π k z else 0 := by
    intro k i z
    rcases (eSum.symm z i).2 with ⟨a, ha, hqa⟩
    have hqa_mem : q a ∈ Abar := hqa ▸ (π i z).2
    have hz_eq : π i z = ⟨q a, hqa_mem⟩ := Subtype.ext hqa.symm
    rw [hz_eq]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      rw [hπ_Ai i a ha hqa_mem, ← hz_eq]
    · simp only [hik, ↓reduceIte]
      have ha_ane : a ∈ Ane k :=
        (Finset.le_sup (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) : A i ≤ Ane k) ha
      exact hπ_Ane k a ha_ane hqa_mem
  exact
    { O := O, hO_le_Ane := hO_le_Ane, hO_rank := hO_rank,
      Abar := Abar, hAbar := rfl, π := π,
      hπ_sum := hπ_sum, hπ_Ai := hπ_Ai, hπ_Ane := hπ_Ane,
      hπ_twist := hπ_twist, hπ_comp := hπ_comp, hker_pre := hker_pre }

/-- **M1 Lemma 1 (`LB_t`, general `t ≥ 2`, `M = t + 1`)**:
If multiplication by `t` is injective on a finite abelian group `V`, then for any subgroups
`A, B : Fin (t + 1) → AddSubgroup V` and `C : AddSubgroup V`, the tightened Step-5 bound
`M h(C) ≤ h(B_1⋯B_M) + M ∑_i (ε_i + ζ_i) + M^2 α + ∑_i δ_i` holds (and hence also the stated
form with `M γ + M ∑_i δ_i`). -/
theorem lemma1_LB_general {t : ℕ} (ht : Function.Injective (fun v : V => t • v))
    (A B : Fin (t + 1) → AddSubgroup V) (C : AddSubgroup V) :
    let M := t + 1
    let Aall := Finset.univ.sup A
    let Ball := Finset.univ.sup B
    let Ane : Fin M → AddSubgroup V := fun i => (Finset.univ.erase i).sup A
    let α := (∑ i : Fin M, subgroupRank (A i)) - subgroupRank Aall
    let γ := subgroupRank (C ⊔ Aall) - subgroupRank Aall
    let δ : Fin M → ℝ := fun i => subgroupRank (C ⊓ Ane i)
    let ε : Fin M → ℝ := fun i => subgroupRank (C ⊔ A i ⊔ B i) - subgroupRank (A i ⊔ B i)
    let ζ : Fin M → ℝ := fun i => subgroupRank (B i ⊔ Ane i) - subgroupRank (Ane i)
    ((M : ℝ) * subgroupRank C ≤
      subgroupRank Ball + (M : ℝ) * (∑ i : Fin M, (ε i + ζ i)) +
        ((M : ℝ) ^ 2) * α + ∑ i : Fin M, δ i) ∧
    ((M : ℝ) * subgroupRank C ≤
      subgroupRank Ball + (M : ℝ) * (γ + (M : ℝ) * α + ∑ i : Fin M, (δ i + ε i + ζ i))) := by
  classical
  intro M Aall Ball Ane α γ δ ε ζ
  let d := mkStep0Data t A
  let q := QuotientAddGroup.mk' d.O
  let B' : Fin M → AddSubgroup V := fun i => B i ⊓ Ane i
  let C1 : AddSubgroup V := C ⊓ Finset.univ.inf (fun i => A i ⊔ B' i)
  have hC1_le_A : C1 ≤ Aall := by
    let i0 : Fin M := ⟨0, Nat.succ_pos t⟩
    have h0 : A i0 ⊔ B' i0 ≤ Aall := by
      refine sup_le (Finset.le_sup (Finset.mem_univ i0)) ?_
      exact le_trans inf_le_right (Finset.sup_mono (Finset.subset_univ _))
    have hinf0 : Finset.univ.inf (fun i : Fin M => A i ⊔ B' i) ≤ A i0 ⊔ B' i0 :=
      Finset.inf_le (f := fun i : Fin M => A i ⊔ B' i) (Finset.mem_univ i0)
    exact le_trans inf_le_right (le_trans hinf0 h0)
  -- Step 1: `rank C1 ≥ rank C - ∑_i (ε_i + ζ_i)`.
  have hC1_rank : subgroupRank C - subgroupRank C1 ≤ ∑ i : Fin M, (ε i + ζ i) := by
    have hF1 := subgroupRank_F1_finset Finset.univ C (fun i => A i ⊔ B' i)
    have hterm : ∀ i : Fin M,
        subgroupRank C - subgroupRank (C ⊓ (A i ⊔ B' i)) ≤ ε i + ζ i := by
      intro i
      have hF2 := subgroupRank_F2 C (W1 := A i ⊔ B' i) (W2 := A i ⊔ B i)
        (sup_le_sup_left inf_le_left (A i))
      have hsub := subgroupRank_sup_sub_le (X' := B' i) (X := B i) inf_le_left (A i)
      rw [sup_comm (B i) (A i), sup_comm (B' i) (A i)] at hsub
      have hmodB := subgroupRank_modular (B i) (Ane i)
      have hmodC := subgroupRank_modular C (A i ⊔ B i)
      have hsupC : C ⊔ (A i ⊔ B i) = C ⊔ A i ⊔ B i := (sup_assoc _ _ _).symm
      rw [hsupC] at hmodC
      change subgroupRank C - subgroupRank (C ⊓ (A i ⊔ B' i)) ≤
        (subgroupRank (C ⊔ A i ⊔ B i) - subgroupRank (A i ⊔ B i)) +
        (subgroupRank (B i ⊔ Ane i) - subgroupRank (Ane i))
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    exact le_trans hF1 hsum
  -- Step 2 & 3: `Y = C1.map q ≤ Abar`, `y - π_i y ∈ (B i).map q` for `y ∈ Y`, and `rank K_i ≤ δ_i`.
  let Y : AddSubgroup ↥d.Abar :=
    { carrier := {y | y.1 ∈ C1.map q}
      zero_mem' := (C1.map q).zero_mem
      add_mem' := fun ha hb => (C1.map q).add_mem ha hb
      neg_mem' := fun ha => (C1.map q).neg_mem ha }
  have hY_card : Nat.card ↥Y = Nat.card ↥(C1.map q) := by
    have e : ↥Y ≃ ↥(C1.map q) :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun z => ⟨⟨z.1, by
          rw [d.hAbar]; exact AddSubgroup.map_mono hC1_le_A z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  have hstep2 : ∀ (i : Fin M) (y : ↥Y), (y.1 - d.π i y.1).1 ∈ (B i).map q := by
    intro i y
    rcases y.2 with ⟨x, hx, hqx⟩
    have hx_AB' : x ∈ A i ⊔ B' i :=
      (Finset.inf_le (f := fun j => A j ⊔ B' j) (Finset.mem_univ i)) hx.2
    rcases AddSubgroup.mem_sup.mp hx_AB' with ⟨a, ha, b, hb, hab⟩
    have hqa_mem : q a ∈ d.Abar := by
      rw [d.hAbar]; exact ⟨a, (Finset.le_sup (Finset.mem_univ i) : A i ≤ Aall) ha, rfl⟩
    have hqb_mem : q b ∈ d.Abar := by
      rw [d.hAbar]
      exact ⟨b, (Finset.sup_mono (Finset.subset_univ _) : Ane i ≤ Aall) hb.2, rfl⟩
    have hy_eq : y.1 = ⟨q a, hqa_mem⟩ + ⟨q b, hqb_mem⟩ := by
      apply Subtype.ext; change y.1.1 = q a + q b
      rw [← hqx, ← hab, map_add]
    have hπy : d.π i y.1 = ⟨q a, hqa_mem⟩ := by
      rw [hy_eq, map_add, d.hπ_Ai i a ha hqa_mem, d.hπ_Ane i b hb.2 hqb_mem, add_zero]
    have hsub : (y.1 - d.π i y.1).1 = q b := by
      rw [hπy, hy_eq]; change q a + q b - q a = q b; abel
    rw [hsub]
    exact ⟨b, hb.1, rfl⟩
  let K : Fin M → AddSubgroup ↥d.Abar := fun i => Y ⊓ (d.π i).ker
  have hK_rank : ∀ i : Fin M, subgroupRank (K i) ≤ δ i := by
    intro i
    -- `q` maps `C ⊓ Ane i` onto a subgroup containing `K i` (image in `V ⧸ O`).
    have hle : (K i).map d.Abar.subtype ≤ (C ⊓ Ane i).map q := by
      rintro z ⟨y, ⟨⟨x, hxC1, hqx⟩, hπ0⟩, hzy⟩
      have hx_Ane : x ∈ Ane i := d.hker_pre i x (hqx.symm ▸ y.2) (by
        have hEq : (⟨q x, hqx.symm ▸ y.2⟩ : ↥d.Abar) = y := Subtype.ext hqx
        rw [hEq]; exact hπ0)
      exact ⟨x, ⟨hxC1.1, hx_Ane⟩, hqx.trans hzy⟩
    have hcard_K : Nat.card ↥(K i) = Nat.card ↥((K i).map d.Abar.subtype) := by
      have e : ↥(K i) ≃ ↥((K i).map d.Abar.subtype) :=
        { toFun := fun p => ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩
          invFun := fun z =>
            let hz : z.1 ∈ d.Abar := by rcases z.2 with ⟨w, _, hwe⟩; rw [← hwe]; exact w.2
            ⟨⟨z.1, hz⟩, by
              rcases z.2 with ⟨w, hw, hwe⟩
              have hEq : (⟨z.1, hz⟩ : ↥d.Abar) = w := Subtype.ext hwe.symm
              rwa [hEq]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    unfold δ
    unfold subgroupRank
    rw [hcard_K]
    have h1 := subgroupRank_mono hle
    have h2 := subgroupRank_map_le q (C ⊓ Ane i)
    unfold subgroupRank at h1 h2
    linarith
  -- Step 4: `Φ : (Fin M → ↥Y) →+ ↥d.Abar`, `y ↦ ∑ i, (y i - π i (y i))`.
  let Φ : (Fin M → ↥Y) →+ ↥d.Abar :=
    { toFun := fun y => ∑ i : Fin M, ((y i).1 - d.π i (y i).1)
      map_zero' := by simp
      map_add' := fun y1 y2 => by
        simp only [Pi.add_apply, AddSubgroup.coe_add, map_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by abel }
  have hΦ_range : Φ.range.map d.Abar.subtype ≤ Ball.map q := by
    rintro z ⟨_, ⟨y, rfl⟩, rfl⟩
    change d.Abar.subtype (∑ i : Fin M, ((y i).1 - d.π i (y i).1)) ∈ Ball.map q
    rw [map_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    exact AddSubgroup.map_mono (Finset.le_sup (Finset.mem_univ i) : B i ≤ Ball) (hstep2 i (y i))
  -- Injectivity of `ker Φ → ∀ k, ↥(K k)` via `y ↦ fun k => σ - y k`.
  have hker_card : Nat.card ↥Φ.ker ≤ ∏ k : Fin M, Nat.card ↥(K k) := by
    let κ : ↥Φ.ker → ∀ k : Fin M, ↥(K k) := fun y k =>
      let σ : ↥d.Abar := ∑ i : Fin M, (y.1 i).1
      have hσ_mem : σ ∈ Y := AddSubgroup.sum_mem _ fun i _ => (y.1 i).2
      ⟨σ - (y.1 k).1, ⟨Y.sub_mem hσ_mem (y.1 k).2, by
        -- From `Φ y = 0`, `∑ i, (y i - π i (y i)) = 0`, apply `π k`!
        have hΦ0 : ∑ i : Fin M, ((y.1 i).1 - d.π i (y.1 i).1) = 0 := y.2
        have hsub : σ - ∑ i : Fin M, d.π i (y.1 i).1 = 0 := by
          rw [← Finset.sum_sub_distrib]; exact hΦ0
        have hσ_eq : σ = ∑ i : Fin M, d.π i (y.1 i).1 := sub_eq_zero.mp hsub
        change d.π k (σ - (y.1 k).1) = 0
        rw [map_sub, hσ_eq, map_sum]
        simp_rw [d.hπ_comp k]
        rw [Finset.sum_ite_eq' Finset.univ k]; simp only [Finset.mem_univ, ↓reduceIte, sub_self]⟩⟩
    have hκ_inj : Function.Injective κ := by
      have htQ : Function.Injective (fun x : V ⧸ d.O => t • x) := nsmul_injective_quotient ht d.O
      have htBar : Function.Injective (fun x : ↥d.Abar => t • x) := fun x1 x2 h =>
        Subtype.ext (htQ (congrArg Subtype.val h))
      intro y1 y2 hEq
      set σ1 : ↥d.Abar := ∑ i : Fin M, (y1.1 i).1
      set σ2 : ↥d.Abar := ∑ i : Fin M, (y2.1 i).1
      have hk : ∀ k : Fin M, σ1 - (y1.1 k).1 = σ2 - (y2.1 k).1 := fun k =>
        congrArg (fun f : (∀ j : Fin M, ↥(K j)) => (f k).1) hEq
      have hsum_eq : ∑ k : Fin M, (σ1 - (y1.1 k).1) = ∑ k : Fin M, (σ2 - (y2.1 k).1) :=
        Finset.sum_congr rfl fun k _ => hk k
      have hlhs : ∑ k : Fin M, (σ1 - (y1.1 k).1) = t • σ1 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        change (t + 1) • σ1 - σ1 = t • σ1
        rw [add_nsmul, one_nsmul, add_sub_cancel_right]
      have hrhs : ∑ k : Fin M, (σ2 - (y2.1 k).1) = t • σ2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        change (t + 1) • σ2 - σ2 = t • σ2
        rw [add_nsmul, one_nsmul, add_sub_cancel_right]
      rw [hlhs, hrhs] at hsum_eq
      have hσ : σ1 = σ2 := htBar hsum_eq
      apply Subtype.ext
      funext k
      apply Subtype.ext
      have hkk := hk k
      rw [hσ] at hkk
      exact neg_inj.mp (add_left_cancel (by
        calc σ2 + -(y1.1 k).1 = σ2 - (y1.1 k).1 := (sub_eq_add_neg _ _).symm
          _ = σ2 - (y2.1 k).1 := hkk
          _ = σ2 + -(y2.1 k).1 := sub_eq_add_neg _ _))
    have hle := Nat.card_le_card_of_injective κ hκ_inj
    have hprod : Nat.card (∀ k : Fin M, ↥(K k)) = ∏ k : Fin M, Nat.card ↥(K k) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      refine Finset.prod_congr rfl fun k _ => (Nat.card_eq_fintype_card).symm
    exact hprod ▸ hle
  -- Step 5: Combine cardinalities and take logarithms.
  have hΦ_range_card : Nat.card ↥Φ.range ≤ Nat.card ↥(Ball.map q) := by
    have eR : ↥Φ.range ≃ ↥(Φ.range.map d.Abar.subtype) :=
      { toFun := fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩
        invFun := fun w =>
          let hw : w.1 ∈ d.Abar := by rcases w.2 with ⟨x, _, hxe⟩; rw [← hxe]; exact x.2
          ⟨⟨w.1, hw⟩, by
            rcases w.2 with ⟨x, hx, hxe⟩
            have hEq : (⟨w.1, hw⟩ : ↥d.Abar) = x := Subtype.ext hxe.symm
            rwa [hEq]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eR]
    exact Nat.card_le_card_of_injective (Set.inclusion hΦ_range) (Set.inclusion_injective hΦ_range)
  have hYpow_le : (Nat.card ↥(C1.map q)) ^ M ≤
      Nat.card ↥(Ball.map q) * ∏ k : Fin M, Nat.card ↥(K k) := by
    have hcardΦ := nat_card_eq_range_mul_ker Φ
    have hdom : Nat.card (Fin M → ↥Y) = (Nat.card ↥(C1.map q)) ^ M := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, hY_card]
    rw [hdom] at hcardΦ
    rw [hcardΦ]
    exact Nat.mul_le_mul hΦ_range_card hker_card
  have hlog_step5 : (M : ℝ) * subgroupRank (C1.map q) ≤
      subgroupRank (Ball.map q) + ∑ k : Fin M, subgroupRank (K k) := by
    have hcast : ((Nat.card ↥(C1.map q) : ℝ) ^ M) ≤
        (Nat.card ↥(Ball.map q) : ℝ) * ∏ k : Fin M, (Nat.card ↥(K k) : ℝ) := by
      exact_mod_cast hYpow_le
    have hposL : (0 : ℝ) < (Nat.card ↥(C1.map q) : ℝ) ^ M := pow_pos (nat_card_subgroup_cast_pos _) M
    have hlog := Real.log_le_log hposL hcast
    have hprod_ne : (∏ k : Fin M, (Nat.card ↥(K k) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => ne_of_gt (nat_card_subgroup_cast_pos (K k))
    rw [Real.log_pow,
        Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos (Ball.map q))) hprod_ne,
        Real.log_prod fun k _ => ne_of_gt (nat_card_subgroup_cast_pos (K k))] at hlog
    exact hlog
  have hC1_map : subgroupRank C1 ≤ subgroupRank (C1.map q) + subgroupRank d.O := by
    have h := subgroupRank_le_map_add_ker q C1
    have hker : q.ker = d.O := QuotientAddGroup.ker_mk' d.O
    rwa [hker] at h
  have hBall_map : subgroupRank (Ball.map q) ≤ subgroupRank Ball := subgroupRank_map_le q Ball
  have hK_sum : ∑ k : Fin M, subgroupRank (K k) ≤ ∑ k : Fin M, δ k :=
    Finset.sum_le_sum fun k _ => hK_rank k
  have hO_rank : subgroupRank d.O ≤ (M : ℝ) * α := d.hO_rank
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have htight : (M : ℝ) * subgroupRank C ≤
      subgroupRank Ball + (M : ℝ) * (∑ i : Fin M, (ε i + ζ i)) +
        ((M : ℝ) ^ 2) * α + ∑ i : Fin M, δ i := by
    have h1 : (M : ℝ) * (subgroupRank C - subgroupRank C1) ≤
        (M : ℝ) * (∑ i : Fin M, (ε i + ζ i)) := mul_le_mul_of_nonneg_left hC1_rank hM_nn
    have h2 : (M : ℝ) * subgroupRank C1 ≤
        (M : ℝ) * subgroupRank (C1.map q) + (M : ℝ) * subgroupRank d.O := by
      have := mul_le_mul_of_nonneg_left hC1_map hM_nn; linarith
    have h3 : (M : ℝ) * subgroupRank d.O ≤ ((M : ℝ) ^ 2) * α := by
      have := mul_le_mul_of_nonneg_left hO_rank hM_nn
      nlinarith
    linarith
  refine ⟨htight, ?_⟩
  have hγ_nn : 0 ≤ γ := by
    have := subgroupRank_mono (le_sup_right : Aall ≤ C ⊔ Aall)
    change 0 ≤ subgroupRank (C ⊔ Aall) - subgroupRank Aall
    linarith
  have hδ_sum_nn : 0 ≤ ∑ i : Fin M, δ i :=
    Finset.sum_nonneg fun i _ => subgroupRank_nonneg (C ⊓ Ane i)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_pos t
  have hδ_mul : ∑ i : Fin M, δ i ≤ (M : ℝ) * ∑ i : Fin M, δ i := by nlinarith
  have hsum_split : ∑ i : Fin M, (δ i + ε i + ζ i) =
      (∑ i : Fin M, δ i) + ∑ i : Fin M, (ε i + ζ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_split]
  nlinarith

/-- **M1 Supplementary Lemma 6.6 (`LA_{t,a}`, exponent `t^a`)**:
For `t ≥ 2` (`M = t + 1`), `a ≥ 1`, and any finite abelian group `V` with `(t^a) • V = 0`,
`h(B_1⋯B_M) ≤ (M - 1/a) h(C) + M α + M γ + ∑_i (ζ_i + η_i)`. -/
theorem lemma6_6_LA_exp {t a : ℕ} (ha : 1 ≤ a) (hExp : ∀ v : V, (t ^ a) • v = 0)
    (A B : Fin (t + 1) → AddSubgroup V) (C : AddSubgroup V) :
    let M := t + 1
    let Aall := Finset.univ.sup A
    let Ball := Finset.univ.sup B
    let Ane : Fin M → AddSubgroup V := fun i => (Finset.univ.erase i).sup A
    let α := (∑ i : Fin M, subgroupRank (A i)) - subgroupRank Aall
    let γ := subgroupRank (C ⊔ Aall) - subgroupRank Aall
    let ζ : Fin M → ℝ := fun i => subgroupRank (B i ⊔ Ane i) - subgroupRank (Ane i)
    let η : Fin M → ℝ := fun i => subgroupRank (B i ⊔ A i ⊔ C) - subgroupRank (A i ⊔ C)
    subgroupRank Ball ≤
      ((M : ℝ) - 1 / (a : ℝ)) * subgroupRank C + (M : ℝ) * α + (M : ℝ) * γ +
        ∑ i : Fin M, (ζ i + η i) := by
  classical
  intro M Aall Ball Ane α γ ζ η
  let d := mkStep0Data t A
  let q := QuotientAddGroup.mk' d.O
  let CA : AddSubgroup V := C ⊓ Aall
  let B'' : Fin M → AddSubgroup V := fun i => B i ⊓ Ane i ⊓ (A i ⊔ CA)
  -- Step 1: `rank (B i) - rank (B'' i) ≤ ζ i + η i + γ`.
  have hstep1 : ∀ i : Fin M, subgroupRank (B i) - subgroupRank (B'' i) ≤ ζ i + η i + γ := by
    intro i
    have hF1 := subgroupRank_F1_two (B i) (Ane i) (A i ⊔ CA)
    have hF2 := subgroupRank_F2 (B i) (sup_le_sup_left (inf_le_left : CA ≤ C) (A i))
    have hF3_ζ := subgroupRank_modular (B i) (Ane i)
    have hF3_η := subgroupRank_modular (B i) (A i ⊔ C)
    have hF3_γ := subgroupRank_modular C Aall
    have hsup_sub := subgroupRank_sup_sub_le (inf_le_left : CA ≤ C) (A i)
    rw [sup_comm C (A i), sup_comm CA (A i)] at hsup_sub
    have hassoc : B i ⊔ (A i ⊔ C) = B i ⊔ A i ⊔ C := (sup_assoc _ _ _).symm
    rw [hassoc] at hF3_η
    change subgroupRank (B i) - subgroupRank (B i ⊓ Ane i ⊓ (A i ⊔ CA)) ≤
      (subgroupRank (B i ⊔ Ane i) - subgroupRank (Ane i)) +
      (subgroupRank (B i ⊔ A i ⊔ C) - subgroupRank (A i ⊔ C)) +
      (subgroupRank (C ⊔ Aall) - subgroupRank Aall)
    linarith
  -- Step 2: `Y = CA.map q ≤ Abar`, `Φ : (Fin M → ↥Y) →+ ↥Abar`.
  let Y : AddSubgroup ↥d.Abar :=
    { carrier := {y | y.1 ∈ CA.map q}
      zero_mem' := (CA.map q).zero_mem
      add_mem' := fun hx hy => (CA.map q).add_mem hx hy
      neg_mem' := fun hx => (CA.map q).neg_mem hx }
  have hY_card : Nat.card ↥Y = Nat.card ↥(CA.map q) := by
    have e : ↥Y ≃ ↥(CA.map q) :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun z => ⟨⟨z.1, by rw [d.hAbar]; exact AddSubgroup.map_mono inf_le_right z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  let Φ : (Fin M → ↥Y) →+ ↥d.Abar :=
    { toFun := fun y => ∑ i : Fin M, ((y i).1 - d.π i (y i).1)
      map_zero' := by simp
      map_add' := fun y1 y2 => by
        simp only [Pi.add_apply, AddSubgroup.coe_add, map_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by abel }
  have hBi_in : ∀ (i : Fin M) (b : V), b ∈ B'' i →
      ∃ y : ↥Y, (y.1 - d.π i y.1).1 = q b := by
    intro i b hb
    rcases AddSubgroup.mem_sup.mp hb.2 with ⟨ai, hai, x, hxCA, hax⟩
    have hxA : q x ∈ d.Abar := by rw [d.hAbar]; exact ⟨x, hxCA.2, rfl⟩
    let y : ↥Y := ⟨⟨q x, hxA⟩, ⟨x, hxCA, rfl⟩⟩
    refine ⟨y, ?_⟩
    have hqa : q (-ai) ∈ d.Abar := by
      rw [d.hAbar]; exact ⟨-ai, (Finset.le_sup (Finset.mem_univ i) : A i ≤ Aall) ((A i).neg_mem hai), rfl⟩
    have hqb : q b ∈ d.Abar := by
      rw [d.hAbar]; exact ⟨b, (Finset.sup_mono (Finset.subset_univ _) : Ane i ≤ Aall) hb.1.2, rfl⟩
    have hxa : (-ai) + b = x := by rw [← hax]; abel
    have hy_eq : y.1 = ⟨q (-ai), hqa⟩ + ⟨q b, hqb⟩ := by
      apply Subtype.ext; change q x = q (-ai) + q b; rw [← hxa, map_add]
    have hπy : d.π i y.1 = ⟨q (-ai), hqa⟩ := by
      rw [hy_eq, map_add, d.hπ_Ai i (-ai) ((A i).neg_mem hai) hqa, d.hπ_Ane i b hb.1.2 hqb, add_zero]
    rw [hπy, hy_eq]
    change q (-ai) + q b - q (-ai) = q b; abel
  have hBsum_le_A : Finset.univ.sup B'' ≤ Aall := by
    refine Finset.sup_le fun i _ => ?_
    exact le_trans (inf_le_left.trans inf_le_right) (Finset.sup_mono (Finset.subset_univ _))
  have hBsum_in_range : ∀ z : ↥((Finset.univ.sup B'').map q),
      (⟨z.1, by rw [d.hAbar]; exact AddSubgroup.map_mono hBsum_le_A z.2⟩ : ↥d.Abar) ∈ Φ.range := by
    rintro ⟨z, ⟨b, hb, rfl⟩⟩
    have hexB : ∀ (S : Finset (Fin M)) (x : V), x ∈ S.sup B'' →
        ∃ f : Fin M → V, (∀ i, f i ∈ B'' i) ∧ (∀ i ∉ S, f i = 0) ∧ ∑ i ∈ S, f i = x := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro x hx; rw [Finset.sup_empty, AddSubgroup.mem_bot] at hx; subst hx
        exact ⟨fun _ => 0, fun i => (B'' i).zero_mem, fun _ _ => rfl, by simp⟩
      | @insert k s hk ih =>
        intro x hx
        rw [Finset.sup_insert] at hx
        rcases AddSubgroup.mem_sup.mp hx with ⟨bk, hbk, w, hw, rfl⟩
        rcases ih w hw with ⟨f, hf, hf0, rfl⟩
        refine ⟨fun i => if i = k then bk else f i,
          fun i => by dsimp only; split_ifs with hi; subst hi; exact hbk; exact hf i,
          fun i hi => by
            have hne : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k s)
            have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
            simp [hne, hf0 i his], ?_⟩
        rw [Finset.sum_insert hk]; simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ k := fun h => hk (h ▸ hi)
        simp [hne]
    rcases hexB Finset.univ b hb with ⟨f, hf, _, hsum_f⟩
    let y : Fin M → ↥Y := fun i => Classical.choose (hBi_in i (f i) (hf i))
    have hy_spec : ∀ i, ((y i).1 - d.π i (y i).1).1 = q (f i) :=
      fun i => Classical.choose_spec (hBi_in i (f i) (hf i))
    refine ⟨y, ?_⟩
    apply Subtype.ext
    change d.Abar.subtype (∑ i : Fin M, ((y i).1 - d.π i (y i).1)) = q b
    rw [map_sum]
    simp_rw [show ∀ i : Fin M, d.Abar.subtype ((y i).1 - d.π i (y i).1) = q (f i) from hy_spec]
    rw [← map_sum, hsum_f]
  have hBsum_le_range : Nat.card ↥((Finset.univ.sup B'').map q) ≤ Nat.card ↥Φ.range :=
    Nat.card_le_card_of_injective
      (fun z => ⟨⟨z.1, by rw [d.hAbar]; exact AddSubgroup.map_mono hBsum_le_A z.2⟩, hBsum_in_range z⟩)
      fun z1 z2 h => Subtype.ext (congrArg (fun x => x.1.1) h)
  -- Step 3: Diagonal `t`-torsion embeds in `Φ.ker`, and `|Y| ≤ |Y[t]|^a`.
  have hExpY : ∀ y : ↥Y, (t ^ a) • y = 0 := by
    intro y
    apply Subtype.ext; apply Subtype.ext
    rcases QuotientAddGroup.mk'_surjective d.O y.1.1 with ⟨v, hv⟩
    change (t ^ a) • y.1.1 = 0
    rw [← hv, ← map_nsmul, hExp v, map_zero]
  have htors_le_ker : Nat.card {y : ↥Y // t • y = 0} ≤ Nat.card ↥Φ.ker := by
    refine Nat.card_le_card_of_injective
      (fun y => ⟨fun _ => y.1, by
        change ∑ i : Fin M, (y.1.1 - d.π i y.1.1) = 0
        rw [d.hπ_twist y.1.1]
        exact congrArg Subtype.val y.2⟩) ?_
    intro y1 y2 h
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val h) ⟨0, Nat.succ_pos t⟩
  have hY_le_kera : Nat.card ↥Y ≤ (Nat.card ↥Φ.ker) ^ a :=
    (card_torsion_pow_ge ha hExpY).trans (Nat.pow_le_pow_left htors_le_ker a)
  have hpow_bound : (Nat.card ↥((Finset.univ.sup B'').map q)) ^ a * Nat.card ↥(CA.map q) ≤
      (Nat.card ↥(CA.map q)) ^ (M * a) := by
    have hcardΦ := nat_card_eq_range_mul_ker Φ
    have hdom : Nat.card (Fin M → ↥Y) = (Nat.card ↥Y) ^ M := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    rw [hdom] at hcardΦ
    calc (Nat.card ↥((Finset.univ.sup B'').map q)) ^ a * Nat.card ↥(CA.map q)
        = (Nat.card ↥((Finset.univ.sup B'').map q)) ^ a * Nat.card ↥Y := by rw [hY_card]
      _ ≤ (Nat.card ↥Φ.range) ^ a * (Nat.card ↥Φ.ker) ^ a :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hBsum_le_range a) hY_le_kera
      _ = (Nat.card ↥Φ.range * Nat.card ↥Φ.ker) ^ a := (Nat.mul_pow _ _ _).symm
      _ = ((Nat.card ↥Y) ^ M) ^ a := by rw [hcardΦ]
      _ = (Nat.card ↥(CA.map q)) ^ (M * a) := by rw [← pow_mul, hY_card]
  have hBsum_map_rank :
      subgroupRank ((Finset.univ.sup B'').map q) ≤ ((M : ℝ) - 1 / (a : ℝ)) * subgroupRank C := by
    have hcast : ((Nat.card ↥((Finset.univ.sup B'').map q) : ℝ) ^ a) * (Nat.card ↥(CA.map q) : ℝ) ≤
        (Nat.card ↥(CA.map q) : ℝ) ^ (M * a) := by
      exact_mod_cast hpow_bound
    have hposL : (0 : ℝ) <
        ((Nat.card ↥((Finset.univ.sup B'').map q) : ℝ) ^ a) * (Nat.card ↥(CA.map q) : ℝ) :=
      mul_pos (pow_pos (nat_card_subgroup_cast_pos _) a) (nat_card_subgroup_cast_pos _)
    have hlog := Real.log_le_log hposL hcast
    rw [Real.log_mul (ne_of_gt (pow_pos (nat_card_subgroup_cast_pos _) a))
          (ne_of_gt (nat_card_subgroup_cast_pos _)),
        Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hdiv : subgroupRank ((Finset.univ.sup B'').map q) ≤
        ((M : ℝ) - 1 / (a : ℝ)) * subgroupRank (CA.map q) := by
      have h1 : (a : ℝ) * subgroupRank ((Finset.univ.sup B'').map q) ≤
          (a : ℝ) * (((M : ℝ) - 1 / (a : ℝ)) * subgroupRank (CA.map q)) := by
        have hEq : (a : ℝ) * (((M : ℝ) - 1 / (a : ℝ)) * subgroupRank (CA.map q)) =
            ((M : ℝ) * (a : ℝ) - 1) * subgroupRank (CA.map q) := by
          field_simp [ha_pos.ne']
        rw [hEq]
        unfold subgroupRank
        linarith
      exact le_of_mul_le_mul_left h1 ha_pos
    have hCA_le : subgroupRank (CA.map q) ≤ subgroupRank C :=
      (subgroupRank_map_le q CA).trans (subgroupRank_mono inf_le_left)
    have hcoeff_nn : (0 : ℝ) ≤ (M : ℝ) - 1 / (a : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_pos t
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hinv : 1 / (a : ℝ) ≤ 1 := (div_le_one ha_pos).mpr ha1
      linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_left hCA_le hcoeff_nn)
  -- Step 4: Lift back to `Ball = Finset.univ.sup B`.
  have hB_lift : subgroupRank Ball - subgroupRank (Finset.univ.sup B'') ≤
      ∑ i : Fin M, (subgroupRank (B i) - subgroupRank (B'' i)) :=
    subgroupRank_sup_sub_finset_le Finset.univ B B'' fun i _ => inf_le_left.trans inf_le_left
  have hBsum_O : subgroupRank (Finset.univ.sup B'') ≤
      subgroupRank ((Finset.univ.sup B'').map q) + subgroupRank d.O := by
    have h := subgroupRank_le_map_add_ker q (Finset.univ.sup B'')
    have hker : q.ker = d.O := QuotientAddGroup.ker_mk' d.O
    rwa [hker] at h
  have hstep1_sum : ∑ i : Fin M, (subgroupRank (B i) - subgroupRank (B'' i)) ≤
      (M : ℝ) * γ + ∑ i : Fin M, (ζ i + η i) := by
    calc ∑ i : Fin M, (subgroupRank (B i) - subgroupRank (B'' i))
        ≤ ∑ i : Fin M, (ζ i + η i + γ) := Finset.sum_le_sum fun i _ => hstep1 i
      _ = (∑ i : Fin M, (ζ i + η i)) + ∑ _i : Fin M, γ := Finset.sum_add_distrib
      _ = (M : ℝ) * γ + ∑ i : Fin M, (ζ i + η i) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hO_rank : subgroupRank d.O ≤ (M : ℝ) * α := d.hO_rank
  linarith

/-- **M1 Lemma 1 (`LA_t`, general `t ≥ 2`, `M = t + 1`)**: `a = 1` case of `lemma6_6_LA_exp`. -/
theorem lemma1_LA_general {t : ℕ} (hExp : ∀ v : V, t • v = 0)
    (A B : Fin (t + 1) → AddSubgroup V) (C : AddSubgroup V) :
    let M := t + 1
    let Aall := Finset.univ.sup A
    let Ball := Finset.univ.sup B
    let Ane : Fin M → AddSubgroup V := fun i => (Finset.univ.erase i).sup A
    let α := (∑ i : Fin M, subgroupRank (A i)) - subgroupRank Aall
    let γ := subgroupRank (C ⊔ Aall) - subgroupRank Aall
    let ζ : Fin M → ℝ := fun i => subgroupRank (B i ⊔ Ane i) - subgroupRank (Ane i)
    let η : Fin M → ℝ := fun i => subgroupRank (B i ⊔ A i ⊔ C) - subgroupRank (A i ⊔ C)
    subgroupRank Ball ≤
      (t : ℝ) * subgroupRank C + (M : ℝ) * α + (M : ℝ) * γ + ∑ i : Fin M, (ζ i + η i) := by
  have h := lemma6_6_LA_exp (t := t) (a := 1) (le_refl 1) (fun v => by simpa using hExp v) A B C
  dsimp only at h ⊢
  have hcoef : ((t + 1 : ℕ) : ℝ) - 1 / ((1 : ℕ) : ℝ) = (t : ℝ) := by push_cast; ring
  rw [hcoef] at h
  exact h

/-! ## Derived-`C` Inequalities `LB_t^*` and `LA_t^*` (M1 Supplementary Lemma C.2) -/

/-- Recursive lower bound `\hat{h}(C)` on `h(P_1 ∩ ⋯ ∩ P_M)` from M1 Lemma C.2 (`lem:JIstar`). -/
noncomputable def hcapDerived {t : ℕ} (ht : 2 ≤ t) (P : Fin (t + 1) → AddSubgroup V) : ℝ :=
  let i0 : Fin (t + 1) := ⟨0, by omega⟩
  let i1 : Fin (t + 1) := ⟨1, by omega⟩
  subgroupRank (P i0) + subgroupRank (P i1) - subgroupRank (P i0 ⊔ P i1) +
    ∑ k ∈ (Finset.univ.erase i0).erase i1,
      (subgroupRank (P k) - subgroupRank (P i0 ⊔ P k) - subgroupRank (P i1 ⊔ P k) +
        subgroupRank (P i0 ⊔ P i1 ⊔ P k))

private theorem subgroupRank_inf_ge_hcap {t : ℕ} (ht : 2 ≤ t) (P : Fin (t + 1) → AddSubgroup V) :
    hcapDerived ht P ≤ subgroupRank (Finset.univ.inf P) := by
  classical
  let i0 : Fin (t + 1) := ⟨0, by omega⟩
  let i1 : Fin (t + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have hstep : ∀ S : Finset (Fin (t + 1)), i0 ∉ S → i1 ∉ S →
      subgroupRank (P i0) + subgroupRank (P i1) - subgroupRank (P i0 ⊔ P i1) +
        ∑ k ∈ S, (subgroupRank (P k) - subgroupRank (P i0 ⊔ P k) - subgroupRank (P i1 ⊔ P k) +
          subgroupRank (P i0 ⊔ P i1 ⊔ P k)) ≤
      subgroupRank (P i0 ⊓ P i1 ⊓ S.inf P) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [Finset.sum_empty, add_zero, Finset.inf_empty, inf_top_eq]
      linarith [subgroupRank_modular (P i0) (P i1)]
    | @insert k s hks ih =>
      intro h0 h1
      have h0s : i0 ∉ s := fun h => h0 (Finset.mem_insert_of_mem h)
      have h1s : i1 ∉ s := fun h => h1 (Finset.mem_insert_of_mem h)
      have hih := ih h0s h1s
      let Cprev : AddSubgroup V := P i0 ⊓ P i1 ⊓ s.inf P
      have hCprev_le : Cprev ⊔ P k ≤ (P i0 ⊔ P k) ⊓ (P i1 ⊔ P k) :=
        le_inf (sup_le_sup_right (inf_le_left.trans inf_le_left) (P k))
               (sup_le_sup_right (inf_le_left.trans inf_le_right) (P k))
      have hmod1 := subgroupRank_modular Cprev (P k)
      have hmod2 := subgroupRank_modular (P i0 ⊔ P k) (P i1 ⊔ P k)
      have hsup2 : (P i0 ⊔ P k) ⊔ (P i1 ⊔ P k) = P i0 ⊔ P i1 ⊔ P k := by ac_rfl
      rw [hsup2] at hmod2
      have hmono := subgroupRank_mono hCprev_le
      have hinf_eq : P i0 ⊓ P i1 ⊓ (insert k s).inf P = Cprev ⊓ P k := by
        rw [Finset.inf_insert]; dsimp only [Cprev]; ac_rfl
      rw [Finset.sum_insert hks, hinf_eq]
      linarith
  have hS := hstep ((Finset.univ.erase i0).erase i1)
    (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
    (fun h => (Finset.mem_erase.mp h).1 rfl)
  have hall : insert i0 (insert i1 ((Finset.univ.erase i0).erase i1)) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    by_cases hx0 : x = i0
    · exact Or.inl hx0
    · by_cases hx1 : x = i1
      · exact Or.inr (Or.inl hx1)
      · exact Or.inr (Or.inr ⟨hx1, hx0⟩)
  have hinf_univ : P i0 ⊓ P i1 ⊓ ((Finset.univ.erase i0).erase i1).inf P = Finset.univ.inf P := by
    conv_rhs => rw [← hall, Finset.inf_insert, Finset.inf_insert]
    ac_rfl
  rw [hinf_univ] at hS
  exact hS

/-- **M1 Supplementary Lemma C.2 (`LB_t^*`, derived `C`)**:
Eliminates `C = ⋂_m (A_m + B_m)` from `LB_t` in `2M` subgroup variables. -/
theorem lemmaC2_LB_star {t : ℕ} (ht : 2 ≤ t)
    (hinj : Function.Injective (fun v : V => t • v))
    (A B : Fin (t + 1) → AddSubgroup V) (j : Fin (t + 1) → Fin (t + 1)) :
    let M := t + 1
    let P : Fin M → AddSubgroup V := fun m => A m ⊔ B m
    let Aall := Finset.univ.sup A
    let Ball := Finset.univ.sup B
    let Ane : Fin M → AddSubgroup V := fun i => (Finset.univ.erase i).sup A
    let α := (∑ i : Fin M, subgroupRank (A i)) - subgroupRank Aall
    let γs := subgroupRank (Aall ⊔ Ball) - subgroupRank Aall
    let ζ : Fin M → ℝ := fun i => subgroupRank (B i ⊔ Ane i) - subgroupRank (Ane i)
    let δs : Fin M → ℝ := fun i =>
      (subgroupRank (P (j i)) + subgroupRank (B i) - subgroupRank (P (j i) ⊔ B i)) +
      ((subgroupRank (P i) - subgroupRank (B i)) - (subgroupRank (Aall ⊔ B i) - subgroupRank (Ane i ⊔ B i)))
    (M : ℝ) * hcapDerived ht P ≤
      subgroupRank Ball + (M : ℝ) * (γs + (M : ℝ) * α + ∑ i : Fin M, (δs i + ζ i)) := by
  classical
  intro M P Aall Ball Ane α γs ζ δs
  let C : AddSubgroup V := Finset.univ.inf P
  have hLB := (lemma1_LB_general hinj A B C).2
  dsimp only at hLB
  have hC_ge : hcapDerived ht P ≤ subgroupRank C := subgroupRank_inf_ge_hcap ht P
  have hγ_le : subgroupRank (C ⊔ Aall) - subgroupRank Aall ≤ γs := by
    have hCle : C ≤ Aall ⊔ Ball := by
      have h0 : C ≤ P ⟨0, Nat.succ_pos t⟩ := Finset.inf_le (Finset.mem_univ _)
      exact h0.trans (sup_le_sup (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _)))
    have hsup : C ⊔ Aall ≤ Aall ⊔ Ball := sup_le hCle le_sup_left
    have hmono := subgroupRank_mono hsup
    change subgroupRank (C ⊔ Aall) - subgroupRank Aall ≤ subgroupRank (Aall ⊔ Ball) - subgroupRank Aall
    linarith
  have hε0 : ∀ i : Fin M, subgroupRank (C ⊔ A i ⊔ B i) - subgroupRank (A i ⊔ B i) = 0 := by
    intro i
    have hCle : C ≤ A i ⊔ B i := Finset.inf_le (Finset.mem_univ i)
    have hEq : C ⊔ A i ⊔ B i = A i ⊔ B i := by rw [sup_assoc, sup_eq_right.mpr hCle]
    rw [hEq, sub_self]
  have hδ_le : ∀ i : Fin M, subgroupRank (C ⊓ Ane i) ≤ δs i := by
    intro i
    let Ei : AddSubgroup V := P i ⊓ Ane i
    let Ei' : AddSubgroup V := B i ⊓ Ane i
    have hE_le : Ei' ≤ Ei := inf_le_inf_right (Ane i) le_sup_right
    have hEi_sup : P i ⊔ Ane i = Aall ⊔ B i := by
      have hA : A i ⊔ Ane i = Aall := by
        have hins : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
        unfold Ane Aall
        conv_rhs => rw [← hins, Finset.sup_insert]
      change (A i ⊔ B i) ⊔ Ane i = Aall ⊔ B i
      rw [← hA]; ac_rfl
    have hE_diff : subgroupRank Ei - subgroupRank Ei' =
        (subgroupRank (P i) - subgroupRank (B i)) -
          (subgroupRank (Aall ⊔ B i) - subgroupRank (Ane i ⊔ B i)) := by
      have h1 := subgroupRank_modular (P i) (Ane i)
      have h2 := subgroupRank_modular (B i) (Ane i)
      rw [hEi_sup] at h1
      rw [sup_comm (B i) (Ane i)] at h2
      linarith
    have hCle_P : C ⊓ Ane i ≤ P (j i) ⊓ Ei :=
      le_inf (inf_le_left.trans (Finset.inf_le (Finset.mem_univ (j i))))
             (le_inf (inf_le_left.trans (Finset.inf_le (Finset.mem_univ i))) inf_le_right)
    have hF2 := subgroupRank_F2 (P (j i)) hE_le
    have hsub1 := subgroupRank_mono hCle_P
    have hsub2 := subgroupRank_mono (inf_le_inf_left (P (j i)) (inf_le_left : Ei' ≤ B i))
    have hmod_PjB := subgroupRank_modular (P (j i)) (B i)
    change subgroupRank (C ⊓ Ane i) ≤
      (subgroupRank (P (j i)) + subgroupRank (B i) - subgroupRank (P (j i) ⊔ B i)) +
      ((subgroupRank (P i) - subgroupRank (B i)) - (subgroupRank (Aall ⊔ B i) - subgroupRank (Ane i ⊔ B i)))
    linarith
  have hsum_le : ∑ i : Fin M,
      (subgroupRank (C ⊓ Ane i) + (subgroupRank (C ⊔ A i ⊔ B i) - subgroupRank (A i ⊔ B i)) + ζ i) ≤
      ∑ i : Fin M, (δs i + ζ i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hε0 i, add_zero]
    linarith [hδ_le i]
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have h1 : (M : ℝ) * hcapDerived ht P ≤ (M : ℝ) * subgroupRank C :=
    mul_le_mul_of_nonneg_left hC_ge hM_nn
  have h2 : (M : ℝ) * (subgroupRank (C ⊔ Aall) - subgroupRank Aall + (M : ℝ) * α +
      ∑ i : Fin M, (subgroupRank (C ⊓ Ane i) +
        (subgroupRank (C ⊔ A i ⊔ B i) - subgroupRank (A i ⊔ B i)) + ζ i)) ≤
      (M : ℝ) * (γs + (M : ℝ) * α + ∑ i : Fin M, (δs i + ζ i)) :=
    mul_le_mul_of_nonneg_left (by linarith) hM_nn
  linarith

/-- **M1 Supplementary Lemma C.2 (`LA_t^*`, derived `C`)**:
Eliminates `C = ⋂_m (A_m + B_m)` from `LA_t` in `2M` subgroup variables. -/
theorem lemmaC2_LA_star {t : ℕ} (ht : 2 ≤ t)
    (hExp : ∀ v : V, t • v = 0)
    (A B : Fin (t + 1) → AddSubgroup V) (j : Fin (t + 1) → Fin (t + 1)) :
    let M := t + 1
    let P : Fin M → AddSubgroup V := fun m => A m ⊔ B m
    let Aall := Finset.univ.sup A
    let Ball := Finset.univ.sup B
    let Ane : Fin M → AddSubgroup V := fun i => (Finset.univ.erase i).sup A
    let α := (∑ i : Fin M, subgroupRank (A i)) - subgroupRank Aall
    let γs := subgroupRank (Aall ⊔ Ball) - subgroupRank Aall
    let ζ : Fin M → ℝ := fun i => subgroupRank (B i ⊔ Ane i) - subgroupRank (Ane i)
    let θ : Fin M → ℝ := fun i =>
      subgroupRank (A i) + subgroupRank (P (j i)) - subgroupRank (A i ⊔ P (j i))
    subgroupRank Ball ≤
      (∑ i : Fin M, (subgroupRank (P i) - subgroupRank (A i))) - hcapDerived ht P +
        (∑ i : Fin M, θ i) + (M : ℝ) * α + (M : ℝ) * γs + ∑ i : Fin M, ζ i := by
  classical
  intro M P Aall Ball Ane α γs ζ θ
  let C : AddSubgroup V := Finset.univ.inf P
  have hLA := lemma1_LA_general hExp A B C
  dsimp only at hLA
  have hC_ge : hcapDerived ht P ≤ subgroupRank C := subgroupRank_inf_ge_hcap ht P
  have hγ_le : subgroupRank (C ⊔ Aall) - subgroupRank Aall ≤ γs := by
    have hCle : C ≤ Aall ⊔ Ball := by
      have h0 : C ≤ P ⟨0, Nat.succ_pos t⟩ := Finset.inf_le (Finset.mem_univ _)
      exact h0.trans (sup_le_sup (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _)))
    have hmono := subgroupRank_mono (sup_le hCle le_sup_left)
    change subgroupRank (C ⊔ Aall) - subgroupRank Aall ≤ subgroupRank (Aall ⊔ Ball) - subgroupRank Aall
    linarith
  have hη_le : ∀ i : Fin M,
      subgroupRank (B i ⊔ A i ⊔ C) - subgroupRank (A i ⊔ C) ≤
        subgroupRank (P i) - subgroupRank (A i) - subgroupRank C + θ i := by
    intro i
    have hCle : C ≤ P i := Finset.inf_le (Finset.mem_univ i)
    have hsup : B i ⊔ A i ⊔ C = P i := by
      have h1 : B i ⊔ A i = P i := sup_comm (B i) (A i)
      rw [h1, sup_eq_left.mpr hCle]
    rw [hsup]
    have hmodAC := subgroupRank_modular (A i) C
    have hmodAP := subgroupRank_modular (A i) (P (j i))
    have hinf_le := subgroupRank_mono (inf_le_inf_left (A i) (Finset.inf_le (Finset.mem_univ (j i)) : C ≤ P (j i)))
    change subgroupRank (P i) - subgroupRank (A i ⊔ C) ≤
      subgroupRank (P i) - subgroupRank (A i) - subgroupRank C +
        (subgroupRank (A i) + subgroupRank (P (j i)) - subgroupRank (A i ⊔ P (j i)))
    linarith
  have hsum_le : ∑ i : Fin M, (ζ i + (subgroupRank (B i ⊔ A i ⊔ C) - subgroupRank (A i ⊔ C))) ≤
      (∑ i : Fin M, ζ i) + (∑ i : Fin M, (subgroupRank (P i) - subgroupRank (A i))) -
        (M : ℝ) * subgroupRank C + ∑ i : Fin M, θ i := by
    calc ∑ i : Fin M, (ζ i + (subgroupRank (B i ⊔ A i ⊔ C) - subgroupRank (A i ⊔ C)))
        ≤ ∑ i : Fin M, (ζ i + (subgroupRank (P i) - subgroupRank (A i) - subgroupRank C + θ i)) :=
          Finset.sum_le_sum fun i _ => by linarith [hη_le i]
      _ = (∑ i : Fin M, ζ i) + (∑ i : Fin M, (subgroupRank (P i) - subgroupRank (A i))) -
            (∑ _i : Fin M, subgroupRank C) + ∑ i : Fin M, θ i := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hM_eq : (M : ℝ) = (t : ℝ) + 1 := by exact_mod_cast rfl
  have hγ_mul : (M : ℝ) * (subgroupRank (C ⊔ Aall) - subgroupRank Aall) ≤ (M : ℝ) * γs :=
    mul_le_mul_of_nonneg_left hγ_le hM_nn
  rw [hM_eq] at hsum_le
  linarith

end GeneralLemma1Proof

/-! ## Exact Evaluation on the `J - I` Configuration over `ZMod N` -/

section JIConfigEval

/-- The `J - I` subgroup configuration `A_i = ⟨e_i⟩`, `B_i = ⟨c - e_i⟩`, `C = ⟨c⟩` in `Fin (t + 1) → ZMod N`. -/
def jiA (t N : ℕ) (i : Fin (t + 1)) : AddSubgroup (Fin (t + 1) → ZMod N) where
  carrier := {x | ∀ k, k ≠ i → x k = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  neg_mem' hx k hk := by simp [hx k hk]

def jiB (t N : ℕ) (i : Fin (t + 1)) : AddSubgroup (Fin (t + 1) → ZMod N) where
  carrier := {x | ∃ c : ZMod N, x i = 0 ∧ ∀ k, k ≠ i → x k = c}
  zero_mem' := ⟨0, rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨cx, hx0, hxk⟩ ⟨cy, hy0, hyk⟩
    exact ⟨cx + cy, by simp [hx0, hy0], fun k hk => by simp [hxk k hk, hyk k hk]⟩
  neg_mem' := by
    rintro x ⟨cx, hx0, hxk⟩
    exact ⟨-cx, by simp [hx0], fun k hk => by simp [hxk k hk]⟩

def jiC (t N : ℕ) : AddSubgroup (Fin (t + 1) → ZMod N) where
  carrier := {x | ∃ c : ZMod N, ∀ k, x k = c}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := by rintro x y ⟨cx, hx⟩ ⟨cy, hy⟩; exact ⟨cx + cy, fun k => by simp [hx k, hy k]⟩
  neg_mem' := by rintro x ⟨cx, hx⟩; exact ⟨-cx, fun k => by simp [hx k]⟩

private theorem card_zmod_nsmul_ker (t N : ℕ) [NeZero N] :
    Nat.card {c : ZMod N // t • c = 0} = Nat.gcd t N := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let g := Nat.gcd t N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right t hNpos
  have hg_dvd_t : g ∣ t := Nat.gcd_dvd_left t N
  have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right t N
  let q := N / g
  have hNq : g * q = N := Nat.mul_div_cancel' hg_dvd_N
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hNpos hg_dvd_N) hg_pos
  have hcop : Nat.Coprime (t / g) q := by
    have ht' : t = g * (t / g) := (Nat.mul_div_cancel' hg_dvd_t).symm
    have hN' : N = g * q := hNq.symm
    have hgcd := Nat.gcd_mul_left g (t / g) q
    rw [← ht', ← hN'] at hgcd
    have h1 : g * 1 = g * Nat.gcd (t / g) q := by rw [mul_one]; exact hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1.symm
  have hiff : ∀ c : ZMod N, t • c = 0 ↔ q ∣ c.val := by
    intro c
    rw [nsmul_eq_mul]
    have hEq : ((t : ZMod N) * c = 0) ↔ N ∣ t * c.val := by
      have hcast : (t : ZMod N) * c = ((t * c.val : ℕ) : ZMod N) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.natCast_eq_zero_iff]
    rw [hEq]
    have ht' : t = g * (t / g) := (Nat.mul_div_cancel' hg_dvd_t).symm
    have hN' : N = g * q := hNq.symm
    constructor
    · intro hd
      have hd1 : g * q ∣ g * (t / g) * c.val := by
        have h1 : g * q ∣ t * c.val := hNq.symm ▸ hd
        rwa [ht'] at h1
      rw [mul_assoc] at hd1
      have hd' : q ∣ (t / g) * c.val := (mul_dvd_mul_iff_left hg_pos.ne').mp hd1
      exact hcop.symm.dvd_of_dvd_mul_left hd'
    · rintro ⟨k, hk⟩
      have h1 : g * q ∣ g * (t / g) * (q * k) := ⟨(t / g) * k, by ring⟩
      rw [← hk, ← ht', hNq] at h1
      exact h1
  let e : {c : ZMod N // t • c = 0} ≃ Fin g :=
    { toFun := fun c => ⟨c.1.val / q, by
        have hlt : c.1.val < g * q := hNq.symm ▸ c.1.val_lt
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      invFun := fun j => ⟨((j.1 * q : ℕ) : ZMod N), (hiff _).mpr (by
        have hlt : j.1 * q < N := by rw [← hNq]; exact Nat.mul_lt_mul_of_pos_right j.2 hq_pos
        rw [ZMod.val_natCast_of_lt hlt]
        exact dvd_mul_left q j.1)⟩
      left_inv := fun c => by
        apply Subtype.ext
        have hd : q ∣ c.1.val := (hiff c.1).mp c.2
        have hEq : c.1.val / q * q = c.1.val := Nat.div_mul_cancel hd
        change (((c.1.val / q * q : ℕ) : ZMod N)) = c.1
        rw [hEq, ZMod.natCast_zmod_val]
      right_inv := fun j => by
        apply Fin.ext
        have hlt : j.1 * q < N := by rw [← hNq]; exact Nat.mul_lt_mul_of_pos_right j.2 hq_pos
        change (((j.1 * q : ℕ) : ZMod N)).val / q = j.1
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hq_pos] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Exact evaluation of the `J - I` configuration over `ZMod N` (`t ≥ 2, M = t + 1, N ≥ 2`):
all error terms vanish, `|C| = N`, `|B_1 + ⋯ + B_M| = (N / gcd(t, N)) * N^t`, and there are no coloops. -/
theorem jiConfig_eval {t N : ℕ} [NeZero N] (ht : 2 ≤ t) :
    let M := t + 1
    let A := jiA t N
    let B := jiB t N
    let C := jiC t N
    let Aall := Finset.univ.sup A
    let Ball := Finset.univ.sup B
    let Ane : Fin M → AddSubgroup (Fin M → ZMod N) := fun i => (Finset.univ.erase i).sup A
    (∀ i : Fin M, Nat.card ↥(A i) = N) ∧
    (∀ i : Fin M, Nat.card ↥(B i) = N) ∧
    Nat.card ↥C = N ∧
    Aall = ⊤ ∧
    Nat.card ↥Ball = (N / Nat.gcd t N) * N ^ t ∧
    ((∑ i : Fin M, subgroupRank (A i)) - subgroupRank Aall = 0) ∧
    (subgroupRank (C ⊔ Aall) - subgroupRank Aall = 0) ∧
    (∀ i : Fin M, subgroupRank (C ⊓ Ane i) = 0) ∧
    (∀ i : Fin M, subgroupRank (C ⊔ A i ⊔ B i) - subgroupRank (A i ⊔ B i) = 0) ∧
    (∀ i : Fin M, subgroupRank (B i ⊔ Ane i) - subgroupRank (Ane i) = 0) ∧
    (∀ i : Fin M, subgroupRank (B i ⊔ A i ⊔ C) - subgroupRank (A i ⊔ C) = 0) ∧
    (∀ i : Fin M, A i ≤ Ane i ⊔ Ball) ∧
    (∀ i : Fin M, B i ≤ Aall) := by
  classical
  intro M A B C Aall Ball Ane
  have hcardA : ∀ i : Fin M, Nat.card ↥(A i) = N := by
    intro i
    let e : ↥(A i) ≃ ZMod N :=
      { toFun := fun x => x.1 i
        invFun := fun c => ⟨Pi.single i c, fun k hk => Pi.single_eq_of_ne hk _⟩
        left_inv := fun x => by
          apply Subtype.ext; funext k
          change (Pi.single i (x.1 i) : Fin M → ZMod N) k = x.1 k
          by_cases hk : k = i
          · subst hk; simp
          · rw [Pi.single_eq_of_ne hk, x.2 k hk]
        right_inv := fun c => by simp }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  have hcardB : ∀ i : Fin M, Nat.card ↥(B i) = N := by
    intro i
    let j0 : Fin M := if h : i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj0 : j0 ≠ i := by
      dsimp only [j0]
      split_ifs with h
      · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    let e : ↥(B i) ≃ ZMod N :=
      { toFun := fun x => x.1 j0
        invFun := fun c => ⟨fun k => if k = i then 0 else c, ⟨c, by simp, fun k hk => by simp [hk]⟩⟩
        left_inv := fun x => by
          apply Subtype.ext; funext k
          change (if k = i then (0 : ZMod N) else x.1 j0) = x.1 k
          rcases x.2 with ⟨c, hx0, hxk⟩
          have hcj : x.1 j0 = c := hxk j0 hj0
          rw [hcj]
          by_cases hk : k = i
          · subst hk; simp [hx0]
          · simp [hk, hxk k hk]
        right_inv := fun c => by simp [hj0] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  have hcardC : Nat.card ↥C = N := by
    let e : ↥C ≃ ZMod N :=
      { toFun := fun x => x.1 ⟨0, Nat.succ_pos t⟩
        invFun := fun c => ⟨fun _ => c, ⟨c, fun _ => rfl⟩⟩
        left_inv := fun x => by
          apply Subtype.ext; funext k
          rcases x.2 with ⟨c, hx⟩
          rw [hx ⟨0, Nat.succ_pos t⟩, hx k]
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  have hAall : Aall = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin M, Pi.single i (x i) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hx]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    exact (Finset.le_sup (Finset.mem_univ i) : A i ≤ Aall) (fun k hk => Pi.single_eq_of_ne hk _)
  have hAne_mem : ∀ (i : Fin M) (x : Fin M → ZMod N), x ∈ Ane i ↔ x i = 0 := by
    intro i x
    constructor
    · intro hx
      have hle : Ane i ≤ {y : Fin M → ZMod N | y i = 0} := by
        -- Use AddSubgroup version
        let Z : AddSubgroup (Fin M → ZMod N) :=
          { carrier := {y | y i = 0}
            zero_mem' := rfl
            add_mem' := fun {a b} ha hb => by change a i = 0 at ha; change b i = 0 at hb; change a i + b i = 0; simp [ha, hb]
            neg_mem' := fun {a} ha => by change a i = 0 at ha; change -a i = 0; simp [ha] }
        have hsup : Ane i ≤ Z := Finset.sup_le fun k hk => fun y hy =>
          hy i (Ne.symm (Finset.mem_erase.mp hk).1)
        exact hsup
      exact hle hx
    · intro hxi
      have hx : x = ∑ k ∈ Finset.univ.erase i, Pi.single k (x k) := by
        funext j
        rw [Finset.sum_apply]
        by_cases hji : j = i
        · subst hji; rw [hxi]
          exact (Finset.sum_eq_zero fun k hk =>
            Pi.single_eq_of_ne (Ne.symm (Finset.mem_erase.mp hk).1) _).symm
        · rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
          · intro hj; exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj
      rw [hx]
      refine AddSubgroup.sum_mem _ fun k hk => ?_
      exact (Finset.le_sup hk : A k ≤ Ane i) (fun j hj => Pi.single_eq_of_ne hj _)
  -- Compute `|Ball| = (N / gcd(t, N)) * N^t` via `sumHom : (Fin M → ZMod N) →+ ZMod N`.
  have hcardBall : Nat.card ↥Ball = (N / Nat.gcd t N) * N ^ t := by
    let sumHom : (Fin M → ZMod N) →+ ZMod N :=
      { toFun := fun x => ∑ k : Fin M, x k
        map_zero' := by simp
        map_add' := fun x y => by
          change ∑ k : Fin M, (x k + y k) = (∑ k : Fin M, x k) + ∑ k : Fin M, y k
          exact Finset.sum_add_distrib }
    have hker_le : sumHom.ker ≤ Ball := by
      intro x hx
      have hsum0 : ∑ i : Fin M, x i = 0 := hx
      have hx_eq : x = ∑ i : Fin M, (fun k => if k = i then (0 : ZMod N) else -x i) := by
        funext k
        rw [Finset.sum_apply]
        have h1 : (∑ i : Fin M, if k = i then (0 : ZMod N) else -x i) =
            (∑ i : Fin M, (-x i)) - (-x k) := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => if k = i then (0 : ZMod N) else -x i)
                (Finset.mem_univ k)]
          simp only [↓reduceIte, zero_add]
          have h2 : ∑ i ∈ Finset.univ.erase k, (if k = i then (0 : ZMod N) else -x i) =
              ∑ i ∈ Finset.univ.erase k, (-x i) :=
            Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1.symm]
          rw [h2, ← Finset.add_sum_erase Finset.univ (fun i => -x i) (Finset.mem_univ k)]
          abel
        rw [h1, Finset.sum_neg_distrib, hsum0]; abel
      rw [hx_eq]
      refine AddSubgroup.sum_mem _ fun i _ => ?_
      exact (Finset.le_sup (Finset.mem_univ i) : B i ≤ Ball) ⟨-x i, by simp, fun k hk => by simp [hk]⟩
    let multT : ZMod N →+ ZMod N :=
      { toFun := fun c => t • c
        map_zero' := smul_zero t
        map_add' := fun x y => smul_add t x y }
    let φ : ↥Ball →+ ZMod N := sumHom.comp Ball.subtype
    have hφ_range : φ.range = multT.range := by
      ext z
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        have hle : Ball ≤ multT.range.comap sumHom := by
          refine Finset.sup_le fun i _ => ?_
          rintro y ⟨c, hy0, hyk⟩
          refine ⟨c, ?_⟩
          change t • c = ∑ k : Fin M, y k
          rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i), hy0, zero_add]
          have hsum : ∑ k ∈ Finset.univ.erase i, y k = ∑ _k ∈ Finset.univ.erase i, c :=
            Finset.sum_congr rfl fun k hk => hyk k (Finset.mem_erase.mp hk).1
          rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
          rfl
        exact hle hx
      · rintro ⟨c, rfl⟩
        let i0 : Fin M := ⟨0, Nat.succ_pos t⟩
        let b : Fin M → ZMod N := fun k => if k = i0 then 0 else c
        have hb : b ∈ Ball := (Finset.le_sup (Finset.mem_univ i0) : B i0 ≤ Ball)
          ⟨c, by simp [b], fun k hk => by simp [b, hk]⟩
        refine ⟨⟨b, hb⟩, ?_⟩
        change ∑ k : Fin M, b k = t • c
        rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ i0)]
        have hb0 : b i0 = 0 := by simp [b]
        rw [hb0, zero_add]
        have hsum : ∑ k ∈ Finset.univ.erase i0, b k = ∑ _k ∈ Finset.univ.erase i0, c :=
          Finset.sum_congr rfl fun k hk => by simp [b, (Finset.mem_erase.mp hk).1]
        rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin]
        rfl
    have eKer : ↥φ.ker ≃ (Fin t → ZMod N) :=
      { toFun := fun x j => x.1.1 j.succ
        invFun := fun f =>
          let x : Fin M → ZMod N := Fin.cons (-∑ j : Fin t, f j) f
          have hx0 : sumHom x = 0 := by
            change ∑ k : Fin (t + 1), Fin.cons (-∑ j : Fin t, f j) f k = 0
            rw [Fin.sum_univ_succ]; simp
          ⟨⟨x, hker_le hx0⟩, hx0⟩
        left_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext; funext k
          refine Fin.cases ?_ (fun j => rfl) k
          have h0 : ∑ i : Fin (t + 1), x.1.1 i = 0 := x.2
          rw [Fin.sum_univ_succ] at h0
          change -∑ j : Fin t, x.1.1 j.succ = x.1.1 0
          exact (eq_neg_of_add_eq_zero_left h0).symm
        right_inv := fun f => by funext j; rfl }
    have hcard_ker : Nat.card ↥φ.ker = N ^ t := by
      rw [Nat.card_congr eKer, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hcard_mult : Nat.card ↥multT.range = N / Nat.gcd t N := by
      have hm := nat_card_eq_range_mul_ker multT
      have hkerM : Nat.card ↥multT.ker = Nat.gcd t N := by
        have e : ↥multT.ker ≃ {c : ZMod N // t • c = 0} :=
          { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun p => ⟨p.1, p.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr e, card_zmod_nsmul_ker]
      rw [Nat.card_eq_fintype_card, ZMod.card, hkerM] at hm
      have hg_pos : 0 < Nat.gcd t N := Nat.gcd_pos_of_pos_right t (Nat.pos_of_ne_zero (NeZero.ne N))
      exact Nat.eq_of_mul_eq_mul_right hg_pos (hm.symm.trans (Nat.div_mul_cancel (Nat.gcd_dvd_right t N)).symm)
    have hφ := nat_card_eq_range_mul_ker φ
    rw [hφ_range, hcard_mult, hcard_ker] at hφ
    exact hφ
  have hα0 : (∑ i : Fin M, subgroupRank (A i)) - subgroupRank Aall = 0 := by
    have htot : Nat.card ↥Aall = N ^ M := by
      rw [hAall, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
          Fintype.card_fun, ZMod.card, Fintype.card_fin]
    unfold subgroupRank
    simp_rw [hcardA, htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Real.log_pow]
    ring
  have hγ0 : subgroupRank (C ⊔ Aall) - subgroupRank Aall = 0 := by
    rw [hAall, sup_top_eq, sub_self]
  have hδ0 : ∀ i : Fin M, subgroupRank (C ⊓ Ane i) = 0 := by
    intro i
    have hbot : C ⊓ Ane i = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨c, hx⟩, hxi⟩
      have h0 : x i = 0 := (hAne_mem i x).mp hxi
      rw [hx i] at h0
      funext k; rw [hx k, h0]; rfl
    rw [hbot, subgroupRank_bot]
  have hε0 : ∀ i : Fin M, subgroupRank (C ⊔ A i ⊔ B i) - subgroupRank (A i ⊔ B i) = 0 := by
    intro i
    have hle : C ≤ A i ⊔ B i := by
      rintro x ⟨c, hx⟩
      have hEq : x = Pi.single i c + (fun k => if k = i then (0 : ZMod N) else c) := by
        funext k; by_cases hk : k = i
        · subst hk; simp [hx k]
        · simp [hk, hx k]
      rw [hEq]
      exact AddSubgroup.add_mem_sup (fun k hk => Pi.single_eq_of_ne hk _) ⟨c, by simp, fun k hk => by simp [hk]⟩
    rw [sup_assoc, sup_eq_right.mpr hle, sub_self]
  have hζ0 : ∀ i : Fin M, subgroupRank (B i ⊔ Ane i) - subgroupRank (Ane i) = 0 := by
    intro i
    have hle : B i ≤ Ane i := fun x ⟨_, hx0, _⟩ => (hAne_mem i x).mpr hx0
    rw [sup_eq_right.mpr hle, sub_self]
  have hη0 : ∀ i : Fin M, subgroupRank (B i ⊔ A i ⊔ C) - subgroupRank (A i ⊔ C) = 0 := by
    intro i
    have hle : B i ≤ A i ⊔ C := by
      rintro x ⟨c, hx0, hxk⟩
      have hEq : x = Pi.single i (-c) + (fun _ => c) := by
        funext k; by_cases hk : k = i
        · subst hk; simp [hx0]
        · simp [hk, hxk k hk]
      rw [hEq]
      exact AddSubgroup.add_mem_sup (fun k hk => Pi.single_eq_of_ne hk _) ⟨c, fun _ => rfl⟩
    rw [sup_assoc, sup_eq_right.mpr hle, sub_self]
  have hcoloopA : ∀ i : Fin M, A i ≤ Ane i ⊔ Ball := by
    intro i x hx
    let j0 : Fin M := if h : i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj0 : j0 ≠ i := by
      dsimp only [j0]
      split_ifs with h
      · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    let b : Fin M → ZMod N := fun k => if k = j0 then 0 else x i
    have hb : b ∈ Ball := (Finset.le_sup (Finset.mem_univ j0) : B j0 ≤ Ball)
      ⟨x i, by simp [b], fun k hk => by simp [b, hk]⟩
    have ha : x - b ∈ Ane i := (hAne_mem i (x - b)).mpr (by simp [b, hj0.symm])
    have hEq : x = (x - b) + b := (sub_add_cancel x b).symm
    rw [hEq]
    exact AddSubgroup.add_mem_sup ha hb
  have hcoloopB : ∀ i : Fin M, B i ≤ Aall := fun _ _ _ => hAall.symm ▸ trivial
  exact ⟨hcardA, hcardB, hcardC, hAall, hcardBall, hα0, hγ0, hδ0, hε0, hζ0, hη0, hcoloopA, hcoloopB⟩

end JIConfigEval

end M1Lean
