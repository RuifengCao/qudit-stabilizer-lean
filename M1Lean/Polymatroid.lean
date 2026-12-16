module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Polymatroids, Self-Dual Lifts, and Finite Abelian Subgroup Arrangements

Core definitions and foundational theorems shared across the M1 Lean 4 formalization:
- `Polymatroid n`: real-valued normalized, monotone, submodular set functions on `Fin n`;
- `Polymatroid.dual` and `Polymatroid.relabel`: duality involution and permutation invariance;
- `PureEntropy n` and `liftS`: pure-symmetric entropy vectors and their self-dual lifts;
- `subgroupPolymatroid`: rank polymatroid `X ↦ Real.log |∑_{i ∈ X} U_i|` of any subgroup
  arrangement in a finite abelian group `V`, exact modular law, common-information existence,
  and divisibility inclusion (M1 Corollary 2).
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

/-- A polymatroid on `n` elements (`Fin n`). -/
structure Polymatroid (n : ℕ) where
  val : Finset (Fin n) → ℝ
  empty_zero : val ∅ = 0
  mono : ∀ {X Y : Finset (Fin n)}, X ⊆ Y → val X ≤ val Y
  submod : ∀ X Y : Finset (Fin n), val (X ∪ Y) + val (X ∩ Y) ≤ val X + val Y

namespace Polymatroid

variable {n : ℕ}

/-- Conditional rank `h(A | B) = h(A ∪ B) - h(B)`. -/
def hCond (h : Polymatroid n) (A B : Finset (Fin n)) : ℝ :=
  h.val (A ∪ B) - h.val B

/-- Conditional mutual information `I(A; B | K) = h(A ∪ K) + h(B ∪ K) - h(A ∪ B ∪ K) - h(K)`. -/
def cmi (h : Polymatroid n) (A B K : Finset (Fin n)) : ℝ :=
  h.val (A ∪ K) + h.val (B ∪ K) - h.val (A ∪ B ∪ K) - h.val K

theorem nonneg (h : Polymatroid n) (X : Finset (Fin n)) : 0 ≤ h.val X := by
  have := h.mono (Finset.empty_subset X)
  linarith [h.empty_zero]

theorem hCond_nonneg (h : Polymatroid n) (A B : Finset (Fin n)) : 0 ≤ h.hCond A B := by
  unfold hCond
  have := h.mono (Finset.subset_union_right (s₁ := A) (s₂ := B))
  linarith

theorem cmi_nonneg (h : Polymatroid n) (A B K : Finset (Fin n)) : 0 ≤ h.cmi A B K := by
  unfold cmi
  have hsub := h.submod (A ∪ K) (B ∪ K)
  have hu : (A ∪ K) ∪ (B ∪ K) = A ∪ B ∪ K := by
    ext x; simp
  have hi : K ⊆ (A ∪ K) ∩ (B ∪ K) := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hx⟩
  have hm := h.mono hi
  rw [hu] at hsub
  linarith

theorem elemMono_nonneg (h : Polymatroid n) (i : Fin n) :
    0 ≤ h.val Finset.univ - h.val (Finset.univ.erase i) := by
  have := h.mono (Finset.erase_subset i Finset.univ)
  linarith

theorem subadd (h : Polymatroid n) (X Y : Finset (Fin n)) :
    h.val (X ∪ Y) ≤ h.val X + h.val Y := by
  have h1 := h.submod X Y
  have h2 := h.nonneg (X ∩ Y)
  linarith

theorem sub_le_sum_sdiff (h : Polymatroid n) :
    ∀ {A B : Finset (Fin n)}, A ⊆ B → h.val B - h.val A ≤ ∑ i ∈ B \ A, h.val {i} := by
  classical
  intro A B hAB
  have hEq : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  have hgen : ∀ S : Finset (Fin n), h.val (A ∪ S) - h.val A ≤ ∑ i ∈ S, h.val {i} := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 : A ∪ insert a s = (A ∪ s) ∪ {a} := by
        ext x; simp
      rw [h1]
      have h2 := h.subadd (A ∪ s) {a}
      linarith
  have hres := hgen (B \ A)
  rwa [hEq] at hres

/-- Dual polymatroid `h*(X) = ∑_{i ∈ X} h({i}) + h(Xᶜ) - h(univ)`. -/
def dual (h : Polymatroid n) : Polymatroid n where
  val X := (∑ i ∈ X, h.val {i}) + h.val (Finset.univ \ X) - h.val Finset.univ
  empty_zero := by simp
  mono := by
    classical
    intro X Y hXY
    have hcomp : Finset.univ \ Y ⊆ Finset.univ \ X := Finset.sdiff_subset_sdiff Finset.Subset.rfl hXY
    have hdiff : (Finset.univ \ X) \ (Finset.univ \ Y) = Y \ X := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      tauto
    have hstep := h.sub_le_sum_sdiff hcomp
    rw [hdiff] at hstep
    have hsum : ∑ i ∈ Y, h.val {i} = (∑ i ∈ X, h.val {i}) + ∑ i ∈ Y \ X, h.val {i} := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hXY]
    linarith
  submod := by
    classical
    intro X Y
    have hsum :
        (∑ i ∈ X ∪ Y, h.val {i}) + (∑ i ∈ X ∩ Y, h.val {i}) =
          (∑ i ∈ X, h.val {i}) + (∑ i ∈ Y, h.val {i}) :=
      Finset.sum_union_inter
    have hc1 : Finset.univ \ (X ∪ Y) = (Finset.univ \ X) ∩ (Finset.univ \ Y) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_univ, true_and]; tauto
    have hc2 : Finset.univ \ (X ∩ Y) = (Finset.univ \ X) ∪ (Finset.univ \ Y) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_univ, true_and]; tauto
    have hs := h.submod (Finset.univ \ X) (Finset.univ \ Y)
    rw [hc1, hc2]
    linarith

/-- Self-duality of a polymatroid: `h*(X) = h(X)` for all `X`. -/
def IsSelfDual (h : Polymatroid n) : Prop :=
  ∀ X : Finset (Fin n), h.dual.val X = h.val X

/-- Relabeling of a polymatroid by a permutation `σ : Equiv.Perm (Fin n)`. -/
def relabel (h : Polymatroid n) (σ : Equiv.Perm (Fin n)) : Polymatroid n where
  val X := h.val (X.image σ)
  empty_zero := by simp [h.empty_zero]
  mono := fun hXY => h.mono (Finset.image_subset_image hXY)
  submod := fun X Y => by
    have hinter : (X ∩ Y).image σ = X.image σ ∩ Y.image σ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨i, ⟨hiX, hiY⟩, rfl⟩
        exact ⟨⟨i, hiX, rfl⟩, ⟨i, hiY, rfl⟩⟩
      · rintro ⟨⟨i, hiX, rfl⟩, ⟨i', hiY, hEq⟩⟩
        exact ⟨i, ⟨hiX, σ.injective hEq ▸ hiY⟩, rfl⟩
    rw [Finset.image_union, hinter]
    exact h.submod (X.image σ) (Y.image σ)

theorem relabel_dual (h : Polymatroid n) (σ : Equiv.Perm (Fin n)) (X : Finset (Fin n)) :
    (h.relabel σ).dual.val X = (h.dual.relabel σ).val X := by
  classical
  simp only [dual, relabel]
  have h1 : ∑ i ∈ X, h.val (Finset.image σ {i}) = ∑ j ∈ X.image σ, h.val {j} := by
    rw [Finset.sum_image (fun _ _ _ _ h' => σ.injective h')]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h2 : (Finset.univ \ X).image σ = Finset.univ \ (X.image σ) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      intro ⟨i', hi', heq⟩
      exact hi (σ.injective heq ▸ hi')
    · intro hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      intro hmem
      exact hj ⟨σ.symm j, hmem, σ.apply_symm_apply j⟩
  have h3 : (Finset.univ : Finset (Fin n)).image σ = Finset.univ := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact ⟨σ.symm j, trivial, σ.apply_symm_apply j⟩
  rw [h1, h2, h3]

theorem isSelfDual_relabel {h : Polymatroid n} (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin n)) :
    (h.relabel σ).IsSelfDual := by
  intro X
  rw [relabel_dual]
  exact hsd (X.image σ)

end Polymatroid

/-- A pure-symmetric entropy vector on `n` systems (including the purifier). -/
structure PureEntropy (n : ℕ) where
  val : Finset (Fin n) → ℝ
  empty_zero : val ∅ = 0
  univ_zero : val Finset.univ = 0
  purity : ∀ X : Finset (Fin n), val (Finset.univ \ X) = val X

/-- The self-dual lift `h_S(X) = S(X) + ∑_{i ∈ X} S({i})` of a pure-symmetric vector. -/
def liftS {n : ℕ} (S : PureEntropy n) (X : Finset (Fin n)) : ℝ :=
  S.val X + ∑ i ∈ X, S.val {i}

theorem liftS_singleton {n : ℕ} (S : PureEntropy n) (i : Fin n) :
    liftS S {i} = 2 * S.val {i} := by
  simp only [liftS, Finset.sum_singleton]
  ring

theorem liftS_selfDual_eq {n : ℕ} (S : PureEntropy n) (X : Finset (Fin n)) :
    (∑ i ∈ X, liftS S {i}) + liftS S (Finset.univ \ X) - liftS S Finset.univ = liftS S X := by
  classical
  have h1 : ∑ i ∈ X, liftS S {i} = 2 * ∑ i ∈ X, S.val {i} := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact liftS_singleton S i
  have h2 :
      (∑ i ∈ X, S.val {i}) + (∑ i ∈ Finset.univ \ X, S.val {i}) =
        ∑ i ∈ Finset.univ, S.val {i} := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
  rw [h1]
  simp only [liftS, S.univ_zero, S.purity X]
  linarith

/-- If a pure-symmetric entropy vector satisfies strong subadditivity and Araki-Lieb,
its lift `h_S` is a self-dual polymatroid. -/
def liftSPolymatroid {n : ℕ} (S : PureEntropy n)
    (hAL : ∀ (X : Finset (Fin n)) (i : Fin n), S.val X ≤ S.val (insert i X) + S.val {i})
    (hSSA : ∀ X Y : Finset (Fin n), S.val (X ∪ Y) + S.val (X ∩ Y) ≤ S.val X + S.val Y) :
    Polymatroid n where
  val := liftS S
  empty_zero := by simp [liftS, S.empty_zero]
  mono := by
    classical
    intro X Y hXY
    have hEq : Y = X ∪ (Y \ X) := (Finset.union_sdiff_of_subset hXY).symm
    rw [hEq]
    have hstep : ∀ T : Finset (Fin n), Disjoint X T → liftS S X ≤ liftS S (X ∪ T) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hdisj
        have hdisj' : Disjoint X t := Disjoint.mono_right (Finset.subset_insert a t) hdisj
        have haX : a ∉ X := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a t)
        have haXt : a ∉ X ∪ t := by simp [haX, ha]
        have hu : X ∪ insert a t = insert a (X ∪ t) := by ext x; simp
        rw [hu]
        have h1 := ih hdisj'
        have h2 := hAL (X ∪ t) a
        simp only [liftS] at h1 ⊢
        rw [Finset.sum_insert haXt]
        linarith
    exact hstep (Y \ X) Finset.disjoint_sdiff
  submod := by
    classical
    intro X Y
    simp only [liftS]
    have hs := hSSA X Y
    have hsum :
        (∑ i ∈ X ∪ Y, S.val {i}) + (∑ i ∈ X ∩ Y, S.val {i}) =
          (∑ i ∈ X, S.val {i}) + (∑ i ∈ Y, S.val {i}) :=
      Finset.sum_union_inter
    linarith

theorem liftSPolymatroid_isSelfDual {n : ℕ} (S : PureEntropy n)
    (hAL : ∀ (X : Finset (Fin n)) (i : Fin n), S.val X ≤ S.val (insert i X) + S.val {i})
    (hSSA : ∀ X Y : Finset (Fin n), S.val (X ∪ Y) + S.val (X ∩ Y) ≤ S.val X + S.val Y) :
    (liftSPolymatroid S hAL hSSA).IsSelfDual := by
  intro X
  exact liftS_selfDual_eq S X

/-! ## Finite Abelian Subgroup Arrangements -/

section AbelianSubgroups

variable {V : Type*} [AddCommGroup V]

/-- Every subgroup of a finite abelian group has strictly positive cardinality. -/
theorem nat_card_subgroup_pos [Fintype V] (A : AddSubgroup V) : 0 < Nat.card ↥A :=
  Nat.card_pos

theorem nat_card_subgroup_cast_pos [Fintype V] (A : AddSubgroup V) : (0 : ℝ) < (Nat.card ↥A : ℝ) :=
  Nat.cast_pos.mpr (nat_card_subgroup_pos A)

/-- Monotonicity of subgroup cardinalities. -/
theorem nat_card_subgroup_mono [Fintype V] {A B : AddSubgroup V} (h : A ≤ B) :
    Nat.card ↥A ≤ Nat.card ↥B := by
  classical
  have hinj : Function.Injective (fun x : ↥A => (⟨x.1, h x.2⟩ : ↥B)) := by
    intro x y hxy
    exact Subtype.ext (congrArg (Subtype.val : ↥B → V) hxy)
  exact Nat.card_le_card_of_injective _ hinj

/-- Exact modular cardinality identity `|A + B| * |A ∩ B| = |A| * |B|` for subgroups of a finite
abelian group. -/
theorem card_sup_mul_card_inf (A B : AddSubgroup V) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
  classical
  let f : ↥A × ↥B →+ V :=
    { toFun := fun p => p.1.1 + p.2.1
      map_zero' := by simp
      map_add' := fun p q => by simp [add_left_comm, add_comm] }
  have hrange : f.range = A ⊔ B := by
    ext v
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_sup, Prod.exists, Subtype.exists]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  have eKer : ↥f.ker ≃ ↥(A ⊓ B) :=
    { toFun := fun p =>
        ⟨p.1.1.1, p.1.1.2, by
          have h0 : p.1.1.1 + p.1.2.1 = 0 := p.2
          have heq : p.1.1.1 = -p.1.2.1 := eq_neg_of_add_eq_zero_left h0
          rw [heq]
          exact B.neg_mem p.1.2.2⟩
      invFun := fun x =>
        ⟨(⟨x.1, x.2.1⟩, ⟨-x.1, B.neg_mem x.2.2⟩), by
          change x.1 + -x.1 = 0
          simp⟩
      left_inv := fun p => by
        ext
        · rfl
        · have h0 : p.1.1.1 + p.1.2.1 = 0 := p.2
          exact (eq_neg_of_add_eq_zero_right h0).symm
      right_inv := fun x => by ext; rfl }
  have h1 : Nat.card (↥A × ↥B) = Nat.card ↥f.range * Nat.card ↥f.ker := by
    have hq := AddSubgroup.card_mul_index f.ker
    have eQ : (↥A × ↥B) ⧸ f.ker ≃ ↥f.range :=
      (QuotientAddGroup.quotientKerEquivRange f).toEquiv
    have hind : f.ker.index = Nat.card ((↥A × ↥B) ⧸ f.ker) := rfl
    rw [hind, Nat.card_congr eQ] at hq
    linarith
  rw [Nat.card_prod, hrange, Nat.card_congr eKer] at h1
  linarith

/-- Subgroup rank `h(A) = log |A|` in a finite abelian group. -/
noncomputable def subgroupRank (A : AddSubgroup V) : ℝ :=
  Real.log (Nat.card ↥A)

theorem subgroupRank_bot : subgroupRank (⊥ : AddSubgroup V) = 0 := by
  unfold subgroupRank
  have h : Nat.card ↥(⊥ : AddSubgroup V) = 1 := by
    have e : ↥(⊥ : AddSubgroup V) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, AddSubgroup.zero_mem _⟩
        left_inv := fun x => Subtype.ext (AddSubgroup.mem_bot.mp x.2).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  rw [h]
  simp

theorem subgroupRank_mono [Fintype V] {A B : AddSubgroup V} (h : A ≤ B) :
    subgroupRank A ≤ subgroupRank B := by
  unfold subgroupRank
  exact Real.log_le_log (nat_card_subgroup_cast_pos A)
    (Nat.cast_le.mpr (nat_card_subgroup_mono h))

theorem subgroupRank_modular [Fintype V] (A B : AddSubgroup V) :
    subgroupRank (A ⊔ B) + subgroupRank (A ⊓ B) = subgroupRank A + subgroupRank B := by
  unfold subgroupRank
  rw [← Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos (A ⊔ B)))
        (ne_of_gt (nat_card_subgroup_cast_pos (A ⊓ B))),
      ← Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos A))
        (ne_of_gt (nat_card_subgroup_cast_pos B))]
  congr 1
  exact_mod_cast card_sup_mul_card_inf A B

/-- Sum (join) of a finite subset of subgroups in an arrangement `U : Fin n → AddSubgroup V`. -/
def subsum {n : ℕ} (U : Fin n → AddSubgroup V) (X : Finset (Fin n)) : AddSubgroup V :=
  X.sup U

theorem subsum_empty {n : ℕ} (U : Fin n → AddSubgroup V) :
    subsum U ∅ = (⊥ : AddSubgroup V) :=
  Finset.sup_empty

theorem subsum_singleton {n : ℕ} (U : Fin n → AddSubgroup V) (i : Fin n) :
    subsum U {i} = U i :=
  Finset.sup_singleton

theorem subsum_union {n : ℕ} (U : Fin n → AddSubgroup V) (X Y : Finset (Fin n)) :
    subsum U (X ∪ Y) = subsum U X ⊔ subsum U Y :=
  Finset.sup_union

theorem subsum_mono {n : ℕ} (U : Fin n → AddSubgroup V) {X Y : Finset (Fin n)} (hXY : X ⊆ Y) :
    subsum U X ≤ subsum U Y :=
  Finset.sup_mono hXY

theorem subsum_inter_le {n : ℕ} (U : Fin n → AddSubgroup V) (X Y : Finset (Fin n)) :
    subsum U (X ∩ Y) ≤ subsum U X ⊓ subsum U Y :=
  le_inf (subsum_mono U Finset.inter_subset_left) (subsum_mono U Finset.inter_subset_right)

/-- The polymatroid `X ↦ log |∑_{i ∈ X} U_i|` of a subgroup arrangement in a finite abelian group. -/
noncomputable def subgroupPolymatroid [Fintype V] {n : ℕ} (U : Fin n → AddSubgroup V) : Polymatroid n where
  val X := subgroupRank (subsum U X)
  empty_zero := by rw [subsum_empty, subgroupRank_bot]
  mono := fun hXY => subgroupRank_mono (subsum_mono U hXY)
  submod := fun X Y => by
    rw [subsum_union]
    have h1 := subgroupRank_mono (subsum_inter_le U X Y)
    have h2 := subgroupRank_modular (subsum U X) (subsum U Y)
    linarith

/-- Extend a subgroup arrangement `U : Fin n → AddSubgroup V` by an extra subgroup `Z` at index
`Fin.last n`. -/
def extendArrangement {n : ℕ} (U : Fin n → AddSubgroup V) (Z : AddSubgroup V) :
    Fin (n + 1) → AddSubgroup V :=
  Fin.snoc U Z

/-- Embed a subset of `Fin n` into `Fin (n + 1)` via `Fin.castSucc`. -/
def embedFinset {n : ℕ} (X : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  X.image Fin.castSucc

theorem subsum_extend_embed {n : ℕ} (U : Fin n → AddSubgroup V) (Z : AddSubgroup V)
    (X : Finset (Fin n)) :
    subsum (extendArrangement U Z) (embedFinset X) = subsum U X := by
  unfold subsum extendArrangement embedFinset
  rw [Finset.sup_image]
  refine Finset.sup_congr rfl fun i _ => ?_
  simp [Fin.snoc_castSucc]

theorem subsum_extend_last {n : ℕ} (U : Fin n → AddSubgroup V) (Z : AddSubgroup V) :
    subsum (extendArrangement U Z) {Fin.last n} = Z := by
  unfold subsum extendArrangement
  rw [Finset.sup_singleton, Fin.snoc_last]

/-- Every finite abelian subgroup arrangement admits an exact common information
`Z = U_P ∩ U_Q` for any two subsets `P, Q ⊆ Fin n`. -/
theorem subgroup_has_common_information [Fintype V] {n : ℕ} (U : Fin n → AddSubgroup V)
    (P Q : Finset (Fin n)) :
    ∃ g : Polymatroid (n + 1),
      (∀ X : Finset (Fin n), g.val (embedFinset X) = (subgroupPolymatroid U).val X) ∧
      g.val (embedFinset P ∪ {Fin.last n}) = (subgroupPolymatroid U).val P ∧
      g.val (embedFinset Q ∪ {Fin.last n}) = (subgroupPolymatroid U).val Q ∧
      g.val {Fin.last n} =
        (subgroupPolymatroid U).val P + (subgroupPolymatroid U).val Q -
          (subgroupPolymatroid U).val (P ∪ Q) := by
  let Z : AddSubgroup V := subsum U P ⊓ subsum U Q
  let g := subgroupPolymatroid (extendArrangement U Z)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro X
    simp only [g, subgroupPolymatroid, subsum_extend_embed]
  · simp only [g, subgroupPolymatroid, subsum_union, subsum_extend_embed, subsum_extend_last]
    have hEq : subsum U P ⊔ Z = subsum U P := sup_eq_left.mpr inf_le_left
    rw [hEq]
  · simp only [g, subgroupPolymatroid, subsum_union, subsum_extend_embed, subsum_extend_last]
    have hEq : subsum U Q ⊔ Z = subsum U Q := sup_eq_left.mpr inf_le_right
    rw [hEq]
  · simp only [g, subgroupPolymatroid, subsum_extend_last, subsum_union]
    have hmod := subgroupRank_modular (subsum U P) (subsum U Q)
    linarith

/-- M1 Corollary 2 (Divisibility inclusion on finite abelian groups):
if `d ∣ d'`, every finite abelian group of exponent dividing `d` also has exponent dividing `d'`. -/
theorem cor2_divisibility {d d' : ℕ} (hd : d ∣ d') (hExp : ∀ v : V, d • v = 0) :
    ∀ v : V, d' • v = 0 := by
  rcases hd with ⟨k, rfl⟩
  intro v
  rw [mul_nsmul, hExp v, smul_zero]

end AbelianSubgroups

end M1Lean
