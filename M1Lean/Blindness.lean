module

public import M1Lean.Polymatroid
public import Mathlib.Tactic.Linarith

/-!
# Blindness of Nine Seven-Variable Characteristic-Dependent Inequalities (M1 Proposition 3)

Uses a fixed-depth binary trie `BVec k` (depth `7` for `Fin 128`) so every pure-kernel
certificate check (`by decide`, zero `native_decide`, zero `sorry`) runs in `O(terms * 7)`
structural steps instead of `O(128^2)` list traversals.
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

/-- Fixed-depth binary trie storing `2^k` integers indexed by the low `k` bits of a `Nat`. -/
inductive BVec : Nat → Type where
  | leaf : Int → BVec 0
  | node : {k : Nat} → BVec k → BVec k → BVec (k + 1)
deriving Repr, DecidableEq

/-- Zero `BVec` of depth `k`. -/
def BVec.zero : (k : Nat) → BVec k
  | 0 => .leaf 0
  | k + 1 => .node (BVec.zero k) (BVec.zero k)

/-- Lookup in `k` bit steps. -/
def BVec.get : {k : Nat} → BVec k → Nat → Int
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, idx => if idx % 2 == 0 then BVec.get l (idx / 2) else BVec.get r (idx / 2)

/-- Pointwise addition at index `idx` in `k` bit steps. -/
def BVec.addAt : {k : Nat} → BVec k → Nat → Int → BVec k
  | 0, .leaf v, _, δ => .leaf (v + δ)
  | _ + 1, .node l r, idx, δ =>
    if idx % 2 == 0 then .node (BVec.addAt l (idx / 2) δ) r
    else .node l (BVec.addAt r (idx / 2) δ)

/-- Pointwise addition of two `BVec k` tries in one structural pass. -/
def BVec.add : {k : Nat} → BVec k → BVec k → BVec k
  | 0, .leaf x, .leaf y => .leaf (x + y)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (BVec.add l1 l2) (BVec.add r1 r2)

/-- Check `D * a = b` on all `2^k` leaves in one structural pass. -/
def BVec.eqScaled (D : Int) : {k : Nat} → BVec k → BVec k → Bool
  | 0, .leaf x, .leaf y => D * x == y
  | _ + 1, .node l1 r1, .node l2 r2 => BVec.eqScaled D l1 l2 && BVec.eqScaled D r1 r2

theorem BVec.get_add {k : Nat} (a b : BVec k) (idx : Nat) :
    BVec.get (BVec.add a b) idx = BVec.get a idx + BVec.get b idx := by
  induction k generalizing idx with
  | zero =>
    cases a with
    | leaf x =>
      cases b with
      | leaf y => rfl
  | succ k ih =>
    cases a with
    | node l1 r1 =>
      cases b with
      | node l2 r2 =>
        simp only [BVec.add, BVec.get]
        split_ifs
        · exact ih l1 l2 (idx / 2)
        · exact ih r1 r2 (idx / 2)

theorem BVec.get_zero (k : Nat) (idx : Nat) : BVec.get (BVec.zero k) idx = 0 := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih =>
    simp only [BVec.zero, BVec.get]
    split_ifs <;> exact ih (idx / 2)

theorem BVec.get_addAt {k : Nat} (t : BVec k) (i j : Nat) (δ : Int) (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    BVec.get (BVec.addAt t i δ) j = BVec.get t j + if j = i then δ else 0 := by
  induction k generalizing i j with
  | zero =>
    cases t with
    | leaf v =>
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      simp [BVec.addAt, BVec.get]
  | succ k ih =>
    cases t with
    | node l r =>
      have hi2 : i / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        omega
      have hj2 : j / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        omega
      by_cases hip : i % 2 = 0 <;> by_cases hjp : j % 2 = 0
      · have hipb : (i % 2 == 0) = true := beq_iff_eq.mpr hip
        have hjpb : (j % 2 == 0) = true := beq_iff_eq.mpr hjp
        simp only [BVec.addAt, BVec.get, hipb, hjpb, ↓reduceIte]
        rw [ih l (i / 2) (j / 2) hi2 hj2]
        have heq : (j / 2 = i / 2) ↔ (j = i) := by omega
        simp [heq]
      · have hipb : (i % 2 == 0) = true := beq_iff_eq.mpr hip
        have hjpb : (j % 2 == 0) = false := beq_false_of_ne hjp
        have hne : j ≠ i := by omega
        simp [BVec.addAt, BVec.get, hipb, hjpb, hne]
      · have hipb : (i % 2 == 0) = false := beq_false_of_ne hip
        have hjpb : (j % 2 == 0) = true := beq_iff_eq.mpr hjp
        have hne : j ≠ i := by omega
        simp [BVec.addAt, BVec.get, hipb, hjpb, hne]
      · have hipb : (i % 2 == 0) = false := beq_false_of_ne hip
        have hjpb : (j % 2 == 0) = false := beq_false_of_ne hjp
        simp only [BVec.addAt, BVec.get, hipb, hjpb, Bool.false_eq_true, ↓reduceIte]
        rw [ih r (i / 2) (j / 2) hi2 hj2]
        have heq : (j / 2 = i / 2) ↔ (j = i) := by omega
        simp [heq]

theorem BVec.eqScaled_sound (D : Int) {k : Nat} (a b : BVec k) (h : BVec.eqScaled D a b = true)
    (idx : Nat) : D * BVec.get a idx = BVec.get b idx := by
  induction k generalizing idx with
  | zero =>
    cases a with
    | leaf x =>
      cases b with
      | leaf y =>
        simp only [BVec.eqScaled, beq_iff_eq] at h
        exact h
  | succ k ih =>
    cases a with
    | node l1 r1 =>
      cases b with
      | node l2 r2 =>
        simp only [BVec.eqScaled, Bool.and_eq_true] at h
        simp only [BVec.get]
        split_ifs
        · exact ih l1 l2 h.1 (idx / 2)
        · exact ih r1 r2 h.2 (idx / 2)

/-- Decode a 7-bit subset mask `m ∈ [0, 128)` into a `Finset (Fin 7)`. -/
def maskToFinset7 (m : Nat) : Finset (Fin 7) :=
  Finset.univ.filter fun i => (m >>> i.val) % 2 = 1

theorem maskToFinset7_zero : maskToFinset7 0 = ∅ := by
  ext i; simp [maskToFinset7]

theorem maskToFinset7_127 : maskToFinset7 127 = Finset.univ := by
  ext i; fin_cases i <;> decide

theorem maskToFinset7_bit (i : Fin 7) : maskToFinset7 (1 <<< i.val) = {i} := by
  ext j; fin_cases i <;> fin_cases j <;> decide

theorem maskToFinset7_compl (m : Nat) (hm : m < 128) :
    maskToFinset7 (127 ^^^ m) = Finset.univ \ maskToFinset7 m := by
  have hall : ∀ k : Fin 128, maskToFinset7 (127 ^^^ k.val) = Finset.univ \ maskToFinset7 k.val := by
    decide
  exact hall ⟨m, hm⟩

theorem maskToFinset7_erase (i : Fin 7) :
    maskToFinset7 (127 ^^^ (1 <<< i.val)) = Finset.univ.erase i := by
  ext j; fin_cases i <;> fin_cases j <;> decide

theorem lor_bit_lt_128 (K : Nat) (hK : K < 128) (i : Fin 7) :
    (K ||| (1 <<< i.val)) < 128 := by
  have hi : (1 <<< i.val) < 128 := by fin_cases i <;> decide
  exact Nat.or_lt_two_pow (n := 7) hK hi

theorem maskToFinset7_union_bit (K : Nat) (hK : K < 128) (i : Fin 7) :
    maskToFinset7 (K ||| (1 <<< i.val)) = {i} ∪ maskToFinset7 K := by
  have hall : ∀ (k : Fin 128) (a : Fin 7),
      maskToFinset7 (k.val ||| (1 <<< a.val)) = {a} ∪ maskToFinset7 k.val := by
    decide
  exact hall ⟨K, hK⟩ i

theorem maskToFinset7_union_two_bits (K : Nat) (hK : K < 128) (i j : Fin 7) :
    maskToFinset7 (K ||| (1 <<< i.val) ||| (1 <<< j.val)) = {i} ∪ {j} ∪ maskToFinset7 K := by
  have hmi : (K ||| (1 <<< i.val)) < 128 := lor_bit_lt_128 K hK i
  rw [maskToFinset7_union_bit (K ||| (1 <<< i.val)) hmi j, maskToFinset7_union_bit K hK i]
  ext x; simp only [Finset.mem_union, Finset.mem_singleton]; tauto

/-- Evaluate a `BVec 7` linear form on a real-valued set function on `Fin 7`. -/
def evalBVec7 (t : BVec 7) (h : Finset (Fin 7) → ℝ) : ℝ :=
  ∑ m : Fin 128, (BVec.get t m.val : ℝ) * h (maskToFinset7 m.val)

theorem evalBVec7_zero (h : Finset (Fin 7) → ℝ) : evalBVec7 (BVec.zero 7) h = 0 := by
  unfold evalBVec7
  simp [BVec.get_zero]

theorem evalBVec7_add (a b : BVec 7) (h : Finset (Fin 7) → ℝ) :
    evalBVec7 (BVec.add a b) h = evalBVec7 a h + evalBVec7 b h := by
  unfold evalBVec7
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [BVec.get_add, Int.cast_add, add_mul]

theorem evalBVec7_addAt (t : BVec 7) (i : Nat) (hi : i < 128) (δ : Int) (h : Finset (Fin 7) → ℝ) :
    evalBVec7 (BVec.addAt t i δ) h = evalBVec7 t h + (δ : ℝ) * h (maskToFinset7 i) := by
  unfold evalBVec7
  have hi2 : i < 2 ^ 7 := hi
  have hterm : ∀ m : Fin 128,
      (BVec.get (BVec.addAt t i δ) m.val : ℝ) * h (maskToFinset7 m.val) =
        (BVec.get t m.val : ℝ) * h (maskToFinset7 m.val) +
        if m = ⟨i, hi⟩ then (δ : ℝ) * h (maskToFinset7 i) else 0 := by
    intro m
    rw [BVec.get_addAt t i m.val δ hi2 m.isLt]
    by_cases hm : m = ⟨i, hi⟩
    · subst hm; simp [add_mul]
    · have hne : m.val ≠ i := fun heq => hm (Fin.ext heq)
      simp [hm, hne]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

/-- Evaluate a sparse `(mask, coeff)` linear form on a real-valued set function on `Fin 7`. -/
def evalSparse7 : List (Nat × Int) → (Finset (Fin 7) → ℝ) → ℝ
  | [], _ => 0
  | (m, c) :: rest, h => (c : ℝ) * h (maskToFinset7 m) + evalSparse7 rest h

/-- Evaluate a sparse `(mask, coeff)` linear form on a `BVec 7` integer rank vector. -/
def evalSparseInt7 (f : List (Nat × Int)) (v : BVec 7) : Int :=
  f.foldl (fun acc ⟨m, c⟩ => acc + c * BVec.get v m) 0

/-- Fano matroid rank vector `r_F` over `GF(2)` stored as `BVec 7`. -/
def rFanoBVec : BVec 7 := BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 2))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 2)) (BVec.node (BVec.leaf 2) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 2)) (BVec.node (BVec.leaf 2) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 2) (BVec.leaf 3))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 2)) (BVec.node (BVec.leaf 2) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 2)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 2)) (BVec.node (BVec.leaf 2) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 2)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 2) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 2)) (BVec.node (BVec.leaf 2) (BVec.leaf 2))) (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))))))

/-- Non-Fano matroid rank vector `r_NF` over `GF(3)` stored as `BVec 7`. -/
def rNonFanoBVec : BVec 7 := BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 2))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 2)) (BVec.node (BVec.leaf 2) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 2)) (BVec.node (BVec.leaf 2) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 2)) (BVec.node (BVec.leaf 2) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 2)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 2)) (BVec.node (BVec.leaf 2) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 2)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 2) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 2)) (BVec.node (BVec.leaf 2) (BVec.leaf 2))) (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))))))

/-- Add the symmetrization `c * (h(m) + h*(m))` of one sparse term `(m, c)` into `t : BVec 7`. -/
def addSymTerm7 (t : BVec 7) (m : Nat) (c : Int) : BVec 7 :=
  let t1 := BVec.addAt t m c
  let t2 := (List.finRange 7).foldl (fun acc p =>
    if (m >>> p.val) % 2 == 1 then BVec.addAt acc (1 <<< p.val) c else acc) t1
  let t3 := BVec.addAt t2 (127 ^^^ m) c
  BVec.addAt t3 127 (-c)

/-- Balanced binary tree for logarithmic kernel reduction depth. -/
inductive BTree (α : Type) where
  | empty : BTree α
  | leaf : α → BTree α
  | branch : BTree α → BTree α → BTree α
deriving Repr, DecidableEq

def BTree.flatten {α : Type} : BTree (List α) → List α
  | .empty => []
  | .leaf l => l
  | .branch l r => l.flatten ++ r.flatten

/-- Sequential `BVec 7` builder on a small chunk of at most 4 sparse terms. -/
def symChunkBVec7 : List (Nat × Int) → BVec 7
  | [] => BVec.zero 7
  | (m, c) :: rest => addSymTerm7 (symChunkBVec7 rest) m c

/-- Build `BVec 7` for `f + f ∘ Dual` over a balanced binary tree of small chunks. -/
def symTreeBVec7 : BTree (List (Nat × Int)) → BVec 7
  | .empty => BVec.zero 7
  | .leaf l => symChunkBVec7 l
  | .branch l r => BVec.add (symTreeBVec7 l) (symTreeBVec7 r)

def sparseChunkValid (l : List (Nat × Int)) : Bool :=
  l.all fun ⟨m, _⟩ => decide (m < 128)

def sparseTreeValid : BTree (List (Nat × Int)) → Bool
  | .empty => true
  | .leaf l => sparseChunkValid l
  | .branch l r => sparseTreeValid l && sparseTreeValid r

private theorem evalSparse7_append (l1 l2 : List (Nat × Int)) (h : Finset (Fin 7) → ℝ) :
    evalSparse7 (l1 ++ l2) h = evalSparse7 l1 h + evalSparse7 l2 h := by
  induction l1 with
  | nil => simp [evalSparse7]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [List.cons_append, evalSparse7, ih]
    ring

private theorem eval_addSymTerm7 (t : BVec 7) (m : Nat) (hm : m < 128) (c : Int) (h : Polymatroid 7) :
    evalBVec7 (addSymTerm7 t m c) h.val =
      evalBVec7 t h.val + (c : ℝ) * h.val (maskToFinset7 m) + (c : ℝ) * h.dual.val (maskToFinset7 m) := by
  have hcomp_lt : (127 ^^^ m) < 128 := (by decide : ∀ k : Fin 128, (127 ^^^ k.val) < 128) ⟨m, hm⟩
  unfold addSymTerm7
  rw [evalBVec7_addAt _ 127 (by decide), evalBVec7_addAt _ (127 ^^^ m) hcomp_lt]
  have hfold : ∀ (ps : List (Fin 7)) (acc : BVec 7),
      evalBVec7 (ps.foldl (fun a p => if (m >>> p.val) % 2 == 1 then BVec.addAt a (1 <<< p.val) c else a) acc) h.val =
      evalBVec7 acc h.val +
        (ps.map fun p => if (m >>> p.val) % 2 == 1 then (c : ℝ) * h.val {p} else 0).sum := by
    intro ps
    induction ps with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hb : (m >>> p.val) % 2 = 1
      · have hbb : ((m >>> p.val) % 2 == 1) = true := beq_iff_eq.mpr hb
        have hplt : (1 <<< p.val) < 128 := by fin_cases p <;> decide
        simp only [hbb, ↓reduceIte]
        rw [ih, evalBVec7_addAt _ (1 <<< p.val) hplt, maskToFinset7_bit]
        ring
      · have hbb : ((m >>> p.val) % 2 == 1) = false := beq_false_of_ne hb
        simp only [hbb, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih acc
  rw [hfold, evalBVec7_addAt _ m hm, maskToFinset7_127, maskToFinset7_compl m hm]
  have hsum7 :
      ((List.finRange 7).map fun p => if (m >>> p.val) % 2 == 1 then (c : ℝ) * h.val {p} else 0).sum =
      (c : ℝ) * ∑ p ∈ maskToFinset7 m, h.val {p} := by
    rw [Finset.mul_sum]
    have hlist :
        ((List.finRange 7).map fun p => if (m >>> p.val) % 2 == 1 then (c : ℝ) * h.val {p} else 0).sum =
        ∑ p : Fin 7, if (m >>> p.val) % 2 == 1 then (c : ℝ) * h.val {p} else 0 := by
      rw [← Fin.sum_univ_def]
    rw [hlist, ← Finset.sum_filter]
    rfl
  rw [hsum7]
  simp only [Polymatroid.dual, Int.cast_neg]
  ring

private theorem eval_symChunkBVec7 (l : List (Nat × Int)) (hf : sparseChunkValid l = true)
    (h : Polymatroid 7) :
    evalBVec7 (symChunkBVec7 l) h.val = evalSparse7 l h.val + evalSparse7 l h.dual.val := by
  induction l with
  | nil => simp [symChunkBVec7, evalBVec7_zero, evalSparse7]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [sparseChunkValid, List.all_cons, Bool.and_eq_true] at hf
    have hm : m < 128 := of_decide_eq_true hf.1
    simp only [symChunkBVec7, evalSparse7]
    rw [eval_addSymTerm7 _ m hm c h, ih hf.2]
    ring

private theorem eval_symTreeBVec7 (ft : BTree (List (Nat × Int))) (hf : sparseTreeValid ft = true)
    (h : Polymatroid 7) :
    evalBVec7 (symTreeBVec7 ft) h.val =
      evalSparse7 ft.flatten h.val + evalSparse7 ft.flatten h.dual.val := by
  induction ft with
  | empty => simp [symTreeBVec7, BTree.flatten, evalBVec7_zero, evalSparse7]
  | leaf l =>
    simp only [sparseTreeValid] at hf
    exact eval_symChunkBVec7 l hf h
  | branch l r ihl ihr =>
    simp only [sparseTreeValid, Bool.and_eq_true] at hf
    simp only [symTreeBVec7, BTree.flatten]
    rw [evalBVec7_add, ihl hf.1, ihr hf.2, evalSparse7_append, evalSparse7_append]
    ring

/-- An elemental Shannon inequality on 7 variables. -/
inductive ElemTerm7 where
  | mono (i : Fin 7)
  | cmi (i j : Fin 7) (K : Nat)
deriving Repr, DecidableEq

def ElemTerm7.Valid : ElemTerm7 → Prop
  | .mono _ => True
  | .cmi _ _ K => K < 128

def evalElemTerm7 (t : ElemTerm7) (h : Polymatroid 7) : ℝ :=
  match t with
  | .mono i => h.val Finset.univ - h.val (Finset.univ.erase i)
  | .cmi i j K => h.cmi {i} {j} (maskToFinset7 K)

theorem evalElemTerm7_nonneg (t : ElemTerm7) (h : Polymatroid 7) :
    0 ≤ evalElemTerm7 t h := by
  cases t with
  | mono i => exact h.elemMono_nonneg i
  | cmi i j K => exact h.cmi_nonneg {i} {j} (maskToFinset7 K)

/-- Add `c` times elemental Shannon term `t` into `acc : BVec 7`. -/
def addElemTerm7 (acc : BVec 7) (c : Nat) (t : ElemTerm7) : BVec 7 :=
  let ci : Int := c
  match t with
  | .mono i =>
    BVec.addAt (BVec.addAt acc 127 ci) (127 ^^^ (1 <<< i.val)) (-ci)
  | .cmi i j K =>
    let a1 := BVec.addAt acc (K ||| (1 <<< i.val)) ci
    let a2 := BVec.addAt a1 (K ||| (1 <<< j.val)) ci
    let a3 := BVec.addAt a2 (K ||| (1 <<< i.val) ||| (1 <<< j.val)) (-ci)
    BVec.addAt a3 K (-ci)

/-- Sequential `BVec 7` builder on a short chunk of at most 8 elemental Shannon terms. -/
def certChunkBVec7 : List (Nat × ElemTerm7) → BVec 7
  | [] => BVec.zero 7
  | (c, t) :: rest => addElemTerm7 (certChunkBVec7 rest) c t

/-- Balanced binary-tree `BVec 7` builder over chunks of 8 terms (`≤ 15` leaves, depth `≤ 4`). -/
def certBVec7 : BTree (List (Nat × ElemTerm7)) → BVec 7
  | .empty => BVec.zero 7
  | .leaf l => certChunkBVec7 l
  | .branch l r => BVec.add (certBVec7 l) (certBVec7 r)

def certChunkValid (l : List (Nat × ElemTerm7)) : Bool :=
  l.all fun ⟨_, t⟩ =>
    match t with
    | .mono _ => true
    | .cmi _ _ K => decide (K < 128)

def certValid : BTree (List (Nat × ElemTerm7)) → Bool
  | .empty => true
  | .leaf l => certChunkValid l
  | .branch l r => certValid l && certValid r

private theorem eval_addElemTerm7 (acc : BVec 7) (c : Nat) (t : ElemTerm7) (ht : t.Valid) (h : Polymatroid 7) :
    evalBVec7 (addElemTerm7 acc c t) h.val = evalBVec7 acc h.val + (c : ℝ) * evalElemTerm7 t h := by
  cases t with
  | mono i =>
    have her : (127 ^^^ (1 <<< i.val)) < 128 := by fin_cases i <;> decide
    unfold addElemTerm7 evalElemTerm7
    rw [evalBVec7_addAt _ _ her, evalBVec7_addAt _ 127 (by decide), maskToFinset7_127, maskToFinset7_erase]
    simp only [Int.cast_neg, Int.cast_natCast]
    ring
  | cmi i j K =>
    have hK : K < 128 := ht
    have hmi : (K ||| (1 <<< i.val)) < 128 := lor_bit_lt_128 K hK i
    have hmj : (K ||| (1 <<< j.val)) < 128 := lor_bit_lt_128 K hK j
    have hmij : (K ||| (1 <<< i.val) ||| (1 <<< j.val)) < 128 := lor_bit_lt_128 _ hmi j
    unfold addElemTerm7 evalElemTerm7 Polymatroid.cmi
    rw [evalBVec7_addAt _ K hK, evalBVec7_addAt _ _ hmij, evalBVec7_addAt _ _ hmj, evalBVec7_addAt _ _ hmi]
    rw [maskToFinset7_union_bit K hK i, maskToFinset7_union_bit K hK j, maskToFinset7_union_two_bits K hK i j]
    simp only [Int.cast_neg, Int.cast_natCast]
    ring

private theorem eval_certChunkBVec7_nonneg (l : List (Nat × ElemTerm7))
    (hv : certChunkValid l = true) (h : Polymatroid 7) :
    0 ≤ evalBVec7 (certChunkBVec7 l) h.val := by
  induction l with
  | nil => simp [certChunkBVec7, evalBVec7_zero]
  | cons hd tl ih =>
    rcases hd with ⟨c, t⟩
    simp only [certChunkValid, List.all_cons, Bool.and_eq_true] at hv
    have ht : t.Valid := by
      cases t with
      | mono _ => trivial
      | cmi _ _ K => exact of_decide_eq_true (p := K < 128) hv.1
    simp only [certChunkBVec7]
    rw [eval_addElemTerm7 _ c t ht h]
    have h1 := ih hv.2
    have h2 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have h3 : 0 ≤ evalElemTerm7 t h := evalElemTerm7_nonneg t h
    nlinarith

private theorem eval_certBVec7_nonneg (ct : BTree (List (Nat × ElemTerm7)))
    (hv : certValid ct = true) (h : Polymatroid 7) :
    0 ≤ evalBVec7 (certBVec7 ct) h.val := by
  induction ct with
  | empty => simp [certBVec7, evalBVec7_zero]
  | leaf l =>
    simp only [certValid] at hv
    exact eval_certChunkBVec7_nonneg l hv h
  | branch l r ihl ihr =>
    simp only [certValid, Bool.and_eq_true] at hv
    simp only [certBVec7]
    rw [evalBVec7_add]
    have h1 := ihl hv.1
    have h2 := ihr hv.2
    linarith

/-- Check `D * (f + f ∘ Dual) = ∑ c_k θ_k` on all nonzero masks `1..127` (ignoring mask `0`
since `h(∅) = 0`) using balanced binary trees of small chunks and depth-7 tries. -/
def checkBlindCert (ft : BTree (List (Nat × Int))) (f : List (Nat × Int)) (D : Nat)
    (terms : BTree (List (Nat × ElemTerm7))) : Bool :=
  let s := symTreeBVec7 ft
  let c := certBVec7 terms
  let s0 := BVec.addAt s 0 (-BVec.get s 0)
  let c0 := BVec.addAt c 0 (-BVec.get c 0)
  (ft.flatten == f) && sparseTreeValid ft && certValid terms && BVec.eqScaled (D : Int) s0 c0

/-- Master blindness theorem: if `checkBlindCert ft f D terms = true` with `0 < D`, then
`evalSparse7 f (h.relabel σ).val ≥ 0` for every self-dual `h : Polymatroid 7` and every
permutation `σ : Equiv.Perm (Fin 7)`. -/
theorem blind_of_check (ft : BTree (List (Nat × Int))) (f : List (Nat × Int)) (D : Nat) (hD : 0 < D)
    (terms : BTree (List (Nat × ElemTerm7))) (hok : checkBlindCert ft f D terms = true)
    (h : Polymatroid 7) (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 f (h.relabel σ).val := by
  simp only [checkBlindCert, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨heqf, hf⟩, hv⟩, heqB⟩
  have hlist : ft.flatten = f := beq_iff_eq.mp heqf
  let h' := h.relabel σ
  have hsd' : h'.IsSelfDual := Polymatroid.isSelfDual_relabel hsd σ
  have hzero : h'.val (maskToFinset7 0) = 0 := by rw [maskToFinset7_zero, h'.empty_zero]
  have hs0 : evalBVec7 (BVec.addAt (symTreeBVec7 ft) 0 (-BVec.get (symTreeBVec7 ft) 0)) h'.val =
      evalBVec7 (symTreeBVec7 ft) h'.val := by
    rw [evalBVec7_addAt _ 0 (by decide), hzero]; ring
  have hc0 : evalBVec7 (BVec.addAt (certBVec7 terms) 0 (-BVec.get (certBVec7 terms) 0)) h'.val =
      evalBVec7 (certBVec7 terms) h'.val := by
    rw [evalBVec7_addAt _ 0 (by decide), hzero]; ring
  have hscaled : (D : ℝ) * evalBVec7 (symTreeBVec7 ft) h'.val = evalBVec7 (certBVec7 terms) h'.val := by
    rw [← hs0, ← hc0]
    unfold evalBVec7
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm := BVec.eqScaled_sound (D : Int) _ _ heqB m.val
    have hcast : (D : ℝ) * (BVec.get (BVec.addAt (symTreeBVec7 ft) 0 (-BVec.get (symTreeBVec7 ft) 0)) m.val : ℝ) =
        (BVec.get (BVec.addAt (certBVec7 terms) 0 (-BVec.get (certBVec7 terms) 0)) m.val : ℝ) := by
      exact_mod_cast hm
    rw [← mul_assoc, hcast]
  rw [eval_symTreeBVec7 ft hf h', hlist] at hscaled
  have hdual_same : ∀ l : List (Nat × Int), evalSparse7 l h'.dual.val = evalSparse7 l h'.val := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨m, c⟩
      simp only [evalSparse7, hsd' (maskToFinset7 m), ih]
  rw [hdual_same f] at hscaled
  have hnonneg := eval_certBVec7_nonneg terms hv h'
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  nlinarith

/-! ## Certified Forms and Elemental Shannon Decompositions (All 9 Inequalities) -/

def form_dfz65 : List (Nat × Int) := [(1, 3), (2, 4), (3, -5), (4, 3), (6, -5), (7, -5), (8, 1), (11, 5), (12, -3), (16, 1), (17, -2), (21, 2), (32, 1), (38, 5), (40, -3), (56, 3), (64, 1), (76, 3), (80, -1), (82, 1), (96, -2), (97, 2)]
def formTree_dfz65 : BTree (List (Nat × Int)) := BTree.branch (BTree.branch (BTree.leaf [(1, 3), (2, 4), (3, -5), (4, 3)]) (BTree.branch (BTree.leaf [(6, -5), (7, -5), (8, 1), (11, 5)]) (BTree.leaf [(12, -3), (16, 1), (17, -2), (21, 2)]))) (BTree.branch (BTree.leaf [(32, 1), (38, 5), (40, -3), (56, 3)]) (BTree.branch (BTree.leaf [(64, 1), (76, 3), (80, -1), (82, 1)]) (BTree.leaf [(96, -2), (97, 2)])))
def cert_dfz65 : BTree (List (Nat × ElemTerm7)) := BTree.branch (BTree.branch (BTree.branch (BTree.leaf [(276, ElemTerm7.mono ⟨3, by decide⟩), (184, ElemTerm7.mono ⟨4, by decide⟩), (276, ElemTerm7.mono ⟨5, by decide⟩), (184, ElemTerm7.mono ⟨6, by decide⟩), (54, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 0), (8, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 8), (40, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 20), (36, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 36)]) (BTree.branch (BTree.leaf [(49, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 40), (48, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 64), (44, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 88), (181, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 124), (52, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 26), (126, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 32), (95, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 58), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 88)]) (BTree.leaf [(40, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 54), (52, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 116), (148, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 10), (23, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 44), (28, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 68), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 96), (62, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 100), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 106)]))) (BTree.branch (BTree.branch (BTree.leaf [(102, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 110), (84, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 0), (56, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 14), (51, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 20), (138, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 82), (39, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 88), (13, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 12), (62, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 20)]) (BTree.leaf [(3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 34), (48, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 36), (58, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 60), (174, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 0), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 25), (51, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 41), (92, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 120), (141, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 121)])) (BTree.branch (BTree.leaf [(56, ElemTerm7.cmi ⟨1, by decide⟩ ⟨3, by decide⟩ 4), (36, ElemTerm7.cmi ⟨1, by decide⟩ ⟨3, by decide⟩ 68), (140, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 8), (19, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 13), (102, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 44), (15, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 77), (92, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 64), (36, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 4)]) (BTree.leaf [(90, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 17), (84, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 29), (49, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 32), (10, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 53), (7, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 60), (262, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 0), (90, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 3), (46, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 34)])))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf [(38, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 35), (90, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 81), (26, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 112), (43, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 43), (89, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 72), (6, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 73), (46, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 98), (28, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 0)]) (BTree.leaf [(38, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 3), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 17), (24, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 80), (6, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 9), (44, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 27), (42, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 33), (208, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 0), (206, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 4)])) (BTree.branch (BTree.leaf [(46, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 102), (184, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 103), (112, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 6), (138, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 19), (81, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 20), (63, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 21), (40, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 22), (154, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 64)]) (BTree.leaf [(48, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 65), (28, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 69), (36, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 70), (86, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 84), (318, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 87), (44, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 2), (15, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 7), (68, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 16)]))) (BTree.branch (BTree.branch (BTree.leaf [(180, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 23), (49, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 32), (3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 35), (56, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 39), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 49), (146, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 52), (81, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 55), (220, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 7)]) (BTree.leaf [(2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 9), (125, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 12), (184, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 66), (65, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 72), (48, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 73), (90, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 0), (48, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 3), (28, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 4)])) (BTree.branch (BTree.leaf [(44, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 10), (14, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 36), (251, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 39), (138, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 40), (95, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 42), (28, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 45), (434, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 0), (36, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 6)]) (BTree.leaf [(123, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 7), (327, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 31)]))))
theorem cert_dfz65_ok : checkBlindCert formTree_dfz65 form_dfz65 46 cert_dfz65 = true := by rfl

def form_dfz91 : List (Nat × Int) := [(1, 5), (2, 4), (3, -2), (4, 5), (5, -4), (6, -3), (7, -13), (8, 1), (11, 2), (16, 1), (21, 4), (32, 1), (38, 3), (56, -1), (60, 1), (64, 3), (71, 6), (72, -1), (76, 1), (80, -3), (82, 3), (96, -2), (97, 2)]
def formTree_dfz91 : BTree (List (Nat × Int)) := BTree.branch (BTree.branch (BTree.leaf [(1, 5), (2, 4), (3, -2), (4, 5)]) (BTree.branch (BTree.leaf [(5, -4), (6, -3), (7, -13), (8, 1)]) (BTree.leaf [(11, 2), (16, 1), (21, 4), (32, 1)]))) (BTree.branch (BTree.leaf [(38, 3), (56, -1), (60, 1), (64, 3)]) (BTree.branch (BTree.leaf [(71, 6), (72, -1), (76, 1), (80, -3)]) (BTree.leaf [(82, 3), (96, -2), (97, 2)])))
def cert_dfz91 : BTree (List (Nat × ElemTerm7)) := BTree.branch (BTree.branch (BTree.branch (BTree.leaf [(6, ElemTerm7.mono ⟨3, by decide⟩), (10, ElemTerm7.mono ⟨4, by decide⟩), (8, ElemTerm7.mono ⟨5, by decide⟩), (18, ElemTerm7.mono ⟨6, by decide⟩), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 0), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 36), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 40), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 88)]) (BTree.leaf [(2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 116), (10, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 124), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 0), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 10), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 26), (7, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 32), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 58), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 64)])) (BTree.branch (BTree.leaf [(9, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 120), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 20), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 112), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 44), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 96), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 100), (5, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 0), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 80)]) (BTree.branch (BTree.leaf [(1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 88), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 12), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 36), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 44), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 60), (10, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 0), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 17), (4, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 41)]) (BTree.leaf [(2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 65), (10, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 121), (4, ElemTerm7.cmi ⟨1, by decide⟩ ⟨3, by decide⟩ 4), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 8), (4, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 13), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 36), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 28), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 64)])))) (BTree.branch (BTree.branch (BTree.leaf [(4, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 0), (4, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 27), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 33), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 50), (8, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 0), (6, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 2), (3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 4), (5, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 5)]) (BTree.branch (BTree.leaf [(10, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 103), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 18), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 19), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 20), (7, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 64), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 65), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 68), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 69)]) (BTree.leaf [(12, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 87), (4, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 16), (4, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 18), (12, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 23), (14, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 32), (4, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 52), (10, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 55), (14, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 7)]))) (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 12), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 13), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 66), (11, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 72), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 73), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 74), (8, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 0), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 1)]) (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 8), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 10), (22, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 39), (10, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 40), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 42), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 45), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 47), (26, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 0)]) (BTree.leaf [(12, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 7), (14, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 31)]))))
theorem cert_dfz91_ok : checkBlindCert formTree_dfz91 form_dfz91 2 cert_dfz91 = true := by rfl

def form_bkl68 : List (Nat × Int) := [(1, 2), (2, 2), (3, 3), (4, 3), (5, 2), (6, 2), (7, -4), (11, 1), (21, 1), (38, 1), (56, -1), (64, 11), (65, -1), (66, -1), (67, -3), (68, -1), (69, -3), (70, -3), (71, 1), (76, 1), (82, 1), (97, 1)]
def formTree_bkl68 : BTree (List (Nat × Int)) := BTree.branch (BTree.branch (BTree.leaf [(1, 2), (2, 2), (3, 3), (4, 3)]) (BTree.branch (BTree.leaf [(5, 2), (6, 2), (7, -4), (11, 1)]) (BTree.leaf [(21, 1), (38, 1), (56, -1), (64, 11)]))) (BTree.branch (BTree.leaf [(65, -1), (66, -1), (67, -3), (68, -1)]) (BTree.branch (BTree.leaf [(69, -3), (70, -3), (71, 1), (76, 1)]) (BTree.leaf [(82, 1), (97, 1)])))
def cert_bkl68 : BTree (List (Nat × ElemTerm7)) := BTree.branch (BTree.branch (BTree.branch (BTree.leaf [(1, ElemTerm7.mono ⟨3, by decide⟩), (1, ElemTerm7.mono ⟨4, by decide⟩), (1, ElemTerm7.mono ⟨5, by decide⟩), (3, ElemTerm7.mono ⟨6, by decide⟩), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 64), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 124), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 2), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 64)]) (BTree.leaf [(3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 120), (5, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 0), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 2), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 12), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 20), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 38), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 60), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 62)])) (BTree.branch (BTree.leaf [(1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 0), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 1), (3, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 121), (3, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 0), (5, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 4), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 25), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 29), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 53)]) (BTree.leaf [(5, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 61), (9, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 0), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 27), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 33), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 57), (3, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 58), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 0), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 3)]))) (BTree.branch (BTree.branch (BTree.leaf [(1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 4), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 66), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 69), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 103), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 1), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 19), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 20), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 22)]) (BTree.leaf [(1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 64), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 87), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 16), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 23), (3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 39), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 52), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 6), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 7)])) (BTree.branch (BTree.leaf [(1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 9), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 13), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 72), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 74), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 0), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 4), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 37), (3, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 47)]) (BTree.leaf [(1, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 0), (2, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 6), (3, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 31)])))
theorem cert_bkl68_ok : checkBlindCert formTree_bkl68 form_bkl68 1 cert_bkl68 = true := by rfl

def form_bkl617 : List (Nat × Int) := [(1, 3), (2, 3), (3, 6), (4, 9), (7, -12), (11, 3), (12, -3), (18, -3), (21, 3), (33, -3), (38, 3), (56, 1), (64, 6), (67, -3), (69, -3), (70, -3), (71, 3), (76, 3), (82, 3), (97, 3)]
def formTree_bkl617 : BTree (List (Nat × Int)) := BTree.branch (BTree.branch (BTree.leaf [(1, 3), (2, 3), (3, 6), (4, 9)]) (BTree.leaf [(7, -12), (11, 3), (12, -3), (18, -3)])) (BTree.branch (BTree.leaf [(21, 3), (33, -3), (38, 3), (56, 1)]) (BTree.branch (BTree.leaf [(64, 6), (67, -3), (69, -3), (70, -3)]) (BTree.leaf [(71, 3), (76, 3), (82, 3), (97, 3)])))
def cert_bkl617 : BTree (List (Nat × ElemTerm7)) := BTree.branch (BTree.branch (BTree.branch (BTree.leaf [(8, ElemTerm7.mono ⟨3, by decide⟩), (8, ElemTerm7.mono ⟨4, by decide⟩), (8, ElemTerm7.mono ⟨5, by decide⟩), (18, ElemTerm7.mono ⟨6, by decide⟩), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 40), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 64), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 80), (6, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 124)]) (BTree.branch (BTree.leaf [(10, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 2), (6, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 10), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 32), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 64), (15, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 120), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 18), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 20), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 100)]) (BTree.leaf [(9, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 0), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 82), (6, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 94), (8, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 0), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 12), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 14), (8, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 20), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 34)]))) (BTree.branch (BTree.leaf [(3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 36), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 44), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 50), (5, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 60), (16, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 0), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 25), (3, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 57), (15, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 121)]) (BTree.branch (BTree.leaf [(4, ElemTerm7.cmi ⟨1, by decide⟩ ⟨3, by decide⟩ 68), (9, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 8), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 13), (5, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 109), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 1), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 64), (10, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 4), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 25)]) (BTree.leaf [(6, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 29), (5, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 32), (14, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 53), (8, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 0), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 34), (4, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 81), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 115), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 40)])))) (BTree.branch (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 73), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 107), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 67), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 75), (12, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 0), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 9), (3, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 16), (3, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 27)]) (BTree.branch (BTree.leaf [(11, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 33), (6, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 58), (11, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 0), (3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 4), (5, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 37), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 65), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 67), (6, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 103)]) (BTree.leaf [(4, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 1), (3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 18), (3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 19), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 20), (3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 21), (4, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 22), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 68), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 71)]))) (BTree.branch (BTree.branch (BTree.leaf [(6, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 87), (6, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 23), (9, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 32), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 35), (14, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 39), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 52), (8, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 55), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 6)]) (BTree.leaf [(6, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 7), (3, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 9), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 14), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 66), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 69), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 72), (3, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 74), (5, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 4)])) (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 8), (3, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 10), (6, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 37), (7, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 40), (3, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 42), (14, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 47), (16, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 0), (5, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 1)]) (BTree.leaf [(8, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 7), (11, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 31)]))))
theorem cert_bkl617_ok : checkBlindCert formTree_bkl617 form_bkl617 2 cert_bkl617 = true := by rfl

def form_ps_a : List (Nat × Int) := [(1, 2), (2, 1), (3, 3), (4, 2), (5, 2), (6, 3), (7, -4), (11, 1), (21, 1), (38, 1), (56, -1), (64, 11), (65, -1), (66, -1), (67, -3), (68, -1), (69, -3), (70, -3), (71, 1), (76, 1), (82, 1), (97, 1)]
def formTree_ps_a : BTree (List (Nat × Int)) := BTree.branch (BTree.branch (BTree.leaf [(1, 2), (2, 1), (3, 3), (4, 2)]) (BTree.branch (BTree.leaf [(5, 2), (6, 3), (7, -4), (11, 1)]) (BTree.leaf [(21, 1), (38, 1), (56, -1), (64, 11)]))) (BTree.branch (BTree.leaf [(65, -1), (66, -1), (67, -3), (68, -1)]) (BTree.branch (BTree.leaf [(69, -3), (70, -3), (71, 1), (76, 1)]) (BTree.leaf [(82, 1), (97, 1)])))
def cert_ps_a : BTree (List (Nat × ElemTerm7)) := BTree.branch (BTree.branch (BTree.branch (BTree.leaf [(1, ElemTerm7.mono ⟨3, by decide⟩), (1, ElemTerm7.mono ⟨4, by decide⟩), (1, ElemTerm7.mono ⟨5, by decide⟩), (3, ElemTerm7.mono ⟨6, by decide⟩), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 64), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 124), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 2), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 64)]) (BTree.leaf [(3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 120), (7, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 0), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 12), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 20), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 38), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 60), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 62), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 1)])) (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 121), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 0), (4, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 4), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 9), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 17), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 25), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 29), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 53)]) (BTree.leaf [(5, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 61), (8, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 0), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 27), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 33), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 57), (3, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 58), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 0), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 4)]))) (BTree.branch (BTree.branch (BTree.leaf [(1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 66), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 67), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 69), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 103), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 1), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 6), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 19), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 20)]) (BTree.leaf [(1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 64), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 87), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 1), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 16), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 23), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 39), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 52), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 7)])) (BTree.branch (BTree.leaf [(1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 9), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 13), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 14), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 72), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 74), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 0), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 1), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 4)]) (BTree.leaf [(1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 37), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 47), (1, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 0), (1, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 6), (4, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 31)])))
theorem cert_ps_a_ok : checkBlindCert formTree_ps_a form_ps_a 1 cert_ps_a = true := by rfl

def form_ps_b : List (Nat × Int) := [(1, 6), (2, 3), (3, 3), (4, 6), (6, 3), (7, -12), (11, 3), (12, -3), (18, -3), (21, 3), (33, -3), (38, 3), (56, 1), (64, 6), (67, -3), (69, -3), (70, -3), (71, 3), (76, 3), (82, 3), (97, 3)]
def formTree_ps_b : BTree (List (Nat × Int)) := BTree.branch (BTree.branch (BTree.leaf [(1, 6), (2, 3), (3, 3), (4, 6)]) (BTree.branch (BTree.leaf [(6, 3), (7, -12), (11, 3), (12, -3)]) (BTree.leaf [(18, -3), (21, 3), (33, -3), (38, 3)]))) (BTree.branch (BTree.leaf [(56, 1), (64, 6), (67, -3), (69, -3)]) (BTree.branch (BTree.leaf [(70, -3), (71, 3), (76, 3), (82, 3)]) (BTree.leaf [(97, 3)])))
def cert_ps_b : BTree (List (Nat × ElemTerm7)) := BTree.branch (BTree.branch (BTree.branch (BTree.leaf [(16, ElemTerm7.mono ⟨3, by decide⟩), (16, ElemTerm7.mono ⟨4, by decide⟩), (16, ElemTerm7.mono ⟨5, by decide⟩), (36, ElemTerm7.mono ⟨6, by decide⟩), (6, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 4), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 8), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 36), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 40)]) (BTree.branch (BTree.leaf [(10, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 64), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 88), (24, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 124), (12, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 2), (15, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 10), (7, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 32), (10, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 64), (28, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 120)]) (BTree.leaf [(7, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 20), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 54), (8, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 100), (12, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 0), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 82), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 84), (12, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 94), (23, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 0)]))) (BTree.branch (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 12), (7, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 14), (7, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 20), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 34), (8, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 36), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 38), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 44), (6, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 50)]) (BTree.leaf [(5, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 54), (8, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 60), (22, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 0), (6, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 41), (20, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 121), (8, ElemTerm7.cmi ⟨1, by decide⟩ ⟨3, by decide⟩ 68), (13, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 8), (8, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 13)])) (BTree.branch (BTree.leaf [(3, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 65), (8, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 109), (8, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 64), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 0), (20, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 4), (6, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 17), (8, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 25), (3, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 29)]) (BTree.leaf [(11, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 32), (22, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 53), (19, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 0), (8, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 34), (3, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 81), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 115), (6, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 43), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 107)])))) (BTree.branch (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 72), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 74), (5, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 75), (25, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 0), (14, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 27), (12, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 33), (6, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 50), (4, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 57)]) (BTree.branch (BTree.leaf [(11, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 58), (16, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 0), (11, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 4), (6, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 5), (4, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 37), (5, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 67), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 102), (13, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 103)]) (BTree.leaf [(5, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 1), (12, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 18), (6, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 19), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 20), (8, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 21), (4, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 22), (3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 64), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 69)]))) (BTree.branch (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 71), (12, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 87), (12, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 23), (19, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 32), (3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 35), (46, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 55), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 4), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 6)]) (BTree.leaf [(12, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 7), (8, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 9), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 12), (8, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 14), (16, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 66), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 72), (6, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 1), (3, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 4)])) (BTree.branch (BTree.leaf [(3, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 8), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 10), (10, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 37), (30, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 39), (16, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 40), (11, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 42), (41, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 0), (18, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 7)]) (BTree.leaf [(21, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 31)]))))
theorem cert_ps_b_ok : checkBlindCert formTree_ps_b form_ps_b 4 cert_ps_b = true := by rfl

def form_la2 : List (Nat × Int) := [(1, 3), (2, 3), (3, -1), (4, 3), (5, -1), (6, -1), (7, -6), (11, 1), (21, 1), (38, 1), (56, -1), (64, 2), (65, -1), (66, -1), (68, -1), (71, 3), (76, 1), (82, 1), (97, 1)]
def formTree_la2 : BTree (List (Nat × Int)) := BTree.branch (BTree.branch (BTree.leaf [(1, 3), (2, 3), (3, -1), (4, 3)]) (BTree.leaf [(5, -1), (6, -1), (7, -6), (11, 1)])) (BTree.branch (BTree.leaf [(21, 1), (38, 1), (56, -1), (64, 2)]) (BTree.branch (BTree.leaf [(65, -1), (66, -1), (68, -1), (71, 3)]) (BTree.leaf [(76, 1), (82, 1), (97, 1)])))
def cert_la2 : BTree (List (Nat × ElemTerm7)) := BTree.branch (BTree.branch (BTree.leaf [(1, ElemTerm7.mono ⟨3, by decide⟩), (1, ElemTerm7.mono ⟨4, by decide⟩), (1, ElemTerm7.mono ⟨5, by decide⟩), (5, ElemTerm7.mono ⟨6, by decide⟩), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 0), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 28), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 36), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 124)]) (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 2), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 32), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 88), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 120), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 0), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 12), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 20), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 62)]) (BTree.leaf [(3, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 0), (3, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 121), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 29), (2, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 53), (3, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 0), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 33), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 0), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 3)]))) (BTree.branch (BTree.branch (BTree.leaf [(1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 4), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 5), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 66), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 103), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 19), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 20), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 64), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 87)]) (BTree.leaf [(1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 16), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 20), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 23), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 32), (1, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 52), (3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 55), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 7), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 13)])) (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 72), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 74), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 0), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 4), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 13), (1, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 37), (3, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 39), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 40)]) (BTree.leaf [(4, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 0), (2, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 7), (1, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 21), (3, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 31)])))
theorem cert_la2_ok : checkBlindCert formTree_la2 form_la2 1 cert_la2 = true := by rfl

def form_lb2 : List (Nat × Int) := [(1, 9), (2, 9), (4, 9), (7, -12), (11, 3), (12, -3), (18, -3), (21, 3), (33, -3), (38, 3), (56, 1), (64, 6), (67, -3), (69, -3), (70, -3), (71, 3), (76, 3), (82, 3), (97, 3)]
def formTree_lb2 : BTree (List (Nat × Int)) := BTree.branch (BTree.branch (BTree.leaf [(1, 9), (2, 9), (4, 9), (7, -12)]) (BTree.leaf [(11, 3), (12, -3), (18, -3), (21, 3)])) (BTree.branch (BTree.leaf [(33, -3), (38, 3), (56, 1), (64, 6)]) (BTree.branch (BTree.leaf [(67, -3), (69, -3), (70, -3), (71, 3)]) (BTree.leaf [(76, 3), (82, 3), (97, 3)])))
def cert_lb2 : BTree (List (Nat × ElemTerm7)) := BTree.branch (BTree.branch (BTree.branch (BTree.leaf [(60, ElemTerm7.mono ⟨3, by decide⟩), (60, ElemTerm7.mono ⟨4, by decide⟩), (60, ElemTerm7.mono ⟨5, by decide⟩), (135, ElemTerm7.mono ⟨6, by decide⟩), (38, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 4), (22, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 8), (22, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 36), (45, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 64)]) (BTree.branch (BTree.leaf [(2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 80), (141, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 124), (55, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 10), (7, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 26), (47, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 32), (38, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 64), (123, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 120), (22, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 0)]) (BTree.leaf [(2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 18), (6, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 20), (12, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 10), (18, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 100), (73, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 0), (7, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 82), (40, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 94), (71, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 0)]))) (BTree.branch (BTree.branch (BTree.leaf [(17, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 12), (25, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 14), (26, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 20), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 36), (41, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 38), (13, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 44), (38, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 50), (5, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 54)]) (BTree.leaf [(31, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 60), (128, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 0), (7, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 57), (135, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 121), (30, ElemTerm7.cmi ⟨1, by decide⟩ ⟨3, by decide⟩ 68), (52, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 8), (30, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 13), (13, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 108)])) (BTree.branch (BTree.leaf [(25, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 109), (3, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 28), (12, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 64), (15, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 68), (7, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 0), (116, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 4), (5, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 17), (26, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 25)]) (BTree.leaf [(36, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 29), (38, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 32), (41, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 53), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 60), (63, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 0), (38, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 34), (19, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 81), (13, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 40)])))) (BTree.branch (BTree.branch (BTree.leaf [(17, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 73), (22, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 0), (3, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 24), (5, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 74), (135, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 0), (2, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 8), (5, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 26), (26, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 27)]) (BTree.branch (BTree.leaf [(45, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 33), (8, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 42), (5, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 50), (12, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 57), (32, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 58), (62, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 0), (33, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 4), (38, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 5)]) (BTree.leaf [(17, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 65), (60, ElemTerm7.cmi ⟨3, by decide⟩ ⟨4, by decide⟩ 103), (26, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 1), (43, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 18), (7, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 19), (27, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 20), (25, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 21), (25, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 71)]))) (BTree.branch (BTree.branch (BTree.leaf [(57, ElemTerm7.cmi ⟨3, by decide⟩ ⟨5, by decide⟩ 87), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 16), (57, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 23), (57, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 32), (7, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 37), (27, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 52), (150, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 55), (57, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 7)]) (BTree.leaf [(26, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 9), (25, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 13), (30, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 14), (50, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 66), (7, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 69), (13, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 72), (2, ElemTerm7.cmi ⟨4, by decide⟩ ⟨5, by decide⟩ 74), (5, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 1)])) (BTree.branch (BTree.leaf [(26, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 4), (11, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 8), (7, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 10), (16, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 37), (161, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 39), (44, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 40), (30, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 42), (107, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 0)]) (BTree.leaf [(26, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 6), (85, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 7), (82, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 31)]))))
theorem cert_lb2_ok : checkBlindCert formTree_lb2 form_lb2 15 cert_lb2 = true := by rfl

def form_pm23_x4 : List (Nat × Int) := [(1, 1), (2, 1), (3, 4), (4, 1), (5, 4), (6, 4), (7, -4), (8, 4), (11, 4), (12, -4), (16, 4), (18, -4), (21, 4), (32, 4), (33, -4), (38, 4), (56, 4), (64, 36), (67, -4), (69, -4), (70, -4), (71, 4), (72, -4), (75, -4), (76, 4), (80, -4), (82, 4), (85, -4), (96, -4), (97, 4), (102, -4), (120, -4)]
def formTree_pm23_x4 : BTree (List (Nat × Int)) := BTree.branch (BTree.branch (BTree.branch (BTree.leaf [(1, 1), (2, 1), (3, 4), (4, 1)]) (BTree.leaf [(5, 4), (6, 4), (7, -4), (8, 4)])) (BTree.branch (BTree.leaf [(11, 4), (12, -4), (16, 4), (18, -4)]) (BTree.leaf [(21, 4), (32, 4), (33, -4), (38, 4)]))) (BTree.branch (BTree.branch (BTree.leaf [(56, 4), (64, 36), (67, -4), (69, -4)]) (BTree.leaf [(70, -4), (71, 4), (72, -4), (75, -4)])) (BTree.branch (BTree.leaf [(76, 4), (80, -4), (82, 4), (85, -4)]) (BTree.leaf [(96, -4), (97, 4), (102, -4), (120, -4)])))
def cert_pm23_x4 : BTree (List (Nat × ElemTerm7)) := BTree.branch (BTree.branch (BTree.branch (BTree.leaf [(1, ElemTerm7.mono ⟨0, by decide⟩), (1, ElemTerm7.mono ⟨1, by decide⟩), (1, ElemTerm7.mono ⟨2, by decide⟩), (12, ElemTerm7.mono ⟨6, by decide⟩), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 64), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨1, by decide⟩ 124), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 10), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 32)]) (BTree.leaf [(1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 64), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨2, by decide⟩ 120), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨3, by decide⟩ 116), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨4, by decide⟩ 100), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨5, by decide⟩ 0), (7, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 0), (5, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 2), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 12)])) (BTree.branch (BTree.leaf [(1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 14), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 20), (5, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 34), (2, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 36), (1, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 44), (3, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 46), (7, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 60), (4, ElemTerm7.cmi ⟨0, by decide⟩ ⟨6, by decide⟩ 62)]) (BTree.branch (BTree.leaf [(1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 0), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 1), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 32), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨2, by decide⟩ 121), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨3, by decide⟩ 37), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨3, by decide⟩ 68), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 108), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨4, by decide⟩ 109)]) (BTree.leaf [(1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 1), (1, ElemTerm7.cmi ⟨1, by decide⟩ ⟨5, by decide⟩ 8), (6, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 0), (9, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 4), (4, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 25), (3, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 29), (5, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 32), (4, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 53)])))) (BTree.branch (BTree.branch (BTree.leaf [(11, ElemTerm7.cmi ⟨1, by decide⟩ ⟨6, by decide⟩ 61), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 0), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨3, by decide⟩ 34), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 40), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨4, by decide⟩ 107), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 67), (1, ElemTerm7.cmi ⟨2, by decide⟩ ⟨5, by decide⟩ 75), (13, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 0)]) (BTree.leaf [(3, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 1), (4, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 26), (4, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 27), (6, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 33), (4, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 42), (4, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 57), (4, ElemTerm7.cmi ⟨2, by decide⟩ ⟨6, by decide⟩ 58), (4, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 0)])) (BTree.branch (BTree.leaf [(3, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 3), (4, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 18), (7, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 32), (2, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 37), (8, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 39), (4, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 52), (8, ElemTerm7.cmi ⟨3, by decide⟩ ⟨6, by decide⟩ 55), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 0)]) (BTree.branch (BTree.leaf [(4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 4), (3, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 13), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 35), (4, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 37), (7, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 40), (14, ElemTerm7.cmi ⟨4, by decide⟩ ⟨6, by decide⟩ 47), (16, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 0), (2, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 1)]) (BTree.leaf [(4, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 6), (7, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 7), (11, ElemTerm7.cmi ⟨5, by decide⟩ ⟨6, by decide⟩ 31)]))))
theorem cert_pm23_x4_ok : checkBlindCert formTree_pm23_x4 form_pm23_x4 1 cert_pm23_x4 = true := by rfl


theorem blind_dfz65 (h : Polymatroid 7) (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 form_dfz65 (h.relabel σ).val :=
  blind_of_check formTree_dfz65 form_dfz65 46 (by decide) cert_dfz65 cert_dfz65_ok h hsd σ

theorem eval_dfz65_fano_nonfano :
    evalSparseInt7 form_dfz65 rFanoBVec = -1 ∧ evalSparseInt7 form_dfz65 rNonFanoBVec = 2 := by decide

theorem blind_dfz91 (h : Polymatroid 7) (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 form_dfz91 (h.relabel σ).val :=
  blind_of_check formTree_dfz91 form_dfz91 2 (by decide) cert_dfz91 cert_dfz91_ok h hsd σ

theorem eval_dfz91_fano_nonfano :
    evalSparseInt7 form_dfz91 rFanoBVec = 0 ∧ evalSparseInt7 form_dfz91 rNonFanoBVec = -1 := by decide

theorem blind_bkl68 (h : Polymatroid 7) (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 form_bkl68 (h.relabel σ).val :=
  blind_of_check formTree_bkl68 form_bkl68 1 (by decide) cert_bkl68 cert_bkl68_ok h hsd σ

theorem eval_bkl68_fano_nonfano :
    evalSparseInt7 form_bkl68 rFanoBVec = 0 ∧ evalSparseInt7 form_bkl68 rNonFanoBVec = -1 := by decide

theorem blind_bkl617 (h : Polymatroid 7) (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 form_bkl617 (h.relabel σ).val :=
  blind_of_check formTree_bkl617 form_bkl617 2 (by decide) cert_bkl617 cert_bkl617_ok h hsd σ

theorem eval_bkl617_fano_nonfano :
    evalSparseInt7 form_bkl617 rFanoBVec = -1 ∧ evalSparseInt7 form_bkl617 rNonFanoBVec = 0 := by decide

theorem blind_ps_a (h : Polymatroid 7) (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 form_ps_a (h.relabel σ).val :=
  blind_of_check formTree_ps_a form_ps_a 1 (by decide) cert_ps_a cert_ps_a_ok h hsd σ

theorem eval_ps_a_fano_nonfano :
    evalSparseInt7 form_ps_a rFanoBVec = 0 ∧ evalSparseInt7 form_ps_a rNonFanoBVec = -1 := by decide

theorem blind_ps_b (h : Polymatroid 7) (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 form_ps_b (h.relabel σ).val :=
  blind_of_check formTree_ps_b form_ps_b 4 (by decide) cert_ps_b cert_ps_b_ok h hsd σ

theorem eval_ps_b_fano_nonfano :
    evalSparseInt7 form_ps_b rFanoBVec = -1 ∧ evalSparseInt7 form_ps_b rNonFanoBVec = 0 := by decide

theorem blind_la2 (h : Polymatroid 7) (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 form_la2 (h.relabel σ).val :=
  blind_of_check formTree_la2 form_la2 1 (by decide) cert_la2 cert_la2_ok h hsd σ

theorem eval_la2_fano_nonfano :
    evalSparseInt7 form_la2 rFanoBVec = 0 ∧ evalSparseInt7 form_la2 rNonFanoBVec = -1 := by decide

theorem blind_lb2 (h : Polymatroid 7) (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 form_lb2 (h.relabel σ).val :=
  blind_of_check formTree_lb2 form_lb2 15 (by decide) cert_lb2 cert_lb2_ok h hsd σ

theorem eval_lb2_fano_nonfano :
    evalSparseInt7 form_lb2 rFanoBVec = -1 ∧ evalSparseInt7 form_lb2 rNonFanoBVec = 0 := by decide

theorem blind_pm23_x4 (h : Polymatroid 7) (hsd : h.IsSelfDual) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 form_pm23_x4 (h.relabel σ).val :=
  blind_of_check formTree_pm23_x4 form_pm23_x4 1 (by decide) cert_pm23_x4 cert_pm23_x4_ok h hsd σ

theorem eval_pm23_x4_fano_nonfano :
    evalSparseInt7 form_pm23_x4 rFanoBVec = -1 ∧ evalSparseInt7 form_pm23_x4 rNonFanoBVec = 3 := by decide


/-- M1 Proposition 3 (Complete): all nine seven-variable characteristic-dependent inequalities
are simultaneously nonnegative on every self-dual seven-variable polymatroid in all `5,040`
relabelings (and hence on the lift of every pure six-party quantum state). -/
theorem prop3_nine_inequalities_blind (h : Polymatroid 7) (hsd : h.IsSelfDual)
    (σ : Equiv.Perm (Fin 7)) :
    0 ≤ evalSparse7 form_dfz65 (h.relabel σ).val ∧
    0 ≤ evalSparse7 form_dfz91 (h.relabel σ).val ∧
    0 ≤ evalSparse7 form_bkl68 (h.relabel σ).val ∧
    0 ≤ evalSparse7 form_bkl617 (h.relabel σ).val ∧
    0 ≤ evalSparse7 form_ps_a (h.relabel σ).val ∧
    0 ≤ evalSparse7 form_ps_b (h.relabel σ).val ∧
    0 ≤ evalSparse7 form_la2 (h.relabel σ).val ∧
    0 ≤ evalSparse7 form_lb2 (h.relabel σ).val ∧
    0 ≤ evalSparse7 form_pm23_x4 (h.relabel σ).val :=
  ⟨blind_dfz65 h hsd σ, blind_dfz91 h hsd σ, blind_bkl68 h hsd σ, blind_bkl617 h hsd σ, blind_ps_a h hsd σ, blind_ps_b h hsd σ, blind_la2 h hsd σ, blind_lb2 h hsd σ, blind_pm23_x4 h hsd σ⟩

end M1Lean
