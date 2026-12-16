module

public import M1Lean.Polymatroid
public import M1Lean.Blindness
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Five-Party Stabilizer Entropy Cone Separation (M1 Theorem 5)

Fast pure-kernel verification (`BVec 5` depth-5 binary tries + literal sparse lists,
zero `native_decide`, zero `sorry`) of M1 Theorem 5 (`Stab_5 ⊂≠ QLR_5`).
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

/-- Fast lookup `2^k` for `k < 6` without bitwise shifts. -/
def pow26 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | _ => 32

/-- Map a nonempty proper 6-bit mask `m ∈ [1, 62]` to its pure-symmetric coordinate in `0..30`. -/
def mask6ToCoord (m : Nat) : Nat :=
  (if m < 32 then m else 63 - m) - 1

/-- Apply a 6-tuple permutation `(p0,p1,p2,p3,p4,p5)` to a 6-bit mask `m ∈ [1, 31]`. -/
def permMask6T (p : Nat × Nat × Nat × Nat × Nat × Nat) (m : Nat) : Nat :=
  (if m % 2 == 1 then pow26 p.1 else 0) +
  (if (m / 2) % 2 == 1 then pow26 p.2.1 else 0) +
  (if (m / 4) % 2 == 1 then pow26 p.2.2.1 else 0) +
  (if (m / 8) % 2 == 1 then pow26 p.2.2.2.1 else 0) +
  (if (m / 16) % 2 == 1 then pow26 p.2.2.2.2.1 else 0)

/-- The 31 `QLR_5` facet classes stored as literal sparse `(coord, coeff)` lists. -/
def qlr5Sparse : List (List (Nat × Int)) := [
  [(0, -3), (1, -1), (2, 2), (4, -2), (6, 2), (8, 1), (9, -1), (14, -2), (16, 2), (17, 1), (18, -1), (20, 1), (21, -1), (24, -1), (25, 1), (27, -1), (28, 1), (29, 2)],
  [(0, -2), (1, -2), (2, 1), (4, -1), (6, 1), (8, 1), (9, 1), (14, -1), (16, 1), (17, 1), (22, -1), (24, -1), (27, -2), (28, 2), (29, 2)],
  [(0, -2), (1, -2), (2, 2), (6, -1), (8, 1), (9, 1), (10, -1), (16, 1), (17, 1), (18, -1), (27, -1), (28, 1), (29, 1)],
  [(0, -2), (1, -1), (2, 1), (4, -2), (6, 1), (8, 1), (12, 1), (14, -1), (16, 1), (20, 1), (22, -1), (24, -1), (25, 1), (27, -2), (28, 1), (29, 2)],
  [(0, -2), (1, -1), (2, 2), (3, -1), (4, 2), (5, -1), (14, -1), (16, 1), (17, 1), (18, -1), (19, 1), (20, -1), (25, -1), (26, 1), (27, -1), (28, 1), (29, 1)],
  [(0, -2), (1, -1), (2, 2), (4, -1), (6, 1), (8, 1), (9, -1), (14, -1), (16, 1), (17, 1), (18, -1), (24, -1), (25, 1), (27, -1), (28, 1), (29, 1)],
  [(0, -2), (1, -1), (2, 2), (5, -1), (6, 1), (8, 1), (9, -1), (14, -1), (16, 1), (17, 1), (18, -1), (27, -1), (28, 1), (29, 1)],
  [(0, -2), (2, -3), (6, 1), (8, 1), (10, 2), (11, -1), (12, 1), (14, -1), (16, 1), (18, 2), (19, -1), (20, 1), (22, -1), (24, -1), (25, -2), (27, 2), (28, -1), (29, 2)],
  [(0, -2), (2, -2), (4, 1), (5, -1), (6, 1), (8, 1), (10, 1), (12, -1), (16, 1), (18, 1), (20, -1), (23, -2), (24, 1), (26, -1), (27, 2), (29, 1)],
  [(0, -1), (1, -1), (3, -1), (4, 1), (5, 1), (14, -1), (16, 1), (17, 1), (18, -1), (24, -1), (25, -1), (26, 1), (28, 1), (29, 1)],
  [(0, -1), (1, -1), (4, -1), (6, 1), (10, 1), (14, -1), (16, 1), (17, 1), (18, -1), (21, -1), (23, -1), (24, 1), (25, 1), (26, -1), (28, 1), (29, 1)],
  [(0, -1), (1, -1), (2, 1), (3, -1), (4, 1), (5, 1), (6, -1), (14, -1), (17, 1), (19, 1), (21, -1), (25, -1), (26, 1), (29, 1)],
  [(0, -1), (1, -1), (2, 1), (4, -1), (5, -1), (6, 1), (10, -1), (14, -1), (17, 1), (20, 1), (24, 1), (29, 1)],
  [(0, -1), (1, -1), (2, 1), (4, -1), (5, -1), (6, 1), (10, -1), (14, -1), (17, 1), (20, 1), (21, 1), (22, -1), (24, 1), (27, -1), (28, 1), (29, 1)],
  [(0, -1), (1, -1), (2, 1), (4, -1), (6, 1), (9, -1), (10, 1), (14, -1), (17, 1), (20, 1), (21, -1), (24, 1), (26, -1), (27, -1), (28, 1), (29, 1)],
  [(0, -1), (1, -1), (2, 1), (4, -1), (6, 1), (14, -1), (16, 1), (24, -1), (25, 1), (27, -1), (28, 1), (29, 1)],
  [(0, -1), (1, -1), (2, 1), (6, -1), (24, 1), (25, 1), (26, -1), (27, -1), (28, 1), (29, 1)],
  [(0, -1), (1, -1), (2, 1), (14, -1), (16, 1), (17, 1), (18, -1), (27, -1), (28, 1), (29, 1)],
  [(0, -1), (2, -2), (6, 1), (10, 1), (11, -2), (12, 2), (14, -1), (18, 2), (20, 1), (21, -1), (24, 1), (25, -1), (27, 1), (28, -2), (29, 1)],
  [(0, -1), (2, -2), (6, 1), (10, 1), (11, -1), (12, 1), (14, -1), (16, 1), (17, -1), (18, 2), (20, -1), (21, -1), (25, 1), (26, -1), (27, 1), (29, 1)],
  [(0, -1), (2, -1), (6, -1), (10, 1), (11, -1), (12, 1), (18, 1), (19, -1), (20, 1), (24, 1), (25, -1), (27, 2), (28, -2), (29, 1)],
  [(0, -1), (2, -1), (10, 1), (11, -1), (12, 1), (14, -1), (16, 1), (17, -1), (18, 1), (20, -1), (27, 1), (29, 1)],
  [(0, -1), (5, -1), (6, 1), (14, -1), (16, 1), (21, 1), (22, -1), (23, -1), (24, 1), (29, 1)],
  [(0, -1), (13, -1), (16, 1), (29, 1)],
  [(2, -2), (4, -2), (5, -1), (6, 2), (10, 1), (12, 1), (14, -1), (18, 1), (20, 1), (22, -1), (23, -1), (25, 1), (27, 1)],
  [(2, -2), (4, -1), (6, 2), (8, -1), (10, 2), (12, -1), (13, -1), (18, 1), (19, -1), (20, 1), (21, 1), (22, -1), (23, -1), (24, 1), (25, 1), (26, -1), (27, 1)],
  [(2, -1), (4, -1), (8, -1), (10, 1), (12, 1), (13, -1), (17, -1), (18, 1), (19, -1), (20, 1), (21, 1), (22, -1), (25, 1), (27, 1)],
  [(2, -1), (4, -1), (6, 1), (8, -1), (10, 1), (12, 1), (13, -1), (14, -1), (17, -1), (18, 1), (21, 1), (24, 1), (25, 1), (26, -1)],
  [(2, -1), (4, -1), (6, 1), (13, -1), (18, 1), (20, 1), (22, -1), (23, -1), (25, 1), (27, 1)],
  [(2, -1), (11, -1), (18, 1), (27, 1)],
  [(14, -1), (15, 1), (30, 1)]
]

/-- Lookup the `ci`-th sparse `QLR_5` facet class. -/
def qlr5ClassSparse (ci : Fin 31) : List (Nat × Int) :=
  qlr5Sparse.getD ci.val []

/-- Witness extreme ray `r` (M1 Table S1) stored as a depth-5 binary trie `BVec 5`. -/
def witnessRBVec : BVec 5 := BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 4)) (BVec.node (BVec.leaf 4) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 4) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 4) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 2))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 2) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 4))) (BVec.node (BVec.node (BVec.leaf 3) (BVec.leaf 3)) (BVec.node (BVec.leaf 3) (BVec.leaf 3)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 3)) (BVec.node (BVec.leaf 2) (BVec.leaf 3))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 3)) (BVec.node (BVec.leaf 2) (BVec.leaf 0)))))

/-- Real-valued version of `witnessR` on `Fin 31`. -/
def witnessRReal (j : Fin 31) : ℝ := (BVec.get witnessRBVec j.val : ℝ)

/-- Convert `p : Equiv.Perm (Fin 6)` into a 6-tuple of `Nat`. -/
def permToTuple6 (p : Equiv.Perm (Fin 6)) : Nat × Nat × Nat × Nat × Nat × Nat :=
  ((p 0).val, (p 1).val, (p 2).val, (p 3).val, (p 4).val, (p 5).val)

/-- Evaluate a sparse class `sp` under permutation `p` on a real vector `x : Fin 31 → ℝ`. -/
def evalSparseQLR5 (sp : List (Nat × Int)) (p : Nat × Nat × Nat × Nat × Nat × Nat)
    (x : Fin 31 → ℝ) : ℝ :=
  (sp.map fun (j, c) =>
    (c : ℝ) * x ⟨mask6ToCoord (permMask6T p (j + 1)) % 31, Nat.mod_lt _ (by decide)⟩).sum

/-- Evaluate `QLR_5` facet class `ci` permuted by `p : Equiv.Perm (Fin 6)` on `x : Fin 31 → ℝ`. -/
def evalQLR5Facet (ci : Fin 31) (p : Equiv.Perm (Fin 6)) (x : Fin 31 → ℝ) : ℝ :=
  evalSparseQLR5 (qlr5ClassSparse ci) (permToTuple6 p) x

/-- Membership in `QLR_5` (all `S_6`-images of all 31 facet classes are nonnegative). -/
def InQLR5 (x : Fin 31 → ℝ) : Prop :=
  ∀ (ci : Fin 31) (p : Equiv.Perm (Fin 6)), 0 ≤ evalQLR5Facet ci p x

/-- Lookup the permuted `witnessR` entry at coordinate `j ∈ 0..30` directly. -/
def rPermAt (p : Nat × Nat × Nat × Nat × Nat × Nat) (j : Nat) : Int :=
  BVec.get witnessRBVec (mask6ToCoord (permMask6T p (j + 1)))

def intNonnegB : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

private theorem intNonnegB_sound {z : Int} (h : intNonnegB z = true) : 0 ≤ z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => simp [intNonnegB] at h

/-- Flat 6-bit mask lookup for `witnessR` (20 of 31 entries equal 3). -/
def rByMask6 (m : Nat) : Int :=
  if m == 1 || m == 2 || m == 12 || m == 16 || m == 31 || m == 32 || m == 47 || m == 51 || m == 61 || m == 62 then 2
  else if m == 4 || m == 8 || m == 55 || m == 59 then 1
  else if m == 7 || m == 11 || m == 13 || m == 21 || m == 26 || m == 37 || m == 42 || m == 50 || m == 52 || m == 56 then 4
  else 3

private theorem rByMask6_eq_rPermAt (p : Nat × Nat × Nat × Nat × Nat × Nat) (j : Nat)
    (h1 : 1 ≤ permMask6T p (j + 1)) (h2 : permMask6T p (j + 1) ≤ 62) :
    rByMask6 (permMask6T p (j + 1)) = rPermAt p j := by
  have hall : ∀ m : Fin 63, 1 ≤ m.val → rByMask6 m.val = BVec.get witnessRBVec (mask6ToCoord m.val) := by decide
  exact hall ⟨permMask6T p (j + 1), by omega⟩ h1

/-- Non-indexed 31-entry vector for O(1) kernel projection. -/
structure RVec31 where
  (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
   x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : Int)

def mkRVec31 (p : Nat × Nat × Nat × Nat × Nat × Nat) : RVec31 :=
  {
    x0 := rByMask6 (permMask6T p 1)
    x1 := rByMask6 (permMask6T p 2)
    x2 := rByMask6 (permMask6T p 3)
    x3 := rByMask6 (permMask6T p 4)
    x4 := rByMask6 (permMask6T p 5)
    x5 := rByMask6 (permMask6T p 6)
    x6 := rByMask6 (permMask6T p 7)
    x7 := rByMask6 (permMask6T p 8)
    x8 := rByMask6 (permMask6T p 9)
    x9 := rByMask6 (permMask6T p 10)
    x10 := rByMask6 (permMask6T p 11)
    x11 := rByMask6 (permMask6T p 12)
    x12 := rByMask6 (permMask6T p 13)
    x13 := rByMask6 (permMask6T p 14)
    x14 := rByMask6 (permMask6T p 15)
    x15 := rByMask6 (permMask6T p 16)
    x16 := rByMask6 (permMask6T p 17)
    x17 := rByMask6 (permMask6T p 18)
    x18 := rByMask6 (permMask6T p 19)
    x19 := rByMask6 (permMask6T p 20)
    x20 := rByMask6 (permMask6T p 21)
    x21 := rByMask6 (permMask6T p 22)
    x22 := rByMask6 (permMask6T p 23)
    x23 := rByMask6 (permMask6T p 24)
    x24 := rByMask6 (permMask6T p 25)
    x25 := rByMask6 (permMask6T p 26)
    x26 := rByMask6 (permMask6T p 27)
    x27 := rByMask6 (permMask6T p 28)
    x28 := rByMask6 (permMask6T p 29)
    x29 := rByMask6 (permMask6T p 30)
    x30 := rByMask6 (permMask6T p 31)
  }

def evalFacetAt (v : RVec31) (ci : Fin 31) : Bool :=
  match ci.val with
  | 0 => intNonnegB ((((((((((((((((((0 + (-3) * v.x0) + (-1) * v.x1) + (2) * v.x2) + (-2) * v.x4) + (2) * v.x6) + (1) * v.x8) + (-1) * v.x9) + (-2) * v.x14) + (2) * v.x16) + (1) * v.x17) + (-1) * v.x18) + (1) * v.x20) + (-1) * v.x21) + (-1) * v.x24) + (1) * v.x25) + (-1) * v.x27) + (1) * v.x28) + (2) * v.x29)
  | 1 => intNonnegB (((((((((((((((0 + (-2) * v.x0) + (-2) * v.x1) + (1) * v.x2) + (-1) * v.x4) + (1) * v.x6) + (1) * v.x8) + (1) * v.x9) + (-1) * v.x14) + (1) * v.x16) + (1) * v.x17) + (-1) * v.x22) + (-1) * v.x24) + (-2) * v.x27) + (2) * v.x28) + (2) * v.x29)
  | 2 => intNonnegB (((((((((((((0 + (-2) * v.x0) + (-2) * v.x1) + (2) * v.x2) + (-1) * v.x6) + (1) * v.x8) + (1) * v.x9) + (-1) * v.x10) + (1) * v.x16) + (1) * v.x17) + (-1) * v.x18) + (-1) * v.x27) + (1) * v.x28) + (1) * v.x29)
  | 3 => intNonnegB ((((((((((((((((0 + (-2) * v.x0) + (-1) * v.x1) + (1) * v.x2) + (-2) * v.x4) + (1) * v.x6) + (1) * v.x8) + (1) * v.x12) + (-1) * v.x14) + (1) * v.x16) + (1) * v.x20) + (-1) * v.x22) + (-1) * v.x24) + (1) * v.x25) + (-2) * v.x27) + (1) * v.x28) + (2) * v.x29)
  | 4 => intNonnegB (((((((((((((((((0 + (-2) * v.x0) + (-1) * v.x1) + (2) * v.x2) + (-1) * v.x3) + (2) * v.x4) + (-1) * v.x5) + (-1) * v.x14) + (1) * v.x16) + (1) * v.x17) + (-1) * v.x18) + (1) * v.x19) + (-1) * v.x20) + (-1) * v.x25) + (1) * v.x26) + (-1) * v.x27) + (1) * v.x28) + (1) * v.x29)
  | 5 => intNonnegB ((((((((((((((((0 + (-2) * v.x0) + (-1) * v.x1) + (2) * v.x2) + (-1) * v.x4) + (1) * v.x6) + (1) * v.x8) + (-1) * v.x9) + (-1) * v.x14) + (1) * v.x16) + (1) * v.x17) + (-1) * v.x18) + (-1) * v.x24) + (1) * v.x25) + (-1) * v.x27) + (1) * v.x28) + (1) * v.x29)
  | 6 => intNonnegB ((((((((((((((0 + (-2) * v.x0) + (-1) * v.x1) + (2) * v.x2) + (-1) * v.x5) + (1) * v.x6) + (1) * v.x8) + (-1) * v.x9) + (-1) * v.x14) + (1) * v.x16) + (1) * v.x17) + (-1) * v.x18) + (-1) * v.x27) + (1) * v.x28) + (1) * v.x29)
  | 7 => intNonnegB ((((((((((((((((((0 + (-2) * v.x0) + (-3) * v.x2) + (1) * v.x6) + (1) * v.x8) + (2) * v.x10) + (-1) * v.x11) + (1) * v.x12) + (-1) * v.x14) + (1) * v.x16) + (2) * v.x18) + (-1) * v.x19) + (1) * v.x20) + (-1) * v.x22) + (-1) * v.x24) + (-2) * v.x25) + (2) * v.x27) + (-1) * v.x28) + (2) * v.x29)
  | 8 => intNonnegB ((((((((((((((((0 + (-2) * v.x0) + (-2) * v.x2) + (1) * v.x4) + (-1) * v.x5) + (1) * v.x6) + (1) * v.x8) + (1) * v.x10) + (-1) * v.x12) + (1) * v.x16) + (1) * v.x18) + (-1) * v.x20) + (-2) * v.x23) + (1) * v.x24) + (-1) * v.x26) + (2) * v.x27) + (1) * v.x29)
  | 9 => intNonnegB ((((((((((((((0 + (-1) * v.x0) + (-1) * v.x1) + (-1) * v.x3) + (1) * v.x4) + (1) * v.x5) + (-1) * v.x14) + (1) * v.x16) + (1) * v.x17) + (-1) * v.x18) + (-1) * v.x24) + (-1) * v.x25) + (1) * v.x26) + (1) * v.x28) + (1) * v.x29)
  | 10 => intNonnegB ((((((((((((((((0 + (-1) * v.x0) + (-1) * v.x1) + (-1) * v.x4) + (1) * v.x6) + (1) * v.x10) + (-1) * v.x14) + (1) * v.x16) + (1) * v.x17) + (-1) * v.x18) + (-1) * v.x21) + (-1) * v.x23) + (1) * v.x24) + (1) * v.x25) + (-1) * v.x26) + (1) * v.x28) + (1) * v.x29)
  | 11 => intNonnegB ((((((((((((((0 + (-1) * v.x0) + (-1) * v.x1) + (1) * v.x2) + (-1) * v.x3) + (1) * v.x4) + (1) * v.x5) + (-1) * v.x6) + (-1) * v.x14) + (1) * v.x17) + (1) * v.x19) + (-1) * v.x21) + (-1) * v.x25) + (1) * v.x26) + (1) * v.x29)
  | 12 => intNonnegB ((((((((((((0 + (-1) * v.x0) + (-1) * v.x1) + (1) * v.x2) + (-1) * v.x4) + (-1) * v.x5) + (1) * v.x6) + (-1) * v.x10) + (-1) * v.x14) + (1) * v.x17) + (1) * v.x20) + (1) * v.x24) + (1) * v.x29)
  | 13 => intNonnegB ((((((((((((((((0 + (-1) * v.x0) + (-1) * v.x1) + (1) * v.x2) + (-1) * v.x4) + (-1) * v.x5) + (1) * v.x6) + (-1) * v.x10) + (-1) * v.x14) + (1) * v.x17) + (1) * v.x20) + (1) * v.x21) + (-1) * v.x22) + (1) * v.x24) + (-1) * v.x27) + (1) * v.x28) + (1) * v.x29)
  | 14 => intNonnegB ((((((((((((((((0 + (-1) * v.x0) + (-1) * v.x1) + (1) * v.x2) + (-1) * v.x4) + (1) * v.x6) + (-1) * v.x9) + (1) * v.x10) + (-1) * v.x14) + (1) * v.x17) + (1) * v.x20) + (-1) * v.x21) + (1) * v.x24) + (-1) * v.x26) + (-1) * v.x27) + (1) * v.x28) + (1) * v.x29)
  | 15 => intNonnegB ((((((((((((0 + (-1) * v.x0) + (-1) * v.x1) + (1) * v.x2) + (-1) * v.x4) + (1) * v.x6) + (-1) * v.x14) + (1) * v.x16) + (-1) * v.x24) + (1) * v.x25) + (-1) * v.x27) + (1) * v.x28) + (1) * v.x29)
  | 16 => intNonnegB ((((((((((0 + (-1) * v.x0) + (-1) * v.x1) + (1) * v.x2) + (-1) * v.x6) + (1) * v.x24) + (1) * v.x25) + (-1) * v.x26) + (-1) * v.x27) + (1) * v.x28) + (1) * v.x29)
  | 17 => intNonnegB ((((((((((0 + (-1) * v.x0) + (-1) * v.x1) + (1) * v.x2) + (-1) * v.x14) + (1) * v.x16) + (1) * v.x17) + (-1) * v.x18) + (-1) * v.x27) + (1) * v.x28) + (1) * v.x29)
  | 18 => intNonnegB (((((((((((((((0 + (-1) * v.x0) + (-2) * v.x2) + (1) * v.x6) + (1) * v.x10) + (-2) * v.x11) + (2) * v.x12) + (-1) * v.x14) + (2) * v.x18) + (1) * v.x20) + (-1) * v.x21) + (1) * v.x24) + (-1) * v.x25) + (1) * v.x27) + (-2) * v.x28) + (1) * v.x29)
  | 19 => intNonnegB ((((((((((((((((0 + (-1) * v.x0) + (-2) * v.x2) + (1) * v.x6) + (1) * v.x10) + (-1) * v.x11) + (1) * v.x12) + (-1) * v.x14) + (1) * v.x16) + (-1) * v.x17) + (2) * v.x18) + (-1) * v.x20) + (-1) * v.x21) + (1) * v.x25) + (-1) * v.x26) + (1) * v.x27) + (1) * v.x29)
  | 20 => intNonnegB ((((((((((((((0 + (-1) * v.x0) + (-1) * v.x2) + (-1) * v.x6) + (1) * v.x10) + (-1) * v.x11) + (1) * v.x12) + (1) * v.x18) + (-1) * v.x19) + (1) * v.x20) + (1) * v.x24) + (-1) * v.x25) + (2) * v.x27) + (-2) * v.x28) + (1) * v.x29)
  | 21 => intNonnegB ((((((((((((0 + (-1) * v.x0) + (-1) * v.x2) + (1) * v.x10) + (-1) * v.x11) + (1) * v.x12) + (-1) * v.x14) + (1) * v.x16) + (-1) * v.x17) + (1) * v.x18) + (-1) * v.x20) + (1) * v.x27) + (1) * v.x29)
  | 22 => intNonnegB ((((((((((0 + (-1) * v.x0) + (-1) * v.x5) + (1) * v.x6) + (-1) * v.x14) + (1) * v.x16) + (1) * v.x21) + (-1) * v.x22) + (-1) * v.x23) + (1) * v.x24) + (1) * v.x29)
  | 23 => intNonnegB ((((0 + (-1) * v.x0) + (-1) * v.x13) + (1) * v.x16) + (1) * v.x29)
  | 24 => intNonnegB (((((((((((((0 + (-2) * v.x2) + (-2) * v.x4) + (-1) * v.x5) + (2) * v.x6) + (1) * v.x10) + (1) * v.x12) + (-1) * v.x14) + (1) * v.x18) + (1) * v.x20) + (-1) * v.x22) + (-1) * v.x23) + (1) * v.x25) + (1) * v.x27)
  | 25 => intNonnegB (((((((((((((((((0 + (-2) * v.x2) + (-1) * v.x4) + (2) * v.x6) + (-1) * v.x8) + (2) * v.x10) + (-1) * v.x12) + (-1) * v.x13) + (1) * v.x18) + (-1) * v.x19) + (1) * v.x20) + (1) * v.x21) + (-1) * v.x22) + (-1) * v.x23) + (1) * v.x24) + (1) * v.x25) + (-1) * v.x26) + (1) * v.x27)
  | 26 => intNonnegB ((((((((((((((0 + (-1) * v.x2) + (-1) * v.x4) + (-1) * v.x8) + (1) * v.x10) + (1) * v.x12) + (-1) * v.x13) + (-1) * v.x17) + (1) * v.x18) + (-1) * v.x19) + (1) * v.x20) + (1) * v.x21) + (-1) * v.x22) + (1) * v.x25) + (1) * v.x27)
  | 27 => intNonnegB ((((((((((((((0 + (-1) * v.x2) + (-1) * v.x4) + (1) * v.x6) + (-1) * v.x8) + (1) * v.x10) + (1) * v.x12) + (-1) * v.x13) + (-1) * v.x14) + (-1) * v.x17) + (1) * v.x18) + (1) * v.x21) + (1) * v.x24) + (1) * v.x25) + (-1) * v.x26)
  | 28 => intNonnegB ((((((((((0 + (-1) * v.x2) + (-1) * v.x4) + (1) * v.x6) + (-1) * v.x13) + (1) * v.x18) + (1) * v.x20) + (-1) * v.x22) + (-1) * v.x23) + (1) * v.x25) + (1) * v.x27)
  | 29 => intNonnegB ((((0 + (-1) * v.x2) + (-1) * v.x11) + (1) * v.x18) + (1) * v.x27)
  | 30 => intNonnegB (((0 + (-1) * v.x14) + (1) * v.x15) + (1) * v.x30)

  | _ => false

def evalAll31Facets (v : RVec31) : Bool :=
  evalFacetAt v ⟨0, by decide⟩ &&
  evalFacetAt v ⟨1, by decide⟩ &&
  evalFacetAt v ⟨2, by decide⟩ &&
  evalFacetAt v ⟨3, by decide⟩ &&
  evalFacetAt v ⟨4, by decide⟩ &&
  evalFacetAt v ⟨5, by decide⟩ &&
  evalFacetAt v ⟨6, by decide⟩ &&
  evalFacetAt v ⟨7, by decide⟩ &&
  evalFacetAt v ⟨8, by decide⟩ &&
  evalFacetAt v ⟨9, by decide⟩ &&
  evalFacetAt v ⟨10, by decide⟩ &&
  evalFacetAt v ⟨11, by decide⟩ &&
  evalFacetAt v ⟨12, by decide⟩ &&
  evalFacetAt v ⟨13, by decide⟩ &&
  evalFacetAt v ⟨14, by decide⟩ &&
  evalFacetAt v ⟨15, by decide⟩ &&
  evalFacetAt v ⟨16, by decide⟩ &&
  evalFacetAt v ⟨17, by decide⟩ &&
  evalFacetAt v ⟨18, by decide⟩ &&
  evalFacetAt v ⟨19, by decide⟩ &&
  evalFacetAt v ⟨20, by decide⟩ &&
  evalFacetAt v ⟨21, by decide⟩ &&
  evalFacetAt v ⟨22, by decide⟩ &&
  evalFacetAt v ⟨23, by decide⟩ &&
  evalFacetAt v ⟨24, by decide⟩ &&
  evalFacetAt v ⟨25, by decide⟩ &&
  evalFacetAt v ⟨26, by decide⟩ &&
  evalFacetAt v ⟨27, by decide⟩ &&
  evalFacetAt v ⟨28, by decide⟩ &&
  evalFacetAt v ⟨29, by decide⟩ &&
  evalFacetAt v ⟨30, by decide⟩

private theorem evalAll31Facets_sound (v : RVec31) (h : evalAll31Facets v = true) (ci : Fin 31) :
    evalFacetAt v ci = true := by
  simp only [evalAll31Facets, Bool.and_eq_true] at h
  fin_cases ci <;> tauto

private theorem evalFacetAt_eq_foldl (p : Nat × Nat × Nat × Nat × Nat × Nat) (ci : Fin 31) :
    evalFacetAt (mkRVec31 p) ci =
      intNonnegB ((qlr5ClassSparse ci).foldl (fun acc ⟨j, c⟩ => acc + c * rByMask6 (permMask6T p (j + 1))) 0) := by
  fin_cases ci <;> rfl

/-- Check coordinate bounds `1 ≤ pm ≤ 62` and `mask6ToCoord pm < 31` for a 6-tuple permutation. -/
def checkCoordsTuple (p : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  (List.range 31).all fun j =>
    let pm := permMask6T p (j + 1)
    Nat.ble 1 pm && Nat.ble pm 62 && Nat.ble (mask6ToCoord pm + 1) 31

/-- Check all 31 sparse facet classes `≥ 0` on `witnessR` under permutation `p`. -/
def checkPermTuple (p : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  evalAll31Facets (mkRVec31 p)

def listToTuple6 : List Nat → Nat × Nat × Nat × Nat × Nat × Nat
  | [a, b, c, d, e, f] => (a, b, c, d, e, f)
  | _ => (0, 0, 0, 0, 0, 0)

def allPermsCheck : Nat → List Nat → List Nat → (List Nat → Bool) → Bool
  | 0, _, _, _ => false
  | _ + 1, [], acc, chk => chk acc.reverse
  | k + 1, a :: as, acc, chk =>
    (a :: as).all fun x => allPermsCheck k ((a :: as).erase x) (x :: acc) chk

private theorem allPermsCheck_sound (fuel : Nat) (avail acc : List Nat) (chk : List Nat → Bool)
    (h : allPermsCheck fuel avail acc chk = true) :
    ∀ l : List Nat, l.Perm avail → chk (acc.reverse ++ l) = true := by
  induction fuel generalizing avail acc with
  | zero => simp [allPermsCheck] at h
  | succ k ih =>
    cases avail with
    | nil =>
      intro l hl
      have hl0 : l = [] := (List.Perm.nil_eq hl.symm).symm
      subst hl0
      simpa [allPermsCheck] using h
    | cons a as =>
      intro l hl
      cases l with
      | nil =>
        have hne : [] ≠ a :: as := by simp
        exact absurd (List.Perm.nil_eq hl) hne
      | cons x xs =>
        have hx : x ∈ a :: as := hl.subset (by simp)
        simp only [allPermsCheck, List.all_eq_true] at h
        have hstep := h x hx
        have hperm : xs.Perm ((a :: as).erase x) := by
          have h1 : (x :: xs).Perm (x :: (a :: as).erase x) :=
            hl.trans (List.perm_cons_erase hx)
          exact (List.perm_cons x).mp h1
        have hrec := ih ((a :: as).erase x) (x :: acc) hstep xs hperm
        simpa [List.reverse_cons, List.append_assoc] using hrec

-- Split the 720 permutations into 6 pure-kernel `rfl` checks of 120 permutations each!
theorem witnessR_perms_0 : allPermsCheck 6 [1, 2, 3, 4, 5] [0] (fun l => checkPermTuple (listToTuple6 l)) = true := by rfl
theorem witnessR_perms_1 : allPermsCheck 6 [0, 2, 3, 4, 5] [1] (fun l => checkPermTuple (listToTuple6 l)) = true := by rfl
theorem witnessR_perms_2 : allPermsCheck 6 [0, 1, 3, 4, 5] [2] (fun l => checkPermTuple (listToTuple6 l)) = true := by rfl
theorem witnessR_perms_3 : allPermsCheck 6 [0, 1, 2, 4, 5] [3] (fun l => checkPermTuple (listToTuple6 l)) = true := by rfl
theorem witnessR_perms_4 : allPermsCheck 6 [0, 1, 2, 3, 5] [4] (fun l => checkPermTuple (listToTuple6 l)) = true := by rfl
theorem witnessR_perms_5 : allPermsCheck 6 [0, 1, 2, 3, 4] [5] (fun l => checkPermTuple (listToTuple6 l)) = true := by rfl

theorem witnessR_allPerms_ok :
    allPermsCheck 7 [0, 1, 2, 3, 4, 5] [] (fun l => checkPermTuple (listToTuple6 l)) = true := by
  have e0 : ([0, 1, 2, 3, 4, 5] : List Nat).erase 0 = [1, 2, 3, 4, 5] := rfl
  have e1 : ([0, 1, 2, 3, 4, 5] : List Nat).erase 1 = [0, 2, 3, 4, 5] := rfl
  have e2 : ([0, 1, 2, 3, 4, 5] : List Nat).erase 2 = [0, 1, 3, 4, 5] := rfl
  have e3 : ([0, 1, 2, 3, 4, 5] : List Nat).erase 3 = [0, 1, 2, 4, 5] := rfl
  have e4 : ([0, 1, 2, 3, 4, 5] : List Nat).erase 4 = [0, 1, 2, 3, 5] := rfl
  have e5 : ([0, 1, 2, 3, 4, 5] : List Nat).erase 5 = [0, 1, 2, 3, 4] := rfl
  simp only [allPermsCheck, List.all_cons, List.all_nil, Bool.and_true, e0, e1, e2, e3, e4, e5,
    witnessR_perms_0, witnessR_perms_1, witnessR_perms_2, witnessR_perms_3, witnessR_perms_4, witnessR_perms_5]

private theorem perm_to_list6 (p : Equiv.Perm (Fin 6)) :
    [(p 0).val, (p 1).val, (p 2).val, (p 3).val, (p 4).val, (p 5).val].Perm [0, 1, 2, 3, 4, 5] := by
  let pl : List Nat := [(p 0).val, (p 1).val, (p 2).val, (p 3).val, (p 4).val, (p 5).val]
  have hnodup : pl.Nodup := by
    simp only [pl, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      intro h <;> exact absurd (p.injective (Fin.ext h)) (by decide)
  have hsub : ∀ x ∈ [0, 1, 2, 3, 4, 5], x ∈ pl := by
    intro x hx
    have hxlt : x < 6 := by simp at hx; omega
    let i : Fin 6 := p.symm ⟨x, hxlt⟩
    have hpi : (p i).val = x := congrArg Fin.val (p.apply_symm_apply ⟨x, hxlt⟩)
    rw [← hpi]
    have hall : ∀ k : Fin 6, (p k).val ∈ pl := by intro k; fin_cases k <;> simp [pl]
    exact hall i
  have hsub2 : ∀ x ∈ pl, x ∈ [0, 1, 2, 3, 4, 5] := by
    intro x hx
    simp only [pl, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have := (p 0).isLt; simp; omega
    · have := (p 1).isLt; simp; omega
    · have := (p 2).isLt; simp; omega
    · have := (p 3).isLt; simp; omega
    · have := (p 4).isLt; simp; omega
    · have := (p 5).isLt; simp; omega
  exact (List.perm_ext_iff_of_nodup hnodup (by decide)).mpr (fun x => ⟨hsub2 x, hsub x⟩)

private theorem qlr5Sparse_valid :
    qlr5Sparse.all (fun sp => sp.all fun ⟨j, _⟩ => decide (j < 31)) = true := by decide

theorem witnessR_coords_ok :
    allPermsCheck 7 [0, 1, 2, 3, 4, 5] [] (fun l => checkCoordsTuple (listToTuple6 l)) = true := by rfl

private theorem foldl_sparse_eq_sum (sp : List (Nat × Int)) (p : Nat × Nat × Nat × Nat × Nat × Nat) (init : Int) :
    sp.foldl (fun acc ⟨j, c⟩ => acc + c * rByMask6 (permMask6T p (j + 1))) init =
      init + (sp.map fun ⟨j, c⟩ => c * rByMask6 (permMask6T p (j + 1))).sum := by
  induction sp generalizing init with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨j, c⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + c * rByMask6 (permMask6T p (j + 1)))]
    ring

/-- **Part 1 of M1 Theorem 5**: `witnessR` lies in `QLR_5` (all `10,860` facets nonnegative). -/
theorem witnessR_in_QLR5 : InQLR5 witnessRReal := by
  intro ci p
  let pl : List Nat := [(p 0).val, (p 1).val, (p 2).val, (p 3).val, (p 4).val, (p 5).val]
  have hperm := perm_to_list6 p
  have hchk := allPermsCheck_sound 7 [0, 1, 2, 3, 4, 5] [] _ witnessR_allPerms_ok pl hperm
  have hchkC := allPermsCheck_sound 7 [0, 1, 2, 3, 4, 5] [] _ witnessR_coords_ok pl hperm
  simp only [List.reverse_nil, List.nil_append, listToTuple6, checkPermTuple] at hchk
  simp only [List.reverse_nil, List.nil_append, listToTuple6, checkCoordsTuple, List.all_eq_true] at hchkC
  have hci_ok : evalFacetAt (mkRVec31 (permToTuple6 p)) ci = true :=
    evalAll31Facets_sound (mkRVec31 (permToTuple6 p)) hchk ci
  rw [evalFacetAt_eq_foldl] at hci_ok
  have hnonneg_int : 0 ≤ (qlr5ClassSparse ci).foldl
      (fun acc ⟨j, c⟩ => acc + c * rByMask6 (permMask6T (permToTuple6 p) (j + 1))) 0 :=
    intNonnegB_sound hci_ok
  rw [foldl_sparse_eq_sum, zero_add] at hnonneg_int
  have hreal : (0 : ℝ) ≤ ((((qlr5ClassSparse ci).map fun ⟨j, c⟩ =>
      c * rByMask6 (permMask6T (permToTuple6 p) (j + 1))).sum : Int) : ℝ) :=
    by exact_mod_cast hnonneg_int
  have hlen : qlr5Sparse.length = 31 := by decide
  have hci_lt : ci.val < qlr5Sparse.length := by omega
  have hsp_eq : qlr5ClassSparse ci = qlr5Sparse[ci.val]'hci_lt := by
    unfold qlr5ClassSparse
    simp [List.getD, hci_lt]
  have hsp_mem : qlr5ClassSparse ci ∈ qlr5Sparse := by
    rw [hsp_eq]; exact List.getElem_mem hci_lt
  have hsp_lt : ∀ pair ∈ qlr5ClassSparse ci, pair.1 < 31 := by
    intro pair hpair
    have hv := List.all_eq_true.mp qlr5Sparse_valid (qlr5ClassSparse ci) hsp_mem
    exact of_decide_eq_true (List.all_eq_true.mp hv pair hpair)
  have hcast_eq :
      ((((qlr5ClassSparse ci).map fun ⟨j, c⟩ => c * rByMask6 (permMask6T (permToTuple6 p) (j + 1))).sum : Int) : ℝ) =
      evalQLR5Facet ci p witnessRReal := by
    unfold evalQLR5Facet evalSparseQLR5
    have hgen : ∀ l : List (Nat × Int), (∀ pair ∈ l, pair.1 < 31) →
        (((l.map fun ⟨j, c⟩ => c * rByMask6 (permMask6T (permToTuple6 p) (j + 1))).sum : Int) : ℝ) =
        (l.map fun ⟨j, c⟩ => (c : ℝ) * witnessRReal ⟨mask6ToCoord (permMask6T (permToTuple6 p) (j + 1)) % 31, Nat.mod_lt _ (by decide)⟩).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨j, c⟩
        have hj31 : j < 31 := hl (j, c) (by simp)
        have htl : ∀ pair ∈ tl, pair.1 < 31 := fun q hq => hl q (by simp [hq])
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
        rw [ih htl]
        congr 1
        have hcj := hchkC j (List.mem_range.mpr hj31)
        simp only [Bool.and_eq_true] at hcj
        have h1 : 1 ≤ permMask6T (permToTuple6 p) (j + 1) := Nat.le_of_ble_eq_true hcj.1.1
        have h2 : permMask6T (permToTuple6 p) (j + 1) ≤ 62 := Nat.le_of_ble_eq_true hcj.1.2
        have hlt_dst : mask6ToCoord (permMask6T (permToTuple6 p) (j + 1)) < 31 := Nat.le_of_ble_eq_true hcj.2
        have hmod : mask6ToCoord (permMask6T (permToTuple6 p) (j + 1)) % 31 =
            mask6ToCoord (permMask6T (permToTuple6 p) (j + 1)) := Nat.mod_eq_of_lt hlt_dst
        have hget := rByMask6_eq_rPermAt (permToTuple6 p) j h1 h2
        simp only [witnessRReal, rPermAt, hmod, hget]
    exact hgen (qlr5ClassSparse ci) hsp_lt
  linarith

/-! ## Part 2: Fast Pure-Kernel 30 × 30 Extreme-Ray Certificate for `witnessR` -/

def tight30ClassIdx : List Nat := [5, 5, 5, 5, 5, 5, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 16, 28, 30]

def tight30PermTuple : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  (0, 3, 4, 5, 2, 1),
  (0, 3, 5, 4, 2, 1),
  (1, 4, 2, 0, 3, 5),
  (1, 5, 2, 0, 3, 4),
  (4, 1, 0, 2, 5, 3),
  (5, 1, 0, 2, 4, 3),
  (1, 3, 0, 4, 5, 2),
  (1, 3, 0, 5, 4, 2),
  (1, 4, 0, 3, 5, 2),
  (1, 5, 0, 3, 4, 2),
  (3, 4, 0, 1, 5, 2),
  (3, 4, 0, 5, 1, 2),
  (3, 5, 0, 1, 4, 2),
  (4, 5, 0, 3, 1, 2),
  (0, 1, 3, 4, 5, 2),
  (0, 4, 2, 1, 5, 3),
  (0, 5, 2, 1, 4, 3),
  (4, 5, 0, 2, 3, 1),
  (5, 4, 0, 2, 3, 1),
  (0, 3, 4, 5, 1, 2),
  (0, 4, 1, 3, 5, 2),
  (4, 1, 0, 2, 3, 5),
  (0, 1, 4, 2, 5, 3),
  (1, 0, 4, 3, 5, 2),
  (1, 4, 2, 0, 3, 5),
  (1, 4, 2, 3, 0, 5),
  (2, 4, 1, 0, 3, 5),
  (4, 5, 1, 0, 3, 2),
  (0, 4, 5, 2, 1, 3),
  (0, 1, 2, 4, 3, 5)
]

def tight30BVecs : List (BVec 5) := [
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-2)) (BVec.leaf (-1))) (BVec.node (BVec.leaf 2) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 1)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-2)) (BVec.leaf 1)) (BVec.node (BVec.leaf 2) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1))))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-2)) (BVec.leaf 2)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 2)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-2)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1))))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 2)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf (-2)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 2)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf (-2)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1))))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1))))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1))))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1))))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 1)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1)))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf (-1))))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 1) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1)))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 1)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf (-1)) (BVec.leaf 1)) (BVec.node (BVec.leaf 1) (BVec.leaf (-1))))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf (-1)) (BVec.leaf 1))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))))),
  BVec.node (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf (-1))) (BVec.node (BVec.leaf 0) (BVec.leaf 1))))) (BVec.node (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))) (BVec.node (BVec.node (BVec.node (BVec.leaf 0) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0))) (BVec.node (BVec.node (BVec.leaf 1) (BVec.leaf 0)) (BVec.node (BVec.leaf 0) (BVec.leaf 0)))))
]

def M30Sparse : List (List (Nat × Int)) := [
  [(0, 8), (1, 40), (2, -8), (3, 8), (4, 72), (6, 24), (7, -16), (8, 8), (9, 8), (10, -56), (11, -8), (12, 24), (13, -32), (14, -8), (15, -8), (16, -8), (17, 8), (18, -8), (19, -8), (20, 24), (21, -64), (22, -32), (23, 8), (25, -16), (26, 16)],
  [(0, -16), (1, 64), (2, -4), (3, 36), (4, 64), (5, -44), (6, 20), (7, -24), (8, 8), (9, 8), (10, -50), (11, -20), (12, 34), (13, -8), (14, -4), (15, -18), (16, 2), (17, 8), (19, -12), (20, 12), (21, -20), (22, -24), (23, 4), (24, -12), (25, -40), (26, 16), (28, -8), (29, -8)],
  [(0, 40), (1, -24), (2, -4), (3, -20), (4, -16), (5, 20), (6, 12), (10, -58), (11, 68), (12, 26), (13, -40), (14, -4), (15, -2), (16, -14), (17, 24), (18, -16), (19, -52), (20, 28), (21, 12), (22, -8), (23, 20), (24, -4), (25, 16), (27, 8), (28, -8), (29, 8)],
  [(0, 8), (1, 40), (2, -4), (3, 44), (4, 48), (5, -44), (6, -4), (10, -42), (11, -12), (12, 26), (13, -8), (14, -4), (15, -2), (16, 2), (17, 24), (18, -16), (19, -20), (20, 12), (21, -4), (22, -40), (23, 20), (24, -4), (25, -48), (27, 8), (28, -8), (29, -8)],
  [(0, -16), (1, 80), (2, -12), (3, 36), (4, 104), (5, -44), (6, 52), (7, -32), (8, 8), (9, 8), (10, -106), (11, -4), (12, 58), (13, -40), (14, -12), (15, -18), (16, 2), (17, 16), (18, -8), (19, -28), (20, 36), (21, -52), (22, -40), (23, 12), (24, -4), (25, -48), (26, 16), (27, 8), (28, -8), (29, -8)],
  [(0, -40), (1, 120), (2, -8), (3, 64), (4, 128), (5, -88), (6, 64), (7, -56), (8, 8), (9, 8), (10, -132), (11, -16), (12, 84), (13, -32), (14, -8), (15, -28), (16, 12), (17, 16), (19, -32), (20, 40), (21, -40), (22, -48), (23, 8), (24, -16), (25, -72), (26, 16), (27, 8), (28, -16), (29, -16)],
  [(0, -32), (1, 48), (2, -4), (3, 44), (4, 40), (5, -44), (6, -12), (10, 14), (11, -52), (12, 2), (13, 24), (14, 4), (15, -10), (16, 10), (18, 8), (19, 20), (20, -12), (21, -4), (22, -8), (23, -4), (24, -4), (25, -48), (27, 8), (28, -8), (29, 8)],
  [(0, -48), (1, 96), (2, -4), (3, 60), (4, 88), (5, -76), (6, 36), (7, -32), (10, -42), (11, -52), (12, 42), (13, 8), (14, -12), (15, -18), (16, 18), (18, 8), (19, 4), (20, 4), (21, -20), (22, -24), (23, -4), (24, -4), (25, -64), (27, 8), (28, -8), (29, -8)],
  [(0, -40), (1, 104), (2, -12), (3, 68), (4, 112), (5, -76), (6, 28), (7, -32), (8, 8), (9, 8), (10, -66), (11, -44), (12, 50), (13, -8), (14, -4), (15, -26), (16, 10), (17, 8), (19, -4), (20, 12), (21, -36), (22, -40), (23, 4), (24, -4), (25, -80), (26, 16), (27, 8), (28, -8), (29, -8)],
  [(0, -64), (1, 144), (2, -8), (3, 96), (4, 136), (5, -120), (6, 56), (7, -56), (8, 8), (9, 8), (10, -92), (11, -56), (12, 76), (14, -16), (15, -36), (16, 20), (17, 8), (18, 8), (19, -8), (20, 16), (21, -24), (22, -48), (24, -16), (25, -104), (26, 16), (27, 8), (28, -16), (29, -16)],
  [(0, 8), (1, 24), (2, -8), (3, 24), (4, 24), (5, -24), (10, -44), (11, 16), (12, 28), (13, -16), (15, -12), (16, -4), (17, 24), (18, -8), (19, -32), (20, 16), (21, 8), (22, -16), (23, 16), (24, -8), (25, -32), (26, 16), (28, -16)],
  [(0, 8), (1, 72), (2, -8), (3, 56), (4, 88), (5, -56), (6, 16), (7, -16), (10, -92), (12, 60), (13, -32), (14, -16), (15, -12), (16, -4), (17, 40), (18, -24), (19, -48), (20, 32), (21, -24), (22, -48), (23, 32), (24, -8), (25, -64), (26, 16), (28, -16), (29, -16)],
  [(0, -40), (1, 88), (2, -12), (3, 60), (4, 72), (5, -84), (6, 36), (7, -40), (8, 8), (9, 8), (10, -78), (11, -4), (12, 62), (13, -8), (14, -4), (15, -30), (16, 14), (17, 16), (18, 8), (19, -28), (20, 12), (21, 4), (22, -24), (23, 4), (24, -4), (25, -72), (26, 16), (28, -8), (29, -8)],
  [(0, -8), (1, 72), (2, -4), (3, 36), (4, 88), (5, -44), (6, 44), (7, -40), (8, 8), (9, 8), (10, -98), (11, 4), (12, 66), (13, -40), (14, -12), (15, -18), (16, 2), (17, 16), (18, -8), (19, -36), (20, 36), (21, -36), (22, -40), (23, 12), (24, -12), (25, -40), (26, 16), (28, -8), (29, -8)],
  [(0, 16), (1, 32), (3, 16), (4, 48), (5, -8), (6, 24), (7, -8), (8, 8), (10, -68), (11, 8), (12, 36), (13, -32), (14, -8), (15, -12), (16, -4), (17, 8), (18, -8), (19, -32), (20, 32), (21, -32), (22, -32), (23, 8), (24, -8), (25, -24), (26, 16)],
  [(0, -24), (1, 72), (2, -12), (3, 44), (4, 72), (5, -52), (6, 20), (7, -16), (8, 8), (10, -62), (11, -20), (12, 46), (13, -8), (14, -4), (15, -22), (16, 6), (17, 8), (19, -20), (20, 20), (21, -20), (22, -24), (23, 4), (24, -4), (25, -48), (26, 16), (28, -8), (29, -8)],
  [(1, 64), (2, -4), (3, 36), (4, 80), (5, -36), (6, 28), (7, -16), (9, 8), (10, -70), (11, -12), (12, 38), (13, -24), (14, -12), (15, -14), (16, -2), (17, 16), (18, -8), (19, -28), (20, 28), (21, -36), (22, -40), (23, 12), (24, -4), (25, -48), (26, 16), (28, -8), (29, -8)],
  [(0, -32), (1, 80), (2, -12), (3, 44), (4, 80), (5, -60), (6, 36), (7, -32), (9, 8), (10, -66), (11, -20), (12, 50), (13, -8), (14, -4), (15, -26), (16, 10), (18, 8), (19, -20), (20, 20), (21, -12), (22, -24), (23, 4), (24, -12), (25, -48), (26, 16), (28, -8), (29, -8)],
  [(0, -8), (1, 72), (2, -4), (3, 44), (4, 80), (5, -52), (6, 36), (7, -24), (8, 8), (10, -86), (11, -4), (12, 54), (13, -24), (14, -12), (15, -22), (16, 6), (17, 16), (18, -8), (19, -36), (20, 28), (21, -20), (22, -40), (23, 12), (24, -12), (25, -56), (26, 16), (27, 8), (28, -8), (29, -8)],
  [(0, -48), (1, 128), (2, -16), (3, 88), (4, 120), (5, -112), (6, 32), (7, -32), (8, 8), (10, -88), (11, -48), (12, 72), (14, -8), (15, -40), (16, 24), (17, 16), (19, -24), (20, 16), (21, -8), (22, -48), (23, 8), (24, -8), (25, -96), (26, 16), (27, 8), (28, -16), (29, -16)],
  [(0, -32), (1, 96), (2, -4), (3, 44), (4, 104), (5, -60), (6, 52), (7, -40), (9, 8), (10, -90), (11, -20), (12, 58), (13, -24), (14, -12), (15, -26), (16, 10), (17, 8), (19, -20), (20, 28), (21, -44), (22, -40), (23, 12), (24, -4), (25, -56), (26, 16), (27, 8), (28, -8), (29, -8)],
  [(0, -48), (1, 112), (2, -12), (3, 68), (4, 120), (5, -84), (6, 44), (7, -40), (9, 8), (10, -78), (11, -44), (12, 62), (13, -8), (14, -4), (15, -30), (16, 14), (17, 8), (19, -12), (20, 20), (21, -36), (22, -40), (23, 4), (24, -12), (25, -72), (26, 16), (27, 8), (28, -8), (29, -8)],
  [(0, -32), (1, 96), (2, -4), (3, 60), (4, 104), (5, -68), (6, 28), (7, -24), (8, 8), (10, -70), (11, -44), (12, 54), (13, -8), (14, -4), (15, -22), (16, 6), (17, 8), (19, -12), (20, 20), (21, -36), (22, -40), (23, 4), (24, -12), (25, -72), (26, 16), (27, 8), (28, -8), (29, -8)],
  [(1, 64), (2, -12), (3, 52), (4, 88), (5, -44), (6, 20), (7, -8), (8, 8), (10, -74), (11, -20), (12, 42), (13, -24), (14, -12), (15, -10), (16, -6), (17, 24), (18, -16), (19, -20), (20, 28), (21, -44), (22, -40), (23, 12), (24, -4), (25, -56), (26, 16), (27, 8), (28, -8), (29, -8)],
  [(0, -32), (1, 112), (2, -8), (3, 80), (4, 104), (5, -96), (6, 32), (7, -32), (9, 8), (10, -72), (11, -48), (12, 56), (14, -8), (15, -24), (16, 8), (17, 16), (19, -24), (20, 16), (21, -8), (22, -48), (23, 8), (24, -8), (25, -96), (26, 16), (27, 8), (28, -16), (29, -16)],
  [(0, -24), (1, 88), (2, -12), (3, 52), (4, 96), (5, -68), (6, 52), (7, -40), (9, 8), (10, -102), (11, -4), (12, 70), (13, -24), (14, -12), (15, -22), (16, 6), (17, 16), (18, -8), (19, -36), (20, 28), (21, -20), (22, -40), (23, 12), (24, -12), (25, -56), (26, 16), (27, 8), (28, -8), (29, -8)],
  [(0, -16), (1, 64), (2, -4), (3, 36), (4, 64), (5, -44), (6, 20), (7, -16), (8, 8), (10, -58), (11, -20), (12, 42), (13, -8), (14, -4), (15, -18), (16, 2), (17, 16), (18, -8), (19, -20), (20, 20), (21, -12), (22, -24), (23, 4), (24, -12), (25, -48), (26, 16), (28, -8), (29, -8)],
  [(0, -16), (1, 80), (2, -12), (3, 44), (4, 96), (5, -52), (6, 44), (7, -32), (8, 8), (10, -94), (11, -12), (12, 62), (13, -24), (14, -12), (15, -22), (16, 6), (17, 16), (18, -8), (19, -28), (20, 28), (21, -36), (22, -40), (23, 12), (24, -4), (25, -48), (26, 16), (28, -8), (29, -8)],
  [(0, -24), (1, 72), (2, -4), (3, 36), (4, 72), (5, -52), (6, 36), (7, -32), (9, 8), (10, -62), (11, -20), (12, 46), (13, -8), (14, -4), (15, -22), (16, 6), (17, 8), (19, -20), (20, 20), (21, -20), (22, -24), (23, 4), (24, -4), (25, -48), (26, 16), (28, -8), (29, -8)],
  [(0, -16), (1, 64), (2, -8), (3, 24), (4, 80), (5, -40), (6, 56), (7, -40), (9, 8), (10, -92), (11, 8), (12, 60), (13, -32), (14, -8), (15, -20), (16, 4), (17, 8), (18, -8), (19, -32), (20, 32), (21, -32), (22, -32), (23, 8), (24, -8), (25, -24), (26, 16)]
]

def D30 : Int := 8

def getTight30BVec (k : Fin 30) : BVec 5 :=
  tight30BVecs.getD k.val (BVec.zero 5)

def buildTightFromSparse (sp : List (Nat × Int)) (p : Nat × Nat × Nat × Nat × Nat × Nat) : BVec 5 :=
  sp.foldl (fun acc ⟨j, c⟩ => BVec.addAt acc (mask6ToCoord (permMask6T p (j + 1)) % 31) c) (BVec.zero 5)

def tight30MatchesClass : Bool :=
  (List.range 30).all fun k =>
    let ci := tight30ClassIdx.getD k 0
    let p := tight30PermTuple.getD k (0, 0, 0, 0, 0, 0)
    let expected := buildTightFromSparse (qlr5Sparse.getD ci []) p
    let actual := tight30BVecs.getD k (BVec.zero 5)
    BVec.eqScaled 1 actual expected

theorem tight30_matches_ok : tight30MatchesClass = true := by rfl

theorem tight30_class_lt :
    (List.range 30).all (fun k => decide (tight30ClassIdx.getD k 0 < 31)) = true := by rfl

theorem tight30_vanishes_on_r :
    (List.range 30).all (fun k =>
      let v := tight30BVecs.getD k (BVec.zero 5)
      (List.range 31).foldl (fun acc col => acc + BVec.get v col * BVec.get witnessRBVec col) 0 == 0) = true := by
  rfl

theorem tight30_M30_identity :
    (List.range 30).all (fun j =>
      let mrow := M30Sparse.getD j []
      (List.range 31).all fun col =>
        let lhs := mrow.foldl (fun acc ⟨k, mc⟩ => acc + mc * BVec.get (tight30BVecs.getD k (BVec.zero 5)) col) 0
        let rhs :=
          if col == 0 then -D30 * BVec.get witnessRBVec (j + 1)
          else if col == j + 1 then D30 * BVec.get witnessRBVec 0
          else 0
        lhs == rhs) = true := by
  rfl

theorem m30_indices_lt :
    M30Sparse.all (fun row => row.all fun ⟨k, _⟩ => decide (k < 30)) = true := by rfl

/-- Construct computable `Equiv.Perm (Fin 6)` from `tight30PermTuple[k]`. -/
def tuple6Apply (p : Nat × Nat × Nat × Nat × Nat × Nat) (i : Fin 6) : Fin 6 :=
  match i with
  | 0 => ⟨p.1 % 6, Nat.mod_lt _ (by decide)⟩
  | 1 => ⟨p.2.1 % 6, Nat.mod_lt _ (by decide)⟩
  | 2 => ⟨p.2.2.1 % 6, Nat.mod_lt _ (by decide)⟩
  | 3 => ⟨p.2.2.2.1 % 6, Nat.mod_lt _ (by decide)⟩
  | 4 => ⟨p.2.2.2.2.1 % 6, Nat.mod_lt _ (by decide)⟩
  | 5 => ⟨p.2.2.2.2.2 % 6, Nat.mod_lt _ (by decide)⟩

def tuple6Inv (p : Nat × Nat × Nat × Nat × Nat × Nat) (y : Fin 6) : Fin 6 :=
  match (List.finRange 6).find? (fun i => tuple6Apply p i == y) with
  | some i => i
  | none => 0

def tight30Perm (k : Fin 30) : Equiv.Perm (Fin 6) :=
  let p := tight30PermTuple.getD k.val (0, 0, 0, 0, 0, 0)
  have hleft : ∀ (k' : Fin 30) (i : Fin 6),
      tuple6Inv (tight30PermTuple.getD k'.val (0, 0, 0, 0, 0, 0))
        (tuple6Apply (tight30PermTuple.getD k'.val (0, 0, 0, 0, 0, 0)) i) = i := by decide
  have hright : ∀ (k' : Fin 30) (y : Fin 6),
      tuple6Apply (tight30PermTuple.getD k'.val (0, 0, 0, 0, 0, 0))
        (tuple6Inv (tight30PermTuple.getD k'.val (0, 0, 0, 0, 0, 0)) y) = y := by decide
  { toFun := tuple6Apply p, invFun := tuple6Inv p, left_inv := hleft k, right_inv := hright k }

private theorem tight30Perm_tuple_eq (k : Fin 30) :
    permToTuple6 (tight30Perm k) = tight30PermTuple.getD k.val (0, 0, 0, 0, 0, 0) := by
  have all : ∀ k' : Fin 30,
      permToTuple6 (tight30Perm k') = tight30PermTuple.getD k'.val (0, 0, 0, 0, 0, 0) := by
    decide
  exact all k

private theorem evalBVec5_addAt (t : BVec 5) (dst : Nat) (hdst : dst < 31) (c : Int) (x : Fin 31 → ℝ) :
    (∑ col : Fin 31, (BVec.get (BVec.addAt t dst c) col.val : ℝ) * x col) =
      (∑ col : Fin 31, (BVec.get t col.val : ℝ) * x col) + (c : ℝ) * x ⟨dst, hdst⟩ := by
  have hdst32 : dst < 2 ^ 5 := by omega
  have hterm : ∀ col : Fin 31,
      (BVec.get (BVec.addAt t dst c) col.val : ℝ) * x col =
        (BVec.get t col.val : ℝ) * x col + if col = ⟨dst, hdst⟩ then (c : ℝ) * x ⟨dst, hdst⟩ else 0 := by
    intro col
    have hcol32 : col.val < 2 ^ 5 := by have := col.isLt; omega
    rw [BVec.get_addAt t dst col.val c hdst32 hcol32]
    by_cases h : col = ⟨dst, hdst⟩
    · subst h; simp [add_mul]
    · have hne : col.val ≠ dst := fun heq => h (Fin.ext heq)
      simp [h, hne]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

private theorem eval_buildTightFromSparse (sp : List (Nat × Int))
    (p : Nat × Nat × Nat × Nat × Nat × Nat) (x : Fin 31 → ℝ) :
    (∑ col : Fin 31, (BVec.get (buildTightFromSparse sp p) col.val : ℝ) * x col) =
      evalSparseQLR5 sp p x := by
  have hfold : ∀ (l : List (Nat × Int)) (acc : BVec 5),
      (∑ col : Fin 31, (BVec.get (l.foldl (fun a ⟨j, c⟩ => BVec.addAt a (mask6ToCoord (permMask6T p (j + 1)) % 31) c) acc) col.val : ℝ) * x col) =
      (∑ col : Fin 31, (BVec.get acc col.val : ℝ) * x col) + evalSparseQLR5 l p x := by
    intro l
    induction l with
    | nil => intro acc; simp [evalSparseQLR5]
    | cons hd tl ih =>
      intro acc
      rcases hd with ⟨j, c⟩
      simp only [List.foldl_cons, evalSparseQLR5, List.map_cons, List.sum_cons]
      rw [ih, evalBVec5_addAt _ _ (Nat.mod_lt _ (by decide))]
      unfold evalSparseQLR5
      ring
  unfold buildTightFromSparse
  rw [hfold]
  simp [BVec.get_zero]

private theorem tight30Vec_dot_eq (k : Fin 30) (x : Fin 31 → ℝ) :
    (∑ col : Fin 31, (BVec.get (getTight30BVec k) col.val : ℝ) * x col) =
      evalQLR5Facet ⟨tight30ClassIdx.getD k.val 0 % 31, Nat.mod_lt _ (by decide)⟩ (tight30Perm k) x := by
  have hmt := List.all_eq_true.mp tight30_matches_ok k.val (List.mem_range.mpr k.isLt)
  have hclt : tight30ClassIdx.getD k.val 0 < 31 :=
    of_decide_eq_true (List.all_eq_true.mp tight30_class_lt k.val (List.mem_range.mpr k.isLt))
  have hmod : tight30ClassIdx.getD k.val 0 % 31 = tight30ClassIdx.getD k.val 0 := Nat.mod_eq_of_lt hclt
  have heq : ∀ col : Fin 31,
      BVec.get (getTight30BVec k) col.val =
      BVec.get (buildTightFromSparse (qlr5Sparse.getD (tight30ClassIdx.getD k.val 0) [])
        (tight30PermTuple.getD k.val (0, 0, 0, 0, 0, 0))) col.val := by
    intro col
    have h1 := BVec.eqScaled_sound 1 _ _ hmt col.val
    simpa [getTight30BVec] using h1
  simp_rw [heq]
  rw [eval_buildTightFromSparse]
  unfold evalQLR5Facet qlr5ClassSparse
  dsimp only [Fin.val_mk]
  rw [tight30Perm_tuple_eq, hmod]

/-- **Part 2 of M1 Theorem 5**: `witnessR` spans an extreme ray of `QLR_5`. -/
theorem witnessR_extreme_ray (x y : Fin 31 → ℝ) (hx : InQLR5 x) (hy : InQLR5 y)
    (hsum : ∀ col : Fin 31, x col + y col = witnessRReal col) :
    (∃ a : ℝ, 0 ≤ a ∧ ∀ col : Fin 31, x col = a * witnessRReal col) ∧
    (∃ b : ℝ, 0 ≤ b ∧ ∀ col : Fin 31, y col = b * witnessRReal col) := by
  have hfold_range : ∀ (n : Nat) (g : Nat → Int) (init : Int),
      (List.range n).foldl (fun acc i => acc + g i) init = init + ∑ i : Fin n, g i.val := by
    intro n g
    induction n with
    | zero => intro init; simp
    | succ m ihm =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihm, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  have htight_r : ∀ k : Fin 30,
      (∑ col : Fin 31, (BVec.get (getTight30BVec k) col.val : ℝ) * witnessRReal col) = 0 := by
    intro k
    have hv := List.all_eq_true.mp tight30_vanishes_on_r k.val (List.mem_range.mpr k.isLt)
    simp only [beq_iff_eq] at hv
    rw [hfold_range, zero_add] at hv
    have hc : ((∑ col : Fin 31, BVec.get (getTight30BVec k) col.val * BVec.get witnessRBVec col.val : Int) : ℝ) = 0 := by
      exact_mod_cast hv
    simpa [Int.cast_sum, Int.cast_mul, witnessRReal] using hc
  have htight_x : ∀ k : Fin 30, (∑ col : Fin 31, (BVec.get (getTight30BVec k) col.val : ℝ) * x col) = 0 := by
    intro k
    have hxk : 0 ≤ ∑ col : Fin 31, (BVec.get (getTight30BVec k) col.val : ℝ) * x col := by
      rw [tight30Vec_dot_eq]; exact hx _ _
    have hyk : 0 ≤ ∑ col : Fin 31, (BVec.get (getTight30BVec k) col.val : ℝ) * y col := by
      rw [tight30Vec_dot_eq]; exact hy _ _
    have hadd : (∑ col : Fin 31, (BVec.get (getTight30BVec k) col.val : ℝ) * x col) +
        (∑ col : Fin 31, (BVec.get (getTight30BVec k) col.val : ℝ) * y col) = 0 := by
      rw [← Finset.sum_add_distrib]
      have h' : ∀ col : Fin 31,
          (BVec.get (getTight30BVec k) col.val : ℝ) * x col + (BVec.get (getTight30BVec k) col.val : ℝ) * y col =
          (BVec.get (getTight30BVec k) col.val : ℝ) * witnessRReal col := by
        intro col; rw [← mul_add, hsum col]
      simp_rw [h']
      exact htight_r k
    linarith
  have hMF_fold : ∀ (l : List (Nat × Int)) (col : Fin 31) (init : Int),
      l.foldl (fun acc ⟨k, mc⟩ => acc + mc * BVec.get (tight30BVecs.getD k (BVec.zero 5)) col.val) init =
      init + (l.map fun ⟨k, mc⟩ => mc * BVec.get (tight30BVecs.getD k (BVec.zero 5)) col.val).sum := by
    intro l col
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init; rcases hd with ⟨k, mc⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; ring
  have hM30_len : M30Sparse.length = 30 := by decide
  have hx_prop : ∀ col : Fin 31, x col = (x 0 / 2) * witnessRReal col := by
    intro col
    by_cases h0 : col = 0
    · subst h0
      have hr0 : witnessRReal 0 = 2 := by unfold witnessRReal witnessRBVec; rfl
      rw [hr0]; ring
    · let j : Fin 30 := ⟨col.val - 1, by omega⟩
      have hj : col = j.succ := Fin.ext (by simp [j]; omega)
      let mrow := M30Sparse.getD j.val []
      have hrow_mem : mrow ∈ M30Sparse := by
        have hlt : j.val < M30Sparse.length := by omega
        have heq : mrow = M30Sparse[j.val]'hlt := by simp [mrow, hlt]
        rw [heq]; exact List.getElem_mem hlt
      have hrow_lt : ∀ pair ∈ mrow, pair.1 < 30 := fun pair hp =>
        of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp m30_indices_lt mrow hrow_mem) pair hp)
      have h0sum : (mrow.map fun ⟨k, mc⟩ =>
          (mc : ℝ) * ∑ c : Fin 31, (BVec.get (tight30BVecs.getD k (BVec.zero 5)) c.val : ℝ) * x c).sum = 0 := by
        have hgen : ∀ l : List (Nat × Int), (∀ pair ∈ l, pair.1 < 30) →
            (l.map fun ⟨k, mc⟩ => (mc : ℝ) * ∑ c : Fin 31, (BVec.get (tight30BVecs.getD k (BVec.zero 5)) c.val : ℝ) * x c).sum = 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons hd tl ih =>
            rcases hd with ⟨k, mc⟩
            have hk : k < 30 := hl (k, mc) (by simp)
            simp only [List.map_cons, List.sum_cons]
            have hz : (∑ c : Fin 31, (BVec.get (tight30BVecs.getD k (BVec.zero 5)) c.val : ℝ) * x c) = 0 :=
              htight_x ⟨k, hk⟩
            rw [hz, mul_zero, zero_add]
            exact ih (fun q hq => hl q (by simp [hq]))
        exact hgen mrow hrow_lt
      -- Swap list sum over `mrow` with `∑ c : Fin 31`
      have hswap : ∀ l : List (Nat × Int),
          (l.map fun ⟨k, mc⟩ => (mc : ℝ) * ∑ c : Fin 31, (BVec.get (tight30BVecs.getD k (BVec.zero 5)) c.val : ℝ) * x c).sum =
          ∑ c : Fin 31, (((l.map fun ⟨k, mc⟩ => mc * BVec.get (tight30BVecs.getD k (BVec.zero 5)) c.val).sum : Int) : ℝ) * x c := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          rcases hd with ⟨k, mc⟩
          simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, add_mul,
            Finset.sum_add_distrib]
          rw [ih, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun c _ => by ring
      rw [hswap] at h0sum
      have hMF : ∀ c : Fin 31,
          (((mrow.map fun ⟨k, mc⟩ => mc * BVec.get (tight30BVecs.getD k (BVec.zero 5)) c.val).sum : Int) : ℝ) =
          if c.val = 0 then -(D30 : ℝ) * witnessRReal j.succ
          else if c.val = j.val + 1 then (D30 : ℝ) * witnessRReal 0
          else 0 := by
        intro c
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp tight30_M30_identity j.val (List.mem_range.mpr j.isLt))
          c.val (List.mem_range.mpr c.isLt)
        simp only [beq_iff_eq] at h1
        rw [hMF_fold, zero_add] at h1
        have hc : (((mrow.map fun ⟨k, mc⟩ => mc * BVec.get (tight30BVecs.getD k (BVec.zero 5)) c.val).sum : Int) : ℝ) =
            ((if c = 0 then -D30 * BVec.get witnessRBVec (j.val + 1)
              else if c.val = j.val + 1 then D30 * BVec.get witnessRBVec 0
              else 0 : Int) : ℝ) := by
          exact_mod_cast h1
        rw [hc]
        by_cases hc0 : c = 0
        · simp [hc0, witnessRReal]
        · have hc0v : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
          by_cases hc1 : c.val = j.val + 1
          · simp [hc0, hc1, witnessRReal]
          · simp [hc0, hc0v, hc1]
      simp_rw [hMF] at h0sum
      have hcalc : (∑ c : Fin 31,
          (if c.val = 0 then -(D30 : ℝ) * witnessRReal j.succ
           else if c.val = j.val + 1 then (D30 : ℝ) * witnessRReal 0
           else 0) * x c) =
          -(D30 : ℝ) * witnessRReal j.succ * x 0 + (D30 : ℝ) * witnessRReal 0 * x j.succ := by
        have hsplit : ∀ c : Fin 31,
            (if c.val = 0 then -(D30 : ℝ) * witnessRReal j.succ
             else if c.val = j.val + 1 then (D30 : ℝ) * witnessRReal 0
             else 0) * x c =
            (if c = 0 then -(D30 : ℝ) * witnessRReal j.succ * x 0 else 0) +
            (if c = j.succ then (D30 : ℝ) * witnessRReal 0 * x j.succ else 0) := by
          intro c
          by_cases hc0 : c = 0
          · subst hc0
            have hne : (0 : Fin 31) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp [hne]
          · by_cases hc1 : c = j.succ
            · subst hc1; simp
            · have h1 : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
              have h2 : c.val ≠ j.val + 1 := fun h => hc1 (Fin.ext h)
              simp [hc0, hc1, h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp
      rw [hcalc] at h0sum
      have hr0 : witnessRReal 0 = 2 := by unfold witnessRReal witnessRBVec; rfl
      have hDpos : (0 : ℝ) < (D30 : ℝ) := by unfold D30; norm_num
      rw [hr0] at h0sum
      rw [hj]
      nlinarith
  have hpos_r : 0 < evalQLR5Facet ⟨0, by decide⟩ 1 witnessRReal := by
    have hint : ((qlr5ClassSparse ⟨0, by decide⟩).map fun ⟨j, c⟩ =>
        c * BVec.get witnessRBVec (mask6ToCoord (permMask6T (0, 1, 2, 3, 4, 5) (j + 1)) % 31)).sum = 8 := by
      decide
    have hr : evalQLR5Facet ⟨0, by decide⟩ 1 witnessRReal = 8 := by
      have hp1 : permToTuple6 (1 : Equiv.Perm (Fin 6)) = (0, 1, 2, 3, 4, 5) := rfl
      unfold evalQLR5Facet evalSparseQLR5
      rw [hp1]
      have hc : ((((qlr5ClassSparse ⟨0, by decide⟩).map fun ⟨j, c⟩ =>
          c * BVec.get witnessRBVec (mask6ToCoord (permMask6T (0, 1, 2, 3, 4, 5) (j + 1)) % 31)).sum : Int) : ℝ) = 8 := by
        exact_mod_cast hint
      have heq_map :
          ((((qlr5ClassSparse ⟨0, by decide⟩).map fun ⟨j, c⟩ =>
            c * BVec.get witnessRBVec (mask6ToCoord (permMask6T (0, 1, 2, 3, 4, 5) (j + 1)) % 31)).sum : Int) : ℝ) =
          ((qlr5ClassSparse ⟨0, by decide⟩).map fun ⟨j, c⟩ =>
            (c : ℝ) * witnessRReal ⟨mask6ToCoord (permMask6T (0, 1, 2, 3, 4, 5) (j + 1)) % 31, Nat.mod_lt _ (by decide)⟩).sum := by
        have hgen : ∀ l : List (Nat × Int),
            (((l.map fun ⟨j, c⟩ => c * BVec.get witnessRBVec (mask6ToCoord (permMask6T (0, 1, 2, 3, 4, 5) (j + 1)) % 31)).sum : Int) : ℝ) =
            (l.map fun ⟨j, c⟩ => (c : ℝ) * witnessRReal ⟨mask6ToCoord (permMask6T (0, 1, 2, 3, 4, 5) (j + 1)) % 31, Nat.mod_lt _ (by decide)⟩).sum := by
          intro l
          induction l with
          | nil => simp
          | cons hd tl ih =>
            rcases hd with ⟨j, c⟩
            simp [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, witnessRReal, ih]
        exact hgen _
      rw [← heq_map]
      exact hc
    linarith
  have hlin_eval : ∀ (a : ℝ) (z : Fin 31 → ℝ), (∀ col, z col = a * witnessRReal col) →
      evalQLR5Facet ⟨0, by decide⟩ 1 z = a * evalQLR5Facet ⟨0, by decide⟩ 1 witnessRReal := by
    intro a z hz
    unfold evalQLR5Facet evalSparseQLR5
    have hgen : ∀ l : List (Nat × Int),
        (l.map fun ⟨j, c⟩ => (c : ℝ) * z ⟨mask6ToCoord (permMask6T (permToTuple6 1) (j + 1)) % 31, Nat.mod_lt _ (by decide)⟩).sum =
        a * (l.map fun ⟨j, c⟩ => (c : ℝ) * witnessRReal ⟨mask6ToCoord (permMask6T (permToTuple6 1) (j + 1)) % 31, Nat.mod_lt _ (by decide)⟩).sum := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨j, c⟩
        simp only [List.map_cons, List.sum_cons]
        rw [ih, hz]
        ring
    exact hgen _
  have hx0_nonneg : 0 ≤ x 0 / 2 := by
    have hfx := hlin_eval (x 0 / 2) x hx_prop
    have hgx := hx ⟨0, by decide⟩ 1
    nlinarith
  have hy_prop : ∀ col : Fin 31, y col = (1 - x 0 / 2) * witnessRReal col := by
    intro col; linarith [hsum col, hx_prop col]
  have hy0_nonneg : 0 ≤ 1 - x 0 / 2 := by
    have hfy := hlin_eval (1 - x 0 / 2) y hy_prop
    have hgy := hy ⟨0, by decide⟩ 1
    nlinarith
  exact ⟨⟨x 0 / 2, hx0_nonneg, hx_prop⟩, ⟨1 - x 0 / 2, hy0_nonneg, hy_prop⟩⟩

/-! ## Part 3: Inequality `(★)` Valid on All Finite Abelian Subgroup Arrangements, Violated by `witnessR` -/

def starH (h : Finset (Fin 6) → ℝ) : ℝ :=
  h {0, 1, 2, 3} + h {0, 1, 4} + h {1, 2, 4} + h {0, 3, 4} +
  h {0, 1, 5} + h {1, 2, 5} + h {0, 3, 5} + h {0, 4, 5} -
  h {1, 2} - h {0, 1, 3} - h {0, 4} - h {0, 1, 2, 3, 4} -
  h {0, 5} - h {0, 1, 2, 5} - h {1, 4, 5} - h {0, 3, 4, 5}

def starS (S : PureEntropy 6) : ℝ :=
  S.val {1, 2, 3} + S.val {0, 1, 2, 3} + S.val {0, 1, 4} +
  2 * S.val {1, 2, 4} + 2 * S.val {0, 3, 4} + S.val {2, 3, 4} -
  2 * S.val {1, 2} - S.val {0, 1, 3} - S.val {0, 2, 3} - S.val {0, 4} -
  S.val {3, 4} - S.val {1, 2, 3, 4} - S.val {0, 1, 2, 3, 4}

def starVec (x : Fin 31 → ℝ) : ℝ :=
  x ⟨13, by decide⟩ + x ⟨14, by decide⟩ + x ⟨18, by decide⟩ +
  2 * x ⟨21, by decide⟩ + 2 * x ⟨24, by decide⟩ + x ⟨27, by decide⟩ -
  2 * x ⟨5, by decide⟩ - x ⟨10, by decide⟩ - x ⟨12, by decide⟩ - x ⟨16, by decide⟩ -
  x ⟨23, by decide⟩ - x ⟨29, by decide⟩ - x ⟨30, by decide⟩

theorem starH_liftS_eq_starS (S : PureEntropy 6) : starH (liftS S) = starS S := by
  have hc1 : Finset.univ \ ({0, 1, 5} : Finset (Fin 6)) = {2, 3, 4} := by decide
  have hc2 : Finset.univ \ ({1, 2, 5} : Finset (Fin 6)) = {0, 3, 4} := by decide
  have hc3 : Finset.univ \ ({0, 3, 5} : Finset (Fin 6)) = {1, 2, 4} := by decide
  have hc4 : Finset.univ \ ({0, 4, 5} : Finset (Fin 6)) = {1, 2, 3} := by decide
  have hc5 : Finset.univ \ ({0, 5} : Finset (Fin 6)) = {1, 2, 3, 4} := by decide
  have hc6 : Finset.univ \ ({0, 1, 2, 5} : Finset (Fin 6)) = {3, 4} := by decide
  have hc7 : Finset.univ \ ({1, 4, 5} : Finset (Fin 6)) = {0, 2, 3} := by decide
  have hc8 : Finset.univ \ ({0, 3, 4, 5} : Finset (Fin 6)) = {1, 2} := by decide
  have hp1 : S.val {0, 1, 5} = S.val {2, 3, 4} := by rw [← hc1, S.purity]
  have hp2 : S.val {1, 2, 5} = S.val {0, 3, 4} := by rw [← hc2, S.purity]
  have hp3 : S.val {0, 3, 5} = S.val {1, 2, 4} := by rw [← hc3, S.purity]
  have hp4 : S.val {0, 4, 5} = S.val {1, 2, 3} := by rw [← hc4, S.purity]
  have hp5 : S.val {0, 5} = S.val {1, 2, 3, 4} := by rw [← hc5, S.purity]
  have hp6 : S.val {0, 1, 2, 5} = S.val {3, 4} := by rw [← hc6, S.purity]
  have hp7 : S.val {1, 4, 5} = S.val {0, 2, 3} := by rw [← hc7, S.purity]
  have hp8 : S.val {0, 3, 4, 5} = S.val {1, 2} := by rw [← hc8, S.purity]
  unfold starH starS liftS
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  ring

theorem starH_nonneg_of_common_info (h : Polymatroid 6) (g : Polymatroid 7)
    (hext : ∀ X : Finset (Fin 6), g.val (embedFinset X) = h.val X)
    (hADZ : g.val {0, 3, 6} = h.val {0, 3})
    (hBEZ : g.val {1, 4, 6} = h.val {1, 4})
    (hZ : g.val {6} = h.val {0, 3} + h.val {1, 4} - h.val {0, 1, 3, 4}) :
    0 ≤ starH h.val := by
  have t0  := g.hCond_nonneg {6} {0, 1, 2, 3, 4, 5}
  have t1  := g.cmi_nonneg {5} {6} {0, 1, 2, 3, 4}
  have t2  := g.cmi_nonneg {0} {1} {6}
  have t3  := g.cmi_nonneg {0} {2} {1, 5, 6}
  have t4  := g.cmi_nonneg {0} {4} {1, 2, 3, 6}
  have t5  := g.cmi_nonneg {0} {6} {1, 2, 3, 4, 5}
  have t6  := g.cmi_nonneg {0} {6} {1, 4}
  have t7  := g.cmi_nonneg {1} {3} {0, 4, 6}
  have t8  := g.cmi_nonneg {1} {3} {0, 6}
  have t9  := g.cmi_nonneg {1} {6} {0, 2, 3, 4, 5}
  have t10 := g.cmi_nonneg {1} {6} {0, 5}
  have t11 := g.cmi_nonneg {2} {6} {1, 3, 4, 5}
  have t12 := g.cmi_nonneg {2} {6} {0, 3, 4, 5}
  have t13 := g.cmi_nonneg {2} {6} {0, 1, 3, 4}
  have t14 := g.cmi_nonneg {2} {6} {1, 4}
  have t15 := g.cmi_nonneg {2} {6} {0, 1, 3}
  have t16 := g.cmi_nonneg {3} {4} {0, 5, 6}
  have t17 := g.cmi_nonneg {3} {4} {1, 2, 6}
  have t18 := g.cmi_nonneg {3} {6} {0, 1, 2, 4, 5}
  have t19 := g.cmi_nonneg {3} {6} {1, 4, 5}
  have t20 := g.cmi_nonneg {4} {5} {1, 6}
  have t21 := g.cmi_nonneg {4} {6} {0, 1, 2, 5}
  have t22 := g.cmi_nonneg {4} {6} {0, 3}
  have t23 := g.cmi_nonneg {5} {6} {0, 4}
  have t24 := g.cmi_nonneg {5} {6} {0, 3}
  have t25 := g.cmi_nonneg {5} {6} {1, 2}
  have e_ABCD   : g.val {0, 1, 2, 3} = h.val {0, 1, 2, 3} := by simpa [embedFinset] using hext {0, 1, 2, 3}
  have e_ABE    : g.val {0, 1, 4} = h.val {0, 1, 4} := by simpa [embedFinset] using hext {0, 1, 4}
  have e_BCE    : g.val {1, 2, 4} = h.val {1, 2, 4} := by simpa [embedFinset] using hext {1, 2, 4}
  have e_ADE    : g.val {0, 3, 4} = h.val {0, 3, 4} := by simpa [embedFinset] using hext {0, 3, 4}
  have e_ABF    : g.val {0, 1, 5} = h.val {0, 1, 5} := by simpa [embedFinset] using hext {0, 1, 5}
  have e_BCF    : g.val {1, 2, 5} = h.val {1, 2, 5} := by simpa [embedFinset] using hext {1, 2, 5}
  have e_ADF    : g.val {0, 3, 5} = h.val {0, 3, 5} := by simpa [embedFinset] using hext {0, 3, 5}
  have e_AEF    : g.val {0, 4, 5} = h.val {0, 4, 5} := by simpa [embedFinset] using hext {0, 4, 5}
  have e_BC     : g.val {1, 2} = h.val {1, 2} := by simpa [embedFinset] using hext {1, 2}
  have e_ABD    : g.val {0, 1, 3} = h.val {0, 1, 3} := by simpa [embedFinset] using hext {0, 1, 3}
  have e_AE     : g.val {0, 4} = h.val {0, 4} := by simpa [embedFinset] using hext {0, 4}
  have e_ABCDE  : g.val {0, 1, 2, 3, 4} = h.val {0, 1, 2, 3, 4} := by simpa [embedFinset] using hext {0, 1, 2, 3, 4}
  have e_AF     : g.val {0, 5} = h.val {0, 5} := by simpa [embedFinset] using hext {0, 5}
  have e_ABCF   : g.val {0, 1, 2, 5} = h.val {0, 1, 2, 5} := by simpa [embedFinset] using hext {0, 1, 2, 5}
  have e_BEF    : g.val {1, 4, 5} = h.val {1, 4, 5} := by simpa [embedFinset] using hext {1, 4, 5}
  have e_ADEF   : g.val {0, 3, 4, 5} = h.val {0, 3, 4, 5} := by simpa [embedFinset] using hext {0, 3, 4, 5}
  have e_AD     : g.val {0, 3} = h.val {0, 3} := by simpa [embedFinset] using hext {0, 3}
  have e_BE     : g.val {1, 4} = h.val {1, 4} := by simpa [embedFinset] using hext {1, 4}
  have e_ABDE   : g.val {0, 1, 3, 4} = h.val {0, 1, 3, 4} := by simpa [embedFinset] using hext {0, 1, 3, 4}
  have u0   : ({6} : Finset (Fin 7)) ∪ {0, 1, 2, 3, 4, 5} = {0, 1, 2, 3, 4, 5, 6} := by decide
  have u1a  : ({5} : Finset (Fin 7)) ∪ {0, 1, 2, 3, 4} = {0, 1, 2, 3, 4, 5} := by decide
  have u1b  : ({6} : Finset (Fin 7)) ∪ {0, 1, 2, 3, 4} = {0, 1, 2, 3, 4, 6} := by decide
  have u1c  : ({5} : Finset (Fin 7)) ∪ {6} ∪ {0, 1, 2, 3, 4} = {0, 1, 2, 3, 4, 5, 6} := by decide
  have u2a  : ({0} : Finset (Fin 7)) ∪ {6} = {0, 6} := by decide
  have u2b  : ({1} : Finset (Fin 7)) ∪ {6} = {1, 6} := by decide
  have u2c  : ({0} : Finset (Fin 7)) ∪ {1} ∪ {6} = {0, 1, 6} := by decide
  have u3a  : ({0} : Finset (Fin 7)) ∪ {1, 5, 6} = {0, 1, 5, 6} := by decide
  have u3b  : ({2} : Finset (Fin 7)) ∪ {1, 5, 6} = {1, 2, 5, 6} := by decide
  have u3c  : ({0} : Finset (Fin 7)) ∪ {2} ∪ {1, 5, 6} = {0, 1, 2, 5, 6} := by decide
  have u4a  : ({0} : Finset (Fin 7)) ∪ {1, 2, 3, 6} = {0, 1, 2, 3, 6} := by decide
  have u4b  : ({4} : Finset (Fin 7)) ∪ {1, 2, 3, 6} = {1, 2, 3, 4, 6} := by decide
  have u4c  : ({0} : Finset (Fin 7)) ∪ {4} ∪ {1, 2, 3, 6} = {0, 1, 2, 3, 4, 6} := by decide
  have u5a  : ({0} : Finset (Fin 7)) ∪ {1, 2, 3, 4, 5} = {0, 1, 2, 3, 4, 5} := by decide
  have u5b  : ({6} : Finset (Fin 7)) ∪ {1, 2, 3, 4, 5} = {1, 2, 3, 4, 5, 6} := by decide
  have u6a  : ({0} : Finset (Fin 7)) ∪ {1, 4} = {0, 1, 4} := by decide
  have u6b  : ({6} : Finset (Fin 7)) ∪ {1, 4} = {1, 4, 6} := by decide
  have u7a  : ({1} : Finset (Fin 7)) ∪ {0, 4, 6} = {0, 1, 4, 6} := by decide
  have u7b  : ({3} : Finset (Fin 7)) ∪ {0, 4, 6} = {0, 3, 4, 6} := by decide
  have u7c  : ({1} : Finset (Fin 7)) ∪ {3} ∪ {0, 4, 6} = {0, 1, 3, 4, 6} := by decide
  have u8a  : ({1} : Finset (Fin 7)) ∪ {0, 6} = {0, 1, 6} := by decide
  have u8b  : ({3} : Finset (Fin 7)) ∪ {0, 6} = {0, 3, 6} := by decide
  have u8c  : ({1} : Finset (Fin 7)) ∪ {3} ∪ {0, 6} = {0, 1, 3, 6} := by decide
  have u9a  : ({1} : Finset (Fin 7)) ∪ {0, 2, 3, 4, 5} = {0, 1, 2, 3, 4, 5} := by decide
  have u9b  : ({6} : Finset (Fin 7)) ∪ {0, 2, 3, 4, 5} = {0, 2, 3, 4, 5, 6} := by decide
  have u10a : ({1} : Finset (Fin 7)) ∪ {0, 5} = {0, 1, 5} := by decide
  have u10b : ({6} : Finset (Fin 7)) ∪ {0, 5} = {0, 5, 6} := by decide
  have u11a : ({2} : Finset (Fin 7)) ∪ {1, 3, 4, 5} = {1, 2, 3, 4, 5} := by decide
  have u11b : ({6} : Finset (Fin 7)) ∪ {1, 3, 4, 5} = {1, 3, 4, 5, 6} := by decide
  have u11c : ({2} : Finset (Fin 7)) ∪ {6} ∪ {1, 3, 4, 5} = {1, 2, 3, 4, 5, 6} := by decide
  have u12a : ({2} : Finset (Fin 7)) ∪ {0, 3, 4, 5} = {0, 2, 3, 4, 5} := by decide
  have u12b : ({6} : Finset (Fin 7)) ∪ {0, 3, 4, 5} = {0, 3, 4, 5, 6} := by decide
  have u12c : ({2} : Finset (Fin 7)) ∪ {6} ∪ {0, 3, 4, 5} = {0, 2, 3, 4, 5, 6} := by decide
  have u13a : ({2} : Finset (Fin 7)) ∪ {0, 1, 3, 4} = {0, 1, 2, 3, 4} := by decide
  have u13b : ({6} : Finset (Fin 7)) ∪ {0, 1, 3, 4} = {0, 1, 3, 4, 6} := by decide
  have u13c : ({2} : Finset (Fin 7)) ∪ {6} ∪ {0, 1, 3, 4} = {0, 1, 2, 3, 4, 6} := by decide
  have u14a : ({2} : Finset (Fin 7)) ∪ {1, 4} = {1, 2, 4} := by decide
  have u14c : ({2} : Finset (Fin 7)) ∪ {6} ∪ {1, 4} = {1, 2, 4, 6} := by decide
  have u15a : ({2} : Finset (Fin 7)) ∪ {0, 1, 3} = {0, 1, 2, 3} := by decide
  have u15b : ({6} : Finset (Fin 7)) ∪ {0, 1, 3} = {0, 1, 3, 6} := by decide
  have u15c : ({2} : Finset (Fin 7)) ∪ {6} ∪ {0, 1, 3} = {0, 1, 2, 3, 6} := by decide
  have u16a : ({3} : Finset (Fin 7)) ∪ {0, 5, 6} = {0, 3, 5, 6} := by decide
  have u16b : ({4} : Finset (Fin 7)) ∪ {0, 5, 6} = {0, 4, 5, 6} := by decide
  have u16c : ({3} : Finset (Fin 7)) ∪ {4} ∪ {0, 5, 6} = {0, 3, 4, 5, 6} := by decide
  have u17a : ({3} : Finset (Fin 7)) ∪ {1, 2, 6} = {1, 2, 3, 6} := by decide
  have u17b : ({4} : Finset (Fin 7)) ∪ {1, 2, 6} = {1, 2, 4, 6} := by decide
  have u17c : ({3} : Finset (Fin 7)) ∪ {4} ∪ {1, 2, 6} = {1, 2, 3, 4, 6} := by decide
  have u18a : ({3} : Finset (Fin 7)) ∪ {0, 1, 2, 4, 5} = {0, 1, 2, 3, 4, 5} := by decide
  have u18b : ({6} : Finset (Fin 7)) ∪ {0, 1, 2, 4, 5} = {0, 1, 2, 4, 5, 6} := by decide
  have u18c : ({3} : Finset (Fin 7)) ∪ {6} ∪ {0, 1, 2, 4, 5} = {0, 1, 2, 3, 4, 5, 6} := by decide
  have u19a : ({3} : Finset (Fin 7)) ∪ {1, 4, 5} = {1, 3, 4, 5} := by decide
  have u19b : ({6} : Finset (Fin 7)) ∪ {1, 4, 5} = {1, 4, 5, 6} := by decide
  have u19c : ({3} : Finset (Fin 7)) ∪ {6} ∪ {1, 4, 5} = {1, 3, 4, 5, 6} := by decide
  have u20a : ({4} : Finset (Fin 7)) ∪ {1, 6} = {1, 4, 6} := by decide
  have u20b : ({5} : Finset (Fin 7)) ∪ {1, 6} = {1, 5, 6} := by decide
  have u20c : ({4} : Finset (Fin 7)) ∪ {5} ∪ {1, 6} = {1, 4, 5, 6} := by decide
  have u21a : ({4} : Finset (Fin 7)) ∪ {0, 1, 2, 5} = {0, 1, 2, 4, 5} := by decide
  have u21b : ({6} : Finset (Fin 7)) ∪ {0, 1, 2, 5} = {0, 1, 2, 5, 6} := by decide
  have u21c : ({4} : Finset (Fin 7)) ∪ {6} ∪ {0, 1, 2, 5} = {0, 1, 2, 4, 5, 6} := by decide
  have u22a : ({4} : Finset (Fin 7)) ∪ {0, 3} = {0, 3, 4} := by decide
  have u22b : ({6} : Finset (Fin 7)) ∪ {0, 3} = {0, 3, 6} := by decide
  have u22c : ({4} : Finset (Fin 7)) ∪ {6} ∪ {0, 3} = {0, 3, 4, 6} := by decide
  have u23a : ({5} : Finset (Fin 7)) ∪ {0, 4} = {0, 4, 5} := by decide
  have u23b : ({6} : Finset (Fin 7)) ∪ {0, 4} = {0, 4, 6} := by decide
  have u23c : ({5} : Finset (Fin 7)) ∪ {6} ∪ {0, 4} = {0, 4, 5, 6} := by decide
  have u24a : ({5} : Finset (Fin 7)) ∪ {0, 3} = {0, 3, 5} := by decide
  have u24c : ({5} : Finset (Fin 7)) ∪ {6} ∪ {0, 3} = {0, 3, 5, 6} := by decide
  have u25a : ({5} : Finset (Fin 7)) ∪ {1, 2} = {1, 2, 5} := by decide
  have u25b : ({6} : Finset (Fin 7)) ∪ {1, 2} = {1, 2, 6} := by decide
  have u25c : ({5} : Finset (Fin 7)) ∪ {6} ∪ {1, 2} = {1, 2, 5, 6} := by decide
  have u5c  : ({0, 6} : Finset (Fin 7)) ∪ {1, 2, 3, 4, 5} = {0, 1, 2, 3, 4, 5, 6} := by decide
  have u6c  : ({0, 6} : Finset (Fin 7)) ∪ {1, 4} = {0, 1, 4, 6} := by decide
  have u9c  : ({1, 6} : Finset (Fin 7)) ∪ {0, 2, 3, 4, 5} = {0, 1, 2, 3, 4, 5, 6} := by decide
  have u10c : ({1, 6} : Finset (Fin 7)) ∪ {0, 5} = {0, 1, 5, 6} := by decide
  have hid : starH h.val =
      5 * g.hCond {6} {0, 1, 2, 3, 4, 5} +
      2 * g.cmi {5} {6} {0, 1, 2, 3, 4} +
      g.cmi {0} {1} {6} + g.cmi {0} {2} {1, 5, 6} + g.cmi {0} {4} {1, 2, 3, 6} +
      g.cmi {0} {6} {1, 2, 3, 4, 5} + g.cmi {0} {6} {1, 4} +
      g.cmi {1} {3} {0, 4, 6} + g.cmi {1} {3} {0, 6} +
      g.cmi {1} {6} {0, 2, 3, 4, 5} + g.cmi {1} {6} {0, 5} +
      g.cmi {2} {6} {1, 3, 4, 5} + g.cmi {2} {6} {0, 3, 4, 5} +
      g.cmi {2} {6} {0, 1, 3, 4} + g.cmi {2} {6} {1, 4} + g.cmi {2} {6} {0, 1, 3} +
      g.cmi {3} {4} {0, 5, 6} + g.cmi {3} {4} {1, 2, 6} +
      g.cmi {3} {6} {0, 1, 2, 4, 5} + g.cmi {3} {6} {1, 4, 5} +
      g.cmi {4} {5} {1, 6} + g.cmi {4} {6} {0, 1, 2, 5} + g.cmi {4} {6} {0, 3} +
      g.cmi {5} {6} {0, 4} + g.cmi {5} {6} {0, 3} + g.cmi {5} {6} {1, 2} := by
    unfold starH Polymatroid.hCond Polymatroid.cmi
    simp only [u0, u1a, u1b, u1c, u2a, u2b, u2c, u3a, u3b, u3c, u4a, u4b, u4c, u5a, u5b, u5c,
      u6a, u6b, u6c, u7a, u7b, u7c, u8a, u8b, u8c, u9a, u9b, u9c, u10a, u10b, u10c,
      u11a, u11b, u11c, u12a, u12b, u12c, u13a, u13b, u13c, u14a, u14c, u15a, u15b, u15c,
      u16a, u16b, u16c, u17a, u17b, u17c, u18a, u18b, u18c, u19a, u19b, u19c, u20a, u20b, u20c,
      u21a, u21b, u21c, u22a, u22b, u22c, u23a, u23b, u23c, u24a, u24c, u25a, u25b, u25c,
      hADZ, hBEZ, hZ,
      e_ABCD, e_ABE, e_BCE, e_ADE, e_ABF, e_BCF, e_ADF, e_AEF,
      e_BC, e_ABD, e_AE, e_ABCDE, e_AF, e_ABCF, e_BEF, e_ADEF,
      e_AD, e_BE, e_ABDE]
    ring
  rw [hid]
  linarith

theorem starS_nonneg_of_abelian {V : Type*} [AddCommGroup V] [Fintype V]
    (U : Fin 6 → AddSubgroup V) (S : PureEntropy 6)
    (hlift : ∀ X : Finset (Fin 6), liftS S X = (subgroupPolymatroid U).val X) :
    0 ≤ starS S := by
  have hS : starH (liftS S) = starH (subgroupPolymatroid U).val := by
    unfold starH; simp only [hlift]
  rw [← starH_liftS_eq_starS, hS]
  rcases subgroup_has_common_information U {0, 3} {1, 4} with ⟨g, hext, hP, hQ, hZ⟩
  have eADZ : embedFinset ({0, 3} : Finset (Fin 6)) ∪ {Fin.last 6} = {0, 3, 6} := by decide
  have eBEZ : embedFinset ({1, 4} : Finset (Fin 6)) ∪ {Fin.last 6} = {1, 4, 6} := by decide
  have eABDE : ({0, 3} : Finset (Fin 6)) ∪ {1, 4} = {0, 1, 3, 4} := by decide
  rw [eADZ] at hP; rw [eBEZ] at hQ; rw [eABDE] at hZ
  exact starH_nonneg_of_common_info (subgroupPolymatroid U) g hext hP hQ hZ

theorem starVec_witnessR : starVec witnessRReal = -1 := by
  have hint :
      BVec.get witnessRBVec 13 + BVec.get witnessRBVec 14 + BVec.get witnessRBVec 18 +
      2 * BVec.get witnessRBVec 21 + 2 * BVec.get witnessRBVec 24 + BVec.get witnessRBVec 27 -
      2 * BVec.get witnessRBVec 5 - BVec.get witnessRBVec 10 - BVec.get witnessRBVec 12 -
      BVec.get witnessRBVec 16 - BVec.get witnessRBVec 23 - BVec.get witnessRBVec 29 -
      BVec.get witnessRBVec 30 = -1 := by rfl
  unfold starVec witnessRReal
  have hcast : ((BVec.get witnessRBVec 13 + BVec.get witnessRBVec 14 + BVec.get witnessRBVec 18 +
      2 * BVec.get witnessRBVec 21 + 2 * BVec.get witnessRBVec 24 + BVec.get witnessRBVec 27 -
      2 * BVec.get witnessRBVec 5 - BVec.get witnessRBVec 10 - BVec.get witnessRBVec 12 -
      BVec.get witnessRBVec 16 - BVec.get witnessRBVec 23 - BVec.get witnessRBVec 29 -
      BVec.get witnessRBVec 30 : Int) : ℝ) = -1 := by exact_mod_cast hint
  push_cast at hcast
  exact hcast

def RealizedByAbelian5 (x : Fin 31 → ℝ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Fintype V) (U : Fin 6 → AddSubgroup V) (S : PureEntropy 6),
    (∀ X : Finset (Fin 6), liftS S X = (@subgroupPolymatroid V _ _ _ U).val X) ∧
    (∀ j : Fin 31, x j = S.val (Finset.univ.filter fun i : Fin 6 => ((j.val + 1) >>> i.val) % 2 = 1))

theorem starVec_nonneg_of_realizedByAbelian5 {x : Fin 31 → ℝ} (hx : RealizedByAbelian5 x) :
    0 ≤ starVec x := by
  rcases hx with ⟨V, _, _, U, S, hlift, hcoord⟩
  have heq : starVec x = starS S := by
    unfold starVec starS
    simp only [hcoord]
    have f13 : (Finset.univ.filter fun i : Fin 6 => ((13 + 1) >>> i.val) % 2 = 1) = {1, 2, 3} := by decide
    have f14 : (Finset.univ.filter fun i : Fin 6 => ((14 + 1) >>> i.val) % 2 = 1) = {0, 1, 2, 3} := by decide
    have f18 : (Finset.univ.filter fun i : Fin 6 => ((18 + 1) >>> i.val) % 2 = 1) = {0, 1, 4} := by decide
    have f21 : (Finset.univ.filter fun i : Fin 6 => ((21 + 1) >>> i.val) % 2 = 1) = {1, 2, 4} := by decide
    have f24 : (Finset.univ.filter fun i : Fin 6 => ((24 + 1) >>> i.val) % 2 = 1) = {0, 3, 4} := by decide
    have f27 : (Finset.univ.filter fun i : Fin 6 => ((27 + 1) >>> i.val) % 2 = 1) = {2, 3, 4} := by decide
    have f5  : (Finset.univ.filter fun i : Fin 6 => ((5 + 1) >>> i.val) % 2 = 1) = {1, 2} := by decide
    have f10 : (Finset.univ.filter fun i : Fin 6 => ((10 + 1) >>> i.val) % 2 = 1) = {0, 1, 3} := by decide
    have f12 : (Finset.univ.filter fun i : Fin 6 => ((12 + 1) >>> i.val) % 2 = 1) = {0, 2, 3} := by decide
    have f16 : (Finset.univ.filter fun i : Fin 6 => ((16 + 1) >>> i.val) % 2 = 1) = {0, 4} := by decide
    have f23 : (Finset.univ.filter fun i : Fin 6 => ((23 + 1) >>> i.val) % 2 = 1) = {3, 4} := by decide
    have f29 : (Finset.univ.filter fun i : Fin 6 => ((29 + 1) >>> i.val) % 2 = 1) = {1, 2, 3, 4} := by decide
    have f30 : (Finset.univ.filter fun i : Fin 6 => ((30 + 1) >>> i.val) % 2 = 1) = {0, 1, 2, 3, 4} := by decide
    simp only [f13, f14, f18, f21, f24, f27, f5, f10, f12, f16, f23, f29, f30]
  rw [heq]
  exact starS_nonneg_of_abelian U S hlift

/-- **M1 Theorem 5 (Five-party strict separation)**: `witnessR` lies in `QLR_5`, spans an
extreme ray of `QLR_5`, and lies strictly outside the stabilizer conic hull `Stab_5`. -/
theorem thm5_five_party_strict_separation :
    InQLR5 witnessRReal ∧
    (∀ x y : Fin 31 → ℝ, InQLR5 x → InQLR5 y → (∀ col, x col + y col = witnessRReal col) →
      (∃ a : ℝ, 0 ≤ a ∧ ∀ col, x col = a * witnessRReal col) ∧
      (∃ b : ℝ, 0 ≤ b ∧ ∀ col, y col = b * witnessRReal col)) ∧
    (∀ (k : ℕ) (w : Fin k → ℝ) (xs : Fin k → (Fin 31 → ℝ)),
      (∀ i, 0 ≤ w i) → (∀ i, RealizedByAbelian5 (xs i)) →
      ¬ (∀ col : Fin 31, witnessRReal col = ∑ i : Fin k, w i * xs i col)) := by
  refine ⟨witnessR_in_QLR5, witnessR_extreme_ray, ?_⟩
  intro k w xs hw hxs heq
  have hlin : starVec witnessRReal = ∑ i : Fin k, w i * starVec (xs i) := by
    unfold starVec
    simp only [heq, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hmul2 : ∀ c : Fin 31, 2 * ∑ i : Fin k, w i * xs i c = ∑ i : Fin k, w i * (2 * xs i c) := by
      intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [hmul2]
  have hnonneg : 0 ≤ ∑ i : Fin k, w i * starVec (xs i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (starVec_nonneg_of_realizedByAbelian5 (hxs i))
  linarith [starVec_witnessR]

end M1Lean
