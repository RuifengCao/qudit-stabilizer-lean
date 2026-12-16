module

public import M1Lean.AbelianJI
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Transfer Lemma, the 67-Term Inequality `f_9`, and Six-Party Odd-Dimension Separation
(M1 Supplementary Lemma 5.1 & Theorem 2)

Formalizes the complete proof of M1 Supplementary Note 5 (`appF_transfer.tex`) and Theorem 2:
1. `lemma5_1_transfer`: for any subgroup arrangement `U : Fin 7 → AddSubgroup V` in a finite
   abelian group `V`, the derived Fano-line family `Fhat U` satisfies bounds (i)–(iv) of
   Supplementary Lemma 5.1.
2. `f9_nonneg_of_odd`: for every finite abelian group `V` of odd order and every
   `U : Fin 7 → AddSubgroup V`, the exact 67-term linear form `form_f9` (Eq. S5) is nonnegative.
3. `thm2_six_party_odd_excludes_fano`: on the self-dual lift `liftS steanePureS` of the
   6-party pure Steane stabilizer state (Fano matroid lift `h_F = r_F + r_F^*`),
   `evalSparse7 form_f9 (liftS steanePureS) = -3 * Real.log 2 < 0`, strictly separating
   the Steane state from the conic hull of all odd-order abelian subgroup arrangements, while
   `(f_9 + f_9 ∘ Dual)(h_F) = -6 < 0` shows `f_9` is not blind on the self-dual slice.
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

/-! ## Exact 67-Term Inequality `f_9` (M1 Eq. S5) and Pure-Kernel `BVec` Verification Helpers -/

/-- The exact 67-term six-party odd-dimension inequality `f_9` of M1 Supplementary Eq. (S5).
Systems are indexed `0=A, 1=B, 2=C, 3=W, 4=X, 5=Y, 6=Z`. -/
def form_f9 : List (Nat × Int) := [
  (1, 36), (2, 45), (4, 54), (8, 18), (16, 21), (32, 21), (64, 45),
  (3, -10), (5, -10), (9, -42), (17, -42), (33, -45), (65, -13), (6, -22), (10, -51),
  (18, -36), (34, -42), (66, -10), (12, -36), (20, -51), (36, -51), (68, -10),
  (24, -13), (40, -10), (72, -51), (48, -13), (80, -51), (96, -51), (7, -36),
  (11, 103), (67, -9), (21, 103), (69, -9), (97, 100), (38, 115),
  (70, -9), (82, 88), (76, 88), (56, 36), (71, 48), (51, 92),
  (45, 92), (89, 104), (30, 98), (106, 98), (116, 98), (31, -42),
  (47, -42), (79, -14), (55, -42), (87, -14), (103, -20),
  (59, -14), (91, -42), (107, -42), (115, -36), (61, -14),
  (93, -42), (109, -36), (117, -42), (121, -20), (62, -20),
  (94, -36), (110, -42), (118, -42), (122, -14), (124, -14)
]

/-- Balanced tree of 8-term chunks matching `form_f9` for fast kernel `BVec 7` construction. -/
def formTree_f9 : BTree (List (Nat × Int)) :=
  BTree.branch
    (BTree.branch
      (BTree.branch
        (BTree.leaf [(1, 36), (2, 45), (4, 54), (8, 18), (16, 21), (32, 21), (64, 45), (3, -10)])
        (BTree.leaf [(5, -10), (9, -42), (17, -42), (33, -45), (65, -13), (6, -22), (10, -51), (18, -36)]))
      (BTree.branch
        (BTree.leaf [(34, -42), (66, -10), (12, -36), (20, -51), (36, -51), (68, -10), (24, -13), (40, -10)])
        (BTree.leaf [(72, -51), (48, -13), (80, -51), (96, -51), (7, -36), (11, 103), (67, -9), (21, 103)])))
    (BTree.branch
      (BTree.branch
        (BTree.leaf [(69, -9), (97, 100), (38, 115), (70, -9), (82, 88), (76, 88), (56, 36), (71, 48)])
        (BTree.leaf [(51, 92), (45, 92), (89, 104), (30, 98), (106, 98), (116, 98), (31, -42), (47, -42)]))
      (BTree.branch
        (BTree.leaf [(79, -14), (55, -42), (87, -14), (103, -20), (59, -14), (91, -42), (107, -42), (115, -36)])
        (BTree.branch
          (BTree.leaf [(61, -14), (93, -42), (109, -36), (117, -42), (121, -20), (62, -20), (94, -36), (110, -42)])
          (BTree.leaf [(118, -42), (122, -14), (124, -14)]))))

/-- Build a `BVec 7` directly from a sparse chunk of `(mask, coeff)` pairs. -/
def sparseChunkToBVec7 : List (Nat × Int) → BVec 7
  | [] => BVec.zero 7
  | (m, c) :: rest => BVec.addAt (sparseChunkToBVec7 rest) m c

/-- Build a `BVec 7` directly from a balanced tree of sparse chunks. -/
def sparseTreeToBVec7 : BTree (List (Nat × Int)) → BVec 7
  | .empty => BVec.zero 7
  | .leaf l => sparseChunkToBVec7 l
  | .branch l r => BVec.add (sparseTreeToBVec7 l) (sparseTreeToBVec7 r)

private theorem eval_sparseChunkToBVec7 (l : List (Nat × Int)) (hl : sparseChunkValid l = true)
    (h : Finset (Fin 7) → ℝ) :
    evalBVec7 (sparseChunkToBVec7 l) h = evalSparse7 l h := by
  induction l with
  | nil => simp [sparseChunkToBVec7, evalBVec7_zero, evalSparse7]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [sparseChunkValid, List.all_cons, Bool.and_eq_true] at hl
    have hm : m < 128 := of_decide_eq_true hl.1
    simp only [sparseChunkToBVec7, evalSparse7]
    rw [evalBVec7_addAt _ m hm, ih hl.2]
    ring

private theorem eval_sparseTreeToBVec7 (ft : BTree (List (Nat × Int))) (hf : sparseTreeValid ft = true)
    (h : Finset (Fin 7) → ℝ) :
    evalBVec7 (sparseTreeToBVec7 ft) h = evalSparse7 ft.flatten h := by
  induction ft with
  | empty => simp [sparseTreeToBVec7, BTree.flatten, evalBVec7_zero, evalSparse7]
  | leaf l =>
    simp only [sparseTreeValid] at hf
    exact eval_sparseChunkToBVec7 l hf h
  | branch l r ihl ihr =>
    simp only [sparseTreeValid, Bool.and_eq_true] at hf
    simp only [sparseTreeToBVec7, BTree.flatten]
    rw [evalBVec7_add, ihl hf.1, ihr hf.2]
    have happ : ∀ (l1 l2 : List (Nat × Int)), evalSparse7 (l1 ++ l2) h = evalSparse7 l1 h + evalSparse7 l2 h := by
      intro l1 l2
      induction l1 with
      | nil => simp [evalSparse7]
      | cons hd tl ih => rcases hd with ⟨m, c⟩; simp only [List.cons_append, evalSparse7, ih]; ring
    rw [happ]

/-! ## Derived Fano-Line Family and Supplementary Lemma 5.1 (Transfer Lemma) -/

section TransferLemma

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- Piece `F_i^ℓ = U_i ∩ (U_j + U_k)` generated within a Fano line `ℓ = {i, j, k}`. -/
def fanoPiece (U : Fin 7 → AddSubgroup V) (i j k : Fin 7) : AddSubgroup V :=
  U i ⊓ (U j ⊔ U k)

/-- The derived Fano-line subgroup arrangement `F̂_i = F_i^{ℓ₁} + F_i^{ℓ₂} + F_i^{ℓ₃}` of M1 Eq. (11). -/
def fanoFhat (U : Fin 7 → AddSubgroup V) : Fin 7 → AddSubgroup V
  | ⟨0, _⟩ => fanoPiece U 0 1 3 ⊔ fanoPiece U 0 2 4 ⊔ fanoPiece U 0 5 6
  | ⟨1, _⟩ => fanoPiece U 1 0 3 ⊔ fanoPiece U 1 2 5 ⊔ fanoPiece U 1 4 6
  | ⟨2, _⟩ => fanoPiece U 2 0 4 ⊔ fanoPiece U 2 1 5 ⊔ fanoPiece U 2 3 6
  | ⟨3, _⟩ => fanoPiece U 3 0 1 ⊔ fanoPiece U 3 2 6 ⊔ fanoPiece U 3 4 5
  | ⟨4, _⟩ => fanoPiece U 4 0 2 ⊔ fanoPiece U 4 1 6 ⊔ fanoPiece U 4 3 5
  | ⟨5, _⟩ => fanoPiece U 5 0 6 ⊔ fanoPiece U 5 1 2 ⊔ fanoPiece U 5 3 4
  | ⟨6, _⟩ => fanoPiece U 6 0 5 ⊔ fanoPiece U 6 1 4 ⊔ fanoPiece U 6 2 3

omit [Fintype V] in
theorem fanoFhat_le (U : Fin 7 → AddSubgroup V) (i : Fin 7) : fanoFhat U i ≤ U i := by
  fin_cases i <;> exact sup_le (sup_le inf_le_left inf_le_left) inf_le_left

/-- Mutual information `m_i^ℓ = I(i; j k) = h(i) + h(jk) - h(ijk)` for a line `ℓ = {i, j, k}`. -/
def mLine (h : Finset (Fin 7) → ℝ) (i j k : Fin 7) : ℝ :=
  h {i} + h {j, k} - h {i, j, k}

/-- Mutual information `I(i; Q) = h(i) + h(Q) - h({i} ∪ Q)`. -/
def mutInfo (h : Finset (Fin 7) → ℝ) (i : Fin 7) (Q : Finset (Fin 7)) : ℝ :=
  h {i} + h Q - h ({i} ∪ Q)

/-- Three times the upper bound `u_i` of M1 Eq. (S2) for point `i` with its three lines. -/
def threeU (h : Finset (Fin 7) → ℝ) : Fin 7 → ℝ
  | ⟨0, _⟩ =>
      2 * (mutInfo h 0 {1, 2, 3, 4} + mutInfo h 0 {1, 3, 5, 6} + mutInfo h 0 {2, 4, 5, 6}) -
      (mLine h 0 1 3 + mLine h 0 2 4 + mLine h 0 5 6)
  | ⟨1, _⟩ =>
      2 * (mutInfo h 1 {0, 2, 3, 5} + mutInfo h 1 {0, 3, 4, 6} + mutInfo h 1 {2, 4, 5, 6}) -
      (mLine h 1 0 3 + mLine h 1 2 5 + mLine h 1 4 6)
  | ⟨2, _⟩ =>
      2 * (mutInfo h 2 {0, 1, 4, 5} + mutInfo h 2 {0, 3, 4, 6} + mutInfo h 2 {1, 3, 5, 6}) -
      (mLine h 2 0 4 + mLine h 2 1 5 + mLine h 2 3 6)
  | ⟨3, _⟩ =>
      2 * (mutInfo h 3 {0, 1, 2, 6} + mutInfo h 3 {0, 1, 4, 5} + mutInfo h 3 {2, 4, 5, 6}) -
      (mLine h 3 0 1 + mLine h 3 2 6 + mLine h 3 4 5)
  | ⟨4, _⟩ =>
      2 * (mutInfo h 4 {0, 1, 2, 6} + mutInfo h 4 {0, 2, 3, 5} + mutInfo h 4 {1, 3, 5, 6}) -
      (mLine h 4 0 2 + mLine h 4 1 6 + mLine h 4 3 5)
  | ⟨5, _⟩ =>
      2 * (mutInfo h 5 {0, 1, 2, 6} + mutInfo h 5 {0, 3, 4, 6} + mutInfo h 5 {1, 2, 3, 4}) -
      (mLine h 5 0 6 + mLine h 5 1 2 + mLine h 5 3 4)
  | ⟨6, _⟩ =>
      2 * (mutInfo h 6 {0, 1, 4, 5} + mutInfo h 6 {0, 2, 3, 5} + mutInfo h 6 {1, 2, 3, 4}) -
      (mLine h 6 0 5 + mLine h 6 1 4 + mLine h 6 2 3)

/-- Three times the lower bound `l_i` of M1 Eq. (S2) for point `i`. -/
def threeL (h : Finset (Fin 7) → ℝ) : Fin 7 → ℝ
  | ⟨0, _⟩ => mLine h 0 1 3 + mLine h 0 2 4 + mLine h 0 5 6
  | ⟨1, _⟩ => mLine h 1 0 3 + mLine h 1 2 5 + mLine h 1 4 6
  | ⟨2, _⟩ => mLine h 2 0 4 + mLine h 2 1 5 + mLine h 2 3 6
  | ⟨3, _⟩ => mLine h 3 0 1 + mLine h 3 2 6 + mLine h 3 4 5
  | ⟨4, _⟩ => mLine h 4 0 2 + mLine h 4 1 6 + mLine h 4 3 5
  | ⟨5, _⟩ => mLine h 5 0 6 + mLine h 5 1 2 + mLine h 5 3 4
  | ⟨6, _⟩ => mLine h 6 0 5 + mLine h 6 1 4 + mLine h 6 2 3

/-- Sub-lemma (a): `rank (fanoPiece U i j k) = mLine h i j k`. -/
theorem fanoPiece_rank (U : Fin 7 → AddSubgroup V) (i j k : Fin 7) :
    subgroupRank (fanoPiece U i j k) = mLine (subgroupPolymatroid U).val i j k := by
  simp only [fanoPiece, mLine, subgroupPolymatroid]
  have h1 : subsum U {i} = U i := subsum_singleton U i
  have h2 : subsum U {j, k} = U j ⊔ U k := by simp [subsum]
  have h3 : subsum U {i, j, k} = U i ⊔ (U j ⊔ U k) := by simp [subsum]
  rw [h1, h2, h3]
  linarith [subgroupRank_modular (U i) (U j ⊔ U k)]

omit [Fintype V] in
/-- Sub-lemma (b): pieces on a line generate each other, `F_i^ℓ ≤ F_j^ℓ ⊔ F_k^ℓ`. -/
theorem fanoPiece_le_sup (U : Fin 7 → AddSubgroup V) (i j k : Fin 7) :
    fanoPiece U i j k ≤ fanoPiece U j i k ⊔ fanoPiece U k i j := by
  intro v ⟨hvi, hvjk⟩
  rcases AddSubgroup.mem_sup.mp hvjk with ⟨x, hxj, y, hyk, rfl⟩
  have hx : x ∈ fanoPiece U j i k := by
    refine ⟨hxj, ?_⟩
    have heq : x = (x + y) + (-y) := by abel
    rw [heq]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hvi)
      (AddSubgroup.mem_sup_right ((U k).neg_mem hyk))
  have hy : y ∈ fanoPiece U k i j := by
    refine ⟨hyk, ?_⟩
    have heq : y = (x + y) + (-x) := by abel
    rw [heq]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hvi)
      (AddSubgroup.mem_sup_right ((U j).neg_mem hxj))
  exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hx) (AddSubgroup.mem_sup_right hy)

/-- Three-subgroup modular inequality: `rank (P1 ⊔ P2 ⊔ P3) + rank P1 ≤ rank (P1 ⊔ P2) + rank (P1 ⊔ P3)`. -/
private lemma rank_sup3_add_le (P1 P2 P3 : AddSubgroup V) :
    subgroupRank (P1 ⊔ P2 ⊔ P3) + subgroupRank P1 ≤
      subgroupRank (P1 ⊔ P2) + subgroupRank (P1 ⊔ P3) := by
  have hmod := subgroupRank_modular (P1 ⊔ P2) (P1 ⊔ P3)
  have hsup : (P1 ⊔ P2) ⊔ (P1 ⊔ P3) = P1 ⊔ P2 ⊔ P3 := by
    ext v; constructor
    · intro hv
      rcases AddSubgroup.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
      rcases AddSubgroup.mem_sup.mp ha with ⟨a1, ha1, a2, ha2, rfl⟩
      rcases AddSubgroup.mem_sup.mp hb with ⟨b1, hb1, b3, hb3, rfl⟩
      have : (a1 + a2) + (b1 + b3) = ((a1 + b1) + a2) + b3 := by abel
      rw [this]
      exact AddSubgroup.add_mem _
        (AddSubgroup.add_mem _
          (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (P1.add_mem ha1 hb1)))
          (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ha2)))
        (AddSubgroup.mem_sup_right hb3)
    · intro hv
      rcases AddSubgroup.mem_sup.mp hv with ⟨a12, ha12, a3, ha3, rfl⟩
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ha12)
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_sup_right ha3))
  have hinf : P1 ≤ (P1 ⊔ P2) ⊓ (P1 ⊔ P3) := le_inf le_sup_left le_sup_left
  have hle := subgroupRank_mono hinf
  rw [hsup] at hmod
  linarith

private lemma rank_piece_sup_le_mutInfo (U : Fin 7 → AddSubgroup V) (i j1 k1 j2 k2 : Fin 7)
    (Q : Finset (Fin 7)) (hj1 : j1 ∈ Q) (hk1 : k1 ∈ Q) (hj2 : j2 ∈ Q) (hk2 : k2 ∈ Q) :
    subgroupRank (fanoPiece U i j1 k1 ⊔ fanoPiece U i j2 k2) ≤
      mutInfo (subgroupPolymatroid U).val i Q := by
  have hle : fanoPiece U i j1 k1 ⊔ fanoPiece U i j2 k2 ≤ U i ⊓ subsum U Q := by
    refine sup_le ?_ ?_
    · exact le_inf inf_le_left
        (inf_le_right.trans (sup_le (Finset.le_sup hj1) (Finset.le_sup hk1)))
    · exact le_inf inf_le_left
        (inf_le_right.trans (sup_le (Finset.le_sup hj2) (Finset.le_sup hk2)))
  have h1 := subgroupRank_mono hle
  have hmod := subgroupRank_modular (U i) (subsum U Q)
  simp only [mutInfo, subgroupPolymatroid, subsum_singleton, subsum_union]
  linarith

private lemma three_rank_sup3_le (U : Fin 7 → AddSubgroup V) (i j1 k1 j2 k2 j3 k3 : Fin 7)
    (Q12 Q13 Q23 : Finset (Fin 7))
    (h12 : j1 ∈ Q12 ∧ k1 ∈ Q12 ∧ j2 ∈ Q12 ∧ k2 ∈ Q12)
    (h13 : j1 ∈ Q13 ∧ k1 ∈ Q13 ∧ j3 ∈ Q13 ∧ k3 ∈ Q13)
    (h23 : j2 ∈ Q23 ∧ k2 ∈ Q23 ∧ j3 ∈ Q23 ∧ k3 ∈ Q23) :
    let P1 := fanoPiece U i j1 k1
    let P2 := fanoPiece U i j2 k2
    let P3 := fanoPiece U i j3 k3
    let h := (subgroupPolymatroid U).val
    (mLine h i j1 k1 + mLine h i j2 k2 + mLine h i j3 k3 ≤ 3 * subgroupRank (P1 ⊔ P2 ⊔ P3)) ∧
    (3 * subgroupRank (P1 ⊔ P2 ⊔ P3) ≤
      2 * (mutInfo h i Q12 + mutInfo h i Q13 + mutInfo h i Q23) -
      (mLine h i j1 k1 + mLine h i j2 k2 + mLine h i j3 k3)) := by
  dsimp only
  set P1 := fanoPiece U i j1 k1
  set P2 := fanoPiece U i j2 k2
  set P3 := fanoPiece U i j3 k3
  have hm1 := fanoPiece_rank U i j1 k1
  have hm2 := fanoPiece_rank U i j2 k2
  have hm3 := fanoPiece_rank U i j3 k3
  constructor
  · have l1 : subgroupRank P1 ≤ subgroupRank (P1 ⊔ P2 ⊔ P3) :=
      subgroupRank_mono (le_sup_left.trans le_sup_left)
    have l2 : subgroupRank P2 ≤ subgroupRank (P1 ⊔ P2 ⊔ P3) :=
      subgroupRank_mono (le_sup_right.trans le_sup_left)
    have l3 : subgroupRank P3 ≤ subgroupRank (P1 ⊔ P2 ⊔ P3) :=
      subgroupRank_mono le_sup_right
    linarith
  · have b1 := rank_sup3_add_le P1 P2 P3
    have b2 := rank_sup3_add_le P2 P1 P3
    have b3 := rank_sup3_add_le P3 P1 P2
    have e2 : P2 ⊔ P1 ⊔ P3 = P1 ⊔ P2 ⊔ P3 := by ac_rfl
    have e3 : P3 ⊔ P1 ⊔ P2 = P1 ⊔ P2 ⊔ P3 := by ac_rfl
    have c12 : P2 ⊔ P1 = P1 ⊔ P2 := sup_comm P2 P1
    have c13 : P3 ⊔ P1 = P1 ⊔ P3 := sup_comm P3 P1
    have c23 : P3 ⊔ P2 = P2 ⊔ P3 := sup_comm P3 P2
    rw [e2, c12] at b2
    rw [e3, c13, c23] at b3
    have u12 := rank_piece_sup_le_mutInfo U i j1 k1 j2 k2 Q12 h12.1 h12.2.1 h12.2.2.1 h12.2.2.2
    have u13 := rank_piece_sup_le_mutInfo U i j1 k1 j3 k3 Q13 h13.1 h13.2.1 h13.2.2.1 h13.2.2.2
    have u23 := rank_piece_sup_le_mutInfo U i j2 k2 j3 k3 Q23 h23.1 h23.2.1 h23.2.2.1 h23.2.2.2
    linarith

/-- Sub-lemma (c) & (d.1): `threeL h i ≤ 3 * hHat {i} ≤ threeU h i` for every point `i : Fin 7`. -/
theorem transfer_point_bounds (U : Fin 7 → AddSubgroup V) (i : Fin 7) :
    let h := (subgroupPolymatroid U).val
    let hHat := (subgroupPolymatroid (fanoFhat U)).val
    threeL h i ≤ 3 * hHat {i} ∧ 3 * hHat {i} ≤ threeU h i := by
  dsimp only
  simp only [subgroupPolymatroid, subsum_singleton]
  fin_cases i
  · exact three_rank_sup3_le U 0 1 3 2 4 5 6 {1,2,3,4} {1,3,5,6} {2,4,5,6}
      (by decide) (by decide) (by decide)
  · exact three_rank_sup3_le U 1 0 3 2 5 4 6 {0,2,3,5} {0,3,4,6} {2,4,5,6}
      (by decide) (by decide) (by decide)
  · exact three_rank_sup3_le U 2 0 4 1 5 3 6 {0,1,4,5} {0,3,4,6} {1,3,5,6}
      (by decide) (by decide) (by decide)
  · exact three_rank_sup3_le U 3 0 1 2 6 4 5 {0,1,2,6} {0,1,4,5} {2,4,5,6}
      (by decide) (by decide) (by decide)
  · exact three_rank_sup3_le U 4 0 2 1 6 3 5 {0,1,2,6} {0,2,3,5} {1,3,5,6}
      (by decide) (by decide) (by decide)
  · exact three_rank_sup3_le U 5 0 6 1 2 3 4 {0,1,2,6} {0,3,4,6} {1,2,3,4}
      (by decide) (by decide) (by decide)
  · exact three_rank_sup3_le U 6 0 5 1 4 2 3 {0,1,4,5} {0,2,3,5} {1,2,3,4}
      (by decide) (by decide) (by decide)

/-- Sub-lemma (d.2): for every subset `Q : Finset (Fin 7)`,
`3 * h(Q) - ∑_{i ∈ Q} (3 * h(i) - threeL h i) ≤ 3 * hHat(Q)`. -/
theorem transfer_subset_lb (U : Fin 7 → AddSubgroup V) (Q : Finset (Fin 7)) :
    let h := (subgroupPolymatroid U).val
    let hHat := (subgroupPolymatroid (fanoFhat U)).val
    3 * h Q - ∑ i ∈ Q, (3 * h {i} - threeL h i) ≤ 3 * hHat Q := by
  classical
  dsimp only
  have hstep : ∀ S : Finset (Fin 7),
      subgroupRank (subsum U S) - subgroupRank (subsum (fanoFhat U) S) ≤
        ∑ i ∈ S, (subgroupRank (U i) - subgroupRank (fanoFhat U i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [subsum_empty, subgroupRank_bot]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hu1 : subsum U (insert a s) = U a ⊔ subsum U s := by simp [subsum]
      have hu2 : subsum (fanoFhat U) (insert a s) = fanoFhat U a ⊔ subsum (fanoFhat U) s := by
        simp [subsum]
      rw [hu1, hu2]
      have h1 := subgroupRank_sup_sub_le (fanoFhat_le U a) (subsum U s)
      have hsub_le : subsum (fanoFhat U) s ≤ subsum U s :=
        Finset.sup_mono_fun fun i _ => fanoFhat_le U i
      have h2 := subgroupRank_sup_sub_le hsub_le (fanoFhat U a)
      rw [sup_comm (subsum U s) (fanoFhat U a), sup_comm (subsum (fanoFhat U) s) (fanoFhat U a)] at h2
      linarith
  have hmain := hstep Q
  have hsum_lb : ∑ i ∈ Q, (3 * (subgroupPolymatroid U).val {i} - threeL (subgroupPolymatroid U).val i) ≥
      3 * ∑ i ∈ Q, (subgroupRank (U i) - subgroupRank (fanoFhat U i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := (transfer_point_bounds U i).1
    simp only [subgroupPolymatroid, subsum_singleton] at hi ⊢
    linarith
  simp only [subgroupPolymatroid] at hsum_lb ⊢
  linarith

/-- Generic line upper bound (Sub-lemma (e)): whenever `piece i j k ≤ Fhat i`, `piece j i k ≤ Fhat j`,
`piece k i j ≤ Fhat k`, we have `3 * hHat {i, j, k} ≤ threeU h i + threeU h j + threeU h k - 3 * mLine h i j k`. -/
theorem transfer_line_ub (U : Fin 7 → AddSubgroup V) (i j k : Fin 7)
    (hi : fanoPiece U i j k ≤ fanoFhat U i)
    (hj : fanoPiece U j i k ≤ fanoFhat U j)
    (hk : fanoPiece U k i j ≤ fanoFhat U k) :
    let h := (subgroupPolymatroid U).val
    let hHat := (subgroupPolymatroid (fanoFhat U)).val
    3 * hHat {i, j, k} ≤ threeU h i + threeU h j + threeU h k - 3 * mLine h i j k := by
  dsimp only
  have hp_le : fanoPiece U i j k ≤ fanoFhat U i ⊓ (fanoFhat U j ⊔ fanoFhat U k) :=
    le_inf hi ((fanoPiece_le_sup U i j k).trans (sup_le_sup hj hk))
  have hrm := subgroupRank_mono hp_le
  have hpr := fanoPiece_rank U i j k
  have hmod := subgroupRank_modular (fanoFhat U i) (fanoFhat U j ⊔ fanoFhat U k)
  have hsub := subgroupRank_sup_le (fanoFhat U j) (fanoFhat U k)
  have h3 : subsum (fanoFhat U) {i, j, k} = fanoFhat U i ⊔ (fanoFhat U j ⊔ fanoFhat U k) := by
    simp [subsum]
  have ui := (transfer_point_bounds U i).2
  have uj := (transfer_point_bounds U j).2
  have uk := (transfer_point_bounds U k).2
  simp only [subgroupPolymatroid, subsum_singleton] at ui uj uk hpr ⊢
  rw [h3]
  linarith

/-- Sub-lemma (f): `3 * hHat(ABCZ) ≤ threeU A + threeU B + threeU C + threeU Y + threeU Z - 3 m_Y^{BCY} - 3 m_Z^{AYZ}`. -/
theorem transfer_abcz_ub (U : Fin 7 → AddSubgroup V) :
    let h := (subgroupPolymatroid U).val
    let hHat := (subgroupPolymatroid (fanoFhat U)).val
    3 * hHat {0, 1, 2, 6} ≤
      threeU h 0 + threeU h 1 + threeU h 2 + threeU h 5 + threeU h 6 -
      3 * mLine h 5 1 2 - 3 * mLine h 6 0 5 := by
  dsimp only
  set F := fanoFhat U
  have hmono : subgroupRank (subsum F {0, 1, 2, 6}) ≤ subgroupRank (subsum F {0, 1, 2, 5, 6}) :=
    subgroupRank_mono (subsum_mono F (by decide))
  -- Step 1: `piece 6 0 5 ≤ F 6 ⊓ (F 0 ⊔ F 5) ≤ F 6 ⊓ subsum F {0, 1, 2, 5}`.
  have hZ_le : fanoPiece U 6 0 5 ≤ F 6 ⊓ subsum F {0, 1, 2, 5} := by
    refine le_inf (le_sup_left.trans le_sup_left) ?_
    refine (fanoPiece_le_sup U 6 0 5).trans (sup_le ?_ ?_)
    · have h0 : fanoPiece U 0 6 5 ≤ F 0 := by
        have hc : fanoPiece U 0 6 5 = fanoPiece U 0 5 6 := by simp [fanoPiece, sup_comm]
        rw [hc]; exact le_sup_right
      exact h0.trans (Finset.le_sup (by decide : (0 : Fin 7) ∈ ({0, 1, 2, 5} : Finset (Fin 7))))
    · have h5 : fanoPiece U 5 6 0 ≤ F 5 := by
        have hc : fanoPiece U 5 6 0 = fanoPiece U 5 0 6 := by simp [fanoPiece, sup_comm]
        rw [hc]; exact le_sup_left.trans le_sup_left
      exact h5.trans (Finset.le_sup (by decide : (5 : Fin 7) ∈ ({0, 1, 2, 5} : Finset (Fin 7))))
  have hmodZ := subgroupRank_modular (F 6) (subsum F {0, 1, 2, 5})
  have hsupZ : F 6 ⊔ subsum F {0, 1, 2, 5} = subsum F {0, 1, 2, 5, 6} := by
    have : ({0, 1, 2, 5, 6} : Finset (Fin 7)) = {6} ∪ {0, 1, 2, 5} := by decide
    rw [this, subsum_union, subsum_singleton]
  have hmZ := fanoPiece_rank U 6 0 5
  have hZ_rm := subgroupRank_mono hZ_le
  -- Step 2: `piece 5 1 2 ≤ F 5 ⊓ (F 1 ⊔ F 2) ≤ F 5 ⊓ subsum F {0, 1, 2}`.
  have hY_le : fanoPiece U 5 1 2 ≤ F 5 ⊓ subsum F {0, 1, 2} := by
    refine le_inf (le_sup_right.trans le_sup_left) ?_
    refine (fanoPiece_le_sup U 5 1 2).trans (sup_le ?_ ?_)
    · have h1 : fanoPiece U 1 5 2 ≤ F 1 := by
        have hc : fanoPiece U 1 5 2 = fanoPiece U 1 2 5 := by simp [fanoPiece, sup_comm]
        rw [hc]; exact le_sup_right.trans le_sup_left
      exact h1.trans (Finset.le_sup (by decide : (1 : Fin 7) ∈ ({0, 1, 2} : Finset (Fin 7))))
    · have h2 : fanoPiece U 2 5 1 ≤ F 2 := by
        have hc : fanoPiece U 2 5 1 = fanoPiece U 2 1 5 := by simp [fanoPiece, sup_comm]
        rw [hc]; exact le_sup_right.trans le_sup_left
      exact h2.trans (Finset.le_sup (by decide : (2 : Fin 7) ∈ ({0, 1, 2} : Finset (Fin 7))))
  have hmodY := subgroupRank_modular (F 5) (subsum F {0, 1, 2})
  have hsupY : F 5 ⊔ subsum F {0, 1, 2} = subsum F {0, 1, 2, 5} := by
    have : ({0, 1, 2, 5} : Finset (Fin 7)) = {5} ∪ {0, 1, 2} := by decide
    rw [this, subsum_union, subsum_singleton]
  have hmY := fanoPiece_rank U 5 1 2
  have hY_rm := subgroupRank_mono hY_le
  -- Step 3: subadditivity on `{0, 1, 2}` and point upper bounds.
  have hABC : subgroupRank (subsum F {0, 1, 2}) ≤
      subgroupRank (F 0) + subgroupRank (F 1) + subgroupRank (F 2) := by
    have heq : subsum F {0, 1, 2} = F 0 ⊔ (F 1 ⊔ F 2) := by simp [subsum]
    rw [heq]
    have s1 := subgroupRank_sup_le (F 0) (F 1 ⊔ F 2)
    have s2 := subgroupRank_sup_le (F 1) (F 2)
    linarith
  have u0 := (transfer_point_bounds U 0).2
  have u1 := (transfer_point_bounds U 1).2
  have u2 := (transfer_point_bounds U 2).2
  have u5 := (transfer_point_bounds U 5).2
  have u6 := (transfer_point_bounds U 6).2
  simp only [subgroupPolymatroid, subsum_singleton] at u0 u1 u2 u5 u6 hmZ hmY ⊢
  rw [hsupZ] at hmodZ
  rw [hsupY] at hmodY
  linarith

/-- **M1 Supplementary Lemma 5.1 (Transfer Lemma)**:
Bundles all four linear transfer inequalities (i)–(iv) for the derived family `fanoFhat U`. -/
theorem lemma5_1_transfer (U : Fin 7 → AddSubgroup V) :
    let h := (subgroupPolymatroid U).val
    let hHat := (subgroupPolymatroid (fanoFhat U)).val
    (∀ i : Fin 7, threeL h i ≤ 3 * hHat {i} ∧ 3 * hHat {i} ≤ threeU h i) ∧
    (∀ Q : Finset (Fin 7), 3 * h Q - ∑ i ∈ Q, (3 * h {i} - threeL h i) ≤ 3 * hHat Q) ∧
    (3 * hHat {0, 1, 3} ≤ threeU h 0 + threeU h 1 + threeU h 3 - 3 * mLine h 0 1 3 ∧
     3 * hHat {0, 2, 4} ≤ threeU h 0 + threeU h 2 + threeU h 4 - 3 * mLine h 0 2 4 ∧
     3 * hHat {0, 5, 6} ≤ threeU h 0 + threeU h 5 + threeU h 6 - 3 * mLine h 0 5 6 ∧
     3 * hHat {1, 2, 5} ≤ threeU h 1 + threeU h 2 + threeU h 5 - 3 * mLine h 1 2 5 ∧
     3 * hHat {1, 4, 6} ≤ threeU h 1 + threeU h 4 + threeU h 6 - 3 * mLine h 1 4 6 ∧
     3 * hHat {2, 3, 6} ≤ threeU h 2 + threeU h 3 + threeU h 6 - 3 * mLine h 2 3 6 ∧
     3 * hHat {3, 4, 5} ≤ threeU h 3 + threeU h 4 + threeU h 5 - 3 * mLine h 3 4 5) ∧
    (3 * hHat {0, 1, 2, 6} ≤
      threeU h 0 + threeU h 1 + threeU h 2 + threeU h 5 + threeU h 6 -
      3 * mLine h 5 1 2 - 3 * mLine h 6 0 5) := by
  refine ⟨transfer_point_bounds U, transfer_subset_lb U, ?_, transfer_abcz_ub U⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact transfer_line_ub U 0 1 3 (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left)
  · exact transfer_line_ub U 0 2 4 (le_sup_right.trans le_sup_left) (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left)
  · exact transfer_line_ub U 0 5 6 le_sup_right (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left)
  · exact transfer_line_ub U 1 2 5 (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_left)
  · exact transfer_line_ub U 1 4 6 le_sup_right (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_left)
  · exact transfer_line_ub U 2 3 6 le_sup_right (le_sup_right.trans le_sup_left) le_sup_right
  · exact transfer_line_ub U 3 4 5 le_sup_right le_sup_right le_sup_right

/-! ## Pure-Kernel Assembly of `f_9` from `3 * LB_2(hHat)` and Lemma 5.1 -/

private def addM (t : BVec 7) (iM jkM ijkM : Nat) (c : Int) : BVec 7 :=
  BVec.addAt (BVec.addAt (BVec.addAt t iM c) jkM c) ijkM (-c)

private def addI (t : BVec 7) (iM qM iqM : Nat) (c : Int) : BVec 7 :=
  BVec.addAt (BVec.addAt (BVec.addAt t iM c) qM c) iqM (-c)

private def bv_threeU (p : Fin 7) (c : Int) : BVec 7 :=
  match p with
  | ⟨0, _⟩ =>
      addM (addM (addM (addI (addI (addI (BVec.zero 7) 1 30 31 (2 * c)) 1 106 107 (2 * c)) 1 116 117 (2 * c)) 1 10 11 (-c)) 1 20 21 (-c)) 1 96 97 (-c)
  | ⟨1, _⟩ =>
      addM (addM (addM (addI (addI (addI (BVec.zero 7) 2 45 47 (2 * c)) 2 89 91 (2 * c)) 2 116 118 (2 * c)) 2 9 11 (-c)) 2 36 38 (-c)) 2 80 82 (-c)
  | ⟨2, _⟩ =>
      addM (addM (addM (addI (addI (addI (BVec.zero 7) 4 51 55 (2 * c)) 4 89 93 (2 * c)) 4 106 110 (2 * c)) 4 17 21 (-c)) 4 34 38 (-c)) 4 72 76 (-c)
  | ⟨3, _⟩ =>
      addM (addM (addM (addI (addI (addI (BVec.zero 7) 8 71 79 (2 * c)) 8 51 59 (2 * c)) 8 116 124 (2 * c)) 8 3 11 (-c)) 8 68 76 (-c)) 8 48 56 (-c)
  | ⟨4, _⟩ =>
      addM (addM (addM (addI (addI (addI (BVec.zero 7) 16 71 87 (2 * c)) 16 45 61 (2 * c)) 16 106 122 (2 * c)) 16 5 21 (-c)) 16 66 82 (-c)) 16 40 56 (-c)
  | ⟨5, _⟩ =>
      addM (addM (addM (addI (addI (addI (BVec.zero 7) 32 71 103 (2 * c)) 32 89 121 (2 * c)) 32 30 62 (2 * c)) 32 65 97 (-c)) 32 6 38 (-c)) 32 24 56 (-c)
  | ⟨6, _⟩ =>
      addM (addM (addM (addI (addI (addI (BVec.zero 7) 64 51 115 (2 * c)) 64 45 109 (2 * c)) 64 30 94 (2 * c)) 64 33 97 (-c)) 64 18 82 (-c)) 64 12 76 (-c)

private def addThreeL (t : BVec 7) (p : Fin 7) (c : Int) : BVec 7 :=
  match p with
  | ⟨0, _⟩ => addM (addM (addM t 1 10 11 c) 1 20 21 c) 1 96 97 c
  | ⟨1, _⟩ => addM (addM (addM t 2 9 11 c) 2 36 38 c) 2 80 82 c
  | ⟨2, _⟩ => addM (addM (addM t 4 17 21 c) 4 34 38 c) 4 72 76 c
  | ⟨3, _⟩ => addM (addM (addM t 8 3 11 c) 8 68 76 c) 8 48 56 c
  | ⟨4, _⟩ => addM (addM (addM t 16 5 21 c) 16 66 82 c) 16 40 56 c
  | ⟨5, _⟩ => addM (addM (addM t 32 65 97 c) 32 6 38 c) 32 24 56 c
  | ⟨6, _⟩ => addM (addM (addM t 64 33 97 c) 64 18 82 c) 64 12 76 c

private def bv_negSub3 (qM : Nat) (p1 p2 p3 : Fin 7) (c : Int) : BVec 7 :=
  let t0 := BVec.addAt (BVec.addAt (BVec.addAt (BVec.addAt (BVec.zero 7) qM (-3 * c))
    (1 <<< p1.val) (3 * c)) (1 <<< p2.val) (3 * c)) (1 <<< p3.val) (3 * c)
  addThreeL (addThreeL (addThreeL t0 p1 (-c)) p2 (-c)) p3 (-c)

private def bv_negSub2 (qM : Nat) (p1 p2 : Fin 7) (c : Int) : BVec 7 :=
  let t0 := BVec.addAt (BVec.addAt (BVec.addAt (BVec.zero 7) qM (-3 * c))
    (1 <<< p1.val) (3 * c)) (1 <<< p2.val) (3 * c)
  addThreeL (addThreeL t0 p1 (-c)) p2 (-c)

/-- Complete `BVec 7` encoding the transfer upper bound of `3 * LB_2(hHat)` using only 15 `BVec.add` merges. -/
private def f9UpperBVec : BVec 7 :=
  let uPart :=
    BVec.add
      (BVec.add (BVec.add (bv_threeU 0 21) (bv_threeU 1 21)) (BVec.add (bv_threeU 2 21) (bv_threeU 3 7)))
      (BVec.add (BVec.add (bv_threeU 4 7) (bv_threeU 5 10)) (bv_threeU 6 18))
  let mPart :=
    addM (addM (addM (addM (addM (addM (addM (addM (addM (BVec.zero 7)
      1 10 11 (-9)) 1 20 21 (-9)) 1 96 97 (-9)) 2 36 38 (-9)) 2 80 82 (-9))
      4 72 76 (-9)) 8 48 56 (-3)) 32 6 38 (-9)) 64 33 97 (-9)
  let negPart :=
    BVec.add
      (BVec.add (BVec.add (bv_negSub3 7 0 1 2 12) (bv_negSub3 67 0 1 6 3))
                (BVec.add (bv_negSub3 69 0 2 6 3) (bv_negSub3 70 1 2 6 3)))
      (BVec.add (bv_negSub2 33 0 5 3) (BVec.add (bv_negSub2 18 1 4 3) (bv_negSub2 12 2 3 3)))
  BVec.add (BVec.add uPart mPart) negPart

private theorem f9_cert_ok :
    (formTree_f9.flatten == form_f9) && sparseTreeValid formTree_f9 &&
      BVec.eqScaled 1 f9UpperBVec (sparseTreeToBVec7 formTree_f9) = true := by rfl

private theorem eval_addM (t : BVec 7) (iM jkM ijkM : Nat) (hi : iM < 128) (hjk : jkM < 128) (hijk : ijkM < 128)
    (i j k : Fin 7) (e1 : maskToFinset7 iM = {i}) (e2 : maskToFinset7 jkM = {j, k})
    (e3 : maskToFinset7 ijkM = {i, j, k}) (c : Int) (h : Finset (Fin 7) → ℝ) :
    evalBVec7 (addM t iM jkM ijkM c) h = evalBVec7 t h + (c : ℝ) * mLine h i j k := by
  unfold addM mLine
  rw [evalBVec7_addAt _ ijkM hijk, evalBVec7_addAt _ jkM hjk, evalBVec7_addAt _ iM hi, e1, e2, e3]
  simp only [Int.cast_neg]
  ring

private theorem eval_addI (t : BVec 7) (iM qM iqM : Nat) (hi : iM < 128) (hq : qM < 128) (hiq : iqM < 128)
    (i : Fin 7) (Q : Finset (Fin 7)) (e1 : maskToFinset7 iM = {i}) (e2 : maskToFinset7 qM = Q)
    (e3 : maskToFinset7 iqM = {i} ∪ Q) (c : Int) (h : Finset (Fin 7) → ℝ) :
    evalBVec7 (addI t iM qM iqM c) h = evalBVec7 t h + (c : ℝ) * mutInfo h i Q := by
  unfold addI mutInfo
  rw [evalBVec7_addAt _ iqM hiq, evalBVec7_addAt _ qM hq, evalBVec7_addAt _ iM hi, e1, e2, e3]
  simp only [Int.cast_neg]
  ring

private theorem eval_bv_threeU (p : Fin 7) (c : Int) (h : Finset (Fin 7) → ℝ) :
    evalBVec7 (bv_threeU p c) h = (c : ℝ) * threeU h p := by
  fin_cases p
  · simp only [bv_threeU, threeU]
    rw [eval_addM _ 1 96 97 (by decide) (by decide) (by decide) 0 5 6 (by decide) (by decide) (by decide),
        eval_addM _ 1 20 21 (by decide) (by decide) (by decide) 0 2 4 (by decide) (by decide) (by decide),
        eval_addM _ 1 10 11 (by decide) (by decide) (by decide) 0 1 3 (by decide) (by decide) (by decide),
        eval_addI _ 1 116 117 (by decide) (by decide) (by decide) 0 {2,4,5,6} (by decide) (by decide) (by decide),
        eval_addI _ 1 106 107 (by decide) (by decide) (by decide) 0 {1,3,5,6} (by decide) (by decide) (by decide),
        eval_addI _ 1 30 31 (by decide) (by decide) (by decide) 0 {1,2,3,4} (by decide) (by decide) (by decide),
        evalBVec7_zero]
    push_cast; ring
  · simp only [bv_threeU, threeU]
    rw [eval_addM _ 2 80 82 (by decide) (by decide) (by decide) 1 4 6 (by decide) (by decide) (by decide),
        eval_addM _ 2 36 38 (by decide) (by decide) (by decide) 1 2 5 (by decide) (by decide) (by decide),
        eval_addM _ 2 9 11 (by decide) (by decide) (by decide) 1 0 3 (by decide) (by decide) (by decide),
        eval_addI _ 2 116 118 (by decide) (by decide) (by decide) 1 {2,4,5,6} (by decide) (by decide) (by decide),
        eval_addI _ 2 89 91 (by decide) (by decide) (by decide) 1 {0,3,4,6} (by decide) (by decide) (by decide),
        eval_addI _ 2 45 47 (by decide) (by decide) (by decide) 1 {0,2,3,5} (by decide) (by decide) (by decide),
        evalBVec7_zero]
    push_cast; ring
  · simp only [bv_threeU, threeU]
    rw [eval_addM _ 4 72 76 (by decide) (by decide) (by decide) 2 3 6 (by decide) (by decide) (by decide),
        eval_addM _ 4 34 38 (by decide) (by decide) (by decide) 2 1 5 (by decide) (by decide) (by decide),
        eval_addM _ 4 17 21 (by decide) (by decide) (by decide) 2 0 4 (by decide) (by decide) (by decide),
        eval_addI _ 4 106 110 (by decide) (by decide) (by decide) 2 {1,3,5,6} (by decide) (by decide) (by decide),
        eval_addI _ 4 89 93 (by decide) (by decide) (by decide) 2 {0,3,4,6} (by decide) (by decide) (by decide),
        eval_addI _ 4 51 55 (by decide) (by decide) (by decide) 2 {0,1,4,5} (by decide) (by decide) (by decide),
        evalBVec7_zero]
    push_cast; ring
  · simp only [bv_threeU, threeU]
    rw [eval_addM _ 8 48 56 (by decide) (by decide) (by decide) 3 4 5 (by decide) (by decide) (by decide),
        eval_addM _ 8 68 76 (by decide) (by decide) (by decide) 3 2 6 (by decide) (by decide) (by decide),
        eval_addM _ 8 3 11 (by decide) (by decide) (by decide) 3 0 1 (by decide) (by decide) (by decide),
        eval_addI _ 8 116 124 (by decide) (by decide) (by decide) 3 {2,4,5,6} (by decide) (by decide) (by decide),
        eval_addI _ 8 51 59 (by decide) (by decide) (by decide) 3 {0,1,4,5} (by decide) (by decide) (by decide),
        eval_addI _ 8 71 79 (by decide) (by decide) (by decide) 3 {0,1,2,6} (by decide) (by decide) (by decide),
        evalBVec7_zero]
    push_cast; ring
  · simp only [bv_threeU, threeU]
    rw [eval_addM _ 16 40 56 (by decide) (by decide) (by decide) 4 3 5 (by decide) (by decide) (by decide),
        eval_addM _ 16 66 82 (by decide) (by decide) (by decide) 4 1 6 (by decide) (by decide) (by decide),
        eval_addM _ 16 5 21 (by decide) (by decide) (by decide) 4 0 2 (by decide) (by decide) (by decide),
        eval_addI _ 16 106 122 (by decide) (by decide) (by decide) 4 {1,3,5,6} (by decide) (by decide) (by decide),
        eval_addI _ 16 45 61 (by decide) (by decide) (by decide) 4 {0,2,3,5} (by decide) (by decide) (by decide),
        eval_addI _ 16 71 87 (by decide) (by decide) (by decide) 4 {0,1,2,6} (by decide) (by decide) (by decide),
        evalBVec7_zero]
    push_cast; ring
  · simp only [bv_threeU, threeU]
    rw [eval_addM _ 32 24 56 (by decide) (by decide) (by decide) 5 3 4 (by decide) (by decide) (by decide),
        eval_addM _ 32 6 38 (by decide) (by decide) (by decide) 5 1 2 (by decide) (by decide) (by decide),
        eval_addM _ 32 65 97 (by decide) (by decide) (by decide) 5 0 6 (by decide) (by decide) (by decide),
        eval_addI _ 32 30 62 (by decide) (by decide) (by decide) 5 {1,2,3,4} (by decide) (by decide) (by decide),
        eval_addI _ 32 89 121 (by decide) (by decide) (by decide) 5 {0,3,4,6} (by decide) (by decide) (by decide),
        eval_addI _ 32 71 103 (by decide) (by decide) (by decide) 5 {0,1,2,6} (by decide) (by decide) (by decide),
        evalBVec7_zero]
    push_cast; ring
  · simp only [bv_threeU, threeU]
    rw [eval_addM _ 64 12 76 (by decide) (by decide) (by decide) 6 2 3 (by decide) (by decide) (by decide),
        eval_addM _ 64 18 82 (by decide) (by decide) (by decide) 6 1 4 (by decide) (by decide) (by decide),
        eval_addM _ 64 33 97 (by decide) (by decide) (by decide) 6 0 5 (by decide) (by decide) (by decide),
        eval_addI _ 64 30 94 (by decide) (by decide) (by decide) 6 {1,2,3,4} (by decide) (by decide) (by decide),
        eval_addI _ 64 45 109 (by decide) (by decide) (by decide) 6 {0,2,3,5} (by decide) (by decide) (by decide),
        eval_addI _ 64 51 115 (by decide) (by decide) (by decide) 6 {0,1,4,5} (by decide) (by decide) (by decide),
        evalBVec7_zero]
    push_cast; ring

private theorem eval_addThreeL (t : BVec 7) (p : Fin 7) (c : Int) (h : Finset (Fin 7) → ℝ) :
    evalBVec7 (addThreeL t p c) h = evalBVec7 t h + (c : ℝ) * threeL h p := by
  fin_cases p
  · simp only [addThreeL, threeL]
    rw [eval_addM _ 1 96 97 (by decide) (by decide) (by decide) 0 5 6 (by decide) (by decide) (by decide),
        eval_addM _ 1 20 21 (by decide) (by decide) (by decide) 0 2 4 (by decide) (by decide) (by decide),
        eval_addM _ 1 10 11 (by decide) (by decide) (by decide) 0 1 3 (by decide) (by decide) (by decide)]
    ring
  · simp only [addThreeL, threeL]
    rw [eval_addM _ 2 80 82 (by decide) (by decide) (by decide) 1 4 6 (by decide) (by decide) (by decide),
        eval_addM _ 2 36 38 (by decide) (by decide) (by decide) 1 2 5 (by decide) (by decide) (by decide),
        eval_addM _ 2 9 11 (by decide) (by decide) (by decide) 1 0 3 (by decide) (by decide) (by decide)]
    ring
  · simp only [addThreeL, threeL]
    rw [eval_addM _ 4 72 76 (by decide) (by decide) (by decide) 2 3 6 (by decide) (by decide) (by decide),
        eval_addM _ 4 34 38 (by decide) (by decide) (by decide) 2 1 5 (by decide) (by decide) (by decide),
        eval_addM _ 4 17 21 (by decide) (by decide) (by decide) 2 0 4 (by decide) (by decide) (by decide)]
    ring
  · simp only [addThreeL, threeL]
    rw [eval_addM _ 8 48 56 (by decide) (by decide) (by decide) 3 4 5 (by decide) (by decide) (by decide),
        eval_addM _ 8 68 76 (by decide) (by decide) (by decide) 3 2 6 (by decide) (by decide) (by decide),
        eval_addM _ 8 3 11 (by decide) (by decide) (by decide) 3 0 1 (by decide) (by decide) (by decide)]
    ring
  · simp only [addThreeL, threeL]
    rw [eval_addM _ 16 40 56 (by decide) (by decide) (by decide) 4 3 5 (by decide) (by decide) (by decide),
        eval_addM _ 16 66 82 (by decide) (by decide) (by decide) 4 1 6 (by decide) (by decide) (by decide),
        eval_addM _ 16 5 21 (by decide) (by decide) (by decide) 4 0 2 (by decide) (by decide) (by decide)]
    ring
  · simp only [addThreeL, threeL]
    rw [eval_addM _ 32 24 56 (by decide) (by decide) (by decide) 5 3 4 (by decide) (by decide) (by decide),
        eval_addM _ 32 6 38 (by decide) (by decide) (by decide) 5 1 2 (by decide) (by decide) (by decide),
        eval_addM _ 32 65 97 (by decide) (by decide) (by decide) 5 0 6 (by decide) (by decide) (by decide)]
    ring
  · simp only [addThreeL, threeL]
    rw [eval_addM _ 64 12 76 (by decide) (by decide) (by decide) 6 2 3 (by decide) (by decide) (by decide),
        eval_addM _ 64 18 82 (by decide) (by decide) (by decide) 6 1 4 (by decide) (by decide) (by decide),
        eval_addM _ 64 33 97 (by decide) (by decide) (by decide) 6 0 5 (by decide) (by decide) (by decide)]
    ring

private theorem eval_bv_negSub3 (qM : Nat) (hq : qM < 128) (p1 p2 p3 : Fin 7) (c : Int)
    (h : Finset (Fin 7) → ℝ) :
    evalBVec7 (bv_negSub3 qM p1 p2 p3 c) h =
      (c : ℝ) * (-3 * h (maskToFinset7 qM) +
        (3 * h {p1} - threeL h p1) + (3 * h {p2} - threeL h p2) + (3 * h {p3} - threeL h p3)) := by
  have hp1 : (1 <<< p1.val) < 128 := by fin_cases p1 <;> decide
  have hp2 : (1 <<< p2.val) < 128 := by fin_cases p2 <;> decide
  have hp3 : (1 <<< p3.val) < 128 := by fin_cases p3 <;> decide
  unfold bv_negSub3
  rw [eval_addThreeL, eval_addThreeL, eval_addThreeL,
      evalBVec7_addAt _ _ hp3, evalBVec7_addAt _ _ hp2, evalBVec7_addAt _ _ hp1,
      evalBVec7_addAt _ _ hq, evalBVec7_zero,
      maskToFinset7_bit, maskToFinset7_bit, maskToFinset7_bit]
  push_cast
  ring

private theorem eval_bv_negSub2 (qM : Nat) (hq : qM < 128) (p1 p2 : Fin 7) (c : Int)
    (h : Finset (Fin 7) → ℝ) :
    evalBVec7 (bv_negSub2 qM p1 p2 c) h =
      (c : ℝ) * (-3 * h (maskToFinset7 qM) +
        (3 * h {p1} - threeL h p1) + (3 * h {p2} - threeL h p2)) := by
  have hp1 : (1 <<< p1.val) < 128 := by fin_cases p1 <;> decide
  have hp2 : (1 <<< p2.val) < 128 := by fin_cases p2 <;> decide
  unfold bv_negSub2
  rw [eval_addThreeL, eval_addThreeL,
      evalBVec7_addAt _ _ hp2, evalBVec7_addAt _ _ hp1, evalBVec7_addAt _ _ hq,
      evalBVec7_zero, maskToFinset7_bit, maskToFinset7_bit]
  push_cast
  ring

/-- **M1 Theorem 2 (Core Inequality `f_9`)**:
For every finite abelian group `V` of odd order and every seven subgroups `U : Fin 7 → AddSubgroup V`,
`0 ≤ evalSparse7 form_f9 (subgroupPolymatroid U).val`. -/
theorem f9_nonneg_of_odd (hodd : Odd (Fintype.card V)) (U : Fin 7 → AddSubgroup V) :
    0 ≤ evalSparse7 form_f9 (subgroupPolymatroid U).val := by
  set h := (subgroupPolymatroid U).val
  set hHat := (subgroupPolymatroid (fanoFhat U)).val
  have hLB : 0 ≤ evalSparse7 form_lb2 hHat := lemma1_LB2_odd hodd (fanoFhat U)
  have htr := lemma5_1_transfer U
  -- Unpack every transfer bound needed for the 19 terms of `3 * form_lb2 hHat`.
  have uA := (htr.1 0).2
  have uB := (htr.1 1).2
  have uC := (htr.1 2).2
  have uZ := (htr.1 6).2
  have lABW := htr.2.2.1.1
  have lACX := htr.2.2.1.2.1
  have lAYZ := htr.2.2.1.2.2.1
  have lBCY := htr.2.2.1.2.2.2.1
  have lBXZ := htr.2.2.1.2.2.2.2.1
  have lCWZ := htr.2.2.1.2.2.2.2.2.1
  have lWXY := htr.2.2.1.2.2.2.2.2.2
  have uABCZ := htr.2.2.2
  have nABC := htr.2.1 {0, 1, 2}
  have nABZ := htr.2.1 {0, 1, 6}
  have nACZ := htr.2.1 {0, 2, 6}
  have nBCZ := htr.2.1 {1, 2, 6}
  have nAY  := htr.2.1 {0, 5}
  have nBX  := htr.2.1 {1, 4}
  have nCW  := htr.2.1 {2, 3}
  -- Expand the 7 small Finset sums in `nABC, ..., nCW`.
  have sABC : ∑ i ∈ ({0, 1, 2} : Finset (Fin 7)), (3 * h {i} - threeL h i) =
      (3 * h {0} - threeL h 0) + (3 * h {1} - threeL h 1) + (3 * h {2} - threeL h 2) := by
    simp; ring
  have sABZ : ∑ i ∈ ({0, 1, 6} : Finset (Fin 7)), (3 * h {i} - threeL h i) =
      (3 * h {0} - threeL h 0) + (3 * h {1} - threeL h 1) + (3 * h {6} - threeL h 6) := by
    simp; ring
  have sACZ : ∑ i ∈ ({0, 2, 6} : Finset (Fin 7)), (3 * h {i} - threeL h i) =
      (3 * h {0} - threeL h 0) + (3 * h {2} - threeL h 2) + (3 * h {6} - threeL h 6) := by
    simp; ring
  have sBCZ : ∑ i ∈ ({1, 2, 6} : Finset (Fin 7)), (3 * h {i} - threeL h i) =
      (3 * h {1} - threeL h 1) + (3 * h {2} - threeL h 2) + (3 * h {6} - threeL h 6) := by
    simp; ring
  have sAY : ∑ i ∈ ({0, 5} : Finset (Fin 7)), (3 * h {i} - threeL h i) =
      (3 * h {0} - threeL h 0) + (3 * h {5} - threeL h 5) := by
    simp; ring
  have sBX : ∑ i ∈ ({1, 4} : Finset (Fin 7)), (3 * h {i} - threeL h i) =
      (3 * h {1} - threeL h 1) + (3 * h {4} - threeL h 4) := by
    simp; ring
  have sCW : ∑ i ∈ ({2, 3} : Finset (Fin 7)), (3 * h {i} - threeL h i) =
      (3 * h {2} - threeL h 2) + (3 * h {3} - threeL h 3) := by
    simp; ring
  rw [sABC] at nABC; rw [sABZ] at nABZ; rw [sACZ] at nACZ; rw [sBCZ] at nBCZ
  rw [sAY] at nAY; rw [sBX] at nBX; rw [sCW] at nCW
  -- Identify `evalBVec7 f9UpperBVec h = evalSparse7 form_f9 h` via `f9_cert_ok`.
  have hok := f9_cert_ok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hflat, hval⟩, heqB⟩
  have hlist : formTree_f9.flatten = form_f9 := beq_iff_eq.mp hflat
  have hf9_eq : evalBVec7 f9UpperBVec h = evalSparse7 form_f9 h := by
    rw [← hlist, ← eval_sparseTreeToBVec7 formTree_f9 hval h]
    unfold evalBVec7
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm := BVec.eqScaled_sound 1 f9UpperBVec (sparseTreeToBVec7 formTree_f9) heqB m.val
    simp only [one_mul] at hm
    rw [hm]
  rw [← hf9_eq]
  -- Evaluate `evalBVec7 f9UpperBVec h` and compare with `3 * evalSparse7 form_lb2 hHat`.
  unfold f9UpperBVec
  simp only [evalBVec7_add, eval_bv_threeU]
  rw [eval_bv_negSub3 7 (by decide), eval_bv_negSub3 67 (by decide),
      eval_bv_negSub3 69 (by decide), eval_bv_negSub3 70 (by decide),
      eval_bv_negSub2 33 (by decide), eval_bv_negSub2 18 (by decide),
      eval_bv_negSub2 12 (by decide)]
  rw [eval_addM _ 64 33 97 (by decide) (by decide) (by decide) 6 0 5 (by decide) (by decide) (by decide),
      eval_addM _ 32 6 38 (by decide) (by decide) (by decide) 5 1 2 (by decide) (by decide) (by decide),
      eval_addM _ 8 48 56 (by decide) (by decide) (by decide) 3 4 5 (by decide) (by decide) (by decide),
      eval_addM _ 4 72 76 (by decide) (by decide) (by decide) 2 3 6 (by decide) (by decide) (by decide),
      eval_addM _ 2 80 82 (by decide) (by decide) (by decide) 1 4 6 (by decide) (by decide) (by decide),
      eval_addM _ 2 36 38 (by decide) (by decide) (by decide) 1 2 5 (by decide) (by decide) (by decide),
      eval_addM _ 1 96 97 (by decide) (by decide) (by decide) 0 5 6 (by decide) (by decide) (by decide),
      eval_addM _ 1 20 21 (by decide) (by decide) (by decide) 0 2 4 (by decide) (by decide) (by decide),
      eval_addM _ 1 10 11 (by decide) (by decide) (by decide) 0 1 3 (by decide) (by decide) (by decide),
      evalBVec7_zero]
  have m1  : maskToFinset7 1  = {0} := by decide
  have m2  : maskToFinset7 2  = {1} := by decide
  have m4  : maskToFinset7 4  = {2} := by decide
  have m7  : maskToFinset7 7  = {0, 1, 2} := by decide
  have m11 : maskToFinset7 11 = {0, 1, 3} := by decide
  have m12 : maskToFinset7 12 = {2, 3} := by decide
  have m18 : maskToFinset7 18 = {1, 4} := by decide
  have m21 : maskToFinset7 21 = {0, 2, 4} := by decide
  have m33 : maskToFinset7 33 = {0, 5} := by decide
  have m38 : maskToFinset7 38 = {1, 2, 5} := by decide
  have m56 : maskToFinset7 56 = {3, 4, 5} := by decide
  have m64 : maskToFinset7 64 = {6} := by decide
  have m67 : maskToFinset7 67 = {0, 1, 6} := by decide
  have m69 : maskToFinset7 69 = {0, 2, 6} := by decide
  have m70 : maskToFinset7 70 = {1, 2, 6} := by decide
  have m71 : maskToFinset7 71 = {0, 1, 2, 6} := by decide
  have m76 : maskToFinset7 76 = {2, 3, 6} := by decide
  have m82 : maskToFinset7 82 = {1, 4, 6} := by decide
  have m97 : maskToFinset7 97 = {0, 5, 6} := by decide
  simp only [form_lb2, evalSparse7, m1, m2, m4, m7, m11, m12, m18, m21, m33, m38, m56,
    m64, m67, m69, m70, m71, m76, m82, m97] at hLB ⊢
  push_cast at hLB ⊢
  linarith

end TransferLemma

/-! ## Fano / Steane Pure-State Witness and M1 Theorem 2 Separation -/

/-- Encode a subset `X : Finset (Fin 7)` into its 7-bit mask `0..127`. -/
def finsetToMask7 (X : Finset (Fin 7)) : Nat :=
  ∑ i ∈ X, (1 <<< i.val)

theorem finsetToMask7_maskToFinset7 (m : Nat) (hm : m < 128) :
    finsetToMask7 (maskToFinset7 m) = m := by
  have hall : ∀ k : Fin 128, finsetToMask7 (maskToFinset7 k.val) = k.val := by decide
  exact hall ⟨m, hm⟩

theorem finsetToMask7_compl (X : Finset (Fin 7)) :
    finsetToMask7 (Finset.univ \ X) = 127 ^^^ finsetToMask7 X := by
  have h1 : ∀ m : Fin 128, finsetToMask7 (Finset.univ \ maskToFinset7 m.val) = 127 ^^^ m.val := by
    decide
  have hrec : ∃ m : Fin 128, maskToFinset7 m.val = X := by
    have hlt : finsetToMask7 X < 128 := by
      unfold finsetToMask7
      have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin 7 => (1 <<< i.val)) (Finset.subset_univ X)
      have huniv : (∑ i : Fin 7, (1 <<< i.val)) = 127 := by decide
      omega
    refine ⟨⟨finsetToMask7 X, hlt⟩, ?_⟩
    ext i
    simp only [maskToFinset7, Finset.mem_filter, Finset.mem_univ, true_and]
    have hbit : ∀ (S : Finset (Fin 7)) (p : Fin 7),
        ((∑ j ∈ S, (1 <<< j.val)) >>> p.val) % 2 = 1 ↔ p ∈ S := by
      intro S p
      have htest : ∀ T : Finset (Fin 7),
          (∑ j ∈ T, (1 <<< j.val)) = ∑ j : Fin 7, if j ∈ T then (1 <<< j.val) else 0 := by
        intro T; rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [htest S]
      fin_cases p <;>
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        by_cases h0 : (0 : Fin 7) ∈ S <;> by_cases h1 : (1 : Fin 7) ∈ S <;>
        by_cases h2 : (2 : Fin 7) ∈ S <;> by_cases h3 : (3 : Fin 7) ∈ S <;>
        by_cases h4 : (4 : Fin 7) ∈ S <;> by_cases h5 : (5 : Fin 7) ∈ S <;>
        by_cases h6 : (6 : Fin 7) ∈ S <;>
        simp [h0, h1, h2, h3, h4, h5, h6]
    exact hbit X i
  rcases hrec with ⟨m, rfl⟩
  rw [finsetToMask7_maskToFinset7 m.val m.isLt]
  exact h1 m

/-- Self-dual lift `h_F = r_F + r_F^*` of the 6-party pure Steane stabilizer state (in bits),
where `h_F(m) = r_F(m) + r_F(127 ^^^ m) - 3 + popcount(m)`. -/
def steaneEntropyInt (m : Nat) : Int :=
  BVec.get rFanoBVec m + BVec.get rFanoBVec (127 ^^^ m) - 3

def hFanoInt (m : Nat) : Int :=
  steaneEntropyInt m + ((maskToFinset7 m).card : Int)

/-- Pure-symmetric entropy vector `S_F` of the 6-party pure Steane stabilizer state (in nats). -/
noncomputable def steanePureS : PureEntropy 7 where
  val X := (steaneEntropyInt (finsetToMask7 X) : ℝ) * Real.log 2
  empty_zero := by
    have h0 : finsetToMask7 (∅ : Finset (Fin 7)) = 0 := rfl
    have he0 : steaneEntropyInt 0 = 0 := by rfl
    rw [h0, he0]; simp
  univ_zero := by
    have hu : finsetToMask7 (Finset.univ : Finset (Fin 7)) = 127 := by decide
    have heu : steaneEntropyInt 127 = 0 := by rfl
    rw [hu, heu]; simp
  purity := by
    intro X
    rw [finsetToMask7_compl X]
    have hxor : ∀ m : Fin 128, steaneEntropyInt (127 ^^^ m.val) = steaneEntropyInt m.val := by decide
    have hlt : finsetToMask7 X < 128 := by
      unfold finsetToMask7
      have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin 7 => (1 <<< i.val)) (Finset.subset_univ X)
      have huniv : (∑ i : Fin 7, (1 <<< i.val)) = 127 := by decide
      omega
    rw [hxor ⟨finsetToMask7 X, hlt⟩]

theorem liftS_steanePureS_mask (m : Nat) (hm : m < 128) :
    liftS steanePureS (maskToFinset7 m) = (hFanoInt m : ℝ) * Real.log 2 := by
  unfold liftS steanePureS hFanoInt
  dsimp only
  rw [finsetToMask7_maskToFinset7 m hm]
  have hsing : ∀ i : Fin 7, (steaneEntropyInt (finsetToMask7 ({i} : Finset (Fin 7))) : ℝ) * Real.log 2 = Real.log 2 := by
    intro i
    have h1 : steaneEntropyInt (finsetToMask7 ({i} : Finset (Fin 7))) = 1 := by fin_cases i <;> decide
    rw [h1]; simp
  simp only [hsing, Finset.sum_const, nsmul_eq_mul, Int.cast_add, Int.cast_natCast]
  ring

/-- `f_9(r_F) = -3` and `f_9(h_F) = -3` (in bits), while `(f_9 + f_9 ∘ Dual)(h_F) = -6 < 0`
(so `f_9` is not blind on the self-dual slice, escaping Proposition 3). -/
theorem f9_eval_fano_and_steane :
    evalSparseInt7 form_f9 rFanoBVec = -3 ∧
    (form_f9.foldl (fun acc ⟨m, c⟩ => acc + c * hFanoInt m) 0 = -3) ∧
    (form_f9.foldl (fun acc ⟨m, c⟩ => acc + c * (2 * hFanoInt m)) 0 = -6) := by
  decide

theorem eval_f9_steanePureS :
    evalSparse7 form_f9 (liftS steanePureS) = -3 * Real.log 2 := by
  have hgen : ∀ (l : List (Nat × Int)), sparseChunkValid l = true →
      evalSparse7 l (liftS steanePureS) =
        ((l.foldl (fun acc ⟨m, c⟩ => acc + c * hFanoInt m) 0 : Int) : ℝ) * Real.log 2 := by
    intro l hl
    have hfold : ∀ (ls : List (Nat × Int)) (acc : Int), sparseChunkValid ls = true →
        ((ls.foldl (fun a ⟨m, c⟩ => a + c * hFanoInt m) acc : Int) : ℝ) * Real.log 2 =
          (acc : ℝ) * Real.log 2 + evalSparse7 ls (liftS steanePureS) := by
      intro ls
      induction ls with
      | nil => intro acc _; simp [evalSparse7]
      | cons hd tl ih =>
        intro acc hlv
        rcases hd with ⟨m, c⟩
        simp only [sparseChunkValid, List.all_cons, Bool.and_eq_true] at hlv
        have hm : m < 128 := of_decide_eq_true hlv.1
        simp only [List.foldl_cons, evalSparse7]
        rw [ih _ hlv.2, liftS_steanePureS_mask m hm]
        push_cast
        ring
    have h0 := hfold l 0 hl
    simpa using h0.symm
  have hvalid : sparseChunkValid form_f9 = true := by decide
  rw [hgen form_f9 hvalid, f9_eval_fano_and_steane.2.1]
  push_cast
  ring

/-- **M1 Theorem 2 (Six-party odd-dimension separation)**:
The self-dual lift `liftS steanePureS` of the 6-party pure Steane stabilizer state (Fano matroid
lift `h_F`) has `f_9(h_F) = -3 * log 2 < 0`, whereas `f_9 ≥ 0` on every odd-order finite abelian
subgroup arrangement and therefore on their entire conic hull. -/
theorem thm2_six_party_odd_excludes_fano :
    evalSparse7 form_f9 (liftS steanePureS) < 0 ∧
    (∀ (k : ℕ) (w : Fin k → ℝ) (hs : Fin k → (Finset (Fin 7) → ℝ)),
      (∀ i, 0 ≤ w i) →
      (∀ i, ∃ (V : Type) (_ : AddCommGroup V) (_ : Fintype V) (U : Fin 7 → AddSubgroup V),
        Odd (Fintype.card V) ∧ hs i = (@subgroupPolymatroid V _ _ _ U).val) →
      ¬ (∀ X : Finset (Fin 7), liftS steanePureS X = ∑ i : Fin k, w i * hs i X)) := by
  have hneg : evalSparse7 form_f9 (liftS steanePureS) < 0 := by
    rw [eval_f9_steanePureS]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  refine ⟨hneg, ?_⟩
  intro k w hs hw hodd_hs heq
  have hlin : ∀ l : List (Nat × Int),
      evalSparse7 l (liftS steanePureS) = ∑ i : Fin k, w i * evalSparse7 l (hs i) := by
    intro l
    induction l with
    | nil => simp [evalSparse7]
    | cons hd tl ih =>
      rcases hd with ⟨m, c⟩
      simp only [evalSparse7, heq (maskToFinset7 m), ih]
      rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  have hnonneg : 0 ≤ ∑ i : Fin k, w i * evalSparse7 form_f9 (hs i) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ?_
    rcases hodd_hs i with ⟨V, _, _, U, hodd, heqi⟩
    rw [heqi]
    exact f9_nonneg_of_odd hodd U
  rw [hlin form_f9] at hneg
  linarith

end M1Lean
