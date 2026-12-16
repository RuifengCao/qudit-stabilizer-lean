module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import M1Lean.AbelianPhaseSpace

/-!
# M1Lean Layer-3 Interface Specification (Theorem 1 & Corollary 1)

Defines the algebraic and combinatorial predicates for the finite-dimensional Hilbert-space
operator-algebraic rigidity of M1 Theorem 1 and Corollary 1 (Supplementary Note 10,
`appK_qss.tex` lines 205-295), verified combinatorial facts `(A)`, `(B)`, `(G1)-(G4)` on
`AG(3,2)` and `R_8`, and the direct Step-6 bridge into `M1Lean.lemma10_4_ag32_two_torsion`
and `M1Lean.lemma10_4_r8_odd_card`.
-/

@[expose] public section

namespace M1Lean.Layer3

open scoped Matrix ComplexOrder BigOperators

/-- Coordinates of the eight systems in `GF(2)^3`:
`0 = R (000)`, `1 = A (100)`, `2 = B (010)`, `3 = C (001)`,
`4 = W (110)`, `5 = X (101)`, `6 = Y (011)`, `7 = Z (111)`. -/
def cubeCoord : Fin 8 → Fin 3 → ZMod 2
  | 0 => ![0, 0, 0] -- R
  | 1 => ![1, 0, 0] -- A
  | 2 => ![0, 1, 0] -- B
  | 3 => ![0, 0, 1] -- C
  | 4 => ![1, 1, 0] -- W
  | 5 => ![1, 0, 1] -- X
  | 6 => ![0, 1, 1] -- Y
  | 7 => ![1, 1, 1] -- Z

/-- Inverse lookup from `GF(2)^3` coordinates to `Fin 8`. -/
def ofCubeCoord (v : Fin 3 → ZMod 2) : Fin 8 :=
  match v 0, v 1, v 2 with
  | 0, 0, 0 => 0
  | 1, 0, 0 => 1
  | 0, 1, 0 => 2
  | 0, 0, 1 => 3
  | 1, 1, 0 => 4
  | 1, 0, 1 => 5
  | 0, 1, 1 => 6
  | 1, 1, 1 => 7

/-- Addition on the eight cube vertices induced by `GF(2)^3`. -/
def cubeAdd (u v : Fin 8) : Fin 8 :=
  ofCubeCoord (cubeCoord u + cubeCoord v)

theorem cubeCoord_ofCubeCoord (v : Fin 3 → ZMod 2) :
    cubeCoord (ofCubeCoord v) = v := by
  have h : ∀ a b c : ZMod 2, cubeCoord (ofCubeCoord ![a, b, c]) = ![a, b, c] := by
    decide
  have hv : v = ![v 0, v 1, v 2] := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  exact h (v 0) (v 1) (v 2)

theorem ofCubeCoord_cubeCoord (u : Fin 8) : ofCubeCoord (cubeCoord u) = u := by
  revert u; decide

theorem cubeAdd_comm (u v : Fin 8) : cubeAdd u v = cubeAdd v u := by
  revert u v; decide

theorem cubeAdd_assoc (u v w : Fin 8) : cubeAdd (cubeAdd u v) w = cubeAdd u (cubeAdd v w) := by
  revert u v w; decide

theorem cubeAdd_self (u : Fin 8) : cubeAdd u u = 0 := by
  revert u; decide

/-- The seven Fano lines on players `A..Z` (`1..7` in `Fin 8`). -/
def fanoLines8 : List (Finset (Fin 8)) :=
  [ {1, 2, 4}, -- ABW
    {1, 3, 5}, -- ACX
    {2, 3, 6}, -- BCY
    {1, 6, 7}, -- AYZ
    {2, 5, 7}, -- BXZ
    {3, 4, 7}, -- CWZ
    {4, 5, 6}  -- WXY
  ]

/-- The 14 affine planes of `AG(3,2)` on `Fin 8` (all 4-element subsets with
zero sum in `GF(2)^3`). -/
def ag32Planes : List (Finset (Fin 8)) :=
  [ {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 2, 3, 6}, {0, 1, 6, 7},
    {0, 2, 5, 7}, {0, 3, 4, 7}, {0, 4, 5, 6},
    {3, 5, 6, 7}, {2, 4, 6, 7}, {1, 4, 5, 7}, {2, 3, 4, 5},
    {1, 3, 4, 6}, {1, 2, 5, 6}, {1, 2, 3, 7} ]

/-- The 12 affine planes of the real cube matroid `R_8` on `Fin 8`
(excluding the two tetrahedra `{R,W,X,Y} = {0,4,5,6}` and `{A,B,C,Z} = {1,2,3,7}`). -/
def r8Planes : List (Finset (Fin 8)) :=
  ag32Planes.filter fun P => P ≠ {0, 4, 5, 6} ∧ P ≠ {1, 2, 3, 7}

/-- Rank function of the paving matroid `AG(3,2)` on `Fin 8`. -/
def ag32Rank (S : Finset (Fin 8)) : ℕ :=
  if S.card ≤ 3 then S.card
  else if S.card = 4 ∧ S ∈ ag32Planes then 3
  else 4

/-- Rank function of the paving matroid `R_8` on `Fin 8`. -/
def r8Rank (S : Finset (Fin 8)) : ℕ :=
  if S.card ≤ 3 then S.card
  else if S.card = 4 ∧ S ∈ r8Planes then 3
  else 4

/-- Good directions for `AG(3,2)` (all 7 nonzero directions in `GF(2)^3`). -/
def ag32GoodDirs : List (Fin 8) := [1, 2, 3, 4, 5, 6, 7]

/-- Good directions for `R_8` (the three cube edge directions `100, 010, 001` and the body
diagonal `111`). -/
def r8GoodDirs : List (Fin 8) := [1, 2, 3, 7]

/-- A plane `P` splits into `δ`-pairs if `P` is invariant under `v ↦ cubeAdd v δ`. -/
def planeSplitsAlong (P : Finset (Fin 8)) (δ : Fin 8) : Bool :=
  δ != 0 && decide (∀ v ∈ P, cubeAdd v δ ∈ P)

theorem ag32_planes_count : ag32Planes.length = 14 := rfl
theorem r8_planes_count : r8Planes.length = 12 := rfl
theorem ag32_rank_RWXY : ag32Rank {0, 4, 5, 6} = 3 := rfl
theorem r8_rank_RWXY : r8Rank {0, 4, 5, 6} = 4 := rfl

/-- Combinatorial property `(A)`: every subset of size `≤ 3` is independent in `AG(3,2)` and `R_8`. -/
theorem propA_indep_le3 :
    (∀ S : Finset (Fin 8), S.card ≤ 3 → ag32Rank S = S.card) ∧
    (∀ S : Finset (Fin 8), S.card ≤ 3 → r8Rank S = S.card) := by
  constructor <;> (intro S hS; simp [ag32Rank, r8Rank, hS])

/-- Combinatorial properties `(G1)`-`(G4)` for `AG(3,2)` (M1 `appK_qss.tex` L250). -/
theorem ag32_good_dir_properties :
    -- Every `δ ∈ ag32GoodDirs` is good: any two distinct `δ`-pairs form a plane of `AG(3,2)`.
    (∀ δ : Fin 8, δ ∈ ag32GoodDirs → ∀ u v : Fin 8,
      u ≠ v → u ≠ cubeAdd v δ →
      ({u, cubeAdd u δ, v, cubeAdd v δ} : Finset (Fin 8)) ∈ ag32Planes) ∧
    -- (G1) Every plane splits along at least two distinct good directions.
    (ag32Planes.all (fun P =>
      ag32GoodDirs.any (fun δ =>
        ag32GoodDirs.any (fun γ =>
          δ != γ && planeSplitsAlong P δ && planeSplitsAlong P γ))) = true) ∧
    -- (G2) Any two distinct good directions and any base point span a plane.
    (∀ δ γ : Fin 8, δ ∈ ag32GoodDirs → γ ∈ ag32GoodDirs → δ ≠ γ → ∀ v : Fin 8,
      ({v, cubeAdd v δ, cubeAdd v γ, cubeAdd (cubeAdd v δ) γ} : Finset (Fin 8)) ∈ ag32Planes) ∧
    -- (G3) The good directions span all of `Fin 8`.
    (∀ v : Fin 8, v = 0 ∨ v ∈ ag32GoodDirs) ∧
    -- (G4) Every good direction has a plane containing no `δ`-pair.
    (ag32GoodDirs.all (fun δ =>
      ag32Planes.any (fun P => decide (∀ v ∈ P, cubeAdd v δ ∉ P))) = true) := by
  refine ⟨?_, rfl, ?_, ?_, rfl⟩
  · simp only [ag32GoodDirs, ag32Planes, List.mem_cons, List.not_mem_nil, or_false]; decide
  · simp only [ag32GoodDirs, ag32Planes, List.mem_cons, List.not_mem_nil, or_false]; decide
  · simp only [ag32GoodDirs, List.mem_cons, List.not_mem_nil, or_false]; decide

/-- Combinatorial properties `(G1)`-`(G4)` for `R_8` (M1 `appK_qss.tex` L250). -/
theorem r8_good_dir_properties :
    -- Every `δ ∈ r8GoodDirs` is good: any two distinct `δ`-pairs form a plane of `R_8`.
    (∀ δ : Fin 8, δ ∈ r8GoodDirs → ∀ u v : Fin 8,
      u ≠ v → u ≠ cubeAdd v δ →
      ({u, cubeAdd u δ, v, cubeAdd v δ} : Finset (Fin 8)) ∈ r8Planes) ∧
    -- (G1) Every plane of `R_8` splits along at least two distinct good directions.
    (r8Planes.all (fun P =>
      r8GoodDirs.any (fun δ =>
        r8GoodDirs.any (fun γ =>
          δ != γ && planeSplitsAlong P δ && planeSplitsAlong P γ))) = true) ∧
    -- (G2) Any two distinct good directions and any base point span a plane of `R_8`.
    (∀ δ γ : Fin 8, δ ∈ r8GoodDirs → γ ∈ r8GoodDirs → δ ≠ γ → ∀ v : Fin 8,
      ({v, cubeAdd v δ, cubeAdd v γ, cubeAdd (cubeAdd v δ) γ} : Finset (Fin 8)) ∈ r8Planes) ∧
    -- (G3) The good directions `1, 2, 3, 7` span all of `Fin 8` (`≤ 2` steps from `0`).
    (∀ v : Fin 8, v = 0 ∨ v ∈ r8GoodDirs ∨
      ∃ δ : Fin 8, ∃ γ : Fin 8, δ ∈ r8GoodDirs ∧ γ ∈ r8GoodDirs ∧ v = cubeAdd δ γ) ∧
    -- (G4) Every good direction has a plane of `R_8` containing no `δ`-pair.
    (r8GoodDirs.all (fun δ =>
      r8Planes.any (fun P => decide (∀ v ∈ P, cubeAdd v δ ∉ P))) = true) := by
  refine ⟨?_, rfl, ?_, ?_, rfl⟩
  · simp only [r8GoodDirs, r8Planes, List.mem_cons, List.not_mem_nil, or_false]; decide
  · simp only [r8GoodDirs, r8Planes, List.mem_cons, List.not_mem_nil, or_false]; decide
  · simp only [r8GoodDirs, List.mem_cons, List.not_mem_nil, or_false]; decide

/-- Knill nice error basis (Supplementary Note 10, `appK_qss.tex` L205 & Lemma 10.6):
a family of `D^2` unitaries on `ℂ^D` indexed by a finite group `G` of order `D^2`,
pairwise Hilbert-Schmidt orthogonal with `Tr(U_g† U_h) = D * δ_{gh}`, and
closed under multiplication up to scalars. -/
structure IsNiceErrorBasis (D : ℕ) (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (U : G → Matrix (Fin D) (Fin D) ℂ) : Prop where
  card_G : Fintype.card G = D ^ 2
  unitary_mem : ∀ g : G, U g ∈ Matrix.unitaryGroup (Fin D) ℂ
  hs_orth : ∀ g h : G,
    Matrix.trace ((U g)ᴴ * U h) = if g = h then (D : ℂ) else 0
  mul_up_to_scalar : ∀ g h : G, ∃ c : ℂ, U g * U h = c • U (g * h)

/-- Nondegenerate alternating bicharacter on a finite abelian group `G`
(Supplementary Lemma 10.7, `appK_qss.tex` L237). -/
structure IsAltBicharacter (G : Type*) [AddCommGroup G] [Fintype G]
    (β : G → G → ℂ) : Prop where
  map_add_left : ∀ x y z : G, β (x + y) z = β x z * β y z
  map_add_right : ∀ x y z : G, β x (y + z) = β x y * β x z
  alt : ∀ x : G, β x x = 1
  nondeg : ∀ x : G, (∀ y : G, β x y = 1) → x = 0

/-- Bridge helper: given an additive subgroup `L ≤ V_R × (Fin 7 → V)` whose
projection cardinalities match `ag32Rank` (respectively `r8Rank`), it satisfies
`M1Lean.AbelianPhaseSpaceCommon` and immediately triggers `lemma10_4_ag32_two_torsion`
(respectively `lemma10_4_r8_odd_card`). -/
theorem mkAbelianPhaseSpaceCommon
    {V_R V : Type*} [AddCommGroup V_R] [AddCommGroup V] [Fintype V_R] [Fintype V]
    (L : AddSubgroup (V_R × (Fin 7 → V)))
    (r : Finset (Fin 8) → ℕ)
    (h_proj : ∀ T : Finset (Fin 7),
      Nat.card ↥(L.map (M1Lean.prRT T)) =
        Nat.card ↥(L.map (AddMonoidHom.fst V_R (Fin 7 → V))) *
          (Nat.card V) ^ (r (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩)) - 1))
    (hr_univ : r (insert 0 ((Finset.univ : Finset (Fin 7)).map ⟨Fin.succ, Fin.succ_injective _⟩)) = 4)
    (hr_ABC : r {0, 1, 2, 3} = 4)
    (hr_ABW : r {0, 1, 2, 4} = 3) (hr_ACX : r {0, 1, 3, 5} = 3) (hr_BCY : r {0, 2, 3, 6} = 3)
    (hr_BCW : r {0, 2, 3, 4} = 4) (hr_ACW : r {0, 1, 3, 4} = 4) (hr_BCX : r {0, 2, 3, 5} = 4)
    (hr_ABX : r {0, 1, 2, 5} = 4) (hr_ACY : r {0, 1, 3, 6} = 4) (hr_ABY : r {0, 1, 2, 6} = 4)
    (hr_BCZ : r {0, 2, 3, 7} = 4) (hr_ACZ : r {0, 1, 3, 7} = 4) (hr_ABZ : r {0, 1, 2, 7} = 4)
    (hr_AYZ : r {0, 1, 6, 7} = 3) (hr_BXZ : r {0, 2, 5, 7} = 3) (hr_CWZ : r {0, 3, 4, 7} = 3) :
    M1Lean.AbelianPhaseSpaceCommon V_R V L where
  card_univ := by simpa [hr_univ] using h_proj Finset.univ
  card_ABC  := by simpa [hr_ABC]  using h_proj {0, 1, 2}
  card_ABW  := by simpa [hr_ABW]  using h_proj {0, 1, 3}
  card_ACX  := by simpa [hr_ACX]  using h_proj {0, 2, 4}
  card_BCY  := by simpa [hr_BCY]  using h_proj {1, 2, 5}
  card_BCW  := by simpa [hr_BCW]  using h_proj {1, 2, 3}
  card_ACW  := by simpa [hr_ACW]  using h_proj {0, 2, 3}
  card_BCX  := by simpa [hr_BCX]  using h_proj {1, 2, 4}
  card_ABX  := by simpa [hr_ABX]  using h_proj {0, 1, 4}
  card_ACY  := by simpa [hr_ACY]  using h_proj {0, 2, 5}
  card_ABY  := by simpa [hr_ABY]  using h_proj {0, 1, 5}
  card_BCZ  := by simpa [hr_BCZ]  using h_proj {1, 2, 6}
  card_ACZ  := by simpa [hr_ACZ]  using h_proj {0, 2, 6}
  card_ABZ  := by simpa [hr_ABZ]  using h_proj {0, 1, 6}
  card_AYZ  := by simpa [hr_AYZ]  using h_proj {0, 5, 6}
  card_BXZ  := by simpa [hr_BXZ]  using h_proj {1, 4, 6}
  card_CWZ  := by simpa [hr_CWZ]  using h_proj {2, 3, 6}

/-- Instant Step-6 closure for `AG(3,2)`: once Step 5 produces the phase-space
group `V` (`|V| = D^2`) and stabilizer label subgroup `L ≤ V × (Fin 7 → V)`
with `ag32Rank` projections, `2 • x = 0` follows immediately. -/
theorem step6_ag32_closure
    {V : Type*} [AddCommGroup V] [Fintype V]
    (L : AddSubgroup (V × (Fin 7 → V)))
    (h_proj : ∀ T : Finset (Fin 7),
      Nat.card ↥(L.map (M1Lean.prRT T)) =
        Nat.card ↥(L.map (AddMonoidHom.fst V (Fin 7 → V))) *
          (Nat.card V) ^ (ag32Rank (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩)) - 1)) :
    ∀ x : V, (2 : ℕ) • x = 0 := by
  have hc : M1Lean.AbelianPhaseSpaceCommon V V L :=
    mkAbelianPhaseSpaceCommon L ag32Rank h_proj
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hWXY : Nat.card ↥(L.map (M1Lean.prRT {3, 4, 5})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V (Fin 7 → V))) * (Nat.card V) ^ 2 := by
    simpa [ag32Rank, ag32Planes] using h_proj {3, 4, 5}
  exact M1Lean.lemma10_4_ag32_two_torsion L hc hWXY

/-- Instant Step-6 closure for `R_8`: once Step 5 produces the phase-space
group `V` (`|V| = D^2`) and stabilizer label subgroup `L ≤ V × (Fin 7 → V)`
with `r8Rank` projections, `|V|` is odd (so `D` is odd). -/
theorem step6_r8_closure
    {V : Type*} [AddCommGroup V] [Fintype V]
    (L : AddSubgroup (V × (Fin 7 → V)))
    (h_proj : ∀ T : Finset (Fin 7),
      Nat.card ↥(L.map (M1Lean.prRT T)) =
        Nat.card ↥(L.map (AddMonoidHom.fst V (Fin 7 → V))) *
          (Nat.card V) ^ (r8Rank (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩)) - 1)) :
    (∀ x : V, (2 : ℕ) • x = 0 → x = 0) ∧ Odd (Fintype.card V) := by
  have hc : M1Lean.AbelianPhaseSpaceCommon V V L :=
    mkAbelianPhaseSpaceCommon L r8Rank h_proj
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hWXY : Nat.card ↥(L.map (M1Lean.prRT {3, 4, 5})) =
      Nat.card ↥(L.map (AddMonoidHom.fst V (Fin 7 → V))) * (Nat.card V) ^ 3 := by
    simpa [r8Rank, r8Planes, ag32Planes] using h_proj {3, 4, 5}
  exact M1Lean.lemma10_4_r8_odd_card L hc hWXY

end M1Lean.Layer3
