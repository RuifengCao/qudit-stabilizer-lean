module

public import M1Lean.Polymatroid
public import M1Lean.Blindness
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Pure-Kernel Checker for M1 Supplementary Lemma 10.3 (`1,020` Forcing Certificates)

Defines the compact `Nat`/`Int` Farkas forcing certificate representation on `Fin 8`
(matching `s39_ideal_certificates.json`: players `A..Z` = bits `0..6`, reference `R` = bit `7`),
the `BVec 8` trie accumulator and structural equality checker, and the soundness theorem
converting any verified certificate batch (`by rfl`, zero `native_decide`, zero `sorry`) into
exact real inequalities `g(X) ≥ r(X)` and `g(X) ≤ r(X)` on any `Polymatroid 8`.
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

/-- Structural `Int` equality avoiding `BEq` typeclass overhead during kernel reduction. -/
def zEqB : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

theorem zEqB_sound {a b : Int} (h : zEqB a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have hmn : m = n := Nat.eq_of_beq_eq_true h
      rw [hmn]
    | negSucc n => simp [zEqB] at h
  | negSucc m =>
    cases b with
    | ofNat n => simp [zEqB] at h
    | negSucc n =>
      have hmn : m = n := Nat.eq_of_beq_eq_true h
      rw [hmn]

/-- Monomorphic `Nat` strict less-than avoiding `Decidable`/`LT` typeclass overhead in kernel reduction. -/
def natLtB (a b : Nat) : Bool := Nat.ble (Nat.add a 1) b

theorem natLtB_eq {a b : Nat} : natLtB a b = true ↔ a < b := by
  unfold natLtB
  change Nat.ble (a + 1) b = true ↔ a < b
  rw [Nat.ble_eq]
  omega

/-- Monomorphic `BVec` point-update avoiding `HMod`/`HDiv`/`BEq`/`HAdd` typeclass overhead. -/
def bvecAddAtZ : {k : Nat} → BVec k → Nat → Int → BVec k
  | 0, .leaf v, _, δ => .leaf (Int.add v δ)
  | _ + 1, .node l r, idx, δ =>
    if Nat.beq (Nat.mod idx 2) 0 then .node (bvecAddAtZ l (Nat.div idx 2) δ) r
    else .node l (bvecAddAtZ r (Nat.div idx 2) δ)

theorem bvecAddAtZ_eq {k : Nat} (t : BVec k) (idx : Nat) (δ : Int) :
    bvecAddAtZ t idx δ = BVec.addAt t idx δ := by
  induction k generalizing idx with
  | zero => cases t; rfl
  | succ k ih =>
    cases t with
    | node l r =>
      simp only [bvecAddAtZ, BVec.addAt]
      change (if (idx % 2 == 0) = true then BVec.node (bvecAddAtZ l (idx / 2) δ) r
              else BVec.node l (bvecAddAtZ r (idx / 2) δ)) = _
      split_ifs <;> simp [ih]

/-- Exact `2^i` for `i < 8`. -/
def pow28 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | _ => 0

theorem pow28_eq_two_pow (i : Fin 8) : pow28 i.val = 2 ^ i.val := by
  revert i; decide

/-- The 7 Fano line masks on bits `0..6` (`A=0, B=1, C=2, W=3, X=4, Y=5, Z=6`). -/
def fanoLineMasks7 : List Nat := [11, 21, 38, 97, 82, 76, 56]

/-- Membership in `Γ_F` on a 7-bit player mask `T ∈ 0..127`: contains a Fano line. -/
def isAuthF7 (T : Nat) : Bool :=
  fanoLineMasks7.any (fun lm => Nat.beq (Nat.land T lm) lm)

/-- Membership in `Γ_NF` on a 7-bit player mask `T ∈ 0..127`: differs from `Γ_F` solely at
`WXY = 56` (unauthorized in `Γ_NF`) and `ABCZ = 71` (authorized in `Γ_NF`). -/
def isAuthNF7 (T : Nat) : Bool :=
  if Nat.beq T 56 then false
  else if Nat.beq T 71 then true
  else isAuthF7 T

/-- Access predicate selected by `isF : Bool` (`true` = `Γ_F`, `false` = `Γ_NF`). -/
def isAuthCase (isF : Bool) (T : Nat) : Bool :=
  if isF then isAuthF7 T else isAuthNF7 T

/-- Popcount of an 8-bit mask. -/
def popcount8 (m : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.mod m 2) (Nat.mod (Nat.div m 2) 2))
    (Nat.add (Nat.mod (Nat.div m 4) 2) (Nat.mod (Nat.div m 8) 2)))
    (Nat.add (Nat.add (Nat.mod (Nat.div m 16) 2) (Nat.mod (Nat.div m 32) 2))
      (Nat.add (Nat.mod (Nat.div m 64) 2) (Nat.mod (Nat.div m 128) 2)))

/-- The 14 affine planes of `AG(3,2)` in `s39` bit order (`A..Z = 0..6`, `R = 7`). -/
def ag32PlaneMasksS39 : List Nat :=
  [139, 149, 166, 225, 210, 204, 184, 116, 106, 89, 30, 45, 51, 71]

/-- The 12 affine planes of `R_8` in `s39` bit order (removing `RWXY = 184` and `ABCZ = 71`). -/
def r8PlaneMasksS39 : List Nat :=
  [139, 149, 166, 225, 210, 204, 116, 106, 89, 30, 45, 51]

/-- Exact rank of an 8-bit mask `m ∈ 0..255` in `AG(3,2)` (`isF = true`) or `R_8` (`isF = false`)
in `s39` bit order (`A..Z = 0..6`, `R = 7`). -/
def matroidRankS39 (isF : Bool) (m : Nat) : Nat :=
  let c := popcount8 m
  if Nat.ble c 3 then c
  else if Nat.beq c 4 &&
    (if isF then ag32PlaneMasksS39.any (Nat.beq m) else r8PlaneMasksS39.any (Nat.beq m)) then 3
  else 4

/-- A single denominator-cleared Farkas forcing certificate for one `(case, mask, sense)`. -/
structure ForcingCert where
  mask : Nat
  isLower : Bool
  denom : Nat
  monos : List (Nat × Nat)
  subs : List (Nat × Nat × Nat × Nat)
  norms : List (Nat × Int)
  auths : List (Nat × Int)
  unauths : List (Nat × Int)

/-- Accumulate `monos` (`y * (g(255) - g(255 - 2^i))`) into a `BVec 8`. -/
def accMonos (acc : BVec 8) : List (Nat × Nat) → Option (BVec 8)
  | [] => some acc
  | (i, y) :: rest =>
    if natLtB i 8 then
      let yi : Int := Int.ofNat y
      let acc1 := bvecAddAtZ acc 255 yi
      let acc2 := bvecAddAtZ acc1 (Nat.sub 255 (pow28 i)) (Int.neg yi)
      accMonos acc2 rest
    else none

/-- Accumulate `subs` (`y * (g(K|i) + g(K|j) - g(K|i|j) - g(K))`) into a `BVec 8`. -/
def accSubs (acc : BVec 8) : List (Nat × Nat × Nat × Nat) → Option (BVec 8)
  | [] => some acc
  | (i, j, K, y) :: rest =>
    let bi := pow28 i
    let bj := pow28 j
    if natLtB i j && natLtB j 8 && natLtB K 256 && Nat.beq (Nat.land K (Nat.lor bi bj)) 0 then
      let yi : Int := Int.ofNat y
      let nyi : Int := Int.neg yi
      let acc1 := bvecAddAtZ acc (Nat.add K bi) yi
      let acc2 := bvecAddAtZ acc1 (Nat.add K bj) yi
      let acc3 := bvecAddAtZ acc2 (Nat.add (Nat.add K bi) bj) nyi
      let acc4 := if Nat.beq K 0 then acc3 else bvecAddAtZ acc3 K nyi
      accSubs acc4 rest
    else none

/-- Accumulate `norms` (`z * g(2^i)`, RHS `+= z`). -/
def accNorms (acc : BVec 8) (rhs : Int) : List (Nat × Int) → Option (BVec 8 × Int)
  | [] => some (acc, rhs)
  | (i, z) :: rest =>
    if natLtB i 8 then
      accNorms (bvecAddAtZ acc (pow28 i) z) (Int.add rhs z) rest
    else none

/-- Accumulate `auths` (`z * (g(T + 128) - g(T))`, RHS `+= 0`). -/
def accAuths (isF : Bool) (acc : BVec 8) : List (Nat × Int) → Option (BVec 8)
  | [] => some acc
  | (T, z) :: rest =>
    if natLtB 0 T && natLtB T 128 && isAuthCase isF T then
      let acc1 := bvecAddAtZ acc (Nat.add T 128) z
      let acc2 := bvecAddAtZ acc1 T (Int.neg z)
      accAuths isF acc2 rest
    else none

/-- Accumulate `unauths` (`z * (g(T + 128) - g(T))`, RHS `+= z`). -/
def accUnauths (isF : Bool) (acc : BVec 8) (rhs : Int) : List (Nat × Int) → Option (BVec 8 × Int)
  | [] => some (acc, rhs)
  | (T, z) :: rest =>
    if natLtB 0 T && natLtB T 128 && !(isAuthCase isF T) then
      let acc1 := bvecAddAtZ acc (Nat.add T 128) z
      let acc2 := bvecAddAtZ acc1 T (Int.neg z)
      accUnauths isF acc2 (Int.add rhs z) rest
    else none

/-- Check that every leaf `idx ∈ 1..255` of `t : BVec k` equals `expected` if `idx == target` and
`0` otherwise (leaf `0` is ignored because `g(∅) = 0`). -/
def bvecCheckSingle (target : Nat) (expected : Int) : {k : Nat} → Nat → Nat → BVec k → Bool
  | 0, base, _, .leaf v =>
    if Nat.beq base 0 then true
    else if Nat.beq base target then zEqB v expected
    else zEqB v (Int.ofNat 0)
  | _ + 1, base, bit, .node l r =>
    bvecCheckSingle target expected base (Nat.mul bit 2) l &&
    bvecCheckSingle target expected (Nat.add base bit) (Nat.mul bit 2) r

/-- Verify one `ForcingCert` for case `isF`. -/
def checkForcingCert (isF : Bool) (c : ForcingCert) : Bool :=
  if Nat.beq c.denom 0 || Nat.beq c.mask 0 || Nat.ble 256 c.mask then false
  else
    match accMonos (BVec.zero 8) c.monos with
    | none => false
    | some a1 =>
      match accSubs a1 c.subs with
      | none => false
      | some a2 =>
        match accNorms a2 (Int.ofNat 0) c.norms with
        | none => false
        | some (a3, r3) =>
          match accAuths isF a3 c.auths with
          | none => false
          | some a4 =>
            match accUnauths isF a4 r3 c.unauths with
            | none => false
            | some (a5, r5) =>
              let expCoeff : Int := if c.isLower then Int.ofNat c.denom else Int.neg (Int.ofNat c.denom)
              let expRhs : Int := Int.mul expCoeff (Int.ofNat (matroidRankS39 isF c.mask))
              bvecCheckSingle c.mask expCoeff 0 1 a5 && zEqB r5 expRhs

/-- Linear-time consecutive-pair verifier: checks `cnt` consecutive masks `m, m+1, ..., m+cnt-1`,
each supplied as a `(lower, upper)` pair in order, with zero quadratic list scanning. -/
def checkForcingConsec (isF : Bool) : Nat → Nat → List ForcingCert → Bool
  | _, 0, [] => true
  | m, cnt + 1, cLo :: cHi :: rest =>
    Nat.beq cLo.mask m && cLo.isLower &&
    Nat.beq cHi.mask m && !cHi.isLower &&
    checkForcingCert isF cLo && checkForcingCert isF cHi &&
    checkForcingConsec isF (Nat.add m 1) cnt rest
  | _, _, _ => false

/-! ## Soundness: Converting `checkForcingCert = true` into Exact Inequalities on `Polymatroid 8` -/

/-- Convert an 8-bit mask `m < 256` to a `Finset (Fin 8)` (`A..Z = 0..6`, `R = 7`). -/
def maskToFinset8 (m : Nat) : Finset (Fin 8) :=
  Finset.univ.filter (fun i : Fin 8 => (m / pow28 i.val) % 2 == 1)

/-- Convert a `Finset (Fin 8)` to its 8-bit mask. -/
def finsetToMask8 (X : Finset (Fin 8)) : Nat :=
  ∑ i ∈ X, pow28 i.val

theorem finsetToMask8_lt (X : Finset (Fin 8)) : finsetToMask8 X < 256 := by
  unfold finsetToMask8
  have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin 8 => pow28 i.val) (Finset.subset_univ X)
  have huniv : (∑ i : Fin 8, pow28 i.val) = 255 := by decide
  omega

theorem maskToFinset8_finsetToMask8 (X : Finset (Fin 8)) :
    maskToFinset8 (finsetToMask8 X) = X := by
  classical
  have hmem : ∀ (X : Finset (Fin 8)) (i : Fin 8),
      (finsetToMask8 X / pow28 i.val) % 2 = if i ∈ X then 1 else 0 := by
    intro X i
    have hsplit : finsetToMask8 X =
        (∑ j ∈ X.filter (fun j => j.val < i.val), pow28 j.val) +
        (if i ∈ X then pow28 i.val else 0) +
        (∑ j ∈ X.filter (fun j => i.val < j.val), pow28 j.val) := by
      unfold finsetToMask8
      have hpart : X = (X.filter (fun j => j.val < i.val)) ∪
          (X.filter (fun j => j.val = i.val)) ∪ (X.filter (fun j => i.val < j.val)) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hj
          rcases lt_trichotomy j.val i.val with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨hj, h1⟩)
          · exact Or.inl (Or.inr ⟨hj, h2⟩)
          · exact Or.inr ⟨hj, h3⟩
        · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
      have hd1 : Disjoint (X.filter (fun j => j.val < i.val)) (X.filter (fun j => j.val = i.val)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd2 : Disjoint ((X.filter (fun j => j.val < i.val)) ∪ (X.filter (fun j => j.val = i.val)))
          (X.filter (fun j => i.val < j.val)) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
               Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
      conv_lhs => rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
      congr 1; congr 1
      by_cases hi : i ∈ X
      · simp only [hi, ↓reduceIte]
        have heq : X.filter (fun j => j.val = i.val) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
          exact ⟨fun h => h.2, fun h => ⟨Fin.ext h ▸ hi, h⟩⟩
        rw [heq, Finset.sum_singleton]
      · simp only [hi, ↓reduceIte]
        have heq : X.filter (fun j => j.val = i.val) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hj hval; exact hi (Fin.ext hval ▸ hj)
        rw [heq, Finset.sum_empty]
    have hlow_lt : ∑ j ∈ X.filter (fun j => j.val < i.val), pow28 j.val < pow28 i.val := by
      have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin 8 => pow28 j.val)
        (Finset.filter_subset_filter (fun j => j.val < i.val) (Finset.subset_univ X))
      have hsum_lt : ∀ i : Fin 8, (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => j.val < i.val), pow28 j.val) < pow28 i.val := by
        decide
      exact lt_of_le_of_lt hle (hsum_lt i)
    have hhi_dvd : (2 * pow28 i.val) ∣ ∑ j ∈ X.filter (fun j => i.val < j.val), pow28 j.val := by
      refine Finset.dvd_sum fun j hj => ?_
      have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
      have hdvd : ∀ a b : Fin 8, a.val < b.val → (2 * pow28 a.val) ∣ pow28 b.val := by decide
      exact hdvd i j hlt
    rcases hhi_dvd with ⟨q, hq⟩
    have hpos : 0 < pow28 i.val := by
      have hp : ∀ k : Fin 8, 0 < pow28 k.val := by decide
      exact hp i
    rw [hsplit, hq]
    by_cases hi : i ∈ X
    · simp only [hi, ↓reduceIte]
      set lo := ∑ j ∈ X.filter (fun j => j.val < i.val), pow28 j.val
      have hdiv : (lo + pow28 i.val + 2 * pow28 i.val * q) / pow28 i.val = 1 + 2 * q := by
        have hEq : lo + pow28 i.val + 2 * pow28 i.val * q = lo + pow28 i.val * (1 + 2 * q) := by ring
        rw [hEq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow_lt, zero_add]
      rw [hdiv]; omega
    · simp only [hi, ↓reduceIte, add_zero]
      set lo := ∑ j ∈ X.filter (fun j => j.val < i.val), pow28 j.val
      have hdiv : (lo + 2 * pow28 i.val * q) / pow28 i.val = 2 * q := by
        have hEq : lo + 2 * pow28 i.val * q = lo + pow28 i.val * (2 * q) := by ring
        rw [hEq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow_lt, zero_add]
      rw [hdiv]; omega
  ext i
  simp only [maskToFinset8, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
  rw [hmem X i]
  by_cases hi : i ∈ X <;> simp [hi]

private theorem nat_add_two_pow_eq_or :
    ∀ (n K : Nat), (K &&& 2 ^ n) = 0 → K + 2 ^ n = (K ||| 2 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro K hdisj
    simp only [Nat.pow_zero] at hdisj ⊢
    have hmod : K % 2 = 0 := by
      have hbit0 := congrArg (fun x => x.testBit 0) hdisj
      simp [Nat.testBit_zero] at hbit0
      omega
    apply Nat.eq_of_testBit_eq
    intro b
    cases b with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero]
      simp only [hmod, Nat.testBit_zero]
      have h1 : (K + 1) % 2 = 1 := by omega
      simp [h1]
    | succ b =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (K + 1) / 2 = K / 2 := by omega
      have h1div : (1 : Nat).testBit (b + 1) = false := by simp [Nat.testBit_succ]
      rw [hdiv, h1div, Bool.or_false]
  | succ n ih =>
    intro K hdisj
    have hdisj' : ((K / 2) &&& 2 ^ n) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro b
      have h1 := congrArg (fun x => x.testBit (b + 1)) hdisj
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_two_pow] at h1
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
      simpa using h1
    have hih := ih (K / 2) hdisj'
    apply Nat.eq_of_testBit_eq
    intro b
    cases b with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero]
      have h2 : 2 ^ (n + 1) % 2 = 0 := by
        rw [Nat.pow_succ]; omega
      have h2t : (2 ^ (n + 1)).testBit 0 = false := by
        rw [Nat.testBit_zero]; simp [h2]
      rw [h2t, Bool.or_false]
      have : (K + 2 ^ (n + 1)) % 2 = K % 2 := by omega
      rw [this]
    | succ b =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (K + 2 ^ (n + 1)) / 2 = K / 2 + 2 ^ n := by
        rw [Nat.pow_succ]; omega
      have h2t : (2 ^ (n + 1)).testBit (b + 1) = (2 ^ n).testBit b := by
        rw [Nat.testBit_two_pow, Nat.testBit_two_pow]; simp
      rw [hdiv, hih, Nat.testBit_or, h2t]

private theorem add_eq_or_bit8 :
    ∀ (K : Fin 256) (i : Fin 8), (K.val &&& pow28 i.val) = 0 →
      K.val + pow28 i.val = (K.val ||| pow28 i.val) := by
  intro K i hdisj
  rw [pow28_eq_two_pow i] at hdisj ⊢
  exact nat_add_two_pow_eq_or i.val K.val hdisj

theorem maskToFinset8_add_bit {K : Nat} {i : Fin 8} (hK : K < 256)
    (hdisj : (K &&& pow28 i.val) = 0) :
    K + pow28 i.val < 256 ∧
    maskToFinset8 (K + pow28 i.val) = insert i (maskToFinset8 K) ∧
    i ∉ maskToFinset8 K := by
  have hbit_eq : K.testBit i.val = false := by
    have h1 := congrArg (fun x => x.testBit i.val) hdisj
    rw [Nat.testBit_and, Nat.zero_testBit, pow28_eq_two_pow i, Nat.testBit_two_pow_self] at h1
    simpa using h1
  have hadd_eq : K + pow28 i.val = K ||| pow28 i.val := add_eq_or_bit8 ⟨K, hK⟩ i hdisj
  have hlt : K + pow28 i.val < 256 := by
    rw [hadd_eq, pow28_eq_two_pow i]
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h256]
    exact Nat.or_lt_two_pow (by omega) (Nat.pow_lt_pow_right (by decide) i.isLt)
  have hmem_iff : ∀ (m : Nat) (k : Fin 8), k ∈ maskToFinset8 m ↔ m.testBit k.val = true := by
    intro m k
    simp only [maskToFinset8, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq,
      pow28_eq_two_pow k, Nat.testBit_eq_decide_div_mod_eq]
    simp
  have hnotmem : i ∉ maskToFinset8 K := by
    rw [hmem_iff K i, hbit_eq]; simp
  refine ⟨hlt, ?_, hnotmem⟩
  ext k
  rw [Finset.mem_insert, hmem_iff, hmem_iff, hadd_eq, Nat.testBit_or, pow28_eq_two_pow i,
      Nat.testBit_two_pow]
  by_cases hki : k = i
  · subst hki; simp
  · have hne : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
    simp [hki, hne]

/-- Evaluate a `BVec 8` linear functional on any set function `g : Finset (Fin 8) → ℝ`
(ignoring mask `0`, since polymatroids satisfy `g(∅) = 0`). -/
def evalBVec8 (t : BVec 8) (g : Finset (Fin 8) → ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 256, (BVec.get t m : ℝ) * g (maskToFinset8 m)

theorem evalBVec8_zero (g : Finset (Fin 8) → ℝ) : evalBVec8 (BVec.zero 8) g = 0 := by
  unfold evalBVec8
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [BVec.get_zero]; simp

theorem evalBVec8_addAt (t : BVec 8) (idx : Nat) (h1 : 1 ≤ idx) (h2 : idx < 256) (δ : Int)
    (g : Finset (Fin 8) → ℝ) :
    evalBVec8 (BVec.addAt t idx δ) g = evalBVec8 t g + (δ : ℝ) * g (maskToFinset8 idx) := by
  unfold evalBVec8
  have hmem : idx ∈ Finset.Ico 1 256 := Finset.mem_Ico.mpr ⟨h1, h2⟩
  have hterm : ∀ m ∈ Finset.Ico 1 256,
      (BVec.get (BVec.addAt t idx δ) m : ℝ) * g (maskToFinset8 m) =
        (BVec.get t m : ℝ) * g (maskToFinset8 m) +
          if m = idx then (δ : ℝ) * g (maskToFinset8 m) else 0 := by
    intro m hm
    have hmlt : m < 256 := (Finset.mem_Ico.mp hm).2
    rw [BVec.get_addAt t idx m δ h2 hmlt]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' _ idx]
  simp only [hmem, ↓reduceIte]

theorem bvecCheckSingle_sound {k : Nat} (target : Nat) (expected : Int)
    (base bit : Nat) (t : BVec k)
    (h : bvecCheckSingle target expected base bit t = true) :
    ∀ idx : Nat, idx < 2 ^ k →
      base + idx * bit ≠ 0 →
      BVec.get t idx = if base + idx * bit = target then expected else 0 := by
  induction k generalizing base bit with
  | zero =>
    cases t with
    | leaf v =>
      intro idx hidx hm0
      have hi0 : idx = 0 := by omega
      subst hi0
      simp only [Nat.zero_mul, add_zero] at hm0 ⊢
      have hb0 : Nat.beq base 0 = false := beq_false_of_ne hm0
      unfold bvecCheckSingle at h
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmt : base = target
      · have htb : Nat.beq base target = true := Nat.beq_eq.mpr hmt
        simp only [hmt, ↓reduceIte]
        simp only [htb, ↓reduceIte] at h
        exact zEqB_sound h
      · have htb : Nat.beq base target = false := beq_false_of_ne hmt
        simp only [hmt, ↓reduceIte]
        simp only [htb, Bool.false_eq_true, ↓reduceIte] at h
        exact zEqB_sound h
  | succ k ih =>
    cases t with
    | node l r =>
      simp only [bvecCheckSingle, Bool.and_eq_true] at h
      intro idx hidx hm0
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      have hdiv_lt : idx / 2 < 2 ^ k := by omega
      simp only [BVec.get]
      by_cases hp : idx % 2 = 0
      · have hpb : (idx % 2 == 0) = true := beq_iff_eq.mpr hp
        simp only [hpb, ↓reduceIte]
        have hEq : base + (idx / 2) * (bit * 2) = base + idx * bit := by
          have : (idx / 2) * 2 = idx := by omega
          calc base + (idx / 2) * (bit * 2) = base + ((idx / 2) * 2) * bit := by ring
            _ = base + idx * bit := by rw [this]
        have hm0' : base + (idx / 2) * (bit * 2) ≠ 0 := hEq.symm ▸ hm0
        have hres := ih base (bit * 2) l h.1 (idx / 2) hdiv_lt hm0'
        rwa [hEq] at hres
      · have hpb : (idx % 2 == 0) = false := beq_false_of_ne hp
        simp only [hpb, Bool.false_eq_true, ↓reduceIte]
        have hEq : (base + bit) + (idx / 2) * (bit * 2) = base + idx * bit := by
          have : (idx / 2) * 2 + 1 = idx := by omega
          calc (base + bit) + (idx / 2) * (bit * 2) = base + ((idx / 2) * 2 + 1) * bit := by ring
            _ = base + idx * bit := by rw [this]
        have hm0' : (base + bit) + (idx / 2) * (bit * 2) ≠ 0 := hEq.symm ▸ hm0
        have hres := ih (base + bit) (bit * 2) r h.2 (idx / 2) hdiv_lt hm0'
        rwa [hEq] at hres

/-- Ideal QSS hypotheses on a `Polymatroid 8` in `s39` bit order (`A..Z = 0..6`, `R = 7`). -/
structure IdealQSSHypS39 (isF : Bool) (g : Polymatroid 8) : Prop where
  norm_single : ∀ i : Fin 8, g.val {i} = 1
  access_auth : ∀ T : Nat, 0 < T → T < 128 → isAuthCase isF T = true →
    g.val (maskToFinset8 (T + 128)) - g.val (maskToFinset8 T) = 0
  access_unauth : ∀ T : Nat, 0 < T → T < 128 → isAuthCase isF T = false →
    g.val (maskToFinset8 (T + 128)) - g.val (maskToFinset8 T) = 1

private theorem accMonos_sound (g : Polymatroid 8) :
    ∀ (l : List (Nat × Nat)) (acc acc' : BVec 8),
      accMonos acc l = some acc' →
      evalBVec8 acc g.val ≤ evalBVec8 acc' g.val := by
  intro l
  induction l with
  | nil => intro acc acc' h; simp [accMonos] at h; rw [h]
  | cons hd tl ih =>
    rcases hd with ⟨i, y⟩
    intro acc acc' h
    simp only [accMonos] at h
    split_ifs at h with hiB
    · have hi : i < 8 := natLtB_eq.mp hiB
      simp only [bvecAddAtZ_eq] at h
      have hih := ih _ _ h
      change evalBVec8 (BVec.addAt (BVec.addAt acc 255 (Int.ofNat y)) (255 - pow28 i) (-Int.ofNat y)) g.val ≤
          evalBVec8 acc' g.val at hih
      have h1 : evalBVec8 (BVec.addAt (BVec.addAt acc 255 (Int.ofNat y)) (255 - pow28 i) (-Int.ofNat y)) g.val =
          evalBVec8 acc g.val + (y : ℝ) * (g.val (maskToFinset8 255) - g.val (maskToFinset8 (255 - pow28 i))) := by
        have hlt : 1 ≤ 255 - pow28 i ∧ 255 - pow28 i < 256 := by
          have : ∀ k : Fin 8, 1 ≤ 255 - pow28 k.val ∧ 255 - pow28 k.val < 256 := by decide
          exact this ⟨i, hi⟩
        rw [evalBVec8_addAt _ (255 - pow28 i) hlt.1 hlt.2, evalBVec8_addAt _ 255 (by decide) (by decide)]
        simp only [Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
        ring
      have hmono : 0 ≤ g.val (maskToFinset8 255) - g.val (maskToFinset8 (255 - pow28 i)) := by
        have hsub : maskToFinset8 (255 - pow28 i) ⊆ maskToFinset8 255 := by
          have hs : ∀ k : Fin 8, maskToFinset8 (255 - pow28 k.val) ⊆ maskToFinset8 255 := by decide
          exact hs ⟨i, hi⟩
        linarith [g.mono hsub]
      have hy : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
      have hstep : 0 ≤ (y : ℝ) * (g.val (maskToFinset8 255) - g.val (maskToFinset8 (255 - pow28 i))) :=
        mul_nonneg hy hmono
      linarith

private theorem accSubs_sound (g : Polymatroid 8) :
    ∀ (l : List (Nat × Nat × Nat × Nat)) (acc acc' : BVec 8),
      accSubs acc l = some acc' →
      evalBVec8 acc g.val ≤ evalBVec8 acc' g.val := by
  intro l
  induction l with
  | nil => intro acc acc' h; simp [accSubs] at h; rw [h]
  | cons hd tl ih =>
    rcases hd with ⟨i, j, K, y⟩
    intro acc acc' h
    simp only [accSubs] at h
    by_cases hcond : ((natLtB i j && natLtB j 8 && natLtB K 256 && Nat.beq (Nat.land K (Nat.lor (pow28 i) (pow28 j))) 0) = true)
    · simp only [hcond, ↓reduceIte, bvecAddAtZ_eq] at h
      have hih := ih _ _ h
      have hcond' : ((i < j ∧ j < 8) ∧ K < 256) ∧ (K &&& (pow28 i ||| pow28 j)) = 0 := by
        simpa [Bool.and_eq_true, natLtB_eq, Nat.beq_eq] using hcond
      rcases hcond' with ⟨⟨⟨hij, hj8⟩, hK256⟩, hdisj⟩
      have hi8 : i < 8 := lt_trans hij hj8
      let fi : Fin 8 := ⟨i, hi8⟩
      let fj : Fin 8 := ⟨j, hj8⟩
      have hdisj_i : (K &&& pow28 fi.val) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro b
        have h0 := congrArg (fun x => x.testBit b) hdisj
        rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h0
        rw [Nat.testBit_and, Nat.zero_testBit]
        dsimp only [fi] at *
        cases hKb : K.testBit b <;> cases hbi : (pow28 i).testBit b <;> simp_all
      have hdisj_j : (K &&& pow28 fj.val) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro b
        have h0 := congrArg (fun x => x.testBit b) hdisj
        rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h0
        rw [Nat.testBit_and, Nat.zero_testBit]
        dsimp only [fj] at *
        cases hKb : K.testBit b <;> cases hbj : (pow28 j).testBit b <;> simp_all
      have hdisj_ij : ((K + pow28 fi.val) &&& pow28 fj.val) = 0 := by
        rw [add_eq_or_bit8 ⟨K, hK256⟩ fi hdisj_i]
        apply Nat.eq_of_testBit_eq
        intro b
        rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, pow28_eq_two_pow fi,
            pow28_eq_two_pow fj, Nat.testBit_two_pow, Nat.testBit_two_pow]
        have hKj := congrArg (fun x => x.testBit b) hdisj_j
        rw [Nat.testBit_and, Nat.zero_testBit, pow28_eq_two_pow fj, Nat.testBit_two_pow] at hKj
        dsimp only [fi, fj] at hKj ⊢
        by_cases hbj : j = b
        · subst hbj
          have hne : i ≠ j := ne_of_lt hij
          simp only [hne, decide_false, Bool.or_false, decide_true, Bool.and_true] at hKj ⊢
          exact hKj
        · simp [hbj]
      have hbi_pos : 1 ≤ pow28 fi.val := by
        have hp : ∀ k : Fin 8, 1 ≤ pow28 k.val := by decide
        exact hp fi
      have hbj_pos : 1 ≤ pow28 fj.val := by
        have hp : ∀ k : Fin 8, 1 ≤ pow28 k.val := by decide
        exact hp fj
      have hKi := maskToFinset8_add_bit hK256 hdisj_i
      have hKj := maskToFinset8_add_bit hK256 hdisj_j
      have hKij := maskToFinset8_add_bit hKi.1 hdisj_ij
      have hunion : maskToFinset8 (K + pow28 i) ∪ maskToFinset8 (K + pow28 j) =
          maskToFinset8 (K + pow28 i + pow28 j) := by
        change maskToFinset8 (K + pow28 fi.val) ∪ maskToFinset8 (K + pow28 fj.val) =
          maskToFinset8 (K + pow28 fi.val + pow28 fj.val)
        rw [hKi.2.1, hKj.2.1, hKij.2.1, hKi.2.1]
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hinter : maskToFinset8 (K + pow28 i) ∩ maskToFinset8 (K + pow28 j) =
          maskToFinset8 K := by
        change maskToFinset8 (K + pow28 fi.val) ∩ maskToFinset8 (K + pow28 fj.val) =
          maskToFinset8 K
        rw [hKi.2.1, hKj.2.1]
        have hne : fi ≠ fj := fun h => (ne_of_lt hij) (congrArg Fin.val h)
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hx1 | hx, hx2 | hx'⟩
          · exact absurd (hx1.symm.trans hx2) hne
          · exact hx'
          · exact hx
          · exact hx
        · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
      have hsubmod : 0 ≤ g.val (maskToFinset8 (K + pow28 i)) + g.val (maskToFinset8 (K + pow28 j)) -
          g.val (maskToFinset8 (K + pow28 i + pow28 j)) - g.val (maskToFinset8 K) := by
        have hs := g.submod (maskToFinset8 (K + pow28 i)) (maskToFinset8 (K + pow28 j))
        rw [hunion, hinter] at hs
        linarith
      have h1i : 1 ≤ K + pow28 i := by change 1 ≤ K + pow28 fi.val; omega
      have h1j : 1 ≤ K + pow28 j := by change 1 ≤ K + pow28 fj.val; omega
      have h1ij : 1 ≤ K + pow28 i + pow28 j := by change 1 ≤ K + pow28 fi.val + pow28 fj.val; omega
      have heval_step :
          evalBVec8 (if Nat.beq K 0 = true then
            BVec.addAt (BVec.addAt (BVec.addAt acc (K + pow28 i) (Int.ofNat y)) (K + pow28 j) (Int.ofNat y))
              (K + pow28 i + pow28 j) (-Int.ofNat y)
          else
            BVec.addAt (BVec.addAt (BVec.addAt (BVec.addAt acc (K + pow28 i) (Int.ofNat y)) (K + pow28 j) (Int.ofNat y))
              (K + pow28 i + pow28 j) (-Int.ofNat y)) K (-Int.ofNat y)) g.val =
          evalBVec8 acc g.val + (y : ℝ) * (g.val (maskToFinset8 (K + pow28 i)) + g.val (maskToFinset8 (K + pow28 j)) -
            g.val (maskToFinset8 (K + pow28 i + pow28 j)) - g.val (maskToFinset8 K)) := by
        by_cases hK0 : K = 0
        · subst hK0
          have hm0 : maskToFinset8 0 = ∅ := by decide
          simp only [Nat.beq_eq, ↓reduceIte, hm0, g.empty_zero]
          rw [evalBVec8_addAt _ (0 + pow28 i + pow28 j) h1ij hKij.1,
              evalBVec8_addAt _ (0 + pow28 j) h1j hKj.1,
              evalBVec8_addAt _ (0 + pow28 i) h1i hKi.1]
          simp only [Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
          ring
        · have hKb : Nat.beq K 0 = false := beq_false_of_ne hK0
          have hK1 : 1 ≤ K := by omega
          simp only [hKb, Bool.false_eq_true, ↓reduceIte]
          rw [evalBVec8_addAt _ K hK1 hK256,
              evalBVec8_addAt _ (K + pow28 i + pow28 j) h1ij hKij.1,
              evalBVec8_addAt _ (K + pow28 j) h1j hKj.1,
              evalBVec8_addAt _ (K + pow28 i) h1i hKi.1]
          simp only [Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
          ring
      have hy : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
      have hnn : 0 ≤ (y : ℝ) * (g.val (maskToFinset8 (K + pow28 i)) + g.val (maskToFinset8 (K + pow28 j)) -
          g.val (maskToFinset8 (K + pow28 i + pow28 j)) - g.val (maskToFinset8 K)) :=
        mul_nonneg hy hsubmod
      have hih' : evalBVec8 (if Nat.beq K 0 = true then
            BVec.addAt (BVec.addAt (BVec.addAt acc (K + pow28 i) (Int.ofNat y)) (K + pow28 j) (Int.ofNat y))
              (K + pow28 i + pow28 j) (-Int.ofNat y)
          else
            BVec.addAt (BVec.addAt (BVec.addAt (BVec.addAt acc (K + pow28 i) (Int.ofNat y)) (K + pow28 j) (Int.ofNat y))
              (K + pow28 i + pow28 j) (-Int.ofNat y)) K (-Int.ofNat y)) g.val ≤ evalBVec8 acc' g.val := by
        split_ifs at hih ⊢ <;> exact hih
      linarith
    · simp only [hcond] at h; cases h

private theorem accNorms_sound {isF : Bool} {g : Polymatroid 8} (hg : IdealQSSHypS39 isF g) :
    ∀ (l : List (Nat × Int)) (acc acc' : BVec 8) (rhs rhs' : Int),
      accNorms acc rhs l = some (acc', rhs') →
      evalBVec8 acc' g.val - (rhs' : ℝ) = evalBVec8 acc g.val - (rhs : ℝ) := by
  intro l
  induction l with
  | nil =>
    intro acc acc' rhs rhs' h
    simp only [accNorms, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
  | cons hd tl ih =>
    rcases hd with ⟨i, z⟩
    intro acc acc' rhs rhs' h
    simp only [accNorms] at h
    split_ifs at h with hiB
    have hi : i < 8 := natLtB_eq.mp hiB
    simp only [bvecAddAtZ_eq] at h
    have hih := ih _ _ _ _ h
    change evalBVec8 acc' g.val - (rhs' : ℝ) =
        evalBVec8 (BVec.addAt acc (pow28 i) z) g.val - ((rhs + z : Int) : ℝ) at hih
    have hbd : 1 ≤ pow28 i ∧ pow28 i < 256 ∧ maskToFinset8 (pow28 i) = {⟨i, hi⟩} := by
      have hc : ∀ k : Fin 8, 1 ≤ pow28 k.val ∧ pow28 k.val < 256 ∧ maskToFinset8 (pow28 k.val) = {k} := by decide
      exact hc ⟨i, hi⟩
    rw [hih, evalBVec8_addAt _ (pow28 i) hbd.1 hbd.2.1, hbd.2.2, hg.norm_single ⟨i, hi⟩]
    push_cast; ring

private theorem accAuths_sound {isF : Bool} {g : Polymatroid 8} (hg : IdealQSSHypS39 isF g) :
    ∀ (l : List (Nat × Int)) (acc acc' : BVec 8),
      accAuths isF acc l = some acc' →
      evalBVec8 acc' g.val = evalBVec8 acc g.val := by
  intro l
  induction l with
  | nil => intro acc acc' h; simp [accAuths] at h; rw [h]
  | cons hd tl ih =>
    rcases hd with ⟨T, z⟩
    intro acc acc' h
    simp only [accAuths] at h
    split_ifs at h with hc
    simp only [bvecAddAtZ_eq] at h
    have hih := ih _ _ h
    change evalBVec8 acc' g.val =
        evalBVec8 (BVec.addAt (BVec.addAt acc (T + 128) z) T (-z)) g.val at hih
    have hc' : (0 < T ∧ T < 128) ∧ isAuthCase isF T = true := by
      simpa [Bool.and_eq_true, natLtB_eq] using hc
    rw [hih, evalBVec8_addAt _ T (by omega) (by omega),
        evalBVec8_addAt _ (T + 128) (by omega) (by omega)]
    have heq := hg.access_auth T hc'.1.1 hc'.1.2 hc'.2
    have hstep : (z : ℝ) * g.val (maskToFinset8 (T + 128)) + ((-z : Int) : ℝ) * g.val (maskToFinset8 T) = 0 := by
      push_cast; linear_combination (z : ℝ) * heq
    linarith

private theorem accUnauths_sound {isF : Bool} {g : Polymatroid 8} (hg : IdealQSSHypS39 isF g) :
    ∀ (l : List (Nat × Int)) (acc acc' : BVec 8) (rhs rhs' : Int),
      accUnauths isF acc rhs l = some (acc', rhs') →
      evalBVec8 acc' g.val - (rhs' : ℝ) = evalBVec8 acc g.val - (rhs : ℝ) := by
  intro l
  induction l with
  | nil =>
    intro acc acc' rhs rhs' h
    simp only [accUnauths, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
  | cons hd tl ih =>
    rcases hd with ⟨T, z⟩
    intro acc acc' rhs rhs' h
    simp only [accUnauths] at h
    split_ifs at h with hc
    simp only [bvecAddAtZ_eq] at h
    have hih := ih _ _ _ _ h
    change evalBVec8 acc' g.val - (rhs' : ℝ) =
        evalBVec8 (BVec.addAt (BVec.addAt acc (T + 128) z) T (-z)) g.val - ((rhs + z : Int) : ℝ) at hih
    have hc' : (0 < T ∧ T < 128) ∧ isAuthCase isF T = false := by
      simpa [Bool.and_eq_true, natLtB_eq, Bool.not_eq_true'] using hc
    rw [hih, evalBVec8_addAt _ T (by omega) (by omega),
        evalBVec8_addAt _ (T + 128) (by omega) (by omega)]
    have heq := hg.access_unauth T hc'.1.1 hc'.1.2 hc'.2
    have hstep : (z : ℝ) * g.val (maskToFinset8 (T + 128)) + ((-z : Int) : ℝ) * g.val (maskToFinset8 T) = (z : ℝ) := by
      push_cast; linear_combination (z : ℝ) * heq
    have hcast : ((rhs + z : Int) : ℝ) = (rhs : ℝ) + (z : ℝ) := by push_cast; rfl
    linarith

/-- Main single-certificate soundness theorem for `checkForcingCert`. -/
theorem checkForcingCert_sound {isF : Bool} {g : Polymatroid 8} (hg : IdealQSSHypS39 isF g)
    (c : ForcingCert) (hok : checkForcingCert isF c = true) :
    if c.isLower then (matroidRankS39 isF c.mask : ℝ) ≤ g.val (maskToFinset8 c.mask)
    else g.val (maskToFinset8 c.mask) ≤ (matroidRankS39 isF c.mask : ℝ) := by
  unfold checkForcingCert at hok
  by_cases hbad : (Nat.beq c.denom 0 || Nat.beq c.mask 0 || Nat.ble 256 c.mask) = true
  · simp only [hbad, ↓reduceIte] at hok; simp at hok
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
    have hd_pos : 0 < c.denom := by
      have : ¬ (Nat.beq c.denom 0 = true) := fun h => hbad (by simp [h])
      rw [Nat.beq_eq] at this; omega
    have hm_pos : 1 ≤ c.mask := by
      have : ¬ (Nat.beq c.mask 0 = true) := fun h => hbad (by simp [h])
      rw [Nat.beq_eq] at this; omega
    have hm_lt : c.mask < 256 := by
      have : ¬ (Nat.ble 256 c.mask = true) := fun h => hbad (by simp [h])
      rw [Nat.ble_eq] at this; omega
    cases h1 : accMonos (BVec.zero 8) c.monos with
    | none => simp only [h1] at hok; simp at hok
    | some a1 =>
      simp only [h1] at hok
      cases h2 : accSubs a1 c.subs with
      | none => simp only [h2] at hok; simp at hok
      | some a2 =>
        simp only [h2] at hok
        cases h3 : accNorms a2 (Int.ofNat 0) c.norms with
        | none => simp only [h3] at hok; simp at hok
        | some p3 =>
          rcases p3 with ⟨a3, r3⟩
          simp only [h3] at hok
          cases h4 : accAuths isF a3 c.auths with
          | none => simp only [h4] at hok; simp at hok
          | some a4 =>
            simp only [h4] at hok
            cases h5 : accUnauths isF a4 r3 c.unauths with
            | none => simp only [h5] at hok; simp at hok
            | some p5 =>
              rcases p5 with ⟨a5, r5⟩
              simp only [h5] at hok
              rw [Bool.and_eq_true] at hok
              have hmono := accMonos_sound g c.monos (BVec.zero 8) a1 h1
              have hsub := accSubs_sound g c.subs a1 a2 h2
              have hnorm := accNorms_sound hg c.norms a2 a3 0 r3 h3
              have hauth := accAuths_sound hg c.auths a3 a4 h4
              have hunauth := accUnauths_sound hg c.unauths a4 a5 r3 r5 h5
              have h0 : evalBVec8 (BVec.zero 8) g.val = 0 := evalBVec8_zero g.val
              have hineq : (r5 : ℝ) ≤ evalBVec8 a5 g.val := by
                push_cast at hnorm
                linarith
              set expCoeff : Int := if c.isLower then Int.ofNat c.denom else -(Int.ofNat c.denom)
              have hr5 : r5 = expCoeff * Int.ofNat (matroidRankS39 isF c.mask) := zEqB_sound hok.2
              have hbvec := bvecCheckSingle_sound c.mask expCoeff 0 1 a5 hok.1
              have heval5 : evalBVec8 a5 g.val = (expCoeff : ℝ) * g.val (maskToFinset8 c.mask) := by
                unfold evalBVec8
                have hterm : ∀ m ∈ Finset.Ico 1 256,
                    (BVec.get a5 m : ℝ) * g.val (maskToFinset8 m) =
                      if m = c.mask then (expCoeff : ℝ) * g.val (maskToFinset8 m) else 0 := by
                  intro m hm
                  have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
                  have hm2 : m < 256 := (Finset.mem_Ico.mp hm).2
                  have hleaf := hbvec m hm2 (by omega)
                  simp only [zero_add, mul_one] at hleaf
                  rw [hleaf]
                  split_ifs <;> simp
                rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ c.mask]
                have hmem : c.mask ∈ Finset.Ico 1 256 := Finset.mem_Ico.mpr ⟨hm_pos, hm_lt⟩
                simp only [hmem, ↓reduceIte]
              rw [heval5, hr5] at hineq
              have hdR : (0 : ℝ) < (c.denom : ℝ) := Nat.cast_pos.mpr hd_pos
              cases hlow : c.isLower
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hexp : (expCoeff : ℝ) = -(c.denom : ℝ) := by
                  simp [expCoeff, hlow, Int.ofNat_eq_natCast]
                have hneg : -((c.denom : ℝ) * (matroidRankS39 isF c.mask : ℝ)) ≤
                    -((c.denom : ℝ) * g.val (maskToFinset8 c.mask)) := by
                  rw [Int.cast_mul, hexp, Int.ofNat_eq_natCast, Int.cast_natCast] at hineq
                  linarith
                nlinarith
              · simp only [↓reduceIte]
                have hexp : (expCoeff : ℝ) = (c.denom : ℝ) := by
                  simp [expCoeff, hlow, Int.ofNat_eq_natCast]
                have hpos : (c.denom : ℝ) * (matroidRankS39 isF c.mask : ℝ) ≤
                    (c.denom : ℝ) * g.val (maskToFinset8 c.mask) := by
                  rw [Int.cast_mul, hexp, Int.ofNat_eq_natCast, Int.cast_natCast] at hineq
                  linarith
                nlinarith

/-- Soundness of `checkForcingConsec`: proves `g(maskToFinset8 m) = matroidRankS39 isF m` for
every `m ∈ [start, start + cnt - 1]` in linear time with zero quadratic scanning. -/
theorem checkForcingConsec_sound {isF : Bool} {g : Polymatroid 8} (hg : IdealQSSHypS39 isF g) :
    ∀ (start cnt : Nat) (certs : List ForcingCert),
      checkForcingConsec isF start cnt certs = true →
      ∀ m : Nat, start ≤ m → m < start + cnt →
        g.val (maskToFinset8 m) = (matroidRankS39 isF m : ℝ) := by
  intro start cnt
  induction cnt generalizing start with
  | zero => intro _ _ m h1 h2; omega
  | succ cnt ih =>
    intro certs hok m hlo hhi
    cases certs with
    | nil => simp [checkForcingConsec] at hok
    | cons cLo rest1 =>
      cases rest1 with
      | nil => simp [checkForcingConsec] at hok
      | cons cHi rest =>
        simp only [checkForcingConsec, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok
        rcases hok with ⟨⟨⟨⟨⟨⟨hmLo, hLo⟩, hmHi⟩, hHi⟩, hokLo⟩, hokHi⟩, hrest⟩
        by_cases hms : m = start
        · subst hms
          have h1 := checkForcingCert_sound hg cLo hokLo
          have h2 := checkForcingCert_sound hg cHi hokHi
          rw [hmLo, hLo] at h1
          rw [hmHi, hHi] at h2
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          linarith
        · exact ih (start + 1) rest hrest m (by omega) (by omega)

end M1Lean
