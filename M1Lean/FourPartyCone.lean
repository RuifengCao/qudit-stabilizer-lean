module

public import M1Lean.FourPartyDD03
public import M1Lean.DictionaryCSS
public import M1Lean.AbelianJI
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Collapse of the Four-Party Stabilizer Entropy Cone `Stab_4(Z_d) = C_4` (M1 Proposition 6)

Proves M1 Proposition 6 (`prop6_four_party_collapse`) for every local dimension `d ≥ 2`:
1. **Outer bound (`Stab_4(Z_d) ⊆ C_4`)**: every 5-system pure `Z_d`-stabilizer state lifts via
   `lemma1_4_stab_lift` to a subgroup arrangement, which satisfies all 40 Shannon CMI facets and
   all 30 conditional Ingleton facets (`subgroup_cond_ingleton`) of `C_4`.
2. **Polyhedral Double Description (`C_4 ⊆ conicHull(46 rays)`)**: chains the verified initial
   15x15 base (`c4Init_ok`) through all 55 pure-kernel DD steps (`FourPartyDD01..03`) and the
   final ray bijection (`c4FinalMap_ok`).
3. **Dimension-independent inner realization (`46 rays ⊆ Stab_4(Z_d)`)**: constructs 46 explicit
   5-party `Z_d`-graph states (`graphStabState5`) whose 690 cut entropies are certified for all
   `d ≥ 2` by two-sided unimodular integer Smith transforms (`c4GraphWits46_ok`).
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

/-! ## 1. Pure-Kernel List and Matrix Soundness Helpers -/

section ListMatrixHelpers

private theorem listGetD_append_left {α : Type} (d : α) (l1 l2 : List α) {k : Nat}
    (hk : k < l1.length) :
    listGetD d (l1 ++ l2) k = listGetD d l1 k := by
  induction l1 generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (by simpa using hk)

private theorem listGetD_append_right {α : Type} (d : α) (l1 l2 : List α) {k : Nat}
    (hk : l1.length ≤ k) :
    listGetD d (l1 ++ l2) k = listGetD d l2 (k - l1.length) := by
  induction l1 generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hk' : xs.length ≤ k := by simpa using hk
      simpa [listGetD, Nat.succ_sub_succ] using ih hk'

private theorem listGetD_map {α β : Type} (da : α) (db : β) (f : α → β) (l : List α)
    {k : Nat} (hk : k < l.length) :
    listGetD db (l.map f) k = f (listGetD da l k) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (by simpa using hk)

private theorem listGetD_eq_get {α : Type} (d : α) (l : List α) (i : Fin l.length) :
    listGetD d l i.val = l[i] := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ k => exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem listGetD_mem {α : Type} (d : α) (l : List α) {k : Nat} (hk : k < l.length) :
    listGetD d l k ∈ l := by
  rw [listGetD_eq_get d l ⟨k, hk⟩]
  exact List.getElem_mem hk

private theorem listGetD_replicate {α : Type} (d a : α) (n : Nat) {k : Nat} (hk : k < n) :
    listGetD d (List.replicate n a) k = a := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (by omega)

private theorem natRangeAux_length (start n : Nat) : (natRangeAux start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [natRangeAux, ih]

private theorem natRangeAux_getD (start n k : Nat) (hk : k < n) :
    listGetD 0 (natRangeAux start n) k = start + k := by
  induction n generalizing start k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [natRangeAux, listGetD]
    | succ k =>
      simp only [natRangeAux, listGetD]
      rw [ih (Nat.add start 1) k (by omega)]
      change start + 1 + k = start + (k + 1)
      omega

private theorem list_all_iff_getD {α : Type} (d : α) (p : α → Bool) (l : List α) :
    l.all p = true ↔ ∀ i : Nat, i < l.length → p (listGetD d l i) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    exact h _ (listGetD_mem d l hi)
  · intro h x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have h1 := h i hi
    rwa [listGetD_eq_get d l ⟨i, hi⟩] at h1

private theorem natRange_all_iff (p : Nat → Bool) (n : Nat) :
    (natRangeAux 0 n).all p = true ↔ ∀ i : Nat, i < n → p i = true := by
  rw [list_all_iff_getD 0 p (natRangeAux 0 n), natRangeAux_length]
  constructor
  · intro h i hi
    have h1 := h i hi
    rwa [natRangeAux_getD 0 n i hi, Nat.zero_add] at h1
  · intro h i hi
    rw [natRangeAux_getD 0 n i hi, Nat.zero_add]
    exact h i hi

private theorem listAddAtZ_length (l : List Int) (k : Nat) (δ : Int) :
    (listAddAtZ l k δ).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [listAddAtZ, ih]

private theorem listAddAtZ_getD (l : List Int) (k : Nat) (δ : Int) (r : Nat) (hr : r < l.length) :
    listGetD (Int.ofNat 0) (listAddAtZ l k δ) r =
      if r = k then listGetD (Int.ofNat 0) l r + δ else listGetD (Int.ofNat 0) l r := by
  induction l generalizing k r with
  | nil => simp at hr
  | cons x xs ih =>
    cases k with
    | zero =>
      cases r with
      | zero => rfl
      | succ r => rfl
    | succ k =>
      cases r with
      | zero => rfl
      | succ r =>
        simp only [listAddAtZ, listGetD, Nat.succ.injEq]
        exact ih k r (by simpa using hr)

private theorem vecEqZ_sound : ∀ {u v : List Int}, vecEqZ u v = true →
    u.length = v.length ∧ ∀ r : Nat, listGetD (Int.ofNat 0) u r = listGetD (Int.ofNat 0) v r
  | [], [], _ => ⟨rfl, fun _ => rfl⟩
  | _ :: _, [], h => by simp [vecEqZ] at h
  | [], _ :: _, h => by simp [vecEqZ] at h
  | x :: xs, y :: ys, h => by
    simp only [vecEqZ, Bool.and_eq_true] at h
    have hxy : x = y := zEqB_sound h.1
    have htail := vecEqZ_sound h.2
    refine ⟨by simp [htail.1], fun r => ?_⟩
    cases r with
    | zero => exact hxy
    | succ r => exact htail.2 r

private theorem vecEqScaleZ_sound {sc : Nat} : ∀ {u v : List Int}, vecEqScaleZ sc u v = true →
    u.length = v.length ∧ ∀ r : Nat, listGetD (Int.ofNat 0) u r = Int.ofNat sc * listGetD (Int.ofNat 0) v r
  | [], [], _ => ⟨rfl, fun _ => by simp [listGetD]⟩
  | _ :: _, [], h => by simp [vecEqScaleZ] at h
  | [], _ :: _, h => by simp [vecEqScaleZ] at h
  | x :: xs, y :: ys, h => by
    simp only [vecEqScaleZ, Bool.and_eq_true] at h
    have hxy : x = Int.ofNat sc * y := zEqB_sound h.1
    have htail := vecEqScaleZ_sound h.2
    refine ⟨by simp [htail.1], fun r => ?_⟩
    cases r with
    | zero => exact hxy
    | succ r => exact htail.2 r

private theorem dotIntAux_eq_add_sum :
    ∀ (n : Nat) (acc : Int) (u v : List Int), u.length = n → v.length = n →
      dotIntAux acc u v = acc + ∑ i : Fin n, listGetD (Int.ofNat 0) u i.val * listGetD (Int.ofNat 0) v i.val
  | 0, acc, [], [], _, _ => by simp [dotIntAux]
  | n + 1, acc, x :: xs, y :: ys, hu, hv => by
    have hu' : xs.length = n := by simpa using hu
    have hv' : ys.length = n := by simpa using hv
    rw [dotIntAux, dotIntAux_eq_add_sum n _ xs ys hu' hv', Fin.sum_univ_succ]
    change acc + x * y + ∑ i : Fin n, listGetD (Int.ofNat 0) xs i.val * listGetD (Int.ofNat 0) ys i.val = _
    simp only [listGetD, Fin.val_zero, Fin.val_succ]
    omega
  | 0, _, _ :: _, _, hu, _ => by simp at hu
  | 0, _, _, _ :: _, _, hv => by simp at hv
  | _ + 1, _, [], _, hu, _ => by simp at hu
  | _ + 1, _, _, [], _, hv => by simp at hv

private theorem dotInt_eq_sum {n : Nat} {u v : List Int} (hu : u.length = n) (hv : v.length = n) :
    dotInt u v = ∑ i : Fin n, listGetD (Int.ofNat 0) u i.val * listGetD (Int.ofNat 0) v i.val := by
  unfold dotInt
  rw [dotIntAux_eq_add_sum n (Int.ofNat 0) u v hu hv]
  change (0 : Int) + _ = _
  rw [zero_add]

private theorem vecAddZ_length : ∀ {u v : List Int}, u.length = v.length → (vecAddZ u v).length = u.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by simp [vecAddZ, vecAddZ_length (Nat.succ.inj h)]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h

private theorem vecAddZ_getD : ∀ {u v : List Int}, u.length = v.length →
    ∀ r : Nat, listGetD (Int.ofNat 0) (vecAddZ u v) r =
      listGetD (Int.ofNat 0) u r + listGetD (Int.ofNat 0) v r
  | [], [], _, _ => by simp [vecAddZ, listGetD]
  | x :: xs, y :: ys, h, r => by
    cases r with
    | zero => rfl
    | succ r => exact vecAddZ_getD (Nat.succ.inj h) r
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h

private theorem vecScaleZ_length (c : Int) (u : List Int) : (vecScaleZ c u).length = u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [vecScaleZ, ih]

private theorem vecScaleZ_getD (c : Int) (u : List Int) (r : Nat) :
    listGetD (Int.ofNat 0) (vecScaleZ c u) r = c * listGetD (Int.ofNat 0) u r := by
  induction u generalizing r with
  | nil => simp [vecScaleZ, listGetD]
  | cons x xs ih =>
    cases r with
    | zero => rfl
    | succ r => exact ih r

private theorem checkMatDimsZ_iff {nr nc : Nat} {M : List (List Int)} :
    checkMatDimsZ nr nc M = true ↔
      M.length = nr ∧ ∀ i : Nat, i < nr → (listGetD [] M i).length = nc := by
  simp only [checkMatDimsZ, Bool.and_eq_true, Nat.beq_eq, list_all_iff_getD []]
  constructor
  · rintro ⟨hlen, hall⟩
    exact ⟨hlen, fun i hi => hall i (hlen ▸ hi)⟩
  · rintro ⟨hlen, hall⟩
    exact ⟨hlen, fun i hi => hall i (hlen ▸ hi)⟩

private theorem matMulZ_dims {nr nk nc : Nat} {A B : List (List Int)}
    (hA : checkMatDimsZ nr nk A = true) (_hB : checkMatDimsZ nk nc B = true) :
    checkMatDimsZ nr nc (matMulZ nc A B) = true := by
  rw [checkMatDimsZ_iff] at hA ⊢
  refine ⟨by simp [matMulZ, hA.1], fun i hi => ?_⟩
  rw [matMulZ, listGetD_map [] [] _ A (hA.1 ▸ hi)]
  simp [matTransposeZ, natRangeAux_length]

private theorem matMulZ_getD {nr nk nc : Nat} {A B : List (List Int)}
    (hA : checkMatDimsZ nr nk A = true) (hB : checkMatDimsZ nk nc B = true)
    {i j : Nat} (hi : i < nr) (hj : j < nc) :
    listGetD (Int.ofNat 0) (listGetD [] (matMulZ nc A B) i) j =
      ∑ t : Fin nk, listGetD (Int.ofNat 0) (listGetD [] A i) t.val *
        listGetD (Int.ofNat 0) (listGetD [] B t.val) j := by
  rw [checkMatDimsZ_iff] at hA hB
  rw [matMulZ, listGetD_map [] [] _ A (hA.1 ▸ hi)]
  have hlenT : (matTransposeZ nc B).length = nc := by simp [matTransposeZ, natRangeAux_length]
  rw [listGetD_map [] (Int.ofNat 0) _ (matTransposeZ nc B) (by rw [hlenT]; exact hj)]
  rw [matTransposeZ, listGetD_map 0 [] (matColZ B) (natRangeAux 0 nc) (by rw [natRangeAux_length]; exact hj)]
  rw [natRangeAux_getD 0 nc j hj, Nat.zero_add]
  have hcol_len : (matColZ B j).length = nk := by simp [matColZ, hB.1]
  rw [dotInt_eq_sum (hA.2 i hi) hcol_len]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [matColZ, listGetD_map [] (Int.ofNat 0) _ B (hB.1 ▸ t.2)]

private theorem checkDiagScaleMatZ_goCols_sound (r dlen : Nat) (val : Int) :
    ∀ (c : Nat) (row : List Int),
      M1Lean.checkDiagScaleMatZ.goRows.goCols dlen val r c row = true →
      ∀ j : Nat, j < row.length →
        listGetD (Int.ofNat 0) row j =
          if r = c + j ∧ r < dlen then val else Int.ofNat 0
  | _, [], _, _, hj => by simp at hj
  | c, x :: xs, h, j, hj => by
    simp only [M1Lean.checkDiagScaleMatZ.goRows.goCols, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have hx := zEqB_sound h.1
      simpa [listGetD, Nat.beq_eq, natLtB_eq] using hx
    | succ j =>
      have ih := checkDiagScaleMatZ_goCols_sound r dlen val (Nat.add c 1) xs h.2 j (by simpa using hj)
      have hEq : Nat.add c 1 + j = c + (j + 1) := by change c + 1 + j = c + (j + 1); omega
      simpa [listGetD, hEq] using ih

private theorem checkDiagScaleMatZ_goRows_sound (dlen : Nat) (val : Int) :
    ∀ (r : Nat) (M : List (List Int)),
      checkDiagScaleMatZ.goRows dlen val r M = true →
      ∀ i : Nat, i < M.length → ∀ j : Nat, j < (listGetD [] M i).length →
        listGetD (Int.ofNat 0) (listGetD [] M i) j =
          if r + i = j ∧ r + i < dlen then val else Int.ofNat 0
  | _, [], _, _, hi, _, _ => by simp at hi
  | r, row :: rs, h, i, hi, j, hj => by
    simp only [checkDiagScaleMatZ.goRows, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have hc := checkDiagScaleMatZ_goCols_sound r dlen val 0 row h.1 j hj
      simpa [listGetD] using hc
    | succ i =>
      have ih := checkDiagScaleMatZ_goRows_sound dlen val (Nat.add r 1) rs h.2 i (by simpa using hi) j hj
      have hEq : Nat.add r 1 + i = r + (i + 1) := by change r + 1 + i = r + (i + 1); omega
      simpa [listGetD, hEq] using ih

private theorem checkDiagScaleMatZ_sound {nr nc dlen : Nat} {val : Int} {M : List (List Int)}
    (h : checkDiagScaleMatZ nr nc dlen val M = true) :
    checkMatDimsZ nr nc M = true ∧
    ∀ i : Nat, i < nr → ∀ j : Nat, j < nc →
      listGetD (Int.ofNat 0) (listGetD [] M i) j =
        if i = j ∧ i < dlen then val else Int.ofNat 0 := by
  unfold checkDiagScaleMatZ at h
  cases hdim : checkMatDimsZ nr nc M
  · simp [hdim] at h
  · simp only [hdim, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, fun i hi j hj => ?_⟩
    have hdm := checkMatDimsZ_iff.mp hdim
    have hres := checkDiagScaleMatZ_goRows_sound dlen val 0 M h i (hdm.1 ▸ hi) j ((hdm.2 i hi).symm ▸ hj)
    simpa using hres

private theorem zPosB_iff (x : Int) : zPosB x = true ↔ 0 < x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => simp [zPosB]
    | succ k => simp [zPosB]
  | negSucc n => simp [zPosB]

private theorem zNegB_iff (x : Int) : zNegB x = true ↔ x < 0 := by
  cases x with
  | ofNat n => simp [zNegB]
  | negSucc n => simp [zNegB]

private theorem listEqNat_sound : ∀ {l1 l2 : List Nat}, listEqNat l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [listEqNat] at h
  | [], _ :: _, h => by simp [listEqNat] at h
  | x :: xs, y :: ys, h => by
    simp only [listEqNat, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, listEqNat_sound h.2]

private theorem listEqNatPair_sound :
    ∀ {l1 l2 : List (Nat × Nat)}, listEqNatPair l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [listEqNatPair] at h
  | [], _ :: _, h => by simp [listEqNatPair] at h
  | (a, b) :: xs, (c, d) :: ys, h => by
    simp only [listEqNatPair, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1.1, h.1.2, listEqNatPair_sound h.2]

end ListMatrixHelpers

/-! ## 2. Pure 5-Party Entropy Vector, Conditional Ingleton, and `Stab_4(Z_d) ⊆ C_4` -/

section OuterBoundC4

/-- Convert a 5-bit mask `m < 32` to a `Finset (Fin 5)`. -/
def maskToFinset5 (m : Nat) : Finset (Fin 5) :=
  Finset.univ.filter fun i : Fin 5 => (m / pow25 i.val) % 2 == 1

/-- The 15 nonempty visible subsets of `{0, 1, 2, 3} ⊂ Fin 5` (`4` is the purifier). -/
def visMask5 (r : Fin 15) : Finset (Fin 5) :=
  maskToFinset5 (r.val + 1)

/-- The 15-coordinate visible entropy vector of a 5-system pure `Z_d`-stabilizer state. -/
noncomputable def pureEntropyVec5 {d : ℕ} [NeZero d] (st : ZdStabState d 5) : Fin 15 → ℝ :=
  fun r => st.entropy (visMask5 r)

/-- Real dot product of a 15-entry integer facet vector with `x : Fin 15 → ℝ`. -/
noncomputable def dotReal15 (a : List Int) (x : Fin 15 → ℝ) : ℝ :=
  ∑ r : Fin 15, ((listGetD (Int.ofNat 0) a r.val : Int) : ℝ) * x r

/-- Membership in the 4-party Ingleton cone `C_4` cut out by its 70 irredundant facets
(40 Shannon + 30 Ingleton). -/
def InC4 (x : Fin 15 → ℝ) : Prop :=
  ∀ p ∈ c4Facets70, 0 ≤ dotReal15 p.1 x

private theorem dotReal15_zero15 (x : Fin 15 → ℝ) : dotReal15 zero15 x = 0 := by
  unfold dotReal15
  refine Finset.sum_eq_zero fun r _ => ?_
  have h0 : listGetD (Int.ofNat 0) zero15 r.val = 0 := by
    fin_cases r <;> rfl
  rw [h0]; simp

private theorem dotReal15_listAddAtZ {acc : List Int} (hlen : acc.length = 15)
    (k : Nat) (hk : k < 15) (δ : Int) (x : Fin 15 → ℝ) :
    dotReal15 (listAddAtZ acc k δ) x = dotReal15 acc x + (δ : ℝ) * x ⟨k, hk⟩ := by
  unfold dotReal15
  have hterm : ∀ r : Fin 15,
      ((listGetD (Int.ofNat 0) (listAddAtZ acc k δ) r.val : Int) : ℝ) * x r =
        ((listGetD (Int.ofNat 0) acc r.val : Int) : ℝ) * x r +
          if r = ⟨k, hk⟩ then (δ : ℝ) * x r else 0 := by
    intro r
    rw [listAddAtZ_getD acc k δ r.val (hlen.symm ▸ r.2)]
    by_cases hr : r = ⟨k, hk⟩
    · subst hr; simp [add_mul]
    · have hne : r.val ≠ k := fun h => hr (Fin.ext h)
      simp [hr, hne]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private theorem pullMask5_length (M : Nat) (c : Int) {acc : List Int} (h : acc.length = 15) :
    (pullMask5 M c acc).length = 15 := by
  unfold pullMask5
  dsimp only
  have h0 : (if natLtB (sCoord5 M) 15 then listAddAtZ acc (sCoord5 M) c else acc).length = 15 := by
    split_ifs <;> simp [listAddAtZ_length, h]
  have h1 : ∀ (b : Bool) (l : List Int) (k : Nat), l.length = 15 →
      (if b then listAddAtZ l k c else l).length = 15 := fun b l k hl => by
    split_ifs <;> simp [listAddAtZ_length, hl]
  exact h1 _ _ _ (h1 _ _ _ (h1 _ _ _ (h1 _ _ _ (h1 _ _ _ h0))))

private theorem pullIRow5_length (A B K : Nat) (sgn : Int) {acc : List Int} (h : acc.length = 15) :
    (pullIRow5 A B K sgn acc).length = 15 := by
  unfold pullIRow5
  exact pullMask5_length _ _ (pullMask5_length _ _ (pullMask5_length _ _ (pullMask5_length _ _ h)))

private theorem maskToFinset5_lor :
    ∀ a b : Fin 32, maskToFinset5 (Nat.lor a.val b.val) = maskToFinset5 a.val ∪ maskToFinset5 b.val := by
  decide

private theorem maskToFinset5_disjoint_of_land_zero :
    ∀ a b : Fin 32, Nat.land a.val b.val = 0 → Disjoint (maskToFinset5 a.val) (maskToFinset5 b.val) := by
  decide

private theorem sCoord5_spec :
    ∀ m : Fin 32,
      (m.val = 0 ∨ m.val = 31 → ¬ natLtB (sCoord5 m.val) 15 = true) ∧
      (m.val ≠ 0 → m.val ≠ 31 →
        ∃ hlt : sCoord5 m.val < 15,
          visMask5 ⟨sCoord5 m.val, hlt⟩ = maskToFinset5 m.val ∨
          visMask5 ⟨sCoord5 m.val, hlt⟩ = Finset.univ \ maskToFinset5 m.val) := by
  decide

private theorem visMask5_singletons :
    visMask5 ⟨0, by decide⟩ = {0} ∧
    visMask5 ⟨1, by decide⟩ = {1} ∧
    visMask5 ⟨3, by decide⟩ = {2} ∧
    visMask5 ⟨7, by decide⟩ = {3} ∧
    visMask5 ⟨14, by decide⟩ = Finset.univ \ {4} := by
  decide

private theorem bit_mem_maskToFinset5 :
    ∀ (m : Fin 32) (i : Fin 5),
      i ∈ maskToFinset5 m.val ↔ (m.val / pow25 i.val) % 2 = 1 := by
  decide

private theorem dotReal15_pullMask5 {d : ℕ} [NeZero d] (st : ZdStabState d 5)
    {M : Nat} (hM : M < 32) (c : Int) {acc : List Int} (hlen : acc.length = 15) :
    dotReal15 (pullMask5 M c acc) (pureEntropyVec5 st) =
      dotReal15 acc (pureEntropyVec5 st) + (c : ℝ) * liftS st.pureEntropy (maskToFinset5 M) := by
  unfold pullMask5
  dsimp only
  set a0 := if natLtB (sCoord5 M) 15 then listAddAtZ acc (sCoord5 M) c else acc
  have ha0_len : a0.length = 15 := by dsimp only [a0]; split_ifs <;> simp [listAddAtZ_length, hlen]
  have hstep_if : ∀ (b : Bool) (l : List Int) (k : Nat) (hk : k < 15), l.length = 15 →
      dotReal15 (if b then listAddAtZ l k c else l) (pureEntropyVec5 st) =
        dotReal15 l (pureEntropyVec5 st) + if b then (c : ℝ) * pureEntropyVec5 st ⟨k, hk⟩ else 0 := by
    intro b l k hk hl
    cases b <;> simp [dotReal15_listAddAtZ hl k hk c]
  let a1 := if Nat.beq (Nat.mod M 2) 1 then listAddAtZ a0 0 c else a0
  let a2 := if Nat.beq (Nat.mod (Nat.div M 2) 2) 1 then listAddAtZ a1 1 c else a1
  let a3 := if Nat.beq (Nat.mod (Nat.div M 4) 2) 1 then listAddAtZ a2 3 c else a2
  let a4 := if Nat.beq (Nat.mod (Nat.div M 8) 2) 1 then listAddAtZ a3 7 c else a3
  have hlen1 : a1.length = 15 := by dsimp only [a1]; split_ifs <;> simp [listAddAtZ_length, ha0_len]
  have hlen2 : a2.length = 15 := by dsimp only [a2]; split_ifs <;> simp [listAddAtZ_length, hlen1]
  have hlen3 : a3.length = 15 := by dsimp only [a3]; split_ifs <;> simp [listAddAtZ_length, hlen2]
  have hlen4 : a4.length = 15 := by dsimp only [a4]; split_ifs <;> simp [listAddAtZ_length, hlen3]
  change dotReal15 (if Nat.beq (Nat.mod (Nat.div M 16) 2) 1 then listAddAtZ a4 14 c else a4)
      (pureEntropyVec5 st) = _
  rw [hstep_if _ a4 14 (by decide) hlen4,
      show dotReal15 a4 (pureEntropyVec5 st) = dotReal15 a3 (pureEntropyVec5 st) +
        if Nat.beq (Nat.mod (Nat.div M 8) 2) 1 then (c : ℝ) * pureEntropyVec5 st ⟨7, by decide⟩ else 0
        from hstep_if _ a3 7 (by decide) hlen3,
      show dotReal15 a3 (pureEntropyVec5 st) = dotReal15 a2 (pureEntropyVec5 st) +
        if Nat.beq (Nat.mod (Nat.div M 4) 2) 1 then (c : ℝ) * pureEntropyVec5 st ⟨3, by decide⟩ else 0
        from hstep_if _ a2 3 (by decide) hlen2,
      show dotReal15 a2 (pureEntropyVec5 st) = dotReal15 a1 (pureEntropyVec5 st) +
        if Nat.beq (Nat.mod (Nat.div M 2) 2) 1 then (c : ℝ) * pureEntropyVec5 st ⟨1, by decide⟩ else 0
        from hstep_if _ a1 1 (by decide) hlen1,
      show dotReal15 a1 (pureEntropyVec5 st) = dotReal15 a0 (pureEntropyVec5 st) +
        if Nat.beq (Nat.mod M 2) 1 then (c : ℝ) * pureEntropyVec5 st ⟨0, by decide⟩ else 0
        from hstep_if _ a0 0 (by decide) ha0_len]
  -- Evaluate the `a0` term: equals `dotReal15 acc + c * st.entropy (maskToFinset5 M)`.
  have hdot_a0 : dotReal15 a0 (pureEntropyVec5 st) =
      dotReal15 acc (pureEntropyVec5 st) + (c : ℝ) * st.entropy (maskToFinset5 M) := by
    dsimp only [a0]
    by_cases h0 : M = 0
    · subst h0
      have hnt := (sCoord5_spec ⟨0, by decide⟩).1 (Or.inl rfl)
      have hfalse : natLtB (sCoord5 0) 15 = false := Bool.eq_false_iff.mpr hnt
      have hempty : maskToFinset5 0 = ∅ := by decide
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hempty]
      have hze : st.entropy ∅ = 0 := st.pureEntropy.empty_zero
      rw [hze]; ring
    · by_cases h31 : M = 31
      · subst h31
        have hnt := (sCoord5_spec ⟨31, by decide⟩).1 (Or.inr rfl)
        have hfalse : natLtB (sCoord5 31) 15 = false := Bool.eq_false_iff.mpr hnt
        have huniv : maskToFinset5 31 = Finset.univ := by decide
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, huniv]
        have hzu : st.entropy Finset.univ = 0 := st.pureEntropy.univ_zero
        rw [hzu]; ring
      · rcases (sCoord5_spec ⟨M, hM⟩).2 h0 h31 with ⟨hlt, hor⟩
        have htrue : natLtB (sCoord5 M) 15 = true := natLtB_eq.mpr hlt
        simp only [htrue, ↓reduceIte, dotReal15_listAddAtZ hlen (sCoord5 M) hlt c]
        congr 1; congr 1
        unfold pureEntropyVec5
        rcases hor with heq | hcompl
        · rw [heq]
        · rw [hcompl]; exact st.pureEntropy.purity (maskToFinset5 M)
  -- Evaluate the 5 singleton terms: their sum is `(c : ℝ) * ∑ i ∈ maskToFinset5 M, st.entropy {i}`.
  have hsing_sum :
      (if Nat.beq (Nat.mod M 2) 1 = true then (c : ℝ) * pureEntropyVec5 st ⟨0, by decide⟩ else 0) +
      (if Nat.beq (Nat.mod (Nat.div M 2) 2) 1 = true then (c : ℝ) * pureEntropyVec5 st ⟨1, by decide⟩ else 0) +
      (if Nat.beq (Nat.mod (Nat.div M 4) 2) 1 = true then (c : ℝ) * pureEntropyVec5 st ⟨3, by decide⟩ else 0) +
      (if Nat.beq (Nat.mod (Nat.div M 8) 2) 1 = true then (c : ℝ) * pureEntropyVec5 st ⟨7, by decide⟩ else 0) +
      (if Nat.beq (Nat.mod (Nat.div M 16) 2) 1 = true then (c : ℝ) * pureEntropyVec5 st ⟨14, by decide⟩ else 0) =
      (c : ℝ) * ∑ i ∈ maskToFinset5 M, st.entropy {i} := by
    have hp0 : pureEntropyVec5 st ⟨0, by decide⟩ = st.entropy {0} := by
      unfold pureEntropyVec5; rw [visMask5_singletons.1]
    have hp1 : pureEntropyVec5 st ⟨1, by decide⟩ = st.entropy {1} := by
      unfold pureEntropyVec5; rw [visMask5_singletons.2.1]
    have hp2 : pureEntropyVec5 st ⟨3, by decide⟩ = st.entropy {2} := by
      unfold pureEntropyVec5; rw [visMask5_singletons.2.2.1]
    have hp3 : pureEntropyVec5 st ⟨7, by decide⟩ = st.entropy {3} := by
      unfold pureEntropyVec5; rw [visMask5_singletons.2.2.2.1]
    have hp4 : pureEntropyVec5 st ⟨14, by decide⟩ = st.entropy {4} := by
      unfold pureEntropyVec5; rw [visMask5_singletons.2.2.2.2]
      exact st.pureEntropy.purity {4}
    rw [hp0, hp1, hp2, hp3, hp4]
    have hsum5 : ∑ i ∈ maskToFinset5 M, st.entropy {i} =
        ∑ i : Fin 5, if i ∈ maskToFinset5 M then st.entropy {i} else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [hsum5, Finset.mul_sum, Fin.sum_univ_five]
    have hb0 : (Nat.beq (Nat.mod M 2) 1 = true) ↔ (0 : Fin 5) ∈ maskToFinset5 M := by
      rw [Nat.beq_eq, bit_mem_maskToFinset5 ⟨M, hM⟩ 0]; change M % 2 = 1 ↔ M / 1 % 2 = 1; simp
    have hb1 : (Nat.beq (Nat.mod (Nat.div M 2) 2) 1 = true) ↔ (1 : Fin 5) ∈ maskToFinset5 M := by
      rw [Nat.beq_eq, bit_mem_maskToFinset5 ⟨M, hM⟩ 1]; change M / 2 % 2 = 1 ↔ M / 2 % 2 = 1; rfl
    have hb2 : (Nat.beq (Nat.mod (Nat.div M 4) 2) 1 = true) ↔ (2 : Fin 5) ∈ maskToFinset5 M := by
      rw [Nat.beq_eq, bit_mem_maskToFinset5 ⟨M, hM⟩ 2]; change M / 4 % 2 = 1 ↔ M / 4 % 2 = 1; rfl
    have hb3 : (Nat.beq (Nat.mod (Nat.div M 8) 2) 1 = true) ↔ (3 : Fin 5) ∈ maskToFinset5 M := by
      rw [Nat.beq_eq, bit_mem_maskToFinset5 ⟨M, hM⟩ 3]; change M / 8 % 2 = 1 ↔ M / 8 % 2 = 1; rfl
    have hb4 : (Nat.beq (Nat.mod (Nat.div M 16) 2) 1 = true) ↔ (4 : Fin 5) ∈ maskToFinset5 M := by
      rw [Nat.beq_eq, bit_mem_maskToFinset5 ⟨M, hM⟩ 4]; change M / 16 % 2 = 1 ↔ M / 16 % 2 = 1; rfl
    simp only [hb0, hb1, hb2, hb3, hb4, mul_ite, mul_zero]
  rw [hdot_a0]
  unfold liftS ZdStabState.pureEntropy
  dsimp only
  linarith

private theorem dotReal15_pullIRow5 {d : ℕ} [NeZero d] (st : ZdStabState d 5)
    {A B K : Nat} (hA : A < 32) (hB : B < 32) (hK : K < 32) (sgn : Int)
    {acc : List Int} (hlen : acc.length = 15) :
    let h := liftS st.pureEntropy
    let sA := maskToFinset5 A
    let sB := maskToFinset5 B
    let sK := maskToFinset5 K
    dotReal15 (pullIRow5 A B K sgn acc) (pureEntropyVec5 st) =
      dotReal15 acc (pureEntropyVec5 st) +
        (sgn : ℝ) * (h (sA ∪ sK) + h (sB ∪ sK) - h (sA ∪ sB ∪ sK) - h sK) := by
  have hlor_lt : ∀ x y : Nat, x < 32 → y < 32 → Nat.lor x y < 32 := by
    intro x y hx hy
    have : ∀ a b : Fin 32, Nat.lor a.val b.val < 32 := by decide
    exact this ⟨x, hx⟩ ⟨y, hy⟩
  have hAK : Nat.lor A K < 32 := hlor_lt A K hA hK
  have hBK : Nat.lor B K < 32 := hlor_lt B K hB hK
  have hAB : Nat.lor A B < 32 := hlor_lt A B hA hB
  have hABK : Nat.lor (Nat.lor A B) K < 32 := hlor_lt (Nat.lor A B) K hAB hK
  unfold pullIRow5
  dsimp only
  have hl1 := pullMask5_length (Nat.lor A K) sgn hlen
  have hl2 := pullMask5_length (Nat.lor B K) sgn hl1
  have hl3 := pullMask5_length (Nat.lor (Nat.lor A B) K) (Int.neg sgn) hl2
  rw [dotReal15_pullMask5 st hK _ hl3, dotReal15_pullMask5 st hABK _ hl2,
      dotReal15_pullMask5 st hBK _ hl1, dotReal15_pullMask5 st hAK _ hlen]
  have hmAK : maskToFinset5 (Nat.lor A K) = maskToFinset5 A ∪ maskToFinset5 K :=
    maskToFinset5_lor ⟨A, hA⟩ ⟨K, hK⟩
  have hmBK : maskToFinset5 (Nat.lor B K) = maskToFinset5 B ∪ maskToFinset5 K :=
    maskToFinset5_lor ⟨B, hB⟩ ⟨K, hK⟩
  have hmABK : maskToFinset5 (Nat.lor (Nat.lor A B) K) = maskToFinset5 A ∪ maskToFinset5 B ∪ maskToFinset5 K := by
    rw [maskToFinset5_lor ⟨Nat.lor A B, hAB⟩ ⟨K, hK⟩, maskToFinset5_lor ⟨A, hA⟩ ⟨B, hB⟩]
  rw [hmAK, hmBK, hmABK]
  have hneg : ((Int.neg sgn : Int) : ℝ) = -(sgn : ℝ) := by
    change ((-sgn : Int) : ℝ) = -(sgn : ℝ)
    exact Int.cast_neg sgn
  rw [hneg]
  ring

/-- Conditional Ingleton inequality for arbitrary subgroups `A, B, C, D, K` of a finite abelian
group `V`: `I(A; B | C ⊔ K) + I(A; B | D ⊔ K) + I(C; D | K) - I(A; B | K) ≥ 0`. -/
theorem subgroup_cond_ingleton {V : Type*} [AddCommGroup V] [Fintype V]
    (A B C D K : AddSubgroup V) :
    0 ≤ (subgroupRank (A ⊔ C ⊔ K) + subgroupRank (B ⊔ C ⊔ K) - subgroupRank (A ⊔ B ⊔ C ⊔ K) - subgroupRank (C ⊔ K)) +
        (subgroupRank (A ⊔ D ⊔ K) + subgroupRank (B ⊔ D ⊔ K) - subgroupRank (A ⊔ B ⊔ D ⊔ K) - subgroupRank (D ⊔ K)) +
        (subgroupRank (C ⊔ K) + subgroupRank (D ⊔ K) - subgroupRank (C ⊔ D ⊔ K) - subgroupRank K) -
        (subgroupRank (A ⊔ K) + subgroupRank (B ⊔ K) - subgroupRank (A ⊔ B ⊔ K) - subgroupRank K) := by
  let EC := (A ⊔ C ⊔ K) ⊓ (B ⊔ C ⊔ K)
  let ED := (A ⊔ D ⊔ K) ⊓ (B ⊔ D ⊔ K)
  have h1 := subgroupRank_modular (A ⊔ C ⊔ K) (B ⊔ C ⊔ K)
  have hsup1 : (A ⊔ C ⊔ K) ⊔ (B ⊔ C ⊔ K) = A ⊔ B ⊔ C ⊔ K :=
    le_antisymm
      (sup_le
        (sup_le (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
          (le_sup_right.trans le_sup_left)) le_sup_right)
        (sup_le (sup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
          (le_sup_right.trans le_sup_left)) le_sup_right))
      (sup_le
        (sup_le
          (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
            (le_sup_left.trans (le_sup_left.trans le_sup_right)))
          (le_sup_right.trans (le_sup_left.trans le_sup_left)))
        (le_sup_right.trans le_sup_left))
  rw [hsup1] at h1
  have h2 := subgroupRank_modular (A ⊔ D ⊔ K) (B ⊔ D ⊔ K)
  have hsup2 : (A ⊔ D ⊔ K) ⊔ (B ⊔ D ⊔ K) = A ⊔ B ⊔ D ⊔ K :=
    le_antisymm
      (sup_le
        (sup_le (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
          (le_sup_right.trans le_sup_left)) le_sup_right)
        (sup_le (sup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
          (le_sup_right.trans le_sup_left)) le_sup_right))
      (sup_le
        (sup_le
          (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
            (le_sup_left.trans (le_sup_left.trans le_sup_right)))
          (le_sup_right.trans (le_sup_left.trans le_sup_left)))
        (le_sup_right.trans le_sup_left))
  rw [hsup2] at h2
  have h3 := subgroupRank_modular (A ⊔ K) (B ⊔ K)
  have hsup3 : (A ⊔ K) ⊔ (B ⊔ K) = A ⊔ B ⊔ K :=
    le_antisymm
      (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right))
      (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
        (le_sup_right.trans le_sup_left))
  rw [hsup3] at h3
  have h4 := subgroupRank_modular EC ED
  have hCD : C ⊔ D ⊔ K ≤ EC ⊔ ED := by
    have hCK : C ⊔ K ≤ EC := le_inf
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
    have hDK : D ⊔ K ≤ ED := le_inf
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
    exact sup_le (sup_le (le_sup_left.trans (hCK.trans le_sup_left))
      (le_sup_left.trans (hDK.trans le_sup_right))) (le_sup_right.trans (hCK.trans le_sup_left))
  have hAB : (A ⊔ K) ⊓ (B ⊔ K) ≤ EC ⊓ ED := by
    refine le_inf (le_inf ?_ ?_) (le_inf ?_ ?_)
    · exact inf_le_left.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    · exact inf_le_right.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    · exact inf_le_left.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    · exact inf_le_right.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  have hmCD := subgroupRank_mono hCD
  have hmAB := subgroupRank_mono hAB
  linarith

private theorem checkC4Facet_sound {d : ℕ} [NeZero d] (st : ZdStabState d 5)
    (p : List Int × C4FacetDesc) (hp : checkC4Facet p = true) :
    0 ≤ dotReal15 p.1 (pureEntropyVec5 st) := by
  rcases lemma1_4_stab_lift st with ⟨V, _, _, U, _, hU⟩
  rcases p with ⟨a, desc⟩
  unfold checkC4Facet at hp
  dsimp only at hp
  cases hlenB : Nat.beq a.length 15
  · simp [hlenB] at hp
  · simp only [hlenB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    have hlenA : a.length = 15 := Nat.eq_of_beq_eq_true hlenB
    cases desc with
    | cmi i j K sc =>
      dsimp only at hp
      split_ifs at hp with hcond
      · simp only [Bool.and_eq_true, natLtB_eq, Bool.not_eq_true', Nat.beq_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hi, hj⟩, _⟩, hK⟩, hsc⟩, _⟩
        have hpi : pow25 i < 32 := by
          have : ∀ x : Fin 5, pow25 x.val < 32 := by decide
          exact this ⟨i, hi⟩
        have hpj : pow25 j < 32 := by
          have : ∀ x : Fin 5, pow25 x.val < 32 := by decide
          exact this ⟨j, hj⟩
        have hscEq := vecEqScaleZ_sound hp
        have hdot_eq : dotReal15 (pullIRow5 (pow25 i) (pow25 j) K (Int.ofNat 1) zero15) (pureEntropyVec5 st) =
            (sc : ℝ) * dotReal15 a (pureEntropyVec5 st) := by
          unfold dotReal15
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hscEq.2 r.val]
          simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
        rw [dotReal15_pullIRow5 st hpi hpj hK (Int.ofNat 1) (rfl : zero15.length = 15),
            dotReal15_zero15, zero_add] at hdot_eq
        have hCMI : 0 ≤ liftS st.pureEntropy (maskToFinset5 (pow25 i) ∪ maskToFinset5 K) +
            liftS st.pureEntropy (maskToFinset5 (pow25 j) ∪ maskToFinset5 K) -
            liftS st.pureEntropy (maskToFinset5 (pow25 i) ∪ maskToFinset5 (pow25 j) ∪ maskToFinset5 K) -
            liftS st.pureEntropy (maskToFinset5 K) := by
          simp_rw [← hU]
          simp only [subgroupPolymatroid]
          have hsub_u : ∀ S1 S2 : Finset (Fin 5), subsum U (S1 ∪ S2) = subsum U S1 ⊔ subsum U S2 :=
            fun S1 S2 => Finset.sup_union
          simp_rw [hsub_u]
          let A0 := subsum U (maskToFinset5 (pow25 i))
          let B0 := subsum U (maskToFinset5 (pow25 j))
          let K0 := subsum U (maskToFinset5 K)
          have hmod := subgroupRank_modular (A0 ⊔ K0) (B0 ⊔ K0)
          have hsup : (A0 ⊔ K0) ⊔ (B0 ⊔ K0) = A0 ⊔ B0 ⊔ K0 :=
            le_antisymm
              (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
                (sup_le (le_sup_right.trans le_sup_left) le_sup_right))
              (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
                (le_sup_right.trans le_sup_left))
          have hinf : K0 ≤ (A0 ⊔ K0) ⊓ (B0 ⊔ K0) := le_inf le_sup_right le_sup_right
          have hmono := subgroupRank_mono hinf
          rw [hsup] at hmod
          linarith
        have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
        have hprod : 0 ≤ (sc : ℝ) * dotReal15 a (pureEntropyVec5 st) := by
          rw [← hdot_eq]; simpa using hCMI
        nlinarith
    | ing A B C D K sc =>
      dsimp only at hp
      split_ifs at hp with hcond
      · simp only [Bool.and_eq_true, natLtB_eq, Nat.beq_eq] at hcond
        have hA : A < 32 := hcond.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        have hB : B < 32 := hcond.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        have hC : C < 32 := hcond.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        have hD : D < 32 := hcond.1.1.1.1.1.1.1.1.1.1.1.1.2
        have hK : K < 32 := hcond.1.1.1.1.1.1.1.1.1.1.1.2
        have hsc : 0 < sc := hcond.1.1.1.1.1.1.1.1.1.1.2
        have hCK : Nat.lor C K < 32 := by
          have : ∀ x y : Fin 32, Nat.lor x.val y.val < 32 := by decide
          exact this ⟨C, hC⟩ ⟨K, hK⟩
        have hDK : Nat.lor D K < 32 := by
          have : ∀ x y : Fin 32, Nat.lor x.val y.val < 32 := by decide
          exact this ⟨D, hD⟩ ⟨K, hK⟩
        have hscEq := vecEqScaleZ_sound hp
        set v1 := pullIRow5 A B (Nat.lor C K) (Int.ofNat 1) zero15
        set v2 := pullIRow5 A B (Nat.lor D K) (Int.ofNat 1) v1
        set v3 := pullIRow5 C D K (Int.ofNat 1) v2
        set v4 := pullIRow5 A B K (Int.negSucc 0) v3
        have hl1 : v1.length = 15 := pullIRow5_length _ _ _ _ rfl
        have hl2 : v2.length = 15 := pullIRow5_length _ _ _ _ hl1
        have hl3 : v3.length = 15 := pullIRow5_length _ _ _ _ hl2
        have hdot_eq : dotReal15 v4 (pureEntropyVec5 st) = (sc : ℝ) * dotReal15 a (pureEntropyVec5 st) := by
          unfold dotReal15
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hscEq.2 r.val]
          simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
        rw [show v4 = pullIRow5 A B K (Int.negSucc 0) v3 from rfl,
            dotReal15_pullIRow5 st hA hB hK (Int.negSucc 0) hl3,
            show v3 = pullIRow5 C D K (Int.ofNat 1) v2 from rfl,
            dotReal15_pullIRow5 st hC hD hK (Int.ofNat 1) hl2,
            show v2 = pullIRow5 A B (Nat.lor D K) (Int.ofNat 1) v1 from rfl,
            dotReal15_pullIRow5 st hA hB hDK (Int.ofNat 1) hl1,
            show v1 = pullIRow5 A B (Nat.lor C K) (Int.ofNat 1) zero15 from rfl,
            dotReal15_pullIRow5 st hA hB hCK (Int.ofNat 1) rfl,
            dotReal15_zero15, zero_add] at hdot_eq
        have hmCK : maskToFinset5 (Nat.lor C K) = maskToFinset5 C ∪ maskToFinset5 K :=
          maskToFinset5_lor ⟨C, hC⟩ ⟨K, hK⟩
        have hmDK : maskToFinset5 (Nat.lor D K) = maskToFinset5 D ∪ maskToFinset5 K :=
          maskToFinset5_lor ⟨D, hD⟩ ⟨K, hK⟩
        rw [hmCK, hmDK] at hdot_eq
        have hing := subgroup_cond_ingleton (subsum U (maskToFinset5 A)) (subsum U (maskToFinset5 B))
          (subsum U (maskToFinset5 C)) (subsum U (maskToFinset5 D)) (subsum U (maskToFinset5 K))
        have hsub_u : ∀ S1 S2 : Finset (Fin 5), subsum U (S1 ∪ S2) = subsum U S1 ⊔ subsum U S2 :=
          fun S1 S2 => Finset.sup_union
        simp_rw [← hU] at hdot_eq
        simp only [subgroupPolymatroid, hsub_u,
          show ((Int.ofNat 1 : Int) : ℝ) = 1 by norm_num, one_mul,
          show ((Int.negSucc 0 : Int) : ℝ) = -1 by norm_num] at hdot_eq
        have hprod : 0 ≤ (sc : ℝ) * dotReal15 a (pureEntropyVec5 st) := by
          rw [← hdot_eq]
          simp only [sup_assoc] at hing ⊢
          linarith
        have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
        nlinarith

/-- Every 5-system pure `Z_d`-stabilizer state lies in the 4-party Ingleton cone `C_4`. -/
theorem zdStabState5_mem_C4 {d : ℕ} [NeZero d] (st : ZdStabState d 5) :
    InC4 (pureEntropyVec5 st) := by
  intro p hp
  have hall : ∀ l : List (List Int × C4FacetDesc), checkC4Facets l = true → p ∈ l → checkC4Facet p = true := by
    intro l hl hmem
    induction l with
    | nil => cases hmem
    | cons hd tl ih =>
      simp only [checkC4Facets, Bool.and_eq_true] at hl
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hl.1
      · exact ih hl.2 htl
  exact checkC4Facet_sound st p (hall c4Facets70 c4Facets70_ok hp)

end OuterBoundC4

/-! ## 3. Soundness of the 55-Step Double-Description Certificate (`C_4 ⊆ conicHull(46 rays)`) -/

section DoubleDescriptionSoundness

/-- `x : Fin 15 → ℝ` lies in the conic hull of an integer ray list `rays`. -/
def InConicHull15 (rays : List (List Int)) (x : Fin 15 → ℝ) : Prop :=
  ∃ w : Fin rays.length → ℝ,
    (∀ i, 0 ≤ w i) ∧
    ∀ r : Fin 15, x r = ∑ i : Fin rays.length, w i * ((listGetD (Int.ofNat 0) (rays[i]) r.val : Int) : ℝ)

private theorem inConicHull15_zero (rays : List (List Int)) : InConicHull15 rays 0 :=
  ⟨fun _ => 0, fun _ => le_refl 0, fun _ => by simp⟩

private theorem inConicHull15_add {rays : List (List Int)} {x y : Fin 15 → ℝ}
    (hx : InConicHull15 rays x) (hy : InConicHull15 rays y) :
    InConicHull15 rays (x + y) := by
  rcases hx with ⟨wx, hwx, hx_eq⟩
  rcases hy with ⟨wy, hwy, hy_eq⟩
  refine ⟨fun i => wx i + wy i, fun i => add_nonneg (hwx i) (hwy i), fun r => ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hx_eq r, ← hy_eq r]

private theorem inConicHull15_smul {rays : List (List Int)} {c : ℝ} (hc : 0 ≤ c) {x : Fin 15 → ℝ}
    (hx : InConicHull15 rays x) :
    InConicHull15 rays (c • x) := by
  rcases hx with ⟨w, hw, hx_eq⟩
  refine ⟨fun i => c * w i, fun i => mul_nonneg hc (hw i), fun r => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hx_eq r, Finset.mul_sum, mul_assoc]

private theorem inConicHull15_sum {ι : Type*} (S : Finset ι) {rays : List (List Int)}
    (f : ι → Fin 15 → ℝ) (hf : ∀ i ∈ S, InConicHull15 rays (f i)) :
    InConicHull15 rays (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using inConicHull15_zero rays
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inConicHull15_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem inConicHull15_ray {rays : List (List Int)} (idx : Fin rays.length) :
    InConicHull15 rays (fun r => ((listGetD (Int.ofNat 0) (rays[idx]) r.val : Int) : ℝ)) := by
  classical
  refine ⟨fun i => if i = idx then 1 else 0, fun i => by by_cases h : i = idx <;> simp [h], fun r => ?_⟩
  rw [Finset.sum_eq_single idx]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ idx) h

private theorem vecLinCombAux_sound (rays : List (List Int)) (h15 : ∀ v ∈ rays, v.length = 15) :
    ∀ (terms : List (Nat × Nat)) (acc : List Int), acc.length = 15 →
      (vecLinCombAux rays acc terms).1 = true →
      (vecLinCombAux rays acc terms).2.length = 15 ∧
      InConicHull15 rays (fun r =>
        ((listGetD (Int.ofNat 0) (vecLinCombAux rays acc terms).2 r.val : Int) : ℝ) -
        ((listGetD (Int.ofNat 0) acc r.val : Int) : ℝ))
  | [], acc, hlen, _ => by
    refine ⟨hlen, ?_⟩
    have h0 : (fun r : Fin 15 =>
        ((listGetD (Int.ofNat 0) (vecLinCombAux rays acc []).2 r.val : Int) : ℝ) -
        ((listGetD (Int.ofNat 0) acc r.val : Int) : ℝ)) = 0 := by
      funext r; simp [vecLinCombAux]
    rw [h0]
    exact inConicHull15_zero rays
  | (idx, w) :: rest, acc, hlen, hok => by
    simp only [vecLinCombAux] at hok ⊢
    split_ifs at hok with hlt
    simp only [hlt, ↓reduceIte]
    have hidx : idx < rays.length := natLtB_eq.mp hlt
    have hray_len : (listGetD zero15 rays idx).length = 15 :=
      h15 _ (listGetD_mem zero15 rays hidx)
    have hsc_len : (vecScaleZ (Int.ofNat w) (listGetD zero15 rays idx)).length = 15 := by
      rw [vecScaleZ_length, hray_len]
    have hnext_len : (vecAddZ acc (vecScaleZ (Int.ofNat w) (listGetD zero15 rays idx))).length = 15 := by
      rw [vecAddZ_length (hlen.trans hsc_len.symm), hlen]
    have ih := vecLinCombAux_sound rays h15 rest _ hnext_len hok
    refine ⟨ih.1, ?_⟩
    have hstep : InConicHull15 rays (fun r =>
        (w : ℝ) * ((listGetD (Int.ofNat 0) (rays[idx]'hidx) r.val : Int) : ℝ)) :=
      inConicHull15_smul (Nat.cast_nonneg w) (inConicHull15_ray ⟨idx, hidx⟩)
    have hcomb := inConicHull15_add ih.2 hstep
    have hfun : (fun r : Fin 15 =>
        ((listGetD (Int.ofNat 0) (vecLinCombAux rays (vecAddZ acc (vecScaleZ (Int.ofNat w) (listGetD zero15 rays idx))) rest).2 r.val : Int) : ℝ) -
        ((listGetD (Int.ofNat 0) acc r.val : Int) : ℝ)) =
        ((fun r : Fin 15 =>
          ((listGetD (Int.ofNat 0) (vecLinCombAux rays (vecAddZ acc (vecScaleZ (Int.ofNat w) (listGetD zero15 rays idx))) rest).2 r.val : Int) : ℝ) -
          ((listGetD (Int.ofNat 0) (vecAddZ acc (vecScaleZ (Int.ofNat w) (listGetD zero15 rays idx))) r.val : Int) : ℝ)) +
         (fun r : Fin 15 => (w : ℝ) * ((listGetD (Int.ofNat 0) (rays[idx]'hidx) r.val : Int) : ℝ))) := by
      funext r
      simp only [Pi.add_apply]
      rw [vecAddZ_getD (hlen.trans hsc_len.symm) r.val, vecScaleZ_getD,
          listGetD_eq_get zero15 rays ⟨idx, hidx⟩]
      simp only [Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
      dsimp only [Fin.getElem_fin]
      ring
    rw [hfun]
    exact hcomb

private theorem c4Init_sound {x : Fin 15 → ℝ} (hx : InC4 x) : InConicHull15 c4InitV0 x := by
  have hok := c4Init_ok
  unfold checkC4Init at hok
  split_ifs at hok with hpre
  push Not at hpre
  have hpre' : (Nat.beq c4InitPiv.length 15 && natLtB 0 c4InitD0 && checkMatDimsZ 15 15 c4InitW0 &&
      checkMatDimsZ 15 15 c4InitV0 && Nat.beq c4InitColScales.length 15 &&
      c4InitPiv.all (fun idx => natLtB idx c4Facets70.length)) = true := by
    cases h : (Nat.beq c4InitPiv.length 15 && natLtB 0 c4InitD0 && checkMatDimsZ 15 15 c4InitW0 &&
        checkMatDimsZ 15 15 c4InitV0 && Nat.beq c4InitColScales.length 15 &&
        c4InitPiv.all (fun idx => natLtB idx c4Facets70.length))
    · exact absurd (by simp [h]) hpre
    · rfl
  simp only [Bool.and_eq_true, Nat.beq_eq, natLtB_eq] at hpre' hok
  rcases hpre' with ⟨⟨⟨⟨⟨hpiv_len, hD0_pos⟩, hW0_dim⟩, hV0_dim⟩, hsc_len⟩, hpiv_lt⟩
  rcases hok with ⟨hprod_ok, hcols_ok⟩
  have hV0_len : c4InitV0.length = 15 := (checkMatDimsZ_iff.mp hV0_dim).1
  let F0 := c4InitPiv.map (fun idx => (listGetD (zero15, C4FacetDesc.cmi 0 1 0 1) c4Facets70 idx).1)
  have hF0_dim : checkMatDimsZ 15 15 F0 = true := by
    rw [checkMatDimsZ_iff]
    refine ⟨by simp [F0, hpiv_len], fun i hi => ?_⟩
    rw [listGetD_map 0 [] _ c4InitPiv (hpiv_len.symm ▸ hi)]
    have hidx_lt : listGetD 0 c4InitPiv i < c4Facets70.length :=
      natLtB_eq.mp ((list_all_iff_getD 0 _ c4InitPiv).mp hpiv_lt i (hpiv_len.symm ▸ hi))
    have hmem : listGetD (zero15, C4FacetDesc.cmi 0 1 0 1) c4Facets70 (listGetD 0 c4InitPiv i) ∈ c4Facets70 :=
      listGetD_mem _ c4Facets70 hidx_lt
    have hall : ∀ l : List (List Int × C4FacetDesc), checkC4Facets l = true → ∀ q ∈ l, q.1.length = 15 := by
      intro l hl q hq
      induction l with
      | nil => cases hq
      | cons hd tl ih =>
        simp only [checkC4Facets, Bool.and_eq_true] at hl
        rcases List.mem_cons.mp hq with rfl | htl
        · unfold checkC4Facet at hl
          cases h15 : Nat.beq q.1.length 15
          · simp [h15] at hl
          · exact Nat.eq_of_beq_eq_true h15
        · exact ih hl.2 htl
    exact hall c4Facets70 c4Facets70_ok _ hmem
  have hprod := (checkDiagScaleMatZ_sound hprod_ok).2
  have hcols := (natRange_all_iff _ 15).mp hcols_ok
  have hD0R : (0 : ℝ) < (c4InitD0 : ℝ) := Nat.cast_pos.mpr hD0_pos
  refine ⟨fun c => (((listGetD 0 c4InitColScales c.val : Nat) : ℝ) *
      dotReal15 (listGetD [] F0 c.val) x) / (c4InitD0 : ℝ), fun c => ?_, fun r => ?_⟩
  · have hfac_nn : 0 ≤ dotReal15 (listGetD [] F0 c.val) x := by
      have hc_lt : c.val < 15 := hV0_len ▸ c.2
      rw [listGetD_map 0 [] _ c4InitPiv (by rw [hpiv_len]; exact hc_lt)]
      have hidx_lt : listGetD 0 c4InitPiv c.val < c4Facets70.length :=
        natLtB_eq.mp ((list_all_iff_getD 0 _ c4InitPiv).mp hpiv_lt c.val (by rw [hpiv_len]; exact hc_lt))
      exact hx _ (listGetD_mem _ c4Facets70 hidx_lt)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hfac_nn) hD0R.le
  · have hsum_eq :
        (∑ c : Fin c4InitV0.length,
          (((listGetD 0 c4InitColScales c.val : Nat) : ℝ) * dotReal15 (listGetD [] F0 c.val) x / (c4InitD0 : ℝ)) *
            ((listGetD (Int.ofNat 0) (c4InitV0[c]) r.val : Int) : ℝ)) =
        (∑ c : Fin 15,
          ((listGetD (Int.ofNat 0) (listGetD [] c4InitW0 r.val) c.val : Int) : ℝ) *
            dotReal15 (listGetD [] F0 c.val) x) / (c4InitD0 : ℝ) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_bij (fun c _ => (⟨c.val, hV0_len ▸ c.2⟩ : Fin 15))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun c _ => ⟨⟨c.val, hV0_len.symm ▸ c.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun c _ => ?_)
      have hc15 : c.val < 15 := hV0_len ▸ c.2
      have hcc := hcols c.val hc15
      simp only [Bool.and_eq_true] at hcc
      have hcol_eq := (vecEqScaleZ_sound hcc.2).2 r.val
      rw [matColZ, listGetD_map [] (Int.ofNat 0) _ c4InitW0 ((checkMatDimsZ_iff.mp hW0_dim).1.symm ▸ r.2)] at hcol_eq
      have hWrc : ((listGetD (Int.ofNat 0) (listGetD [] c4InitW0 r.val) c.val : Int) : ℝ) =
          ((listGetD 0 c4InitColScales c.val : Nat) : ℝ) *
            ((listGetD (Int.ofNat 0) (listGetD zero15 c4InitV0 c.val) r.val : Int) : ℝ) := by
        exact_mod_cast hcol_eq
      have hV_lhs : ((listGetD (Int.ofNat 0) (c4InitV0[c]) r.val : Int) : ℝ) =
          ((listGetD (Int.ofNat 0) (listGetD zero15 c4InitV0 c.val) r.val : Int) : ℝ) :=
        congrArg (fun row => ((listGetD (Int.ofNat 0) row r.val : Int) : ℝ))
          (listGetD_eq_get zero15 c4InitV0 c).symm
      calc (((listGetD 0 c4InitColScales c.val : Nat) : ℝ) * dotReal15 (listGetD [] F0 c.val) x / (c4InitD0 : ℝ)) *
            ((listGetD (Int.ofNat 0) (c4InitV0[c]) r.val : Int) : ℝ)
          = (((listGetD 0 c4InitColScales c.val : Nat) : ℝ) * dotReal15 (listGetD [] F0 c.val) x * (c4InitD0 : ℝ)⁻¹) *
            ((listGetD (Int.ofNat 0) (listGetD zero15 c4InitV0 c.val) r.val : Int) : ℝ) := by
              rw [div_eq_mul_inv]; congr 1
        _ = (((listGetD 0 c4InitColScales c.val : Nat) : ℝ) *
            ((listGetD (Int.ofNat 0) (listGetD zero15 c4InitV0 c.val) r.val : Int) : ℝ)) *
            dotReal15 (listGetD [] F0 c.val) x * (c4InitD0 : ℝ)⁻¹ := by ring
        _ = ((listGetD (Int.ofNat 0) (listGetD [] c4InitW0 r.val) c.val : Int) : ℝ) *
            dotReal15 (listGetD [] F0 c.val) x * (c4InitD0 : ℝ)⁻¹ := by rw [← hWrc]
    rw [hsum_eq]
    have hswap :
        (∑ c : Fin 15, ((listGetD (Int.ofNat 0) (listGetD [] c4InitW0 r.val) c.val : Int) : ℝ) *
          dotReal15 (listGetD [] F0 c.val) x) =
        ∑ k : Fin 15,
          ((listGetD (Int.ofNat 0) (listGetD [] (matMulZ 15 c4InitW0 F0) r.val) k.val : Int) : ℝ) * x k := by
      unfold dotReal15
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [matMulZ_getD hW0_dim hF0_dim r.2 k.2, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Int.cast_mul]; ring
    rw [hswap]
    have hterm : ∀ k : Fin 15,
        ((listGetD (Int.ofNat 0) (listGetD [] (matMulZ 15 c4InitW0 F0) r.val) k.val : Int) : ℝ) * x k =
          if k = r then (c4InitD0 : ℝ) * x r else 0 := by
      intro k
      rw [hprod r.val r.2 k.val k.2]
      by_cases hkr : k = r
      · subst hkr; simp [k.2]
      · have hne : r.val ≠ k.val := fun h => hkr (Fin.ext h.symm)
        simp [hkr, hne]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [hD0R.ne']

private theorem checkKeptPrefix_sound (vPrev newV : List (List Int)) :
    ∀ (kept : List Nat) (ws : List (List Int)),
      checkKeptPrefix vPrev newV kept ws = true →
      ∀ (idx : Nat), idx < kept.length →
        idx < ws.length ∧
        listGetD 0 kept idx < vPrev.length ∧
        ∀ r : Nat, listGetD (Int.ofNat 0) (listGetD zero15 vPrev (listGetD 0 kept idx)) r =
          listGetD (Int.ofNat 0) (listGetD zero15 ws idx) r
  | [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _ => by simp [checkKeptPrefix] at h
  | j :: js, w :: ws, h, idx, hidx => by
    simp only [checkKeptPrefix, Bool.and_eq_true, natLtB_eq] at h
    cases idx with
    | zero =>
      exact ⟨Nat.zero_lt_succ _, h.1.1, (vecEqZ_sound h.1.2).2⟩
    | succ idx =>
      have ih := checkKeptPrefix_sound vPrev newV js ws h.2 idx (by simpa using hidx)
      exact ⟨Nat.succ_lt_succ ih.1, ih.2.1, ih.2.2⟩

private theorem ddStep_sound {vPrev : List (List Int)} {st : DDStepWit} {x : Fin 15 → ℝ}
    (hv15 : ∀ v ∈ vPrev, v.length = 15)
    (hmeta : checkDDStepMeta c4Facets70 vPrev st = true)
    (hpairs : checkPairWitsChunk c4Facets70 st.facetIdx vPrev st.newV st.pairWits = true)
    (hprev : InConicHull15 vPrev x) (hx : InC4 x) :
    (∀ v ∈ st.newV, v.length = 15) ∧ InConicHull15 st.newV x := by
  classical
  unfold checkDDStepMeta at hmeta
  cases hflt : natLtB st.facetIdx c4Facets70.length
  · simp [hflt] at hmeta
  · simp only [hflt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmeta
    have hfi : st.facetIdx < c4Facets70.length := natLtB_eq.mp hflt
    simp only [Bool.and_eq_true] at hmeta
    rcases hmeta with ⟨⟨⟨hkept_eq, hnew15_b⟩, hpref_ok⟩, hpairs_eq⟩
    have hnew15 : ∀ v ∈ st.newV, v.length = 15 := fun v hv =>
      Nat.eq_of_beq_eq_true (List.all_eq_true.mp hnew15_b v hv)
    refine ⟨hnew15, ?_⟩
    set a := (listGetD (zero15, C4FacetDesc.cmi 0 1 0 1) c4Facets70 st.facetIdx).1
    have ha_len : a.length = 15 := by
      have hmem : listGetD (zero15, C4FacetDesc.cmi 0 1 0 1) c4Facets70 st.facetIdx ∈ c4Facets70 :=
        listGetD_mem _ c4Facets70 hfi
      have hall : ∀ l : List (List Int × C4FacetDesc), checkC4Facets l = true → ∀ q ∈ l, q.1.length = 15 := by
        intro l hl q hq
        induction l with
        | nil => cases hq
        | cons hd tl ih =>
          simp only [checkC4Facets, Bool.and_eq_true] at hl
          rcases List.mem_cons.mp hq with rfl | htl
          · unfold checkC4Facet at hl
            cases h15 : Nat.beq q.1.length 15
            · simp [h15] at hl
            · exact Nat.eq_of_beq_eq_true h15
          · exact ih hl.2 htl
      exact hall c4Facets70 c4Facets70_ok _ hmem
    have hax_nn : 0 ≤ dotReal15 a x := hx _ (listGetD_mem _ c4Facets70 hfi)
    rcases hprev with ⟨w, hw, hx_eq⟩
    let dInt : Fin vPrev.length → Int := fun i => dotInt a (vPrev[i])
    let dR : Fin vPrev.length → ℝ := fun i => (dInt i : ℝ)
    let rayVec : Fin vPrev.length → (Fin 15 → ℝ) :=
      fun i r => ((listGetD (Int.ofNat 0) (vPrev[i]) r.val : Int) : ℝ)
    -- Every `i` with `0 ≤ dInt i` lies in `st.keptIndices`, so `rayVec i ∈ InConicHull15 st.newV`.
    have hkept_in : ∀ i : Fin vPrev.length, 0 ≤ dInt i → InConicHull15 st.newV (rayVec i) := by
      intro i hdi
      have hi_mem : i.val ∈ st.keptIndices := by
        rw [listEqNat_sound hkept_eq]
        have hmem_rng : i.val ∈ natRangeAux 0 vPrev.length := by
          have := listGetD_mem 0 (natRangeAux 0 vPrev.length) (by rw [natRangeAux_length]; exact i.2)
          rwa [natRangeAux_getD 0 vPrev.length i.val i.2, Nat.zero_add] at this
        have hdot_i : listGetD (Int.ofNat 0) (vPrev.map (dotInt a)) i.val = dInt i := by
          rw [listGetD_map zero15 (Int.ofNat 0) (dotInt a) vPrev i.2, listGetD_eq_get zero15 vPrev i]
        rw [List.mem_append]
        by_cases hpos : 0 < dInt i
        · left
          rw [List.mem_filter]
          exact ⟨hmem_rng, by rw [hdot_i]; exact (zPosB_iff _).mpr hpos⟩
        · right
          have hz : dInt i = 0 := by omega
          rw [List.mem_filter]
          refine ⟨hmem_rng, ?_⟩
          rw [hdot_i, hz]; rfl
      rcases List.mem_iff_getElem.mp hi_mem with ⟨pos, hpos_lt, hpos_eq⟩
      have hkp := checkKeptPrefix_sound vPrev st.newV st.keptIndices st.newV hpref_ok pos hpos_lt
      have hget_kept : listGetD 0 st.keptIndices pos = i.val := by
        rw [listGetD_eq_get 0 st.keptIndices ⟨pos, hpos_lt⟩]; exact hpos_eq
      have hvec_eq : rayVec i = fun r => ((listGetD (Int.ofNat 0) (st.newV[pos]'hkp.1) r.val : Int) : ℝ) := by
        funext r
        have h1 := hkp.2.2 r.val
        rw [hget_kept, listGetD_eq_get zero15 vPrev i, listGetD_eq_get zero15 st.newV ⟨pos, hkp.1⟩] at h1
        exact congrArg (Int.cast (R := ℝ)) h1
      rw [hvec_eq]
      exact inConicHull15_ray ⟨pos, hkp.1⟩
    -- Every `(p, l)` with `0 < dInt p` and `dInt l < 0` has `dR p • rayVec l + (-dR l) • rayVec p ∈ InConicHull15 st.newV`.
    have hpair_in : ∀ (p l : Fin vPrev.length), 0 < dInt p → dInt l < 0 →
        InConicHull15 st.newV (dR p • rayVec l + (-dR l) • rayVec p) := by
      intro p l hdp hdl
      have hmem_p : p.val ∈ (natRangeAux 0 vPrev.length).filter
          (fun j => zPosB (listGetD (Int.ofNat 0) (vPrev.map (dotInt a)) j)) := by
        rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · have := listGetD_mem 0 (natRangeAux 0 vPrev.length) (by rw [natRangeAux_length]; exact p.2)
          rwa [natRangeAux_getD 0 vPrev.length p.val p.2, Nat.zero_add] at this
        · rw [listGetD_map zero15 (Int.ofNat 0) (dotInt a) vPrev p.2, listGetD_eq_get zero15 vPrev p]
          exact (zPosB_iff _).mpr hdp
      have hmem_l : l.val ∈ (natRangeAux 0 vPrev.length).filter
          (fun j => zNegB (listGetD (Int.ofNat 0) (vPrev.map (dotInt a)) j)) := by
        rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · have := listGetD_mem 0 (natRangeAux 0 vPrev.length) (by rw [natRangeAux_length]; exact l.2)
          rwa [natRangeAux_getD 0 vPrev.length l.val l.2, Nat.zero_add] at this
        · rw [listGetD_map zero15 (Int.ofNat 0) (dotInt a) vPrev l.2, listGetD_eq_get zero15 vPrev l]
          exact (zNegB_iff _).mpr hdl
      have hmem_pair : (p.val, l.val) ∈ st.pairWits.map (fun pw => (pw.1, pw.2.1)) := by
        rw [listEqNatPair_sound hpairs_eq]
        unfold expectedDDPairsAux
        rw [List.mem_flatMap]
        exact ⟨p.val, hmem_p, List.mem_map.mpr ⟨l.val, hmem_l, rfl⟩⟩
      rcases List.mem_map.mp hmem_pair with ⟨⟨j, l', sc, terms⟩, hpw_mem, hjl⟩
      rcases Prod.mk.inj hjl with ⟨rfl, rfl⟩
      have hpw_ok : checkPairWit a vPrev st.newV (p.val, l.val, sc, terms) = true :=
        List.all_eq_true.mp hpairs _ hpw_mem
      unfold checkPairWit at hpw_ok
      dsimp only at hpw_ok
      split_ifs at hpw_ok with h1 h2
      have hsc_pos : 0 < sc := by
        cases h : (natLtB p.val vPrev.length && natLtB l.val vPrev.length && natLtB 0 sc)
        · exact absurd (by simp [h]) h1
        · simp only [Bool.and_eq_true, natLtB_eq] at h; exact h.2
      simp only [Bool.and_eq_true] at hpw_ok
      have hlc := vecLinCombAux_sound st.newV hnew15 terms zero15 rfl hpw_ok.1
      have heq_vec := (vecEqZ_sound hpw_ok.2).2
      have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc_pos
      have hlin : InConicHull15 st.newV (fun r =>
          (sc : ℝ) * (dR p * rayVec l r + (-dR l) * rayVec p r)) := by
        have hfn : (fun r : Fin 15 => (sc : ℝ) * (dR p * rayVec l r + (-dR l) * rayVec p r)) =
            (fun r : Fin 15 =>
              ((listGetD (Int.ofNat 0) (vecLinCombAux st.newV zero15 terms).2 r.val : Int) : ℝ) -
              ((listGetD (Int.ofNat 0) zero15 r.val : Int) : ℝ)) := by
          funext r
          have h0z : listGetD (Int.ofNat 0) zero15 r.val = 0 := by fin_cases r <;> rfl
          rw [h0z, Int.cast_zero, sub_zero, ← heq_vec r.val]
          have hvp_len : (listGetD zero15 vPrev p.val).length = 15 := hv15 _ (listGetD_mem zero15 vPrev p.2)
          have hvl_len : (listGetD zero15 vPrev l.val).length = 15 := hv15 _ (listGetD_mem zero15 vPrev l.2)
          rw [vecScaleZ_getD, vecAddZ_getD (by rw [vecScaleZ_length, vecScaleZ_length, hvl_len, hvp_len]),
              vecScaleZ_getD, vecScaleZ_getD,
              listGetD_eq_get zero15 vPrev p, listGetD_eq_get zero15 vPrev l]
          simp only [Int.cast_mul, Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast,
            show ((Int.neg (dotInt a vPrev[l]) : Int) : ℝ) = -(dInt l : ℝ) from Int.cast_neg _]
          rfl
        rw [hfn]; exact hlc.2
      have hres := inConicHull15_smul (inv_nonneg.mpr hscR.le) hlin
      have hfn2 : ((sc : ℝ)⁻¹ • fun r : Fin 15 => (sc : ℝ) * (dR p * rayVec l r + (-dR l) * rayVec p r)) =
          dR p • rayVec l + (-dR l) • rayVec p := by
        funext r; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; field_simp [hscR.ne']
      rwa [hfn2] at hres
    -- Partition `Fin vPrev.length` into `P, Z, N` and apply the exact `Psum / Nsum` decomposition!
    let P : Finset (Fin vPrev.length) := Finset.univ.filter fun i => 0 < dInt i
    let Z : Finset (Fin vPrev.length) := Finset.univ.filter fun i => dInt i = 0
    let N : Finset (Fin vPrev.length) := Finset.univ.filter fun i => dInt i < 0
    have hdot_x : dotReal15 a x = ∑ i : Fin vPrev.length, w i * dR i := by
      unfold dotReal15
      simp_rw [hx_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdi_eq : dR i = ∑ r : Fin 15, ((listGetD (Int.ofNat 0) a r.val : Int) : ℝ) * rayVec i r := by
        dsimp only [dR, dInt, rayVec, Fin.getElem_fin]
        rw [dotInt_eq_sum ha_len (hv15 _ (List.getElem_mem i.2)), Int.cast_sum]
        refine Finset.sum_congr rfl fun r _ => by simp only [Int.cast_mul]
      rw [hdi_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    let Psum : ℝ := ∑ p ∈ P, w p * dR p
    let Nsum : ℝ := ∑ l ∈ N, w l * (-dR l)
    have hPsum_nn : 0 ≤ Psum := Finset.sum_nonneg fun p hp => by
      have hgt : 0 < dInt p := (Finset.mem_filter.mp hp).2
      have hneg : -dInt p < 0 := by omega
      have hpos : (0 : ℝ) ≤ dR p := by
        have : ((-dInt p : ℤ) : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
        simp only [Int.cast_neg] at this
        linarith
      exact mul_nonneg (hw p) hpos
    have hNsum_nn : 0 ≤ Nsum := Finset.sum_nonneg fun l hl => by
      have hlt : dInt l < 0 := (Finset.mem_filter.mp hl).2
      have hpos : (0 : ℝ) ≤ -dR l := by
        have : (dInt l : ℝ) < 0 := Int.cast_lt_zero.mpr hlt
        linarith
      exact mul_nonneg (hw l) hpos
    have hpart : ∀ (f : Fin vPrev.length → ℝ),
        ∑ i : Fin vPrev.length, f i = (∑ p ∈ P, f p) + (∑ z ∈ Z, f z) + (∑ l ∈ N, f l) := by
      intro f
      have hPZ : Disjoint P Z := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hPZN : Disjoint (P ∪ Z) N := Finset.disjoint_left.mpr fun i h1 h2 => by
        rcases Finset.mem_union.mp h1 with hP | hZ
        · have := (Finset.mem_filter.mp hP).2; have := (Finset.mem_filter.mp h2).2; omega
        · have := (Finset.mem_filter.mp hZ).2; have := (Finset.mem_filter.mp h2).2; omega
      have huniv : P ∪ Z ∪ N = Finset.univ := by
        ext i; simp only [P, Z, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [← huniv, Finset.sum_union hPZN, Finset.sum_union hPZ]
    have hPN_diff : Psum - Nsum = dotReal15 a x := by
      rw [hdot_x, hpart]
      have hZ0 : ∑ z ∈ Z, w z * dR z = 0 := Finset.sum_eq_zero fun z hz => by
        have := (Finset.mem_filter.mp hz).2
        simp [dR, this]
      have hNneg : ∑ l ∈ N, w l * dR l = -Nsum := by
        dsimp only [Nsum]; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hZ0, hNneg]; ring
    have hx_split : x = (∑ p ∈ P, w p • rayVec p) + (∑ z ∈ Z, w z • rayVec z) + (∑ l ∈ N, w l • rayVec l) := by
      funext r
      rw [hx_eq r, hpart (fun i => w i * rayVec i r)]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hN0 : Nsum = 0
    · have hwN0 : ∀ l ∈ N, w l = 0 := by
        intro l hl
        have hterm0 : w l * (-dR l) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k hk => by
            have hlt : dInt k < 0 := (Finset.mem_filter.mp hk).2
            have : (0 : ℝ) ≤ -dR k := by have : (dInt k : ℝ) < 0 := Int.cast_lt_zero.mpr hlt; linarith
            exact mul_nonneg (hw k) this).mp hN0 l hl
        have hdl_pos : (0 : ℝ) < -dR l := by
          have : (dInt l : ℝ) < 0 := Int.cast_lt_zero.mpr (Finset.mem_filter.mp hl).2
          linarith
        exact (mul_eq_zero.mp hterm0).resolve_right hdl_pos.ne'
      have hNvec0 : ∑ l ∈ N, w l • rayVec l = 0 := Finset.sum_eq_zero fun l hl => by rw [hwN0 l hl, zero_smul]
      rw [hx_split, hNvec0, add_zero]
      exact inConicHull15_add
        (inConicHull15_sum P _ fun p hp => inConicHull15_smul (hw p) (hkept_in p (le_of_lt (Finset.mem_filter.mp hp).2)))
        (inConicHull15_sum Z _ fun z hz => inConicHull15_smul (hw z) (hkept_in z (le_of_eq (Finset.mem_filter.mp hz).2.symm)))
    · have hNpos : 0 < Nsum := lt_of_le_of_ne hNsum_nn (Ne.symm hN0)
      have hPpos : 0 < Psum := by linarith
      have hrem_nn : 0 ≤ (Psum - Nsum) / Psum := div_nonneg (by linarith) hPpos.le
      have hdecom : x =
          (∑ z ∈ Z, w z • rayVec z) +
          ((Psum - Nsum) / Psum) • (∑ p ∈ P, w p • rayVec p) +
          ∑ p ∈ P, ∑ l ∈ N, (w p * w l / Psum) • (dR p • rayVec l + (-dR l) • rayVec p) := by
        rw [hx_split]
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        have hdouble :
            ∑ p ∈ P, ∑ l ∈ N, (w p * w l / Psum) * (dR p * rayVec l r + -dR l * rayVec p r) =
            (∑ l ∈ N, w l * rayVec l r) + (Nsum / Psum) * (∑ p ∈ P, w p * rayVec p r) := by
          have hsplit : ∀ p ∈ P,
              ∑ l ∈ N, (w p * w l / Psum) * (dR p * rayVec l r + -dR l * rayVec p r) =
              (w p * dR p / Psum) * (∑ l ∈ N, w l * rayVec l r) +
              (Nsum / Psum) * (w p * rayVec p r) := by
            intro p _
            have h1 : ∑ l ∈ N, (w p * w l / Psum) * (dR p * rayVec l r + -dR l * rayVec p r) =
                (∑ l ∈ N, (w p * dR p / Psum) * (w l * rayVec l r)) +
                (∑ l ∈ N, (w l * (-dR l)) * (w p * rayVec p r / Psum)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => by ring
            rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
            dsimp only [Nsum]; ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          have hPsum_div : ∑ p ∈ P, w p * dR p / Psum = 1 := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul]
            exact mul_inv_cancel₀ hPpos.ne'
          rw [hPsum_div, one_mul]
        rw [hdouble]
        field_simp [hPpos.ne']
        ring
      rw [hdecom]
      refine inConicHull15_add (inConicHull15_add ?_ ?_) ?_
      · exact inConicHull15_sum Z _ fun z hz =>
          inConicHull15_smul (hw z) (hkept_in z (le_of_eq (Finset.mem_filter.mp hz).2.symm))
      · exact inConicHull15_smul hrem_nn (inConicHull15_sum P _ fun p hp =>
          inConicHull15_smul (hw p) (hkept_in p (le_of_lt (Finset.mem_filter.mp hp).2)))
      · exact inConicHull15_sum P _ fun p hp =>
          inConicHull15_sum N _ fun l hl =>
            inConicHull15_smul (div_nonneg (mul_nonneg (hw p) (hw l)) hPpos.le)
              (hpair_in p l (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hl).2)

/-- The `k`-th extreme ray of `C_4` (`k : Fin 46`) evaluated at visible subset `r : Fin 15`. -/
noncomputable def c4RayNat (k : Fin 46) (r : Fin 15) : Nat :=
  listGetD 0 (listGetD { ray := [], lam := 0, sizes := [], nv := 0, W := [], cuts := [] } c4GraphWits46 k.val).ray r.val

/-- Every vector in `C_4` lies in the conic hull of the 46 extreme rays (`c4GraphWits46`). -/
theorem c4_subset_conicHull_46 {x : Fin 15 → ℝ} (hx : InC4 x) :
    ∃ w : Fin 46 → ℝ, (∀ k, 0 ≤ w k) ∧
      ∀ r : Fin 15, x r = ∑ k : Fin 46, w k * (c4RayNat k r : ℝ) := by
  classical
  have hv0 : ∀ v ∈ c4InitV0, v.length = 15 := by
    have hok := c4Init_ok
    unfold checkC4Init at hok
    split_ifs at hok with hpre
    have hV0 : checkMatDimsZ 15 15 c4InitV0 = true := by
      cases h : checkMatDimsZ 15 15 c4InitV0
      · exact absurd (by simp [h]) hpre
      · rfl
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
    have hdm := checkMatDimsZ_iff.mp hV0
    have h1 := hdm.2 i (hdm.1 ▸ hi)
    rwa [listGetD_eq_get [] c4InitV0 ⟨i, hi⟩] at h1
  have h0 : InConicHull15 c4InitV0 x := c4Init_sound hx
  have s0  := ddStep_sound hv0   c4DDStep_0_meta_ok  c4DDStep_0_pairs_ok  h0    hx
  have s1  := ddStep_sound s0.1  c4DDStep_1_meta_ok  c4DDStep_1_pairs_ok  s0.2  hx
  have s2  := ddStep_sound s1.1  c4DDStep_2_meta_ok  c4DDStep_2_pairs_ok  s1.2  hx
  have s3  := ddStep_sound s2.1  c4DDStep_3_meta_ok  c4DDStep_3_pairs_ok  s2.2  hx
  have s4  := ddStep_sound s3.1  c4DDStep_4_meta_ok  c4DDStep_4_pairs_ok  s3.2  hx
  have s5  := ddStep_sound s4.1  c4DDStep_5_meta_ok  c4DDStep_5_pairs_ok  s4.2  hx
  have s6  := ddStep_sound s5.1  c4DDStep_6_meta_ok  c4DDStep_6_pairs_ok  s5.2  hx
  have s7  := ddStep_sound s6.1  c4DDStep_7_meta_ok  c4DDStep_7_pairs_ok  s6.2  hx
  have s8  := ddStep_sound s7.1  c4DDStep_8_meta_ok  c4DDStep_8_pairs_ok  s7.2  hx
  have s9  := ddStep_sound s8.1  c4DDStep_9_meta_ok  c4DDStep_9_pairs_ok  s8.2  hx
  have s10 := ddStep_sound s9.1  c4DDStep_10_meta_ok c4DDStep_10_pairs_ok s9.2  hx
  have s11 := ddStep_sound s10.1 c4DDStep_11_meta_ok c4DDStep_11_pairs_ok s10.2 hx
  have s12 := ddStep_sound s11.1 c4DDStep_12_meta_ok c4DDStep_12_pairs_ok s11.2 hx
  have s13 := ddStep_sound s12.1 c4DDStep_13_meta_ok c4DDStep_13_pairs_ok s12.2 hx
  have s14 := ddStep_sound s13.1 c4DDStep_14_meta_ok c4DDStep_14_pairs_ok s13.2 hx
  have s15 := ddStep_sound s14.1 c4DDStep_15_meta_ok c4DDStep_15_pairs_ok s14.2 hx
  have s16 := ddStep_sound s15.1 c4DDStep_16_meta_ok c4DDStep_16_pairs_ok s15.2 hx
  have s17 := ddStep_sound s16.1 c4DDStep_17_meta_ok c4DDStep_17_pairs_ok s16.2 hx
  have s18 := ddStep_sound s17.1 c4DDStep_18_meta_ok c4DDStep_18_pairs_ok s17.2 hx
  have s19 := ddStep_sound s18.1 c4DDStep_19_meta_ok c4DDStep_19_pairs_ok s18.2 hx
  have s20 := ddStep_sound s19.1 c4DDStep_20_meta_ok c4DDStep_20_pairs_ok s19.2 hx
  have s21 := ddStep_sound s20.1 c4DDStep_21_meta_ok c4DDStep_21_pairs_ok s20.2 hx
  have s22 := ddStep_sound s21.1 c4DDStep_22_meta_ok c4DDStep_22_pairs_ok s21.2 hx
  have s23 := ddStep_sound s22.1 c4DDStep_23_meta_ok c4DDStep_23_pairs_ok s22.2 hx
  have s24 := ddStep_sound s23.1 c4DDStep_24_meta_ok c4DDStep_24_pairs_ok s23.2 hx
  have s25 := ddStep_sound s24.1 c4DDStep_25_meta_ok c4DDStep_25_pairs_ok s24.2 hx
  have s26 := ddStep_sound s25.1 c4DDStep_26_meta_ok c4DDStep_26_pairs_ok s25.2 hx
  have s27 := ddStep_sound s26.1 c4DDStep_27_meta_ok c4DDStep_27_pairs_ok s26.2 hx
  have s28 := ddStep_sound s27.1 c4DDStep_28_meta_ok c4DDStep_28_pairs_ok s27.2 hx
  have s29 := ddStep_sound s28.1 c4DDStep_29_meta_ok c4DDStep_29_pairs_ok s28.2 hx
  have s30 := ddStep_sound s29.1 c4DDStep_30_meta_ok c4DDStep_30_pairs_ok s29.2 hx
  have s31 := ddStep_sound s30.1 c4DDStep_31_meta_ok c4DDStep_31_pairs_ok s30.2 hx
  have s32 := ddStep_sound s31.1 c4DDStep_32_meta_ok c4DDStep_32_pairs_ok s31.2 hx
  have s33 := ddStep_sound s32.1 c4DDStep_33_meta_ok c4DDStep_33_pairs_ok s32.2 hx
  have s34 := ddStep_sound s33.1 c4DDStep_34_meta_ok c4DDStep_34_pairs_ok s33.2 hx
  have s35 := ddStep_sound s34.1 c4DDStep_35_meta_ok c4DDStep_35_pairs_ok s34.2 hx
  have s36 := ddStep_sound s35.1 c4DDStep_36_meta_ok c4DDStep_36_pairs_ok s35.2 hx
  have s37 := ddStep_sound s36.1 c4DDStep_37_meta_ok c4DDStep_37_pairs_ok s36.2 hx
  have s38 := ddStep_sound s37.1 c4DDStep_38_meta_ok c4DDStep_38_pairs_ok s37.2 hx
  have s39 := ddStep_sound s38.1 c4DDStep_39_meta_ok c4DDStep_39_pairs_ok s38.2 hx
  have s40 := ddStep_sound s39.1 c4DDStep_40_meta_ok c4DDStep_40_pairs_ok s39.2 hx
  have s41 := ddStep_sound s40.1 c4DDStep_41_meta_ok c4DDStep_41_pairs_ok s40.2 hx
  have s42 := ddStep_sound s41.1 c4DDStep_42_meta_ok c4DDStep_42_pairs_ok s41.2 hx
  have s43 := ddStep_sound s42.1 c4DDStep_43_meta_ok c4DDStep_43_pairs_ok s42.2 hx
  have s44 := ddStep_sound s43.1 c4DDStep_44_meta_ok c4DDStep_44_pairs_ok s43.2 hx
  have s45 := ddStep_sound s44.1 c4DDStep_45_meta_ok c4DDStep_45_pairs_ok s44.2 hx
  have s46 := ddStep_sound s45.1 c4DDStep_46_meta_ok c4DDStep_46_pairs_ok s45.2 hx
  have s47 := ddStep_sound s46.1 c4DDStep_47_meta_ok c4DDStep_47_pairs_ok s46.2 hx
  have s48 := ddStep_sound s47.1 c4DDStep_48_meta_ok c4DDStep_48_pairs_ok s47.2 hx
  have s49 := ddStep_sound s48.1 c4DDStep_49_meta_ok c4DDStep_49_pairs_ok s48.2 hx
  have s50 := ddStep_sound s49.1 c4DDStep_50_meta_ok c4DDStep_50_pairs_ok s49.2 hx
  have s51 := ddStep_sound s50.1 c4DDStep_51_meta_ok c4DDStep_51_pairs_ok s50.2 hx
  have s52 := ddStep_sound s51.1 c4DDStep_52_meta_ok c4DDStep_52_pairs_ok s51.2 hx
  have s53 := ddStep_sound s52.1 c4DDStep_53_meta_ok c4DDStep_53_pairs_ok s52.2 hx
  have s54 := ddStep_sound s53.1 c4DDStep_54_meta_ok c4DDStep_54_pairs_ok s53.2 hx
  -- Map `c4DDStep_54.newV` to `c4GraphWits46` via `c4FinalMap_ok`.
  have hfm := c4FinalMap_ok
  unfold checkC4FinalMap at hfm
  split_ifs at hfm with hdim
  have hdim' : c4DDStep_54.newV.length = 46 ∧ c4FinalMap.length = 46 ∧ c4GraphWits46.length = 46 := by
    cases h : (Nat.beq c4DDStep_54.newV.length 46 && Nat.beq c4FinalMap.length 46 && Nat.beq c4GraphWits46.length 46)
    · exact absurd (by simp [h]) hdim
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
  have hall := (natRange_all_iff _ 46).mp hfm
  rcases s54.2 with ⟨wFin, hwFin, hxFin⟩
  have hm_lt : ∀ i : Fin c4DDStep_54.newV.length, listGetD 99 c4FinalMap i.val < 46 := by
    intro i
    have hi := hall i.val (hdim'.1 ▸ i.2)
    dsimp only at hi
    split_ifs at hi with hlt
    cases h : natLtB (listGetD 99 c4FinalMap i.val) 46
    · exact absurd (by simp [h]) hlt
    · exact natLtB_eq.mp h
  let mapIdx : Fin c4DDStep_54.newV.length → Fin 46 := fun i => ⟨listGetD 99 c4FinalMap i.val, hm_lt i⟩
  refine ⟨fun k => ∑ i ∈ Finset.univ.filter (fun i => mapIdx i = k), wFin i,
    fun k => Finset.sum_nonneg fun i _ => hwFin i, fun r => ?_⟩
  rw [hxFin r]
  have hray_eq : ∀ i : Fin c4DDStep_54.newV.length,
      ((listGetD (Int.ofNat 0) (c4DDStep_54.newV[i]) r.val : Int) : ℝ) = (c4RayNat (mapIdx i) r : ℝ) := by
    intro i
    have hi := hall i.val (hdim'.1 ▸ i.2)
    have hlt_b : natLtB (listGetD 99 c4FinalMap i.val) 46 = true := natLtB_eq.mpr (hm_lt i)
    simp only [hlt_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hi
    have heq := (vecEqZ_sound hi).2 r.val
    rw [listGetD_eq_get zero15 c4DDStep_54.newV i] at heq
    set w0 := listGetD { ray := [], lam := 0, sizes := [], nv := 0, W := [], cuts := [] } c4GraphWits46 (mapIdx i).val
    have hw0_len : w0.ray.length = 15 := by
      have hmem : w0 ∈ c4GraphWits46 := listGetD_mem _ c4GraphWits46 (by rw [hdim'.2.2]; exact (mapIdx i).2)
      have hg : ∀ l : List C4GraphWit, checkC4GraphWits l = true → ∀ q ∈ l, q.ray.length = 15 := by
        intro l hl q hq
        induction l with
        | nil => cases hq
        | cons hd tl ih =>
          simp only [checkC4GraphWits, Bool.and_eq_true] at hl
          rcases List.mem_cons.mp hq with rfl | htl
          · simp only [checkC4GraphWit, Bool.and_eq_true, Nat.beq_eq] at hl; exact hl.1.1.1.1.1.1
          · exact ih hl.2 htl
      exact hg c4GraphWits46 c4GraphWits46_ok w0 hmem
    rw [listGetD_map 0 (Int.ofNat 0) Int.ofNat w0.ray (hw0_len.symm ▸ r.2)] at heq
    rw [heq]; rfl
  simp_rw [hray_eq]
  have hgrp : ∑ i : Fin c4DDStep_54.newV.length, wFin i * (c4RayNat (mapIdx i) r : ℝ) =
      ∑ k : Fin 46, ∑ i ∈ Finset.univ.filter (fun i => mapIdx i = k), wFin i * (c4RayNat k r : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := mapIdx) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hgrp]
  refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm

end DoubleDescriptionSoundness

/-! ## 4. Unimodular 5-Party `Z_d`-Graph States for All `d ≥ 2` and M1 Proposition 6 -/

section GraphStateRealizations

private theorem mkOwnersAux_length (p : Nat) (sizes : List Nat) :
    (mkOwnersAux p sizes).length = sumNatList sizes := by
  induction sizes generalizing p with
  | nil => rfl
  | cons s rest ih =>
    simp [mkOwnersAux, sumNatList, ih]

private theorem mkOwnersAux_getD (sizes : List Nat) (h5 : sizes.length = 5)
    (p : Fin 5) (j : Nat) (hj : j < listGetD 0 sizes p.val) :
    listGetD 99 (mkOwnersAux 0 sizes)
      ((∑ q : Fin 5, if q.val < p.val then listGetD 0 sizes q.val else 0) + j) = p.val := by
  rcases sizes with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | _⟩⟩⟩⟩⟩ <;> simp at h5
  fin_cases p
  · dsimp only at hj ⊢
    have hsum : (∑ q : Fin 5, if q.val < 0 then listGetD 0 [s0, s1, s2, s3, s4] q.val else 0) = 0 := by
      simp
    rw [hsum, zero_add]
    simp only [listGetD] at hj ⊢
    simp only [mkOwnersAux]
    rw [listGetD_append_left 99 _ _ (by simpa using hj), listGetD_replicate 99 0 s0 hj]
  · dsimp only at hj ⊢
    have hsum : (∑ q : Fin 5, if q.val < 1 then listGetD 0 [s0, s1, s2, s3, s4] q.val else 0) = s0 := by
      simp [listGetD]
    rw [hsum]
    simp only [listGetD] at hj ⊢
    simp only [mkOwnersAux]
    rw [listGetD_append_right 99 (List.replicate s0 0) _ (by simp),
        List.length_replicate, Nat.add_sub_cancel_left,
        listGetD_append_left 99 _ _ (by simpa using hj), listGetD_replicate 99 1 s1 hj]
  · dsimp only at hj ⊢
    have hsum : (∑ q : Fin 5, if q.val < 2 then listGetD 0 [s0, s1, s2, s3, s4] q.val else 0) = s0 + s1 := by
      simp [Fin.sum_univ_five, listGetD]
    rw [hsum]
    simp only [listGetD] at hj ⊢
    simp only [mkOwnersAux]
    rw [listGetD_append_right 99 (List.replicate s0 0) _ (by simp; omega),
        List.length_replicate, show s0 + s1 + j - s0 = s1 + j by omega,
        listGetD_append_right 99 (List.replicate s1 1) _ (by simp),
        List.length_replicate, Nat.add_sub_cancel_left,
        listGetD_append_left 99 _ _ (by simpa using hj), listGetD_replicate 99 2 s2 hj]
  · dsimp only at hj ⊢
    have hsum : (∑ q : Fin 5, if q.val < 3 then listGetD 0 [s0, s1, s2, s3, s4] q.val else 0) = s0 + s1 + s2 := by
      simp [Fin.sum_univ_five, listGetD]
    rw [hsum]
    simp only [listGetD] at hj ⊢
    simp only [mkOwnersAux]
    rw [listGetD_append_right 99 (List.replicate s0 0) _ (by simp; omega),
        List.length_replicate, show s0 + s1 + s2 + j - s0 = s1 + s2 + j by omega,
        listGetD_append_right 99 (List.replicate s1 1) _ (by simp; omega),
        List.length_replicate, show s1 + s2 + j - s1 = s2 + j by omega,
        listGetD_append_right 99 (List.replicate s2 2) _ (by simp),
        List.length_replicate, Nat.add_sub_cancel_left,
        listGetD_append_left 99 _ _ (by simpa using hj), listGetD_replicate 99 3 s3 hj]
  · dsimp only at hj ⊢
    have hsum : (∑ q : Fin 5, if q.val < 4 then listGetD 0 [s0, s1, s2, s3, s4] q.val else 0) = s0 + s1 + s2 + s3 := by
      simp [Fin.sum_univ_five, listGetD]
    rw [hsum]
    simp only [listGetD] at hj ⊢
    simp only [mkOwnersAux]
    rw [listGetD_append_right 99 (List.replicate s0 0) _ (by simp; omega),
        List.length_replicate, show s0 + s1 + s2 + s3 + j - s0 = s1 + s2 + s3 + j by omega,
        listGetD_append_right 99 (List.replicate s1 1) _ (by simp; omega),
        List.length_replicate, show s1 + s2 + s3 + j - s1 = s2 + s3 + j by omega,
        listGetD_append_right 99 (List.replicate s2 2) _ (by simp; omega),
        List.length_replicate, show s2 + s3 + j - s2 = s3 + j by omega,
        listGetD_append_right 99 (List.replicate s3 3) _ (by simp),
        List.length_replicate, Nat.add_sub_cancel_left,
        listGetD_append_left 99 _ _ (by simpa using hj), listGetD_replicate 99 4 s4 hj]

theorem sumNatList_eq_fin5 (sizes : List Nat) (h5 : sizes.length = 5) :
    ∑ p : Fin 5, listGetD 0 sizes p.val = sumNatList sizes := by
  rcases sizes with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | _⟩⟩⟩⟩⟩
  · simp at h5
  · simp at h5
  · simp at h5
  · simp at h5
  · simp at h5
  · simp only [Fin.sum_univ_five, listGetD, sumNatList]
    change s0 + s1 + s2 + s3 + s4 = s0 + (s1 + (s2 + (s3 + (s4 + 0))))
    omega
  · simp at h5

private theorem splitMaskVerts_go_spec (m : Nat) :
    ∀ (v0 : Nat) (owners : List Nat),
      let res := splitMaskVerts.go m v0 owners
      res.1.length + res.2.length = owners.length ∧
      (∀ x ∈ res.1, v0 ≤ x ∧ x < v0 + owners.length ∧
        let p := listGetD 99 owners (x - v0)
        p < 4 ∧ (m / pow25 p) % 2 = 1) ∧
      (∀ y ∈ res.2, v0 ≤ y ∧ y < v0 + owners.length ∧
        let p := listGetD 99 owners (y - v0)
        ¬ (p < 4 ∧ (m / pow25 p) % 2 = 1)) ∧
      res.1.Nodup ∧ res.2.Nodup ∧
      (∀ v, v0 ≤ v → v < v0 + owners.length → v ∈ res.1 ∨ v ∈ res.2) := by
  intro v0 owners
  induction owners generalizing v0 with
  | nil => simp [splitMaskVerts.go]
  | cons p ps ih =>
    have hrec := ih (Nat.add v0 1)
    dsimp only at hrec
    simp only [splitMaskVerts.go]
    set res := splitMaskVerts.go m (Nat.add v0 1) ps
    have hadd1 : Nat.add v0 1 = v0 + 1 := rfl
    split_ifs with hcond
    · simp only [Bool.and_eq_true, natLtB_eq, Nat.beq_eq] at hcond
      refine ⟨by simp; omega, ?_, ?_, ?_, hrec.2.2.2.2.1, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨le_refl _, by simp, ?_⟩
          simp only [Nat.sub_self, listGetD]
          exact hcond
        · rcases hrec.2.1 x hx' with ⟨hlo, hhi, hp'⟩
          have hne : x - v0 = (x - (v0 + 1)) + 1 := by omega
          refine ⟨by omega, by simp; omega, ?_⟩
          simpa [hne, listGetD, hadd1] using hp'
      · intro y hy
        rcases hrec.2.2.1 y hy with ⟨hlo, hhi, hp'⟩
        have hne : y - v0 = (y - (v0 + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_⟩
        simpa [hne, listGetD, hadd1] using hp'
      · rw [List.nodup_cons]
        exact ⟨fun hmem => by have := (hrec.2.1 v0 hmem).1; omega, hrec.2.2.2.1⟩
      · intro v hv1 hv2
        by_cases hveq : v = v0
        · subst hveq; exact Or.inl (List.mem_cons_self ..)
        · rcases hrec.2.2.2.2.2 v (by omega) (by simp at hv2; omega) with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
    · have hnot : ¬ (p < 4 ∧ (m / pow25 p) % 2 = 1) := by
        intro hc
        have ht : (natLtB p 4 && Nat.beq (Nat.mod (Nat.div m (pow25 p)) 2) 1) = true := by
          rw [Bool.and_eq_true, natLtB_eq, Nat.beq_eq]
          exact ⟨hc.1, hc.2⟩
        exact hcond ht
      refine ⟨by simp; omega, ?_, ?_, hrec.2.2.2.1, ?_, ?_⟩
      · intro x hx
        rcases hrec.2.1 x hx with ⟨hlo, hhi, hp'⟩
        have hne : x - v0 = (x - (v0 + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_⟩
        simpa [hne, listGetD, hadd1] using hp'
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · refine ⟨le_refl _, by simp, ?_⟩
          simpa [Nat.sub_self, listGetD] using hnot
        · rcases hrec.2.2.1 y hy' with ⟨hlo, hhi, hp'⟩
          have hne : y - v0 = (y - (v0 + 1)) + 1 := by omega
          refine ⟨by omega, by simp; omega, ?_⟩
          simpa [hne, listGetD, hadd1] using hp'
      · rw [List.nodup_cons]
        exact ⟨fun hmem => by have := (hrec.2.2.1 v0 hmem).1; omega, hrec.2.2.2.2.1⟩
      · intro v hv1 hv2
        by_cases hveq : v = v0
        · subst hveq; exact Or.inr (List.mem_cons_self ..)
        · rcases hrec.2.2.2.2.2 v (by omega) (by simp at hv2; omega) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)

/-- Integer matrix `M` (`nr × nc`) acting as an additive hom `(Fin nc → ZMod d) →+ (Fin nr → ZMod d)`. -/
private def matModHom (d nr nc : ℕ) (M : List (List Int)) :
    (Fin nc → ZMod d) →+ (Fin nr → ZMod d) where
  toFun x i := ∑ j : Fin nc, ((listGetD (Int.ofNat 0) (listGetD [] M i.val) j.val : ℤ) : ZMod d) * x j
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]

private theorem matModHom_comp {d nr nk nc : ℕ} {A B : List (List Int)}
    (hA : checkMatDimsZ nr nk A = true) (hB : checkMatDimsZ nk nc B = true) :
    (matModHom d nr nk A).comp (matModHom d nk nc B) = matModHom d nr nc (matMulZ nc A B) := by
  apply AddMonoidHom.ext; intro x; funext i
  simp only [AddMonoidHom.comp_apply, matModHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matMulZ_getD hA hB i.2 j.2, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Int.cast_mul]; ring

private theorem matModHom_diagOne {d nr nc t : ℕ} {M : List (List Int)}
    (h : checkDiagScaleMatZ nr nc t (Int.ofNat 1) M = true) (x : Fin nc → ZMod d) (i : Fin nr) :
    matModHom d nr nc M x i =
      if hi : i.val < t ∧ i.val < nc then x ⟨i.val, hi.2⟩ else 0 := by
  have hm := (checkDiagScaleMatZ_sound h).2
  simp only [matModHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases hi : i.val < t ∧ i.val < nc
  · simp only [hi]
    rw [Finset.sum_eq_single ⟨i.val, hi.2⟩]
    · rw [hm i.val i.2 i.val hi.2]; simp [hi.1]
    · intro j _ hji
      rw [hm i.val i.2 j.val j.2]
      have hne : i.val ≠ j.val := fun h' => hji (Fin.ext h'.symm)
      simp [hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · simp only [hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hm i.val i.2 j.val j.2]
    have hnot : ¬ (i.val = j.val ∧ i.val < t) := by
      rintro ⟨hEq, hlt⟩; exact hi ⟨hlt, hEq ▸ j.2⟩
    simp [hnot]

private theorem matModHom_id {d n : ℕ} {M : List (List Int)}
    (h : checkDiagScaleMatZ n n n (Int.ofNat 1) M = true) :
    matModHom d n n M = AddMonoidHom.id (Fin n → ZMod d) := by
  apply AddMonoidHom.ext; intro x; funext i
  rw [matModHom_diagOne h x i]
  have hi : i.val < n ∧ i.val < n := ⟨i.2, i.2⟩
  simp [hi]

private theorem checkCutsList_get {owners : List Nat} {W : List (List Int)} {lam : Nat} {ray : List Nat} :
    ∀ (m0 : Nat) (cuts : List CutSmithWit),
      checkCutsList owners W lam ray m0 cuts = true →
      ∀ k : Nat, m0 ≤ k → k < 16 →
        k - m0 < cuts.length ∧
        checkCutSmith owners W lam ray k (listGetD { mask := 0, target := 0, P := [], Pinv := [], Q := [], Qinv := [] } cuts (k - m0)) = true := by
  intro m0 cuts
  induction cuts generalizing m0 with
  | nil =>
    intro h k hlo hhi
    unfold checkCutsList at h
    split at h
    · omega
    · contradiction
    · simp at h
  | cons c cs ih =>
    intro h k hlo hhi
    have hsplit : checkCutsList owners W lam ray m0 (c :: cs) =
        (checkCutSmith owners W lam ray m0 c && checkCutsList owners W lam ray (m0 + 1) cs) := by
      rcases eq_or_ne m0 16 with rfl | h16
      · rfl
      · simp [checkCutsList]
    rw [hsplit, Bool.and_eq_true] at h
    by_cases hk : k = m0
    · subst hk
      exact ⟨by simp, by simpa [Nat.sub_self, listGetD] using h.1⟩
    · have hih := ih (m0 + 1) h.2 k (by omega) hhi
      have hsub : k - m0 = (k - (m0 + 1)) + 1 := by omega
      refine ⟨by simp; omega, ?_⟩
      simpa [hsub, listGetD] using hih.2

/-- Local qudit counts `m : Fin 5 → ℕ` for a 5-party graph stabilizer witness. -/
def graphStabSizes (w : C4GraphWit) : Fin 5 → ℕ :=
  fun p => listGetD 0 w.sizes p.val

/-- Bijection between `Σ p : Fin 5, Fin (graphStabSizes w p)` and `Fin w.nv`. -/
noncomputable def graphStabVertEquiv (w : C4GraphWit) (hw : checkC4GraphWit w = true) :
    ((p : Fin 5) × Fin (graphStabSizes w p)) ≃ Fin w.nv := by
  have hw' := hw
  simp only [checkC4GraphWit, Bool.and_eq_true, Nat.beq_eq, natLtB_eq] at hw'
  rcases hw' with ⟨⟨⟨⟨⟨_, _⟩, h5⟩, hsum_nv⟩, _⟩, _⟩
  let m := graphStabSizes w
  have hm_sum : ∑ p : Fin 5, m p = w.nv := (sumNatList_eq_fin5 w.sizes h5).trans hsum_nv
  let pref : Fin 5 → ℕ := fun p => ∑ q : Fin 5, if q.val < p.val then m q else 0
  have hpref_add : ∀ (p : Fin 5) (j : Fin (m p)), pref p + j.val < w.nv := by
    intro p j
    have hle : pref p + m p ≤ ∑ q : Fin 5, m q := by
      have hsub : (Finset.univ.filter fun q : Fin 5 => q.val ≤ p.val) ⊆ Finset.univ := Finset.subset_univ _
      have h1 : pref p + m p = ∑ q ∈ Finset.univ.filter (fun q : Fin 5 => q.val ≤ p.val), m q := by
        have hlt_eq : pref p = ∑ q ∈ Finset.univ.filter (fun q : Fin 5 => q.val < p.val), m q := by
          dsimp only [pref]; rw [Finset.sum_filter]
        have hins : insert p (Finset.univ.filter fun q : Fin 5 => q.val < p.val) =
            Finset.univ.filter (fun q : Fin 5 => q.val ≤ p.val) := by
          ext q; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | hlt); exact le_refl _; exact le_of_lt hlt
          · intro hle'; by_cases hqp : q = p; exact Or.inl hqp; right; exact lt_of_le_of_ne hle' (fun h => hqp (Fin.ext h))
        have hnot : p ∉ Finset.univ.filter (fun q : Fin 5 => q.val < p.val) := by simp
        rw [hlt_eq, ← hins, Finset.sum_insert hnot]; ring
      rw [h1]
      exact Finset.sum_le_sum_of_subset hsub
    omega
  let toVert : ((p : Fin 5) × Fin (m p)) → Fin w.nv := fun pj => ⟨pref pj.1 + pj.2.val, hpref_add pj.1 pj.2⟩
  have htoVert_inj : Function.Injective toVert := by
    rintro ⟨p1, j1⟩ ⟨p2, j2⟩ h
    have hval : pref p1 + j1.val = pref p2 + j2.val := congrArg Fin.val h
    have hlt_pref : ∀ {a b : Fin 5}, a.val < b.val → pref a + m a ≤ pref b := by
      intro a b hab
      have hsub : insert a (Finset.univ.filter fun q : Fin 5 => q.val < a.val) ⊆
          Finset.univ.filter (fun q : Fin 5 => q.val < b.val) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rcases hq with rfl | hlt
        · exact hab
        · omega
      have hnot : a ∉ Finset.univ.filter (fun q : Fin 5 => q.val < a.val) := by simp
      have h1 : pref a + m a = ∑ q ∈ insert a (Finset.univ.filter fun q : Fin 5 => q.val < a.val), m q := by
        rw [Finset.sum_insert hnot]; dsimp only [pref]; rw [Finset.sum_filter]; ring
      have h2 : pref b = ∑ q ∈ Finset.univ.filter (fun q : Fin 5 => q.val < b.val), m q := by
        dsimp only [pref]; rw [Finset.sum_filter]
      rw [h1, h2]
      exact Finset.sum_le_sum_of_subset hsub
    have hp : p1 = p2 := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hgt
      · have := hlt_pref hlt; have := j1.2; omega
      · have := hlt_pref hgt; have := j2.2; omega
    subst hp
    have hj : j1 = j2 := Fin.ext (by omega)
    subst hj; rfl
  have htoVert_bij : Function.Bijective toVert := by
    refine bijective_of_injective_of_card_eq htoVert_inj ?_
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin, hm_sum]
  exact Equiv.ofBijective toVert htoVert_bij

private theorem graphStabVertEquiv_val (w : C4GraphWit) (hw : checkC4GraphWit w = true)
    (p : Fin 5) (j : Fin (graphStabSizes w p)) :
    (graphStabVertEquiv w hw ⟨p, j⟩).val =
      (∑ q : Fin 5, if q.val < p.val then graphStabSizes w q else 0) + j.val := rfl

/-- Graph-state phase-space encoding `(Fin w.nv → ZMod d) →+ ZdPhase d (graphStabSizes w)`. -/
noncomputable def graphStabEnc (d : ℕ) (w : C4GraphWit) (hw : checkC4GraphWit w = true) :
    (Fin w.nv → ZMod d) →+ ZdPhase d (graphStabSizes w) where
  toFun x p :=
    (fun j => x (graphStabVertEquiv w hw ⟨p, j⟩),
     fun j => ∑ u : Fin w.nv,
       ((listGetD (Int.ofNat 0) (listGetD [] w.W (graphStabVertEquiv w hw ⟨p, j⟩).val) u.val : ℤ) : ZMod d) * x u)
  map_zero' := by funext p; apply Prod.ext <;> funext j <;> simp
  map_add' x y := by
    funext p; apply Prod.ext <;> funext j
    · rfl
    · simp only [Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem graphStabEnc_lagrangian {d : ℕ} [NeZero d]
    (w : C4GraphWit) (hw : checkC4GraphWit w = true) :
    (graphStabEnc d w hw).range = orthZd (graphStabEnc d w hw).range := by
  have hw' := hw
  simp only [checkC4GraphWit, Bool.and_eq_true, Nat.beq_eq, natLtB_eq] at hw'
  rcases hw' with ⟨⟨⟨⟨⟨_, _⟩, h5⟩, hsum_nv⟩, hsym⟩, _⟩
  let m := graphStabSizes w
  let eVert := graphStabVertEquiv w hw
  let encW := graphStabEnc d w hw
  have hm_sum : ∑ p : Fin 5, m p = w.nv := (sumNatList_eq_fin5 w.sizes h5).trans hsum_nv
  have hsym_mat : ∀ i j : Fin w.nv,
      listGetD (Int.ofNat 0) (listGetD [] w.W i.val) j.val =
        listGetD (Int.ofNat 0) (listGetD [] w.W j.val) i.val := by
    unfold checkSymZeroDiagZ at hsym
    split_ifs at hsym with hdim
    intro i j
    have hi := (natRange_all_iff _ w.nv).mp hsym i.val i.2
    have hij := (natRange_all_iff _ w.nv).mp hi j.val j.2
    by_cases heq : i.val = j.val
    · rw [heq]
    · have hneB : Nat.beq i.val j.val = false := Bool.eq_false_iff.mpr fun h => heq (Nat.eq_of_beq_eq_true h)
      simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hij
      exact zEqB_sound hij
  have hle : encW.range ≤ orthZd encW.range := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    unfold ωZd ωLocZd
    have hsum_sig : ∀ f : ((p : Fin 5) × Fin (m p)) → ZMod d,
        ∑ p : Fin 5, ∑ j : Fin (m p), f ⟨p, j⟩ = ∑ v : Fin w.nv, f (eVert.symm v) := fun f => by
      rw [← Fintype.sum_sigma]
      exact (Equiv.sum_comp eVert.symm f).symm
    change ∑ p : Fin 5, ∑ j : Fin (m p),
        (y (eVert ⟨p, j⟩) * (∑ u : Fin w.nv, ((listGetD (Int.ofNat 0) (listGetD [] w.W (eVert ⟨p, j⟩).val) u.val : ℤ) : ZMod d) * x u) -
         (∑ u : Fin w.nv, ((listGetD (Int.ofNat 0) (listGetD [] w.W (eVert ⟨p, j⟩).val) u.val : ℤ) : ZMod d) * y u) * x (eVert ⟨p, j⟩)) = 0
    rw [hsum_sig (fun pj =>
      y (eVert pj) * (∑ u : Fin w.nv, ((listGetD (Int.ofNat 0) (listGetD [] w.W (eVert pj).val) u.val : ℤ) : ZMod d) * x u) -
      (∑ u : Fin w.nv, ((listGetD (Int.ofNat 0) (listGetD [] w.W (eVert pj).val) u.val : ℤ) : ZMod d) * y u) * x (eVert pj))]
    simp_rw [Equiv.apply_symm_apply, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [sub_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hsym_mat u v]; ring
  have henc_inj : Function.Injective encW := by
    intro x y h
    funext v
    have h1 := congrFun (congrArg Prod.fst (congrFun h (eVert.symm v).1)) (eVert.symm v).2
    simpa [encW, graphStabEnc, eVert] using h1
  have hcard : Nat.card ↥encW.range = d ^ (∑ p : Fin 5, m p) := by
    have eR : (Fin w.nv → ZMod d) ≃ ↥encW.range :=
      Equiv.ofBijective (fun x => ⟨encW x, ⟨x, rfl⟩⟩)
        ⟨fun x y h => henc_inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
    rw [← Nat.card_congr eR, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, hm_sum]
  have hmul := card_orthZd_mul_card encW.range
  rw [hcard, card_zdPhase, show 2 * ∑ p : Fin 5, m p = (∑ p : Fin 5, m p) + (∑ p : Fin 5, m p) by omega,
      pow_add] at hmul
  have hd_pos : 0 < d ^ (∑ p : Fin 5, m p) := pow_pos (Nat.pos_of_ne_zero (NeZero.ne d)) _
  have hcard_orth : Nat.card ↥(orthZd encW.range) = Nat.card ↥encW.range := by
    rw [hcard]
    exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
  let incl : ↥encW.range → ↥(orthZd encW.range) := fun z => ⟨z.1, hle z.2⟩
  have hincl_bij : Function.Bijective incl :=
    bijective_of_injective_of_card_eq
      (fun a b h => Subtype.ext (congrArg (Subtype.val : ↥(orthZd encW.range) → _) h))
      hcard_orth.symm
  ext z
  refine ⟨fun hz => hle hz, fun hz => ?_⟩
  rcases hincl_bij.2 ⟨z, hz⟩ with ⟨⟨y, hy⟩, heq⟩
  have hzy : y = z := congrArg Subtype.val heq
  exact hzy ▸ hy

/-- Construct the explicit 5-party `Z_d`-graph stabilizer state realizing `w : C4GraphWit`
for every `d ≥ 2`. -/
noncomputable def graphStabState5 {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (w : C4GraphWit) (hw : checkC4GraphWit w = true) : ZdStabState d 5 where
  hd := hd
  m := graphStabSizes w
  L := (graphStabEnc d w hw).range
  lagrangian := graphStabEnc_lagrangian w hw

/-- Cut entropy theorem for `graphStabState5`: for every `d ≥ 2`, every ray witness `w` verified by
`checkC4GraphWit w = true`, and every visible subset `r : Fin 15`,
`pureEntropyVec5 (graphStabState5 hd w hw) r = (w.lam * w.ray[r]) * log d`. -/
theorem graphStabState5_entropy {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (w : C4GraphWit) (hw : checkC4GraphWit w = true)
    (htle : ∀ c ∈ w.cuts,
      c.target ≤ (splitMaskVerts (mkOwnersAux 0 w.sizes) c.mask).1.length ∧
      c.target ≤ (splitMaskVerts (mkOwnersAux 0 w.sizes) c.mask).2.length)
    (r : Fin 15) :
    pureEntropyVec5 (graphStabState5 hd w hw) r =
      ((w.lam * listGetD 0 w.ray r.val : ℕ) : ℝ) * Real.log d := by
  classical
  have hw' := hw
  simp only [checkC4GraphWit, Bool.and_eq_true, Nat.beq_eq, natLtB_eq] at hw'
  rcases hw' with ⟨⟨⟨⟨⟨_, _⟩, h5⟩, hsum_nv⟩, _⟩, hcuts_ok⟩
  let m : Fin 5 → ℕ := graphStabSizes w
  let eVert : ((p : Fin 5) × Fin (m p)) ≃ Fin w.nv := graphStabVertEquiv w hw
  let encW : (Fin w.nv → ZMod d) →+ ZdPhase d m := graphStabEnc d w hw
  -- Extract the Smith witness for cut `M = r.val + 1`.
  let M := r.val + 1
  have hM_lo : 1 ≤ M := by omega
  have hM_hi : M < 16 := by have := r.2; omega
  have hcut_pair := checkCutsList_get 1 w.cuts hcuts_ok M hM_lo hM_hi
  have hcut := hcut_pair.2
  set c := listGetD { mask := 0, target := 0, P := [], Pinv := [], Q := [], Qinv := [] } w.cuts (M - 1)
  have hc_mem : c ∈ w.cuts := listGetD_mem _ w.cuts hcut_pair.1
  let owners := mkOwnersAux 0 w.sizes
  have hown_len : owners.length = w.nv := (mkOwnersAux_length 0 w.sizes).trans hsum_nv
  have hown_vert : ∀ (p : Fin 5) (j : Fin (m p)), listGetD 99 owners (eVert ⟨p, j⟩).val = p.val := by
    intro p j
    rw [show (eVert ⟨p, j⟩).val = (∑ q : Fin 5, if q.val < p.val then m q else 0) + j.val
        from graphStabVertEquiv_val w hw p j]
    exact mkOwnersAux_getD w.sizes h5 p j.val j.2
  have hsp := splitMaskVerts_go_spec M 0 owners
  dsimp only at hsp
  set xs := (splitMaskVerts owners M).1
  set ys := (splitMaskVerts owners M).2
  have hxs_def : xs = (splitMaskVerts.go M 0 owners).1 := rfl
  have hys_def : ys = (splitMaskVerts.go M 0 owners).2 := rfl
  rw [← hxs_def, ← hys_def, hown_len] at hsp
  -- Vertex `eVert ⟨p, j⟩` lies in `xs` iff `p ∈ visMask5 r`!
  have hmem_xs_iff : ∀ (p : Fin 5) (j : Fin (m p)),
      (eVert ⟨p, j⟩).val ∈ xs ↔ p ∈ visMask5 r := by
    intro p j
    have hv_lt : (eVert ⟨p, j⟩).val < w.nv := (eVert ⟨p, j⟩).2
    have hown := hown_vert p j
    have hvis_iff : p ∈ visMask5 r ↔ p.val < 4 ∧ (M / pow25 p.val) % 2 = 1 := by
      unfold visMask5
      rw [bit_mem_maskToFinset5 ⟨M, by omega⟩ p]
      by_cases hp4 : p.val < 4
      · simp [hp4]
      · have hp_eq : p = 4 := Fin.ext (by have := p.2; omega)
        subst hp_eq
        have hdiv0 : M / pow25 4 = 0 := Nat.div_eq_of_lt (by change M < 16; omega)
        simp [hdiv0]
    rw [hvis_iff]
    constructor
    · intro hx
      have h1 := (hsp.2.1 _ hx).2.2
      simpa [hown] using h1
    · intro hcond
      rcases hsp.2.2.2.2.2 (eVert ⟨p, j⟩).val (Nat.zero_le _) (by simp) with hx | hy
      · exact hx
      · have h2 := (hsp.2.2.1 _ hy).2.2
        simp only [Nat.sub_zero, hown] at h2
        exact absurd hcond h2
  -- Bijection `eSplit : Fin xs.length ⊕ Fin ys.length ≃ Fin w.nv`.
  let splitFun : Fin xs.length ⊕ Fin ys.length → Fin w.nv
    | Sum.inl i => ⟨xs[i], by simpa using (hsp.2.1 _ (List.getElem_mem i.2)).2.1⟩
    | Sum.inr j => ⟨ys[j], by simpa using (hsp.2.2.1 _ (List.getElem_mem j.2)).2.1⟩
  have hsplit_bij : Function.Bijective splitFun := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      cases a with
      | inl i =>
        cases b with
        | inl i' =>
          have hv : xs[i] = xs[i'] := congrArg Fin.val hab
          exact congrArg Sum.inl (Fin.ext ((List.Nodup.getElem_inj_iff hsp.2.2.2.1).mp hv))
        | inr j =>
          have hv : xs[i.val] = ys[j.val] := congrArg Fin.val hab
          have h1 := (hsp.2.1 _ (List.getElem_mem i.2)).2.2
          have h2 := (hsp.2.2.1 _ (List.getElem_mem j.2)).2.2
          rw [hv] at h1; exact absurd h1 h2
      | inr j =>
        cases b with
        | inl i =>
          have hv : ys[j.val] = xs[i.val] := congrArg Fin.val hab
          have h1 := (hsp.2.1 _ (List.getElem_mem i.2)).2.2
          have h2 := (hsp.2.2.1 _ (List.getElem_mem j.2)).2.2
          rw [← hv] at h1; exact absurd h1 h2
        | inr j' =>
          have hv : ys[j] = ys[j'] := congrArg Fin.val hab
          exact congrArg Sum.inr (Fin.ext ((List.Nodup.getElem_inj_iff hsp.2.2.2.2.1).mp hv))
    · intro v
      rcases hsp.2.2.2.2.2 v.val (Nat.zero_le _) (by simp) with hx | hy
      · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, hEq⟩
        exact ⟨Sum.inl ⟨i, hi⟩, Fin.ext hEq⟩
      · rcases List.mem_iff_getElem.mp hy with ⟨j, hj, hEq⟩
        exact ⟨Sum.inr ⟨j, hj⟩, Fin.ext hEq⟩
  let eSplit : Fin xs.length ⊕ Fin ys.length ≃ Fin w.nv := Equiv.ofBijective splitFun hsplit_bij
  -- Bijection `eVis : ((p : ↥(visMask5 r)) × Fin (m p.1)) ≃ Fin xs.length` -> `∑ p ∈ visMask5 r, m p = xs.length`.
  have hcard_vis : ∑ p ∈ visMask5 r, m p = xs.length := by
    let f : ((p : ↥(visMask5 r)) × Fin (m p.1)) → Fin xs.length := fun ⟨p, j⟩ =>
      match h : eSplit.symm (eVert ⟨p.1, j⟩) with
      | Sum.inl i => i
      | Sum.inr k => False.elim (by
          have hv : eVert ⟨p.1, j⟩ = splitFun (Sum.inr k) := by
            have := congrArg eSplit h; simpa [eSplit] using this
          have hmem_x : (eVert ⟨p.1, j⟩).val ∈ xs := (hmem_xs_iff p.1 j).mpr p.2
          have h1 := (hsp.2.1 _ hmem_x).2.2
          have h2 := (hsp.2.2.1 _ (List.getElem_mem k.2)).2.2
          have hveq : (eVert ⟨p.1, j⟩).val = ys[k] := congrArg Fin.val hv
          rw [hveq] at h1; exact h2 h1)
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro ⟨p1, j1⟩ ⟨p2, j2⟩ h
        have h1 : eSplit.symm (eVert ⟨p1.1, j1⟩) = Sum.inl (f ⟨p1, j1⟩) := by
          dsimp only [f]; split
          · assumption
          · exfalso; rename_i k hk; have hv : eVert ⟨p1.1, j1⟩ = splitFun (Sum.inr k) := by
              have := congrArg eSplit hk; simpa [eSplit] using this
            have h1' := (hsp.2.1 _ ((hmem_xs_iff p1.1 j1).mpr p1.2)).2.2
            have h2' := (hsp.2.2.1 _ (List.getElem_mem k.2)).2.2
            rw [congrArg Fin.val hv] at h1'; exact h2' h1'
        have h2 : eSplit.symm (eVert ⟨p2.1, j2⟩) = Sum.inl (f ⟨p2, j2⟩) := by
          dsimp only [f]; split
          · assumption
          · exfalso; rename_i k hk; have hv : eVert ⟨p2.1, j2⟩ = splitFun (Sum.inr k) := by
              have := congrArg eSplit hk; simpa [eSplit] using this
            have h1' := (hsp.2.1 _ ((hmem_xs_iff p2.1 j2).mpr p2.2)).2.2
            have h2' := (hsp.2.2.1 _ (List.getElem_mem k.2)).2.2
            rw [congrArg Fin.val hv] at h1'; exact h2' h1'
        rw [h] at h1
        have heq := eVert.injective (eSplit.symm.injective (h1.trans h2.symm))
        rcases Sigma.mk.inj_iff.mp heq with ⟨hp, hj⟩
        have hp' : p1 = p2 := Subtype.ext hp
        subst hp'; exact Sigma.ext rfl hj
      · intro i
        let pj := eVert.symm (eSplit (Sum.inl i))
        have hp_mem : pj.1 ∈ visMask5 r := by
          rw [← hmem_xs_iff pj.1 pj.2]
          change (eVert (eVert.symm (eSplit (Sum.inl i)))).val ∈ xs
          rw [Equiv.apply_symm_apply]
          exact List.getElem_mem i.2
        refine ⟨⟨⟨pj.1, hp_mem⟩, pj.2⟩, ?_⟩
        dsimp only [f]
        have hsym : eSplit.symm (eVert ⟨pj.1, pj.2⟩) = Sum.inl i := by
          change eSplit.symm (eVert (eVert.symm (eSplit (Sum.inl i)))) = Sum.inl i
          simp
        split
        · rename_i i' hi'; exact Sum.inl.inj (hi'.symm.trans hsym)
        · rename_i k hk; exact absurd (hk.symm.trans hsym) (by simp)
    have hcard_e := Fintype.card_congr (Equiv.ofBijective f hf_bij)
    rw [Fintype.card_sigma, Fintype.card_fin] at hcard_e
    simp_rw [Fintype.card_fin] at hcard_e
    rw [Finset.univ_eq_attach, Finset.sum_attach (visMask5 r) m] at hcard_e
    exact hcard_e
  -- Now relate `|encW.range.map (projCoords (visMask5 r))|` to `d^xs.length * |B_d.range|`.
  let B := subMatZ w.W xs ys
  let Bd : (Fin ys.length → ZMod d) →+ (Fin xs.length → ZMod d) := matModHom d xs.length ys.length B
  have hcard_proj :
      Nat.card ↥(encW.range.map (projCoords (visMask5 r))) = d ^ xs.length * Nat.card ↥Bd.range := by
    let ψ : ((Fin xs.length → ZMod d) × ↥Bd.range) → ↥(encW.range.map (projCoords (visMask5 r))) :=
      fun ⟨xX, ⟨b, hb⟩⟩ =>
        let xY : Fin ys.length → ZMod d := Classical.choose hb
        let xFull : Fin w.nv → ZMod d := fun v =>
          match eSplit.symm v with
          | Sum.inl i => xX i
          | Sum.inr j => xY j
        ⟨projCoords (visMask5 r) (encW xFull), ⟨encW xFull, ⟨xFull, rfl⟩, rfl⟩⟩
    have hψ_eval : ∀ (xX : Fin xs.length → ZMod d) (xY : Fin ys.length → ZMod d)
        (p : Fin 5) (hp : p ∈ visMask5 r) (j : Fin (m p)) (i : Fin xs.length),
        eVert ⟨p, j⟩ = eSplit (Sum.inl i) →
        let xFull : Fin w.nv → ZMod d := fun v =>
          match eSplit.symm v with
          | Sum.inl i' => xX i'
          | Sum.inr j' => xY j'
        (encW xFull p).1 j = xX i ∧
        (encW xFull p).2 j =
          (∑ i' : Fin xs.length, ((listGetD (Int.ofNat 0) (listGetD [] w.W xs[i]) xs[i'] : ℤ) : ZMod d) * xX i') +
          Bd xY i := by
      intro xX xY p _ j i hi_eq xFull
      constructor
      · change xFull (eVert ⟨p, j⟩) = xX i
        rw [hi_eq]; simp [xFull]
      · change ∑ u : Fin w.nv, ((listGetD (Int.ofNat 0) (listGetD [] w.W (eVert ⟨p, j⟩).val) u.val : ℤ) : ZMod d) * xFull u = _
        rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun i' _ => ?_
          have h1 : (eVert ⟨p, j⟩).val = xs[i] := congrArg Fin.val hi_eq
          have h2 : (eSplit (Sum.inl i')).val = xs[i'] := rfl
          simp [xFull, h1, h2]
        · unfold Bd matModHom B subMatZ
          dsimp only
          refine Finset.sum_congr rfl fun j' _ => ?_
          have h1 : (eVert ⟨p, j⟩).val = xs[i] := congrArg Fin.val hi_eq
          have h2 : (eSplit (Sum.inr j')).val = ys[j'] := rfl
          rw [listGetD_map 0 [] _ xs i.2, listGetD_map 0 (Int.ofNat 0) _ ys j'.2,
              listGetD_eq_get 0 xs i, listGetD_eq_get 0 ys j']
          simp [xFull, h1, h2]
    have hψ_bij : Function.Bijective ψ := by
      refine ⟨?_, ?_⟩
      · rintro ⟨xX1, ⟨b1, hb1⟩⟩ ⟨xX2, ⟨b2, hb2⟩⟩ h
        have hval := congrArg Subtype.val h
        have hxX_eq : xX1 = xX2 := by
          funext i
          let pj := eVert.symm (eSplit (Sum.inl i))
          have hp_mem : pj.1 ∈ visMask5 r := by
            rw [← hmem_xs_iff pj.1 pj.2]
            change (eVert (eVert.symm (eSplit (Sum.inl i)))).val ∈ xs
            rw [Equiv.apply_symm_apply]; exact List.getElem_mem i.2
          have hi_eq : eVert ⟨pj.1, pj.2⟩ = eSplit (Sum.inl i) := Equiv.apply_symm_apply eVert _
          have h1 := congrFun (congrArg Prod.fst (congrFun hval pj.1)) pj.2
          dsimp only [ψ] at h1
          simp only [projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hp_mem, ↓reduceIte] at h1
          have he1 := (hψ_eval xX1 (Classical.choose hb1) pj.1 hp_mem pj.2 i hi_eq).1
          have he2 := (hψ_eval xX2 (Classical.choose hb2) pj.1 hp_mem pj.2 i hi_eq).1
          exact he1.symm.trans (h1.trans he2)
        subst hxX_eq
        refine Prod.ext rfl (Subtype.ext (funext fun i => ?_))
        let pj := eVert.symm (eSplit (Sum.inl i))
        have hp_mem : pj.1 ∈ visMask5 r := by
          rw [← hmem_xs_iff pj.1 pj.2]
          change (eVert (eVert.symm (eSplit (Sum.inl i)))).val ∈ xs
          rw [Equiv.apply_symm_apply]; exact List.getElem_mem i.2
        have hi_eq : eVert ⟨pj.1, pj.2⟩ = eSplit (Sum.inl i) := Equiv.apply_symm_apply eVert _
        have h2 := congrFun (congrArg Prod.snd (congrFun hval pj.1)) pj.2
        dsimp only [ψ] at h2
        simp only [projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hp_mem, ↓reduceIte] at h2
        have he1 := (hψ_eval xX1 (Classical.choose hb1) pj.1 hp_mem pj.2 i hi_eq).2
        have he2 := (hψ_eval xX1 (Classical.choose hb2) pj.1 hp_mem pj.2 i hi_eq).2
        rw [he1, he2] at h2
        have hbd := add_left_cancel h2
        have hc1 : Bd (Classical.choose hb1) = b1 := Classical.choose_spec hb1
        have hc2 : Bd (Classical.choose hb2) = b2 := Classical.choose_spec hb2
        change b1 i = b2 i
        rw [← hc1, ← hc2]; exact hbd
      · rintro ⟨v, _, ⟨x, rfl⟩, rfl⟩
        let xX : Fin xs.length → ZMod d := fun i => x (eSplit (Sum.inl i))
        let xY : Fin ys.length → ZMod d := fun j => x (eSplit (Sum.inr j))
        have hbY : Bd xY ∈ Bd.range := ⟨xY, rfl⟩
        refine ⟨(xX, ⟨Bd xY, hbY⟩), ?_⟩
        apply Subtype.ext
        funext p
        dsimp only [ψ]
        by_cases hp : p ∈ visMask5 r
        · simp only [projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hp, ↓reduceIte]
          have hx_eq : (fun v => match eSplit.symm v with | Sum.inl i' => xX i' | Sum.inr j' => xY j') = x := by
            funext v; cases hs : eSplit.symm v with
            | inl i' => have := congrArg eSplit hs; simp only [Equiv.apply_symm_apply] at this; simp [xX, this]
            | inr j' => have := congrArg eSplit hs; simp only [Equiv.apply_symm_apply] at this; simp [xY, this]
          apply Prod.ext <;> funext j
          · have hmem_x : (eVert ⟨p, j⟩).val ∈ xs := (hmem_xs_iff p j).mpr hp
            rcases List.mem_iff_getElem.mp hmem_x with ⟨i, hi, hEq⟩
            have hi_eq : eVert ⟨p, j⟩ = eSplit (Sum.inl ⟨i, hi⟩) := Fin.ext hEq.symm
            have h1 := (hψ_eval xX (Classical.choose hbY) p hp j ⟨i, hi⟩ hi_eq).1
            have h2 := (hψ_eval xX xY p hp j ⟨i, hi⟩ hi_eq).1
            rw [h1, ← h2, hx_eq]
          · have hmem_x : (eVert ⟨p, j⟩).val ∈ xs := (hmem_xs_iff p j).mpr hp
            rcases List.mem_iff_getElem.mp hmem_x with ⟨i, hi, hEq⟩
            have hi_eq : eVert ⟨p, j⟩ = eSplit (Sum.inl ⟨i, hi⟩) := Fin.ext hEq.symm
            have h1 := (hψ_eval xX (Classical.choose hbY) p hp j ⟨i, hi⟩ hi_eq).2
            have h2 := (hψ_eval xX xY p hp j ⟨i, hi⟩ hi_eq).2
            have hch : Bd (Classical.choose hbY) = Bd xY := Classical.choose_spec hbY
            rw [h1, hch, ← h2, hx_eq]
        · simp [projCoords, hp]
    rw [← Nat.card_congr (Equiv.ofBijective ψ hψ_bij), Nat.card_prod,
        Nat.card_eq_fintype_card (α := Fin xs.length → ZMod d), Fintype.card_fun, ZMod.card, Fintype.card_fin]
  -- Compute `Nat.card ↥Bd.range = d ^ c.target` from the unimodular Smith witness `hcut`!
  have htarget_eq : c.target = w.lam * listGetD 0 w.ray r.val ∧ Nat.card ↥Bd.range = d ^ c.target := by
    unfold checkCutSmith at hcut
    dsimp only at hcut
    by_cases hhdr : (Nat.beq c.mask M && Nat.beq c.target (Nat.mul w.lam (listGetD 0 w.ray (Nat.sub M 1)))) = true
    · have hnot : (!(Nat.beq c.mask M && Nat.beq c.target (Nat.mul w.lam (listGetD 0 w.ray (Nat.sub M 1))))) = false := by
        rw [hhdr]; rfl
      rw [hnot] at hcut
      simp only [Bool.false_eq_true, ↓reduceIte] at hcut
      have hhdr' : c.mask = M ∧ c.target = w.lam * listGetD 0 w.ray r.val := by
        simp only [Bool.and_eq_true, Nat.beq_eq] at hhdr
        exact ⟨hhdr.1, by simpa [M] using hhdr.2⟩
      refine ⟨hhdr'.2, ?_⟩
      by_cases h0 : xs.length = 0 ∨ ys.length = 0
      · have h0b : (Nat.beq xs.length 0 || Nat.beq ys.length 0) = true := by
          rcases h0 with hx0 | hy0
          · simp [hx0]
          · simp [hy0]
        change (if (Nat.beq xs.length 0 || Nat.beq ys.length 0) = true then Nat.beq c.target 0 else _) = true at hcut
        simp only [h0b, ↓reduceIte, Nat.beq_eq] at hcut
        rw [hcut, pow_zero]
        have hbot : Bd.range = ⊥ := by
          rw [eq_bot_iff]; rintro _ ⟨y, rfl⟩
          funext i
          rcases h0 with hx0 | hy0
          · exact False.elim (by have := i.2; omega)
          · simp only [Bd, matModHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            exact Finset.sum_eq_zero fun j _ => False.elim (by have := j.2; omega)
        rw [hbot]; exact Nat.card_unique
      · push Not at h0
        have hxne : Nat.beq xs.length 0 = false := Bool.eq_false_iff.mpr fun h => h0.1 (Nat.eq_of_beq_eq_true h)
        have hyne : Nat.beq ys.length 0 = false := Bool.eq_false_iff.mpr fun h => h0.2 (Nat.eq_of_beq_eq_true h)
        have h0b : (Nat.beq xs.length 0 || Nat.beq ys.length 0) = false := by simp [hxne, hyne]
        change (if (Nat.beq xs.length 0 || Nat.beq ys.length 0) = true then Nat.beq c.target 0 else _) = true at hcut
        simp only [h0b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcut
        rcases hcut with ⟨⟨⟨⟨⟨⟨⟨⟨hP_dim, hPi_dim⟩, hQ_dim⟩, hQi_dim⟩, hPPi⟩, hPiP⟩, hQQi⟩, hQiQ⟩, hPBQ⟩
        have hB_dim : checkMatDimsZ xs.length ys.length B = true := by
          rw [checkMatDimsZ_iff]
          refine ⟨by simp [B, subMatZ], fun i hi => ?_⟩
          dsimp only [B, subMatZ]
          rw [listGetD_map 0 [] _ xs hi]; simp
        let Pd := matModHom d xs.length xs.length c.P
        let Pid := matModHom d xs.length xs.length c.Pinv
        let Qd := matModHom d ys.length ys.length c.Q
        let Qid := matModHom d ys.length ys.length c.Qinv
        have hP_left : Pid.comp Pd = AddMonoidHom.id _ := by
          rw [matModHom_comp hPi_dim hP_dim, matModHom_id hPiP]
        have hQ_right : Qd.comp Qid = AddMonoidHom.id _ := by
          rw [matModHom_comp hQ_dim hQi_dim, matModHom_id hQQi]
        have hPl : ∀ v, Pid (Pd v) = v := fun v => congrFun (congrArg DFunLike.coe hP_left) v
        have hQr : ∀ y, Qd (Qid y) = y := fun y => congrFun (congrArg DFunLike.coe hQ_right) y
        let Dd : (Fin ys.length → ZMod d) →+ (Fin xs.length → ZMod d) :=
          (Pd.comp Bd).comp Qd
        have hDd_eq : Dd = matModHom d xs.length ys.length (matMulZ ys.length (matMulZ ys.length c.P B) c.Q) := by
          dsimp only [Dd, Pd, Bd, Qd]
          rw [matModHom_comp hP_dim hB_dim, matModHom_comp (matMulZ_dims hP_dim hB_dim) hQ_dim]
        have hcard_eq : Nat.card ↥Bd.range = Nat.card ↥Dd.range := by
          let f : ↥Bd.range → ↥Dd.range := fun x =>
            ⟨Pd x.1, by
              rcases x.2 with ⟨y, hy⟩
              exact ⟨Qid y, by change Pd (Bd (Qd (Qid y))) = Pd x.1; rw [hQr y, hy]⟩⟩
          have hf_bij : Function.Bijective f := by
            refine ⟨fun a b h => Subtype.ext ?_, ?_⟩
            · have hp : Pd a.1 = Pd b.1 := congrArg Subtype.val h
              have := congrArg Pid hp
              rwa [hPl a.1, hPl b.1] at this
            · rintro ⟨v, y, rfl⟩
              exact ⟨⟨Bd (Qd y), ⟨Qd y, rfl⟩⟩, Subtype.ext rfl⟩
          exact Nat.card_congr (Equiv.ofBijective f hf_bij)
        rw [hcard_eq]
        have ht_le : c.target ≤ xs.length ∧ c.target ≤ ys.length := by
          have h := htle c hc_mem
          rwa [hhdr'.1] at h
        let g : (Fin c.target → ZMod d) → ↥Dd.range := fun z =>
          ⟨fun i => if hi : i.val < c.target then z ⟨i.val, hi⟩ else 0,
           ⟨fun j => if hj : j.val < c.target then z ⟨j.val, hj⟩ else 0, by
              funext i
              rw [hDd_eq, matModHom_diagOne hPBQ]
              by_cases hi : i.val < c.target
              · have hiy : i.val < (splitMaskVerts (mkOwnersAux 0 w.sizes) M).2.length := lt_of_lt_of_le hi ht_le.2
                simp [hi, hiy]
              · simp [hi]⟩⟩
        have hg_bij : Function.Bijective g := by
          refine ⟨?_, ?_⟩
          · intro z1 z2 h
            funext k
            have h1 := congrFun (congrArg Subtype.val h) ⟨k.val, lt_of_lt_of_le k.2 ht_le.1⟩
            simpa [g, k.2] using h1
          · rintro ⟨v, y, rfl⟩
            refine ⟨fun k => y ⟨k.val, lt_of_lt_of_le k.2 ht_le.2⟩, ?_⟩
            apply Subtype.ext; funext i
            change (if hi : i.val < c.target then y ⟨i.val, lt_of_lt_of_le hi ht_le.2⟩ else 0) = Dd y i
            rw [hDd_eq, matModHom_diagOne hPBQ]
            by_cases hi : i.val < c.target
            · have hiy : i.val < (splitMaskVerts (mkOwnersAux 0 w.sizes) M).2.length := lt_of_lt_of_le hi ht_le.2
              simp [hi, hiy]
            · simp [hi]
        rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_eq_fintype_card,
            Fintype.card_fun, ZMod.card, Fintype.card_fin]
    · have hnot : (!(Nat.beq c.mask M && Nat.beq c.target (Nat.mul w.lam (listGetD 0 w.ray (Nat.sub M 1))))) = true := by
        cases h : (Nat.beq c.mask M && Nat.beq c.target (Nat.mul w.lam (listGetD 0 w.ray (Nat.sub M 1))))
        · rfl
        · exact absurd h hhdr
      rw [hnot] at hcut
      simp at hcut
  unfold pureEntropyVec5 ZdStabState.entropy
  change Real.log ↑(Nat.card ↥(encW.range.map (projCoords (visMask5 r)))) -
      (∑ p ∈ visMask5 r, (m p : ℝ)) * Real.log ↑d = _
  rw [hcard_proj, htarget_eq.2, ← Nat.cast_sum, hcard_vis, ← htarget_eq.1,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ (by positivity)) (pow_ne_zero _ (by positivity)),
      Real.log_pow, Real.log_pow]
  ring

/-- Pure-kernel bound check: for every witness in `c4GraphWits46` and every cut `c`,
`c.target ≤ xs.length` and `c.target ≤ ys.length`. -/
private theorem c4GraphWits46_targets_le :
    c4GraphWits46.all (fun w =>
      let owners := mkOwnersAux 0 w.sizes
      w.cuts.all fun c =>
        let p := splitMaskVerts owners c.mask
        Nat.ble c.target p.1.length && Nat.ble c.target p.2.length) = true := by rfl

/-- **M1 Proposition 6 (`prop6_four_party_collapse`, Four-Party Stabilizer Cone Collapse)**:
For every local dimension `d ≥ 2`, the conic hull of 4-visible-party (`5`-system pure) `Z_d`-qudit
stabilizer entropy vectors equals the 4-party Ingleton cone `C_4`, independent of `d`:
1. Every 5-system `ZdStabState d 5` satisfies all 70 facets (40 Shannon + 30 Ingleton) of `C_4`.
2. Every extreme ray `k : Fin 46` of `C_4` is realized up to a positive scale by an explicit
   `Z_d`-graph state.
3. A vector `x : Fin 15 → ℝ` lies in `C_4` if and only if it is a finite nonnegative linear
   combination of `pureEntropyVec5 st` for `Z_d`-stabilizer states `st : ZdStabState d 5`. -/
theorem prop6_four_party_collapse {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (∀ st : ZdStabState d 5, InC4 (pureEntropyVec5 st)) ∧
    (∀ k : Fin 46, ∃ (st : ZdStabState d 5) (scale : ℝ),
      0 < scale ∧ ∀ r : Fin 15, pureEntropyVec5 st r = scale * (c4RayNat k r : ℝ)) ∧
    (∀ x : Fin 15 → ℝ, InC4 x ↔
      ∃ (m : ℕ) (c : Fin m → ℝ) (sts : Fin m → ZdStabState d 5),
        (∀ i, 0 ≤ c i) ∧ x = ∑ i : Fin m, c i • pureEntropyVec5 (sts i)) := by
  have hlogd : (0 : ℝ) < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hlen46 : c4GraphWits46.length = 46 := by
    have hfm := c4FinalMap_ok
    unfold checkC4FinalMap at hfm
    split_ifs at hfm with hdim
    cases h : (Nat.beq c4DDStep_54.newV.length 46 && Nat.beq c4FinalMap.length 46 && Nat.beq c4GraphWits46.length 46)
    · exact absurd (by simp [h]) hdim
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h; exact h.2
  have hwit_ok : ∀ k : Fin 46,
      let w := listGetD { ray := [], lam := 0, sizes := [], nv := 0, W := [], cuts := [] } c4GraphWits46 k.val
      checkC4GraphWit w = true := by
    intro k
    have hmem := listGetD_mem { ray := [], lam := 0, sizes := [], nv := 0, W := [], cuts := [] }
      c4GraphWits46 (by rw [hlen46]; exact k.2)
    have hall : ∀ l : List C4GraphWit, checkC4GraphWits l = true → ∀ q ∈ l, checkC4GraphWit q = true := by
      intro l hl q hq
      induction l with
      | nil => cases hq
      | cons hd tl ih =>
        simp only [checkC4GraphWits, Bool.and_eq_true] at hl
        rcases List.mem_cons.mp hq with rfl | htl
        · exact hl.1
        · exact ih hl.2 htl
    exact hall c4GraphWits46 c4GraphWits46_ok _ hmem
  have hrealize : ∀ k : Fin 46, ∃ (st : ZdStabState d 5) (scale : ℝ),
      0 < scale ∧ ∀ r : Fin 15, pureEntropyVec5 st r = scale * (c4RayNat k r : ℝ) := by
    intro k
    let w := listGetD { ray := [], lam := 0, sizes := [], nv := 0, W := [], cuts := [] } c4GraphWits46 k.val
    have hw := hwit_ok k
    have htle : ∀ c ∈ w.cuts,
        c.target ≤ (splitMaskVerts (mkOwnersAux 0 w.sizes) c.mask).1.length ∧
        c.target ≤ (splitMaskVerts (mkOwnersAux 0 w.sizes) c.mask).2.length := by
      have hw_mem := listGetD_mem { ray := [], lam := 0, sizes := [], nv := 0, W := [], cuts := [] }
        c4GraphWits46 (by rw [hlen46]; exact k.2)
      have hall_w := List.all_eq_true.mp c4GraphWits46_targets_le w hw_mem
      intro c hc
      have hc_ok := List.all_eq_true.mp hall_w c hc
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc_ok
      exact hc_ok
    have hlam_pos : 0 < w.lam := by
      simp only [checkC4GraphWit, Bool.and_eq_true, natLtB_eq] at hw
      exact hw.1.1.1.1.2
    refine ⟨graphStabState5 hd w hw, (w.lam : ℝ) * Real.log d,
      mul_pos (Nat.cast_pos.mpr hlam_pos) hlogd, fun r => ?_⟩
    rw [graphStabState5_entropy hd w hw htle r, Nat.cast_mul]
    unfold c4RayNat; ring
  refine ⟨fun st => zdStabState5_mem_C4 st, hrealize, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    rcases c4_subset_conicHull_46 hx with ⟨w, hw, hx_eq⟩
    let stOf : Fin 46 → ZdStabState d 5 := fun k => Classical.choose (hrealize k)
    let scOf : Fin 46 → ℝ := fun k => Classical.choose (Classical.choose_spec (hrealize k))
    have hsc_spec : ∀ k, 0 < scOf k ∧ ∀ r, pureEntropyVec5 (stOf k) r = scOf k * (c4RayNat k r : ℝ) :=
      fun k => Classical.choose_spec (Classical.choose_spec (hrealize k))
    refine ⟨46, fun k => w k / scOf k, stOf,
      fun k => div_nonneg (hw k) (hsc_spec k).1.le, ?_⟩
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx_eq r]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hsc_spec k).2 r]
    have hne : scOf k ≠ 0 := (hsc_spec k).1.ne'
    field_simp [hne]
  · rintro ⟨m, c, sts, hc, rfl⟩ p hp
    unfold dotReal15
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun i _ => ?_
    have hi : 0 ≤ dotReal15 p.1 (pureEntropyVec5 (sts i)) := zdStabState5_mem_C4 (sts i) p hp
    unfold dotReal15 at hi
    have hfac : ∑ r : Fin 15, ((listGetD (Int.ofNat 0) p.1 r.val : Int) : ℝ) * (c i * pureEntropyVec5 (sts i) r) =
        c i * ∑ r : Fin 15, ((listGetD (Int.ofNat 0) p.1 r.val : Int) : ℝ) * pureEntropyVec5 (sts i) r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hfac]
    exact mul_nonneg (hc i) hi

end GraphStateRealizations

end M1Lean
