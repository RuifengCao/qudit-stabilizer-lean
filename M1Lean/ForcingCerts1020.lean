module

public import M1Lean.ForcingBatch01
public import M1Lean.ForcingBatch02
public import M1Lean.ForcingBatch03
public import M1Lean.ForcingBatch04
public import M1Lean.Layer3Spec
public import M1Lean.AbelianPhaseSpace
public import M1Lean.DivisibilityPoset
public import M1Lean.CubeSmith255
public import M1Lean.FourPartyCone

/-!
# M1 Supplementary Lemma 10.3 (1,020 Forcing Certificates) & Proposition 1(iv)
(`appK_qss.tex` lines 130-165, `r4_cost.tex` Proposition 1(iv))

Combines the four pure-kernel forcing certificate batches (`ForcingBatch01..04`) with the
abelian phase-space dichotomy (`AbelianPhaseSpace`) and exact integer Smith witnesses for
the 8-system affine cube code (`CubeSmith255`) to prove:
1. **`lemma10_3_forcing_ag32`**: any normalized `Polymatroid 8` satisfying the ideal `Γ_F`
   access equations equals `Layer3.ag32Rank` on all 256 subsets of `Fin 8`.
2. **`lemma10_3_forcing_r8`**: any normalized `Polymatroid 8` satisfying the ideal `Γ_NF`
   access equations equals `Layer3.r8Rank` on all 256 subsets of `Fin 8`.
3. **`prop1_iv_ideal_stabilizer_qss`**: for every local dimension `d ≥ 2`, `Z_d`-qudit
   stabilizer states (pure or mixed, with arbitrary purifier `E`) admit an ideal quantum
   secret sharing scheme for `Γ_F` if and only if `d = 2`, and for `Γ_NF` if and only if
   `d` is odd.
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-! ## 1. Coordinate Bridge Between `Layer3Spec` Order and `s39` Bit Order -/

section CoordinateBridge

/-- 7-bit player mask for `T : Finset (Fin 7)` (`A=0, B=1, C=2, W=3, X=4, Y=5, Z=6`). -/
def playerMask7 (T : Finset (Fin 7)) : Nat :=
  ∑ p ∈ T, pow28 p.val

/-- Permutation sending `Layer3Spec` vertex indices (`0 = R`, `1..7 = A..Z`)
to `s39` bit positions (`0..6 = A..Z`, `7 = R`). -/
def s39Perm : Equiv.Perm (Fin 8) where
  toFun i := if h : i.val = 0 then 7 else ⟨i.val - 1, by omega⟩
  invFun j := if h : j.val = 7 then 0 else ⟨j.val + 1, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- Convert a 7-bit mask `t < 128` into a `Finset (Fin 7)`. -/
def maskPlayers7 (t : Nat) : Finset (Fin 7) :=
  Finset.univ.filter fun p : Fin 7 => (t / pow28 p.val) % 2 == 1

private theorem s39Perm_ag32Rank (m : Nat) (hm : m < 256) :
    matroidRankS39 true m = Layer3.ag32Rank ((maskToFinset8 m).image s39Perm.symm) := by
  by_cases h1 : m < 64
  · have hc : ∀ k : Fin 64, matroidRankS39 true k.val = Layer3.ag32Rank ((maskToFinset8 k.val).image s39Perm.symm) := by decide
    exact hc ⟨m, h1⟩
  · by_cases h2 : m < 128
    · have hc : ∀ k : Fin 64, matroidRankS39 true (k.val + 64) = Layer3.ag32Rank ((maskToFinset8 (k.val + 64)).image s39Perm.symm) := by decide
      simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h1)] using hc ⟨m - 64, by omega⟩
    · by_cases h3 : m < 192
      · have hc : ∀ k : Fin 64, matroidRankS39 true (k.val + 128) = Layer3.ag32Rank ((maskToFinset8 (k.val + 128)).image s39Perm.symm) := by decide
        simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h2)] using hc ⟨m - 128, by omega⟩
      · have hc : ∀ k : Fin 64, matroidRankS39 true (k.val + 192) = Layer3.ag32Rank ((maskToFinset8 (k.val + 192)).image s39Perm.symm) := by decide
        simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h3)] using hc ⟨m - 192, by omega⟩

private theorem s39Perm_r8Rank (m : Nat) (hm : m < 256) :
    matroidRankS39 false m = Layer3.r8Rank ((maskToFinset8 m).image s39Perm.symm) := by
  by_cases h1 : m < 64
  · have hc : ∀ k : Fin 64, matroidRankS39 false k.val = Layer3.r8Rank ((maskToFinset8 k.val).image s39Perm.symm) := by decide
    exact hc ⟨m, h1⟩
  · by_cases h2 : m < 128
    · have hc : ∀ k : Fin 64, matroidRankS39 false (k.val + 64) = Layer3.r8Rank ((maskToFinset8 (k.val + 64)).image s39Perm.symm) := by decide
      simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h1)] using hc ⟨m - 64, by omega⟩
    · by_cases h3 : m < 192
      · have hc : ∀ k : Fin 64, matroidRankS39 false (k.val + 128) = Layer3.r8Rank ((maskToFinset8 (k.val + 128)).image s39Perm.symm) := by decide
        simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h2)] using hc ⟨m - 128, by omega⟩
      · have hc : ∀ k : Fin 64, matroidRankS39 false (k.val + 192) = Layer3.r8Rank ((maskToFinset8 (k.val + 192)).image s39Perm.symm) := by decide
        simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h3)] using hc ⟨m - 192, by omega⟩

private theorem maskToFinset8_s39_player (t : Nat) (ht : t < 128) :
    (maskToFinset8 t).image s39Perm.symm = (maskPlayers7 t).image Fin.succ := by
  have hc : ∀ k : Fin 128, (maskToFinset8 k.val).image s39Perm.symm = (maskPlayers7 k.val).image Fin.succ := by decide
  exact hc ⟨t, ht⟩

private theorem maskToFinset8_s39_player_R (t : Nat) (ht : t < 128) :
    (maskToFinset8 (t + 128)).image s39Perm.symm = insert 0 ((maskPlayers7 t).image Fin.succ) := by
  have hc : ∀ k : Fin 128, (maskToFinset8 (k.val + 128)).image s39Perm.symm = insert 0 ((maskPlayers7 k.val).image Fin.succ) := by decide
  exact hc ⟨t, ht⟩

private theorem playerMask7_maskPlayers7 (t : Nat) (ht : t < 128) :
    playerMask7 (maskPlayers7 t) = t := by
  have hc : ∀ k : Fin 128, playerMask7 (maskPlayers7 k.val) = k.val := by decide
  exact hc ⟨t, ht⟩

private theorem maskPlayers7_nonempty (t : Nat) (ht0 : 0 < t) (ht : t < 128) :
    (maskPlayers7 t).Nonempty := by
  have hc : ∀ k : Fin 128, 0 < k.val → (maskPlayers7 k.val).Nonempty := by decide
  exact hc ⟨t, ht⟩ ht0

/-- Ideal QSS polymatroid hypotheses in `Layer3Spec` order (`0 = R`, `1..7 = A..Z`):
every singleton has rank `1`, and every nonempty player set `T ⊆ Fin 7` satisfies
`h({R} ∪ T) - h(T) = 0` (if authorized) or `1` (if unauthorized). -/
structure IdealQSSPolymatroidHyp (isF : Bool) (h : Polymatroid 8) : Prop where
  norm_single : ∀ i : Fin 8, h.val {i} = 1
  access_diff : ∀ T : Finset (Fin 7), T.Nonempty →
    h.val (insert 0 (T.image Fin.succ)) - h.val (T.image Fin.succ) =
      if isAuthCase isF (playerMask7 T) = true then 0 else 1

private theorem idealQSSHypS39_of_layer3 {isF : Bool} {h : Polymatroid 8}
    (hh : IdealQSSPolymatroidHyp isF h) :
    IdealQSSHypS39 isF (h.relabel s39Perm.symm) where
  norm_single := fun i => by
    change h.val (({i} : Finset (Fin 8)).image s39Perm.symm) = 1
    rw [Finset.image_singleton]
    exact hh.norm_single (s39Perm.symm i)
  access_auth := fun T hT0 hT128 hauth => by
    change h.val ((maskToFinset8 (T + 128)).image s39Perm.symm) -
        h.val ((maskToFinset8 T).image s39Perm.symm) = 0
    rw [maskToFinset8_s39_player_R T hT128, maskToFinset8_s39_player T hT128]
    have hne := maskPlayers7_nonempty T hT0 hT128
    have hd := hh.access_diff (maskPlayers7 T) hne
    rw [playerMask7_maskPlayers7 T hT128, hauth] at hd
    simpa using hd
  access_unauth := fun T hT0 hT128 hunauth => by
    change h.val ((maskToFinset8 (T + 128)).image s39Perm.symm) -
        h.val ((maskToFinset8 T).image s39Perm.symm) = 1
    rw [maskToFinset8_s39_player_R T hT128, maskToFinset8_s39_player T hT128]
    have hne := maskPlayers7_nonempty T hT0 hT128
    have hd := hh.access_diff (maskPlayers7 T) hne
    rw [playerMask7_maskPlayers7 T hT128, hunauth] at hd
    simpa using hd

private theorem finset_image_s39_cancel (X : Finset (Fin 8)) :
    (X.image s39Perm).image s39Perm.symm = X := by
  ext i
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩; simpa using hk
  · intro hi; exact ⟨s39Perm i, ⟨i, hi, rfl⟩, by simp⟩

private theorem finsetToMask8_pos_of_nonempty {X : Finset (Fin 8)} (hX : X.Nonempty) :
    1 ≤ finsetToMask8 X := by
  rcases hX with ⟨i, hi⟩
  have hle : pow28 i.val ≤ finsetToMask8 X :=
    Finset.single_le_sum (f := fun j : Fin 8 => pow28 j.val) (fun _ _ => Nat.zero_le _) hi
  have hpos : ∀ j : Fin 8, 1 ≤ pow28 j.val := by decide
  exact le_trans (hpos i) hle

/-- **M1 Supplementary Lemma 10.3 (`AG(3,2)` branch)**:
Every `Polymatroid 8` satisfying `IdealQSSPolymatroidHyp true h` equals `Layer3.ag32Rank` on
all 256 subsets of `Fin 8`. Verified via 510 pure-kernel Farkas certificates (`ForcingBatch01..02`). -/
theorem lemma10_3_forcing_ag32 {h : Polymatroid 8} (hh : IdealQSSPolymatroidHyp true h) :
    ∀ X : Finset (Fin 8), h.val X = (Layer3.ag32Rank X : ℝ) := by
  intro X
  by_cases hX : X = ∅
  · subst hX; simp [h.empty_zero, Layer3.ag32Rank]
  · have hne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
    have hg : IdealQSSHypS39 true (h.relabel s39Perm.symm) := idealQSSHypS39_of_layer3 hh
    let Y := X.image s39Perm
    let m := finsetToMask8 Y
    have hm_lo : 1 ≤ m := finsetToMask8_pos_of_nonempty (hne.image s39Perm)
    have hm_lt : m < 256 := finsetToMask8_lt Y
    have hval : (h.relabel s39Perm.symm).val (maskToFinset8 m) = (matroidRankS39 true m : ℝ) := by
      by_cases h128 : m ≤ 128
      · exact forcingB01_sound hg hm_lo h128
      · exact forcingB02_sound hg (by omega) (by omega)
    have hmask : maskToFinset8 m = Y := maskToFinset8_finsetToMask8 Y
    have hrk := s39Perm_ag32Rank m hm_lt
    rw [hmask, finset_image_s39_cancel] at hrk
    change h.val ((maskToFinset8 m).image s39Perm.symm) = (matroidRankS39 true m : ℝ) at hval
    rw [hmask, finset_image_s39_cancel, hrk] at hval
    exact hval

/-- **M1 Supplementary Lemma 10.3 (`R_8` branch)**:
Every `Polymatroid 8` satisfying `IdealQSSPolymatroidHyp false h` equals `Layer3.r8Rank` on
all 256 subsets of `Fin 8`. Verified via 510 pure-kernel Farkas certificates (`ForcingBatch03..04`). -/
theorem lemma10_3_forcing_r8 {h : Polymatroid 8} (hh : IdealQSSPolymatroidHyp false h) :
    ∀ X : Finset (Fin 8), h.val X = (Layer3.r8Rank X : ℝ) := by
  intro X
  by_cases hX : X = ∅
  · subst hX; simp [h.empty_zero, Layer3.r8Rank]
  · have hne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
    have hg : IdealQSSHypS39 false (h.relabel s39Perm.symm) := idealQSSHypS39_of_layer3 hh
    let Y := X.image s39Perm
    let m := finsetToMask8 Y
    have hm_lo : 1 ≤ m := finsetToMask8_pos_of_nonempty (hne.image s39Perm)
    have hm_lt : m < 256 := finsetToMask8_lt Y
    have hval : (h.relabel s39Perm.symm).val (maskToFinset8 m) = (matroidRankS39 false m : ℝ) := by
      by_cases h128 : m ≤ 128
      · exact forcingB03_sound hg hm_lo h128
      · exact forcingB04_sound hg (by omega) (by omega)
    have hmask : maskToFinset8 m = Y := maskToFinset8_finsetToMask8 Y
    have hrk := s39Perm_r8Rank m hm_lt
    rw [hmask, finset_image_s39_cancel] at hrk
    change h.val ((maskToFinset8 m).image s39Perm.symm) = (matroidRankS39 false m : ℝ) at hval
    rw [hmask, finset_image_s39_cancel, hrk] at hval
    exact hval

end CoordinateBridge

/-! ## 2. Ideal `Z_d`-Stabilizer QSS Definition and Forward Direction (`→`) -/

section IdealQSSForward

/-- Helper embedding player index `p : Fin 7` (`A..Z`) into `Fin 9` (`1..7`, with `0 = R`, `8 = E`). -/
def playerToFin9 (p : Fin 7) : Fin 9 := ⟨p.val + 1, by omega⟩

private theorem playerToFin9_eq_castSucc_succ (p : Fin 7) :
    playerToFin9 p = (p.succ).castSucc := rfl

/-- An ideal `Z_d`-qudit stabilizer quantum secret sharing scheme (pure or mixed, with arbitrary
purifier `8 = E` and arbitrary reference register size `st.m 0`) for `Γ_F` (`isF = true`) or
`Γ_NF` (`isF = false`), matching M1 `r4_cost.tex` line 6 and `appK_qss.tex` line 143:
1. Nonzero secret entropy `0 < S(R)`.
2. Information ratio at most `1`: every share `p ∈ {A..Z}` has `log (dim share p) ≤ S(R)`.
3. Exact access conditions: every nonempty player subset `T ⊆ {A..Z}` satisfies
   `I(R; T) = 2 S(R)` if `T ∈ Γ`, and `I(R; T) = 0` otherwise. -/
structure IsIdealZdStabQSS (isF : Bool) {d : ℕ} [NeZero d] (st : ZdStabState d 9) : Prop where
  secret_pos : 0 < st.entropy {0}
  ideal_shares : ∀ p : Fin 7, (st.m (playerToFin9 p) : ℝ) * Real.log d ≤ st.entropy {0}
  access : ∀ T : Finset (Fin 7), T.Nonempty →
    let T9 := T.image playerToFin9
    st.entropy (insert 0 T9) =
      if isAuthCase isF (playerMask7 T) = true then st.entropy T9 - st.entropy {0}
      else st.entropy T9 + st.entropy {0}

/-- A common Fano line (authorized in both `Γ_F` and `Γ_NF`) containing player `p : Fin 7`. -/
private def commonFanoLine : Fin 7 → Finset (Fin 7)
  | 0 => {0, 1, 3} -- ABW
  | 1 => {0, 1, 3} -- ABW
  | 2 => {0, 2, 4} -- ACX
  | 3 => {0, 1, 3} -- ABW
  | 4 => {0, 2, 4} -- ACX
  | 5 => {1, 2, 5} -- BCY
  | 6 => {0, 5, 6} -- AYZ

private theorem commonFanoLine_spec :
    (∀ p : Fin 7, p ∈ commonFanoLine p) ∧
    (∀ (isF : Bool) (p : Fin 7), isAuthCase isF (playerMask7 (commonFanoLine p)) = true) ∧
    (∀ (isF : Bool) (p : Fin 7), isAuthCase isF (playerMask7 ((commonFanoLine p).erase p)) = false) ∧
    (∀ p : Fin 7, ((commonFanoLine p).erase p).Nonempty) := by
  decide

/-- Singleton stabilizer entropy upper bound: `st.entropy {i} ≤ st.m i * Real.log d`. -/
private theorem zdStabState_entropy_singleton_le {d n : ℕ} [NeZero d]
    (st : ZdStabState d n) (i : Fin n) :
    st.entropy {i} ≤ (st.m i : ℝ) * Real.log d := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := st.hd; omega)
  let projI : ZdPhase d st.m →+ LocZd d (st.m i) :=
    { toFun := fun v => v i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcard_eq : Nat.card ↥(st.L.map (projCoords ({i} : Finset (Fin n)))) =
      Nat.card ↥(st.L.map projI) := by
    let f : ↥(st.L.map (projCoords ({i} : Finset (Fin n)))) → ↥(st.L.map projI) :=
      fun ⟨v, hv⟩ => ⟨v i, by
        rcases hv with ⟨u, hu, rfl⟩
        exact ⟨u, hu, by simp [projCoords, projI]⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro ⟨v1, u1, hu1, rfl⟩ ⟨v2, u2, hu2, rfl⟩ h
        have hi : projCoords {i} u1 i = projCoords {i} u2 i := congrArg Subtype.val h
        apply Subtype.ext; funext j
        by_cases hj : j = i
        · subst hj; exact hi
        · simp [projCoords, hj]
      · rintro ⟨w, u, hu, rfl⟩
        exact ⟨⟨projCoords {i} u, ⟨u, hu, rfl⟩⟩, Subtype.ext (by dsimp only [f, projI]; simp [projCoords])⟩
    exact Nat.card_congr (Equiv.ofBijective f hf_bij)
  have hcard_le : Nat.card ↥(st.L.map projI) ≤ d ^ (2 * st.m i) := by
    have hsub : Nat.card ↥(st.L.map projI) ≤ Nat.card (LocZd d (st.m i)) :=
      Nat.card_le_card_of_injective (Subtype.val : ↥(st.L.map projI) → LocZd d (st.m i)) Subtype.val_injective
    have hloc : Nat.card (LocZd d (st.m i)) = d ^ (2 * st.m i) := by
      dsimp only [LocZd]
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card,
          Fintype.card_fin, ← pow_add, two_mul]
    exact hloc ▸ hsub
  have hpos_card : (0 : ℝ) < (Nat.card ↥(st.L.map (projCoords ({i} : Finset (Fin n)))) : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hlog_le : Real.log (Nat.card ↥(st.L.map (projCoords ({i} : Finset (Fin n)))) : ℝ) ≤
      (2 * st.m i : ℝ) * Real.log d := by
    have h1 : (Nat.card ↥(st.L.map (projCoords ({i} : Finset (Fin n)))) : ℝ) ≤ (d : ℝ) ^ (2 * st.m i) := by
      exact_mod_cast (hcard_eq ▸ hcard_le)
    calc Real.log (Nat.card ↥(st.L.map (projCoords ({i} : Finset (Fin n)))) : ℝ)
        ≤ Real.log ((d : ℝ) ^ (2 * st.m i)) := Real.log_le_log hpos_card h1
      _ = ((2 * st.m i : ℕ) : ℝ) * Real.log d := Real.log_pow (d : ℝ) (2 * st.m i)
      _ = (2 * st.m i : ℝ) * Real.log d := by push_cast; ring
  unfold ZdStabState.entropy
  rw [Finset.sum_singleton]
  linarith

/-- Restriction of a `Polymatroid 9` to `Fin 8` via `Fin.castSucc` (omitting purifier `8 = E`). -/
private def restrictPoly9to8 (h : Polymatroid 9) : Polymatroid 8 where
  val X := h.val (X.image Fin.castSucc)
  empty_zero := by simp [h.empty_zero]
  mono := fun hXY => h.mono (Finset.image_subset_image hXY)
  submod := fun X Y => by
    have hu : (X ∪ Y).image Fin.castSucc = X.image Fin.castSucc ∪ Y.image Fin.castSucc :=
      Finset.image_union X Y
    have hi : (X ∩ Y).image Fin.castSucc = X.image Fin.castSucc ∩ Y.image Fin.castSucc :=
      Finset.image_inter _ _ (fun _ _ h => Fin.castSucc_injective _ h)
    rw [hu, hi]
    exact h.submod _ _

/-- Positive scalar rescaling of a `Polymatroid n`. -/
private def scalePoly {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : Polymatroid n) : Polymatroid n where
  val X := c * h.val X
  empty_zero := by rw [h.empty_zero, mul_zero]
  mono := fun hXY => mul_le_mul_of_nonneg_left (h.mono hXY) hc
  submod := fun X Y => by
    have hsm := h.submod X Y
    nlinarith

/-- Forward half of M1 Proposition 1(iv): every ideal `Z_d`-stabilizer QSS scheme forces
`d = 2` (for `Γ_F`) or `Odd d` (for `Γ_NF`). -/
theorem prop1_iv_forward {isF : Bool} {d : ℕ} [NeZero d]
    {st : ZdStabState d 9} (hqss : IsIdealZdStabQSS isF st) :
    if isF then d = 2 else Odd d := by
  classical
  have hd : 2 ≤ d := st.hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogd : (0 : ℝ) < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  rcases lemma1_4_stab_lift st with ⟨V_lift, hAG_lift, hFT_lift, U_lift, _, hU_lift⟩
  let _ := hAG_lift
  let _ := hFT_lift
  let h8 : Polymatroid 8 := restrictPoly9to8 (subgroupPolymatroid U_lift)
  have hh8_eval : ∀ X : Finset (Fin 8),
      h8.val X = st.entropy (X.image Fin.castSucc) + ∑ i ∈ X, st.entropy {i.castSucc} := by
    intro X
    change (subgroupPolymatroid U_lift).val (X.image Fin.castSucc) = _
    rw [hU_lift (X.image Fin.castSucc)]
    unfold liftS ZdStabState.pureEntropy
    dsimp only
    rw [Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
  have hh8_sing : ∀ i : Fin 8, h8.val {i} = 2 * st.entropy {i.castSucc} := by
    intro i; rw [hh8_eval {i}, Finset.image_singleton, Finset.sum_singleton]; ring
  -- Step 1: Every player `p : Fin 7` has `st.entropy {p+1} = st.entropy {0}` and `st.m (p+1) * log d = st.entropy {0}`.
  have hshare_eq : ∀ p : Fin 7,
      st.entropy {playerToFin9 p} = st.entropy {0} ∧
      (st.m (playerToFin9 p) : ℝ) * Real.log d = st.entropy {0} := by
    intro p
    let L := commonFanoLine p
    let K := L.erase p
    have hpL : p ∈ L := commonFanoLine_spec.1 p
    have hL_auth : isAuthCase isF (playerMask7 L) = true := commonFanoLine_spec.2.1 isF p
    have hK_unauth : isAuthCase isF (playerMask7 K) = false := commonFanoLine_spec.2.2.1 isF p
    have hK_ne : K.Nonempty := commonFanoLine_spec.2.2.2 p
    have hL_ne : L.Nonempty := ⟨p, hpL⟩
    let L8 : Finset (Fin 8) := L.image Fin.succ
    let K8 : Finset (Fin 8) := K.image Fin.succ
    have h0L8 : (0 : Fin 8) ∉ L8 := by
      simp only [L8, Finset.mem_image, not_exists, not_and]
      intro q _ h; exact Fin.succ_ne_zero q h
    have h0K8 : (0 : Fin 8) ∉ K8 := by
      simp only [K8, Finset.mem_image, not_exists, not_and]
      intro q _ h; exact Fin.succ_ne_zero q h
    have himg_L : L8.image Fin.castSucc = L.image playerToFin9 := by
      ext x; simp [L8, playerToFin9_eq_castSucc_succ]
    have himg_K : K8.image Fin.castSucc = K.image playerToFin9 := by
      ext x; simp [K8, playerToFin9_eq_castSucc_succ]
    have hacc_L := hqss.access L hL_ne
    simp only [hL_auth, ↓reduceIte] at hacc_L
    have hacc_K := hqss.access K hK_ne
    simp only [hK_unauth, Bool.false_eq_true, ↓reduceIte] at hacc_K
    have hh_0L : h8.val (insert 0 L8) = h8.val L8 := by
      rw [hh8_eval (insert 0 L8), hh8_eval L8, Finset.image_insert, Finset.sum_insert h0L8, himg_L]
      change st.entropy (insert 0 (L.image playerToFin9)) + (st.entropy {0} + _) = _
      rw [hacc_L]; ring
    have hh_0K : h8.val (insert 0 K8) = h8.val K8 + 2 * st.entropy {0} := by
      rw [hh8_eval (insert 0 K8), hh8_eval K8, Finset.image_insert, Finset.sum_insert h0K8, himg_K]
      change st.entropy (insert 0 (K.image playerToFin9)) + (st.entropy {0} + _) = _
      rw [hacc_K]; ring
    have hmono : h8.val (insert 0 K8) ≤ h8.val (insert 0 L8) :=
      h8.mono (Finset.insert_subset_insert 0 (Finset.image_subset_image (Finset.erase_subset p L)))
    have hunion : K8 ∪ {p.succ} = L8 := by
      ext x; simp only [K8, L8, K, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (⟨q, ⟨_, hqL⟩, rfl⟩ | rfl)
        · exact ⟨q, hqL, rfl⟩
        · exact ⟨p, hpL, rfl⟩
      · rintro ⟨q, hqL, rfl⟩
        by_cases hqp : q = p
        · subst hqp; right; rfl
        · left; exact ⟨q, ⟨hqp, hqL⟩, rfl⟩
    have hsub : h8.val L8 ≤ h8.val K8 + h8.val {p.succ} := by
      rw [← hunion]; exact h8.subadd K8 {p.succ}
    have hs_ge : st.entropy {0} ≤ st.entropy {playerToFin9 p} := by
      have hsing := hh8_sing p.succ
      rw [← playerToFin9_eq_castSucc_succ] at hsing
      linarith
    have hs_le : st.entropy {playerToFin9 p} ≤ (st.m (playerToFin9 p) : ℝ) * Real.log d :=
      zdStabState_entropy_singleton_le st (playerToFin9 p)
    have hid := hqss.ideal_shares p
    exact ⟨by linarith, by linarith⟩
  -- Step 2: Uniform share size `m_sec ≥ 1` and `st.entropy {0} = m_sec * log d`.
  let m_sec : ℕ := st.m (playerToFin9 0)
  have hsR_eq : st.entropy {0} = (m_sec : ℝ) * Real.log d := (hshare_eq 0).2.symm
  have hm_eq : ∀ p : Fin 7, st.m (playerToFin9 p) = m_sec := by
    intro p
    have h1 : (st.m (playerToFin9 p) : ℝ) * Real.log d = (m_sec : ℝ) * Real.log d :=
      (hshare_eq p).2.trans hsR_eq
    have h2 : (st.m (playerToFin9 p) : ℝ) = (m_sec : ℝ) := mul_right_cancel₀ hlogd.ne' h1
    exact_mod_cast h2
  have hm_sec_pos : 1 ≤ m_sec := by
    by_contra h0
    have hmz : m_sec = 0 := by omega
    rw [hmz, Nat.cast_zero, zero_mul] at hsR_eq
    linarith [hqss.secret_pos]
  -- Step 3: Rescale `h8` by `1 / (2 * S(R))` and invoke Lemma 10.3 (`lemma10_3_forcing_ag32` / `r8`).
  have h2sR_pos : 0 < 2 * st.entropy {0} := by linarith [hqss.secret_pos]
  let g : Polymatroid 8 := scalePoly (inv_nonneg.mpr h2sR_pos.le) h8
  have hg_hyp : IdealQSSPolymatroidHyp isF g := by
    refine ⟨fun i => ?_, fun T hT => ?_⟩
    · change (2 * st.entropy {0})⁻¹ * h8.val {i} = 1
      rw [hh8_sing i]
      by_cases hi0 : i = 0
      · subst hi0; change (2 * st.entropy {0})⁻¹ * (2 * st.entropy {0}) = 1; field_simp [hqss.secret_pos.ne']
      · let p : Fin 7 := ⟨i.val - 1, by have := i.2; have : i.val ≠ 0 := fun h => hi0 (Fin.ext h); omega⟩
        have hip : i.castSucc = playerToFin9 p := by
          apply Fin.ext; dsimp [playerToFin9, p]
          have : i.val ≠ 0 := fun h => hi0 (Fin.ext h); omega
        rw [hip, (hshare_eq p).1]
        field_simp [hqss.secret_pos.ne']
    · change (2 * st.entropy {0})⁻¹ * h8.val (insert 0 (T.image Fin.succ)) -
          (2 * st.entropy {0})⁻¹ * h8.val (T.image Fin.succ) = _
      have h0T : (0 : Fin 8) ∉ T.image Fin.succ := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro q _ h; exact Fin.succ_ne_zero q h
      have himg : (T.image Fin.succ).image Fin.castSucc = T.image playerToFin9 := by
        ext x; simp [playerToFin9_eq_castSucc_succ]
      rw [hh8_eval (insert 0 (T.image Fin.succ)), hh8_eval (T.image Fin.succ),
          Finset.image_insert, Finset.sum_insert h0T, himg]
      change (2 * st.entropy {0})⁻¹ * (st.entropy (insert 0 (T.image playerToFin9)) + (st.entropy {0} + _)) - _ = _
      rw [hqss.access T hT]
      cases ha : isAuthCase isF (playerMask7 T)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : st.entropy {0} ≠ 0 := hqss.secret_pos.ne'
        field_simp [hne]; ring
      · simp only [↓reduceIte]; ring
  let rFn : Finset (Fin 8) → ℕ := fun X => if isF then Layer3.ag32Rank X else Layer3.r8Rank X
  have hg_eq : ∀ X : Finset (Fin 8), g.val X = (rFn X : ℝ) := by
    intro X
    cases isF
    · simpa [rFn] using lemma10_3_forcing_r8 hg_hyp X
    · simpa [rFn] using lemma10_3_forcing_ag32 hg_hyp X
  -- Step 4: Project `st.L` into `L0 : AddSubgroup (V_R × (Fin 7 → V))` with `V_R = LocZd d (st.m 0)`, `V = LocZd d m_sec`.
  let V_R := LocZd d (st.m 0)
  let V := LocZd d m_sec
  let castLoc : ∀ p : Fin 7, LocZd d (st.m (playerToFin9 p)) →+ V := fun p =>
    { toFun := fun v => (fun k => v.1 ⟨k.val, (hm_eq p).symm ▸ k.2⟩, fun k => v.2 ⟨k.val, (hm_eq p).symm ▸ k.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcastLoc_bij : ∀ p : Fin 7, Function.Bijective (castLoc p) := fun p => by
    refine ⟨fun a b h => ?_, fun w => ?_⟩
    · apply Prod.ext <;> funext k
      · exact congrFun (congrArg Prod.fst h) ⟨k.val, (hm_eq p) ▸ k.2⟩
      · exact congrFun (congrArg Prod.snd h) ⟨k.val, (hm_eq p) ▸ k.2⟩
    · refine ⟨(fun k => w.1 ⟨k.val, (hm_eq p) ▸ k.2⟩, fun k => w.2 ⟨k.val, (hm_eq p) ▸ k.2⟩), ?_⟩
      apply Prod.ext <;> funext k <;> rfl
  let proj8 : ZdPhase d st.m →+ V_R × (Fin 7 → V) :=
    { toFun := fun u => (u 0, fun p => castLoc p (u (playerToFin9 p)))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let L0 : AddSubgroup (V_R × (Fin 7 → V)) := st.L.map proj8
  -- Relate `|L0.map (prRT T)|` to `|st.L.map (projCoords (insert 0 (T.image playerToFin9)))|`.
  have hcard_L0_eq : ∀ T : Finset (Fin 7),
      Nat.card ↥(L0.map (prRT T)) =
        Nat.card ↥(st.L.map (projCoords (insert 0 (T.image playerToFin9)))) := by
    intro T
    let X9 := insert (0 : Fin 9) (T.image playerToFin9)
    let φ : ↥(st.L.map (projCoords X9)) → ↥(L0.map (prRT T)) := fun ⟨w, hw⟩ =>
      ⟨(w 0, fun p => castLoc p.1 (w (playerToFin9 p.1))), by
        rcases hw with ⟨u, hu, rfl⟩
        refine ⟨proj8 u, ⟨u, hu, rfl⟩, ?_⟩
        apply Prod.ext
        · have h0 : (0 : Fin 9) ∈ X9 := Finset.mem_insert_self 0 _
          simp [prRT, proj8, projCoords, h0]
        · funext p
          have hmem : playerToFin9 p.1 ∈ X9 := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ p.2)
          simp [prRT, proj8, projCoords, hmem]⟩
    have hφ_bij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · rintro ⟨_, u1, hu1, rfl⟩ ⟨_, u2, hu2, rfl⟩ h
        have hval := congrArg Subtype.val h
        apply Subtype.ext; funext i
        by_cases hi : i ∈ X9
        · rcases Finset.mem_insert.mp hi with rfl | hT
          · simpa [φ, projCoords, hi] using congrArg Prod.fst hval
          · rcases Finset.mem_image.mp hT with ⟨p, hp, rfl⟩
            have hp_eq : castLoc p (projCoords X9 u1 (playerToFin9 p)) =
                castLoc p (projCoords X9 u2 (playerToFin9 p)) :=
              congrFun (congrArg Prod.snd hval) ⟨p, hp⟩
            exact (hcastLoc_bij p).1 hp_eq
        · simp [projCoords, hi]
      · rintro ⟨_, _, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨⟨projCoords X9 u, ⟨u, hu, rfl⟩⟩, Subtype.ext ?_⟩
        dsimp only [φ]
        apply Prod.ext
        · have h0 : (0 : Fin 9) ∈ X9 := Finset.mem_insert_self 0 _
          simp [prRT, proj8, projCoords, h0]
        · funext p
          have hmem : playerToFin9 p.1 ∈ X9 := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ p.2)
          simp [prRT, proj8, projCoords, hmem]
    exact (Nat.card_congr (Equiv.ofBijective φ hφ_bij)).symm
  -- Step 5: Compute `Nat.card ↥(L0.map (prRT T))` from `hg_eq`.
  have hcard_L0_pow : ∀ T : Finset (Fin 7),
      Nat.card ↥(L0.map (prRT T)) =
        d ^ (st.m 0 + m_sec + 2 * m_sec * (rFn (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩)) - 1)) := by
    intro T
    let T8 : Finset (Fin 8) := T.map ⟨Fin.succ, Fin.succ_injective _⟩
    let X8 : Finset (Fin 8) := insert 0 T8
    let X9 : Finset (Fin 9) := insert 0 (T.image playerToFin9)
    have h0T8 : (0 : Fin 8) ∉ T8 := by
      simp only [T8, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro q _ h; exact Fin.succ_ne_zero q h
    have hX8_img : X8.image Fin.castSucc = X9 := by
      ext x; simp [X8, X9, T8, playerToFin9_eq_castSucc_succ]
    have hsum_ent : ∑ i ∈ X8, st.entropy {i.castSucc} = ((1 + T.card : ℕ) : ℝ) * ((m_sec : ℝ) * Real.log d) := by
      rw [Finset.sum_insert h0T8]
      have hT8_sum : ∑ i ∈ T8, st.entropy {i.castSucc} = (T.card : ℝ) * ((m_sec : ℝ) * Real.log d) := by
        rw [Finset.sum_map]
        have hterm : ∀ p ∈ T, st.entropy {((⟨Fin.succ, Fin.succ_injective _⟩ : Fin 7 ↪ Fin 8) p).castSucc} =
            (m_sec : ℝ) * Real.log d := fun p _ => by
          change st.entropy {playerToFin9 p} = (m_sec : ℝ) * Real.log d
          rw [(hshare_eq p).1, hsR_eq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      rw [hT8_sum]
      change st.entropy {0} + _ = _
      rw [hsR_eq]; push_cast; ring
    have hsum_m : ∑ i ∈ X9, (st.m i : ℝ) = (st.m 0 : ℝ) + (T.card : ℝ) * (m_sec : ℝ) := by
      have h0T9 : (0 : Fin 9) ∉ T.image playerToFin9 := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro p _ h; exact absurd (congrArg Fin.val h) (by dsimp [playerToFin9]; omega)
      rw [Finset.sum_insert h0T9, Finset.sum_image (fun a _ b _ h => by
        exact Fin.ext (by have := congrArg Fin.val h; dsimp [playerToFin9] at this; omega))]
      have hterm : ∀ p ∈ T, (st.m (playerToFin9 p) : ℝ) = (m_sec : ℝ) := fun p _ => by
        rw [hm_eq p]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hh8_X8 : h8.val X8 = 2 * ((m_sec : ℝ) * Real.log d) * (rFn X8 : ℝ) := by
      have hgX := hg_eq X8
      change (2 * st.entropy {0})⁻¹ * h8.val X8 = (rFn X8 : ℝ) at hgX
      have h2ne : 2 * st.entropy {0} ≠ 0 := h2sR_pos.ne'
      have h1 : h8.val X8 = 2 * st.entropy {0} * (rFn X8 : ℝ) := by
        calc h8.val X8 = (2 * st.entropy {0}) * ((2 * st.entropy {0})⁻¹ * h8.val X8) := by
              rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
          _ = 2 * st.entropy {0} * (rFn X8 : ℝ) := by rw [hgX]
      rw [h1, hsR_eq]
    have hr_pos : 1 ≤ rFn X8 := by
      have hcard_pos : 1 ≤ X8.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 T8⟩
      dsimp only [rFn, Layer3.ag32Rank, Layer3.r8Rank]
      split_ifs <;> omega
    have hlog_card : Real.log (Nat.card ↥(st.L.map (projCoords X9)) : ℝ) =
        Real.log ((d : ℝ) ^ (st.m 0 + m_sec + 2 * m_sec * (rFn X8 - 1))) := by
      have h1 := hh8_eval X8
      rw [hX8_img, hsum_ent, hh8_X8] at h1
      have hent : st.entropy X9 =
          Real.log (Nat.card ↥(st.L.map (projCoords X9)) : ℝ) -
            ((st.m 0 : ℝ) + (T.card : ℝ) * (m_sec : ℝ)) * Real.log d := by
        unfold ZdStabState.entropy; rw [hsum_m]
      rw [Real.log_pow]
      have hsub_nat : ((rFn X8 - 1 : ℕ) : ℝ) = (rFn X8 : ℝ) - 1 := by
        rw [Nat.cast_sub hr_pos, Nat.cast_one]
      push_cast at h1 ⊢
      rw [hsub_nat]
      linarith
    have hpos_lhs : (0 : ℝ) < (Nat.card ↥(st.L.map (projCoords X9)) : ℝ) :=
      Nat.cast_pos.mpr Nat.card_pos
    have hpos_rhs : (0 : ℝ) < (d : ℝ) ^ (st.m 0 + m_sec + 2 * m_sec * (rFn X8 - 1)) :=
      pow_pos hd_pos _
    have hreal_eq : (Nat.card ↥(st.L.map (projCoords X9)) : ℝ) =
        (d : ℝ) ^ (st.m 0 + m_sec + 2 * m_sec * (rFn X8 - 1)) := by
      have hexp := congrArg Real.exp hlog_card
      rwa [Real.exp_log hpos_lhs, Real.exp_log hpos_rhs] at hexp
    rw [hcard_L0_eq T]
    exact_mod_cast hreal_eq
  have hcard_V : Nat.card V = d ^ (2 * m_sec) := by
    dsimp only [V, LocZd]
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, ← pow_add, two_mul]
  have hcard_R : Nat.card ↥(L0.map (AddMonoidHom.fst V_R (Fin 7 → V))) = d ^ (st.m 0 + m_sec) := by
    have h0 := hcard_L0_pow ∅
    have hr0 : rFn (insert 0 ((∅ : Finset (Fin 7)).map ⟨Fin.succ, Fin.succ_injective _⟩)) = 1 := by
      cases isF <;> decide
    rw [hr0] at h0
    simp only [Nat.sub_self, mul_zero, add_zero] at h0
    have hfst_eq : Nat.card ↥(L0.map (prRT ∅)) = Nat.card ↥(L0.map (AddMonoidHom.fst V_R (Fin 7 → V))) := by
      let ψ : ↥(L0.map (prRT ∅)) → ↥(L0.map (AddMonoidHom.fst V_R (Fin 7 → V))) := fun ⟨y, hy⟩ =>
        ⟨y.1, by rcases hy with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩⟩
      have hψ_bij : Function.Bijective ψ := by
        refine ⟨?_, ?_⟩
        · rintro ⟨_, u1, hu1, rfl⟩ ⟨_, u2, hu2, rfl⟩ h
          have h1 : u1.1 = u2.1 := congrArg Subtype.val h
          apply Subtype.ext; apply Prod.ext
          · exact h1
          · funext p; exact False.elim (Finset.notMem_empty p.1 p.2)
        · rintro ⟨r, u, hu, rfl⟩
          exact ⟨⟨prRT ∅ u, ⟨u, hu, rfl⟩⟩, Subtype.ext rfl⟩
      exact Nat.card_congr (Equiv.ofBijective ψ hψ_bij)
    exact hfst_eq.symm.trans h0
  have h_proj : ∀ T : Finset (Fin 7),
      Nat.card ↥(L0.map (prRT T)) =
        Nat.card ↥(L0.map (AddMonoidHom.fst V_R (Fin 7 → V))) *
          (Nat.card V) ^ (rFn (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩)) - 1) := by
    intro T
    rw [hcard_L0_pow T, hcard_R, hcard_V, ← pow_mul, ← pow_add]
  -- Step 6: Invoke `Layer3.mkAbelianPhaseSpaceCommon` + `lemma10_4_ag32_two_torsion` / `lemma10_4_r8_odd_card`!
  cases isF
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hc : AbelianPhaseSpaceCommon V_R V L0 :=
      Layer3.mkAbelianPhaseSpaceCommon L0 Layer3.r8Rank
        (by simpa [rFn] using h_proj)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hWXY : Nat.card ↥(L0.map (prRT {3, 4, 5})) =
        Nat.card ↥(L0.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 3 := by
      simpa [rFn, Layer3.r8Rank, Layer3.r8Planes, Layer3.ag32Planes] using h_proj {3, 4, 5}
    have hoddV : Odd (Fintype.card V) := (lemma10_4_r8_odd_card L0 hc hWXY).2
    have hcard_V_eq : Fintype.card V = d ^ (2 * m_sec) := by
      rw [← Nat.card_eq_fintype_card, hcard_V]
    rw [hcard_V_eq] at hoddV
    exact Odd.of_dvd_nat hoddV (dvd_pow_self d (by omega))
  · simp only [↓reduceIte]
    have hc : AbelianPhaseSpaceCommon V_R V L0 :=
      Layer3.mkAbelianPhaseSpaceCommon L0 Layer3.ag32Rank
        (by simpa [rFn] using h_proj)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hWXY : Nat.card ↥(L0.map (prRT {3, 4, 5})) =
        Nat.card ↥(L0.map (AddMonoidHom.fst V_R (Fin 7 → V))) * (Nat.card V) ^ 2 := by
      simpa [rFn, Layer3.ag32Rank, Layer3.ag32Planes] using h_proj {3, 4, 5}
    have h2tor := lemma10_4_ag32_two_torsion L0 hc hWXY
    let v0 : V := (fun _ => (1 : ZMod d), fun _ => 0)
    have hv0 := h2tor v0
    have h2eq : ((2 : ℕ) : ZMod d) = 0 := by
      have hcoord : (2 : ℕ) • (1 : ZMod d) = 0 :=
        congrFun (congrArg Prod.fst hv0) ⟨0, by omega⟩
      simpa [nsmul_eq_mul] using hcoord
    have hdvd2 : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp h2eq
    have hle2 : d ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega

end IdealQSSForward

/-! ## 3. Converse Construction (`←`): Permuted Cube CSS State via `CubeSmith255` -/

section IdealQSSConverse

/-- Swap indices `4` (`Y = (0,1,1)` in `cubePt 2`) and `6` (`W = (1,1,0)` in `cubePt 2`)
so coordinates `0..7` align with `Layer3Spec.cubeCoord` (`R, A, B, C, W, X, Y, Z`). -/
def swap46 : Equiv.Perm (Fin 8) := Equiv.swap (4 : Fin 8) 6

/-- Local qudit counts `(1, 1, 1, 1, 1, 1, 1, 1, 0)` on `Fin 9` (pure 8-qudit state padded with trivial `E`). -/
def cubePadSizes : Fin 9 → ℕ :=
  fun i => if i.val < 8 then 1 else 0

/-- Embed an 8-party `1`-qudit-per-site phase space into `ZdPhase d cubePadSizes` with `swap46`. -/
def pad8to9Hom (d : ℕ) :
    ZdPhase d (fun _ : Fin 8 => 1) →+ ZdPhase d cubePadSizes where
  toFun v i :=
    if h : i.val < 8 then
      (fun _ => (v (swap46 ⟨i.val, h⟩)).1 0,
       fun _ => (v (swap46 ⟨i.val, h⟩)).2 0)
    else (fun k => False.elim (by have := k.2; simp [cubePadSizes, h] at this),
          fun k => False.elim (by have := k.2; simp [cubePadSizes, h] at this))
  map_zero' := by
    funext i
    by_cases h : i.val < 8
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]; apply Prod.ext <;> funext k <;>
        exact False.elim (by have := k.2; simp [cubePadSizes, h] at this)
  map_add' u v := by
    funext i
    by_cases h : i.val < 8
    · simp only [Pi.add_apply, h, ↓reduceDIte]; rfl
    · simp only [Pi.add_apply, h, ↓reduceDIte]; apply Prod.ext <;> funext k <;>
        exact False.elim (by have := k.2; simp [cubePadSizes, h] at this)

/-- Inverse projection from `ZdPhase d cubePadSizes` back to `ZdPhase d (fun _ : Fin 8 => 1)`. -/
def unpad9to8Hom (d : ℕ) :
    ZdPhase d cubePadSizes →+ ZdPhase d (fun _ : Fin 8 => 1) where
  toFun w j :=
    let i : Fin 9 := (swap46 j).castSucc
    have hi : 0 < cubePadSizes i := by
      dsimp [cubePadSizes, i]; simp only [(swap46 j).2, ↓reduceIte]; decide
    (fun _ => (w i).1 ⟨0, hi⟩,
     fun _ => (w i).2 ⟨0, hi⟩)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem unpad_pad (d : ℕ) (v : ZdPhase d (fun _ : Fin 8 => 1)) :
    unpad9to8Hom d (pad8to9Hom d v) = v := by
  funext j
  have hlt : ((swap46 j).castSucc : Fin 9).val < 8 := (swap46 j).2
  have hsw : ∀ h' : ((swap46 j).castSucc : Fin 9).val < 8,
      swap46 ⟨((swap46 j).castSucc : Fin 9).val, h'⟩ = j := fun _ => by
    change swap46 (swap46 j) = j; simp [swap46]
  apply Prod.ext <;> funext k <;> (
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp only [unpad9to8Hom, pad8to9Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hlt, ↓reduceDIte]
    rw [hsw])

private theorem pad_unpad (d : ℕ) (w : ZdPhase d cubePadSizes) :
    pad8to9Hom d (unpad9to8Hom d w) = w := by
  have heval : ∀ (i1 i2 : Fin 9) (heq : i1 = i2) (h1 : 0 < cubePadSizes i1)
      (k2 : Fin (cubePadSizes i2)),
      (w i1).1 ⟨0, h1⟩ = (w i2).1 k2 ∧ (w i1).2 ⟨0, h1⟩ = (w i2).2 k2 := by
    rintro i1 _ rfl h1 k2
    have hk : (⟨0, h1⟩ : Fin (cubePadSizes i1)) = k2 := by
      apply Fin.ext
      change 0 = k2.val
      have h1' : 0 < if i1.val < 8 then 1 else 0 := h1
      have h2' : k2.val < if i1.val < 8 then 1 else 0 := k2.2
      split_ifs at h1' h2' <;> omega
    rw [hk]; exact ⟨rfl, rfl⟩
  funext i
  by_cases h : i.val < 8
  · have hi_eq : (swap46 (swap46 ⟨i.val, h⟩)).castSucc = i := Fin.ext (by
      change (swap46 (swap46 ⟨i.val, h⟩)).val = i.val; simp [swap46])
    simp only [pad8to9Hom, unpad9to8Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, ↓reduceDIte]
    apply Prod.ext <;> funext k
    · exact (heval _ i hi_eq _ k).1
    · exact (heval _ i hi_eq _ k).2
  · simp only [pad8to9Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, ↓reduceDIte]
    apply Prod.ext <;> funext k <;>
      exact False.elim (by have := k.2; simp [cubePadSizes, h] at this)

private theorem ωZd_pad8to9 {d : ℕ} (u v : ZdPhase d (fun _ : Fin 8 => 1)) :
    ωZd (pad8to9Hom d u) (pad8to9Hom d v) = ωZd u v := by
  unfold ωZd
  have hsplit : ∑ i : Fin 9, ωLocZd (pad8to9Hom d u i) (pad8to9Hom d v i) =
      ∑ j : Fin 8, ωLocZd (pad8to9Hom d u j.castSucc) (pad8to9Hom d v j.castSucc) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ωLocZd (pad8to9Hom d u (Fin.last 8)) (pad8to9Hom d v (Fin.last 8)) = 0 := by
      unfold ωLocZd
      refine Finset.sum_eq_zero fun k _ => False.elim (by have := k.2; simp [cubePadSizes] at this)
    rw [hlast, add_zero]
  rw [hsplit]
  have hterm : ∀ j : Fin 8,
      ωLocZd (pad8to9Hom d u j.castSucc) (pad8to9Hom d v j.castSucc) =
        ωLocZd (u (swap46 j)) (v (swap46 j)) := by
    intro j
    unfold ωLocZd
    have hlt : j.castSucc.val < 8 := j.2
    let k0 : Fin (cubePadSizes j.castSucc) := ⟨0, by change 0 < if j.val < 8 then 1 else 0; simp only [j.2, ↓reduceIte]; decide⟩
    have huniv : (Finset.univ : Finset (Fin (cubePadSizes j.castSucc))) = {k0} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext
      have hk : k.val < if j.val < 8 then 1 else 0 := k.2
      simp only [j.2, ↓reduceIte] at hk; dsimp [k0]; omega
    rw [huniv, Finset.sum_singleton, Fin.sum_univ_one]
    simp only [pad8to9Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hlt, ↓reduceDIte]
    rfl
  simp_rw [hterm]
  exact Equiv.sum_comp swap46 (fun j => ωLocZd (u j) (v j))

/-- The permuted, 9-system-padded affine cube CSS stabilizer state for any `d ≥ 2`. -/
noncomputable def cubeQSSState9 {d : ℕ} [NeZero d] (hd : 2 ≤ d) : ZdStabState d 9 where
  hd := hd
  m := cubePadSizes
  L := (genCubeCSSState 2 d hd).L.map (pad8to9Hom d)
  lagrangian := by
    let st8 : ZdStabState d 8 := genCubeCSSState 2 d hd
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [ωZd_pad8to9]
      have hu' : u ∈ orthZd st8.L := st8.lagrangian ▸ hu
      exact hu' v hv
    · intro horth
      refine ⟨unpad9to8Hom d w, ?_, pad_unpad d w⟩
      rw [st8.lagrangian]
      intro (v : ZdPhase d (fun _ : Fin 8 => 1)) hv
      have h1 : ωZd (pad8to9Hom d v) w = 0 := horth (pad8to9Hom d v) ⟨v, hv, rfl⟩
      rw [← pad_unpad d w, ωZd_pad8to9] at h1
      exact h1

private theorem mem_image_inj_iff {α β : Type*} [DecidableEq β] {s : Finset α}
    {f : α → β} (hf : Function.Injective f) {a : α} :
    f a ∈ s.image f ↔ a ∈ s :=
  ⟨fun h => by rcases Finset.mem_image.mp h with ⟨x, hx, hxa⟩; exact hf hxa ▸ hx,
   fun h => Finset.mem_image_of_mem f h⟩

private theorem cubeQSSState9_entropy {d : ℕ} [NeZero d] (hd : 2 ≤ d) (X : Finset (Fin 8)) :
    (cubeQSSState9 hd).entropy (X.image Fin.castSucc) =
      2 * codeRank (genCubeCode 2 d) (X.image swap46) - (X.card : ℝ) * Real.log d := by
  classical
  let st8 : ZdStabState d 8 := genCubeCSSState 2 d hd
  have hsd := (lemma4_2_cube_selfdual (t := 2) (N := d) le_rfl hd (Nat.coprime_one_left d)).2.2.1 (X.image swap46)
  have hcard_eq : (X.image swap46).card = X.card := Finset.card_image_of_injective X swap46.injective
  rw [hcard_eq] at hsd
  rw [← hsd]
  unfold ZdStabState.entropy
  have hsum_eq : ∑ i ∈ X.image Fin.castSucc, ((cubeQSSState9 hd).m i : ℝ) =
      ∑ j ∈ X.image swap46, (st8.m j : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h),
        Finset.sum_image (fun _ _ _ _ h => swap46.injective h)]
    have h1 : ∀ j ∈ X, ((cubeQSSState9 hd).m j.castSucc : ℝ) = 1 := fun j _ => by
      change (cubePadSizes j.castSucc : ℝ) = 1; simp [cubePadSizes, j.2]
    have h2 : ∀ j ∈ X, (st8.m (swap46 j) : ℝ) = 1 := fun j _ => by
      change ((1 : ℕ) : ℝ) = 1; norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  have hproj_card :
      Nat.card ↥((cubeQSSState9 hd).L.map (projCoords (X.image Fin.castSucc))) =
        Nat.card ↥(st8.L.map (projCoords (X.image swap46))) := by
    have h_coord : ∀ (u : ZdPhase d (fun _ : Fin 8 => 1)) (i : Fin 9),
        pad8to9Hom d (projCoords (X.image swap46) u) i =
          projCoords (X.image Fin.castSucc) (pad8to9Hom d u) i := by
      intro u i
      by_cases h : i.val < 8
      · let j : Fin 8 := ⟨i.val, h⟩
        have hij : i = j.castSucc := Fin.ext rfl
        by_cases hj : j ∈ X
        · have hi1 : i ∈ X.image Fin.castSucc := by rw [hij]; exact Finset.mem_image_of_mem _ hj
          have hi2 : swap46 j ∈ X.image swap46 := Finset.mem_image_of_mem _ hj
          simp only [projCoords, pad8to9Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, hi1, ↓reduceDIte, ↓reduceIte]
          change (fun _ => (if swap46 j ∈ X.image swap46 then u (swap46 j) else 0).1 0,
                  fun _ => (if swap46 j ∈ X.image swap46 then u (swap46 j) else 0).2 0) = _
          simp only [hi2, ↓reduceIte]; rfl
        · have hi1 : i ∉ X.image Fin.castSucc := by
            rw [hij, mem_image_inj_iff (Fin.castSucc_injective 8)]; exact hj
          have hi2 : swap46 j ∉ X.image swap46 := by
            rw [mem_image_inj_iff swap46.injective]; exact hj
          simp only [projCoords, pad8to9Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, hi1, ↓reduceDIte, ↓reduceIte]
          change (fun _ => (if swap46 j ∈ X.image swap46 then u (swap46 j) else 0).1 0,
                  fun _ => (if swap46 j ∈ X.image swap46 then u (swap46 j) else 0).2 0) = 0
          simp only [hi2, ↓reduceIte]; rfl
      · apply Prod.ext <;> funext k <;> (
          have hk : k.val < if i.val < 8 then 1 else 0 := k.2
          simp only [h, ↓reduceIte] at hk; omega)
    let f : ↥(st8.L.map (projCoords (X.image swap46))) →
        ↥((cubeQSSState9 hd).L.map (projCoords (X.image Fin.castSucc))) := fun ⟨(v : ZdPhase d (fun _ : Fin 8 => 1)), hv⟩ =>
      ⟨pad8to9Hom d v, by
        rcases hv with ⟨(u : ZdPhase d (fun _ : Fin 8 => 1)), hu, rfl⟩
        exact ⟨pad8to9Hom d u, ⟨u, hu, rfl⟩, funext fun i => (h_coord u i).symm⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro a b h
        have hv : pad8to9Hom d a.1 = pad8to9Hom d b.1 := congrArg Subtype.val h
        have hu := congrArg (unpad9to8Hom d) hv
        exact Subtype.ext ((unpad_pad d a.1).symm.trans (hu.trans (unpad_pad d b.1)))
      · rintro ⟨w, _, ⟨(u : ZdPhase d (fun _ : Fin 8 => 1)), hu, rfl⟩, rfl⟩
        refine ⟨⟨projCoords (X.image swap46) u, ⟨u, hu, rfl⟩⟩, Subtype.ext ?_⟩
        dsimp only [f]
        exact funext fun i => h_coord u i
    exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  rw [hproj_card, hsum_eq]

/-- Pure-kernel check: every witness `w` in `cubeSmithWits255` has `w.diag` equal to
`[1, 1, 1, 2]` for masks `113` (`RWXY`) and `142` (`ABCZ`), and all `1`s of length
`ag32Rank X = r8Rank X ≤ (maskRows8 mask).length` otherwise. -/
private def checkCubeDiagTable : Nat → List CubeSmithWit → Bool
  | _, [] => true
  | m, w :: ws =>
    let nr := (maskRows8 m).length
    let ok :=
      if Nat.beq m 113 || Nat.beq m 142 then
        Nat.beq w.diag.length 4 && Nat.ble 4 nr &&
        zEqB (listGetD (Int.ofNat 0) w.diag 0) (Int.ofNat 1) &&
        zEqB (listGetD (Int.ofNat 0) w.diag 1) (Int.ofNat 1) &&
        zEqB (listGetD (Int.ofNat 0) w.diag 2) (Int.ofNat 1) &&
        zEqB (listGetD (Int.ofNat 0) w.diag 3) (Int.ofNat 2)
      else
        Nat.ble w.diag.length 4 && Nat.ble w.diag.length nr &&
        w.diag.all (fun x => zEqB x (Int.ofNat 1))
    ok && checkCubeDiagTable (Nat.add m 1) ws

private theorem checkCubeDiagTable_append {l1 l2 : List CubeSmithWit} {s : Nat}
    (h1 : checkCubeDiagTable s l1 = true) (h2 : checkCubeDiagTable (s + l1.length) l2 = true) :
    checkCubeDiagTable s (l1 ++ l2) = true := by
  induction l1 generalizing s with
  | nil => simpa using h2
  | cons w ws ih =>
    simp only [List.cons_append, checkCubeDiagTable, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 ?_⟩
    have heq : Nat.add s 1 + ws.length = s + (w :: ws).length := by
      change s + 1 + ws.length = s + (ws.length + 1); omega
    rwa [heq]

private theorem cubeDiag_c0 : checkCubeDiagTable 1 cubeSmithChunk0 = true := by rfl
private theorem cubeDiag_c1 : checkCubeDiagTable 65 cubeSmithChunk1 = true := by rfl
private theorem cubeDiag_c2 : checkCubeDiagTable 129 cubeSmithChunk2 = true := by rfl
private theorem cubeDiag_c3 : checkCubeDiagTable 193 cubeSmithChunk3 = true := by rfl

private theorem cubeDiag_all_ok : checkCubeDiagTable 1 cubeSmithWits255 = true := by
  unfold cubeSmithWits255
  have h01 := checkCubeDiagTable_append cubeDiag_c0 cubeDiag_c1
  have h012 := checkCubeDiagTable_append h01 cubeDiag_c2
  exact checkCubeDiagTable_append h012 cubeDiag_c3

/-- Check that `w.diag.length` matches `Layer3.r8Rank` on all 255 nonempty masks
(where `mask` is in `Layer3Spec` bit order `0=R, 1=A, ..., 7=Z`). -/
private def maskToFinset8L3 (m : Nat) : Finset (Fin 8) :=
  Finset.univ.filter fun i : Fin 8 => (m / pow28 i.val) % 2 == 1

private def checkCubeRankMatch : Nat → List CubeSmithWit → Bool
  | _, [] => true
  | m, w :: ws =>
    Nat.beq w.diag.length (Layer3.r8Rank (maskToFinset8L3 m)) &&
    checkCubeRankMatch (Nat.add m 1) ws

private theorem checkCubeRankMatch_append {l1 l2 : List CubeSmithWit} {s : Nat}
    (h1 : checkCubeRankMatch s l1 = true) (h2 : checkCubeRankMatch (s + l1.length) l2 = true) :
    checkCubeRankMatch s (l1 ++ l2) = true := by
  induction l1 generalizing s with
  | nil => simpa using h2
  | cons w ws ih =>
    simp only [List.cons_append, checkCubeRankMatch, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 ?_⟩
    have heq : Nat.add s 1 + ws.length = s + (w :: ws).length := by
      change s + 1 + ws.length = s + (ws.length + 1); omega
    rwa [heq]

private theorem cubeRank_c0 : checkCubeRankMatch 1 cubeSmithChunk0 = true := by rfl
private theorem cubeRank_c1 : checkCubeRankMatch 65 cubeSmithChunk1 = true := by rfl
private theorem cubeRank_c2 : checkCubeRankMatch 129 cubeSmithChunk2 = true := by rfl
private theorem cubeRank_c3 : checkCubeRankMatch 193 cubeSmithChunk3 = true := by rfl

private theorem cubeRank_all_ok : checkCubeRankMatch 1 cubeSmithWits255 = true := by
  unfold cubeSmithWits255
  have h01 := checkCubeRankMatch_append cubeRank_c0 cubeRank_c1
  have h012 := checkCubeRankMatch_append h01 cubeRank_c2
  exact checkCubeRankMatch_append h012 cubeRank_c3

private theorem cubeGenRows_eq_cubePt :
    ∀ (i : Fin 8),
      listGetD (Int.ofNat 0) (listGetD [] cubeGenRows i.val) 0 = 1 ∧
      ∀ (j : Fin 3),
        listGetD (Int.ofNat 0) (listGetD [] cubeGenRows i.val) (j.val + 1) = cubePt 2 (swap46 i) j := by
  decide

private theorem maskRows8_spec (m : Nat) (hm : m < 256) :
    (maskRows8 m).Nodup ∧
    (∀ r ∈ maskRows8 m, r < 8) ∧
    (∀ i : Fin 8, i.val ∈ maskRows8 m ↔ i ∈ maskToFinset8L3 m) := by
  have hc : ∀ k : Fin 256, (maskRows8 k.val).Nodup ∧ (∀ r ∈ maskRows8 k.val, r < 8) ∧
      (∀ i : Fin 8, i.val ∈ maskRows8 k.val ↔ i ∈ maskToFinset8L3 k.val) := by decide
  exact hc ⟨m, hm⟩

private theorem ag32_r8_rank_diff (m : Nat) (hm : m < 256) :
    if m = 113 ∨ m = 142 then
      Layer3.ag32Rank (maskToFinset8L3 m) = 3 ∧ Layer3.r8Rank (maskToFinset8L3 m) = 4
    else
      Layer3.ag32Rank (maskToFinset8L3 m) = Layer3.r8Rank (maskToFinset8L3 m) := by
  by_cases h1 : m < 64
  · have hc : ∀ k : Fin 64, if k.val = 113 ∨ k.val = 142 then Layer3.ag32Rank (maskToFinset8L3 k.val) = 3 ∧ Layer3.r8Rank (maskToFinset8L3 k.val) = 4 else Layer3.ag32Rank (maskToFinset8L3 k.val) = Layer3.r8Rank (maskToFinset8L3 k.val) := by decide
    exact hc ⟨m, h1⟩
  · by_cases h2 : m < 128
    · have hc : ∀ k : Fin 64, if k.val + 64 = 113 ∨ k.val + 64 = 142 then Layer3.ag32Rank (maskToFinset8L3 (k.val + 64)) = 3 ∧ Layer3.r8Rank (maskToFinset8L3 (k.val + 64)) = 4 else Layer3.ag32Rank (maskToFinset8L3 (k.val + 64)) = Layer3.r8Rank (maskToFinset8L3 (k.val + 64)) := by decide
      simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h1)] using hc ⟨m - 64, by omega⟩
    · by_cases h3 : m < 192
      · have hc : ∀ k : Fin 64, if k.val + 128 = 113 ∨ k.val + 128 = 142 then Layer3.ag32Rank (maskToFinset8L3 (k.val + 128)) = 3 ∧ Layer3.r8Rank (maskToFinset8L3 (k.val + 128)) = 4 else Layer3.ag32Rank (maskToFinset8L3 (k.val + 128)) = Layer3.r8Rank (maskToFinset8L3 (k.val + 128)) := by decide
        simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h2)] using hc ⟨m - 128, by omega⟩
      · have hc : ∀ k : Fin 64, if k.val + 192 = 113 ∨ k.val + 192 = 142 then Layer3.ag32Rank (maskToFinset8L3 (k.val + 192)) = 3 ∧ Layer3.r8Rank (maskToFinset8L3 (k.val + 192)) = 4 else Layer3.ag32Rank (maskToFinset8L3 (k.val + 192)) = Layer3.r8Rank (maskToFinset8L3 (k.val + 192)) := by decide
        simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h3)] using hc ⟨m - 192, by omega⟩

private theorem ag32_r8_access_rank (t : Nat) (ht0 : 0 < t) (ht : t < 128) :
    (Layer3.ag32Rank (insert 0 ((maskPlayers7 t).image Fin.succ)) =
      if isAuthCase true t then Layer3.ag32Rank ((maskPlayers7 t).image Fin.succ)
      else Layer3.ag32Rank ((maskPlayers7 t).image Fin.succ) + 1) ∧
    (Layer3.r8Rank (insert 0 ((maskPlayers7 t).image Fin.succ)) =
      if isAuthCase false t then Layer3.r8Rank ((maskPlayers7 t).image Fin.succ)
      else Layer3.r8Rank ((maskPlayers7 t).image Fin.succ) + 1) := by
  by_cases h1 : t < 64
  · have hc : ∀ k : Fin 64, 0 < k.val →
        (Layer3.ag32Rank (insert 0 ((maskPlayers7 k.val).image Fin.succ)) =
          if isAuthCase true k.val then Layer3.ag32Rank ((maskPlayers7 k.val).image Fin.succ)
          else Layer3.ag32Rank ((maskPlayers7 k.val).image Fin.succ) + 1) ∧
        (Layer3.r8Rank (insert 0 ((maskPlayers7 k.val).image Fin.succ)) =
          if isAuthCase false k.val then Layer3.r8Rank ((maskPlayers7 k.val).image Fin.succ)
          else Layer3.r8Rank ((maskPlayers7 k.val).image Fin.succ) + 1) := by decide
    exact hc ⟨t, h1⟩ ht0
  · have hc : ∀ k : Fin 64,
        (Layer3.ag32Rank (insert 0 ((maskPlayers7 (k.val + 64)).image Fin.succ)) =
          if isAuthCase true (k.val + 64) then Layer3.ag32Rank ((maskPlayers7 (k.val + 64)).image Fin.succ)
          else Layer3.ag32Rank ((maskPlayers7 (k.val + 64)).image Fin.succ) + 1) ∧
        (Layer3.r8Rank (insert 0 ((maskPlayers7 (k.val + 64)).image Fin.succ)) =
          if isAuthCase false (k.val + 64) then Layer3.r8Rank ((maskPlayers7 (k.val + 64)).image Fin.succ)
          else Layer3.r8Rank ((maskPlayers7 (k.val + 64)).image Fin.succ) + 1) := by decide
    simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h1)] using hc ⟨t - 64, by omega⟩

private theorem chunk_get_spec {P : Nat → CubeSmithWit → Bool}
    (check : Nat → List CubeSmithWit → Bool)
    (hdef : ∀ s w ws, check s (w :: ws) = (P s w && check (Nat.add s 1) ws)) :
    ∀ (s : Nat) (l : List CubeSmithWit), check s l = true →
      ∀ (k : Nat), s ≤ k → k < s + l.length →
        P k (listGetD { mask := 0, diag := [], P := [], Pinv := [], Q := [], Qinv := [] } l (k - s)) = true := by
  intro s l
  induction l generalizing s with
  | nil => intro _ k h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro h k hlo hhi
    rw [hdef, Bool.and_eq_true] at h
    by_cases hk : k = s
    · subst hk; simpa [Nat.sub_self, listGetD] using h.1
    · have hih := ih (Nat.add s 1) h.2 k (by change s + 1 ≤ k; omega) (by simp at hhi; change k < s + 1 + ws.length; omega)
      have hsub : k - s = (k - Nat.add s 1) + 1 := by change k - s = (k - (s + 1)) + 1; omega
      simpa [hsub, listGetD] using hih

/-- Integer matrix action `(Fin nc → ZMod d) →+ (Fin nr → ZMod d)` (local copy for CubeSmith255). -/
private def matModZ (d nr nc : ℕ) (M : List (List Int)) :
    (Fin nc → ZMod d) →+ (Fin nr → ZMod d) where
  toFun x i := ∑ j : Fin nc, ((listGetD (Int.ofNat 0) (listGetD [] M i.val) j.val : ℤ) : ZMod d) * x j
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]

private theorem listGetD_eq_getElem_loc {α : Type} (d : α) :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), listGetD d l k = l[k]
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => listGetD_eq_getElem_loc d xs k (Nat.lt_of_succ_lt_succ hk)

private theorem listGetD_mem_loc {α : Type} (d : α) (l : List α) (k : Nat) (hk : k < l.length) :
    listGetD d l k ∈ l := by
  rw [listGetD_eq_getElem_loc d l k hk]
  exact List.getElem_mem hk

private theorem listGetD_of_ge_loc {α : Type} (d : α) :
    ∀ (l : List α) (k : Nat), ¬ (k < l.length) → listGetD d l k = d
  | [], _, _ => rfl
  | _ :: _, 0, hk => by simp at hk
  | _ :: xs, k + 1, hk => listGetD_of_ge_loc d xs k (by simp at hk; omega)

private theorem checkMatDimsZ_iff_loc {nr nc : Nat} {M : List (List Int)} :
    checkMatDimsZ nr nc M = true ↔ M.length = nr ∧ ∀ i, i < nr → (listGetD [] M i).length = nc := by
  unfold checkMatDimsZ
  rw [Bool.and_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i hi => ?_⟩
    have hmem : listGetD [] M i ∈ M := listGetD_mem_loc [] M i (hlen.symm ▸ hi)
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp hall _ hmem)
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, List.all_eq_true.mpr fun row hrow => ?_⟩
    rcases List.mem_iff_getElem.mp hrow with ⟨i, hi, rfl⟩
    rw [Nat.beq_eq, ← listGetD_eq_getElem_loc [] M i hi]
    exact hall i (hlen ▸ hi)

private theorem matModZ_comp {d nr nk nc : ℕ} {A B : List (List Int)}
    (hA : checkMatDimsZ nr nk A = true) (hB : checkMatDimsZ nk nc B = true) :
    (matModZ d nr nk A).comp (matModZ d nk nc B) = matModZ d nr nc (matMulZ nc A B) := by
  have hA' := checkMatDimsZ_iff_loc.mp hA
  have hB' := checkMatDimsZ_iff_loc.mp hB
  apply AddMonoidHom.ext; intro x; funext i
  simp only [AddMonoidHom.comp_apply, matModZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hent : listGetD (Int.ofNat 0) (listGetD [] (matMulZ nc A B) i.val) j.val =
      ∑ t : Fin nk, listGetD (Int.ofNat 0) (listGetD [] A i.val) t.val *
        listGetD (Int.ofNat 0) (listGetD [] B t.val) j.val := by
    have hmap : ∀ {α β : Type} (da : α) (db : β) (f : α → β) (l : List α) {k : Nat},
        k < l.length → listGetD db (l.map f) k = f (listGetD da l k) := by
      intro α β da db f l
      induction l with
      | nil => intro k hk; simp at hk
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => rfl
        | succ k => exact ih (by simpa using hk)
    have hnr_len : ∀ s k, (natRangeAux s k).length = k := by
      intro s k; induction k generalizing s with
      | zero => rfl
      | succ k ih => simp [natRangeAux, ih]
    have hnr_get : ∀ s k idx, idx < k → listGetD 0 (natRangeAux s k) idx = s + idx := by
      intro s k; induction k generalizing s with
      | zero => intro idx h; omega
      | succ k ih =>
        intro idx h
        cases idx with
        | zero => simp [natRangeAux, listGetD]
        | succ idx =>
          simp only [natRangeAux, listGetD]
          rw [ih (Nat.add s 1) idx (by omega)]
          change s + 1 + idx = s + (idx + 1); omega
    have hdot_aux : ∀ (acc : Int) (u v : List Int), u.length = v.length →
        dotIntAux acc u v = acc + ∑ t : Fin u.length, listGetD (Int.ofNat 0) u t.val * listGetD (Int.ofNat 0) v t.val := by
      intro acc u
      induction u generalizing acc with
      | nil =>
        intro v h
        cases v with
        | nil => simp [dotIntAux]
        | cons _ _ => simp at h
      | cons x xs ih =>
        intro v h
        cases v with
        | nil => simp at h
        | cons y ys =>
          simp only [dotIntAux]
          rw [ih _ ys (by simpa using h)]
          change acc + x * y + ∑ t : Fin xs.length, listGetD (Int.ofNat 0) xs t.val * listGetD (Int.ofNat 0) ys t.val =
            acc + ∑ t : Fin (xs.length + 1), listGetD (Int.ofNat 0) (x :: xs) t.val * listGetD (Int.ofNat 0) (y :: ys) t.val
          rw [Fin.sum_univ_succ]
          simp only [listGetD, Fin.val_zero, Fin.val_succ]
          ring
    rw [matMulZ, hmap [] [] _ A (by rw [hA'.1]; exact i.2)]
    have hlenT : (matTransposeZ nc B).length = nc := by simp [matTransposeZ, hnr_len]
    rw [hmap [] (Int.ofNat 0) _ (matTransposeZ nc B) (by rw [hlenT]; exact j.2)]
    rw [matTransposeZ, hmap 0 [] (matColZ B) (natRangeAux 0 nc) (by rw [hnr_len]; exact j.2)]
    rw [hnr_get 0 nc j.val j.2, Nat.zero_add]
    have hcol_len : (matColZ B j.val).length = nk := by simp [matColZ, hB'.1]
    have hrow_len : (listGetD [] A i.val).length = nk := hA'.2 i.val i.2
    unfold dotInt
    rw [hdot_aux (Int.ofNat 0) _ _ (hrow_len.trans hcol_len.symm)]
    simp only [Int.ofNat_eq_natCast, Nat.cast_zero, zero_add]
    refine Finset.sum_bij (fun t _ => (⟨t.val, hrow_len ▸ t.2⟩ : Fin nk))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun t _ => ⟨⟨t.val, hrow_len.symm ▸ t.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun t _ => ?_)
    have ht : t.val < nk := hrow_len ▸ t.2
    dsimp only [matColZ]
    congr 1
    exact hmap [] (0 : Int) (fun row => listGetD (Int.ofNat 0) row j.val) B (by rw [hB'.1]; exact ht)
  rw [hent, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Int.cast_mul]; ring

private theorem matModZ_id {d n : ℕ} {M : List (List Int)}
    (h : checkDiagScaleMatZ n n n (Int.ofNat 1) M = true) :
    matModZ d n n M = AddMonoidHom.id (Fin n → ZMod d) := by
  have h1 : ∀ (r dlen : Nat) (val : Int) (c : Nat) (row : List Int),
      M1Lean.checkDiagScaleMatZ.goRows.goCols dlen val r c row = true →
      ∀ j, j < row.length → listGetD (Int.ofNat 0) row j = if r = c + j ∧ r < dlen then val else 0 := by
    intro r dlen val c row
    induction row generalizing c with
    | nil => intro _ j hj; simp at hj
    | cons x xs ih =>
      intro hok j hj
      simp only [M1Lean.checkDiagScaleMatZ.goRows.goCols, Bool.and_eq_true] at hok
      cases j with
      | zero => simpa [listGetD, Nat.beq_eq, natLtB_eq] using zEqB_sound hok.1
      | succ j =>
        have hrec := ih (Nat.add c 1) hok.2 j (by simpa using hj)
        have hEq : Nat.add c 1 + j = c + (j + 1) := by change c + 1 + j = c + (j + 1); omega
        simpa [listGetD, hEq] using hrec
  have h2 : ∀ (dlen : Nat) (val : Int) (r : Nat) (M : List (List Int)),
      checkDiagScaleMatZ.goRows dlen val r M = true →
      ∀ i, i < M.length → ∀ j, j < (listGetD [] M i).length →
        listGetD (Int.ofNat 0) (listGetD [] M i) j = if r + i = j ∧ r + i < dlen then val else 0 := by
    intro dlen val r M
    induction M generalizing r with
    | nil => intro _ i hi; simp at hi
    | cons row rs ih =>
      intro hok i hi j hj
      simp only [checkDiagScaleMatZ.goRows, Bool.and_eq_true] at hok
      cases i with
      | zero => simpa [listGetD] using h1 r dlen val 0 row hok.1 j hj
      | succ i =>
        have hrec := ih (Nat.add r 1) hok.2 i (by simpa using hi) j hj
        have hEq : Nat.add r 1 + i = r + (i + 1) := by change r + 1 + i = r + (i + 1); omega
        simpa [listGetD, hEq] using hrec
  unfold checkDiagScaleMatZ at h
  cases hdim : checkMatDimsZ n n M
  · simp [hdim] at h
  · simp only [hdim, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hdm := checkMatDimsZ_iff_loc.mp hdim
    apply AddMonoidHom.ext; intro x; funext i
    simp only [matModZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
    rw [Finset.sum_eq_single i]
    · have he := h2 n (Int.ofNat 1) 0 M h i.val (hdm.1.symm ▸ i.2) i.val ((hdm.2 i.val i.2).symm ▸ i.2)
      simp only [zero_add, i.2, and_self, ↓reduceIte] at he
      rw [he]; simp
    · intro j _ hji
      have he := h2 n (Int.ofNat 1) 0 M h i.val (hdm.1.symm ▸ i.2) j.val ((hdm.2 i.val i.2).symm ▸ j.2)
      have hne : i.val ≠ j.val := fun h' => hji (Fin.ext h'.symm)
      simp only [zero_add, hne, false_and, ↓reduceIte] at he
      rw [he]; simp
    · intro h'; exact absurd (Finset.mem_univ i) h'

private theorem checkDiagListMatZ_entry {nr nc : Nat} {diag : List Int} {M : List (List Int)}
    (h : checkDiagListMatZ nr nc diag M = true) :
    ∀ (i : Fin nr) (j : Fin nc),
      listGetD (Int.ofNat 0) (listGetD [] M i.val) j.val =
        if i.val = j.val then listGetD (Int.ofNat 0) diag i.val else 0 := by
  unfold checkDiagListMatZ at h
  rw [Bool.and_eq_true] at h
  have hnr_mem : ∀ (k idx : Nat), idx < k → idx ∈ natRangeAux 0 k := by
    have hgen : ∀ (s k idx : Nat), idx < k → s + idx ∈ natRangeAux s k := by
      intro s k; induction k generalizing s with
      | zero => intro idx h; omega
      | succ k ih =>
        intro idx h
        cases idx with
        | zero => simp [natRangeAux]
        | succ idx =>
          simp only [natRangeAux]
          have h1 := ih (Nat.add s 1) idx (by omega)
          have hEq : Nat.add s 1 + idx = s + (idx + 1) := by change s + 1 + idx = s + (idx + 1); omega
          rw [hEq] at h1
          exact List.mem_cons_of_mem _ h1
    intro k idx hidx; simpa using hgen 0 k idx hidx
  intro i j
  have hi := List.all_eq_true.mp h.2 i.val (hnr_mem nr i.val i.2)
  have hij := List.all_eq_true.mp hi j.val (hnr_mem nc j.val j.2)
  have heq := zEqB_sound hij
  by_cases hEq : i.val = j.val
  · simp [hEq] at heq ⊢; exact heq
  · have hneB : Nat.beq i.val j.val = false := Bool.eq_false_iff.mpr fun h' => hEq (Nat.eq_of_beq_eq_true h')
    simp [hneB, hEq] at heq ⊢; exact heq

/-- Exact projection cardinality of `genCubeCode 2 d` onto `X.image swap46` via `CubeSmith255`. -/
private theorem cubeCode_proj_card {d : ℕ} [NeZero d] (hd : 2 ≤ d) (X : Finset (Fin 8))
    (hX : X.Nonempty) :
    (d = 2 → Nat.card ↥((genCubeCode 2 d).map (projCode (X.image swap46))) = 2 ^ Layer3.ag32Rank X) ∧
    (Odd d → Nat.card ↥((genCubeCode 2 d).map (projCode (X.image swap46))) = d ^ Layer3.r8Rank X) := by
  classical
  let m := finsetToMask8 X
  have hm_lo : 1 ≤ m := finsetToMask8_pos_of_nonempty hX
  have hm_lt : m < 256 := finsetToMask8_lt X
  have hX_mask : maskToFinset8L3 m = X := by
    have h := maskToFinset8_finsetToMask8 X
    simpa [maskToFinset8L3, maskToFinset8, m] using h
  let rows := maskRows8 m
  let nr := rows.length
  let gx := cubeSubMat m
  -- Relate `|(genCubeCode 2 d).map (projCode (X.image swap46))|` to `|(matModZ d nr 4 gx).range|`.
  have hrows_spec := maskRows8_spec m hm_lt
  have hcard_gx :
      Nat.card ↥((genCubeCode 2 d).map (projCode (X.image swap46))) =
        Nat.card ↥(matModZ d nr 4 gx).range := by
    let toVec4 : (ZMod d × (Fin 3 → ZMod d)) → (Fin 4 → ZMod d) := fun p k =>
      if h : k.val = 0 then p.1 else p.2 ⟨k.val - 1, by omega⟩
    let ofVec4 : (Fin 4 → ZMod d) → (ZMod d × (Fin 3 → ZMod d)) := fun v =>
      (v 0, fun j => v ⟨j.val + 1, by omega⟩)
    have hto_of : ∀ v, toVec4 (ofVec4 v) = v := fun v => by
      funext k; fin_cases k <;> rfl
    have hof_to : ∀ p, ofVec4 (toVec4 p) = p := fun p => by
      apply Prod.ext
      · rfl
      · funext j; fin_cases j <;> rfl
    have hrow_eval : ∀ (p : ZMod d × (Fin 3 → ZMod d)) (r : Fin nr),
        matModZ d nr 4 gx (toVec4 p) r =
          genCubeEnc 2 d p (swap46 ⟨rows[r], hrows_spec.2.1 _ (List.getElem_mem r.2)⟩) 0 := by
      intro p r
      let u : Fin 8 := ⟨rows[r], hrows_spec.2.1 _ (List.getElem_mem r.2)⟩
      have hgx_r : listGetD [] gx r.val = listGetD [] cubeGenRows u.val := by
        unfold gx cubeSubMat
        have hmap : ∀ {α β : Type} (da : α) (db : β) (f : α → β) (l : List α) {k : Nat},
            k < l.length → listGetD db (l.map f) k = f (listGetD da l k) := by
          intro α β da db f l; induction l with
          | nil => intro k hk; simp at hk
          | cons x xs ih => intro k hk; cases k with | zero => rfl | succ k => exact ih (by simpa using hk)
        rw [hmap 0 [] _ rows r.2, listGetD_eq_getElem_loc 0 rows r.val r.2]; rfl
      simp only [matModZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hgx_r, Fin.sum_univ_four]
      have hcu := cubeGenRows_eq_cubePt u
      have hc0 : listGetD (Int.ofNat 0) (listGetD [] cubeGenRows u.val) 0 = 1 := hcu.1
      have hc1 : listGetD (Int.ofNat 0) (listGetD [] cubeGenRows u.val) 1 = cubePt 2 (swap46 u) 0 := hcu.2 0
      have hc2 : listGetD (Int.ofNat 0) (listGetD [] cubeGenRows u.val) 2 = cubePt 2 (swap46 u) 1 := hcu.2 1
      have hc3 : listGetD (Int.ofNat 0) (listGetD [] cubeGenRows u.val) 3 = cubePt 2 (swap46 u) 2 := hcu.2 2
      change ((listGetD (Int.ofNat 0) (listGetD [] cubeGenRows u.val) 0 : ℤ) : ZMod d) * toVec4 p 0 +
          ((listGetD (Int.ofNat 0) (listGetD [] cubeGenRows u.val) 1 : ℤ) : ZMod d) * toVec4 p 1 +
          ((listGetD (Int.ofNat 0) (listGetD [] cubeGenRows u.val) 2 : ℤ) : ZMod d) * toVec4 p 2 +
          ((listGetD (Int.ofNat 0) (listGetD [] cubeGenRows u.val) 3 : ℤ) : ZMod d) * toVec4 p 3 = _
      rw [hc0, hc1, hc2, hc3]
      have htv0 : toVec4 p 0 = p.1 := rfl
      have htv1 : toVec4 p 1 = p.2 0 := rfl
      have htv2 : toVec4 p 2 = p.2 1 := rfl
      have htv3 : toVec4 p 3 = p.2 2 := rfl
      rw [Int.cast_one, one_mul, htv0, htv1, htv2, htv3]
      change p.1 + (cubePt 2 (swap46 u) 0 : ZMod d) * p.2 0 +
          (cubePt 2 (swap46 u) 1 : ZMod d) * p.2 1 + (cubePt 2 (swap46 u) 2 : ZMod d) * p.2 2 =
        p.1 + ∑ x : Fin 3, (cubePt 2 (swap46 u) x : ZMod d) * p.2 x
      rw [Fin.sum_univ_three]; ring
    let ψ : ↥((genCubeCode 2 d).map (projCode (X.image swap46))) → ↥(matModZ d nr 4 gx).range :=
      fun ⟨c, hc⟩ =>
        ⟨fun r => c (swap46 ⟨rows[r], hrows_spec.2.1 _ (List.getElem_mem r.2)⟩) 0, by
          rcases hc with ⟨_, ⟨p, rfl⟩, rfl⟩
          refine ⟨toVec4 p, funext fun r => ?_⟩
          rw [hrow_eval p r]
          let u : Fin 8 := ⟨rows[r], hrows_spec.2.1 _ (List.getElem_mem r.2)⟩
          have huX : u ∈ X := by
            rw [← hX_mask, ← hrows_spec.2.2 u]
            exact List.getElem_mem r.2
          have hmem : swap46 u ∈ X.image swap46 := Finset.mem_image_of_mem _ huX
          change genCubeEnc 2 d p (swap46 u) 0 =
            (if swap46 u ∈ X.image swap46 then genCubeEnc 2 d p (swap46 u) else 0) 0
          simp only [hmem, ↓reduceIte]⟩
    have hψ_bij : Function.Bijective ψ := by
      refine ⟨?_, ?_⟩
      · rintro ⟨c1, _, ⟨p1, rfl⟩, rfl⟩ ⟨c2, _, ⟨p2, rfl⟩, rfl⟩ h
        have hval := congrArg Subtype.val h
        apply Subtype.ext; funext j k
        have hk0 : k = 0 := Subsingleton.elim k 0
        subst hk0
        by_cases hj : j ∈ X.image swap46
        · rcases Finset.mem_image.mp hj with ⟨u, huX, rfl⟩
          have hu_mem : u.val ∈ rows := (hrows_spec.2.2 u).mpr (hX_mask.symm ▸ huX)
          rcases List.mem_iff_getElem.mp hu_mem with ⟨r, hr, hreq⟩
          have h1 := congrFun hval ⟨r, hr⟩
          have hu_eq : (⟨rows[(⟨r, hr⟩ : Fin nr)], hrows_spec.2.1 _ (List.getElem_mem hr)⟩ : Fin 8) = u :=
            Fin.ext hreq
          dsimp only [ψ] at h1 ⊢
          rw [hu_eq] at h1
          exact h1
        · simp only [projCode, projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hj, ↓reduceIte]
      · rintro ⟨y, v, rfl⟩
        refine ⟨⟨projCode (X.image swap46) (genCubeEnc 2 d (ofVec4 v)), ⟨genCubeEnc 2 d (ofVec4 v), ⟨ofVec4 v, rfl⟩, rfl⟩⟩, ?_⟩
        apply Subtype.ext; funext r
        dsimp only [ψ]
        let u : Fin 8 := ⟨rows[r], hrows_spec.2.1 _ (List.getElem_mem r.2)⟩
        have huX : u ∈ X := by
          rw [← hX_mask, ← hrows_spec.2.2 u]
          exact List.getElem_mem r.2
        have hmem : swap46 u ∈ X.image swap46 := Finset.mem_image_of_mem _ huX
        change (if swap46 u ∈ X.image swap46 then genCubeEnc 2 d (ofVec4 v) (swap46 u) else 0) 0 = _
        simp only [hmem, ↓reduceIte]
        rw [← hrow_eval (ofVec4 v) r, hto_of v]
    exact Nat.card_congr (Equiv.ofBijective ψ hψ_bij)
  rw [hcard_gx]
  -- Extract witness `w` for mask `m` from `cubeSmithWits255`.
  let dflt : CubeSmithWit := { mask := 0, diag := [], P := [], Pinv := [], Q := [], Qinv := [] }
  let w := listGetD dflt cubeSmithWits255 (m - 1)
  have hw_ok : checkCubeSmithWit m w = true :=
    chunk_get_spec checkCubeSmithChunk (fun _ _ _ => rfl) 1 cubeSmithWits255 cubeSmithWits255_ok m hm_lo
      (by rw [cubeSmithWits255_length]; omega)
  have hdiag_ok :=
    chunk_get_spec checkCubeDiagTable (fun _ _ _ => rfl) 1 cubeSmithWits255 cubeDiag_all_ok m hm_lo
      (by rw [cubeSmithWits255_length]; omega)
  change (if (Nat.beq m 113 || Nat.beq m 142) = true then
      Nat.beq w.diag.length 4 && Nat.ble 4 nr &&
      zEqB (listGetD (Int.ofNat 0) w.diag 0) (Int.ofNat 1) &&
      zEqB (listGetD (Int.ofNat 0) w.diag 1) (Int.ofNat 1) &&
      zEqB (listGetD (Int.ofNat 0) w.diag 2) (Int.ofNat 1) &&
      zEqB (listGetD (Int.ofNat 0) w.diag 3) (Int.ofNat 2)
    else
      Nat.ble w.diag.length 4 && Nat.ble w.diag.length nr &&
      w.diag.all (fun x => zEqB x (Int.ofNat 1))) = true at hdiag_ok
  have hrk_ok : w.diag.length = Layer3.r8Rank X := by
    have h1 := chunk_get_spec checkCubeRankMatch (fun _ _ _ => rfl) 1 cubeSmithWits255 cubeRank_all_ok m hm_lo
      (by rw [cubeSmithWits255_length]; omega)
    rw [Nat.beq_eq, hX_mask] at h1
    exact h1
  simp only [checkCubeSmithWit, Bool.and_eq_true] at hw_ok
  rcases hw_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hP_dim⟩, hPi_dim⟩, hQ_dim⟩, hQi_dim⟩, hPPi⟩, hPiP⟩, hQQi⟩, hQiQ⟩, hPBQ⟩
  change checkMatDimsZ nr nr w.P = true at hP_dim
  change checkMatDimsZ nr nr w.Pinv = true at hPi_dim
  change checkDiagScaleMatZ nr nr nr (Int.ofNat 1) (matMulZ nr w.P w.Pinv) = true at hPPi
  change checkDiagScaleMatZ nr nr nr (Int.ofNat 1) (matMulZ nr w.Pinv w.P) = true at hPiP
  change checkDiagListMatZ nr 4 w.diag (matMulZ 4 (matMulZ 4 w.P gx) w.Q) = true at hPBQ
  have hgx_dim : checkMatDimsZ nr 4 gx = true := by
    rw [checkMatDimsZ_iff_loc]
    refine ⟨by dsimp only [gx, cubeSubMat, nr, rows]; simp, fun i hi => ?_⟩
    have hmap : ∀ {α β : Type} (da : α) (db : β) (f : α → β) (l : List α) {k : Nat},
        k < l.length → listGetD db (l.map f) k = f (listGetD da l k) := by
      intro α β da db f l; induction l with
      | nil => intro k hk; simp at hk
      | cons x xs ih => intro k hk; cases k with | zero => rfl | succ k => exact ih (by simpa using hk)
    dsimp only [gx, cubeSubMat]
    rw [hmap 0 [] _ rows hi]
    have hr_lt : listGetD 0 rows i < 8 := hrows_spec.2.1 _ (listGetD_mem_loc 0 rows i hi)
    have hall4 : ∀ k : Fin 8, (listGetD [] cubeGenRows k.val).length = 4 := by decide
    exact hall4 ⟨listGetD 0 rows i, hr_lt⟩
  let Pd := matModZ d nr nr w.P
  let Pid := matModZ d nr nr w.Pinv
  let Qd := matModZ d 4 4 w.Q
  let Qid := matModZ d 4 4 w.Qinv
  let Gd := matModZ d nr 4 gx
  let Dd := (Pd.comp Gd).comp Qd
  have hP_left : Pid.comp Pd = AddMonoidHom.id _ := by rw [matModZ_comp hPi_dim hP_dim, matModZ_id hPiP]
  have hP_right : Pd.comp Pid = AddMonoidHom.id _ := by rw [matModZ_comp hP_dim hPi_dim, matModZ_id hPPi]
  have hQ_left : Qid.comp Qd = AddMonoidHom.id _ := by rw [matModZ_comp hQi_dim hQ_dim, matModZ_id hQiQ]
  have hQ_right : Qd.comp Qid = AddMonoidHom.id _ := by rw [matModZ_comp hQ_dim hQi_dim, matModZ_id hQQi]
  have hPl : ∀ v, Pid (Pd v) = v := fun v => congrArg (fun φ => φ v) hP_left
  have hQr : ∀ y, Qd (Qid y) = y := fun y => congrArg (fun φ => φ y) hQ_right
  have hcard_Dd : Nat.card ↥Gd.range = Nat.card ↥Dd.range := by
    let f : ↥Gd.range → ↥Dd.range := fun x =>
      ⟨Pd x.1, by
        rcases x.2 with ⟨y, hy⟩
        exact ⟨Qid y, by change Pd (Gd (Qd (Qid y))) = Pd x.1; rw [hQr y, hy]⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro a b h
        have hv : Pd a.1 = Pd b.1 := congrArg Subtype.val h
        have h1 := congrArg Pid hv
        rw [hPl, hPl] at h1
        exact Subtype.ext h1
      · rintro ⟨v, y, rfl⟩
        refine ⟨⟨Gd (Qd y), ⟨Qd y, rfl⟩⟩, Subtype.ext ?_⟩
        change Pd (Gd (Qd y)) = Dd y; rfl
    exact Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [hcard_Dd]
  have hPG_dim : checkMatDimsZ nr 4 (matMulZ 4 w.P gx) = true := by
    have hP_dim' := checkMatDimsZ_iff_loc.mp hP_dim
    rw [checkMatDimsZ_iff_loc]
    refine ⟨by simp [matMulZ, hP_dim'.1], fun i hi => ?_⟩
    have hmap : ∀ {α β : Type} (da : α) (db : β) (f : α → β) (l : List α) {k : Nat},
        k < l.length → listGetD db (l.map f) k = f (listGetD da l k) := by
      intro α β da db f l; induction l with
      | nil => intro k hk; simp at hk
      | cons x xs ih => intro k hk; cases k with | zero => rfl | succ k => exact ih (by simpa using hk)
    rw [matMulZ, hmap [] [] _ w.P (by rw [hP_dim'.1]; exact hi)]
    simp [matTransposeZ, natRangeAux]
  have hDd_eval : ∀ (y : Fin 4 → ZMod d) (i : Fin nr),
      Dd y i = if hi : i.val < 4 then ((listGetD (Int.ofNat 0) w.diag i.val : ℤ) : ZMod d) * y ⟨i.val, hi⟩ else 0 := by
    intro y i
    have hDd_eq : Dd = matModZ d nr 4 (matMulZ 4 (matMulZ 4 w.P gx) w.Q) := by
      dsimp only [Dd, Pd, Gd, Qd]
      rw [matModZ_comp hP_dim hgx_dim, matModZ_comp hPG_dim hQ_dim]
    rw [hDd_eq]
    simp only [matModZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hent := checkDiagListMatZ_entry hPBQ
    by_cases hi : i.val < 4
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · rw [hent i ⟨i.val, hi⟩]; simp
      · intro j _ hji
        rw [hent i j]
        have hne : i.val ≠ j.val := fun h' => hji (Fin.ext h'.symm)
        simp [hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hent i j]
      have hne : i.val ≠ j.val := by have := j.2; omega
      simp [hne]
  -- Evaluate `Nat.card ↥Dd.range` for the two cases: tetrahedron (`m ∈ {113, 142}`) vs unimodular (`m ∉ {113, 142}`).
  have hdiff := ag32_r8_rank_diff m hm_lt
  rw [hX_mask] at hdiff
  by_cases htet : m = 113 ∨ m = 142
  · have htetB : (Nat.beq m 113 || Nat.beq m 142) = true := by
      rcases htet with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [htetB, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hdiag_ok
    rcases hdiag_ok with ⟨⟨⟨⟨⟨_, h4nr⟩, hd0⟩, hd1⟩, hd2⟩, hd3⟩
    have hd0' := zEqB_sound hd0
    have hd1' := zEqB_sound hd1
    have hd2' := zEqB_sound hd2
    have hd3' := zEqB_sound hd3
    simp only [htet, ↓reduceIte] at hdiff
    constructor
    · intro hd2_eq
      subst hd2_eq
      rw [hdiff.1]
      -- `diag = [1, 1, 1, 2]`, and `(2 : ZMod 2) = 0`, so `Dd.range ≃ (Fin 3 → ZMod 2)`.
      let g : (Fin 3 → ZMod 2) → ↥Dd.range := fun z =>
        ⟨fun i => if hi : i.val < 3 then z ⟨i.val, hi⟩ else 0,
         ⟨fun j => if hj : j.val < 3 then z ⟨j.val, hj⟩ else 0, by
            funext i
            rw [hDd_eval]
            by_cases hi : i.val < 4
            · simp only [hi, ↓reduceDIte]
              have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
              rcases hcases with h0 | h1 | h2 | h3
              · rw [h0, hd0']; simp
              · rw [h1, hd1']; simp
              · rw [h2, hd2']; simp
              · rw [h3, hd3']
                have h2z : ((Int.ofNat 2 : ℤ) : ZMod 2) = 0 := by decide
                rw [h2z, zero_mul]; simp
            · simp only [hi, ↓reduceDIte]
              have : ¬ (i.val < 3) := by omega
              simp [this]⟩⟩
      have hg_bij : Function.Bijective g := by
        refine ⟨?_, ?_⟩
        · intro z1 z2 h; funext k
          have h1 := congrFun (congrArg Subtype.val h) ⟨k.val, by omega⟩
          simpa [g, k.2] using h1
        · rintro ⟨v, y, rfl⟩
          refine ⟨fun k => y ⟨k.val, by omega⟩, Subtype.ext (funext fun i => ?_)⟩
          dsimp only [g]
          change (if hi : i.val < 3 then y ⟨i.val, by omega⟩ else 0) = Dd y i
          rw [hDd_eval]
          by_cases hi : i.val < 4
          · simp only [hi, ↓reduceDIte]
            have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
            rcases hcases with h0 | h1 | h2 | h3
            · simp only [h0, hd0', show (0 : Nat) < 3 by decide, ↓reduceDIte]; simp
            · simp only [h1, hd1', show (1 : Nat) < 3 by decide, ↓reduceDIte]; simp
            · simp only [h2, hd2', show (2 : Nat) < 3 by decide, ↓reduceDIte]; simp
            · simp only [h3, hd3', show ¬ ((3 : Nat) < 3) by decide, ↓reduceDIte]
              have h2z : ((Int.ofNat 2 : ℤ) : ZMod 2) = 0 := by decide
              rw [h2z, zero_mul]
          · have hnot : ¬ (i.val < 3) := by omega
            simp [hi, hnot]
      rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_eq_fintype_card,
          Fintype.card_fun, ZMod.card, Fintype.card_fin]
    · intro hodd
      rw [hdiff.2]
      -- `diag = [1, 1, 1, 2]`, and `2 • ·` is bijective on `ZMod d` since `Odd d`, so `Dd.range ≃ (Fin 4 → ZMod d)`.
      have h2bij : Function.Bijective (fun x : ZMod d => (2 : ZMod d) * x) := by
        have hinj : Function.Injective (fun x : ZMod d => (2 : ZMod d) * x) := by
          have h := two_smul_injective_of_odd (V := ZMod d) (by simpa [ZMod.card] using hodd)
          simpa [two_nsmul, two_mul] using h
        exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
      let e2 : ZMod d ≃ ZMod d := Equiv.ofBijective _ h2bij
      let g : (Fin 4 → ZMod d) → ↥Dd.range := fun z =>
        ⟨fun i => if hi : i.val < 4 then z ⟨i.val, hi⟩ else 0,
         ⟨fun j => if j.val = 3 then e2.symm (z j) else z j, by
            funext i
            rw [hDd_eval]
            by_cases hi : i.val < 4
            · simp only [hi, ↓reduceDIte]
              have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
              rcases hcases with h0 | h1 | h2 | h3
              · simp only [h0, show (0 : Nat) ≠ 3 by decide, ↓reduceIte]; rw [hd0']; simp
              · simp only [h1, show (1 : Nat) ≠ 3 by decide, ↓reduceIte]; rw [hd1']; simp
              · simp only [h2, show (2 : Nat) ≠ 3 by decide, ↓reduceIte]; rw [hd2']; simp
              · simp only [h3, ↓reduceIte]; rw [hd3']
                have h2cast : ((Int.ofNat 2 : ℤ) : ZMod d) = 2 := by simp
                rw [h2cast]
                exact e2.apply_symm_apply _
            · simp [hi]⟩⟩
      have hg_bij : Function.Bijective g := by
        refine ⟨?_, ?_⟩
        · intro z1 z2 h; funext k
          have h1 := congrFun (congrArg Subtype.val h) ⟨k.val, by omega⟩
          simpa [g, k.2] using h1
        · rintro ⟨v, y, rfl⟩
          refine ⟨fun k => ((listGetD (Int.ofNat 0) w.diag k.val : ℤ) : ZMod d) * y k,
            Subtype.ext (funext fun i => ?_)⟩
          dsimp only [g]
          change (if hi : i.val < 4 then ((listGetD (Int.ofNat 0) w.diag i.val : ℤ) : ZMod d) * y ⟨i.val, hi⟩ else 0) = Dd y i
          rw [hDd_eval]
      rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_eq_fintype_card,
          Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · -- Non-tetrahedron: `w.diag` is all `1`s of length `r = r8Rank X = ag32Rank X ≤ min 4 nr`!
    push Not at htet
    have h113 : Nat.beq m 113 = false := Bool.eq_false_iff.mpr fun h => htet.1 (Nat.eq_of_beq_eq_true h)
    have h142 : Nat.beq m 142 = false := Bool.eq_false_iff.mpr fun h => htet.2 (Nat.eq_of_beq_eq_true h)
    have htetB : (Nat.beq m 113 || Nat.beq m 142) = false := by simp [h113, h142]
    simp only [htetB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hdiag_ok
    rcases hdiag_ok with ⟨⟨h4, hnr⟩, hall1⟩
    have hdiag_val : ∀ k : Nat, listGetD (Int.ofNat 0) w.diag k = if k < w.diag.length then 1 else 0 := by
      intro k
      by_cases hk : k < w.diag.length
      · simp only [hk, ↓reduceIte]
        exact zEqB_sound (List.all_eq_true.mp hall1 _ (listGetD_mem_loc (Int.ofNat 0) w.diag k hk))
      · simp only [hk, ↓reduceIte]
        exact listGetD_of_ge_loc (Int.ofNat 0) w.diag k hk
    have hcard_unimod : Nat.card ↥Dd.range = d ^ w.diag.length := by
      let g : (Fin w.diag.length → ZMod d) → ↥Dd.range := fun z =>
        ⟨fun i => if hi : i.val < w.diag.length then z ⟨i.val, hi⟩ else 0,
         ⟨fun j => if hj : j.val < w.diag.length then z ⟨j.val, hj⟩ else 0, by
            funext i
            rw [hDd_eval, hdiag_val i.val]
            by_cases hi : i.val < w.diag.length
            · have hi4 : i.val < 4 := by omega
              simp [hi, hi4]
            · by_cases hi4 : i.val < 4 <;> simp [hi, hi4]⟩⟩
      have hg_bij : Function.Bijective g := by
        refine ⟨?_, ?_⟩
        · intro z1 z2 h; funext k
          have h1 := congrFun (congrArg Subtype.val h) ⟨k.val, by omega⟩
          simpa [g, k.2] using h1
        · rintro ⟨v, y, rfl⟩
          refine ⟨fun k => y ⟨k.val, by omega⟩, Subtype.ext (funext fun i => ?_)⟩
          dsimp only [g]
          change (if hi : i.val < w.diag.length then y ⟨i.val, by omega⟩ else 0) = Dd y i
          rw [hDd_eval, hdiag_val i.val]
          by_cases hi : i.val < w.diag.length
          · have hi4 : i.val < 4 := by omega
            simp [hi, hi4]
          · by_cases hi4 : i.val < 4 <;> simp [hi, hi4]
      rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_eq_fintype_card,
          Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hneq : ¬ (m = 113 ∨ m = 142) := fun h => by rcases h with h1 | h2; exact htet.1 h1; exact htet.2 h2
    simp only [hneq, ↓reduceIte] at hdiff
    constructor
    · intro hd2_eq; subst hd2_eq; rw [hcard_unimod, hrk_ok, hdiff]
    · intro _; rw [hcard_unimod, hrk_ok]

/-- **M1 Proposition 1(iv) (`prop1_iv_ideal_stabilizer_qss`, Ideal Stabilizer QSS Dichotomy)**:
For every local dimension `d ≥ 2`:
1. `Γ_F` admits an ideal `Z_d`-stabilizer QSS scheme (pure or mixed) if and only if `d = 2`.
2. `Γ_NF` admits an ideal `Z_d`-stabilizer QSS scheme (pure or mixed) if and only if `Odd d`. -/
theorem prop1_iv_ideal_stabilizer_qss {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ((∃ st : ZdStabState d 9, IsIdealZdStabQSS true st) ↔ d = 2) ∧
    ((∃ st : ZdStabState d 9, IsIdealZdStabQSS false st) ↔ Odd d) := by
  have hlogd : (0 : ℝ) < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hcodeRank_eval : ∀ (X : Finset (Fin 8)) (hX : X.Nonempty),
      (d = 2 → codeRank (genCubeCode 2 d) (X.image swap46) = (Layer3.ag32Rank X : ℝ) * Real.log d) ∧
      (Odd d → codeRank (genCubeCode 2 d) (X.image swap46) = (Layer3.r8Rank X : ℝ) * Real.log d) := by
    intro X hX
    have hpc := cubeCode_proj_card hd X hX
    constructor
    · intro hd2
      unfold codeRank
      rw [hpc.1 hd2, hd2, Nat.cast_pow, Real.log_pow]
    · intro hodd
      unfold codeRank
      rw [hpc.2 hodd, Nat.cast_pow, Real.log_pow]
  constructor
  · constructor
    · rintro ⟨st, hqss⟩; exact prop1_iv_forward hqss
    · intro hd2
      refine ⟨cubeQSSState9 hd, ?_⟩
      have hS0 : (cubeQSSState9 hd).entropy {0} = Real.log d := by
        have h1 := cubeQSSState9_entropy hd {0}
        rw [Finset.image_singleton] at h1
        have hcr := (hcodeRank_eval {0} ⟨0, Finset.mem_singleton_self 0⟩).1 hd2
        rw [hcr] at h1
        have hr0 : Layer3.ag32Rank ({0} : Finset (Fin 8)) = 1 := rfl
        rw [hr0] at h1; norm_num at h1; linarith
      refine ⟨by rw [hS0]; exact hlogd, fun p => ?_, fun T hT => ?_⟩
      · rw [hS0]
        have hp9 : (cubeQSSState9 hd).m (playerToFin9 p) = 1 := by
          change cubePadSizes (playerToFin9 p) = 1
          dsimp [cubePadSizes, playerToFin9]; simp only [show p.val + 1 < 8 by omega, ↓reduceIte]
        rw [hp9]; simp
      · let T8 : Finset (Fin 8) := T.image Fin.succ
        have hT8_img : T8.image Fin.castSucc = T.image playerToFin9 := by
          ext x; simp [T8, playerToFin9_eq_castSucc_succ]
        have h0T8 : (0 : Fin 8) ∉ T8 := by
          simp only [T8, Finset.mem_image, not_exists, not_and]
          intro q _ h; exact Fin.succ_ne_zero q h
        have h0T8_img : (insert 0 T8).image Fin.castSucc = insert 0 (T.image playerToFin9) := by
          rw [Finset.image_insert, hT8_img]; rfl
        have hS_T := cubeQSSState9_entropy hd T8
        have hS_0T := cubeQSSState9_entropy hd (insert 0 T8)
        rw [hT8_img] at hS_T
        rw [h0T8_img] at hS_0T
        have hcr_T := (hcodeRank_eval T8 (hT.image Fin.succ)).1 hd2
        have hcr_0T := (hcodeRank_eval (insert 0 T8) ⟨0, Finset.mem_insert_self 0 T8⟩).1 hd2
        rw [hcr_T] at hS_T
        rw [hcr_0T, Finset.card_insert_of_notMem h0T8] at hS_0T
        let t := playerMask7 T
        have ht_lt : t < 128 := by
          dsimp only [t, playerMask7]
          have hle := Finset.sum_le_sum_of_subset (f := fun p : Fin 7 => pow28 p.val) (Finset.subset_univ T)
          have hu : (∑ p : Fin 7, pow28 p.val) = 127 := by decide
          omega
        have ht_pos : 0 < t := by
          rcases hT with ⟨p, hp⟩
          have hle : pow28 p.val ≤ t :=
            Finset.single_le_sum (f := fun q : Fin 7 => pow28 q.val) (fun _ _ => Nat.zero_le _) hp
          have hpos : ∀ q : Fin 7, 0 < pow28 q.val := by decide
          exact lt_of_lt_of_le (hpos p) hle
        have hmaskT : maskPlayers7 t = T := by
          have h1 := maskToFinset8_finsetToMask8 (T.image Fin.castSucc)
          ext p
          have hm : finsetToMask8 (T.image Fin.castSucc) = t := by
            dsimp only [finsetToMask8, t, playerMask7]
            rw [Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
            rfl
          rw [hm] at h1
          have hiff : p.castSucc ∈ maskToFinset8 t ↔ p.castSucc ∈ T.image Fin.castSucc := by rw [h1]
          simpa [maskPlayers7, maskToFinset8, mem_image_inj_iff (Fin.castSucc_injective 7)] using hiff
        have hacc_rk := (ag32_r8_access_rank t ht_pos ht_lt).1
        rw [hmaskT] at hacc_rk
        dsimp only
        rw [hS_0T, hS_T, hS0]
        change (2 * ((Layer3.ag32Rank (insert 0 T8) : ℝ) * Real.log d) - ((T8.card + 1 : ℕ) : ℝ) * Real.log d) =
          if isAuthCase true t = true then
            (2 * ((Layer3.ag32Rank T8 : ℝ) * Real.log d) - (T8.card : ℝ) * Real.log d) - Real.log d
          else
            (2 * ((Layer3.ag32Rank T8 : ℝ) * Real.log d) - (T8.card : ℝ) * Real.log d) + Real.log d
        rw [hacc_rk]
        cases ha : isAuthCase true t
        · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
        · simp only [↓reduceIte]; push_cast; ring
  · constructor
    · rintro ⟨st, hqss⟩; exact prop1_iv_forward hqss
    · intro hodd
      refine ⟨cubeQSSState9 hd, ?_⟩
      have hS0 : (cubeQSSState9 hd).entropy {0} = Real.log d := by
        have h1 := cubeQSSState9_entropy hd {0}
        rw [Finset.image_singleton] at h1
        have hcr := (hcodeRank_eval {0} ⟨0, Finset.mem_singleton_self 0⟩).2 hodd
        rw [hcr] at h1
        have hr0 : Layer3.r8Rank ({0} : Finset (Fin 8)) = 1 := rfl
        rw [hr0] at h1; norm_num at h1; linarith
      refine ⟨by rw [hS0]; exact hlogd, fun p => ?_, fun T hT => ?_⟩
      · rw [hS0]
        have hp9 : (cubeQSSState9 hd).m (playerToFin9 p) = 1 := by
          change cubePadSizes (playerToFin9 p) = 1
          dsimp [cubePadSizes, playerToFin9]; simp only [show p.val + 1 < 8 by omega, ↓reduceIte]
        rw [hp9]; simp
      · let T8 : Finset (Fin 8) := T.image Fin.succ
        have hT8_img : T8.image Fin.castSucc = T.image playerToFin9 := by
          ext x; simp [T8, playerToFin9_eq_castSucc_succ]
        have h0T8 : (0 : Fin 8) ∉ T8 := by
          simp only [T8, Finset.mem_image, not_exists, not_and]
          intro q _ h; exact Fin.succ_ne_zero q h
        have h0T8_img : (insert 0 T8).image Fin.castSucc = insert 0 (T.image playerToFin9) := by
          rw [Finset.image_insert, hT8_img]; rfl
        have hS_T := cubeQSSState9_entropy hd T8
        have hS_0T := cubeQSSState9_entropy hd (insert 0 T8)
        rw [hT8_img] at hS_T
        rw [h0T8_img] at hS_0T
        have hcr_T := (hcodeRank_eval T8 (hT.image Fin.succ)).2 hodd
        have hcr_0T := (hcodeRank_eval (insert 0 T8) ⟨0, Finset.mem_insert_self 0 T8⟩).2 hodd
        rw [hcr_T] at hS_T
        rw [hcr_0T, Finset.card_insert_of_notMem h0T8] at hS_0T
        let t := playerMask7 T
        have ht_lt : t < 128 := by
          dsimp only [t, playerMask7]
          have hle := Finset.sum_le_sum_of_subset (f := fun p : Fin 7 => pow28 p.val) (Finset.subset_univ T)
          have hu : (∑ p : Fin 7, pow28 p.val) = 127 := by decide
          omega
        have ht_pos : 0 < t := by
          rcases hT with ⟨p, hp⟩
          have hle : pow28 p.val ≤ t :=
            Finset.single_le_sum (f := fun q : Fin 7 => pow28 q.val) (fun _ _ => Nat.zero_le _) hp
          have hpos : ∀ q : Fin 7, 0 < pow28 q.val := by decide
          exact lt_of_lt_of_le (hpos p) hle
        have hmaskT : maskPlayers7 t = T := by
          have h1 := maskToFinset8_finsetToMask8 (T.image Fin.castSucc)
          ext p
          have hm : finsetToMask8 (T.image Fin.castSucc) = t := by
            dsimp only [finsetToMask8, t, playerMask7]
            rw [Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
            rfl
          rw [hm] at h1
          have hiff : p.castSucc ∈ maskToFinset8 t ↔ p.castSucc ∈ T.image Fin.castSucc := by rw [h1]
          simpa [maskPlayers7, maskToFinset8, mem_image_inj_iff (Fin.castSucc_injective 7)] using hiff
        have hacc_rk := (ag32_r8_access_rank t ht_pos ht_lt).2
        rw [hmaskT] at hacc_rk
        dsimp only
        rw [hS_0T, hS_T, hS0]
        change (2 * ((Layer3.r8Rank (insert 0 T8) : ℝ) * Real.log d) - ((T8.card + 1 : ℕ) : ℝ) * Real.log d) =
          if isAuthCase false t = true then
            (2 * ((Layer3.r8Rank T8 : ℝ) * Real.log d) - (T8.card : ℝ) * Real.log d) - Real.log d
          else
            (2 * ((Layer3.r8Rank T8 : ℝ) * Real.log d) - (T8.card : ℝ) * Real.log d) + Real.log d
        rw [hacc_rk]
        cases ha : isAuthCase false t
        · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
        · simp only [↓reduceIte]; push_cast; ring

end IdealQSSConverse

end M1Lean
