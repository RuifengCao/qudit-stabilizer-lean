module

public import M1Lean.DictionaryCSS
public import M1Lean.GeneralLemma1
public import M1Lean.TwoPowerChain
public import M1Lean.TransferF9
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Divisibility Poset, Sandwich Theorem, Generalized Cube Codes, and Galois Qudits
(M1 Theorems 4 & 7, Proposition 5, Supplementary Note 4 / `appD_cubes.tex`)

Formalizes the complete algebraic architecture of M1 Section 3 and Supplementary Note 4:
1. **Divisibility Corollary (`cor_divisibility_stab`)**: `d ∣ d' → Stab_n(Z_d) ⊆ Stab_n(Z_{d'})`.
2. **Doubled Codes (`lemma4_1_doubled_code`, `lem:D-doubled`)**: for any additive code `C ≤ (ZMod d)^m`
   on `n` visible parties, the doubled CSS state `C^(2) = {(c, c)}` (with the purifier holding the
   second copy) has exact visible entropies `S(X) = codeRank C X` for every `X ⊆ Fin n`.
3. **Sandwich Proposition (`prop5_sandwich`, `prop:sandwich`)**:
   - Every linear separation of `L_n(Z_d)` from `L_n(Z_{d'})` transfers (via `balancedForm` and
     doubled codes) to a linear separation of `Stab_n(Z_d)` from `Stab_n(Z_{d'})`.
   - Conversely, inclusion `L_{n+1}(Z_d) ⊆ L_{n+1}(Z_{d'})` implies `Stab_n(Z_d) ⊆ Stab_n(Z_{d'})`.
4. **Generalized Cube Codes (`genCubeCode`, `lemma4_2_cube_selfdual`, `lemma4_3_cube_field_ranks`,
   `prop4_4_cube_onecut`)**: self-duality when `Nat.Coprime (t - 1) N`, contraction at the purifier
   producing the `J - I` configuration, and the exact one-cut theorem (`prop:onecut`) comparing
   `GF(p)` and `GF(q)` (`q > p` prime).
5. **Galois Qudits (`prop4_5_galois_qudits`, `prop:galois`)**: symplectic identification of the
   trace-symplectic phase space of a Galois qudit over a finite field extension `F / ZMod p` of
   degree `k` with `k` qudits of dimension `p`, showing their stabilizer entropy cones coincide.
6. **Incomparability of Primes (`thm7_primes_incomparable`, `thm:primes`)** and **Divisibility
   Poset Theorem (`thm4_divisibility_poset`, `thm:divisibility`)**: for all `d, d' ≥ 2` and
   `n ≥ 2 * max d d' + 2`, `Stab_n(Z_d) ⊆ Stab_n(Z_{d'}) ↔ d ∣ d'`.
-/

@[expose] public section

open scoped BigOperators

namespace M1Lean

/-! ## 1. Divisibility Embedding, Doubled Codes, and Sandwich Proposition -/

section SandwichAndDoubled

/-- **M1 Divisibility Corollary (`cor:divisibility`)**:
If `d ∣ d'` (`d, d' ≥ 2`), every `Z_d`-qudit stabilizer state on `n` systems has its exact entropy
vector realized by a `Z_{d'}`-qudit stabilizer state on `n` systems. -/
theorem cor_divisibility_stab {d d' n : ℕ} [NeZero d] [NeZero d']
    (hd : 2 ≤ d) (hd' : 2 ≤ d') (hdvd : d ∣ d') (st : ZdStabState d n) :
    ∃ st' : ZdStabState d' n, ∀ X : Finset (Fin n), st'.entropy X = st.entropy X :=
  zdStabState_divisibility_embed hd hd' hdvd st

/-- Total coordinate count `∑ i, m i` of an `n`-party code space. -/
def doubledSizes {n : ℕ} (m : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc m (∑ i : Fin n, m i)

/-- **M1 Supplementary Lemma 4.1 (`lem:D-doubled`, Doubled codes)**:
For any additive code `C ≤ CodeSpace d m` (`d ≥ 2`) distributed among `n` visible parties `Fin n`,
there exists a `Z_d` CSS stabilizer state `st : ZdStabState d (n + 1)` (whose purifier `Fin.last n`
holds a copy of all coordinates of `C`) satisfying `st.entropy (X.image Fin.castSucc) = codeRank C X`
for every subset `X ⊆ Fin n`. -/
theorem lemma4_1_doubled_code {d n : ℕ} [NeZero d] (hd : 2 ≤ d) {m : Fin n → ℕ}
    (C : AddSubgroup (CodeSpace d m)) :
    ∃ (C2 : AddSubgroup (CodeSpace d (doubledSizes m))),
      ∀ X : Finset (Fin n),
        (cssStabState hd C2).entropy (X.image Fin.castSucc) = codeRank C X := by
  classical
  have hcard_sig : Fintype.card (Σ i : Fin n, Fin (m i)) = ∑ i : Fin n, m i := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ => Fintype.card_fin (m i)
  let eFlat : (Σ i : Fin n, Fin (m i)) ≃ Fin (∑ i : Fin n, m i) :=
    Fintype.equivFinOfCardEq hcard_sig
  let dbl : CodeSpace d m →+ CodeSpace d (doubledSizes m) :=
    { toFun := fun c =>
        Fin.snoc (α := fun i => Fin (doubledSizes m i) → ZMod d)
          (fun i k => c i ⟨k.1, by simpa [doubledSizes] using k.2⟩)
          (fun k =>
            let p := eFlat.symm ⟨k.1, by simpa [doubledSizes] using k.2⟩
            c p.1 p.2)
      map_zero' := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · funext k; simp [Fin.snoc_last]
        · funext k; simp [Fin.snoc_castSucc]
      map_add' := fun c1 c2 => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · funext k; simp [Fin.snoc_last]
        · funext k; simp [Fin.snoc_castSucc] }
  have hdbl_cast : ∀ (c : CodeSpace d m) (i : Fin n) (k : Fin (doubledSizes m i.castSucc)),
      dbl c i.castSucc k = c i ⟨k.1, by simpa [doubledSizes] using k.2⟩ := fun c i k => by
    simp [dbl, Fin.snoc_castSucc]
  have hdbl_last : ∀ (c : CodeSpace d m) (k : Fin (doubledSizes m (Fin.last n))),
      dbl c (Fin.last n) k =
        c (eFlat.symm ⟨k.1, by simpa [doubledSizes] using k.2⟩).1
          (eFlat.symm ⟨k.1, by simpa [doubledSizes] using k.2⟩).2 := fun c k => by
    simp [dbl, Fin.snoc_last]
  have hlast_inj : ∀ c1 c2 : CodeSpace d m, dbl c1 (Fin.last n) = dbl c2 (Fin.last n) → c1 = c2 := by
    intro c1 c2 h
    funext i j
    let k : Fin (doubledSizes m (Fin.last n)) :=
      ⟨(eFlat ⟨i, j⟩).1, by simp [doubledSizes, (eFlat ⟨i, j⟩).2]⟩
    have hk := congrFun h k
    rw [hdbl_last, hdbl_last] at hk
    have heq : eFlat.symm ⟨k.1, by simpa [doubledSizes] using k.2⟩ = ⟨i, j⟩ := by
      have : (⟨k.1, by simpa [doubledSizes] using k.2⟩ : Fin (∑ r : Fin n, m r)) = eFlat ⟨i, j⟩ :=
        Fin.ext rfl
      rw [this, eFlat.symm_apply_apply]
    set p := eFlat.symm ⟨k.1, by simpa [doubledSizes] using k.2⟩
    rw [heq] at hk
    exact hk
  let C2 : AddSubgroup (CodeSpace d (doubledSizes m)) := C.map dbl
  refine ⟨C2, fun X => ?_⟩
  let embX : Finset (Fin (n + 1)) := X.image Fin.castSucc
  rw [(lemma1_5_css_entropy hd C2 embX).1]
  unfold connFun codeRank
  have hlast_in_compl : Fin.last n ∈ Finset.univ \ embX := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, embX, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    exact Fin.castSucc_ne_last i hi
  -- Projection onto any set containing `Fin.last n` is bijective with `C`.
  have hcard_with_last : ∀ Y : Finset (Fin (n + 1)), Fin.last n ∈ Y →
      Nat.card ↥(C2.map (projCode Y)) = Nat.card ↥C := by
    intro Y hY
    let f : ↥C → ↥(C2.map (projCode Y)) := fun c => ⟨projCode Y (dbl c.1), ⟨dbl c.1, ⟨c.1, c.2, rfl⟩, rfl⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro c1 c2 h
        apply Subtype.ext
        apply hlast_inj
        have h1 := congrFun (congrArg Subtype.val h) (Fin.last n)
        simpa [f, projCode, projCoords, hY] using h1
      · rintro ⟨w, _, ⟨c, hc, rfl⟩, rfl⟩
        exact ⟨⟨c, hc⟩, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f hf)).symm
  -- Projection onto `embX` has the same cardinality as `pr_X C`.
  have hcard_embX : Nat.card ↥(C2.map (projCode embX)) = Nat.card ↥(C.map (projCode X)) := by
    let g : ↥(C2.map (projCode embX)) → ↥(C.map (projCode X)) := fun w =>
      ⟨fun i j => if i ∈ X then w.1 i.castSucc ⟨j.1, by simp [doubledSizes, j.2]⟩ else 0, by
        rcases w.2 with ⟨_, ⟨c, hc, rfl⟩, hwc⟩
        refine ⟨c, hc, ?_⟩
        funext i j
        rw [← hwc]
        by_cases hi : i ∈ X
        · have hmem : i.castSucc ∈ embX := Finset.mem_image.mpr ⟨i, hi, rfl⟩
          simp only [projCode, projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hi, hmem, ↓reduceIte, hdbl_cast]
        · simp only [projCode, projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hi, ↓reduceIte, Pi.zero_apply]⟩
    have hg : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro ⟨w1, _, ⟨c1, _, rfl⟩, rfl⟩ ⟨w2, _, ⟨c2, _, rfl⟩, rfl⟩ h
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun r => ?_) i
        · have hnot : Fin.last n ∉ embX := by
            simp only [embX, Finset.mem_image]; rintro ⟨r, _, hr⟩; exact Fin.castSucc_ne_last r hr
          simp [projCode, projCoords, hnot]
        · funext k
          by_cases hr : r ∈ X
          · have hmem : r.castSucc ∈ embX := Finset.mem_image.mpr ⟨r, hr, rfl⟩
            have h1 := congrFun (congrFun (congrArg Subtype.val h) r) ⟨k.1, by simpa [doubledSizes] using k.2⟩
            simpa [g, hr] using h1
          · have hnot : r.castSucc ∉ embX := by
              simp only [embX, Finset.mem_image]; rintro ⟨r', hr', hEq⟩
              exact hr ((Fin.castSucc_injective n hEq) ▸ hr')
            simp [projCode, projCoords, hnot]
      · rintro ⟨v, c, hc, rfl⟩
        refine ⟨⟨projCode embX (dbl c), ⟨dbl c, ⟨c, hc, rfl⟩, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        funext i j
        by_cases hi : i ∈ X
        · have hmem : i.castSucc ∈ embX := Finset.mem_image.mpr ⟨i, hi, rfl⟩
          simp only [g, projCode, projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hi, hmem, ↓reduceIte, hdbl_cast]
        · simp only [g, projCode, projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hi, ↓reduceIte, Pi.zero_apply]
    exact Nat.card_congr (Equiv.ofBijective g hg)
  rw [hcard_embX, hcard_with_last (Finset.univ \ embX) hlast_in_compl,
      hcard_with_last Finset.univ (Finset.mem_univ _)]
  ring

/-- Visible-party entropy vector `X ↦ st.entropy (X.image Fin.castSucc)` of an `(n + 1)`-system
stabilizer state (`n` visible parties + purifier `Fin.last n`). -/
noncomputable def visEntropy {d n : ℕ} [NeZero d] (st : ZdStabState d (n + 1)) :
    Finset (Fin n) → ℝ :=
  fun X => st.entropy (X.image Fin.castSucc)

/-- Every `balancedForm f` that is valid on `Z_{d'}` subgroup arrangements on `Fin n` is also valid
on `visEntropy st'` for every `st' : ZdStabState d' (n + 1)`. -/
theorem balancedForm_nonneg_visEntropy {d' n : ℕ} [NeZero d']
    (f : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ (V : Type) [AddCommGroup V] [Fintype V] (U : Fin n → AddSubgroup V),
      (∀ v : V, d' • v = 0) → 0 ≤ f (subgroupPolymatroid U).val)
    (st' : ZdStabState d' (n + 1)) :
    0 ≤ balancedForm f (visEntropy st') := by
  classical
  have hcor := cor3_balanced_inequalities f hf
  rcases lemma1_4_stab_lift st' with ⟨V, _, _, U, hExp, hU⟩
  let Uvis : Fin n → AddSubgroup V := fun i => U i.castSucc
  have hvis_eq : (subgroupPolymatroid Uvis).val =
      visEntropy st' + ∑ i : Fin n, st'.entropy {i.castSucc} • indSet i := by
    ext X
    have hsub : subsum Uvis X = subsum U (X.image Fin.castSucc) := by
      unfold subsum Uvis
      rw [Finset.sup_image]
      rfl
    have h1 : (subgroupPolymatroid Uvis).val X = (subgroupPolymatroid U).val (X.image Fin.castSucc) := by
      simp only [subgroupPolymatroid, hsub]
    rw [h1, hU (X.image Fin.castSucc)]
    unfold liftS visEntropy
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indSet,
      ZdStabState.pureEntropy]
    rw [Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective n h)]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  have hbal_lin : balancedForm f (subgroupPolymatroid Uvis).val = balancedForm f (visEntropy st') := by
    rw [hvis_eq]
    have hadd : ∀ a b : Finset (Fin n) → ℝ, balancedForm f (a + b) = balancedForm f a + balancedForm f b := by
      intro a b; unfold balancedForm
      rw [map_add]
      have hs : ∑ i : Fin n, f (indSet i) * ((a + b) Finset.univ - (a + b) (Finset.univ.erase i)) =
          (∑ i : Fin n, f (indSet i) * (a Finset.univ - a (Finset.univ.erase i))) +
          (∑ i : Fin n, f (indSet i) * (b Finset.univ - b (Finset.univ.erase i))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
      rw [hs]; ring
    have hsum_zero : balancedForm f (∑ i : Fin n, st'.entropy {i.castSucc} • indSet i) = 0 := by
      have hgen : ∀ S : Finset (Fin n),
          balancedForm f (∑ i ∈ S, st'.entropy {i.castSucc} • indSet i) = 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [balancedForm]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, hadd, ih, add_zero]
          have hsmul : ∀ (c : ℝ) (g : Finset (Fin n) → ℝ), balancedForm f (c • g) = c * balancedForm f g := by
            intro c g; unfold balancedForm
            rw [map_smul, smul_eq_mul, mul_sub, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [hsmul, hcor.1 a, mul_zero]
      exact hgen Finset.univ
    rw [hadd, hsum_zero, add_zero]
  rw [← hbal_lin]
  exact hcor.2.1 V Uvis hExp

/-- Indicator `indSet i` is `(1 / log d')` times a subgroup rank vector of exponent `d'`. -/
theorem functional_nonneg_indSet {d' n : ℕ} [NeZero d'] (hd' : 2 ≤ d')
    (f : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ (V : Type) [AddCommGroup V] [Fintype V] (U : Fin n → AddSubgroup V),
      (∀ v : V, d' • v = 0) → 0 ≤ f (subgroupPolymatroid U).val)
    (i : Fin n) :
    0 ≤ f (indSet i) := by
  classical
  let U : Fin n → AddSubgroup (ZMod d') := fun j => if j = i then ⊤ else ⊥
  have hExp : ∀ v : ZMod d', d' • v = 0 := fun v => by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hfn : (subgroupPolymatroid U).val = Real.log d' • indSet i := by
    ext X
    simp only [subgroupPolymatroid, Pi.smul_apply, smul_eq_mul, indSet]
    by_cases hi : i ∈ X
    · have htop : subsum U X = ⊤ := by
        rw [eq_top_iff]; refine (Finset.le_sup hi : U i ≤ subsum U X).trans' (by simp [U])
      rw [htop]; simp only [hi, ↓reduceIte, mul_one]
      unfold subgroupRank
      rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
    · have hbot : subsum U X = ⊥ := by
        rw [eq_bot_iff]; refine Finset.sup_le fun j hj => ?_
        have hne : j ≠ i := fun h => hi (h ▸ hj)
        simp [U, hne]
      rw [hbot, subgroupRank_bot]; simp [hi]
  have hnn := hf (ZMod d') U hExp
  rw [hfn, map_smul, smul_eq_mul] at hnn
  have hlog : (0 : ℝ) < Real.log (d' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d'))
  nlinarith

/-- **M1 Proposition 5 (`prop:sandwich`, Sandwich Theorem)**:
1. (First implication) Any linear inequality `f ≥ 0` on `L_n(Z_{d'})` that is strictly violated by
   some `Z_d` subgroup arrangement `U` on `Fin n` yields its balanced form `balancedForm f`, which
   is nonnegative on `visEntropy st'` for every `st' : ZdStabState d' (n + 1)` and strictly negative
   on an explicit doubled CSS state `st : ZdStabState d (n + 1)` (so `Stab_n(Z_d) ⊄ Stab_n(Z_{d'})`).
2. (Second implication) Conversely, if every `Z_d` subgroup rank vector on `Fin (n + 1)` lies in the
   conic hull of `Z_{d'}` subgroup rank vectors on `Fin (n + 1)`, then every `Z_d` stabilizer
   entropy vector on `Fin (n + 1)` lies in the conic hull of `Z_{d'}` stabilizer entropy vectors. -/
theorem prop5_sandwich {d d' n : ℕ} [NeZero d] [NeZero d'] (hd : 2 ≤ d) (hd' : 2 ≤ d') :
    (∀ (f : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ)
      (V : Type) [AddCommGroup V] [Fintype V] (U : Fin n → AddSubgroup V),
      (∀ (W : Type) [AddCommGroup W] [Fintype W] (Uw : Fin n → AddSubgroup W),
        (∀ w : W, d' • w = 0) → 0 ≤ f (subgroupPolymatroid Uw).val) →
      (∀ v : V, d • v = 0) →
      f (subgroupPolymatroid U).val < 0 →
      (∀ st' : ZdStabState d' (n + 1), 0 ≤ balancedForm f (visEntropy st')) ∧
      ∃ st : ZdStabState d (n + 1), balancedForm f (visEntropy st) < 0) ∧
    ((∀ (V : Type) [AddCommGroup V] [Fintype V] (U : Fin (n + 1) → AddSubgroup V),
      (∀ v : V, d • v = 0) →
      ∃ (k : ℕ) (w : Fin k → ℝ)
        (Ws : Fin k → Type) (hG : ∀ j, AddCommGroup (Ws j)) (hF : ∀ j, Fintype (Ws j))
        (Us : ∀ j, Fin (n + 1) → @AddSubgroup (Ws j) (hG j).toAddGroup),
        (∀ j, 0 ≤ w j) ∧ (∀ j (x : Ws j), d' • x = 0) ∧
        ∀ X : Finset (Fin (n + 1)),
          (subgroupPolymatroid U).val X =
            ∑ j : Fin k, w j * (@subgroupPolymatroid (Ws j) (hG j) (hF j) (n + 1) (Us j)).val X) →
     ∀ st : ZdStabState d (n + 1),
      ∃ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState d' (n + 1)),
        (∀ j, 0 ≤ w j) ∧ ∀ X : Finset (Fin (n + 1)),
          st.entropy X = ∑ j : Fin k, w j * (sts j).entropy X) := by
  constructor
  · intro f V _ _ U hf hExp hneg
    refine ⟨fun st' => balancedForm_nonneg_visEntropy f hf st', ?_⟩
    rcases lemma1_6_subgroup_realize_code hExp U with ⟨m, C, hC⟩
    rcases lemma4_1_doubled_code hd C with ⟨C2, hC2⟩
    refine ⟨cssStabState hd C2, ?_⟩
    have hvis : visEntropy (cssStabState hd C2) = (subgroupPolymatroid U).val := by
      ext X; exact (hC2 X).trans (hC X)
    rw [hvis]
    unfold balancedForm
    have hsum_nn : 0 ≤ ∑ i : Fin n, f (indSet i) *
        ((subgroupPolymatroid U).val Finset.univ - (subgroupPolymatroid U).val (Finset.univ.erase i)) := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg (functional_nonneg_indSet hd' f hf i) ?_
      have hmono := (subgroupPolymatroid U).mono (Finset.erase_subset i Finset.univ)
      linarith
    linarith
  · intro hinc st
    rcases lemma1_4_stab_lift st with ⟨V, _, _, U, hExp, hU⟩
    rcases hinc V U hExp with ⟨k, w, Ws, hG, hF, Us, hw, hExp', hcomb⟩
    have hreal : ∀ j : Fin k, ∃ stj : ZdStabState d' (n + 1),
        ∀ X : Finset (Fin (n + 1)),
          stj.entropy X =
            connFun (@subgroupPolymatroid (Ws j) (hG j) (hF j) (n + 1) (Us j)).val X := by
      intro j
      let _ : AddCommGroup (Ws j) := hG j
      let _ : Fintype (Ws j) := hF j
      exact (prop2_dictionary_reduction (d := d') (n := n + 1) hd').2 (Ws j) (Us j) (hExp' j)
    let sts : Fin k → ZdStabState d' (n + 1) := fun j => Classical.choose (hreal j)
    have hsts : ∀ j X, (sts j).entropy X =
        connFun (@subgroupPolymatroid (Ws j) (hG j) (hF j) (n + 1) (Us j)).val X :=
      fun j => Classical.choose_spec (hreal j)
    refine ⟨k, fun j => w j / 2, sts, fun j => by linarith [hw j], fun X => ?_⟩
    have hconn_lift : connFun (liftS st.pureEntropy) X = 2 * st.entropy X := by
      unfold connFun liftS ZdStabState.pureEntropy
      have hsplit : (∑ i ∈ X, st.entropy {i}) + (∑ i ∈ Finset.univ \ X, st.entropy {i}) =
          ∑ i : Fin (n + 1), st.entropy {i} := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
      have hp : st.entropy (Finset.univ \ X) = st.entropy X := st.entropy_purity X
      have hu : st.entropy Finset.univ = 0 := st.pureEntropy.univ_zero
      linarith
    have hconn_U : connFun (subgroupPolymatroid U).val X =
        ∑ j : Fin k, w j * (sts j).entropy X := by
      unfold connFun
      rw [hcomb X, hcomb (Finset.univ \ X), hcomb Finset.univ,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsts j X]; unfold connFun; ring
    have hU_eq : connFun (subgroupPolymatroid U).val X = connFun (liftS st.pureEntropy) X := by
      unfold connFun; rw [hU X, hU (Finset.univ \ X), hU Finset.univ]
    rw [hU_eq, hconn_lift] at hconn_U
    have hdiv : ∑ j : Fin k, (w j / 2) * (sts j).entropy X =
        (∑ j : Fin k, w j * (sts j).entropy X) / 2 := by
      rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    linarith

end SandwichAndDoubled

/-! ## 2. Generalized Cube Codes, Self-Duality, and One-Cut Proposition -/

section GeneralizedCubeCodes

/-- Coordinate index type `Fin (2 * (t + 1) + 2)` of the generalized cube code `C_t(Z_N)`:
- `0` : origin / purifier `O = 0`
- `1 .. t + 1` : `A_j = e_j` (`j : Fin (t + 1)`)
- `t + 2 .. 2t + 2` : `B_j = c - e_j` (`j : Fin (t + 1)`)
- `2t + 3` : `C = c = (1, ..., 1)`. -/
def cubeIdxO (t : ℕ) : Fin (2 * (t + 1) + 2) := ⟨0, by omega⟩
def cubeIdxA (t : ℕ) (j : Fin (t + 1)) : Fin (2 * (t + 1) + 2) := ⟨j.1 + 1, by omega⟩
def cubeIdxB (t : ℕ) (j : Fin (t + 1)) : Fin (2 * (t + 1) + 2) := ⟨j.1 + t + 2, by omega⟩
def cubeIdxC (t : ℕ) : Fin (2 * (t + 1) + 2) := ⟨2 * (t + 1) + 1, by omega⟩

/-- Point coordinates in `{0, 1}^{t+1}` of each vertex of the generalized cube. -/
def cubePt (t : ℕ) (i : Fin (2 * (t + 1) + 2)) (j : Fin (t + 1)) : ℤ :=
  if i.1 = 0 then 0
  else if i.1 ≤ t + 1 then (if i.1 - 1 = j.1 then 1 else 0)
  else if i.1 ≤ 2 * (t + 1) then (if i.1 - (t + 2) = j.1 then 0 else 1)
  else 1

/-- Affine evaluation encoder `(c_0, x) ↦ (i ↦ c_0 + ∑_j cubePt t i j * x j)` for `C_t(Z_N)`. -/
def genCubeEnc (t N : ℕ) :
    (ZMod N × (Fin (t + 1) → ZMod N)) →+ CodeSpace N (fun _ : Fin (2 * (t + 1) + 2) => 1) where
  toFun p i _ := p.1 + ∑ j : Fin (t + 1), (cubePt t i j : ZMod N) * p.2 j
  map_zero' := by funext i k; simp
  map_add' p q := by
    funext i k
    change (p.1 + q.1) + ∑ j : Fin (t + 1), (cubePt t i j : ZMod N) * (p.2 j + q.2 j) =
      (p.1 + ∑ j : Fin (t + 1), (cubePt t i j : ZMod N) * p.2 j) +
      (q.1 + ∑ j : Fin (t + 1), (cubePt t i j : ZMod N) * q.2 j)
    simp_rw [mul_add, Finset.sum_add_distrib]; ring

/-- The generalized cube code `C_t(Z_N) ≤ (ZMod N)^(2t + 4)`. -/
def genCubeCode (t N : ℕ) : AddSubgroup (CodeSpace N (fun _ : Fin (2 * (t + 1) + 2) => 1)) :=
  (genCubeEnc t N).range

/-- The generalized cube CSS stabilizer state on `2t + 4` qudits of dimension `N`. -/
noncomputable def genCubeCSSState (t N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    ZdStabState N (2 * (t + 1) + 2) :=
  cssStabState hN (genCubeCode t N)

/-- Integer self-duality weights `w_i`: `+(t - 1)` at `O`, `-1` at `A_j`, `+1` at `B_j`, `-(t - 1)` at `C`. -/
def cubeWeight (t : ℕ) (i : Fin (2 * (t + 1) + 2)) : ℤ :=
  if i.1 = 0 then ((t : ℤ) - 1)
  else if i.1 ≤ t + 1 then -1
  else if i.1 ≤ 2 * (t + 1) then 1
  else -((t : ℤ) - 1)

private theorem cube_sum_split {α : Type*} [AddCommMonoid α] (t : ℕ)
    (f : Fin (2 * (t + 1) + 2) → α) :
    ∑ i : Fin (2 * (t + 1) + 2), f i =
      f (cubeIdxO t) + (∑ j : Fin (t + 1), f (cubeIdxA t j)) +
        (∑ j : Fin (t + 1), f (cubeIdxB t j)) + f (cubeIdxC t) := by
  let S0 : Finset (Fin (2 * (t + 1) + 2)) := {cubeIdxO t}
  let SA : Finset (Fin (2 * (t + 1) + 2)) := Finset.univ.image (cubeIdxA t)
  let SB : Finset (Fin (2 * (t + 1) + 2)) := Finset.univ.image (cubeIdxB t)
  let SC : Finset (Fin (2 * (t + 1) + 2)) := {cubeIdxC t}
  have hdisj0A : Disjoint S0 SA := by
    rw [Finset.disjoint_left]; intro i hi0 hiA
    simp only [S0, SA, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hi0 hiA
    rcases hiA with ⟨j, hj⟩; subst hi0; have := congrArg Fin.val hj; simp [cubeIdxO, cubeIdxA] at this
  have hdisj0AB : Disjoint (S0 ∪ SA) SB := by
    rw [Finset.disjoint_left]; intro i hi0A hiB
    simp only [S0, SA, SB, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hi0A hiB
    rcases hiB with ⟨k, hk⟩
    rcases hi0A with rfl | ⟨j, hj⟩
    · have := congrArg Fin.val hk; simp [cubeIdxO, cubeIdxB] at this
    · have := congrArg Fin.val (hj.trans hk.symm); simp [cubeIdxA, cubeIdxB] at this; omega
  have hdisj0ABC : Disjoint (S0 ∪ SA ∪ SB) SC := by
    rw [Finset.disjoint_left]; intro i hi hiC
    simp only [S0, SA, SB, SC, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hi hiC
    subst hiC
    rcases hi with (h0 | ⟨j, hj⟩) | ⟨j, hj⟩
    · have := congrArg Fin.val h0; simp [cubeIdxO, cubeIdxC] at this
    · have := congrArg Fin.val hj; simp [cubeIdxA, cubeIdxC] at this; omega
    · have := congrArg Fin.val hj; simp [cubeIdxB, cubeIdxC] at this; omega
  have huniv : S0 ∪ SA ∪ SB ∪ SC = Finset.univ := by
    ext i; simp only [S0, SA, SB, SC, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, iff_true]
    by_cases h0 : i.1 = 0
    · left; left; left; exact Fin.ext h0
    · by_cases hA : i.1 ≤ t + 1
      · left; left; right; exact ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp [cubeIdxA]; omega)⟩
      · by_cases hB : i.1 ≤ 2 * (t + 1)
        · left; right; exact ⟨⟨i.1 - (t + 2), by omega⟩, Fin.ext (by simp [cubeIdxB]; omega)⟩
        · right; exact Fin.ext (by simp [cubeIdxC]; omega)
  have hAinj : Function.Injective (cubeIdxA t) := fun j1 j2 h => Fin.ext (by
    have := congrArg Fin.val h; simp [cubeIdxA] at this; exact this)
  have hBinj : Function.Injective (cubeIdxB t) := fun j1 j2 h => Fin.ext (by
    have := congrArg Fin.val h; simp [cubeIdxB] at this; exact this)
  rw [← huniv, Finset.sum_union hdisj0ABC, Finset.sum_union hdisj0AB, Finset.sum_union hdisj0A]
  simp [S0, SA, SB, SC, Finset.sum_image (fun _ _ _ _ h => hAinj h),
        Finset.sum_image (fun _ _ _ _ h => hBinj h)]

private theorem cubePt_O (t : ℕ) (j : Fin (t + 1)) : cubePt t (cubeIdxO t) j = 0 := by
  simp [cubePt, cubeIdxO]

private theorem cubePt_A (t : ℕ) (i j : Fin (t + 1)) :
    cubePt t (cubeIdxA t i) j = if i = j then 1 else 0 := by
  have h1 : (cubeIdxA t i).1 ≠ 0 := by dsimp [cubeIdxA]; omega
  have h2 : (cubeIdxA t i).1 ≤ t + 1 := by dsimp [cubeIdxA]; omega
  have hsub : (cubeIdxA t i).1 - 1 = i.1 := Nat.add_sub_cancel i.1 1
  simp only [cubePt, h1, h2, ↓reduceIte, hsub]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp [hij, hne]

private theorem cubePt_B (t : ℕ) (i j : Fin (t + 1)) :
    cubePt t (cubeIdxB t i) j = if i = j then 0 else 1 := by
  have h1 : (cubeIdxB t i).1 ≠ 0 := by dsimp [cubeIdxB]; omega
  have h2 : ¬ ((cubeIdxB t i).1 ≤ t + 1) := by dsimp [cubeIdxB]; omega
  have h3 : (cubeIdxB t i).1 ≤ 2 * (t + 1) := by dsimp [cubeIdxB]; omega
  have hsub : (cubeIdxB t i).1 - (t + 2) = i.1 := by dsimp [cubeIdxB]; omega
  simp only [cubePt, h1, ↓reduceIte, h2, h3, hsub]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp [hij, hne]

private theorem cubePt_C (t : ℕ) (j : Fin (t + 1)) : cubePt t (cubeIdxC t) j = 1 := by
  have h1 : (cubeIdxC t).1 ≠ 0 := by dsimp [cubeIdxC]; omega
  have h2 : ¬ ((cubeIdxC t).1 ≤ t + 1) := by dsimp [cubeIdxC]; omega
  have h3 : ¬ ((cubeIdxC t).1 ≤ 2 * (t + 1)) := by dsimp [cubeIdxC]; omega
  simp [cubePt, h1, h2, h3]

private theorem cubeWeight_O (t : ℕ) : cubeWeight t (cubeIdxO t) = (t : ℤ) - 1 := by
  simp [cubeWeight, cubeIdxO]

private theorem cubeWeight_A (t : ℕ) (j : Fin (t + 1)) : cubeWeight t (cubeIdxA t j) = -1 := by
  have h1 : (cubeIdxA t j).1 ≠ 0 := by dsimp [cubeIdxA]; omega
  have h2 : (cubeIdxA t j).1 ≤ t + 1 := by dsimp [cubeIdxA]; omega
  simp [cubeWeight, h1, h2]

private theorem cubeWeight_B (t : ℕ) (j : Fin (t + 1)) : cubeWeight t (cubeIdxB t j) = 1 := by
  have h1 : (cubeIdxB t j).1 ≠ 0 := by dsimp [cubeIdxB]; omega
  have h2 : ¬ ((cubeIdxB t j).1 ≤ t + 1) := by dsimp [cubeIdxB]; omega
  have h3 : (cubeIdxB t j).1 ≤ 2 * (t + 1) := by dsimp [cubeIdxB]; omega
  simp [cubeWeight, h1, h2, h3]

private theorem cubeWeight_C (t : ℕ) : cubeWeight t (cubeIdxC t) = -((t : ℤ) - 1) := by
  have h1 : (cubeIdxC t).1 ≠ 0 := by dsimp [cubeIdxC]; omega
  have h2 : ¬ ((cubeIdxC t).1 ≤ t + 1) := by dsimp [cubeIdxC]; omega
  have h3 : ¬ ((cubeIdxC t).1 ≤ 2 * (t + 1)) := by dsimp [cubeIdxC]; omega
  simp [cubeWeight, h1, h2, h3]

private theorem genCubeEnc_eval_O (t N : ℕ) (p : ZMod N × (Fin (t + 1) → ZMod N)) :
    genCubeEnc t N p (cubeIdxO t) 0 = p.1 := by
  simp [genCubeEnc, cubePt_O]

private theorem genCubeEnc_eval_A (t N : ℕ) (p : ZMod N × (Fin (t + 1) → ZMod N)) (j : Fin (t + 1)) :
    genCubeEnc t N p (cubeIdxA t j) 0 = p.1 + p.2 j := by
  simp [genCubeEnc, cubePt_A]

private theorem genCubeEnc_eval_B (t N : ℕ) (p : ZMod N × (Fin (t + 1) → ZMod N)) (j : Fin (t + 1)) :
    genCubeEnc t N p (cubeIdxB t j) 0 = p.1 + (∑ k : Fin (t + 1), p.2 k) - p.2 j := by
  simp only [genCubeEnc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cubePt_B]
  have hsum : (∑ k : Fin (t + 1), ((if j = k then (0 : ℤ) else 1 : ℤ) : ZMod N) * p.2 k) =
      (∑ k : Fin (t + 1), p.2 k) - p.2 j := by
    have h1 : ∑ k : Fin (t + 1), ((if j = k then (0 : ℤ) else 1 : ℤ) : ZMod N) * p.2 k =
        ∑ k ∈ Finset.univ.erase j, p.2 k := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, Int.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun k hk => by
        have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        simp [hne]
    rw [h1, ← Finset.add_sum_erase Finset.univ p.2 (Finset.mem_univ j)]; ring
  rw [hsum]; ring

private theorem genCubeEnc_eval_C (t N : ℕ) (p : ZMod N × (Fin (t + 1) → ZMod N)) :
    genCubeEnc t N p (cubeIdxC t) 0 = p.1 + ∑ k : Fin (t + 1), p.2 k := by
  simp [genCubeEnc, cubePt_C]

private theorem genCubeEnc_injective (t N : ℕ) : Function.Injective (genCubeEnc t N) := by
  intro p q h
  have hO : p.1 = q.1 := by
    have := congrFun (congrFun h (cubeIdxO t)) 0
    rwa [genCubeEnc_eval_O, genCubeEnc_eval_O] at this
  refine Prod.ext hO (funext fun j => ?_)
  have hA := congrFun (congrFun h (cubeIdxA t j)) 0
  rw [genCubeEnc_eval_A, genCubeEnc_eval_A, hO] at hA
  exact add_left_cancel hA

/-- **M1 Supplementary Lemma 4.2 (`lem:cube-selfdual`, Self-duality of generalized cube codes)**:
When `t ≥ 2`, `N ≥ 2`, and `Nat.Coprime (t - 1) N`:
1. `genCubeCode t N` has size `N^(t + 2)` and is identically self-dual in rank:
   `codeRank (dualCode (genCubeCode t N)) X = codeRank (genCubeCode t N) X`.
2. `(genCubeCSSState t N hN).entropy X = 2 * codeRank (genCubeCode t N) X - X.card * Real.log N`,
   and `liftS (genCubeCSSState t N hN).pureEntropy X = 2 * codeRank (genCubeCode t N) X`.
3. Contracting `codeRank (genCubeCode t N)` at the purifier `O = cubeIdxO t` equals the rank of the
   `J - I` configuration (`jiA t N`, `jiB t N`, `jiC t N`): for every subset `Y` of
   `{A_j, B_j, C}`, `codeRank (genCubeCode t N) (insert O Y) - Real.log N` equals the subgroup rank
   of the corresponding `J - I` subgroups! -/
theorem lemma4_2_cube_selfdual {t N : ℕ} [NeZero N] (ht : 2 ≤ t) (hN : 2 ≤ N)
    (hcop : Nat.Coprime (t - 1) N) :
    let C := genCubeCode t N
    let st := genCubeCSSState t N hN
    Nat.card ↥C = N ^ (t + 2) ∧
    (∀ X, codeRank (dualCode C) X = codeRank C X) ∧
    (∀ X, st.entropy X = 2 * codeRank C X - (X.card : ℝ) * Real.log N) ∧
    (∀ X, liftS st.pureEntropy X = 2 * codeRank C X) ∧
    (∀ (U : Fin (2 * (t + 1) + 2) → AddSubgroup (Fin (t + 1) → ZMod N)),
      U (cubeIdxO t) = ⊥ →
      (∀ j, U (cubeIdxA t j) = jiA t N j) →
      (∀ j, U (cubeIdxB t j) = jiB t N j) →
      U (cubeIdxC t) = jiC t N →
      ∀ Y : Finset (Fin (2 * (t + 1) + 2)),
        codeRank C (insert (cubeIdxO t) Y) - Real.log N = subgroupRank (subsum U Y)) := by
  classical
  intro C st
  -- Integer orthogonality identities from `appD_cubes.tex` L36-40.
  have hsum_w : ∑ i : Fin (2 * (t + 1) + 2), cubeWeight t i = 0 := by
    rw [cube_sum_split]
    simp [cubeWeight_O, cubeWeight_A, cubeWeight_B, cubeWeight_C]
    ring
  have hsum_wx : ∀ j : Fin (t + 1), ∑ i : Fin (2 * (t + 1) + 2), cubeWeight t i * cubePt t i j = 0 := by
    intro j
    rw [cube_sum_split]
    simp only [cubeWeight_O, cubeWeight_A, cubeWeight_B, cubeWeight_C,
      cubePt_O, cubePt_A, cubePt_B, cubePt_C, mul_zero, zero_add, mul_one, neg_one_mul, one_mul]
    have hA : ∑ k : Fin (t + 1), -(if k = j then (1 : ℤ) else 0) = -1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hB : ∑ k : Fin (t + 1), (if k = j then (0 : ℤ) else 1) = (t : ℤ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, zero_add]
      have h1 : ∑ k ∈ Finset.univ.erase j, (if k = j then (0 : ℤ) else 1) =
          ∑ _k ∈ Finset.univ.erase j, (1 : ℤ) :=
        Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin]
      simp
    rw [hA, hB]; ring
  have hsum_wxx : ∀ j k : Fin (t + 1),
      ∑ i : Fin (2 * (t + 1) + 2), cubeWeight t i * cubePt t i j * cubePt t i k = 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      have hsq : ∀ i : Fin (2 * (t + 1) + 2),
          cubeWeight t i * cubePt t i j * cubePt t i j = cubeWeight t i * cubePt t i j := by
        intro i
        have h01 : cubePt t i j = 0 ∨ cubePt t i j = 1 := by
          unfold cubePt; split_ifs <;> simp
        rcases h01 with h | h <;> simp [h]
      simp_rw [hsq]; exact hsum_wx j
    · rw [cube_sum_split]
      simp only [cubeWeight_O, cubeWeight_A, cubeWeight_B, cubeWeight_C,
        cubePt_O, cubePt_A, cubePt_B, cubePt_C, mul_zero, zero_add, mul_one, neg_one_mul, one_mul]
      have hA : ∑ r : Fin (t + 1), -(if r = j then (1 : ℤ) else 0) * (if r = k then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hrj : r = j
        · subst hrj; simp [hjk]
        · simp [hrj]
      have hB : ∑ r : Fin (t + 1), (if r = j then (0 : ℤ) else 1) * (if r = k then (0 : ℤ) else 1) = (t : ℤ) - 1 := by
        let S := (Finset.univ.erase j).erase k
        have h1 : ∑ r : Fin (t + 1), (if r = j then (0 : ℤ) else 1) * (if r = k then (0 : ℤ) else 1) =
            ∑ r ∈ S, (1 : ℤ) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun r hr => ?_
            have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
            have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [hrj, hrk]
          · intro r _ hr
            have hjk' : r = j ∨ r = k := by
              by_contra h
              push Not at h
              exact hr (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ r⟩⟩)
            rcases hjk' with rfl | rfl <;> simp
        rw [h1, Finset.sum_const]
        have hk_in : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
        rw [Finset.card_erase_of_mem hk_in, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
        have : t + 1 - 1 - 1 = t - 1 := by omega
        rw [this]; simp only [nsmul_eq_mul, mul_one]; omega
      rw [hA, hB]; ring
  -- `|C| = N^(t + 2)`.
  have hcardC : Nat.card ↥C = N ^ (t + 2) := by
    have e : (ZMod N × (Fin (t + 1) → ZMod N)) ≃ ↥C :=
      Equiv.ofBijective (fun p => ⟨genCubeEnc t N p, ⟨p, rfl⟩⟩)
        ⟨fun p q h => genCubeEnc_injective t N (congrArg Subtype.val h),
         fun ⟨_, p, rfl⟩ => ⟨p, rfl⟩⟩
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ']
  -- Weight scaling automorphism `scaleW : CodeSpace N _ ≃+ CodeSpace N _`.
  have hunit_t1 : IsUnit (((t : ℤ) - 1 : ℤ) : ZMod N) := by
    have hEq : (((t : ℤ) - 1 : ℤ) : ZMod N) = ((t - 1 : ℕ) : ZMod N) := by
      have : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      rw [← this, Int.cast_natCast]
    rw [hEq]
    exact (ZMod.isUnit_iff_coprime (t - 1) N).mpr hcop
  have hunit_w : ∀ i : Fin (2 * (t + 1) + 2), IsUnit ((cubeWeight t i : ℤ) : ZMod N) := by
    intro i
    unfold cubeWeight
    split_ifs
    · exact hunit_t1
    · simp
    · simp
    · simpa using hunit_t1.neg
  let uW : Fin (2 * (t + 1) + 2) → (ZMod N)ˣ := fun i => (hunit_w i).unit
  let scaleW : CodeSpace N (fun _ : Fin (2 * (t + 1) + 2) => 1) ≃+
      CodeSpace N (fun _ : Fin (2 * (t + 1) + 2) => 1) :=
    { toFun := fun c i k => (uW i : ZMod N) * c i k
      invFun := fun c i k => ((uW i)⁻¹ : ZMod N) * c i k
      left_inv := fun c => by funext i k; simp [← mul_assoc]
      right_inv := fun c => by funext i k; simp [← mul_assoc]
      map_add' := fun c1 c2 => by
        funext i k
        change (uW i : ZMod N) * (c1 i k + c2 i k) = (uW i : ZMod N) * c1 i k + (uW i : ZMod N) * c2 i k
        ring }
  -- `scaleW(C) ≤ dualCode C`.
  have hle_dual : C.map scaleW.toAddMonoidHom ≤ dualCode C := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ _ ⟨q, rfl⟩
    change codeDot (genCubeEnc t N q) (scaleW (genCubeEnc t N p)) = 0
    unfold codeDot
    have hsimp : ∑ i : Fin (2 * (t + 1) + 2), ∑ j : Fin 1,
        genCubeEnc t N q i j * scaleW (genCubeEnc t N p) i j =
        ∑ i : Fin (2 * (t + 1) + 2), (cubeWeight t i : ZMod N) *
          (q.1 + ∑ j : Fin (t + 1), (cubePt t i j : ZMod N) * q.2 j) *
          (p.1 + ∑ k : Fin (t + 1), (cubePt t i k : ZMod N) * p.2 k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.sum_univ_one, scaleW, AddEquiv.coe_mk, Equiv.coe_fn_mk, genCubeEnc,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hu : (uW i : ZMod N) = (cubeWeight t i : ZMod N) := IsUnit.unit_spec (hunit_w i)
      rw [hu]; ring
    rw [hsimp]
    have hexp : ∀ i : Fin (2 * (t + 1) + 2),
        (cubeWeight t i : ZMod N) *
          (q.1 + ∑ j : Fin (t + 1), (cubePt t i j : ZMod N) * q.2 j) *
          (p.1 + ∑ k : Fin (t + 1), (cubePt t i k : ZMod N) * p.2 k) =
        (cubeWeight t i : ZMod N) * (q.1 * p.1) +
        (∑ j : Fin (t + 1), ((cubeWeight t i : ZMod N) * (cubePt t i j : ZMod N)) * (q.2 j * p.1)) +
        (∑ k : Fin (t + 1), ((cubeWeight t i : ZMod N) * (cubePt t i k : ZMod N)) * (q.1 * p.2 k)) +
        (∑ j : Fin (t + 1), ∑ k : Fin (t + 1),
          ((cubeWeight t i : ZMod N) * (cubePt t i j : ZMod N) * (cubePt t i k : ZMod N)) * (q.2 j * p.2 k)) := by
      intro i
      simp_rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      have h1 : ∑ j : Fin (t + 1), (cubeWeight t i : ZMod N) * ((cubePt t i j : ZMod N) * q.2 j) * p.1 =
          ∑ j : Fin (t + 1), ((cubeWeight t i : ZMod N) * (cubePt t i j : ZMod N)) * (q.2 j * p.1) :=
        Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ k : Fin (t + 1), (cubeWeight t i : ZMod N) * q.1 * ((cubePt t i k : ZMod N) * p.2 k) =
          ∑ k : Fin (t + 1), ((cubeWeight t i : ZMod N) * (cubePt t i k : ZMod N)) * (q.1 * p.2 k) :=
        Finset.sum_congr rfl fun k _ => by ring
      have h3 : ∑ k : Fin (t + 1), ∑ j : Fin (t + 1),
          (cubeWeight t i : ZMod N) * ((cubePt t i j : ZMod N) * q.2 j) * ((cubePt t i k : ZMod N) * p.2 k) =
          ∑ j : Fin (t + 1), ∑ k : Fin (t + 1),
          ((cubeWeight t i : ZMod N) * (cubePt t i j : ZMod N) * (cubePt t i k : ZMod N)) * (q.2 j * p.2 k) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2, h3]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have t1 : ∑ i : Fin (2 * (t + 1) + 2), (cubeWeight t i : ZMod N) * (q.1 * p.1) = 0 := by
      rw [← Finset.sum_mul]
      have h0 : ∑ i : Fin (2 * (t + 1) + 2), (cubeWeight t i : ZMod N) = 0 := by
        rw [← Int.cast_sum, hsum_w, Int.cast_zero]
      rw [h0, zero_mul]
    have t2 : ∑ i : Fin (2 * (t + 1) + 2),
        ∑ j : Fin (t + 1), ((cubeWeight t i : ZMod N) * (cubePt t i j : ZMod N)) * (q.2 j * p.1) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul]
      have h0 : ∑ i : Fin (2 * (t + 1) + 2), ((cubeWeight t i : ZMod N) * (cubePt t i j : ZMod N)) = 0 := by
        have := congrArg (Int.cast (R := ZMod N)) (hsum_wx j)
        simpa [Int.cast_sum, Int.cast_mul] using this
      rw [h0, zero_mul]
    have t3 : ∑ i : Fin (2 * (t + 1) + 2),
        ∑ k : Fin (t + 1), ((cubeWeight t i : ZMod N) * (cubePt t i k : ZMod N)) * (q.1 * p.2 k) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_mul]
      have h0 : ∑ i : Fin (2 * (t + 1) + 2), ((cubeWeight t i : ZMod N) * (cubePt t i k : ZMod N)) = 0 := by
        have := congrArg (Int.cast (R := ZMod N)) (hsum_wx k)
        simpa [Int.cast_sum, Int.cast_mul] using this
      rw [h0, zero_mul]
    have t4 : ∑ i : Fin (2 * (t + 1) + 2),
        ∑ j : Fin (t + 1), ∑ k : Fin (t + 1),
          ((cubeWeight t i : ZMod N) * (cubePt t i j : ZMod N) * (cubePt t i k : ZMod N)) * (q.2 j * p.2 k) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_mul]
      have h0 : ∑ i : Fin (2 * (t + 1) + 2),
          ((cubeWeight t i : ZMod N) * (cubePt t i j : ZMod N) * (cubePt t i k : ZMod N)) = 0 := by
        have := congrArg (Int.cast (R := ZMod N)) (hsum_wxx j k)
        simpa [Int.cast_sum, Int.cast_mul] using this
      rw [h0, zero_mul]
    rw [t1, t2, t3, t4]; simp
  -- Cardinality equality forces `dualCode C = C.map scaleW.toAddMonoidHom`.
  have hdual_eq : dualCode C = C.map scaleW.toAddMonoidHom := by
    have hcard_map : Nat.card ↥(C.map scaleW.toAddMonoidHom) = Nat.card ↥C := by
      have e : ↥C ≃ ↥(C.map scaleW.toAddMonoidHom) :=
        { toFun := fun c => ⟨scaleW c.1, ⟨c.1, c.2, rfl⟩⟩
          invFun := fun w => ⟨scaleW.symm w.1, by rcases w.2 with ⟨c, hc, hce⟩; rw [← hce]; simpa using hc⟩
          left_inv := fun c => Subtype.ext (scaleW.symm_apply_apply c.1)
          right_inv := fun w => Subtype.ext (scaleW.apply_symm_apply w.1) }
      exact (Nat.card_congr e).symm
    have hcard_dual : Nat.card ↥(dualCode C) = N ^ (t + 2) := by
      have eL : ↥(cssLagrangian C) ≃ ↥C × ↥(dualCode C) :=
        { toFun := fun v => ⟨⟨fun i => (v.1 i).1, v.2.1⟩, ⟨fun i => (v.1 i).2, v.2.2⟩⟩
          invFun := fun p => ⟨fun i => (p.1.1 i, p.2.1 i), ⟨p.1.2, p.2.2⟩⟩
          left_inv := fun v => by apply Subtype.ext; funext i; exact Prod.eta (v.1 i)
          right_inv := fun p => by apply Prod.ext <;> (apply Subtype.ext; funext i; rfl) }
      have h1 : Nat.card ↥C * Nat.card ↥(dualCode C) = N ^ (2 * (t + 1) + 2) := by
        have hstL := (cssStabState hN C).card_L
        change Nat.card ↥(cssLagrangian C) = N ^ (∑ _i : Fin (2 * (t + 1) + 2), 1) at hstL
        rw [Nat.card_congr eL, Nat.card_prod] at hstL
        simpa [Finset.sum_const] using hstL
      rw [hcardC] at h1
      have hpow : N ^ (2 * (t + 1) + 2) = N ^ (t + 2) * N ^ (t + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow] at h1
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) h1
    have hcard_eq : Nat.card ↥(C.map scaleW.toAddMonoidHom) = Nat.card ↥(dualCode C) := by
      rw [hcard_map, hcardC, hcard_dual]
    have hsurj : Function.Surjective (Set.inclusion hle_dual) :=
      (bijective_of_injective_of_card_eq (Set.inclusion_injective hle_dual) hcard_eq).2
    apply le_antisymm _ hle_dual
    intro x hx
    rcases hsurj ⟨x, hx⟩ with ⟨⟨y, hy⟩, hEq⟩
    have hyx : y = x := congrArg Subtype.val hEq
    exact hyx ▸ hy
  -- Coordinatewise unit scaling preserves `codeRank`.
  have hrank_dual : ∀ X, codeRank (dualCode C) X = codeRank C X := by
    intro X
    rw [hdual_eq]
    have eProj : ↥(C.map (projCode X)) ≃ ↥((C.map scaleW.toAddMonoidHom).map (projCode X)) :=
      { toFun := fun v => ⟨scaleW v.1, by
          rcases v.2 with ⟨c, hc, hcv⟩
          refine ⟨scaleW c, ⟨c, hc, rfl⟩, ?_⟩
          funext i k
          rw [← hcv]
          by_cases hi : i ∈ X
          · simp [projCode, projCoords, scaleW, hi]
          · simp [projCode, projCoords, scaleW, hi]⟩
        invFun := fun w => ⟨scaleW.symm w.1, by
          rcases w.2 with ⟨_, ⟨c, hc, rfl⟩, hwc⟩
          refine ⟨c, hc, ?_⟩
          funext i k
          rw [← hwc]
          by_cases hi : i ∈ X
          · simp [projCode, projCoords, scaleW, hi, ← mul_assoc]
          · simp [projCode, projCoords, scaleW, hi]⟩
        left_inv := fun v => Subtype.ext (scaleW.symm_apply_apply v.1)
        right_inv := fun w => Subtype.ext (scaleW.apply_symm_apply w.1) }
    unfold codeRank; rw [Nat.card_congr eProj]
  -- Exact relation `r_{C^⊥}(X) = |X| log N + r_C(Xᶜ) - r_C(univ)` -> `S(X) = 2 r_C(X) - |X| log N`.
  have hcode_dual_rank : ∀ X : Finset (Fin (2 * (t + 1) + 2)),
      codeRank (dualCode C) X = (X.card : ℝ) * Real.log N + codeRank C (Finset.univ \ X) - codeRank C Finset.univ := by
    intro X
    -- `st.entropy X = connFun (codeRank C) X = r_C(X) + r_C(Xᶜ) - r_C(univ)`, while
    -- directly from `cssLagrangian C = C × dualCode C`, `st.entropy X = r_C(X) + r_{C^⊥}(X) - |X| log N`!
    have h1 := (lemma1_5_css_entropy hN C X).1
    have eProjL : ↥((cssLagrangian C).map (projCoords X)) ≃
        ↥(C.map (projCode X)) × ↥((dualCode C).map (projCode X)) :=
      { toFun := fun v =>
          ⟨⟨fun i => (v.1 i).1, by
              rcases v.2 with ⟨w, hw, hwe⟩
              refine ⟨fun i => (w i).1, hw.1, ?_⟩
              funext i; rw [← hwe]; change (if i ∈ X then (w i).1 else 0) = (if i ∈ X then w i else 0).1
              split_ifs <;> rfl⟩,
           ⟨fun i => (v.1 i).2, by
              rcases v.2 with ⟨w, hw, hwe⟩
              refine ⟨fun i => (w i).2, hw.2, ?_⟩
              funext i; rw [← hwe]; change (if i ∈ X then (w i).2 else 0) = (if i ∈ X then w i else 0).2
              split_ifs <;> rfl⟩⟩
        invFun := fun p =>
          ⟨fun i => (p.1.1 i, p.2.1 i), by
            rcases p.1.2 with ⟨x, hx, hxe⟩; rcases p.2.2 with ⟨z, hz, hze⟩
            refine ⟨fun i => (x i, z i), ⟨hx, hz⟩, ?_⟩
            funext i; apply Prod.ext
            · change (if i ∈ X then (x i, z i) else 0).1 = p.1.1 i; rw [← hxe]; change _ = if i ∈ X then x i else 0; split_ifs <;> rfl
            · change (if i ∈ X then (x i, z i) else 0).2 = p.2.1 i; rw [← hze]; change _ = if i ∈ X then z i else 0; split_ifs <;> rfl⟩
        left_inv := fun v => by apply Subtype.ext; funext i; exact Prod.eta (v.1 i)
        right_inv := fun p => by apply Prod.ext <;> (apply Subtype.ext; funext i; rfl) }
    have h2 : st.entropy X = codeRank C X + codeRank (dualCode C) X - (X.card : ℝ) * Real.log N := by
      unfold ZdStabState.entropy
      change Real.log ↑(Nat.card ↥((cssLagrangian C).map (projCoords X))) -
          (∑ _i ∈ X, ((1 : ℕ) : ℝ)) * Real.log N = _
      rw [Nat.card_congr eProjL, Nat.card_prod, Nat.cast_mul,
          Real.log_mul (ne_of_gt (nat_card_subgroup_cast_pos _)) (ne_of_gt (nat_card_subgroup_cast_pos _))]
      simp [codeRank]
    change st.entropy X = connFun (codeRank C) X at h1
    unfold connFun at h1
    linarith
  have hent_eq : ∀ X, st.entropy X = 2 * codeRank C X - (X.card : ℝ) * Real.log N := by
    intro X
    have h1 := (lemma1_5_css_entropy hN C X).1
    change st.entropy X = connFun (codeRank C) X at h1
    unfold connFun at h1
    have h2 := hcode_dual_rank X
    rw [hrank_dual X] at h2
    linarith
  have hsing : ∀ i : Fin (2 * (t + 1) + 2), codeRank C {i} = Real.log N := by
    intro i
    have e : ↥(C.map (projCode {i})) ≃ ZMod N :=
      { toFun := fun v => v.1 i 0
        invFun := fun a => ⟨projCode {i} (genCubeEnc t N (a, 0)), ⟨genCubeEnc t N (a, 0), ⟨(a, 0), rfl⟩, rfl⟩⟩
        left_inv := fun v => by
          apply Subtype.ext; rcases v.2 with ⟨_, ⟨p, rfl⟩, hp⟩
          funext r k; fin_cases k
          by_cases hri : r = i
          · subst hri
            have hvi := congrFun (congrFun hp r) 0
            simp only [projCode, projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
              Finset.mem_singleton, ↓reduceIte, genCubeEnc] at hvi ⊢
            simp [← hvi]
          · have hvr := congrFun (congrFun hp r) 0
            simp only [projCode, projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
              Finset.mem_singleton, hri, ↓reduceIte] at hvr ⊢
            exact hvr
        right_inv := fun a => by simp [projCode, projCoords, genCubeEnc] }
    unfold codeRank; rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  have hlift_eq : ∀ X, liftS st.pureEntropy X = 2 * codeRank C X := by
    intro X
    unfold liftS ZdStabState.pureEntropy
    have hsum : ∑ i ∈ X, st.entropy {i} = (X.card : ℝ) * Real.log N := by
      have h1 : ∀ i ∈ X, st.entropy {i} = Real.log N := fun i _ => by
        rw [hent_eq {i}, hsing i]; simp; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    dsimp only
    rw [hent_eq X, hsum]; ring
  refine ⟨hcardC, hrank_dual, hent_eq, hlift_eq, ?_⟩
  -- Contraction at `O = cubeIdxO t` yields the `J - I` subgroup arrangement `U`.
  intro U hUO hUA hUB hUC Y
  -- `pr_{insert O Y} C` is the image of `(c0, x) ↦ (c0, (c0 + ⟨pt i, x⟩)_{i ∈ Y})`, which has
  -- cardinality `N * |{ (⟨pt i, x⟩)_{i ∈ Y} }| = N * |subsum U Y|`!
  let ptVec : Fin (2 * (t + 1) + 2) → (Fin (t + 1) → ZMod N) := fun i j => (cubePt t i j : ZMod N)
  have hU_mem : ∀ (i : Fin (2 * (t + 1) + 2)) (x : Fin (t + 1) → ZMod N),
      x ∈ U i ↔ ∃ c : ZMod N, x = fun j => c * ptVec i j := by
    intro i
    by_cases h0 : i = cubeIdxO t
    · subst h0; rw [hUO]; intro x; simp only [AddSubgroup.mem_bot, ptVec, cubePt_O, Int.cast_zero, mul_zero]
      exact ⟨fun h => ⟨0, h⟩, fun ⟨_, hc⟩ => hc⟩
    · have hi0 : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
      by_cases hA : i.1 ≤ t + 1
      · have hi : i = cubeIdxA t ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp [cubeIdxA]; omega)
        rw [hi, hUA]; intro x; unfold jiA
        change (∀ k, k ≠ ⟨i.1 - 1, by omega⟩ → x k = 0) ↔ ∃ c : ZMod N, x = fun j => c * ptVec (cubeIdxA t ⟨i.1 - 1, by omega⟩) j
        constructor
        · intro hx; refine ⟨x ⟨i.1 - 1, by omega⟩, funext fun j => ?_⟩
          simp only [ptVec, cubePt_A]
          by_cases hj : (⟨i.1 - 1, by omega⟩ : Fin (t + 1)) = j
          · subst hj; simp
          · simp [hj, hx j (Ne.symm hj)]
        · rintro ⟨c, rfl⟩ k hk
          simp [ptVec, cubePt_A, hk.symm]
      · by_cases hB : i.1 ≤ 2 * (t + 1)
        · have hi : i = cubeIdxB t ⟨i.1 - (t + 2), by omega⟩ := Fin.ext (by dsimp [cubeIdxB]; omega)
          rw [hi, hUB]; intro x; unfold jiB
          change (∃ c : ZMod N, x ⟨i.1 - (t + 2), by omega⟩ = 0 ∧ ∀ k, k ≠ ⟨i.1 - (t + 2), by omega⟩ → x k = c) ↔
            ∃ c : ZMod N, x = fun j => c * ptVec (cubeIdxB t ⟨i.1 - (t + 2), by omega⟩) j
          constructor
          · rintro ⟨c, h0', hk⟩; refine ⟨c, funext fun j => ?_⟩
            simp only [ptVec, cubePt_B]
            by_cases hj : (⟨i.1 - (t + 2), by omega⟩ : Fin (t + 1)) = j
            · subst hj; simp [h0']
            · simp [hj, hk j (Ne.symm hj)]
          · rintro ⟨c, rfl⟩; refine ⟨c, by simp [ptVec, cubePt_B], fun k hk => by simp [ptVec, cubePt_B, hk.symm]⟩
        · have hi : i = cubeIdxC t := Fin.ext (by dsimp [cubeIdxC]; omega)
          rw [hi, hUC]; intro x; unfold jiC
          change (∃ c : ZMod N, ∀ j, x j = c) ↔ ∃ c : ZMod N, x = fun j => c * ptVec (cubeIdxC t) j
          constructor
          · rintro ⟨c, hc⟩; refine ⟨c, funext fun j => by simp [ptVec, cubePt_C, hc j]⟩
          · rintro ⟨c, rfl⟩; exact ⟨c, fun j => by simp [ptVec, cubePt_C]⟩
  -- Character duality: `|{ (⟨ptVec i, x⟩)_{i ∈ Y} }| = |subsum U Y|`!
  let evY : (Fin (t + 1) → ZMod N) →+ (Fin (2 * (t + 1) + 2) → ZMod N) :=
    { toFun := fun x i => if i ∈ Y then ∑ j : Fin (t + 1), ptVec i j * x j else 0
      map_zero' := by funext i; split_ifs <;> simp
      map_add' := fun x y => by
        funext i
        rw [Pi.add_apply]
        by_cases hi : i ∈ Y
        · simp only [hi, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        · simp only [hi, ↓reduceIte, add_zero] }
  -- Bijection `pr_{insert O Y} C ≃ ZMod N × evY.range` via `(c0, x) ↦ (c0, evY x)`.
  have hcard_OY : Nat.card ↥(C.map (projCode (insert (cubeIdxO t) Y))) = N * Nat.card ↥evY.range := by
    let φ : (ZMod N × (Fin (t + 1) → ZMod N)) →+ CodeSpace N (fun _ : Fin (2 * (t + 1) + 2) => 1) :=
      (projCode (insert (cubeIdxO t) Y)).comp (genCubeEnc t N)
    have hrg : φ.range = C.map (projCode (insert (cubeIdxO t) Y)) := by
      ext v; simp only [φ, C, genCubeCode, AddMonoidHom.mem_range, AddSubgroup.mem_map, AddMonoidHom.comp_apply]
      exact ⟨fun ⟨p, hp⟩ => ⟨genCubeEnc t N p, ⟨p, rfl⟩, hp⟩, fun ⟨_, ⟨p, rfl⟩, hp⟩ => ⟨p, hp⟩⟩
    have hφ_mem : ∀ (p : ZMod N × (Fin (t + 1) → ZMod N)) (s : Fin (2 * (t + 1) + 2)),
        s ∈ insert (cubeIdxO t) Y → φ p s 0 = genCubeEnc t N p s 0 := fun p s hs => by
      change (if s ∈ insert (cubeIdxO t) Y then genCubeEnc t N p s else 0) 0 = genCubeEnc t N p s 0
      simp only [hs, ↓reduceIte]
    have hφ_notMem : ∀ (p : ZMod N × (Fin (t + 1) → ZMod N)) (s : Fin (2 * (t + 1) + 2)),
        s ∉ insert (cubeIdxO t) Y → φ p s 0 = 0 := fun p s hs => by
      change (if s ∈ insert (cubeIdxO t) Y then genCubeEnc t N p s else 0) 0 = 0
      simp only [hs, ↓reduceIte, Pi.zero_apply]
    let f : ↥φ.range → ZMod N × ↥evY.range := fun v =>
      let c0 := v.1 (cubeIdxO t) 0
      (c0, ⟨fun i => if i ∈ Y then v.1 i 0 - c0 else 0, by
        rcases v.2 with ⟨p, hp⟩
        refine ⟨p.2, ?_⟩
        funext i
        by_cases hi : i ∈ Y
        · have hO : c0 = p.1 := by
            have h1 := congrFun (congrFun hp (cubeIdxO t)) 0
            rw [hφ_mem p (cubeIdxO t) (Finset.mem_insert_self _ _), genCubeEnc_eval_O] at h1
            exact h1.symm
          have hI := congrFun (congrFun hp i) 0
          rw [hφ_mem p i (Finset.mem_insert_of_mem hi)] at hI
          change (if i ∈ Y then ∑ j : Fin (t + 1), ptVec i j * p.2 j else 0) =
            if i ∈ Y then v.1 i 0 - c0 else 0
          simp only [hi, ↓reduceIte, ← hI, hO, genCubeEnc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ptVec]
          ring
        · change (if i ∈ Y then _ else 0) = if i ∈ Y then _ else 0
          simp only [hi, ↓reduceIte]⟩)
    have hf : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro ⟨v1, p1, rfl⟩ ⟨v2, p2, rfl⟩ h
        have hO := congrArg Prod.fst h
        have hY := congrArg (fun q : ZMod N × ↥evY.range => q.2.1) h
        apply Subtype.ext
        funext i k; fin_cases k
        change φ p1 i 0 = φ p2 i 0
        by_cases hi : i ∈ insert (cubeIdxO t) Y
        · rcases Finset.mem_insert.mp hi with rfl | hiY
          · exact hO
          · have hI := congrFun hY i
            simp only [f, hiY, ↓reduceIte] at hI
            change φ p1 i 0 - φ p1 (cubeIdxO t) 0 = φ p2 i 0 - φ p2 (cubeIdxO t) 0 at hI
            have hO' : φ p1 (cubeIdxO t) 0 = φ p2 (cubeIdxO t) 0 := hO
            rw [hO'] at hI
            exact sub_left_inj.mp hI
        · rw [hφ_notMem p1 i hi, hφ_notMem p2 i hi]
      · rintro ⟨c0, ⟨w, x, rfl⟩⟩
        refine ⟨⟨φ (c0, x), ⟨(c0, x), rfl⟩⟩, ?_⟩
        have hO : φ (c0, x) (cubeIdxO t) 0 = c0 := by
          rw [hφ_mem (c0, x) (cubeIdxO t) (Finset.mem_insert_self _ _), genCubeEnc_eval_O]
        apply Prod.ext hO
        apply Subtype.ext
        funext i
        change (if i ∈ Y then φ (c0, x) i 0 - φ (c0, x) (cubeIdxO t) 0 else 0) = evY x i
        rw [hO]
        by_cases hi : i ∈ Y
        · rw [hφ_mem (c0, x) i (Finset.mem_insert_of_mem hi)]
          simp only [hi, ↓reduceIte, evY, AddMonoidHom.coe_mk, ZeroHom.coe_mk, genCubeEnc, ptVec]
          ring
        · simp only [hi, ↓reduceIte, evY, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have e : ↥φ.range ≃ ZMod N × ↥evY.range := Equiv.ofBijective f hf
    rw [← hrg, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
  -- Now show `Nat.card ↥evY.range = Nat.card ↥(subsum U Y)` via dot-product duality!
  have hcard_evY : Nat.card ↥evY.range = Nat.card ↥(subsum U Y) := by
    let dotMap : (Fin (t + 1) → ZMod N) →+ ((Fin (t + 1) → ZMod N) →+ ZMod N) :=
      { toFun := fun x =>
          { toFun := fun y => ∑ j : Fin (t + 1), y j * x j
            map_zero' := by simp
            map_add' := fun y1 y2 => by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
        map_zero' := AddMonoidHom.ext fun _ => by simp
        map_add' := fun x1 x2 => AddMonoidHom.ext fun y => by
          change ∑ j, y j * (x1 j + x2 j) = (∑ j, y j * x1 j) + ∑ j, y j * x2 j
          simp_rw [mul_add, Finset.sum_add_distrib] }
    have hdot_inj : Function.Injective dotMap := by
      intro x1 x2 h; funext j
      let ej : Fin (t + 1) → ZMod N := Pi.single j 1
      have hj := congrArg (fun f : (Fin (t + 1) → ZMod N) →+ ZMod N => f ej) h
      change (∑ k, ej k * x1 k) = ∑ k, ej k * x2 k at hj
      rw [Finset.sum_eq_single j, Finset.sum_eq_single j] at hj
      · simpa [ej] using hj
      · intro k _ hkj; simp [ej, Pi.single_eq_of_ne hkj]
      · intro h'; exact absurd (Finset.mem_univ j) h'
      · intro k _ hkj; simp [ej, Pi.single_eq_of_ne hkj]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    have hExpN : ∀ v : Fin (t + 1) → ZMod N, N • v = 0 := fun v => by
      funext j; change N • v j = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    let _ : Finite ((Fin (t + 1) → ZMod N) →+ ZMod N) :=
      Finite.of_injective (fun f : (Fin (t + 1) → ZMod N) →+ ZMod N => (f : (Fin (t + 1) → ZMod N) → ZMod N))
        DFunLike.coe_injective
    have hdot_bij : Function.Bijective dotMap :=
      bijective_of_injective_of_card_eq hdot_inj (nat_card_hom_zmod hExpN).symm
    let res : (Fin (t + 1) → ZMod N) →+ (↥(subsum U Y) →+ ZMod N) :=
      { toFun := fun x => (dotMap x).comp (subsum U Y).subtype
        map_zero' := AddMonoidHom.ext fun _ => by simp
        map_add' := fun x1 x2 => AddMonoidHom.ext fun y => by
          change dotMap (x1 + x2) y.1 = dotMap x1 y.1 + dotMap x2 y.1; rw [map_add]; rfl }
    have hres_surj : Function.Surjective res := by
      intro χ
      rcases char_extend_zmod hExpN (subsum U Y) χ with ⟨ψ, hψ⟩
      rcases hdot_bij.2 ψ with ⟨x, hx⟩
      exact ⟨x, AddMonoidHom.ext fun y => by
        change dotMap x y.1 = χ y; rw [hx]; exact congrArg (fun f => f y) hψ⟩
    have hker_eq : evY.ker = res.ker := by
      ext x
      simp only [AddMonoidHom.mem_ker]
      constructor
      · intro hx
        ext ⟨y, hy⟩
        have hle : subsum U Y ≤ (dotMap x).ker := by
          refine Finset.sup_le fun i hi => ?_
          intro v hv
          rcases (hU_mem i v).mp hv with ⟨c, rfl⟩
          change ∑ j : Fin (t + 1), (c * ptVec i j) * x j = 0
          have h1 : ∑ j : Fin (t + 1), (c * ptVec i j) * x j = c * ∑ j : Fin (t + 1), ptVec i j * x j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1]
          have hxi := congrFun hx i
          simp only [evY, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hi, ↓reduceIte, Pi.zero_apply] at hxi
          rw [hxi, mul_zero]
        exact hle hy
      · intro hx
        funext i
        change (if i ∈ Y then ∑ j : Fin (t + 1), ptVec i j * x j else 0) = 0
        by_cases hi : i ∈ Y
        · simp only [hi, ↓reduceIte]
          have hpt : ptVec i ∈ subsum U Y :=
            (Finset.le_sup hi : U i ≤ subsum U Y) ((hU_mem i (ptVec i)).mpr ⟨1, funext fun j => by simp⟩)
          exact congrArg (fun f : ↥(subsum U Y) →+ ZMod N => f ⟨ptVec i, hpt⟩) hx
        · simp [hi]
    have h1 := nat_card_eq_range_mul_ker evY
    have h2 := nat_card_eq_range_mul_ker res
    have hrg_res : Nat.card ↥res.range = Nat.card ↥(subsum U Y) := by
      have e : ↥res.range ≃ (↥(subsum U Y) →+ ZMod N) :=
        { toFun := Subtype.val, invFun := fun χ => ⟨χ, hres_surj χ⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr e, nat_card_hom_zmod (fun u => Subtype.ext (hExpN u.1))]
    rw [hker_eq] at h1
    rw [hrg_res] at h2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.symm.trans h2)
  unfold codeRank subgroupRank
  rw [hcard_OY, hcard_evY, Nat.cast_mul,
      Real.log_mul (by positivity) (ne_of_gt (nat_card_subgroup_cast_pos _))]
  ring

open scoped Classical in
/-- Closed-form nullity `|X| - rank_{ZMod ℓ}(X)` of the generalized cube code `genCubeCode p ℓ`
for primes `p, ℓ` with `Nat.Coprime (p - 1) ℓ`. -/
private noncomputable def cubeNullity (p ℓ : ℕ) (X : Finset (Fin (2 * (p + 1) + 2))) : ℕ :=
  let D : Finset (Fin (p + 1)) := Finset.univ.filter fun j => cubeIdxA p j ∈ X ∧ cubeIdxB p j ∈ X
  let D' : Finset (Fin (p + 1)) := Finset.univ.filter fun j => cubeIdxA p j ∉ X ∧ cubeIdxB p j ∈ X
  let Z : Finset (Fin (p + 1)) := Finset.univ.filter fun j => cubeIdxA p j ∉ X ∧ cubeIdxB p j ∉ X
  let a := D'.card
  if Z.Nonempty then
    (D.card + (if cubeIdxC p ∈ X then 1 else 0)) -
      (if D.Nonempty then (if cubeIdxC p ∈ X then (if cubeIdxO p ∈ X then 1 else 2) else 1)
       else (if cubeIdxC p ∈ X then 1 else 0))
  else
    if cubeIdxC p ∈ X ∧ cubeIdxO p ∈ X then
      D.card + 1
    else if cubeIdxC p ∈ X ∧ cubeIdxO p ∉ X then
      if D.Nonempty then D.card
      else if ℓ ∣ (p + 1 - 1 - a) ∧ a ≤ p then 1
      else if ℓ ∣ (a - p) ∧ p ≤ a then 1
      else 0
    else if cubeIdxC p ∉ X ∧ cubeIdxO p ∈ X then
      if D.Nonempty then D.card
      else if ℓ ∣ (a - 1) ∧ 1 ≤ a then 1
      else if a = 0 then 0
      else 0
    else
      if D.Nonempty then D.card - 1
      else 0

/-- Exact rank formula `codeRank (genCubeCode p ℓ) X = (|X| - cubeNullity p ℓ X) * log ℓ`
for primes `p, ℓ` with `Nat.Coprime (p - 1) ℓ` (`appD_cubes.tex` L89-107). -/
private theorem cube_prime_rank_formula {p ℓ : ℕ} (hp : p.Prime) [hℓ_fact : Fact ℓ.Prime]
    (hcop_ℓ : Nat.Coprime (p - 1) ℓ) (X : Finset (Fin (2 * (p + 1) + 2))) :
    letI : NeZero ℓ := ⟨hℓ_fact.out.ne_zero⟩
    codeRank (genCubeCode p ℓ) X = ((X.card - cubeNullity p ℓ X : ℕ) : ℝ) * Real.log ℓ := by
    classical
    have hℓ := hℓ_fact.out
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    -- Compute `|pr_X (genCubeCode p ℓ)|` directly by counting `|ker(φX)|`? Even cleaner:
    -- `pr_X (genCubeCode p ℓ)` is the image of `φX : (ZMod ℓ × (Fin (p+1) → ZMod ℓ)) →ₗ[ZMod ℓ] (X → ZMod ℓ)`,
    -- so its `ZMod ℓ`-dimension `r` satisfies `|pr_X C| = ℓ^r` AND `|X| - r = finrank (ker φXᵀ)` where
    -- `φXᵀ : (X → ZMod ℓ) →ₗ[ZMod ℓ] (ZMod ℓ × (Fin (p+1) → ZMod ℓ))` is the exact dependency map
    -- `λ ↦ (∑_{i ∈ X} λ_i, fun j => ∑_{i ∈ X} pt_i_j * λ_i)` of `appD_cubes.tex` L90!
    let φX : (ZMod ℓ × (Fin (p + 1) → ZMod ℓ)) →ₗ[ZMod ℓ] (↥X → ZMod ℓ) :=
      { toFun := fun v i => v.1 + ∑ j : Fin (p + 1), (cubePt p i.1 j : ZMod ℓ) * v.2 j
        map_add' := fun v1 v2 => by
          funext i
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        map_smul' := fun c v => by
          funext i
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
          have h1 : c * (v.1 + ∑ j : Fin (p + 1), (cubePt p i.1 j : ZMod ℓ) * v.2 j) =
              c * v.1 + ∑ j : Fin (p + 1), c * ((cubePt p i.1 j : ZMod ℓ) * v.2 j) := by
            rw [mul_add, Finset.mul_sum]
          rw [h1]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring }
    let depMap : (↥X → ZMod ℓ) →ₗ[ZMod ℓ] (ZMod ℓ × (Fin (p + 1) → ZMod ℓ)) :=
      { toFun := fun lam =>
          (∑ i : ↥X, lam i, fun j => ∑ i : ↥X, (cubePt p i.1 j : ZMod ℓ) * lam i)
        map_add' := fun l1 l2 => by
          apply Prod.ext
          · simp [Finset.sum_add_distrib]
          · funext j; simp only [Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c l => by
          apply Prod.ext
          · simp [Finset.mul_sum]
          · funext j; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Prod.smul_snd]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
    -- Dot product duality shows `finrank (LinearMap.range φX) + finrank (LinearMap.ker depMap) = X.card`!
    have hrank_add_null : Module.finrank (ZMod ℓ) (LinearMap.range φX) +
        Module.finrank (ZMod ℓ) (LinearMap.ker depMap) = X.card := by
      -- `LinearMap.ker depMap` is the orthogonal complement of `LinearMap.range φX` under standard dot on `↥X → ZMod ℓ`!
      let dotX : (↥X → ZMod ℓ) →ₗ[ZMod ℓ] Module.Dual (ZMod ℓ) (↥X → ZMod ℓ) :=
        { toFun := fun lam =>
            { toFun := fun w => ∑ i : ↥X, w i * lam i
              map_add' := fun w1 w2 => by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
              map_smul' := fun c w => by
                simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring }
          map_add' := fun l1 l2 => LinearMap.ext fun w => by
            simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, mul_add,
              Finset.sum_add_distrib]
          map_smul' := fun c l => LinearMap.ext fun w => by
            simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
              Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      have hdot_inj : Function.Injective dotX := by
        intro l1 l2 h; funext i
        let ei : ↥X → ZMod ℓ := Pi.single i 1
        have hi := congrArg (fun f : Module.Dual (ZMod ℓ) (↥X → ZMod ℓ) => f ei) h
        change (∑ k : ↥X, ei k * l1 k) = ∑ k : ↥X, ei k * l2 k at hi
        rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hi
        · simpa [ei] using hi
        · intro k _ hki; simp [ei, Pi.single_eq_of_ne hki]
        · intro h'; exact absurd (Finset.mem_univ i) h'
        · intro k _ hki; simp [ei, Pi.single_eq_of_ne hki]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      let res : (↥X → ZMod ℓ) →ₗ[ZMod ℓ] Module.Dual (ZMod ℓ) (LinearMap.range φX) :=
        { toFun := fun lam => (dotX lam).comp (LinearMap.range φX).subtype
          map_add' := fun l1 l2 => LinearMap.ext fun w => by
            change dotX (l1 + l2) w.1 = dotX l1 w.1 + dotX l2 w.1; rw [map_add]; rfl
          map_smul' := fun c l => LinearMap.ext fun w => by
            change dotX (c • l) w.1 = c • dotX l w.1; rw [map_smul]; rfl }
      have hker_res : LinearMap.ker res = LinearMap.ker depMap := by
        ext lam
        simp only [LinearMap.mem_ker]
        constructor
        · intro h
          apply Prod.ext
          · have h1 := congrArg (fun f : Module.Dual (ZMod ℓ) (LinearMap.range φX) =>
              f ⟨φX (1, 0), ⟨(1, 0), rfl⟩⟩) h
            simpa [res, dotX, φX, depMap] using h1
          · funext j
            let ej : Fin (p + 1) → ZMod ℓ := Pi.single j 1
            have hj := congrArg (fun f : Module.Dual (ZMod ℓ) (LinearMap.range φX) =>
              f ⟨φX (0, ej), ⟨(0, ej), rfl⟩⟩) h
            change (∑ i : ↥X, (0 + ∑ k : Fin (p + 1), (cubePt p i.1 k : ZMod ℓ) * ej k) * lam i) = 0 at hj
            have hsim : ∀ i : ↥X, (0 + ∑ k : Fin (p + 1), (cubePt p i.1 k : ZMod ℓ) * ej k) =
                (cubePt p i.1 j : ZMod ℓ) := fun i => by
              rw [zero_add, Finset.sum_eq_single j]
              · simp [ej]
              · intro k _ hkj; simp [ej, Pi.single_eq_of_ne hkj]
              · intro h'; exact absurd (Finset.mem_univ j) h'
            simp_rw [hsim] at hj; exact hj
        · intro h
          ext ⟨_, v, rfl⟩
          change ∑ i : ↥X, (v.1 + ∑ j : Fin (p + 1), (cubePt p i.1 j : ZMod ℓ) * v.2 j) * lam i = 0
          have h1 : ∑ i : ↥X, (v.1 + ∑ j : Fin (p + 1), (cubePt p i.1 j : ZMod ℓ) * v.2 j) * lam i =
              v.1 * (∑ i : ↥X, lam i) + ∑ j : Fin (p + 1), v.2 j * (∑ i : ↥X, (cubePt p i.1 j : ZMod ℓ) * lam i) := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          rw [h1]
          have h01 : ∑ i : ↥X, lam i = 0 := congrArg Prod.fst h
          have h02 : ∀ j, ∑ i : ↥X, (cubePt p i.1 j : ZMod ℓ) * lam i = 0 := fun j =>
            congrFun (congrArg Prod.snd h) j
          rw [h01]; simp_rw [h02]; simp
      have hres_surj : Function.Surjective res := by
        have hdot_surj : Function.Surjective dotX :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
            rw [Subspace.dual_finrank_eq])).mp hdot_inj
        intro f
        rcases (LinearMap.range φX).exists_isCompl with ⟨W, hW⟩
        let proj := (LinearMap.range φX).projectionOnto W hW
        let ψ : Module.Dual (ZMod ℓ) (↥X → ZMod ℓ) := f.comp proj
        rcases hdot_surj ψ with ⟨lam, hlam⟩
        exact ⟨lam, LinearMap.ext fun w => by
          change dotX lam w.1 = f w
          rw [hlam]
          change f (proj w.1) = f w
          rw [Submodule.projectionOnto_apply_left hW w]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker res
      rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, Subspace.dual_finrank_eq, hker_res,
          Module.finrank_pi, Fintype.card_coe] at hrn
      exact hrn
    -- `codeRank (genCubeCode p ℓ) X = finrank (LinearMap.range φX) * Real.log ℓ`.
    have hcard_pr : Nat.card ↥((genCubeCode p ℓ).map (projCode X)) =
        ℓ ^ Module.finrank (ZMod ℓ) (LinearMap.range φX) := by
      have e : ↥((genCubeCode p ℓ).map (projCode X)) ≃ LinearMap.range φX :=
        { toFun := fun v => ⟨fun i => v.1 i.1 0, by
            rcases v.2 with ⟨_, ⟨p0, rfl⟩, hp0⟩
            refine ⟨p0, funext fun i => ?_⟩
            have h1 := congrFun (congrFun hp0 i.1) 0
            simpa [projCode, projCoords, i.2, φX, genCubeEnc] using h1⟩
          invFun := fun w => ⟨fun i _ => if hi : i ∈ X then w.1 ⟨i, hi⟩ else 0, by
            rcases w.2 with ⟨p0, hp0⟩
            refine ⟨genCubeEnc p ℓ p0, ⟨p0, rfl⟩, ?_⟩
            funext i k; fin_cases k
            by_cases hi : i ∈ X
            · have h1 := congrFun hp0 ⟨i, hi⟩
              simpa [projCode, projCoords, hi, φX, genCubeEnc] using h1
            · simp [projCode, projCoords, hi]⟩
          left_inv := fun v => by
            apply Subtype.ext; rcases v.2 with ⟨c, _, hcv⟩
            dsimp only
            rw [← hcv]
            funext i k; fin_cases k
            by_cases hi : i ∈ X <;> simp [projCode, projCoords, hi]
          right_inv := fun w => by apply Subtype.ext; funext i; simp [i.2] }
      let bR := Module.finBasis (ZMod ℓ) (LinearMap.range φX)
      rw [Nat.card_congr e, Nat.card_eq_fintype_card,
          Fintype.card_congr bR.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    -- Now compute `Module.finrank (ZMod ℓ) (LinearMap.ker depMap)` exactly matching `appD_cubes.tex` L90-106!
    -- Define the exact reduced system on `(u_j)_{j ∈ D}`, `κ`, `λ_c` (`C ∈ X`):
    let D : Finset (Fin (p + 1)) := Finset.univ.filter fun j => cubeIdxA p j ∈ X ∧ cubeIdxB p j ∈ X
    let D' : Finset (Fin (p + 1)) := Finset.univ.filter fun j => cubeIdxA p j ∉ X ∧ cubeIdxB p j ∈ X
    let Z : Finset (Fin (p + 1)) := Finset.univ.filter fun j => cubeIdxA p j ∉ X ∧ cubeIdxB p j ∉ X
    let a := D'.card
    have hker_dim : Module.finrank (ZMod ℓ) (LinearMap.ker depMap) = cubeNullity p ℓ X := by
      change Module.finrank (ZMod ℓ) (LinearMap.ker depMap) =
        if Z.Nonempty then
          (D.card + (if cubeIdxC p ∈ X then 1 else 0)) -
            (if D.Nonempty then (if cubeIdxC p ∈ X then (if cubeIdxO p ∈ X then 1 else 2) else 1)
             else (if cubeIdxC p ∈ X then 1 else 0))
        else
          if cubeIdxC p ∈ X ∧ cubeIdxO p ∈ X then D.card + 1
          else if cubeIdxC p ∈ X ∧ cubeIdxO p ∉ X then
            if D.Nonempty then D.card
            else if ℓ ∣ (p + 1 - 1 - a) ∧ a ≤ p then 1
            else if ℓ ∣ (a - p) ∧ p ≤ a then 1
            else 0
          else if cubeIdxC p ∉ X ∧ cubeIdxO p ∈ X then
            if D.Nonempty then D.card
            else if ℓ ∣ (a - 1) ∧ 1 ≤ a then 1
            else if a = 0 then 0
            else 0
          else
            if D.Nonempty then D.card - 1 else 0
      -- For `lam : ↥X → ZMod ℓ`, extend by 0 outside `X`: `lam0 i = if h : i ∈ X then lam ⟨i, h⟩ else 0`.
      let ext0 : (↥X → ZMod ℓ) → (Fin (2 * (p + 1) + 2) → ZMod ℓ) :=
        fun lam i => if h : i ∈ X then lam ⟨i, h⟩ else 0
      -- Express `lam ∈ ker depMap` cleanly in terms of `u_j = lam0 (B_j)`, `β = ∑ u_j`, `κ = -β - lam0 C`.
      have hmem_iff : ∀ lam : ↥X → ZMod ℓ, lam ∈ LinearMap.ker depMap ↔
          let u : Fin (p + 1) → ZMod ℓ := fun j => ext0 lam (cubeIdxB p j)
          let β : ZMod ℓ := ∑ j : Fin (p + 1), u j
          let lc : ZMod ℓ := ext0 lam (cubeIdxC p)
          let κ : ZMod ℓ := -β - lc
          (∀ j : Fin (p + 1), ext0 lam (cubeIdxA p j) = u j + κ) ∧
          (ext0 lam (cubeIdxO p) = ((p : ZMod ℓ) - 1) * β + (p : ZMod ℓ) * lc) := by
        intro lam
        have hsum1 : (∑ i : ↥X, lam i) = ∑ i : Fin (2 * (p + 1) + 2), ext0 lam i := by
          have h1 : (∑ i : ↥X, lam i) = ∑ i : ↥X, ext0 lam i.1 :=
            Finset.sum_congr rfl fun i _ => by simp [ext0, i.2]
          rw [h1, Finset.sum_coe_sort (s := X) (f := ext0 lam)]
          exact Finset.sum_subset (Finset.subset_univ X) fun i _ hi => by simp only [ext0, hi, ↓reduceDIte]
        have hsum2 : ∀ j : Fin (p + 1),
            (∑ i : ↥X, (cubePt p i.1 j : ZMod ℓ) * lam i) =
              ∑ i : Fin (2 * (p + 1) + 2), (cubePt p i j : ZMod ℓ) * ext0 lam i := by
          intro j
          have h1 : (∑ i : ↥X, (cubePt p i.1 j : ZMod ℓ) * lam i) =
              ∑ i : ↥X, (cubePt p i.1 j : ZMod ℓ) * ext0 lam i.1 :=
            Finset.sum_congr rfl fun i _ => by simp [ext0, i.2]
          rw [h1, Finset.sum_coe_sort (s := X) (f := fun i => (cubePt p i j : ZMod ℓ) * ext0 lam i)]
          exact Finset.sum_subset (Finset.subset_univ X) fun i _ hi => by simp only [ext0, hi, ↓reduceDIte, mul_zero]
        have hcoord : ∀ j : Fin (p + 1),
            (∑ i : Fin (2 * (p + 1) + 2), (cubePt p i j : ZMod ℓ) * ext0 lam i) =
              ext0 lam (cubeIdxA p j) + (∑ k : Fin (p + 1), ext0 lam (cubeIdxB p k)) -
                ext0 lam (cubeIdxB p j) + ext0 lam (cubeIdxC p) := by
          intro j
          rw [cube_sum_split]
          simp only [cubePt_O, cubePt_A, cubePt_B, cubePt_C, Int.cast_zero, zero_mul, zero_add,
            Int.cast_one, one_mul]
          have hA : ∑ k : Fin (p + 1), ((if k = j then (1 : ℤ) else 0 : ℤ) : ZMod ℓ) * ext0 lam (cubeIdxA p k) =
              ext0 lam (cubeIdxA p j) := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj]
            · intro h; exact absurd (Finset.mem_univ j) h
          have hB : ∑ k : Fin (p + 1), ((if k = j then (0 : ℤ) else 1 : ℤ) : ZMod ℓ) * ext0 lam (cubeIdxB p k) =
              (∑ k : Fin (p + 1), ext0 lam (cubeIdxB p k)) - ext0 lam (cubeIdxB p j) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [↓reduceIte, Int.cast_zero, zero_mul, zero_add]
            have h1 : ∑ k ∈ Finset.univ.erase j,
                ((if k = j then (0 : ℤ) else 1 : ℤ) : ZMod ℓ) * ext0 lam (cubeIdxB p k) =
                ∑ k ∈ Finset.univ.erase j, ext0 lam (cubeIdxB p k) :=
              Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
            rw [h1, ← Finset.add_sum_erase Finset.univ (fun k => ext0 lam (cubeIdxB p k)) (Finset.mem_univ j)]
            ring
          rw [hA, hB]; ring
        have htot : (∑ i : Fin (2 * (p + 1) + 2), ext0 lam i) =
            ext0 lam (cubeIdxO p) + (∑ j : Fin (p + 1), ext0 lam (cubeIdxA p j)) +
              (∑ j : Fin (p + 1), ext0 lam (cubeIdxB p j)) + ext0 lam (cubeIdxC p) :=
          cube_sum_split p (ext0 lam)
        rw [LinearMap.mem_ker, Prod.ext_iff]
        change ((∑ i : ↥X, lam i) = 0 ∧ (fun j => ∑ i : ↥X, (cubePt p i.1 j : ZMod ℓ) * lam i) = 0) ↔ _
        simp_rw [funext_iff, Pi.zero_apply, hsum1, hsum2, hcoord, htot]
        constructor
        · rintro ⟨hS, hJ⟩
          have hA : ∀ j : Fin (p + 1), ext0 lam (cubeIdxA p j) =
              ext0 lam (cubeIdxB p j) + (-(∑ k, ext0 lam (cubeIdxB p k)) - ext0 lam (cubeIdxC p)) := fun j => by
            have := hJ j; linear_combination this
          refine ⟨hA, ?_⟩
          have hsumA : ∑ j : Fin (p + 1), ext0 lam (cubeIdxA p j) =
              (∑ j, ext0 lam (cubeIdxB p j)) +
                ((p : ZMod ℓ) + 1) * (-(∑ k, ext0 lam (cubeIdxB p k)) - ext0 lam (cubeIdxC p)) := by
            simp_rw [hA, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          rw [hsumA] at hS
          linear_combination hS
        · rintro ⟨hA, hO⟩
          refine ⟨?_, fun j => by rw [hA j]; ring⟩
          have hsumA : ∑ j : Fin (p + 1), ext0 lam (cubeIdxA p j) =
              (∑ j, ext0 lam (cubeIdxB p j)) +
                ((p : ZMod ℓ) + 1) * (-(∑ k, ext0 lam (cubeIdxB p k)) - ext0 lam (cubeIdxC p)) := by
            simp_rw [hA, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          rw [hsumA, hO]; ring
      -- Now evaluate `finrank (LinearMap.ker depMap)` in each branch of `Z.Nonempty`, `C ∈ X`, `O ∈ X`, `D.Nonempty`!
      -- Let `W` be the parameter space of free variables `(u_D, κ, lc)` in `ZMod ℓ`, and define the exact
      -- linear map `sys` whose kernel is linearly equivalent to `LinearMap.ker depMap`!
      -- Helper: for any `f : V1 →ₗ[ZMod ℓ] V2` between finite-dim spaces, `finrank ker f = finrank V1 - finrank range f`.
      have hcard_dim : ∀ (U : Submodule (ZMod ℓ) (↥X → ZMod ℓ)) (m : ℕ),
          (∃ e : U ≃ₗ[ZMod ℓ] (Fin m → ZMod ℓ), True) → Module.finrank (ZMod ℓ) U = m := by
        intro U m ⟨e, _⟩; rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
      -- Parameterize `LinearMap.ker depMap` via `ψ : LinearMap.ker depMap →ₗ[ZMod ℓ] (↥D → ZMod ℓ) × ZMod ℓ × ZMod ℓ`
      -- sending `lam ↦ (fun j => ext0 lam (B j), κ(lam), ext0 lam C)`!
      let ψ : LinearMap.ker depMap →ₗ[ZMod ℓ] ((↥D → ZMod ℓ) × ZMod ℓ × ZMod ℓ) :=
        { toFun := fun lam =>
            (fun j => ext0 lam.1 (cubeIdxB p j.1),
             -(∑ j : Fin (p + 1), ext0 lam.1 (cubeIdxB p j)) - ext0 lam.1 (cubeIdxC p),
             ext0 lam.1 (cubeIdxC p))
          map_add' := fun l1 l2 => by
            apply Prod.ext
            · funext j; simp [ext0, (Finset.mem_filter.mp j.2).2.2]
            · apply Prod.ext
              · have h1 : ∀ j, ext0 (l1.1 + l2.1) (cubeIdxB p j) =
                    ext0 l1.1 (cubeIdxB p j) + ext0 l2.1 (cubeIdxB p j) := fun j => by
                  by_cases h : cubeIdxB p j ∈ X <;> simp [ext0, h]
                have h2 : ext0 (l1.1 + l2.1) (cubeIdxC p) =
                    ext0 l1.1 (cubeIdxC p) + ext0 l2.1 (cubeIdxC p) := by
                  by_cases h : cubeIdxC p ∈ X <;> simp [ext0, h]
                change -(∑ j : Fin (p + 1), ext0 (l1.1 + l2.1) (cubeIdxB p j)) - ext0 (l1.1 + l2.1) (cubeIdxC p) =
                  (-(∑ j : Fin (p + 1), ext0 l1.1 (cubeIdxB p j)) - ext0 l1.1 (cubeIdxC p)) +
                  (-(∑ j : Fin (p + 1), ext0 l2.1 (cubeIdxB p j)) - ext0 l2.1 (cubeIdxC p))
                simp_rw [h1, h2, Finset.sum_add_distrib]; ring
              · by_cases h : cubeIdxC p ∈ X <;> simp [ext0, h]
          map_smul' := fun c l => by
            apply Prod.ext
            · funext j; simp [ext0, (Finset.mem_filter.mp j.2).2.2]
            · apply Prod.ext
              · have h1 : ∀ j, ext0 (c • l.1) (cubeIdxB p j) = c * ext0 l.1 (cubeIdxB p j) := fun j => by
                  by_cases h : cubeIdxB p j ∈ X <;> simp [ext0, h]
                have h2 : ext0 (c • l.1) (cubeIdxC p) = c * ext0 l.1 (cubeIdxC p) := by
                  by_cases h : cubeIdxC p ∈ X <;> simp [ext0, h]
                change -(∑ j : Fin (p + 1), ext0 (c • l.1) (cubeIdxB p j)) - ext0 (c • l.1) (cubeIdxC p) =
                  c * (-(∑ j : Fin (p + 1), ext0 l.1 (cubeIdxB p j)) - ext0 l.1 (cubeIdxC p))
                simp_rw [h1, h2, ← Finset.mul_sum]; ring
              · by_cases h : cubeIdxC p ∈ X <;> simp [ext0, h] }
      -- `ψ` is ALWAYS injective (because `u_j = 0` on `j ∉ D ∪ D'`, `u_j = -κ` on `D'`, `lam(A_j) = u_j + κ`, `lam(O) = (p-1)β + p lc`)!
      have hψ_inj : Function.Injective ψ := by
        intro l1 l2 h
        have hD : ∀ j ∈ D, ext0 l1.1 (cubeIdxB p j) = ext0 l2.1 (cubeIdxB p j) := fun j hj =>
          congrFun (congrArg Prod.fst h) ⟨j, hj⟩
        have hκ : -(∑ j : Fin (p + 1), ext0 l1.1 (cubeIdxB p j)) - ext0 l1.1 (cubeIdxC p) =
            -(∑ j : Fin (p + 1), ext0 l2.1 (cubeIdxB p j)) - ext0 l2.1 (cubeIdxC p) :=
          congrArg (fun t => t.2.1) h
        have hC : ext0 l1.1 (cubeIdxC p) = ext0 l2.1 (cubeIdxC p) :=
          congrArg (fun t => t.2.2) h
        have h1 := (hmem_iff l1.1).mp l1.2
        have h2 := (hmem_iff l2.1).mp l2.2
        dsimp only at h1 h2
        have hB : ∀ j : Fin (p + 1), ext0 l1.1 (cubeIdxB p j) = ext0 l2.1 (cubeIdxB p j) := by
          intro j
          by_cases hBj : cubeIdxB p j ∈ X
          · by_cases hAj : cubeIdxA p j ∈ X
            · exact hD j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hAj, hBj⟩)
            · have ha1 : ext0 l1.1 (cubeIdxA p j) = 0 := by simp [ext0, hAj]
              have ha2 : ext0 l2.1 (cubeIdxA p j) = 0 := by simp [ext0, hAj]
              have e1 := h1.1 j; have e2 := h2.1 j
              rw [ha1] at e1; rw [ha2] at e2
              linear_combination e2 - e1 - hκ
          · simp [ext0, hBj]
        have hA : ∀ j : Fin (p + 1), ext0 l1.1 (cubeIdxA p j) = ext0 l2.1 (cubeIdxA p j) := fun j => by
          rw [h1.1 j, h2.1 j, hB j, hκ]
        have hO : ext0 l1.1 (cubeIdxO p) = ext0 l2.1 (cubeIdxO p) := by
          rw [h1.2, h2.2, hC]
          have hs : ∑ j : Fin (p + 1), ext0 l1.1 (cubeIdxB p j) = ∑ j : Fin (p + 1), ext0 l2.1 (cubeIdxB p j) :=
            Finset.sum_congr rfl fun j _ => hB j
          rw [hs]
        apply Subtype.ext; funext ⟨i, hi⟩
        have hall : ext0 l1.1 i = ext0 l2.1 i := by
          by_cases h0 : i.1 = 0
          · have : i = cubeIdxO p := Fin.ext h0; subst this; exact hO
          · by_cases hiA : i.1 ≤ p + 1
            · have : i = cubeIdxA p ⟨i.1 - 1, by omega⟩ := Fin.ext (by simp [cubeIdxA]; omega)
              rw [this]; exact hA _
            · by_cases hiB : i.1 ≤ 2 * (p + 1)
              · have : i = cubeIdxB p ⟨i.1 - (p + 2), by omega⟩ := Fin.ext (by simp [cubeIdxB]; omega)
                rw [this]; exact hB _
              · have : i = cubeIdxC p := Fin.ext (by simp [cubeIdxC]; omega)
                rw [this]; exact hC
        simpa [ext0, hi] using hall
      -- Exact characterization of `LinearMap.range ψ`!
      let Sol : Submodule (ZMod ℓ) ((↥D → ZMod ℓ) × ZMod ℓ × ZMod ℓ) :=
        { carrier := {t |
            (Z.Nonempty → t.2.1 = 0) ∧
            (cubeIdxC p ∉ X → t.2.2 = 0) ∧
            (((a : ZMod ℓ) - 1) * t.2.1 - (∑ j : ↥D, t.1 j) - t.2.2 = 0) ∧
            (cubeIdxO p ∉ X →
              -((a : ZMod ℓ) * ((p : ZMod ℓ) - 1)) * t.2.1 +
                ((p : ZMod ℓ) - 1) * (∑ j : ↥D, t.1 j) + (p : ZMod ℓ) * t.2.2 = 0)}
          zero_mem' := by simp
          add_mem' := by
            rintro t1 t2 ⟨hZ1, hC1, hE11, hE21⟩ ⟨hZ2, hC2, hE12, hE22⟩
            refine ⟨fun hZ => by simp [hZ1 hZ, hZ2 hZ], fun hC => by simp [hC1 hC, hC2 hC], ?_, ?_⟩
            · change ((a : ZMod ℓ) - 1) * (t1.2.1 + t2.2.1) - (∑ j : ↥D, (t1.1 j + t2.1 j)) - (t1.2.2 + t2.2.2) = 0
              rw [Finset.sum_add_distrib]; linear_combination hE11 + hE12
            · intro hO
              change -((a : ZMod ℓ) * ((p : ZMod ℓ) - 1)) * (t1.2.1 + t2.2.1) +
                ((p : ZMod ℓ) - 1) * (∑ j : ↥D, (t1.1 j + t2.1 j)) + (p : ZMod ℓ) * (t1.2.2 + t2.2.2) = 0
              rw [Finset.sum_add_distrib]; linear_combination hE21 hO + hE22 hO
          smul_mem' := by
            rintro c t ⟨hZ, hC, hE1, hE2⟩
            refine ⟨fun hz => by simp [hZ hz], fun hc => by simp [hC hc], ?_, ?_⟩
            · change ((a : ZMod ℓ) - 1) * (c * t.2.1) - (∑ j : ↥D, c * t.1 j) - (c * t.2.2) = 0
              rw [← Finset.mul_sum]; linear_combination c * hE1
            · intro hO
              change -((a : ZMod ℓ) * ((p : ZMod ℓ) - 1)) * (c * t.2.1) +
                ((p : ZMod ℓ) - 1) * (∑ j : ↥D, c * t.1 j) + (p : ZMod ℓ) * (c * t.2.2) = 0
              rw [← Finset.mul_sum]; linear_combination c * hE2 hO }
      have hψ_range : LinearMap.range ψ = Sol := by
        apply le_antisymm
        · rintro _ ⟨lam, rfl⟩
          have hm := (hmem_iff lam.1).mp lam.2
          dsimp only at hm
          have hB_D' : ∀ j ∈ D', ext0 lam.1 (cubeIdxB p j) =
              -(-(∑ k, ext0 lam.1 (cubeIdxB p k)) - ext0 lam.1 (cubeIdxC p)) := fun j hj => by
            have hAj : cubeIdxA p j ∉ X := (Finset.mem_filter.mp hj).2.1
            have ha0 : ext0 lam.1 (cubeIdxA p j) = 0 := by simp [ext0, hAj]
            have e1 := hm.1 j; rw [ha0] at e1; linear_combination -e1
          have hβ : ∑ j : Fin (p + 1), ext0 lam.1 (cubeIdxB p j) =
              (∑ j : ↥D, ext0 lam.1 (cubeIdxB p j.1)) -
                (a : ZMod ℓ) * (-(∑ k, ext0 lam.1 (cubeIdxB p k)) - ext0 lam.1 (cubeIdxC p)) := by
            have hdisj : Disjoint D D' := by
              rw [Finset.disjoint_left]; intro j h1 h2
              exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
            have hsub : (∑ j : Fin (p + 1), ext0 lam.1 (cubeIdxB p j)) =
                ∑ j ∈ D ∪ D', ext0 lam.1 (cubeIdxB p j) := by
              refine (Finset.sum_subset (Finset.subset_univ (D ∪ D')) fun j _ hj => ?_).symm
              have hnotB : cubeIdxB p j ∉ X := by
                intro hBj; by_cases hAj : cubeIdxA p j ∈ X
                · exact hj (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hAj, hBj⟩))
                · exact hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hAj, hBj⟩))
              simp [ext0, hnotB]
            have hD'sum : ∑ j ∈ D', ext0 lam.1 (cubeIdxB p j) =
                -(a : ZMod ℓ) * (-(∑ k, ext0 lam.1 (cubeIdxB p k)) - ext0 lam.1 (cubeIdxC p)) := by
              rw [Finset.sum_congr rfl hB_D', Finset.sum_const, nsmul_eq_mul]
              change (a : ZMod ℓ) * (-(-(∑ k, ext0 lam.1 (cubeIdxB p k)) - ext0 lam.1 (cubeIdxC p))) = _
              ring
            conv_lhs => rw [hsub, Finset.sum_union hdisj, ← Finset.sum_coe_sort (s := D), hD'sum]
            ring
          refine ⟨?_, ?_, ?_, ?_⟩
          · rintro ⟨j, hj⟩
            have hAj : cubeIdxA p j ∉ X := (Finset.mem_filter.mp hj).2.1
            have hBj : cubeIdxB p j ∉ X := (Finset.mem_filter.mp hj).2.2
            have e1 := hm.1 j; simp [ext0, hAj, hBj] at e1; exact e1.symm
          · intro hC; change ext0 lam.1 (cubeIdxC p) = 0; simp [ext0, hC]
          · change ((a : ZMod ℓ) - 1) * (-(∑ k, ext0 lam.1 (cubeIdxB p k)) - ext0 lam.1 (cubeIdxC p)) -
                (∑ j : ↥D, ext0 lam.1 (cubeIdxB p j.1)) - ext0 lam.1 (cubeIdxC p) = 0
            linear_combination hβ
          · intro hO
            have hO0 : ext0 lam.1 (cubeIdxO p) = 0 := by simp [ext0, hO]
            have eO := hm.2; rw [hO0] at eO
            change -((a : ZMod ℓ) * ((p : ZMod ℓ) - 1)) * (-(∑ k, ext0 lam.1 (cubeIdxB p k)) - ext0 lam.1 (cubeIdxC p)) +
                ((p : ZMod ℓ) - 1) * (∑ j : ↥D, ext0 lam.1 (cubeIdxB p j.1)) + (p : ZMod ℓ) * ext0 lam.1 (cubeIdxC p) = 0
            linear_combination -eO - ((p : ZMod ℓ) - 1) * hβ
        · rintro ⟨uD, κ, lc⟩ ⟨hZ, hC, hE1, hE2⟩
          dsimp only at hZ hC hE1 hE2
          let u : Fin (p + 1) → ZMod ℓ := fun j =>
            if hjD : j ∈ D then uD ⟨j, hjD⟩
            else if j ∈ D' then -κ
            else 0
          let β : ZMod ℓ := ∑ j : Fin (p + 1), u j
          have hβ : β = (∑ j : ↥D, uD j) - (a : ZMod ℓ) * κ := by
            have hdisj : Disjoint D D' := by
              rw [Finset.disjoint_left]; intro j h1 h2
              exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
            have hsub : β = ∑ j ∈ D ∪ D', u j := by
              refine (Finset.sum_subset (Finset.subset_univ (D ∪ D')) fun j _ hj => ?_).symm
              have h1 : j ∉ D := fun h => hj (Finset.mem_union_left _ h)
              have h2 : j ∉ D' := fun h => hj (Finset.mem_union_right _ h)
              simp [u, h1, h2]
            rw [hsub, Finset.sum_union hdisj]
            have h1 : ∑ j ∈ D, u j = ∑ j : ↥D, uD j := by
              rw [← Finset.sum_coe_sort (s := D) (f := u)]
              refine Finset.sum_congr rfl fun j _ => by simp [u, j.2]
            have h2 : ∑ j ∈ D', u j = -(a : ZMod ℓ) * κ := by
              have hc : ∀ j ∈ D', u j = -κ := fun j hj => by
                have hnD : j ∉ D := Finset.disjoint_right.mp hdisj hj
                simp [u, hnD, hj]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; change (a : ZMod ℓ) * (-κ) = _; ring
            rw [h1, h2]; ring
          have hκ_def : κ = -β - lc := by linear_combination hβ - hE1
          let full : Fin (2 * (p + 1) + 2) → ZMod ℓ := fun i =>
            if i.1 = 0 then ((p : ZMod ℓ) - 1) * β + (p : ZMod ℓ) * lc
            else if hA : i.1 ≤ p + 1 then u ⟨i.1 - 1, by omega⟩ + κ
            else if hB : i.1 ≤ 2 * (p + 1) then u ⟨i.1 - (p + 2), by omega⟩
            else lc
          let lam : ↥X → ZMod ℓ := fun i => full i.1
          have hfull_O : full (cubeIdxO p) = ((p : ZMod ℓ) - 1) * β + (p : ZMod ℓ) * lc := by
            simp only [full, cubeIdxO, ↓reduceIte]
          have hfull_A : ∀ j : Fin (p + 1), full (cubeIdxA p j) = u j + κ := fun j => by
            have h1 : (cubeIdxA p j).1 ≠ 0 := by dsimp [cubeIdxA]; omega
            have h2 : (cubeIdxA p j).1 ≤ p + 1 := by dsimp [cubeIdxA]; omega
            have hsub : (⟨(cubeIdxA p j).1 - 1, by omega⟩ : Fin (p + 1)) = j := Fin.ext (Nat.add_sub_cancel j.1 1)
            simp only [full, h1, h2, ↓reduceIte, ↓reduceDIte, hsub]
          have hfull_B : ∀ j : Fin (p + 1), full (cubeIdxB p j) = u j := fun j => by
            have h1 : (cubeIdxB p j).1 ≠ 0 := by dsimp [cubeIdxB]; omega
            have h2 : ¬ ((cubeIdxB p j).1 ≤ p + 1) := by dsimp [cubeIdxB]; omega
            have h3 : (cubeIdxB p j).1 ≤ 2 * (p + 1) := by dsimp [cubeIdxB]; omega
            have hsub : (⟨(cubeIdxB p j).1 - (p + 2), by omega⟩ : Fin (p + 1)) = j := Fin.ext (by dsimp [cubeIdxB]; omega)
            simp only [full, h1, h2, h3, ↓reduceIte, ↓reduceDIte, hsub]
          have hfull_C : full (cubeIdxC p) = lc := by
            have h1 : (cubeIdxC p).1 ≠ 0 := by dsimp [cubeIdxC]; omega
            have h2 : ¬ ((cubeIdxC p).1 ≤ p + 1) := by dsimp [cubeIdxC]; omega
            have h3 : ¬ ((cubeIdxC p).1 ≤ 2 * (p + 1)) := by dsimp [cubeIdxC]; omega
            simp only [full, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
          have hext_eq : ext0 lam = full := by
            funext i
            by_cases hi : i ∈ X
            · simp [ext0, lam, hi]
            · simp only [ext0, hi, ↓reduceDIte]
              by_cases h0 : i.1 = 0
              · have hiO : i = cubeIdxO p := Fin.ext h0; subst hiO
                have hO : cubeIdxO p ∉ X := hi
                rw [hfull_O]
                linear_combination -hE2 hO - ((p : ZMod ℓ) - 1) * hβ
              · by_cases hA : i.1 ≤ p + 1
                · let j : Fin (p + 1) := ⟨i.1 - 1, by omega⟩
                  have hiA : i = cubeIdxA p j := Fin.ext (by dsimp [cubeIdxA, j]; omega)
                  rw [hiA] at hi ⊢; rw [hfull_A j]
                  by_cases hBj : cubeIdxB p j ∈ X
                  · have hjD' : j ∈ D' := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi, hBj⟩
                    have hjD : j ∉ D := fun h => hi (Finset.mem_filter.mp h).2.1
                    simp [u, hjD, hjD']
                  · have hjZ : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi, hBj⟩
                    have hjD : j ∉ D := fun h => hi (Finset.mem_filter.mp h).2.1
                    have hjD' : j ∉ D' := fun h => hBj (Finset.mem_filter.mp h).2.2
                    simp [u, hjD, hZ ⟨j, hjZ⟩]
                · by_cases hB : i.1 ≤ 2 * (p + 1)
                  · let j : Fin (p + 1) := ⟨i.1 - (p + 2), by omega⟩
                    have hiB : i = cubeIdxB p j := Fin.ext (by dsimp [cubeIdxB, j]; omega)
                    rw [hiB] at hi ⊢; rw [hfull_B j]
                    have hjD : j ∉ D := fun h => hi (Finset.mem_filter.mp h).2.2
                    have hjD' : j ∉ D' := fun h => hi (Finset.mem_filter.mp h).2.2
                    simp [u, hjD, hjD']
                  · have hiC : i = cubeIdxC p := Fin.ext (by dsimp [cubeIdxC]; omega)
                    rw [hiC] at hi ⊢; rw [hfull_C]; exact (hC hi).symm
          have hlam_ker : lam ∈ LinearMap.ker depMap := by
            rw [hmem_iff, hext_eq]
            dsimp only
            simp_rw [hfull_O, hfull_A, hfull_B, hfull_C]
            exact ⟨fun j => by rw [← hκ_def], rfl⟩
          refine ⟨⟨lam, hlam_ker⟩, ?_⟩
          apply Prod.ext
          · funext j; change ext0 lam (cubeIdxB p j.1) = uD j
            rw [hext_eq, hfull_B j.1]; simp [u, j.2]
          · apply Prod.ext
            · change -(∑ j : Fin (p + 1), ext0 lam (cubeIdxB p j)) - ext0 lam (cubeIdxC p) = κ
              rw [hext_eq]; simp_rw [hfull_B, hfull_C]; exact hκ_def.symm
            · change ext0 lam (cubeIdxC p) = lc; rw [hext_eq, hfull_C]
      -- Thus `finrank (LinearMap.ker depMap) = finrank Sol`!
      have hdim_eq : Module.finrank (ZMod ℓ) (LinearMap.ker depMap) = Module.finrank (ZMod ℓ) Sol := by
        rw [← hψ_range]
        exact (LinearEquiv.ofInjective ψ hψ_inj).finrank_eq
      rw [hdim_eq]
      -- Compute `finrank Sol` by exact linear equivalences in each branch (elementary 2×2 algebra over `ZMod ℓ`)!
      have hp1_ne : ((p : ZMod ℓ) - 1) ≠ 0 := by
        have hEq : ((p : ZMod ℓ) - 1) = ((p - 1 : ℕ) : ZMod ℓ) := by
          have := hp.two_le; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        rw [hEq, Ne, ZMod.natCast_eq_zero_iff]
        intro hd; exact hℓ.ne_one (Nat.eq_one_of_dvd_one (hcop_ℓ ▸ Nat.dvd_gcd hd dvd_rfl))
      have ha_le : a ≤ p + 1 := by
        have := Finset.card_le_univ D'; simpa using this
      -- Helper: for a nonempty `D`, picking `j0 ∈ D` splits `∑ j : ↥D, g j = g ⟨j0, hj0⟩ + ∑ k : ↥(D.erase j0), ...`.
      have hcard_D_sub : ∀ (j0 : Fin (p + 1)), j0 ∈ D → Fintype.card ↥(D.erase j0) = D.card - 1 := by
        intro j0 hj0; rw [Fintype.card_coe, Finset.card_erase_of_mem hj0]
      have hsum_erase_D : ∀ (j0 : Fin (p + 1)) (hj0 : j0 ∈ D) (g : ↥D → ZMod ℓ),
          ∑ j : ↥D, g j = g ⟨j0, hj0⟩ + ∑ k : ↥(D.erase j0), g ⟨k.1, (Finset.mem_erase.mp k.2).2⟩ := by
        intro j0 hj0 g
        rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ ⟨j0, hj0⟩)]
        congr 1
        refine Finset.sum_bij
          (fun j hj => (⟨j.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩⟩ : ↥(D.erase j0)))
          (fun _ _ => Finset.mem_univ _)
          (fun x _ y _ h => Subtype.ext (congrArg (fun z : ↥(D.erase j0) => z.1) h))
          (fun k _ => ⟨⟨k.1, (Finset.mem_erase.mp k.2).2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp k.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
            Subtype.ext rfl⟩)
          (fun _ _ => rfl)
      -- Now split into the branches matching the RHS:
      by_cases hZ : Z.Nonempty
      · simp only [hZ, ↓reduceIte]
        by_cases hD : D.Nonempty
        · rcases hD with ⟨j0, hj0⟩
          have hDne : D.Nonempty := ⟨j0, hj0⟩
          simp only [hDne, ↓reduceIte]
          by_cases hC : cubeIdxC p ∈ X
          · by_cases hO : cubeIdxO p ∈ X
            · -- `Z≠∅, D≠∅, C∈X, O∈X`: `κ = 0`, `lc = -∑ uD` -> free vars `uD : ↥D → ZMod ℓ` (`dim = D.card`).
              simp only [hC, hO, ↓reduceIte]
              have e : Sol ≃ₗ[ZMod ℓ] (↥D → ZMod ℓ) :=
                { toFun := fun t => t.1.1
                  invFun := fun uD => ⟨(uD, 0, -(∑ j : ↥D, uD j)), by
                    refine ⟨fun _ => rfl, fun hc => absurd hC hc, by ring, fun ho => absurd hO ho⟩⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  left_inv := fun t => by
                    apply Subtype.ext; dsimp only; refine Prod.ext rfl ?_
                    have h1 := t.2.1 hZ; have h2 := t.2.2.2.1
                    rw [h1] at h2
                    exact Prod.ext h1.symm (by linear_combination h2)
                  right_inv := fun _ => rfl }
              rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]; omega
            · -- `Z≠∅, D≠∅, C∈X, O∉X`: `κ = 0`, `lc = 0`, `∑ uD = 0` -> free vars `↥(D.erase j0) → ZMod ℓ` (`dim = D.card - 1`).
              simp only [hC, hO, ↓reduceIte]
              have e : Sol ≃ₗ[ZMod ℓ] (↥(D.erase j0) → ZMod ℓ) :=
                { toFun := fun t j => t.1.1 ⟨j.1, (Finset.mem_erase.mp j.2).2⟩
                  invFun := fun f =>
                    let uD : ↥D → ZMod ℓ := fun j =>
                      if hj : j.1 = j0 then -(∑ k : ↥(D.erase j0), f k)
                      else f ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
                    have hsum0 : ∑ j : ↥D, uD j = 0 := by
                      rw [hsum_erase_D j0 hj0 uD]
                      have h0 : uD ⟨j0, hj0⟩ = -(∑ k : ↥(D.erase j0), f k) := by simp [uD]
                      have hrest : ∑ k : ↥(D.erase j0), uD ⟨k.1, (Finset.mem_erase.mp k.2).2⟩ = ∑ k : ↥(D.erase j0), f k :=
                        Finset.sum_congr rfl fun k _ => by simp [uD, (Finset.mem_erase.mp k.2).1]
                      rw [h0, hrest]; ring
                    ⟨(uD, 0, 0), ⟨fun _ => rfl, fun _ => rfl, by rw [hsum0]; ring, fun _ => by rw [hsum0]; ring⟩⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  left_inv := fun t => by
                    have h1 := t.2.1 hZ; have h2 := t.2.2.2.1; have h3 := t.2.2.2.2 hO
                    rw [h1] at h2 h3
                    have hlc0 : t.1.2.2 = 0 := by linear_combination h3 + ((p : ZMod ℓ) - 1) * h2
                    have hs0 : ∑ j : ↥D, t.1.1 j = 0 := by linear_combination -h2 - hlc0
                    apply Subtype.ext; dsimp only; apply Prod.ext
                    · funext j; by_cases hj : j.1 = j0
                      · have hj' : j = ⟨j0, hj0⟩ := Subtype.ext hj; subst hj'
                        simp only [↓reduceDIte]
                        rw [hsum_erase_D j0 hj0 t.1.1] at hs0
                        linear_combination -hs0
                      · simp [hj]
                    · exact Prod.ext h1.symm hlc0.symm
                  right_inv := fun f => by
                    funext k; have hne : k.1 ≠ j0 := (Finset.mem_erase.mp k.2).1; simp [hne] }
              rw [e.finrank_eq, Module.finrank_pi, hcard_D_sub j0 hj0]; omega
          · -- `Z≠∅, D≠∅, C∉X`: `κ = 0`, `lc = 0`, `∑ uD = 0` -> `dim = D.card - 1`.
            simp only [hC, ↓reduceIte]
            have e : Sol ≃ₗ[ZMod ℓ] (↥(D.erase j0) → ZMod ℓ) :=
              { toFun := fun t j => t.1.1 ⟨j.1, (Finset.mem_erase.mp j.2).2⟩
                invFun := fun f =>
                  let uD : ↥D → ZMod ℓ := fun j =>
                    if hj : j.1 = j0 then -(∑ k : ↥(D.erase j0), f k)
                    else f ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
                  have hsum0 : ∑ j : ↥D, uD j = 0 := by
                    rw [hsum_erase_D j0 hj0 uD]
                    have h0 : uD ⟨j0, hj0⟩ = -(∑ k : ↥(D.erase j0), f k) := by simp [uD]
                    have hrest : ∑ k : ↥(D.erase j0), uD ⟨k.1, (Finset.mem_erase.mp k.2).2⟩ = ∑ k : ↥(D.erase j0), f k :=
                      Finset.sum_congr rfl fun k _ => by simp [uD, (Finset.mem_erase.mp k.2).1]
                    rw [h0, hrest]; ring
                  ⟨(uD, 0, 0), ⟨fun _ => rfl, fun _ => rfl, by rw [hsum0]; ring, fun _ => by rw [hsum0]; ring⟩⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
                left_inv := fun t => by
                  have h1 := t.2.1 hZ; have hlc0 := t.2.2.1 hC; have h2 := t.2.2.2.1
                  rw [h1, hlc0] at h2
                  have hs0 : ∑ j : ↥D, t.1.1 j = 0 := by linear_combination -h2
                  apply Subtype.ext; dsimp only; apply Prod.ext
                  · funext j; by_cases hj : j.1 = j0
                    · have hj' : j = ⟨j0, hj0⟩ := Subtype.ext hj; subst hj'
                      simp only [↓reduceDIte]
                      rw [hsum_erase_D j0 hj0 t.1.1] at hs0
                      linear_combination -hs0
                    · simp [hj]
                  · exact Prod.ext h1.symm hlc0.symm
                right_inv := fun f => by
                  funext k; have hne : k.1 ≠ j0 := (Finset.mem_erase.mp k.2).1; simp [hne] }
            rw [e.finrank_eq, Module.finrank_pi, hcard_D_sub j0 hj0]; omega
        · -- `Z≠∅, D=∅`: `Sol = 0` (`dim = 0`).
          have hD0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
          have hD_empty : ∀ j : ↥D, False := fun ⟨x, hx⟩ => by rw [hD0] at hx; exact Finset.notMem_empty x hx
          have hDc : D.card = 0 := Finset.card_eq_zero.mpr hD0
          simp only [hD, ↓reduceIte, hDc, zero_add]
          have hsub0 : Sol = ⊥ := by
            rw [eq_bot_iff]; rintro ⟨uD, κ, lc⟩ ⟨h1, _, h2, _⟩
            dsimp only at h1 h2
            have hκ0 := h1 hZ
            have hs0 : ∑ j : ↥D, uD j = 0 := Finset.sum_eq_zero fun j _ => (hD_empty j).elim
            rw [hκ0, hs0] at h2
            have hlc0 : lc = 0 := by linear_combination -h2
            apply Prod.ext
            · funext j; exact (hD_empty j).elim
            · exact Prod.ext hκ0 hlc0
          rw [hsub0, finrank_bot]; split_ifs <;> omega
      · -- `Z = ∅`: four `(C ∈ X, O ∈ X)` cases from `appD_cubes.tex` L100-105!
        simp only [hZ, ↓reduceIte]
        by_cases hC : cubeIdxC p ∈ X
        · by_cases hO : cubeIdxO p ∈ X
          · -- `C ∈ X, O ∈ X`: only `E_1` determines `lc = (a-1)κ - ∑ uD`, so `Sol ≃ (↥D → ZMod ℓ) × ZMod ℓ`, `dim = D.card + 1`.
            simp only [hC, hO, and_self, ↓reduceIte]
            have e : Sol ≃ₗ[ZMod ℓ] ((↥D → ZMod ℓ) × ZMod ℓ) :=
              { toFun := fun t => (t.1.1, t.1.2.1)
                invFun := fun q => ⟨(q.1, q.2, ((a : ZMod ℓ) - 1) * q.2 - ∑ j : ↥D, q.1 j),
                  ⟨fun hz => absurd hz hZ, fun hc => absurd hC hc, by ring, fun ho => absurd hO ho⟩⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
                left_inv := fun t => by
                  apply Subtype.ext; dsimp only; refine Prod.ext rfl (Prod.ext rfl ?_)
                  have hE1 := t.2.2.2.1; linear_combination hE1
                right_inv := fun _ => rfl }
            rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_coe]
          · -- `C ∈ X, O ∉ X`:
            simp only [hC, hO, and_false, and_true, not_false_eq_true, ↓reduceIte]
            by_cases hD : D.Nonempty
            · rcases hD with ⟨j0, hj0⟩
              have hDne : D.Nonempty := ⟨j0, hj0⟩
              simp only [hDne, ↓reduceIte]
              have e : Sol ≃ₗ[ZMod ℓ] ((↥(D.erase j0) → ZMod ℓ) × ZMod ℓ) :=
                { toFun := fun t => (fun k => t.1.1 ⟨k.1, (Finset.mem_erase.mp k.2).2⟩, t.1.2.1)
                  invFun := fun q =>
                    let uD : ↥D → ZMod ℓ := fun j =>
                      if hj : j.1 = j0 then ((a : ZMod ℓ) - (p : ZMod ℓ)) * q.2 - ∑ k : ↥(D.erase j0), q.1 k
                      else q.1 ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
                    have hsum : ∑ j : ↥D, uD j = ((a : ZMod ℓ) - (p : ZMod ℓ)) * q.2 := by
                      rw [hsum_erase_D j0 hj0 uD]
                      have h0 : uD ⟨j0, hj0⟩ = ((a : ZMod ℓ) - (p : ZMod ℓ)) * q.2 - ∑ k : ↥(D.erase j0), q.1 k := by simp [uD]
                      have hrest : ∑ k : ↥(D.erase j0), uD ⟨k.1, (Finset.mem_erase.mp k.2).2⟩ = ∑ k : ↥(D.erase j0), q.1 k :=
                        Finset.sum_congr rfl fun k _ => by simp [uD, (Finset.mem_erase.mp k.2).1]
                      rw [h0, hrest]; ring
                    ⟨(uD, q.2, ((p : ZMod ℓ) - 1) * q.2),
                      ⟨fun hz => absurd hz hZ, fun hc => absurd hC hc, by rw [hsum]; ring, fun _ => by rw [hsum]; ring⟩⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  left_inv := fun t => by
                    have hE1 := t.2.2.2.1; have hE2 := t.2.2.2.2 hO
                    have hlc : t.1.2.2 = ((p : ZMod ℓ) - 1) * t.1.2.1 := by
                      linear_combination hE2 + ((p : ZMod ℓ) - 1) * hE1
                    have hs : ∑ j : ↥D, t.1.1 j = ((a : ZMod ℓ) - (p : ZMod ℓ)) * t.1.2.1 := by
                      linear_combination -hE1 - hlc
                    apply Subtype.ext; dsimp only; apply Prod.ext
                    · funext j; by_cases hj : j.1 = j0
                      · have hj' : j = ⟨j0, hj0⟩ := Subtype.ext hj; subst hj'
                        simp only [↓reduceDIte]
                        rw [hsum_erase_D j0 hj0 t.1.1] at hs
                        linear_combination -hs
                      · simp [hj]
                    · exact Prod.ext rfl hlc.symm
                  right_inv := fun q => by
                    apply Prod.ext
                    · funext k; have hne : k.1 ≠ j0 := (Finset.mem_erase.mp k.2).1; simp [hne]
                    · rfl }
              rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_self, hcard_D_sub j0 hj0]
              have : 0 < D.card := Finset.card_pos.mpr hDne; omega
            · -- `D = ∅`: `s = 0`, so `lc = (a - 1)κ` and `(a - p)κ = 0`!
              have hD0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
              have hD_empty : ∀ j : ↥D, False := fun ⟨x, hx⟩ => by rw [hD0] at hx; exact Finset.notMem_empty x hx
              simp only [hD, ↓reduceIte]
              have hdet_iff : ((a : ZMod ℓ) - (p : ZMod ℓ) = 0) ↔
                  ((ℓ ∣ (p + 1 - 1 - a) ∧ a ≤ p) ∨ (ℓ ∣ (a - p) ∧ p ≤ a)) := by
                by_cases hap : a ≤ p
                · have h1 : (p : ZMod ℓ) - (a : ZMod ℓ) = ((p - a : ℕ) : ZMod ℓ) := (Nat.cast_sub hap).symm
                  have h2 : ((a : ZMod ℓ) - (p : ZMod ℓ) = 0) ↔ ((p : ZMod ℓ) - (a : ZMod ℓ) = 0) :=
                    ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
                  rw [h2, h1, ZMod.natCast_eq_zero_iff]
                  have hsub : p + 1 - 1 - a = p - a := by omega
                  rw [hsub]
                  constructor
                  · intro hd; exact Or.inl ⟨hd, hap⟩
                  · rintro (⟨hd, _⟩ | ⟨hd, hpa⟩)
                    · exact hd
                    · have hap_eq : a = p := by omega
                      rw [hap_eq]; simp
                · have hpa : p ≤ a := by omega
                  have h1 : (a : ZMod ℓ) - (p : ZMod ℓ) = ((a - p : ℕ) : ZMod ℓ) := (Nat.cast_sub hpa).symm
                  rw [h1, ZMod.natCast_eq_zero_iff]
                  constructor
                  · intro hd; exact Or.inr ⟨hd, hpa⟩
                  · rintro (⟨_, h⟩ | ⟨hd, _⟩)
                    · exact absurd h hap
                    · exact hd
              by_cases hdet : (a : ZMod ℓ) - (p : ZMod ℓ) = 0
              · have hcond := hdet_iff.mp hdet
                have hrhs : (if ℓ ∣ (p + 1 - 1 - a) ∧ a ≤ p then (1 : ℕ) else if ℓ ∣ (a - p) ∧ p ≤ a then 1 else 0) = 1 := by
                  rcases hcond with h1 | h2
                  · simp only [h1.1, h1.2, and_self, ↓reduceIte]
                  · by_cases h1 : ℓ ∣ (p + 1 - 1 - a) ∧ a ≤ p
                    · simp only [h1.1, h1.2, and_self, ↓reduceIte]
                    · simp only [h1, h2.1, h2.2, and_self, ↓reduceIte]
                rw [hrhs]
                have e : Sol ≃ₗ[ZMod ℓ] ZMod ℓ :=
                  { toFun := fun t => t.1.2.1
                    invFun := fun κ => ⟨(fun j => (hD_empty j).elim, κ, ((a : ZMod ℓ) - 1) * κ),
                      ⟨fun hz => absurd hz hZ, fun hc => absurd hC hc,
                       by have hs0 : ∑ j : ↥D, (fun j : ↥D => ((hD_empty j).elim : ZMod ℓ)) j = 0 :=
                            Finset.sum_eq_zero fun j _ => (hD_empty j).elim
                          rw [hs0]; ring,
                       fun _ => by
                         have hs0 : ∑ j : ↥D, (fun j : ↥D => ((hD_empty j).elim : ZMod ℓ)) j = 0 :=
                           Finset.sum_eq_zero fun j _ => (hD_empty j).elim
                         rw [hs0]; linear_combination κ * hdet⟩⟩
                    map_add' := fun _ _ => rfl
                    map_smul' := fun _ _ => rfl
                    left_inv := fun t => by
                      have hs0 : ∑ j : ↥D, t.1.1 j = 0 := Finset.sum_eq_zero fun j _ => (hD_empty j).elim
                      have hE1 := t.2.2.2.1; rw [hs0] at hE1
                      apply Subtype.ext; dsimp only; apply Prod.ext
                      · funext j; exact (hD_empty j).elim
                      · exact Prod.ext rfl (by linear_combination hE1)
                    right_inv := fun _ => rfl }
                rw [e.finrank_eq, Module.finrank_self]
              · have hcond : ¬ ((ℓ ∣ (p + 1 - 1 - a) ∧ a ≤ p) ∨ (ℓ ∣ (a - p) ∧ p ≤ a)) := mt hdet_iff.mpr hdet
                push Not at hcond
                have hrhs : (if ℓ ∣ (p + 1 - 1 - a) ∧ a ≤ p then (1 : ℕ) else if ℓ ∣ (a - p) ∧ p ≤ a then 1 else 0) = 0 := by
                  split_ifs with h1 h2
                  · exact absurd h1.2 (not_le.mpr (hcond.1 h1.1))
                  · exact absurd h2.2 (not_le.mpr (hcond.2 h2.1))
                  · rfl
                rw [hrhs]
                have hsub0 : Sol = ⊥ := by
                  rw [eq_bot_iff]; rintro ⟨uD, κ, lc⟩ ⟨_, _, hE1, hE2⟩
                  dsimp only at hE1 hE2
                  have hs0 : ∑ j : ↥D, uD j = 0 := Finset.sum_eq_zero fun j _ => (hD_empty j).elim
                  have hE2' := hE2 hO; rw [hs0] at hE1 hE2'
                  have hmul : ((a : ZMod ℓ) - (p : ZMod ℓ)) * κ = 0 := by
                    linear_combination (p : ZMod ℓ) * hE1 + hE2'
                  have hκ0 : κ = 0 := (mul_eq_zero.mp hmul).resolve_left hdet
                  have hlc0 : lc = 0 := by rw [hκ0] at hE1; linear_combination -hE1
                  apply Prod.ext
                  · funext j; exact (hD_empty j).elim
                  · exact Prod.ext hκ0 hlc0
                rw [hsub0, finrank_bot]
        · -- `C ∉ X`: `lc = 0`.
          by_cases hO : cubeIdxO p ∈ X
          · simp only [hC, hO, false_and, not_false_eq_true, and_self, ↓reduceIte]
            by_cases hD : D.Nonempty
            · rcases hD with ⟨j0, hj0⟩
              have hDne : D.Nonempty := ⟨j0, hj0⟩
              simp only [hDne, ↓reduceIte]
              have e : Sol ≃ₗ[ZMod ℓ] ((↥(D.erase j0) → ZMod ℓ) × ZMod ℓ) :=
                { toFun := fun t => (fun k => t.1.1 ⟨k.1, (Finset.mem_erase.mp k.2).2⟩, t.1.2.1)
                  invFun := fun q =>
                    let uD : ↥D → ZMod ℓ := fun j =>
                      if hj : j.1 = j0 then ((a : ZMod ℓ) - 1) * q.2 - ∑ k : ↥(D.erase j0), q.1 k
                      else q.1 ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
                    have hsum : ∑ j : ↥D, uD j = ((a : ZMod ℓ) - 1) * q.2 := by
                      rw [hsum_erase_D j0 hj0 uD]
                      have h0 : uD ⟨j0, hj0⟩ = ((a : ZMod ℓ) - 1) * q.2 - ∑ k : ↥(D.erase j0), q.1 k := by simp [uD]
                      have hrest : ∑ k : ↥(D.erase j0), uD ⟨k.1, (Finset.mem_erase.mp k.2).2⟩ = ∑ k : ↥(D.erase j0), q.1 k :=
                        Finset.sum_congr rfl fun k _ => by simp [uD, (Finset.mem_erase.mp k.2).1]
                      rw [h0, hrest]; ring
                    ⟨(uD, q.2, 0), ⟨fun hz => absurd hz hZ, fun _ => rfl, by rw [hsum]; ring, fun ho => absurd hO ho⟩⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  left_inv := fun t => by
                    have hlc0 := t.2.2.1 hC; have hE1 := t.2.2.2.1; rw [hlc0] at hE1
                    have hs : ∑ j : ↥D, t.1.1 j = ((a : ZMod ℓ) - 1) * t.1.2.1 := by linear_combination -hE1
                    apply Subtype.ext; dsimp only; apply Prod.ext
                    · funext j; by_cases hj : j.1 = j0
                      · have hj' : j = ⟨j0, hj0⟩ := Subtype.ext hj; subst hj'
                        simp only [↓reduceDIte]
                        rw [hsum_erase_D j0 hj0 t.1.1] at hs
                        linear_combination -hs
                      · simp [hj]
                    · exact Prod.ext rfl hlc0.symm
                  right_inv := fun q => by
                    apply Prod.ext
                    · funext k; have hne : k.1 ≠ j0 := (Finset.mem_erase.mp k.2).1; simp [hne]
                    · rfl }
              rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_self, hcard_D_sub j0 hj0]
              have : 0 < D.card := Finset.card_pos.mpr hDne; omega
            · -- `D = ∅`: `((a : ZMod ℓ) - 1) * κ = 0`.
              have hD0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
              have hD_empty : ∀ j : ↥D, False := fun ⟨x, hx⟩ => by rw [hD0] at hx; exact Finset.notMem_empty x hx
              simp only [hD, ↓reduceIte]
              have ha1_iff : ((a : ZMod ℓ) - 1 = 0) ↔ (ℓ ∣ (a - 1) ∧ 1 ≤ a) := by
                by_cases ha0 : a = 0
                · rw [ha0]; simp only [Nat.cast_zero, zero_sub, neg_eq_zero, one_ne_zero, false_iff, not_and]
                  intro _; omega
                · have ha1 : 1 ≤ a := by omega
                  have h1 : (a : ZMod ℓ) - 1 = ((a - 1 : ℕ) : ZMod ℓ) := by rw [Nat.cast_sub ha1, Nat.cast_one]
                  rw [h1, ZMod.natCast_eq_zero_iff]
                  exact ⟨fun hd => ⟨hd, ha1⟩, fun h => h.1⟩
              by_cases ha1 : (a : ZMod ℓ) - 1 = 0
              · have hc := ha1_iff.mp ha1
                simp only [hc, and_self, ↓reduceIte]
                have e : Sol ≃ₗ[ZMod ℓ] ZMod ℓ :=
                  { toFun := fun t => t.1.2.1
                    invFun := fun κ => ⟨(fun j => (hD_empty j).elim, κ, 0),
                      ⟨fun hz => absurd hz hZ, fun _ => rfl,
                       by have hs0 : ∑ j : ↥D, (fun j : ↥D => ((hD_empty j).elim : ZMod ℓ)) j = 0 :=
                            Finset.sum_eq_zero fun j _ => (hD_empty j).elim
                          rw [hs0]; linear_combination κ * ha1,
                       fun ho => absurd hO ho⟩⟩
                    map_add' := fun _ _ => rfl
                    map_smul' := fun _ _ => rfl
                    left_inv := fun t => by
                      have hlc0 := t.2.2.1 hC
                      apply Subtype.ext; dsimp only; apply Prod.ext
                      · funext j; exact (hD_empty j).elim
                      · exact Prod.ext rfl hlc0.symm
                    right_inv := fun _ => rfl }
                rw [e.finrank_eq, Module.finrank_self]
              · have hc : ¬ (ℓ ∣ (a - 1) ∧ 1 ≤ a) := mt ha1_iff.mpr ha1
                simp only [hc, ↓reduceIte]
                have h0_ite : (if a = 0 then (0 : ℕ) else 0) = 0 := by split_ifs <;> rfl
                rw [h0_ite]
                have hsub0 : Sol = ⊥ := by
                  rw [eq_bot_iff]; rintro ⟨uD, κ, lc⟩ ⟨_, hlc, hE1, _⟩
                  dsimp only at hlc hE1
                  have hlc0 := hlc hC
                  have hs0 : ∑ j : ↥D, uD j = 0 := Finset.sum_eq_zero fun j _ => (hD_empty j).elim
                  rw [hlc0, hs0, sub_zero, sub_zero] at hE1
                  have hκ0 : κ = 0 := (mul_eq_zero.mp hE1).resolve_left ha1
                  apply Prod.ext
                  · funext j; exact (hD_empty j).elim
                  · exact Prod.ext hκ0 hlc0
                rw [hsub0, finrank_bot]
          · -- `C ∉ X, O ∉ X`: `lc = 0`, `E_2 + (p-1)E_1 = -(p-1)κ = 0` -> `κ = 0` (since `p-1` unit mod `ℓ`), `s = 0`!
            simp only [hC, hO, false_and, and_false, ↓reduceIte]
            by_cases hD : D.Nonempty
            · rcases hD with ⟨j0, hj0⟩
              have hDne : D.Nonempty := ⟨j0, hj0⟩
              simp only [hDne, ↓reduceIte]
              have e : Sol ≃ₗ[ZMod ℓ] (↥(D.erase j0) → ZMod ℓ) :=
                { toFun := fun t k => t.1.1 ⟨k.1, (Finset.mem_erase.mp k.2).2⟩
                  invFun := fun f =>
                    let uD : ↥D → ZMod ℓ := fun j =>
                      if hj : j.1 = j0 then -(∑ k : ↥(D.erase j0), f k)
                      else f ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
                    have hsum0 : ∑ j : ↥D, uD j = 0 := by
                      rw [hsum_erase_D j0 hj0 uD]
                      have h0 : uD ⟨j0, hj0⟩ = -(∑ k : ↥(D.erase j0), f k) := by simp [uD]
                      have hrest : ∑ k : ↥(D.erase j0), uD ⟨k.1, (Finset.mem_erase.mp k.2).2⟩ = ∑ k : ↥(D.erase j0), f k :=
                        Finset.sum_congr rfl fun k _ => by simp [uD, (Finset.mem_erase.mp k.2).1]
                      rw [h0, hrest]; ring
                    ⟨(uD, 0, 0), ⟨fun hz => absurd hz hZ, fun _ => rfl, by rw [hsum0]; ring, fun _ => by rw [hsum0]; ring⟩⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  left_inv := fun t => by
                    have hlc0 := t.2.2.1 hC; have hE1 := t.2.2.2.1; have hE2 := t.2.2.2.2 hO
                    rw [hlc0] at hE1 hE2
                    have hmul : ((p : ZMod ℓ) - 1) * t.1.2.1 = 0 := by
                      linear_combination -hE2 - ((p : ZMod ℓ) - 1) * hE1
                    have hκ0 : t.1.2.1 = 0 := (mul_eq_zero.mp hmul).resolve_left hp1_ne
                    rw [hκ0] at hE1
                    have hs0 : ∑ j : ↥D, t.1.1 j = 0 := by linear_combination -hE1
                    apply Subtype.ext; dsimp only; apply Prod.ext
                    · funext j; by_cases hj : j.1 = j0
                      · have hj' : j = ⟨j0, hj0⟩ := Subtype.ext hj; subst hj'
                        simp only [↓reduceDIte]
                        rw [hsum_erase_D j0 hj0 t.1.1] at hs0
                        linear_combination -hs0
                      · simp [hj]
                    · exact Prod.ext hκ0.symm hlc0.symm
                  right_inv := fun f => by
                    funext k; have hne : k.1 ≠ j0 := (Finset.mem_erase.mp k.2).1; simp [hne] }
              rw [e.finrank_eq, Module.finrank_pi, hcard_D_sub j0 hj0]
            · have hD0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
              have hD_empty : ∀ j : ↥D, False := fun ⟨x, hx⟩ => by rw [hD0] at hx; exact Finset.notMem_empty x hx
              simp only [hD, ↓reduceIte]
              have hsub0 : Sol = ⊥ := by
                rw [eq_bot_iff]; rintro ⟨uD, κ, lc⟩ ⟨_, hlc, hE1, hE2⟩
                dsimp only at hlc hE1 hE2
                have hlc0 := hlc hC
                have hs0 : ∑ j : ↥D, uD j = 0 := Finset.sum_eq_zero fun j _ => (hD_empty j).elim
                have hE2' := hE2 hO; rw [hlc0, hs0] at hE1 hE2'
                have hmul : ((p : ZMod ℓ) - 1) * κ = 0 := by linear_combination -hE2' - ((p : ZMod ℓ) - 1) * hE1
                have hκ0 : κ = 0 := (mul_eq_zero.mp hmul).resolve_left hp1_ne
                apply Prod.ext
                · funext j; exact (hD_empty j).elim
                · exact Prod.ext hκ0 hlc0
              rw [hsub0, finrank_bot]
    unfold codeRank
    rw [hcard_pr, Nat.cast_pow, Real.log_pow]
    have hrk : Module.finrank (ZMod ℓ) (LinearMap.range φX) = X.card - Module.finrank (ZMod ℓ) (LinearMap.ker depMap) := by
      omega
    rw [hrk, hker_dim]

/-- **M1 Supplementary Lemma 4.3 & Proposition 4.4 (`lem:D-onecut`, `prop:onecut`, One Cut)**:
For primes `p < q` and `t = p`, the generalized cube states over `GF(p)` and `GF(q)` have identical
normalized entropies `S(X) / log p = S(X) / log q` on **every** subset `X ⊆ Fin (2p + 4)` except the
single bipartition `X_odd = {A_1, ..., A_{p+1}, C}` and its complement `X_even = {O, B_1, ..., B_{p+1}}`,
where the normalized entropy is `p` over `GF(p)` and `p + 2` over `GF(q)`. -/
theorem prop4_4_cube_onecut {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero q := ⟨hq.ne_zero⟩
    let stP := genCubeCSSState p p hp.two_le
    let stQ := genCubeCSSState p q hq.two_le
    let Xodd : Finset (Fin (2 * (p + 1) + 2)) :=
      insert (cubeIdxC p) (Finset.univ.image (cubeIdxA p))
    (stP.entropy Xodd / Real.log p = (p : ℝ)) ∧
    (stQ.entropy Xodd / Real.log q = (p : ℝ) + 2) ∧
    (∀ X : Finset (Fin (2 * (p + 1) + 2)),
      X ≠ Xodd → X ≠ Finset.univ \ Xodd →
      stP.entropy X / Real.log p = stQ.entropy X / Real.log q) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have hcop_p : Nat.Coprime (p - 1) p := by
    have h1 := hp.two_le
    have hndvd : ¬ (p ∣ p - 1) := by
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hcop_q : Nat.Coprime (p - 1) q := by
    have h1 := hp.two_le
    have hndvd : ¬ (q ∣ p - 1) := by
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    exact (hq.coprime_iff_not_dvd.mpr hndvd).symm
  have hsd_p := lemma4_2_cube_selfdual hp.two_le hp.two_le hcop_p
  have hsd_q := lemma4_2_cube_selfdual hp.two_le hq.two_le hcop_q
  let Xodd : Finset (Fin (2 * (p + 1) + 2)) :=
    insert (cubeIdxC p) (Finset.univ.image (cubeIdxA p))
  -- Now evaluate `Xodd` and every `X ≠ Xodd, X ≠ univ \ Xodd` directly from `cube_prime_rank_formula`!
  have hlog_p : (0 : ℝ) < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlog_q : (0 : ℝ) < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hcard_Xodd : Xodd.card = p + 2 := by
    have hAinj : Function.Injective (cubeIdxA p) := fun j1 j2 h => Fin.ext (by
      have := congrArg Fin.val h; simp [cubeIdxA] at this; exact this)
    have hCnot : cubeIdxC p ∉ Finset.univ.image (cubeIdxA p) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨j, hj⟩
      have := congrArg Fin.val hj; simp [cubeIdxA, cubeIdxC] at this; omega
    rw [Finset.card_insert_of_notMem hCnot, Finset.card_image_of_injective _ hAinj,
        Finset.card_univ, Fintype.card_fin]
  have hXodd_mem :
      cubeIdxC p ∈ Xodd ∧ cubeIdxO p ∉ Xodd ∧
      (∀ j : Fin (p + 1), cubeIdxA p j ∈ Xodd) ∧ (∀ j : Fin (p + 1), cubeIdxB p j ∉ Xodd) := by
    refine ⟨Finset.mem_insert_self _ _, ?_, fun j => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)), fun j => ?_⟩
    · simp only [Xodd, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]; push Not
      refine ⟨fun h => by have := congrArg Fin.val h; simp [cubeIdxO, cubeIdxC] at this,
              fun j h => by have := congrArg Fin.val h; simp [cubeIdxO, cubeIdxA] at this⟩
    · simp only [Xodd, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]; push Not
      refine ⟨fun h => by have := congrArg Fin.val h; simp [cubeIdxB, cubeIdxC] at this; omega,
              fun k h => by have := congrArg Fin.val h; simp [cubeIdxB, cubeIdxA] at this; omega⟩
  have hXodd_sets :
      (Finset.univ.filter fun j : Fin (p + 1) => cubeIdxA p j ∈ Xodd ∧ cubeIdxB p j ∈ Xodd) = ∅ ∧
      (Finset.univ.filter fun j : Fin (p + 1) => cubeIdxA p j ∉ Xodd ∧ cubeIdxB p j ∈ Xodd) = ∅ ∧
      (Finset.univ.filter fun j : Fin (p + 1) => cubeIdxA p j ∉ Xodd ∧ cubeIdxB p j ∉ Xodd) = ∅ := by
    refine ⟨Finset.filter_eq_empty_iff.mpr fun j _ h => hXodd_mem.2.2.2 j h.2,
            Finset.filter_eq_empty_iff.mpr fun j _ h => hXodd_mem.2.2.2 j h.2,
            Finset.filter_eq_empty_iff.mpr fun j _ h => h.1 (hXodd_mem.2.2.1 j)⟩
  refine ⟨?_, ?_, ?_⟩
  · -- `stP.entropy Xodd / Real.log p = p`
    have hr := cube_prime_rank_formula hp (ℓ := p) hcop_p Xodd
    unfold cubeNullity at hr
    dsimp only at hr
    rw [hXodd_sets.1, hXodd_sets.2.1, hXodd_sets.2.2] at hr
    simp only [Finset.not_nonempty_empty, ↓reduceIte, hXodd_mem.1, hXodd_mem.2.1, not_false_eq_true,
      and_false, and_self, Finset.card_empty, Nat.sub_zero, add_tsub_cancel_right, dvd_refl,
      Nat.zero_le, hcard_Xodd] at hr
    rw [hsd_p.2.2.1 Xodd, hr, hcard_Xodd]
    have hsub : p + 2 - 1 = p + 1 := by omega
    rw [hsub]
    field_simp [hlog_p.ne']; push_cast; ring
  · -- `stQ.entropy Xodd / Real.log q = p + 2`
    have hr := cube_prime_rank_formula hp (ℓ := q) hcop_q Xodd
    unfold cubeNullity at hr
    dsimp only at hr
    rw [hXodd_sets.1, hXodd_sets.2.1, hXodd_sets.2.2] at hr
    have hq_ndvd : ¬ (q ∣ p) := fun hd => by have := Nat.le_of_dvd hp.pos hd; omega
    have hq_n0 : ¬ (p ≤ 0) := by have := hp.two_le; omega
    simp only [Finset.not_nonempty_empty, ↓reduceIte, hXodd_mem.1, hXodd_mem.2.1, not_false_eq_true,
      and_false, and_self, Finset.card_empty, Nat.sub_zero, add_tsub_cancel_right, hq_ndvd,
      false_and, hq_n0, and_false, hcard_Xodd] at hr
    rw [hsd_q.2.2.1 Xodd, hr, hcard_Xodd]
    field_simp [hlog_q.ne']; push_cast; ring
  · -- Every `X ≠ Xodd` and `X ≠ univ \ Xodd` has identical normalized entropy over `GF(p)` and `GF(q)`.
    intro X hne1 hne2
    have hrP := cube_prime_rank_formula hp (ℓ := p) hcop_p X
    have hrQ := cube_prime_rank_formula hp (ℓ := q) hcop_q X
    have hnull_eq : cubeNullity p p X = cubeNullity p q X := by
      unfold cubeNullity
      dsimp only
      set D : Finset (Fin (p + 1)) := Finset.univ.filter fun j => cubeIdxA p j ∈ X ∧ cubeIdxB p j ∈ X
      set D' : Finset (Fin (p + 1)) := Finset.univ.filter fun j => cubeIdxA p j ∉ X ∧ cubeIdxB p j ∈ X
      set Z : Finset (Fin (p + 1)) := Finset.univ.filter fun j => cubeIdxA p j ∉ X ∧ cubeIdxB p j ∉ X
      set a := D'.card
      have ha_le : a ≤ p + 1 := by have := Finset.card_le_univ D'; simpa using this
      by_cases hZ : Z.Nonempty
      · simp [hZ]
      · simp only [hZ, ↓reduceIte]
        by_cases hCO1 : cubeIdxC p ∈ X ∧ cubeIdxO p ∈ X
        · simp [hCO1]
        · simp only [hCO1, ↓reduceIte]
          by_cases hCO2 : cubeIdxC p ∈ X ∧ cubeIdxO p ∉ X
          · simp only [hCO2.1, hCO2.2, not_false_eq_true, and_self, ↓reduceIte]
            by_cases hD : D.Nonempty
            · simp [hD]
            · simp only [hD, ↓reduceIte]
              -- Transversal with `C ∈ X, O ∉ X`: `a = 0` would force `X = Xodd`, contradiction!
              have ha_ne0 : a ≠ 0 := by
                intro ha0
                have hD0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
                have hZ0 : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZ
                have hD'0 : D' = ∅ := Finset.card_eq_zero.mp ha0
                apply hne1
                ext i
                change i ∈ X ↔ i ∈ Xodd
                by_cases h0 : i.1 = 0
                · have hiO : i = cubeIdxO p := Fin.ext h0; rw [hiO]; simp [hCO2.2, hXodd_mem.2.1]
                · by_cases hA : i.1 ≤ p + 1
                  · let j : Fin (p + 1) := ⟨i.1 - 1, by omega⟩
                    have hiA : i = cubeIdxA p j := Fin.ext (by simp [cubeIdxA, j]; omega); rw [hiA]
                    have hj : cubeIdxA p j ∈ X := by
                      by_contra hnot
                      by_cases hBj : cubeIdxB p j ∈ X
                      · exact Finset.notMem_empty j (hD'0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot, hBj⟩)
                      · exact Finset.notMem_empty j (hZ0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot, hBj⟩)
                    simp [hj, hXodd_mem.2.2.1 j]
                  · by_cases hB : i.1 ≤ 2 * (p + 1)
                    · let j : Fin (p + 1) := ⟨i.1 - (p + 2), by omega⟩
                      have hiB : i = cubeIdxB p j := Fin.ext (by simp [cubeIdxB, j]; omega); rw [hiB]
                      have hj : cubeIdxB p j ∉ X := by
                        intro hBj
                        by_cases hAj : cubeIdxA p j ∈ X
                        · exact Finset.notMem_empty j (hD0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hAj, hBj⟩)
                        · exact Finset.notMem_empty j (hD'0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hAj, hBj⟩)
                      simp [hj, hXodd_mem.2.2.2 j]
                    · have hiC : i = cubeIdxC p := Fin.ext (by simp [cubeIdxC]; omega); rw [hiC]
                      simp [hCO2.1, hXodd_mem.1]
              -- Since `1 ≤ a ≤ p + 1`, `p ∣ p - a` iff `a = p` iff `q ∣ p - a`, and `a - p ∈ {0, 1}`!
              have h1 : (p ∣ (p + 1 - 1 - a) ∧ a ≤ p) ↔ a = p := by
                have hsub : p + 1 - 1 - a = p - a := by omega
                rw [hsub]; constructor
                · rintro ⟨hd, hap⟩
                  by_contra hne; have hpos : 0 < p - a := by omega
                  have := Nat.le_of_dvd hpos hd; omega
                · intro ha_eq; rw [ha_eq]; simp
              have h2 : (q ∣ (p + 1 - 1 - a) ∧ a ≤ p) ↔ a = p := by
                have hsub : p + 1 - 1 - a = p - a := by omega
                rw [hsub]; constructor
                · rintro ⟨hd, hap⟩
                  by_contra hne; have hpos : 0 < p - a := by omega
                  have := Nat.le_of_dvd hpos hd; omega
                · intro ha_eq; rw [ha_eq]; simp
              have h3 : (p ∣ (a - p) ∧ p ≤ a) ↔ a = p := by
                constructor
                · rintro ⟨hd, hpa⟩
                  by_contra hne; have hpos : 0 < a - p := by omega
                  have := Nat.le_of_dvd hpos hd; have := hp.two_le; omega
                · intro ha_eq; rw [ha_eq]; simp
              have h4 : (q ∣ (a - p) ∧ p ≤ a) ↔ a = p := by
                constructor
                · rintro ⟨hd, hpa⟩
                  by_contra hne; have hpos : 0 < a - p := by omega
                  have := Nat.le_of_dvd hpos hd; have := hq.two_le; omega
                · intro ha_eq; rw [ha_eq]; simp
              simp only [h1, h2, h3, h4]
          · simp only [hCO2, ↓reduceIte]
            by_cases hCO3 : cubeIdxC p ∉ X ∧ cubeIdxO p ∈ X
            · simp only [hCO3.1, hCO3.2, not_false_eq_true, and_self, ↓reduceIte]
              by_cases hD : D.Nonempty
              · simp [hD]
              · simp only [hD, ↓reduceIte]
                -- Transversal with `C ∉ X, O ∈ X`: `a = p + 1` would force `X = univ \ Xodd`, contradiction!
                have ha_ne : a ≠ p + 1 := by
                  intro haM
                  have hD'univ : D' = Finset.univ := Finset.eq_univ_of_card D' (by simpa [a] using haM)
                  apply hne2
                  ext i
                  change i ∈ X ↔ i ∈ Finset.univ \ Xodd
                  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
                  by_cases h0 : i.1 = 0
                  · have hiO : i = cubeIdxO p := Fin.ext h0; rw [hiO]; simp [hCO3.2, hXodd_mem.2.1]
                  · by_cases hA : i.1 ≤ p + 1
                    · let j : Fin (p + 1) := ⟨i.1 - 1, by omega⟩
                      have hiA : i = cubeIdxA p j := Fin.ext (by simp [cubeIdxA, j]; omega); rw [hiA]
                      have hj := (Finset.mem_filter.mp (hD'univ.symm ▸ Finset.mem_univ j)).2.1
                      simp [hj, hXodd_mem.2.2.1 j]
                    · by_cases hB : i.1 ≤ 2 * (p + 1)
                      · let j : Fin (p + 1) := ⟨i.1 - (p + 2), by omega⟩
                        have hiB : i = cubeIdxB p j := Fin.ext (by simp [cubeIdxB, j]; omega); rw [hiB]
                        have hj := (Finset.mem_filter.mp (hD'univ.symm ▸ Finset.mem_univ j)).2.2
                        simp [hj, hXodd_mem.2.2.2 j]
                      · have hiC : i = cubeIdxC p := Fin.ext (by simp [cubeIdxC]; omega); rw [hiC]
                        simp [hCO3.1, hXodd_mem.1]
                -- Since `a ≤ p`, `p ∣ a - 1 ∧ 1 ≤ a ↔ a = 1 ↔ q ∣ a - 1 ∧ 1 ≤ a`!
                have h1 : (p ∣ (a - 1) ∧ 1 ≤ a) ↔ a = 1 := by
                  constructor
                  · rintro ⟨hd, ha1⟩
                    by_contra hne; have hpos : 0 < a - 1 := by omega
                    have := Nat.le_of_dvd hpos hd; omega
                  · intro ha_eq; rw [ha_eq]; simp
                have h2 : (q ∣ (a - 1) ∧ 1 ≤ a) ↔ a = 1 := by
                  constructor
                  · rintro ⟨hd, ha1⟩
                    by_contra hne; have hpos : 0 < a - 1 := by omega
                    have := Nat.le_of_dvd hpos hd; omega
                  · intro ha_eq; rw [ha_eq]; simp
                simp only [h1, h2]
            · simp [hCO3]
    rw [hsd_p.2.2.1 X, hsd_q.2.2.1 X, hrP, hrQ, hnull_eq]
    field_simp [hlog_p.ne', hlog_q.ne']

end GeneralizedCubeCodes

/-! ## 3. Galois Qudits (`prop:galois`, `appD_cubes.tex` L114) -/

section GaloisQudits

/-- A Galois-qudit stabilizer state on `n` systems over a finite field extension `F` of `ZMod p`
(`p` prime, `[F : ZMod p] = k`) with a nondegenerate `ZMod p`-bilinear symmetric trace pairing
`trForm : F →ₗ[ZMod p] F →ₗ[ZMod p] ZMod p`, where each party `i` holds `m i` Galois qudits
and `L ≤ ∀ i, (Fin (m i) → F) × (Fin (m i) → F)` is Lagrangian for the trace-symplectic form. -/
structure GaloisStabState (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (trForm : F →ₗ[ZMod p] F →ₗ[ZMod p] ZMod p)
    (htr_sym : ∀ a b, trForm a b = trForm b a)
    (htr_nondeg : ∀ a, (∀ b, trForm a b = 0) → a = 0) (n : ℕ) where
  m : Fin n → ℕ
  L : AddSubgroup (∀ i : Fin n, (Fin (m i) → F) × (Fin (m i) → F))
  iso : ∀ u ∈ L, ∀ v ∈ L,
    (∑ i : Fin n, ∑ j : Fin (m i), (trForm ((u i).1 j) ((v i).2 j) - trForm ((u i).2 j) ((v i).1 j))) = 0
  card_L : Nat.card ↥L = (Fintype.card F) ^ (∑ i : Fin n, m i)

noncomputable def GaloisStabState.entropy {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {trForm : F →ₗ[ZMod p] F →ₗ[ZMod p] ZMod p}
    {htr_sym : ∀ a b, trForm a b = trForm b a}
    {htr_nondeg : ∀ a, (∀ b, trForm a b = 0) → a = 0} {n : ℕ}
    (gst : GaloisStabState p F trForm htr_sym htr_nondeg n) (X : Finset (Fin n)) : ℝ :=
  Real.log (Nat.card ↥(gst.L.map (projCoords X))) -
    (∑ i ∈ X, gst.m i : ℝ) * Real.log (Fintype.card F)

/-- **M1 Proposition (`prop:galois`, Galois qudits)**:
1. Every Galois-qudit stabilizer state over a degree-`k` extension `F / ZMod p` (`p` prime) has its
   exact entropy vector realized by a `Z_p`-qudit stabilizer state (holding `k * m i` qudits of
   dimension `p` per party, via a `ZMod p`-basis of `F` and its `trForm`-dual basis).
2. Conversely, every `Z_p`-qudit CSS stabilizer state lifts (by extending scalars from `ZMod p` to `F`)
   to a Galois-qudit stabilizer state over `F` with entropy vector scaled by `k = finrank (ZMod p) F`
   (and hence by `cor_doubling_css` Galois-qudit stabilizer states generate the exact same cone `Stab_n(Z_p)`). -/
theorem prop4_5_galois_qudits {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (trForm : F →ₗ[ZMod p] F →ₗ[ZMod p] ZMod p)
    (htr_sym : ∀ a b, trForm a b = trForm b a)
    (htr_nondeg : ∀ a, (∀ b, trForm a b = 0) → a = 0) (n : ℕ) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let k := Module.finrank (ZMod p) F
    (∀ gst : GaloisStabState p F trForm htr_sym htr_nondeg n,
      ∃ st : ZdStabState p n, ∀ X : Finset (Fin n), st.entropy X = gst.entropy X) ∧
    (∀ st : ZdStabState p n,
      ∃ gst : GaloisStabState p F trForm htr_sym htr_nondeg n,
        ∀ X : Finset (Fin n), gst.entropy X = (2 * (k : ℝ)) * st.entropy X) := by
  classical
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let k := Module.finrank (ZMod p) F
  have hk_pos : 0 < k := Module.finrank_pos
  -- Pick a `ZMod p`-basis `b : Module.Basis (Fin k) (ZMod p) F` and its `trForm`-dual basis `bDual`!
  let b : Module.Basis (Fin k) (ZMod p) F := Module.finBasis (ZMod p) F
  have hcardF : Fintype.card F = p ^ k := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have htr_inj : Function.Injective trForm := fun a1 a2 h => by
    suffices a1 - a2 = 0 from sub_eq_zero.mp this
    apply htr_nondeg; intro y
    have h1 : trForm (a1 - a2) y = 0 := by rw [map_sub, h, sub_self]; rfl
    exact h1
  have htr_bij : Function.Bijective trForm :=
    ⟨htr_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp htr_inj⟩
  let trEquiv : F ≃ₗ[ZMod p] Module.Dual (ZMod p) F := LinearEquiv.ofBijective trForm htr_bij
  let bDual : Module.Basis (Fin k) (ZMod p) F := b.dualBasis.map trEquiv.symm
  have hdual_pair : ∀ r s : Fin k, trForm (b r) (bDual s) = if r = s then 1 else 0 := by
    intro r s
    have h1 : trForm (bDual s) (b r) = b.dualBasis s (b r) := by
      change trEquiv (trEquiv.symm (b.dualBasis s)) (b r) = _
      rw [trEquiv.apply_symm_apply]
    rw [htr_sym, h1, b.dualBasis_apply_self]
  have htr_coords : ∀ x y : F,
      trForm x y = ∑ r : Fin k, (b.repr x r) * (bDual.repr y r) := by
    intro x y
    conv_lhs => rw [← b.sum_repr x, ← bDual.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [hdual_pair r r]; simp; ring
    · intro s _ hsr; rw [hdual_pair s r]; simp [hsr]
    · intro h; exact absurd (Finset.mem_univ r) h
  constructor
  · -- Part 1: Every `GaloisStabState` embeds symplectically into `ZdStabState p n` with `m' i = k * m i`.
    intro gst
    let m' : Fin n → ℕ := fun i => gst.m i * k
    have hcard_prod : ∀ i : Fin n, Fintype.card (Fin (gst.m i) × Fin k) = m' i := fun i => by
      simp [m']
    let ePair : ∀ i : Fin n, (Fin (gst.m i) × Fin k) ≃ Fin (m' i) := fun i =>
      Fintype.equivFinOfCardEq (hcard_prod i)
    let isoPhase : (∀ i : Fin n, (Fin (gst.m i) → F) × (Fin (gst.m i) → F)) ≃+ ZdPhase p m' :=
      { toFun := fun u i =>
          (fun idx => let jk := (ePair i).symm idx; b.repr ((u i).1 jk.1) jk.2,
           fun idx => let jk := (ePair i).symm idx; bDual.repr ((u i).2 jk.1) jk.2)
        invFun := fun v i =>
          (fun j => b.repr.symm (Finsupp.equivFunOnFinite.symm fun r => (v i).1 (ePair i (j, r))),
           fun j => bDual.repr.symm (Finsupp.equivFunOnFinite.symm fun r => (v i).2 (ePair i (j, r))))
        left_inv := fun u => by
          funext i; apply Prod.ext
          · funext j
            dsimp only
            have h1 : (Finsupp.equivFunOnFinite.symm fun r => b.repr ((u i).1 ((ePair i).symm (ePair i (j, r))).1)
                ((ePair i).symm (ePair i (j, r))).2) = b.repr ((u i).1 j) := by
              ext r; simp
            rw [h1, b.repr.symm_apply_apply]
          · funext j
            dsimp only
            have h1 : (Finsupp.equivFunOnFinite.symm fun r => bDual.repr ((u i).2 ((ePair i).symm (ePair i (j, r))).1)
                ((ePair i).symm (ePair i (j, r))).2) = bDual.repr ((u i).2 j) := by
              ext r; simp
            rw [h1, bDual.repr.symm_apply_apply]
        right_inv := fun v => by
          funext i; apply Prod.ext <;> funext idx
          · simp
          · simp
        map_add' := fun u1 u2 => by
          funext i; apply Prod.ext <;> funext idx <;> simp }
    have hω_eq : ∀ u v,
        ωZd (isoPhase u) (isoPhase v) =
          ∑ i : Fin n, ∑ j : Fin (gst.m i),
            (trForm ((u i).1 j) ((v i).2 j) - trForm ((u i).2 j) ((v i).1 j)) := by
      intro u v
      unfold ωZd ωLocZd
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ∑ idx : Fin (m' i),
          ((isoPhase u i).1 idx * (isoPhase v i).2 idx - (isoPhase u i).2 idx * (isoPhase v i).1 idx) =
          ∑ jk : Fin (gst.m i) × Fin k,
            (b.repr ((u i).1 jk.1) jk.2 * bDual.repr ((v i).2 jk.1) jk.2 -
             bDual.repr ((u i).2 jk.1) jk.2 * b.repr ((v i).1 jk.1) jk.2) := by
        refine Finset.sum_bij (fun idx _ => (ePair i).symm idx)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => (ePair i).symm.injective h)
          (fun jk _ => ⟨ePair i jk, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [Finset.sum_sub_distrib, htr_sym ((u i).2 j) ((v i).1 j),
          htr_coords ((u i).1 j) ((v i).2 j), htr_coords ((v i).1 j) ((u i).2 j)]
      congr 1; refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    let L' : AddSubgroup (ZdPhase p m') := gst.L.map isoPhase.toAddMonoidHom
    let st : ZdStabState p n :=
      ZdStabState.ofIsoCard hp.out.two_le m' L'
        (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; change ωZd (isoPhase u) (isoPhase v) = 0; rw [hω_eq]; exact gst.iso u hu v hv)
        (by
          have eL : ↥gst.L ≃ ↥L' :=
            { toFun := fun u => ⟨isoPhase u.1, ⟨u.1, u.2, rfl⟩⟩
              invFun := fun w => ⟨isoPhase.symm w.1, by rcases w.2 with ⟨u, hu, hwu⟩; rw [← hwu]; simpa using hu⟩
              left_inv := fun u => Subtype.ext (isoPhase.symm_apply_apply u.1)
              right_inv := fun w => Subtype.ext (isoPhase.apply_symm_apply w.1) }
          rw [← Nat.card_congr eL, gst.card_L, hcardF, ← pow_mul]
          congr 1; dsimp only [m']; rw [mul_comm k, Finset.sum_mul])
    refine ⟨st, fun X => ?_⟩
    have hproj : ∀ u, projCoords X (isoPhase u) = isoPhase (projCoords X u) := by
      intro u; funext i
      by_cases hi : i ∈ X
      · apply Prod.ext <;> funext idx <;> simp [projCoords, isoPhase, hi]
      · apply Prod.ext <;> funext idx <;> simp [projCoords, isoPhase, hi]
    have eProj : ↥(gst.L.map (projCoords X)) ≃ ↥(L'.map (projCoords X)) :=
      { toFun := fun v => ⟨isoPhase v.1, by
          rcases v.2 with ⟨l, hl, hlv⟩; exact ⟨isoPhase l, ⟨l, hl, rfl⟩, by rw [hproj l, hlv]⟩⟩
        invFun := fun w => ⟨isoPhase.symm w.1, by
          rcases w.2 with ⟨_, ⟨l, hl, rfl⟩, hwe⟩; refine ⟨l, hl, ?_⟩
          have h1 : isoPhase (projCoords X l) = w.1 := (hproj l).symm.trans hwe
          rw [← h1, isoPhase.symm_apply_apply]⟩
        left_inv := fun v => Subtype.ext (isoPhase.symm_apply_apply v.1)
        right_inv := fun w => Subtype.ext (isoPhase.apply_symm_apply w.1) }
    unfold ZdStabState.entropy GaloisStabState.entropy
    change Real.log ↑(Nat.card ↥(L'.map (projCoords X))) - (∑ i ∈ X, (m' i : ℝ)) * Real.log ↑p = _
    rw [← Nat.card_congr eProj, hcardF, Nat.cast_pow, Real.log_pow]
    have hsum_m : (∑ i ∈ X, (m' i : ℝ)) = (∑ i ∈ X, (gst.m i : ℝ)) * (k : ℝ) := by
      have hN : ∑ i ∈ X, m' i = (∑ i ∈ X, gst.m i) * k := by
        simp only [m', Finset.sum_mul]
      exact_mod_cast hN
    rw [hsum_m]; ring
  · -- Part 2: Given `st : ZdStabState p n`, double it to a CSS code `C` (`2 * st.entropy`), then
    -- tensor `k` copies of `cssStabState C` (`b`-coordinates on `X`, `bDual`-coordinates on `Z`) to get
    -- a `GaloisStabState` with entropy `k * (2 * st.entropy)`!
    intro st
    rcases cor_doubling_css st with ⟨m2, C, _, hC2⟩
    let st2 := cssStabState st.hd C
    -- Take `k` independent copies of `st2` assembled into `F` via `b` on `X` and `bDual` on `Z`!
    let pack : (Fin k → ZdPhase p m2) ≃+ (∀ i : Fin n, (Fin (m2 i) → F) × (Fin (m2 i) → F)) :=
      { toFun := fun f i =>
          (fun j => ∑ r : Fin k, (f r i).1 j • b r,
           fun j => ∑ r : Fin k, (f r i).2 j • bDual r)
        invFun := fun u r i =>
          (fun j => b.repr ((u i).1 j) r,
           fun j => bDual.repr ((u i).2 j) r)
        left_inv := fun f => by
          funext r i; apply Prod.ext <;> funext j
          · simp [map_sum, map_smul, Finsupp.single_apply]
          · simp [map_sum, map_smul, Finsupp.single_apply]
        right_inv := fun u => by
          funext i; apply Prod.ext <;> funext j
          · exact b.sum_repr ((u i).1 j)
          · exact bDual.sum_repr ((u i).2 j)
        map_add' := fun f1 f2 => by
          funext i; apply Prod.ext <;> funext j <;>
            simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_smul, Finset.sum_add_distrib] }
    let Lk : AddSubgroup (Fin k → ZdPhase p m2) :=
      { carrier := {f | ∀ r : Fin k, f r ∈ st2.L}
        zero_mem' := fun _ => st2.L.zero_mem
        add_mem' := fun hf hg r => st2.L.add_mem (hf r) (hg r)
        neg_mem' := fun hf r => st2.L.neg_mem (hf r) }
    let Lgal := Lk.map pack.toAddMonoidHom
    have hiso_gal : ∀ u ∈ Lgal, ∀ v ∈ Lgal,
        (∑ i : Fin n, ∑ j : Fin (m2 i),
          (trForm ((u i).1 j) ((v i).2 j) - trForm ((u i).2 j) ((v i).1 j))) = 0 := by
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
      have hterm : ∀ (i : Fin n) (j : Fin (m2 i)),
          trForm ((pack f i).1 j) ((pack g i).2 j) - trForm ((pack f i).2 j) ((pack g i).1 j) =
            ∑ r : Fin k, ((f r i).1 j * (g r i).2 j - (f r i).2 j * (g r i).1 j) := by
        intro i j
        rw [htr_coords ((pack f i).1 j) ((pack g i).2 j), htr_sym ((pack f i).2 j) ((pack g i).1 j),
            htr_coords ((pack g i).1 j) ((pack f i).2 j), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : b.repr ((pack f i).1 j) r = (f r i).1 j := by simp [pack, map_sum, map_smul, Finsupp.single_apply]
        have h2 : bDual.repr ((pack g i).2 j) r = (g r i).2 j := by simp [pack, map_sum, map_smul, Finsupp.single_apply]
        have h3 : b.repr ((pack g i).1 j) r = (g r i).1 j := by simp [pack, map_sum, map_smul, Finsupp.single_apply]
        have h4 : bDual.repr ((pack f i).2 j) r = (f r i).2 j := by simp [pack, map_sum, map_smul, Finsupp.single_apply]
        rw [h1, h2, h3, h4]; ring
      have hinner : ∀ i : Fin n,
          ∑ j : Fin (m2 i), ∑ r : Fin k, ((f r i).1 j * (g r i).2 j - (f r i).2 j * (g r i).1 j) =
          ∑ r : Fin k, ∑ j : Fin (m2 i), ((f r i).1 j * (g r i).2 j - (f r i).2 j * (g r i).1 j) :=
        fun _ => Finset.sum_comm
      change ∑ i : Fin n, ∑ j : Fin (m2 i),
          (trForm ((pack f i).1 j) ((pack g i).2 j) - trForm ((pack f i).2 j) ((pack g i).1 j)) = 0
      simp_rw [hterm, hinner]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun r _ => st2.iso (f r) (hf r) (g r) (hg r)
    have hcard_gal : Nat.card ↥Lgal = (Fintype.card F) ^ (∑ i : Fin n, m2 i) := by
      have e1 : ↥Lk ≃ ↥Lgal :=
        { toFun := fun f => ⟨pack f.1, ⟨f.1, f.2, rfl⟩⟩
          invFun := fun u => ⟨pack.symm u.1, by rcases u.2 with ⟨f, hf, hfu⟩; rw [← hfu]; simpa using hf⟩
          left_inv := fun f => Subtype.ext (pack.symm_apply_apply f.1)
          right_inv := fun u => Subtype.ext (pack.apply_symm_apply u.1) }
      have e2 : ↥Lk ≃ (Fin k → ↥st2.L) :=
        { toFun := fun f r => ⟨f.1 r, f.2 r⟩
          invFun := fun g => ⟨fun r => (g r).1, fun r => (g r).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_congr e1, Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_fun,
          Fintype.card_fin, ← Nat.card_eq_fintype_card, st2.card_L, hcardF, ← pow_mul, ← pow_mul]
      congr 1; dsimp only [st2, cssStabState]; rw [mul_comm _ k]
    let gst : GaloisStabState p F trForm htr_sym htr_nondeg n :=
      { m := m2, L := Lgal, iso := hiso_gal, card_L := hcard_gal }
    refine ⟨gst, fun X => ?_⟩
    have hproj : ∀ f, projCoords X (pack f) = pack (fun r => projCoords X (f r)) := by
      intro f; funext i
      by_cases hi : i ∈ X
      · apply Prod.ext <;> funext j <;> simp [projCoords, pack, hi]
      · apply Prod.ext <;> funext j <;> simp [projCoords, pack, hi]
    let eFun : (Fin k → ↥(st2.L.map (projCoords X))) → ↥(Lgal.map (projCoords X)) := fun g =>
      ⟨pack (fun r => (g r).1), by
        let f : Fin k → ZdPhase p m2 := fun r => Classical.choose (AddSubgroup.mem_map.mp (g r).2)
        have hf : ∀ r, f r ∈ st2.L ∧ projCoords X (f r) = (g r).1 := fun r =>
          Classical.choose_spec (AddSubgroup.mem_map.mp (g r).2)
        refine AddSubgroup.mem_map.mpr ⟨pack f, AddSubgroup.mem_map.mpr ⟨f, fun r => (hf r).1, rfl⟩, ?_⟩
        change projCoords X (pack f) = pack (fun r => (g r).1)
        rw [hproj f]; congr 1; funext r; exact (hf r).2⟩
    have heBij : Function.Bijective eFun := by
      refine ⟨?_, ?_⟩
      · intro g1 g2 h
        have h1 : (fun r => (g1 r).1) = (fun r => (g2 r).1) := pack.injective (congrArg Subtype.val h)
        funext r; exact Subtype.ext (congrFun h1 r)
      · rintro ⟨w, hw⟩
        rcases AddSubgroup.mem_map.mp hw with ⟨u, hu, hwu⟩
        rcases AddSubgroup.mem_map.mp hu with ⟨f, hf, rfl⟩
        refine ⟨fun r => ⟨projCoords X (f r), AddSubgroup.mem_map.mpr ⟨f r, hf r, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        change pack (fun r => projCoords X (f r)) = w
        rw [← hproj f]; exact hwu
    have eProj : ↥(Lgal.map (projCoords X)) ≃ (Fin k → ↥(st2.L.map (projCoords X))) :=
      (Equiv.ofBijective eFun heBij).symm
    unfold GaloisStabState.entropy
    change Real.log ↑(Nat.card ↥(Lgal.map (projCoords X))) -
        (∑ i ∈ X, (m2 i : ℝ)) * Real.log ↑(Fintype.card F) = _
    rw [Nat.card_congr eProj, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, Nat.cast_pow, Real.log_pow, hcardF, Nat.cast_pow, Real.log_pow]
    have hst2_ent : st2.entropy X = 2 * st.entropy X := hC2 X
    unfold ZdStabState.entropy at hst2_ent
    change Real.log ↑(Nat.card ↥(st2.L.map (projCoords X))) - (∑ i ∈ X, (m2 i : ℝ)) * Real.log ↑p =
        2 * st.entropy X at hst2_ent
    change (k : ℝ) * Real.log ↑(Nat.card ↥(st2.L.map (projCoords X))) -
        (∑ i ∈ X, (m2 i : ℝ)) * ((k : ℝ) * Real.log ↑p) = 2 * (k : ℝ) * st.entropy X
    linear_combination (k : ℝ) * hst2_ent

end GaloisQudits

/-! ## 4. Incomparability of Primes (`thm:primes`) and Divisibility Poset (`thm:divisibility`) -/

section DivisibilityPosetTheorems

/-- An odd-exponent finite abelian group has odd cardinality (by Cauchy's theorem). -/
private theorem odd_card_of_odd_exp {V : Type*} [AddCommGroup V] [Fintype V] {d : ℕ}
    (hd : Odd d) (hExp : ∀ v : V, d • v = 0) : Odd (Fintype.card V) := by
  by_contra hnot
  have heven : Even (Fintype.card V) := Nat.not_odd_iff_even.mp hnot
  have h2dvd : 2 ∣ Fintype.card V := even_iff_two_dvd.mp heven
  have h2dvdM : 2 ∣ Fintype.card (Multiplicative V) := by simpa using h2dvd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases exists_prime_orderOf_dvd_card 2 h2dvdM with ⟨x, hx⟩
  have hx2 : x ^ 2 = 1 := by rw [← hx, pow_orderOf_eq_one]
  have hx_ne : x ≠ 1 := by intro h1; rw [h1, orderOf_one] at hx; omega
  let v : V := Multiplicative.toAdd x
  have hv2 : (2 : ℕ) • v = 0 := by
    change Multiplicative.toAdd (x ^ 2) = 0
    rw [hx2]; rfl
  have hv0 : v = 0 := by
    rcases hd with ⟨k, rfl⟩
    have h1 := hExp v
    rw [add_smul, mul_comm 2 k, mul_smul, hv2, smul_zero, zero_add, one_smul] at h1
    exact h1
  exact hx_ne (by simpa [v] using hv0)

/-- Contraction of a subgroup arrangement `U` at a single coordinate `0` (quotient by `U 0`). -/
private theorem subgroup_contract_rank {V : Type*} [AddCommGroup V] [Fintype V] {m : ℕ}
    (U : Fin (m + 1) → AddSubgroup V) (X : Finset (Fin m)) :
    let _ : Fintype (V ⧸ U 0) := Fintype.ofFinite _
    let U' : Fin m → AddSubgroup (V ⧸ U 0) := fun i => (U i.succ).map (QuotientAddGroup.mk' (U 0))
    subgroupRank (subsum U' X) =
      (subgroupPolymatroid U).val (insert 0 (X.image Fin.succ)) - (subgroupPolymatroid U).val {0} := by
  classical
  let q := QuotientAddGroup.mk' (U 0)
  let U' : Fin m → AddSubgroup (V ⧸ U 0) := fun i => (U i.succ).map q
  have hsup_map : subsum U' X = (subsum U (insert 0 (X.image Fin.succ))).map q := by
    apply le_antisymm
    · refine Finset.sup_le fun i hi => ?_
      refine AddSubgroup.map_mono (Finset.le_sup (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)))
    · refine AddSubgroup.map_le_iff_le_comap.mpr ?_
      refine Finset.sup_le fun j hj => ?_
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · intro x hx
        change q x ∈ subsum U' X
        have hq0 : q x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
        rw [hq0]; exact (subsum U' X).zero_mem
      · rcases Finset.mem_image.mp hj' with ⟨i, hi, rfl⟩
        intro x hx
        exact (Finset.le_sup hi : U' i ≤ subsum U' X) ⟨x, hx, rfl⟩
  have hker : subsum U (insert 0 (X.image Fin.succ)) ⊓ q.ker = U 0 := by
    rw [QuotientAddGroup.ker_mk', inf_eq_right]
    exact Finset.le_sup (Finset.mem_insert_self 0 _)
  have h1 := subgroupRank_map_add_ker q (subsum U (insert 0 (X.image Fin.succ)))
  rw [← hsup_map, hker] at h1
  simp only [subgroupPolymatroid, subsum_singleton]
  linarith

/-- Helper: pad a `k`-visible-party (`k + 1`-system) stabilizer state to `n` visible parties (`n + 1` systems)
so that the first `k` visible parties stay at `0..k-1`, extra parties `k..n-1` are empty, and the purifier
moves to `Fin.last n`! -/
private def padVisStab {d k n : ℕ} [NeZero d] (hkn : k ≤ n) (st : ZdStabState d (k + 1)) :
    ZdStabState d (n + 1) :=
  -- First pad `k + 1` to `n + 1`, then swap coordinate `k` (old purifier) with `n` (new purifier `Fin.last n`)!
  let stP := padZdStabState (by omega : k + 1 ≤ n + 1) st
  let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨k, by omega⟩ (Fin.last n)
  let m' : Fin (n + 1) → ℕ := fun i => stP.m (sw i)
  have hcast1 : ∀ {m0 : Fin (n + 1) → ℕ} (f : ZdPhase d m0) {a b : Fin (n + 1)} (hab : a = b)
      (r : Fin (m0 b)) (hr : r.1 < m0 a), (f a).1 ⟨r.1, hr⟩ = (f b).1 r := by
    rintro m0 f a b rfl r _; rfl
  have hcast2 : ∀ {m0 : Fin (n + 1) → ℕ} (f : ZdPhase d m0) {a b : Fin (n + 1)} (hab : a = b)
      (r : Fin (m0 b)) (hr : r.1 < m0 a), (f a).2 ⟨r.1, hr⟩ = (f b).2 r := by
    rintro m0 f a b rfl r _; rfl
  let perm : ZdPhase d stP.m ≃+ ZdPhase d m' :=
    { toFun := fun v i => v (sw i)
      invFun := fun w j =>
        (fun r => (w (sw j)).1 ⟨r.1, by simp [m', sw]⟩,
         fun r => (w (sw j)).2 ⟨r.1, by simp [m', sw]⟩)
      left_inv := fun v => by
        funext j; apply Prod.ext <;> funext r
        · exact hcast1 v (Equiv.swap_apply_self _ _ j) r _
        · exact hcast2 v (Equiv.swap_apply_self _ _ j) r _
      right_inv := fun w => by
        funext i; apply Prod.ext <;> funext r
        · exact hcast1 w (Equiv.swap_apply_self _ _ i) r _
        · exact hcast2 w (Equiv.swap_apply_self _ _ i) r _
      map_add' := fun _ _ => rfl }
  ZdStabState.ofIsoCard stP.hd m' (stP.L.map perm.toAddMonoidHom)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      change ∑ i : Fin (n + 1), ωLocZd (u (sw i)) (v (sw i)) = 0
      have h1 : ∑ i : Fin (n + 1), ωLocZd (u (sw i)) (v (sw i)) =
          ∑ i : Fin (n + 1), ωLocZd (u i) (v i) := Equiv.sum_comp sw (fun i => ωLocZd (u i) (v i))
      rw [h1]; exact stP.iso u hu v hv)
    (by
      have eL : ↥stP.L ≃ ↥(stP.L.map perm.toAddMonoidHom) :=
        { toFun := fun u => ⟨perm u.1, ⟨u.1, u.2, rfl⟩⟩
          invFun := fun w => ⟨perm.symm w.1, by rcases w.2 with ⟨u, hu, hwu⟩; rw [← hwu]; simpa using hu⟩
          left_inv := fun u => Subtype.ext (perm.symm_apply_apply u.1)
          right_inv := fun w => Subtype.ext (perm.apply_symm_apply w.1) }
      rw [← Nat.card_congr eL, stP.card_L]
      congr 1; exact (Equiv.sum_comp sw stP.m).symm)

private theorem padVisStab_entropy {d k n : ℕ} [NeZero d] (hkn : k ≤ n) (st : ZdStabState d (k + 1))
    (X : Finset (Fin k)) :
    (padVisStab hkn st).entropy (X.image fun i : Fin k => (⟨i.1, by omega⟩ : Fin (n + 1))) =
      st.entropy (X.image Fin.castSucc) := by
  classical
  let stP := padZdStabState (by omega : k + 1 ≤ n + 1) st
  let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨k, by omega⟩ (Fin.last n)
  let embN : Finset (Fin (n + 1)) := X.image fun i : Fin k => (⟨i.1, by omega⟩ : Fin (n + 1))
  -- Every `i ∈ embN` has `i.1 < k`, so `sw i = i`!
  have hsw_fix : ∀ i ∈ embN, sw i = i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
  have hsw_mem : ∀ i : Fin (n + 1), sw i ∈ embN ↔ i ∈ embN := by
    intro i; constructor
    · intro h; have h1 := hsw_fix (sw i) h; rw [Equiv.swap_apply_self] at h1; rwa [← h1] at h
    · intro h; rwa [hsw_fix i h]
  -- Step 1: `(padVisStab hkn st).entropy embN = stP.entropy embN`.
  have hstep1 : (padVisStab hkn st).entropy embN = stP.entropy embN := by
    let m' : Fin (n + 1) → ℕ := fun i => stP.m (sw i)
    have hcast1 : ∀ {m0 : Fin (n + 1) → ℕ} (f : ZdPhase d m0) {a b : Fin (n + 1)} (hab : a = b)
        (r : Fin (m0 b)) (hr : r.1 < m0 a), (f a).1 ⟨r.1, hr⟩ = (f b).1 r := by
      rintro m0 f a b rfl r _; rfl
    have hcast2 : ∀ {m0 : Fin (n + 1) → ℕ} (f : ZdPhase d m0) {a b : Fin (n + 1)} (hab : a = b)
        (r : Fin (m0 b)) (hr : r.1 < m0 a), (f a).2 ⟨r.1, hr⟩ = (f b).2 r := by
      rintro m0 f a b rfl r _; rfl
    let perm : ZdPhase d stP.m ≃+ ZdPhase d m' :=
      { toFun := fun v i => v (sw i)
        invFun := fun w j =>
          (fun r => (w (sw j)).1 ⟨r.1, by simp [m', sw]⟩,
           fun r => (w (sw j)).2 ⟨r.1, by simp [m', sw]⟩)
        left_inv := fun v => by
          funext j; apply Prod.ext <;> funext r
          · exact hcast1 v (Equiv.swap_apply_self _ _ j) r _
          · exact hcast2 v (Equiv.swap_apply_self _ _ j) r _
        right_inv := fun w => by
          funext i; apply Prod.ext <;> funext r
          · exact hcast1 w (Equiv.swap_apply_self _ _ i) r _
          · exact hcast2 w (Equiv.swap_apply_self _ _ i) r _
        map_add' := fun _ _ => rfl }
    have hproj : ∀ v, projCoords embN (perm v) = perm (projCoords embN v) := by
      intro v; funext i
      by_cases hi : i ∈ embN
      · simp [projCoords, perm, hi, hsw_fix i hi]
      · have hsi : sw i ∉ embN := fun h => hi ((hsw_mem i).mp h)
        simp [projCoords, perm, hi, hsi]
    let Lperm : AddSubgroup (ZdPhase d m') := stP.L.map perm.toAddMonoidHom
    have eProj : ↥(stP.L.map (projCoords embN)) ≃ ↥(Lperm.map (projCoords embN)) :=
      { toFun := fun v => ⟨perm v.1, by
          rcases v.2 with ⟨l, hl, hlv⟩; exact ⟨perm l, ⟨l, hl, rfl⟩, by rw [hproj l, hlv]⟩⟩
        invFun := fun w => ⟨perm.symm w.1, by
          rcases w.2 with ⟨_, ⟨l, hl, rfl⟩, hwe⟩; refine ⟨l, hl, ?_⟩
          have h1 : perm (projCoords embN l) = w.1 := (hproj l).symm.trans hwe
          rw [← h1, perm.symm_apply_apply]⟩
        left_inv := fun v => Subtype.ext (perm.symm_apply_apply v.1)
        right_inv := fun w => Subtype.ext (perm.apply_symm_apply w.1) }
    have hm : ∑ i ∈ embN, m' i = ∑ i ∈ embN, stP.m i :=
      Finset.sum_congr rfl fun i hi => by dsimp only [m']; rw [hsw_fix i hi]
    unfold ZdStabState.entropy
    change Real.log ↑(Nat.card ↥(Lperm.map (projCoords embN))) - (∑ i ∈ embN, (m' i : ℝ)) * Real.log ↑d =
      Real.log ↑(Nat.card ↥(stP.L.map (projCoords embN))) - (∑ i ∈ embN, (stP.m i : ℝ)) * Real.log ↑d
    rw [← Nat.card_congr eProj, ← Nat.cast_sum, hm, Nat.cast_sum]
  -- Step 2: `stP.entropy embN = st.entropy (X.image Fin.castSucc)`.
  rw [hstep1]
  let embK : Finset (Fin (k + 1)) := X.image Fin.castSucc
  let m' : Fin (n + 1) → ℕ := fun i => if h : i.1 < k + 1 then st.m ⟨i.1, h⟩ else 0
  let emb : ZdPhase d st.m →+ ZdPhase d m' :=
    { toFun := fun v i =>
        if h : i.1 < k + 1 then
          (fun r => (v ⟨i.1, h⟩).1 ⟨r.1, by have hr := r.2; simp only [m', h, ↓reduceDIte] at hr; exact hr⟩,
           fun r => (v ⟨i.1, h⟩).2 ⟨r.1, by have hr := r.2; simp only [m', h, ↓reduceDIte] at hr; exact hr⟩)
        else (fun r => False.elim (by have hr := r.2; simp only [m', h, ↓reduceDIte] at hr; omega),
              fun r => False.elim (by have hr := r.2; simp only [m', h, ↓reduceDIte] at hr; omega))
      map_zero' := by
        funext i; by_cases h : i.1 < k + 1
        · apply Prod.ext <;> funext r <;> simp only [h, ↓reduceDIte, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero]
        · apply Prod.ext <;> funext r <;> exact False.elim (by have hr := r.2; simp only [m', h, ↓reduceDIte] at hr; omega)
      map_add' := fun u v => by
        funext i; by_cases h : i.1 < k + 1
        · apply Prod.ext <;> funext r <;> simp only [h, ↓reduceDIte, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        · apply Prod.ext <;> funext r <;> exact False.elim (by have hr := r.2; simp only [m', h, ↓reduceDIte] at hr; omega) }
  have hemb_inj : Function.Injective emb := by
    intro u v h; funext j
    have h1 := congrFun h ⟨j.1, by omega⟩
    have hj : (⟨j.1, by omega⟩ : Fin (n + 1)).1 < k + 1 := j.2
    apply Prod.ext <;> funext r
    · have hr : r.1 < m' ⟨j.1, by omega⟩ := by simp only [m', hj, ↓reduceDIte]; exact r.2
      have h1' : (emb u ⟨j.1, by omega⟩).1 ⟨r.1, hr⟩ = (emb v ⟨j.1, by omega⟩).1 ⟨r.1, hr⟩ :=
        congrFun (congrArg Prod.fst h1) ⟨r.1, hr⟩
      simp only [emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hj, ↓reduceDIte] at h1'
      exact h1'
    · have hr : r.1 < m' ⟨j.1, by omega⟩ := by simp only [m', hj, ↓reduceDIte]; exact r.2
      have h2' : (emb u ⟨j.1, by omega⟩).2 ⟨r.1, hr⟩ = (emb v ⟨j.1, by omega⟩).2 ⟨r.1, hr⟩ :=
        congrFun (congrArg Prod.snd h1) ⟨r.1, hr⟩
      simp only [emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hj, ↓reduceDIte] at h2'
      exact h2'
  have hiff : ∀ (i : Fin (n + 1)) (hi : i.1 < k + 1), i ∈ embN ↔ (⟨i.1, hi⟩ : Fin (k + 1)) ∈ embK := by
    intro i hi
    simp only [embN, embK, Finset.mem_image]
    constructor
    · rintro ⟨r, hr, hri⟩; exact ⟨r, hr, Fin.ext (by have := congrArg Fin.val hri; simpa using this)⟩
    · rintro ⟨r, hr, hri⟩; exact ⟨r, hr, Fin.ext (by have := congrArg Fin.val hri; simpa using this)⟩
  have hproj : ∀ v, projCoords embN (emb v) = emb (projCoords embK v) := by
    intro v; funext i
    by_cases hi : i.1 < k + 1
    · by_cases hm : (⟨i.1, hi⟩ : Fin (k + 1)) ∈ embK
      · have hiN : i ∈ embN := (hiff i hi).mpr hm
        apply Prod.ext <;> funext r <;>
          simp only [projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, emb, hi, hm, hiN, ↓reduceIte, ↓reduceDIte]
      · have hnot : i ∉ embN := fun h => hm ((hiff i hi).mp h)
        apply Prod.ext <;> funext r <;>
          simp only [projCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, emb, hi, hm, hnot, ↓reduceIte, ↓reduceDIte,
            Pi.zero_apply, Prod.fst_zero, Prod.snd_zero]
    · apply Prod.ext <;> funext r <;> exact False.elim (by have hr := r.2; simp only [m', hi, ↓reduceDIte] at hr; omega)
  have eProj : ↥(st.L.map (projCoords embK)) ≃ ↥((st.L.map emb).map (projCoords embN)) :=
    { toFun := fun v => ⟨emb v.1, by
        rcases AddSubgroup.mem_map.mp v.2 with ⟨l, hl, hlv⟩
        exact AddSubgroup.mem_map.mpr ⟨emb l, AddSubgroup.mem_map.mpr ⟨l, hl, rfl⟩, by rw [hproj l, hlv]⟩⟩
      invFun := fun w =>
        have hw := AddSubgroup.mem_map.mp w.2
        let x := Classical.choose hw
        have hx := Classical.choose_spec hw
        have hl_ex := AddSubgroup.mem_map.mp hx.1
        let l := Classical.choose hl_ex
        have hl := Classical.choose_spec hl_ex
        ⟨projCoords embK l, AddSubgroup.mem_map.mpr ⟨l, hl.1, rfl⟩⟩
      left_inv := fun v => by
        apply Subtype.ext
        have hmem : ∃ x ∈ st.L.map emb, projCoords embN x = emb v.1 := by
          rcases AddSubgroup.mem_map.mp v.2 with ⟨l, hl, hlv⟩
          exact ⟨emb l, AddSubgroup.mem_map.mpr ⟨l, hl, rfl⟩, by rw [hproj l, hlv]⟩
        have hx := Classical.choose_spec hmem
        have hl := Classical.choose_spec (AddSubgroup.mem_map.mp hx.1)
        apply hemb_inj; rw [← hproj, hl.2, hx.2]
      right_inv := fun w => by
        apply Subtype.ext
        have hw := AddSubgroup.mem_map.mp w.2
        have hx := Classical.choose_spec hw
        have hl := Classical.choose_spec (AddSubgroup.mem_map.mp hx.1)
        change emb (projCoords embK (Classical.choose (AddSubgroup.mem_map.mp hx.1))) = w.1
        rw [← hproj, hl.2, hx.2] }
  have hm_eq : ∑ i ∈ embN, m' i = ∑ j ∈ embK, st.m j := by
    have hlt_embN : ∀ i ∈ embN, i.1 < k + 1 := by
      intro i hi; rcases Finset.mem_image.mp hi with ⟨r, _, hri⟩
      have hval := congrArg Fin.val hri; dsimp at hval; have := r.2; omega
    refine Finset.sum_bij (fun i hi => (⟨i.1, hlt_embN i hi⟩ : Fin (k + 1)))
      (fun i hi => (hiff i (hlt_embN i hi)).mp hi)
      (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => by
        have hlt : j.1 < k := by rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩; exact r.2
        exact ⟨⟨j.1, by omega⟩, (hiff ⟨j.1, by omega⟩ j.2).mpr hj, Fin.ext rfl⟩)
      (fun i hi => by
        have hlt := hlt_embN i hi
        simp only [m', hlt, ↓reduceDIte])
  unfold ZdStabState.entropy
  change Real.log ↑(Nat.card ↥((st.L.map emb).map (projCoords embN))) -
      (∑ i ∈ embN, (m' i : ℝ)) * Real.log ↑d =
    Real.log ↑(Nat.card ↥(st.L.map (projCoords embK))) - (∑ j ∈ embK, (st.m j : ℝ)) * Real.log ↑d
  rw [← Nat.card_congr eProj, ← Nat.cast_sum, hm_eq, Nat.cast_sum]

/-- Helper: build the doubled `J - I` stabilizer state (`2(t+1)` visible parties + purifier) over `ZMod N`
and prove that for every `t ≥ 2` and `N ≥ 2`:
1. If `Nat.Coprime t d'` and `t ∣ N` (so `N / gcd(t, N) < N`), it is separated from all `Z_{d'}`
   stabilizer states on `n + 1` systems (`n ≥ 2 * t + 2`) by balanced `LB_t^*`!
2. If `t = d'` (or `d' ∣ t`) and `Nat.gcd t N < N` (e.g., `N = p^(j+1), gcd(d', N) = p^j`), it is
   separated from all `Z_{d'}` stabilizer states on `n + 1` systems (`n ≥ 2 * t + 2`) by balanced `LA_t^*`! -/
private theorem doubled_JI_separation {t N d' n : ℕ} [NeZero N] [NeZero d']
    (ht : 3 ≤ t) (hN : 2 ≤ N) (_hd' : 2 ≤ d') (hn : 2 * (t + 1) ≤ n) :
    (Nat.Coprime t d' → Nat.gcd t N > 1 →
      ∃ st : ZdStabState N (n + 1),
        ∀ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState d' (n + 1)),
          (∀ j, 0 ≤ w j) →
          ¬ (∀ X : Finset (Fin (n + 1)), st.entropy X = ∑ j : Fin k, w j * (sts j).entropy X)) ∧
    (d' ∣ t → Nat.gcd t N < N →
      ∃ st : ZdStabState N (n + 1),
        ∀ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState d' (n + 1)),
          (∀ j, 0 ≤ w j) →
          ¬ (∀ X : Finset (Fin (n + 1)), st.entropy X = ∑ j : Fin k, w j * (sts j).entropy X)) := by
  classical
  let M := t + 1
  let idxA : Fin M → Fin (2 * M) := fun i => ⟨i.1, by omega⟩
  let idxB : Fin M → Fin (2 * M) := fun i => ⟨i.1 + M, by omega⟩
  -- Build the `2M`-element `J - I` subgroup arrangement `Uji` over `Fin M → ZMod N`.
  let Uji : Fin (2 * M) → AddSubgroup (Fin M → ZMod N) := fun r =>
    if h : r.1 < M then jiA t N ⟨r.1, h⟩ else jiB t N ⟨r.1 - M, by omega⟩
  have hUji_A : ∀ i : Fin M, Uji (idxA i) = jiA t N i := fun i => by simp [Uji, idxA, i.2]
  have hUji_B : ∀ i : Fin M, Uji (idxB i) = jiB t N i := fun i => by
    have hnot : ¬ (i.1 + M < M) := by omega
    simp [Uji, idxB, hnot]
  have hExpN : ∀ v : Fin M → ZMod N, N • v = 0 := fun v => by
    funext j; change N • v j = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rcases lemma1_6_subgroup_realize_code hExpN Uji with ⟨mC, C, hC⟩
  rcases lemma4_1_doubled_code hN C with ⟨C2, hC2⟩
  let st0 : ZdStabState N (2 * M + 1) := cssStabState hN C2
  let st : ZdStabState N (n + 1) := padVisStab hn st0
  have hst_vis : ∀ X : Finset (Fin (2 * M)),
      st.entropy (X.image fun r : Fin (2 * M) => (⟨r.1, by omega⟩ : Fin (n + 1))) =
        (subgroupPolymatroid Uji).val X := fun X => by
    rw [padVisStab_entropy hn st0 X, hC2 X, hC X]
  -- Evaluate `jiConfig_eval` once for `Uji`!
  have ht2 : 2 ≤ t := by omega
  have hji := jiConfig_eval (t := t) (N := N) ht2
  -- Helper: no coloops in `Uji`!
  have hno_coloop : ∀ r : Fin (2 * M),
      (subgroupPolymatroid Uji).val Finset.univ - (subgroupPolymatroid Uji).val (Finset.univ.erase r) = 0 := by
    intro r
    have hsub : subsum Uji (Finset.univ.erase r) = subsum Uji Finset.univ := by
      apply le_antisymm (subsum_mono Uji (Finset.erase_subset r Finset.univ))
      refine Finset.sup_le fun s _ => ?_
      by_cases hsr : s = r
      · subst s
        by_cases hrM : r.1 < M
        · let i : Fin M := ⟨r.1, hrM⟩
          have hrA : r = idxA i := Fin.ext rfl
          have hle := hji.2.2.2.2.2.2.2.2.2.2.2.1 i
          have hU_r : Uji r = jiA t N i := by rw [hrA, hUji_A i]
          rw [hU_r]
          refine hle.trans (sup_le ?_ ?_)
          · refine Finset.sup_le fun k hk => ?_
            have hne : idxA k ≠ r := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext (by
              have := congrArg Fin.val h; simpa [idxA, hrA] using this))
            exact (hUji_A k ▸ Finset.le_sup (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) :
              jiA t N k ≤ subsum Uji (Finset.univ.erase r))
          · refine Finset.sup_le fun k _ => ?_
            have hne : idxB k ≠ r := fun h => by
              have := congrArg Fin.val h; simp [idxB] at this; omega
            exact (hUji_B k ▸ Finset.le_sup (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) :
              jiB t N k ≤ subsum Uji (Finset.univ.erase r))
        · let i : Fin M := ⟨r.1 - M, by omega⟩
          have hrB : r = idxB i := Fin.ext (by simp [idxB, i]; omega)
          have hle := hji.2.2.2.2.2.2.2.2.2.2.2.2 i
          have hU_r : Uji r = jiB t N i := by rw [hrB, hUji_B i]
          rw [hU_r]
          refine hle.trans (Finset.sup_le fun k _ => ?_)
          have hne : idxA k ≠ r := fun h => by
            have := congrArg Fin.val h; simp [idxA] at this; omega
          exact (hUji_A k ▸ Finset.le_sup (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) :
            jiA t N k ≤ subsum Uji (Finset.univ.erase r))
      · exact Finset.le_sup (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩)
    simp only [subgroupPolymatroid, hsub, sub_self]
  -- Helper: pull any valid inequality `f` on `Fin (2 * M)` onto `Fin (n + 1)` via `balancedForm f`.
  have hsep_of_form : ∀ (f : (Finset (Fin (2 * M)) → ℝ) →ₗ[ℝ] ℝ),
      (∀ (V : Type) [AddCommGroup V] [Fintype V] (U : Fin (2 * M) → AddSubgroup V),
        (∀ v : V, d' • v = 0) → 0 ≤ f (subgroupPolymatroid U).val) →
      f (subgroupPolymatroid Uji).val < 0 →
      ∀ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState d' (n + 1)),
        (∀ j, 0 ≤ w j) →
        ¬ (∀ X : Finset (Fin (n + 1)), st.entropy X = ∑ j : Fin k, w j * (sts j).entropy X) := by
    intro f hf hneg k w sts hw hcomb
    let emb : Finset (Fin (2 * M)) → Finset (Fin (n + 1)) := fun X =>
      X.image fun r : Fin (2 * M) => (⟨r.1, by omega⟩ : Fin (n + 1))
    -- Every `sts j` satisfies `0 ≤ balancedForm f (fun X => (sts j).entropy (emb X))`!
    have hnn_j : ∀ j : Fin k, 0 ≤ balancedForm f (fun X => (sts j).entropy (emb X)) := by
      intro j
      rcases lemma1_4_stab_lift (sts j) with ⟨V, _, _, U, hExp, hU⟩
      let Usub : Fin (2 * M) → AddSubgroup V := fun r => U ⟨r.1, by omega⟩
      have hcor := cor3_balanced_inequalities f hf
      have hvis : (subgroupPolymatroid Usub).val =
          (fun X => (sts j).entropy (emb X)) + ∑ r : Fin (2 * M), (sts j).entropy {⟨r.1, by omega⟩} • indSet r := by
        ext X
        have hsub : subsum Usub X = subsum U (emb X) := by
          unfold subsum Usub emb; rw [Finset.sup_image]; rfl
        have h1 : (subgroupPolymatroid Usub).val X = (subgroupPolymatroid U).val (emb X) := by
          simp only [subgroupPolymatroid, hsub]
        rw [h1, hU (emb X)]
        unfold liftS ZdStabState.pureEntropy
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indSet]
        have hinj : Function.Injective (fun r : Fin (2 * M) => (⟨r.1, by omega⟩ : Fin (n + 1))) :=
          fun a b h => Fin.ext (by have := congrArg Fin.val h; simpa using this)
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
        congr 1; simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      have hbal_add : ∀ a b : Finset (Fin (2 * M)) → ℝ,
          balancedForm f (a + b) = balancedForm f a + balancedForm f b := by
        intro a b; unfold balancedForm; rw [map_add]
        have hs : ∑ r : Fin (2 * M), f (indSet r) * ((a + b) Finset.univ - (a + b) (Finset.univ.erase r)) =
            (∑ r : Fin (2 * M), f (indSet r) * (a Finset.univ - a (Finset.univ.erase r))) +
            (∑ r : Fin (2 * M), f (indSet r) * (b Finset.univ - b (Finset.univ.erase r))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by simp only [Pi.add_apply]; ring
        rw [hs]; ring
      have hbal_smul : ∀ (c : ℝ) (g : Finset (Fin (2 * M)) → ℝ),
          balancedForm f (c • g) = c * balancedForm f g := by
        intro c g; unfold balancedForm; rw [map_smul, smul_eq_mul, mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hbal_sum0 : ∀ S : Finset (Fin (2 * M)),
          balancedForm f (∑ r ∈ S, (sts j).entropy {⟨r.1, by omega⟩} • indSet r) = 0 := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [balancedForm]
        | @insert a s ha ih => rw [Finset.sum_insert ha, hbal_add, hbal_smul, hcor.1 a, ih]; ring
      have hEq : balancedForm f (subgroupPolymatroid Usub).val =
          balancedForm f (fun X => (sts j).entropy (emb X)) := by
        rw [hvis, hbal_add, hbal_sum0 Finset.univ, add_zero]
      rw [← hEq]; exact hcor.2.1 V Usub hExp
    -- On `st`, `balancedForm f (fun X => st.entropy (emb X)) = f (subgroupPolymatroid Uji).val < 0`!
    have hbal_st : balancedForm f (fun X => st.entropy (emb X)) = f (subgroupPolymatroid Uji).val := by
      have hfn : (fun X => st.entropy (emb X)) = (subgroupPolymatroid Uji).val := funext hst_vis
      rw [hfn]; unfold balancedForm
      simp_rw [hno_coloop, mul_zero, Finset.sum_const_zero, sub_zero]
    -- Linearity of `balancedForm f` over the finite sum `∑ j, w j * ...`:
    have hbal_comb : balancedForm f (fun X => st.entropy (emb X)) =
        ∑ j : Fin k, w j * balancedForm f (fun X => (sts j).entropy (emb X)) := by
      have hfn : (fun X => st.entropy (emb X)) = ∑ j : Fin k, w j • (fun X => (sts j).entropy (emb X)) := by
        ext X; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hcomb (emb X)
      rw [hfn]
      have hgen : ∀ S : Finset (Fin k),
          balancedForm f (∑ j ∈ S, w j • (fun X => (sts j).entropy (emb X))) =
            ∑ j ∈ S, w j * balancedForm f (fun X => (sts j).entropy (emb X)) := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [balancedForm]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          unfold balancedForm at ih ⊢
          rw [map_add, map_smul, smul_eq_mul]
          have hs : ∑ r : Fin (2 * M), f (indSet r) *
              ((w a • (fun X => (sts a).entropy (emb X)) + ∑ j ∈ s, w j • (fun X => (sts j).entropy (emb X))) Finset.univ -
               (w a • (fun X => (sts a).entropy (emb X)) + ∑ j ∈ s, w j • (fun X => (sts j).entropy (emb X))) (Finset.univ.erase r)) =
              w a * (∑ r : Fin (2 * M), f (indSet r) * ((sts a).entropy (emb Finset.univ) - (sts a).entropy (emb (Finset.univ.erase r)))) +
              (∑ r : Fin (2 * M), f (indSet r) *
                ((∑ j ∈ s, w j • (fun X => (sts j).entropy (emb X))) Finset.univ -
                 (∑ j ∈ s, w j • (fun X => (sts j).entropy (emb X))) (Finset.univ.erase r))) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hs]; linarith
      exact hgen Finset.univ
    have hsum_nn : 0 ≤ ∑ j : Fin k, w j * balancedForm f (fun X => (sts j).entropy (emb X)) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hnn_j j)
    linarith
  -- Now construct the exact linear functionals `fLBStar` and `fLAStar` matching `lemma_C2_LB_star_LA_star`!
  let sAall : Finset (Fin (2 * M)) := Finset.univ.image idxA
  let sBall : Finset (Fin (2 * M)) := Finset.univ.image idxB
  let sAne : Fin M → Finset (Fin (2 * M)) := fun i => (Finset.univ.erase i).image idxA
  -- For any `U : Fin (2 * M) → AddSubgroup V`, `subsum U sAall = univ.sup (U ∘ idxA)`, etc.
  have hsubA : ∀ {V : Type} [AddCommGroup V] (U : Fin (2 * M) → AddSubgroup V),
      subsum U sAall = Finset.univ.sup (fun i : Fin M => U (idxA i)) := fun U => by
    unfold subsum sAall; rw [Finset.sup_image]; rfl
  have hsubB : ∀ {V : Type} [AddCommGroup V] (U : Fin (2 * M) → AddSubgroup V),
      subsum U sBall = Finset.univ.sup (fun i : Fin M => U (idxB i)) := fun U => by
    unfold subsum sBall; rw [Finset.sup_image]; rfl
  have hsubAne : ∀ {V : Type} [AddCommGroup V] (U : Fin (2 * M) → AddSubgroup V) (i : Fin M),
      subsum U (sAne i) = (Finset.univ.erase i).sup (fun k : Fin M => U (idxA k)) := fun U i => by
    unfold subsum sAne; rw [Finset.sup_image]; rfl
  have hsubBiAne : ∀ {V : Type} [AddCommGroup V] (U : Fin (2 * M) → AddSubgroup V) (i : Fin M),
      subsum U (insert (idxB i) (sAne i)) =
        U (idxB i) ⊔ (Finset.univ.erase i).sup (fun k : Fin M => U (idxA k)) := fun U i => by
    unfold subsum; rw [Finset.sup_insert]; congr 1; exact hsubAne U i
  have hsubAB : ∀ {V : Type} [AddCommGroup V] (U : Fin (2 * M) → AddSubgroup V) (i : Fin M),
      subsum U ({idxA i, idxB i} : Finset (Fin (2 * M))) = U (idxA i) ⊔ U (idxB i) := fun U i => by
    unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
  have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogBall : subgroupRank (Finset.univ.sup (jiB t N)) =
      ((M : ℝ) : ℝ) * Real.log N - Real.log (Nat.gcd t N) := by
    unfold subgroupRank
    rw [hji.2.2.2.2.1]
    have hg_pos : 0 < Nat.gcd t N := Nat.gcd_pos_of_pos_right t (by omega)
    have hg_dvd : Nat.gcd t N ∣ N := Nat.gcd_dvd_right t N
    have hq_pos : (0 : ℝ) < ((N / Nat.gcd t N : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg_pos)
    have hmul : ((N / Nat.gcd t N : ℕ) : ℝ) * (Nat.gcd t N : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hg_dvd
    have hlog_q : Real.log ((N / Nat.gcd t N : ℕ) : ℝ) = Real.log N - Real.log (Nat.gcd t N) := by
      have h1 := congrArg Real.log hmul
      rw [Real.log_mul hq_pos.ne' (Nat.cast_pos.mpr hg_pos).ne'] at h1; linarith
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hq_pos.ne' (pow_ne_zero t (by positivity)),
        Real.log_pow, hlog_q]
    have hMR : (M : ℝ) = (t : ℝ) + 1 := by exact_mod_cast rfl
    rw [hMR]; ring
  have hlogAall : subgroupRank (Finset.univ.sup (jiA t N)) = (M : ℝ) * Real.log N := by
    unfold subgroupRank
    rw [hji.2.2.2.1, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hlogAi : ∀ i : Fin M, subgroupRank (jiA t N i) = Real.log N := fun i => by
    unfold subgroupRank; rw [hji.1 i]
  have hlogBi : ∀ i : Fin M, subgroupRank (jiB t N i) = Real.log N := fun i => by
    unfold subgroupRank; rw [hji.2.1 i]
  have hlogAB : ∀ i : Fin M, subgroupRank (jiA t N i ⊔ jiB t N i) = 2 * Real.log N := by
    intro i
    have hinf : jiA t N i ⊓ jiB t N i = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hxA, c, h0, hk⟩
      have hne : ∃ j : Fin M, j ≠ i := by
        by_cases hi0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      rcases hne with ⟨j, hj⟩
      have hc0 : c = 0 := by have := hxA j hj; rw [hk j hj] at this; exact this
      funext k; by_cases hki : k = i
      · subst hki; exact h0
      · rw [hk k hki, hc0]; rfl
    have hmod := subgroupRank_modular (jiA t N i) (jiB t N i)
    rw [hinf, subgroupRank_bot, hlogAi i, hlogBi i] at hmod
    linarith
  have hlogBall_le_Aall : subgroupRank (Finset.univ.sup (jiB t N) ⊔ Finset.univ.sup (jiA t N)) =
      subgroupRank (Finset.univ.sup (jiA t N)) := by
    rw [hji.2.2.2.1, sup_top_eq]
  -- Exact `hcapForm`, `δs`, and `θ` helpers matching `lemmaC2_LB_star` & `lemmaC2_LA_star` (`M = t + 1 ≥ 4`).
  let sP : Fin M → Finset (Fin (2 * M)) := fun m => ({idxA m, idxB m} : Finset (Fin (2 * M)))
  let i0 : Fin M := ⟨0, by omega⟩
  let i1 : Fin M := ⟨1, by omega⟩
  let jShift : Fin M → Fin M := fun i => ⟨(i.1 + 1) % M, Nat.mod_lt _ (by omega)⟩
  have hjShift_ne : ∀ i : Fin M, jShift i ≠ i := by
    intro i h
    have hval := congrArg Fin.val h
    dsimp only [jShift] at hval
    have hiM : i.1 < M := i.2
    by_cases hlt : i.1 + 1 < M
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have heq : i.1 + 1 = M := by omega
      rw [heq, Nat.mod_self] at hval; omega
  have hsubP : ∀ {V : Type} [AddCommGroup V] (U : Fin (2 * M) → AddSubgroup V) (m : Fin M),
      subsum U (sP m) = U (idxA m) ⊔ U (idxB m) := fun U m => hsubAB U m
  have hsub_u : ∀ {V : Type} [AddCommGroup V] (U : Fin (2 * M) → AddSubgroup V) (S1 S2 : Finset (Fin (2 * M))),
      subsum U (S1 ∪ S2) = subsum U S1 ⊔ subsum U S2 := fun U S1 S2 => by
    unfold subsum; exact Finset.sup_union
  let hcapForm (h : Finset (Fin (2 * M)) → ℝ) : ℝ :=
    h (sP i0) + h (sP i1) - h (sP i0 ∪ sP i1) +
      ∑ k ∈ (Finset.univ.erase i0).erase i1,
        (h (sP k) - h (sP i0 ∪ sP k) - h (sP i1 ∪ sP k) + h (sP i0 ∪ sP i1 ∪ sP k))
  have hhcap_eq : ∀ {V : Type} [AddCommGroup V] [Fintype V] (U : Fin (2 * M) → AddSubgroup V),
      hcapForm (subgroupPolymatroid U).val = hcapDerived ht2 (fun m => U (idxA m) ⊔ U (idxB m)) := by
    intro V _ _ U
    unfold hcapForm hcapDerived
    simp only [subgroupPolymatroid, hsub_u, hsubP]; rfl
  -- Exact membership & intersection characterizations of `P m = jiA t N m ⊔ jiB t N m` on `Uji` (`M ≥ 4`).
  let Pji : Fin M → AddSubgroup (Fin M → ZMod N) := fun m => jiA t N m ⊔ jiB t N m
  have hC_le_Pji : ∀ m : Fin M, jiC t N ≤ Pji m := by
    intro m x ⟨c, hx⟩
    have hEq : x = Pi.single m c + (fun r => if r = m then (0 : ZMod N) else c) := by
      funext r; by_cases hr : r = m
      · subst hr; simp [hx r]
      · simp [hr, hx r]
    rw [hEq]
    exact AddSubgroup.add_mem_sup (fun r hr => Pi.single_eq_of_ne hr _) ⟨c, by simp, fun r hr => by simp [hr]⟩
  have hPji_mem : ∀ (m : Fin M) (x : Fin M → ZMod N),
      x ∈ Pji m ↔ ∃ c : ZMod N, ∀ r, r ≠ m → x r = c := by
    intro m x
    constructor
    · intro hx
      rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, ⟨c, _, hbr⟩, rfl⟩
      exact ⟨c, fun r hr => by simp [ha r hr, hbr r hr]⟩
    · rintro ⟨c, hx⟩
      have hEq : x = Pi.single m (x m) + (fun r => if r = m then (0 : ZMod N) else c) := by
        funext r; by_cases hr : r = m
        · subst hr; simp
        · simp [hr, hx r hr]
      rw [hEq]
      exact AddSubgroup.add_mem_sup (fun r hr => Pi.single_eq_of_ne hr _) ⟨c, by simp, fun r hr => by simp [hr]⟩
  have hPji_inf2 : ∀ {m1 m2 : Fin M}, m1 ≠ m2 → Pji m1 ⊓ Pji m2 = jiC t N := by
    intro m1 m2 hne
    apply le_antisymm _ (le_inf (hC_le_Pji m1) (hC_le_Pji m2))
    rintro x ⟨h1, h2⟩
    rcases (hPji_mem m1 x).mp h1 with ⟨c1, hc1⟩
    rcases (hPji_mem m2 x).mp h2 with ⟨c2, hc2⟩
    -- Pick a third coordinate `m3 ∉ {m1, m2}` (`M ≥ 4`).
    have hex3 : ∃ m3 : Fin M, m3 ≠ m1 ∧ m3 ≠ m2 := by
      let cands : Finset (Fin M) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
      have hcard3 : cands.card = 3 := by
        have h12 : (⟨1, by omega⟩ : Fin M) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [cands, h12]
      have hlt : ({m1, m2} : Finset (Fin M)).card < cands.card := by
        have hle : ({m1, m2} : Finset (Fin M)).card ≤ 2 := Finset.card_le_two
        omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨m3, _, hm3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm3
      exact ⟨m3, hm3.1, hm3.2⟩
    rcases hex3 with ⟨m3, hm31, hm32⟩
    have hceq : c1 = c2 := by rw [← hc1 m3 hm31, hc2 m3 hm32]
    refine ⟨c1, fun r => ?_⟩
    by_cases hr1 : r = m1
    · rw [hc2 r (hr1 ▸ hne), hceq]
    · exact hc1 r hr1
  have hlogC : subgroupRank (jiC t N) = Real.log N := by unfold subgroupRank; rw [hji.2.2.1]
  have hlogP2 : ∀ {m1 m2 : Fin M}, m1 ≠ m2 → subgroupRank (Pji m1 ⊔ Pji m2) = 3 * Real.log N := by
    intro m1 m2 hne
    have hmod := subgroupRank_modular (Pji m1) (Pji m2)
    rw [hPji_inf2 hne, hlogC, hlogAB m1, hlogAB m2] at hmod
    linarith
  have hlogP3 : ∀ {k : Fin M}, k ≠ i0 → k ≠ i1 →
      subgroupRank (Pji i0 ⊔ Pji i1 ⊔ Pji k) = 4 * Real.log N := by
    intro k hk0 hk1
    have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
    have hinf3 : (Pji i0 ⊔ Pji i1) ⊓ Pji k = jiC t N := by
      apply le_antisymm _ (le_inf ((hC_le_Pji i0).trans le_sup_left) (hC_le_Pji k))
      rintro x ⟨h01x, hkx⟩
      rcases AddSubgroup.mem_sup.mp h01x with ⟨x0, hx0, x1, hx1, rfl⟩
      rcases (hPji_mem i0 x0).mp hx0 with ⟨c0, hc0⟩
      rcases (hPji_mem i1 x1).mp hx1 with ⟨c1, hc1⟩
      rcases (hPji_mem k (x0 + x1)).mp hkx with ⟨ck, hck⟩
      -- Pick a fourth coordinate `m4 ∉ {i0, i1, k}` (`M ≥ 4`).
      have hex4 : ∃ m4 : Fin M, m4 ≠ i0 ∧ m4 ≠ i1 ∧ m4 ≠ k := by
        let cands : Finset (Fin M) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
        have h12' : (⟨1, by omega⟩ : Fin M) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h13' : (⟨1, by omega⟩ : Fin M) ≠ ⟨3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h23' : (⟨2, by omega⟩ : Fin M) ≠ ⟨3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hcard4 : cands.card = 4 := by simp [cands, h12', h13', h23']
        have hle3 : ({i0, i1, k} : Finset (Fin M)).card ≤ 3 := by
          calc ({i0, i1, k} : Finset (Fin M)).card
              ≤ ({i1, k} : Finset (Fin M)).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        have hlt : ({i0, i1, k} : Finset (Fin M)).card < cands.card := by omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨m4, _, hm4⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm4
        exact ⟨m4, hm4.1, hm4.2.1, hm4.2.2⟩
      rcases hex4 with ⟨m4, hm40, hm41, hm4k⟩
      have hck_eq : c0 + c1 = ck := by
        have h1 := hck m4 hm4k
        simp only [Pi.add_apply, hc0 m4 hm40, hc1 m4 hm41] at h1
        exact h1
      refine ⟨ck, fun r => ?_⟩
      by_cases hrk : r = k
      · subst r; simp only [Pi.add_apply, hc0 k hk0, hc1 k hk1]; exact hck_eq
      · exact hck r hrk
    have hmod := subgroupRank_modular (Pji i0 ⊔ Pji i1) (Pji k)
    rw [hinf3, hlogC, hlogP2 h01, hlogAB k] at hmod
    linarith
  have hhcap_Uji : hcapDerived ht2 Pji = Real.log N := by
    unfold hcapDerived
    have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
    have hsum0 : ∑ k ∈ (Finset.univ.erase i0).erase i1,
        (subgroupRank (Pji k) - subgroupRank (Pji i0 ⊔ Pji k) - subgroupRank (Pji i1 ⊔ Pji k) +
          subgroupRank (Pji i0 ⊔ Pji i1 ⊔ Pji k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [hlogAB k, hlogP2 hk0.symm, hlogP2 hk1.symm, hlogP3 hk0 hk1]; ring
    change subgroupRank (Pji i0) + subgroupRank (Pji i1) - subgroupRank (Pji i0 ⊔ Pji i1) +
        ∑ k ∈ (Finset.univ.erase i0).erase i1, _ = Real.log N
    rw [hsum0, hlogAB i0, hlogAB i1, hlogP2 h01]; ring
  have hPji_inf_Bi : ∀ i : Fin M, Pji (jShift i) ⊓ jiB t N i = ⊥ := by
    intro i
    rw [eq_bot_iff]
    rintro x ⟨hP, c, hxi0, hxk⟩
    rcases (hPji_mem (jShift i) x).mp hP with ⟨c', hc'⟩
    have hne : jShift i ≠ i := hjShift_ne i
    have hex3 : ∃ m3 : Fin M, m3 ≠ i ∧ m3 ≠ jShift i := by
      let cands : Finset (Fin M) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
      have h12' : (⟨1, by omega⟩ : Fin M) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hcard3 : cands.card = 3 := by simp [cands, h12']
      have hlt : ({i, jShift i} : Finset (Fin M)).card < cands.card := by
        have hle := Finset.card_le_two (a := i) (b := jShift i); omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨m3, _, hm3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm3
      exact ⟨m3, hm3.1, hm3.2⟩
    rcases hex3 with ⟨m3, hm3i, hm3j⟩
    have hc'0 : c' = 0 := by rw [← hc' i hne.symm, hxi0]
    have hc0 : c = 0 := by rw [← hxk m3 hm3i, hc' m3 hm3j, hc'0]
    funext r; by_cases hri : r = i
    · subst hri; exact hxi0
    · rw [hxk r hri, hc0]; rfl
  have hAi_inf_Pji : ∀ i : Fin M, jiA t N i ⊓ Pji (jShift i) = ⊥ := by
    intro i
    rw [eq_bot_iff]
    rintro x ⟨hA, hP⟩
    rcases (hPji_mem (jShift i) x).mp hP with ⟨c', hc'⟩
    have hne : jShift i ≠ i := hjShift_ne i
    have hex3 : ∃ m3 : Fin M, m3 ≠ i ∧ m3 ≠ jShift i := by
      let cands : Finset (Fin M) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
      have h12' : (⟨1, by omega⟩ : Fin M) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hcard3 : cands.card = 3 := by simp [cands, h12']
      have hlt : ({i, jShift i} : Finset (Fin M)).card < cands.card := by
        have hle := Finset.card_le_two (a := i) (b := jShift i); omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨m3, _, hm3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm3
      exact ⟨m3, hm3.1, hm3.2⟩
    rcases hex3 with ⟨m3, hm3i, hm3j⟩
    have hc'0 : c' = 0 := by rw [← hc' m3 hm3j, hA m3 hm3i]
    funext r; by_cases hri : r = i
    · subst hri; rw [hc' r hne.symm, hc'0]; rfl
    · exact hA r hri
  have hlogAne : ∀ i : Fin M, subgroupRank ((Finset.univ.erase i).sup (jiA t N)) = ((M : ℝ) - 1) * Real.log N := by
    intro i
    have hAne_inf : jiA t N i ⊓ (Finset.univ.erase i).sup (jiA t N) = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨h1, h2⟩
      have hle : (Finset.univ.erase i).sup (jiA t N) ≤
          ({ carrier := {y : Fin M → ZMod N | y i = 0}, zero_mem' := rfl,
             add_mem' := fun {a b} ha hb => by
               change a i + b i = 0
               rw [show a i = 0 from ha, show b i = 0 from hb, add_zero],
             neg_mem' := fun {a} ha => by
               change -a i = 0
               rw [show a i = 0 from ha, neg_zero] } : AddSubgroup _) :=
        Finset.sup_le fun k hk y hy => hy i (Finset.mem_erase.mp hk).1.symm
      have hxi0 : x i = 0 := hle h2
      funext r; by_cases hr : r = i
      · subst hr; exact hxi0
      · exact h1 r hr
    have hAne_sup : jiA t N i ⊔ (Finset.univ.erase i).sup (jiA t N) = Finset.univ.sup (jiA t N) := by
      have hins : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
      conv_rhs => rw [← hins, Finset.sup_insert]
    have hmod := subgroupRank_modular (jiA t N i) ((Finset.univ.erase i).sup (jiA t N))
    rw [hAne_sup, hAne_inf, subgroupRank_bot, hlogAall, hlogAi i] at hmod
    linarith
  have hlogAall_sup_Bi : ∀ i : Fin M, subgroupRank (Finset.univ.sup (jiA t N) ⊔ jiB t N i) = (M : ℝ) * Real.log N := by
    intro i; rw [hji.2.2.2.1, top_sup_eq, ← hji.2.2.2.1, hlogAall]
  have hlogAne_sup_Bi : ∀ i : Fin M, subgroupRank ((Finset.univ.erase i).sup (jiA t N) ⊔ jiB t N i) = ((M : ℝ) - 1) * Real.log N := by
    intro i
    have hζi := hji.2.2.2.2.2.2.2.2.2.1 i
    rw [sup_comm]
    linarith [hlogAne i]
  constructor
  · -- Part 1 (`LB_t^*`): `Nat.Coprime t d'`, `1 < Nat.gcd t N`.
    intro hcop hgcd_gt1
    refine ⟨st, ?_⟩
    let fLBStar : (Finset (Fin (2 * M)) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun h =>
          let α := (∑ i : Fin M, h {idxA i}) - h sAall
          let γs := h (sAall ∪ sBall) - h sAall
          let ζ := fun i : Fin M => h (insert (idxB i) (sAne i)) - h (sAne i)
          let δs := fun i : Fin M =>
            (h (sP (jShift i)) + h {idxB i} - h (sP (jShift i) ∪ {idxB i})) +
            ((h (sP i) - h {idxB i}) - (h (sAall ∪ {idxB i}) - h (sAne i ∪ {idxB i})))
          h sBall + (M : ℝ) * (γs + (M : ℝ) * α + ∑ i : Fin M, (δs i + ζ i)) - (M : ℝ) * hcapForm h
        map_add' := fun f1 f2 => by
          dsimp only [hcapForm]
          simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
        map_smul' := fun c f => by
          dsimp only [hcapForm]
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          simp only [← Finset.mul_sum]
          ring }
    have hfB : ∀ (V : Type) [AddCommGroup V] [Fintype V] (U : Fin (2 * M) → AddSubgroup V),
        (∀ v : V, d' • v = 0) → 0 ≤ fLBStar (subgroupPolymatroid U).val := by
      intro V _ _ U hExp
      have ht_inj : Function.Injective (fun v : V => t • v) := by
        intro v1 v2 h
        dsimp only at h
        suffices v1 - v2 = 0 from sub_eq_zero.mp this
        set x := v1 - v2
        have hx1 : t • x = 0 := by rw [smul_sub, h, sub_self]
        have hx2 : d' • x = 0 := hExp x
        have hord : addOrderOf x ∣ Nat.gcd t d' :=
          Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hx1) (addOrderOf_dvd_of_nsmul_eq_zero hx2)
        rw [hcop.gcd_eq_one, Nat.dvd_one] at hord
        exact AddMonoid.addOrderOf_eq_one_iff.mp hord
      have hC2 := lemmaC2_LB_star ht2 ht_inj (fun i => U (idxA i)) (fun i => U (idxB i)) jShift
      dsimp only at hC2
      change 0 ≤ _
      simp only [fLBStar, LinearMap.coe_mk, AddHom.coe_mk, hhcap_eq]
      simp only [subgroupPolymatroid, subsum_singleton, hsub_u, hsubA, hsubB, hsubAne, hsubBiAne, hsubP]
      linarith
    have hnegB : fLBStar (subgroupPolymatroid Uji).val < 0 := by
      have hEval : fLBStar (subgroupPolymatroid Uji).val = -Real.log (Nat.gcd t N) := by
        simp only [fLBStar, LinearMap.coe_mk, AddHom.coe_mk, hhcap_eq]
        simp only [subgroupPolymatroid, subsum_singleton, hsub_u, hsubA, hsubB, hsubAne, hsubBiAne, hsubP,
          hUji_A, hUji_B]
        have hα0 := hji.2.2.2.2.2.1
        have hζ0 := hji.2.2.2.2.2.2.2.2.2.1
        have hδ0 : ∀ i : Fin M,
            (subgroupRank (Pji (jShift i)) + subgroupRank (jiB t N i) - subgroupRank (Pji (jShift i) ⊔ jiB t N i)) +
            ((subgroupRank (Pji i) - subgroupRank (jiB t N i)) -
              (subgroupRank (Finset.univ.sup (jiA t N) ⊔ jiB t N i) -
                subgroupRank ((Finset.univ.erase i).sup (jiA t N) ⊔ jiB t N i))) = 0 := by
          intro i
          have hm1 := subgroupRank_modular (Pji (jShift i)) (jiB t N i)
          rw [hPji_inf_Bi i, subgroupRank_bot] at hm1
          have h1 : subgroupRank (Pji (jShift i)) + subgroupRank (jiB t N i) -
              subgroupRank (Pji (jShift i) ⊔ jiB t N i) = 0 := by linarith
          rw [h1, hlogAB i, hlogBi i, hlogAall_sup_Bi i, hlogAne_sup_Bi i]; ring
        have hγ0 : subgroupRank (Finset.univ.sup (jiA t N) ⊔ Finset.univ.sup (jiB t N)) -
            subgroupRank (Finset.univ.sup (jiA t N)) = 0 := by
          rw [sup_comm, hlogBall_le_Aall, sub_self]
        change subgroupRank (Finset.univ.sup (jiB t N)) +
            (M : ℝ) * ((subgroupRank (Finset.univ.sup (jiA t N) ⊔ Finset.univ.sup (jiB t N)) -
              subgroupRank (Finset.univ.sup (jiA t N))) +
              (M : ℝ) * ((∑ i : Fin M, subgroupRank (jiA t N i)) - subgroupRank (Finset.univ.sup (jiA t N))) +
              ∑ i : Fin M, (((subgroupRank (Pji (jShift i)) + subgroupRank (jiB t N i) -
                subgroupRank (Pji (jShift i) ⊔ jiB t N i)) +
                ((subgroupRank (Pji i) - subgroupRank (jiB t N i)) -
                  (subgroupRank (Finset.univ.sup (jiA t N) ⊔ jiB t N i) -
                    subgroupRank ((Finset.univ.erase i).sup (jiA t N) ⊔ jiB t N i)))) +
                (subgroupRank (jiB t N i ⊔ (Finset.univ.erase i).sup (jiA t N)) -
                  subgroupRank ((Finset.univ.erase i).sup (jiA t N))))) -
            (M : ℝ) * hcapDerived ht2 Pji = -Real.log (Nat.gcd t N)
        rw [hγ0, hα0, hhcap_Uji, hlogBall]
        simp_rw [hδ0, hζ0]
        simp
      rw [hEval]
      have hgt : (1 : ℝ) < (Nat.gcd t N : ℝ) := by exact_mod_cast hgcd_gt1
      linarith [Real.log_pos hgt]
    exact hsep_of_form fLBStar hfB hnegB
  · -- Part 2 (`LA_t^*`): `d' ∣ t`, `Nat.gcd t N < N`.
    intro hdvd hgcd_lt
    refine ⟨st, ?_⟩
    let fLAStar : (Finset (Fin (2 * M)) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun h =>
          let α := (∑ i : Fin M, h {idxA i}) - h sAall
          let γs := h (sAall ∪ sBall) - h sAall
          let ζ := fun i : Fin M => h (insert (idxB i) (sAne i)) - h (sAne i)
          let θ := fun i : Fin M => h {idxA i} + h (sP (jShift i)) - h ({idxA i} ∪ sP (jShift i))
          (∑ i : Fin M, (h (sP i) - h {idxA i})) - hcapForm h +
            (∑ i : Fin M, θ i) + (M : ℝ) * α + (M : ℝ) * γs + (∑ i : Fin M, ζ i) - h sBall
        map_add' := fun f1 f2 => by
          dsimp only [hcapForm]
          simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
        map_smul' := fun c f => by
          dsimp only [hcapForm]
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          simp only [← Finset.mul_sum]
          ring }
    have hfA : ∀ (V : Type) [AddCommGroup V] [Fintype V] (U : Fin (2 * M) → AddSubgroup V),
        (∀ v : V, d' • v = 0) → 0 ≤ fLAStar (subgroupPolymatroid U).val := by
      intro V _ _ U hExp
      have ht_exp : ∀ v : V, t • v = 0 := fun v => by
        rcases hdvd with ⟨q, rfl⟩
        rw [mul_comm, mul_nsmul', hExp v, smul_zero]
      have hC2 := lemmaC2_LA_star ht2 ht_exp (fun i => U (idxA i)) (fun i => U (idxB i)) jShift
      dsimp only at hC2
      change 0 ≤ _
      simp only [fLAStar, LinearMap.coe_mk, AddHom.coe_mk, hhcap_eq]
      simp only [subgroupPolymatroid, subsum_singleton, hsub_u, hsubA, hsubB, hsubAne, hsubBiAne, hsubP]
      linarith
    have hnegA : fLAStar (subgroupPolymatroid Uji).val < 0 := by
      have hEval : fLAStar (subgroupPolymatroid Uji).val = -(Real.log N - Real.log (Nat.gcd t N)) := by
        simp only [fLAStar, LinearMap.coe_mk, AddHom.coe_mk, hhcap_eq]
        simp only [subgroupPolymatroid, subsum_singleton, hsub_u, hsubA, hsubB, hsubAne, hsubBiAne, hsubP,
          hUji_A, hUji_B]
        have hα0 := hji.2.2.2.2.2.1
        have hζ0 := hji.2.2.2.2.2.2.2.2.2.1
        have hγ0 : subgroupRank (Finset.univ.sup (jiA t N) ⊔ Finset.univ.sup (jiB t N)) -
            subgroupRank (Finset.univ.sup (jiA t N)) = 0 := by
          rw [sup_comm, hlogBall_le_Aall, sub_self]
        have hθ0 : ∀ i : Fin M,
            subgroupRank (jiA t N i) + subgroupRank (Pji (jShift i)) -
              subgroupRank (jiA t N i ⊔ Pji (jShift i)) = 0 := by
          intro i
          have hm1 := subgroupRank_modular (jiA t N i) (Pji (jShift i))
          rw [hAi_inf_Pji i, subgroupRank_bot] at hm1
          linarith
        have hsumPA : ∑ i : Fin M, (subgroupRank (Pji i) - subgroupRank (jiA t N i)) = (M : ℝ) * Real.log N := by
          have h1 : ∀ i : Fin M, subgroupRank (Pji i) - subgroupRank (jiA t N i) = Real.log N := fun i => by
            rw [hlogAB i, hlogAi i]; ring
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change (∑ i : Fin M, (subgroupRank (Pji i) - subgroupRank (jiA t N i))) - hcapDerived ht2 Pji +
            (∑ i : Fin M, (subgroupRank (jiA t N i) + subgroupRank (Pji (jShift i)) -
              subgroupRank (jiA t N i ⊔ Pji (jShift i)))) +
            (M : ℝ) * ((∑ i : Fin M, subgroupRank (jiA t N i)) - subgroupRank (Finset.univ.sup (jiA t N))) +
            (M : ℝ) * (subgroupRank (Finset.univ.sup (jiA t N) ⊔ Finset.univ.sup (jiB t N)) -
              subgroupRank (Finset.univ.sup (jiA t N))) +
            (∑ i : Fin M, (subgroupRank (jiB t N i ⊔ (Finset.univ.erase i).sup (jiA t N)) -
              subgroupRank ((Finset.univ.erase i).sup (jiA t N)))) -
            subgroupRank (Finset.univ.sup (jiB t N)) = _
        rw [hsumPA, hhcap_Uji, hα0, hγ0, hlogBall]
        simp_rw [hθ0, hζ0]
        simp
      rw [hEval]
      have hg_pos : (0 : ℝ) < (Nat.gcd t N : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right t (by omega))
      have hlt_R : (Nat.gcd t N : ℝ) < (N : ℝ) := by exact_mod_cast hgcd_lt
      have hlog_lt : Real.log (Nat.gcd t N) < Real.log N := Real.log_lt_log hg_pos hlt_R
      linarith
    exact hsep_of_form fLAStar hfA hnegA

/-- Helper: the `t = 2` cube state over `ZMod N` (`8 = 7 + 1` systems) padded to `n + 1` systems (`7 ≤ n`)
is separated from `Stab_n(Z_{d'})` when:
- `(1)` `N = 2` and `Odd d'` (via pulled-back `LB_2` on the contraction at `O = 0`), OR
- `(2)` `N = 4` and `d' = 2` (via pulled-back `LA_2` on the contraction at `O = 0`). -/
private theorem cube_t2_separation {d' n : ℕ} [NeZero d'] (hn : 7 ≤ n) :
    (Odd d' →
      ∃ st : ZdStabState 2 (n + 1),
        ∀ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState d' (n + 1)),
          (∀ j, 0 ≤ w j) →
          ¬ (∀ X : Finset (Fin (n + 1)), st.entropy X = ∑ j : Fin k, w j * (sts j).entropy X)) ∧
    (d' = 2 →
      ∃ st : ZdStabState 4 (n + 1),
        ∀ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState d' (n + 1)),
          (∀ j, 0 ≤ w j) →
          ¬ (∀ X : Finset (Fin (n + 1)), st.entropy X = ∑ j : Fin k, w j * (sts j).entropy X)) := by
  classical
  let emb8 : Finset (Fin 8) → Finset (Fin (n + 1)) := fun X =>
    X.image fun i : Fin 8 => (⟨i.1, by omega⟩ : Fin (n + 1))
  have hpad8 : ∀ {N : ℕ} [NeZero N] (st8 : ZdStabState N 8) (X : Finset (Fin 8)),
      (padZdStabState (by omega : 8 ≤ n + 1) st8).entropy (emb8 X) = st8.entropy X := by
    intro N _ st8 X
    let m' : Fin (n + 1) → ℕ := fun i => if h : i.1 < 8 then st8.m ⟨i.1, h⟩ else 0
    let emb : ZdPhase N st8.m →+ ZdPhase N m' :=
      { toFun := fun v i =>
          if h : i.1 < 8 then
            (fun r => (v ⟨i.1, h⟩).1 ⟨r.1, by simpa [m', h] using r.2⟩,
             fun r => (v ⟨i.1, h⟩).2 ⟨r.1, by simpa [m', h] using r.2⟩)
          else (fun r => False.elim (by simpa [m', h] using r.2),
                fun r => False.elim (by simpa [m', h] using r.2))
        map_zero' := by
          funext i; by_cases h : i.1 < 8
          · apply Prod.ext <;> funext r <;> simp [h]
          · apply Prod.ext <;> funext r <;> exact False.elim (by simpa [m', h] using r.2)
        map_add' := fun u v => by
          funext i; by_cases h : i.1 < 8
          · apply Prod.ext <;> funext r <;> simp [h]
          · apply Prod.ext <;> funext r <;> exact False.elim (by simpa [m', h] using r.2) }
    have hemb_inj : Function.Injective emb := by
      intro u v h; funext j
      have h1 := congrFun h ⟨j.1, by omega⟩
      apply Prod.ext <;> funext r
      · have h1' := congrFun (congrArg Prod.fst h1) ⟨r.1, by simp [m', j.2, r.2]⟩
        simpa [emb, j.2] using h1'
      · have h2' := congrFun (congrArg Prod.snd h1) ⟨r.1, by simp [m', j.2, r.2]⟩
        simpa [emb, j.2] using h2'
    have hiff : ∀ (i : Fin (n + 1)) (hi : i.1 < 8), i ∈ emb8 X ↔ (⟨i.1, hi⟩ : Fin 8) ∈ X := by
      intro i hi; simp only [emb8, Finset.mem_image]
      exact ⟨fun ⟨r, hr, hri⟩ => (Fin.ext (by have := congrArg Fin.val hri; simpa using this) : r = ⟨i.1, hi⟩) ▸ hr,
             fun h => ⟨⟨i.1, hi⟩, h, Fin.ext rfl⟩⟩
    have hproj : ∀ v, projCoords (emb8 X) (emb v) = emb (projCoords X v) := by
      intro v; funext i
      by_cases hi : i.1 < 8
      · by_cases hm : (⟨i.1, hi⟩ : Fin 8) ∈ X
        · apply Prod.ext <;> funext r <;> simp [projCoords, emb, hi, hm, (hiff i hi).mpr hm]
        · have hnot : i ∉ emb8 X := fun h => hm ((hiff i hi).mp h)
          apply Prod.ext <;> funext r <;> simp [projCoords, emb, hi, hm, hnot]
      · apply Prod.ext <;> funext r <;> exact False.elim (by simpa [m', hi] using r.2)
    have eProj : ↥(st8.L.map (projCoords X)) ≃ ↥((st8.L.map emb).map (projCoords (emb8 X))) :=
      { toFun := fun v => ⟨emb v.1, by
          rcases AddSubgroup.mem_map.mp v.2 with ⟨l, hl, hlv⟩
          exact AddSubgroup.mem_map.mpr ⟨emb l, AddSubgroup.mem_map.mpr ⟨l, hl, rfl⟩, by rw [hproj l, hlv]⟩⟩
        invFun := fun w =>
          have hw := AddSubgroup.mem_map.mp w.2
          let x := Classical.choose hw
          have hx := Classical.choose_spec hw
          have hl_ex := AddSubgroup.mem_map.mp hx.1
          let l := Classical.choose hl_ex
          have hl := Classical.choose_spec hl_ex
          ⟨projCoords X l, AddSubgroup.mem_map.mpr ⟨l, hl.1, rfl⟩⟩
        left_inv := fun v => by
          apply Subtype.ext
          have hmem : ∃ x ∈ st8.L.map emb, projCoords (emb8 X) x = emb v.1 := by
            rcases AddSubgroup.mem_map.mp v.2 with ⟨l, hl, hlv⟩
            exact ⟨emb l, AddSubgroup.mem_map.mpr ⟨l, hl, rfl⟩, by rw [hproj l, hlv]⟩
          have hx := Classical.choose_spec hmem
          have hl := Classical.choose_spec (AddSubgroup.mem_map.mp hx.1)
          apply hemb_inj; rw [← hproj, hl.2, hx.2]
        right_inv := fun w => by
          apply Subtype.ext
          have hw := AddSubgroup.mem_map.mp w.2
          have hx := Classical.choose_spec hw
          have hl := Classical.choose_spec (AddSubgroup.mem_map.mp hx.1)
          change emb (projCoords X (Classical.choose (AddSubgroup.mem_map.mp hx.1))) = w.1
          rw [← hproj, hl.2, hx.2] }
    have hm : ∑ i ∈ emb8 X, m' i = ∑ j ∈ X, st8.m j := by
      refine Finset.sum_bij (fun i hi => (⟨i.1, by rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩; exact r.2⟩ : Fin 8))
        (fun i hi => by
          have hlt : i.1 < 8 := by rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩; exact r.2
          exact (hiff i hlt).mp hi)
        (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.1, by omega⟩, (hiff ⟨j.1, by omega⟩ j.2).mpr hj, Fin.ext rfl⟩)
        (fun i hi => by
          have hlt : i.1 < 8 := by rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩; exact r.2
          simp only [m', hlt, ↓reduceDIte])
    unfold ZdStabState.entropy
    change Real.log ↑(Nat.card ↥((st8.L.map emb).map (projCoords (emb8 X)))) -
        (∑ i ∈ emb8 X, (m' i : ℝ)) * Real.log ↑N =
      Real.log ↑(Nat.card ↥(st8.L.map (projCoords X))) - (∑ j ∈ X, (st8.m j : ℝ)) * Real.log ↑N
    rw [← Nat.card_congr eProj, ← Nat.cast_sum, hm, Nat.cast_sum]
  let hCtr : (Finset (Fin 8) → ℝ) → (Finset (Fin 7) → ℝ) := fun h Y =>
    h (insert (0 : Fin 8) (Y.image Fin.succ)) - h {0}
  have hL8_sub : ∀ (st' : ZdStabState d' (n + 1)),
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Fintype V) (U7 : Fin 7 → AddSubgroup V),
        (∀ v : V, d' • v = 0) ∧
        ∀ Y : Finset (Fin 7),
          hCtr (fun X => st'.entropy (emb8 X) + ∑ i ∈ X, st'.entropy {⟨i.1, by omega⟩}) Y =
            (subgroupPolymatroid U7).val Y := by
    intro st'
    rcases lemma1_4_stab_lift st' with ⟨V, _, _, U, hExp, hU⟩
    let U8 : Fin 8 → AddSubgroup V := fun i => U ⟨i.1, by omega⟩
    let _ : Fintype (V ⧸ U8 0) := Fintype.ofFinite _
    let U7 : Fin 7 → AddSubgroup (V ⧸ U8 0) := fun j => (U8 j.succ).map (QuotientAddGroup.mk' (U8 0))
    refine ⟨V ⧸ U8 0, inferInstance, Fintype.ofFinite _, U7, fun x => ?_, fun Y => ?_⟩
    · rcases QuotientAddGroup.mk'_surjective (U8 0) x with ⟨v, rfl⟩
      rw [← map_nsmul, hExp v, map_zero]
    · have hU8_eq : ∀ X : Finset (Fin 8),
          (subgroupPolymatroid U8).val X = st'.entropy (emb8 X) + ∑ i ∈ X, st'.entropy {⟨i.1, by omega⟩} := by
        intro X
        have hsub : subsum U8 X = subsum U (emb8 X) := by unfold subsum U8 emb8; rw [Finset.sup_image]; rfl
        have h1 : (subgroupPolymatroid U8).val X = (subgroupPolymatroid U).val (emb8 X) := by
          simp only [subgroupPolymatroid, hsub]
        rw [h1, hU (emb8 X)]
        unfold liftS ZdStabState.pureEntropy emb8
        have hinj : Function.Injective (fun i : Fin 8 => (⟨i.1, by omega⟩ : Fin (n + 1))) :=
          fun a b h => Fin.ext (by have := congrArg Fin.val h; simpa using this)
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      have hctr := subgroup_contract_rank U8 Y
      simp only [hCtr, ← hU8_eq]
      exact hctr.symm
  have hcube_ctr : ∀ (N : ℕ) [NeZero N] (hN : 2 ≤ N),
      let st8 := genCubeCSSState 2 N hN
      let sw := padZdStabState (by omega : 8 ≤ n + 1) st8
      let Uji7 : Fin 7 → AddSubgroup (Fin 3 → ZMod N) :=
        ![jiA 2 N 0, jiA 2 N 1, jiA 2 N 2, jiB 2 N 0, jiB 2 N 1, jiB 2 N 2, jiC 2 N]
      ∀ Y : Finset (Fin 7),
        hCtr (fun X => sw.entropy (emb8 X) + ∑ i ∈ X, sw.entropy {⟨i.1, by omega⟩}) Y =
          2 * (subgroupPolymatroid Uji7).val Y := by
    intro N _ hN st8 sw Uji7 Y
    have hsd := lemma4_2_cube_selfdual (t := 2) (N := N) (le_refl 2) hN (by simp)
    have hL8 : ∀ X : Finset (Fin 8),
        sw.entropy (emb8 X) + ∑ i ∈ X, sw.entropy {⟨i.1, by omega⟩} = 2 * codeRank (genCubeCode 2 N) X := by
      intro X
      have h1 : sw.entropy (emb8 X) = st8.entropy X := hpad8 st8 X
      have h2 : ∑ i ∈ X, sw.entropy {⟨i.1, by omega⟩} = ∑ i ∈ X, st8.entropy {i} :=
        Finset.sum_congr rfl fun i _ => by
          have hs : emb8 {i} = {⟨i.1, by omega⟩} := by simp [emb8]
          rw [← hs]; exact hpad8 st8 {i}
      rw [h1, h2]
      exact hsd.2.2.2.1 X
    let U8 : Fin 8 → AddSubgroup (Fin 3 → ZMod N) :=
      ![⊥, jiA 2 N 0, jiA 2 N 1, jiA 2 N 2, jiB 2 N 0, jiB 2 N 1, jiB 2 N 2, jiC 2 N]
    have hctr := hsd.2.2.2.2 U8 rfl (fun j => by fin_cases j <;> rfl)
      (fun j => by fin_cases j <;> rfl) rfl (Y.image Fin.succ)
    have hsing0 : codeRank (genCubeCode 2 N) {0} = Real.log N := by
      have hbot : subsum U8 ∅ = ⊥ := rfl
      have h1 : codeRank (genCubeCode 2 N) (insert (cubeIdxO 2) ∅) - Real.log N =
          subgroupRank (subsum U8 ∅) := hsd.2.2.2.2 U8 rfl (fun j => by fin_cases j <;> rfl)
            (fun j => by fin_cases j <;> rfl) rfl ∅
      have h0e : insert (cubeIdxO 2) (∅ : Finset (Fin 8)) = {0} := rfl
      rw [h0e, hbot, subgroupRank_bot] at h1
      linarith
    have hsub7 : subsum U8 (Y.image Fin.succ) = subsum Uji7 Y := by
      unfold subsum; rw [Finset.sup_image]
      refine Finset.sup_congr rfl fun j _ => by fin_cases j <;> rfl
    simp only [hCtr, hL8, hsing0]
    change 2 * codeRank (genCubeCode 2 N) (insert (cubeIdxO 2) (Y.image Fin.succ)) - 2 * Real.log N = _
    simp only [subgroupPolymatroid, ← hsub7]
    linarith
  -- Helper: pointwise linearity of `hCtr` lift under nonnegative linear combinations.
  have hctr_lin : ∀ {N : ℕ} [NeZero N] (st : ZdStabState N (n + 1)) (k : ℕ) (w : Fin k → ℝ)
      (sts : Fin k → ZdStabState d' (n + 1)),
      (∀ X : Finset (Fin (n + 1)), st.entropy X = ∑ j : Fin k, w j * (sts j).entropy X) →
      ∀ Y : Finset (Fin 7),
        hCtr (fun X => st.entropy (emb8 X) + ∑ i ∈ X, st.entropy {⟨i.1, by omega⟩}) Y =
          ∑ j : Fin k, w j * hCtr (fun X => (sts j).entropy (emb8 X) + ∑ i ∈ X, (sts j).entropy {⟨i.1, by omega⟩}) Y := by
    intro N _ st k w sts hcomb Y
    have h1 : ∀ X : Finset (Fin 8),
        (∑ j : Fin k, w j * (sts j).entropy (emb8 X)) + ∑ i ∈ X, ∑ j : Fin k, w j * (sts j).entropy {⟨i.1, by omega⟩} =
        ∑ j : Fin k, w j * ((sts j).entropy (emb8 X) + ∑ i ∈ X, (sts j).entropy {⟨i.1, by omega⟩}) := by
      intro X; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [mul_add, Finset.mul_sum]
    simp only [hCtr, hcomb]
    rw [h1 (insert 0 (Y.image Fin.succ)), h1 {0}, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro hodd
    let st := padZdStabState (by omega : 8 ≤ n + 1) (genCubeCSSState 2 2 (le_refl 2))
    refine ⟨st, fun k w sts hw hcomb => ?_⟩
    let ΦB (g : Finset (Fin 7) → ℝ) : ℝ :=
      g {3, 4, 5} - 3 * g {6} +
      9 * (g {0} + g {1} + g {2} - g {0, 1, 2}) +
      ((g {6} + g {1, 2} - g {1, 2, 6}) + (g {6} + g {0, 2} - g {0, 2, 6}) + (g {6} + g {0, 1} - g {0, 1, 6})) +
      3 * (((g {0, 3, 6} - g {0, 3}) + (g {1, 2, 3} - g {1, 2})) +
           ((g {1, 4, 6} - g {1, 4}) + (g {0, 2, 4} - g {0, 2})) +
           ((g {2, 5, 6} - g {2, 5}) + (g {0, 1, 5} - g {0, 1})))
    have hΦB_nn : ∀ j : Fin k, 0 ≤ ΦB (hCtr (fun X => (sts j).entropy (emb8 X) + ∑ i ∈ X, (sts j).entropy {⟨i.1, by omega⟩})) := by
      intro j
      rcases hL8_sub (sts j) with ⟨V, _, _, U7, hExp, hU7⟩
      have hfn : hCtr (fun X => (sts j).entropy (emb8 X) + ∑ i ∈ X, (sts j).entropy {⟨i.1, by omega⟩}) =
          (subgroupPolymatroid U7).val := funext hU7
      rw [hfn]
      have h2inj : Function.Injective (fun v : V => (2 : ℕ) • v) := by
        intro v1 v2 h
        dsimp only at h
        suffices v1 - v2 = 0 from sub_eq_zero.mp this
        set x := v1 - v2
        have hx1 : (2 : ℕ) • x = 0 := by rw [smul_sub, h, sub_self]
        have hx2 : d' • x = 0 := hExp x
        have hcop2 : Nat.Coprime 2 d' := Nat.coprime_two_left.mpr hodd
        have hord := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hx1) (addOrderOf_dvd_of_nsmul_eq_zero hx2)
        rw [hcop2.gcd_eq_one, Nat.dvd_one] at hord
        exact AddMonoid.addOrderOf_eq_one_iff.mp hord
      have hLB := (lemma1_LB_general (t := 2) h2inj ![U7 0, U7 1, U7 2] ![U7 3, U7 4, U7 5] (U7 6)).1
      have s012 : subsum U7 {0, 1, 2} = Finset.univ.sup ![U7 0, U7 1, U7 2] := by
        unfold subsum; have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu]; simp [Finset.sup_insert, Finset.sup_singleton]
      have s345 : subsum U7 {3, 4, 5} = Finset.univ.sup ![U7 3, U7 4, U7 5] := by
        unfold subsum; have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu]; simp [Finset.sup_insert, Finset.sup_singleton]
      have s12 : subsum U7 {1, 2} = (Finset.univ.erase (0 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
        rw [he]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s02 : subsum U7 {0, 2} = (Finset.univ.erase (1 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
        rw [he]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s01 : subsum U7 {0, 1} = (Finset.univ.erase (2 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
        rw [he]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s126 : subsum U7 {1, 2, 6} = U7 6 ⊔ (Finset.univ.erase (0 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        rw [← s12]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s026 : subsum U7 {0, 2, 6} = U7 6 ⊔ (Finset.univ.erase (1 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        rw [← s02]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s016 : subsum U7 {0, 1, 6} = U7 6 ⊔ (Finset.univ.erase (2 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        rw [← s01]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s123 : subsum U7 {1, 2, 3} = U7 3 ⊔ (Finset.univ.erase (0 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        rw [← s12]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s024 : subsum U7 {0, 2, 4} = U7 4 ⊔ (Finset.univ.erase (1 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        rw [← s02]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s015 : subsum U7 {0, 1, 5} = U7 5 ⊔ (Finset.univ.erase (2 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        rw [← s01]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s03 : subsum U7 {0, 3} = U7 0 ⊔ U7 3 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s14 : subsum U7 {1, 4} = U7 1 ⊔ U7 4 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s25 : subsum U7 {2, 5} = U7 2 ⊔ U7 5 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s036 : subsum U7 {0, 3, 6} = U7 6 ⊔ U7 0 ⊔ U7 3 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s146 : subsum U7 {1, 4, 6} = U7 6 ⊔ U7 1 ⊔ U7 4 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s256 : subsum U7 {2, 5, 6} = U7 6 ⊔ U7 2 ⊔ U7 5 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have hmod_inf : ∀ A B : AddSubgroup V, subgroupRank (A ⊓ B) = subgroupRank A + subgroupRank B - subgroupRank (A ⊔ B) := fun A B => by
        linarith [subgroupRank_modular A B]
      simp only [ΦB, subgroupPolymatroid, subsum_singleton, s012, s345, s12, s02, s01,
        s126, s026, s016, s123, s024, s015, s03, s14, s25, s036, s146, s256]
      dsimp only at hLB
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three] at hLB
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hmod_inf] at hLB
      norm_num at hLB
      linarith
    have hΦB_neg : ΦB (hCtr (fun X => st.entropy (emb8 X) + ∑ i ∈ X, st.entropy {⟨i.1, by omega⟩})) < 0 := by
      have hfn : hCtr (fun X => st.entropy (emb8 X) + ∑ i ∈ X, st.entropy {⟨i.1, by omega⟩}) =
          fun Y => 2 * (subgroupPolymatroid ![jiA 2 2 0, jiA 2 2 1, jiA 2 2 2, jiB 2 2 0, jiB 2 2 1, jiB 2 2 2, jiC 2 2]).val Y :=
        funext (hcube_ctr 2 (le_refl 2))
      rw [hfn]
      let Uji7 : Fin 7 → AddSubgroup (Fin 3 → ZMod 2) :=
        ![jiA 2 2 0, jiA 2 2 1, jiA 2 2 2, jiB 2 2 0, jiB 2 2 1, jiB 2 2 2, jiC 2 2]
      have hji := jiConfig_eval (t := 2) (N := 2) (le_refl 2)
      have s012 : subsum Uji7 {0, 1, 2} = Finset.univ.sup (jiA 2 2) := by
        unfold subsum; have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu]; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s345 : subsum Uji7 {3, 4, 5} = Finset.univ.sup (jiB 2 2) := by
        unfold subsum; have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu]; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s12 : subsum Uji7 {1, 2} = (Finset.univ.erase (0 : Fin 3)).sup (jiA 2 2) := by
        have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
        rw [he]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s02 : subsum Uji7 {0, 2} = (Finset.univ.erase (1 : Fin 3)).sup (jiA 2 2) := by
        have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
        rw [he]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s01 : subsum Uji7 {0, 1} = (Finset.univ.erase (2 : Fin 3)).sup (jiA 2 2) := by
        have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
        rw [he]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s126 : subsum Uji7 {1, 2, 6} = jiC 2 2 ⊔ (Finset.univ.erase (0 : Fin 3)).sup (jiA 2 2) := by
        rw [← s12]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s026 : subsum Uji7 {0, 2, 6} = jiC 2 2 ⊔ (Finset.univ.erase (1 : Fin 3)).sup (jiA 2 2) := by
        rw [← s02]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s016 : subsum Uji7 {0, 1, 6} = jiC 2 2 ⊔ (Finset.univ.erase (2 : Fin 3)).sup (jiA 2 2) := by
        rw [← s01]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s123 : subsum Uji7 {1, 2, 3} = jiB 2 2 0 ⊔ (Finset.univ.erase (0 : Fin 3)).sup (jiA 2 2) := by
        rw [← s12]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s024 : subsum Uji7 {0, 2, 4} = jiB 2 2 1 ⊔ (Finset.univ.erase (1 : Fin 3)).sup (jiA 2 2) := by
        rw [← s02]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s015 : subsum Uji7 {0, 1, 5} = jiB 2 2 2 ⊔ (Finset.univ.erase (2 : Fin 3)).sup (jiA 2 2) := by
        rw [← s01]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s03 : subsum Uji7 {0, 3} = jiA 2 2 0 ⊔ jiB 2 2 0 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s14 : subsum Uji7 {1, 4} = jiA 2 2 1 ⊔ jiB 2 2 1 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s25 : subsum Uji7 {2, 5} = jiA 2 2 2 ⊔ jiB 2 2 2 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s036 : subsum Uji7 {0, 3, 6} = jiC 2 2 ⊔ jiA 2 2 0 ⊔ jiB 2 2 0 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s146 : subsum Uji7 {1, 4, 6} = jiC 2 2 ⊔ jiA 2 2 1 ⊔ jiB 2 2 1 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s256 : subsum Uji7 {2, 5, 6} = jiC 2 2 ⊔ jiA 2 2 2 ⊔ jiB 2 2 2 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have hC2 : subgroupRank (jiC 2 2) = Real.log 2 := by unfold subgroupRank; rw [hji.2.2.1]; norm_num
      have hBall : subgroupRank (Finset.univ.sup (jiB 2 2)) = 2 * Real.log 2 := by
        unfold subgroupRank; rw [hji.2.2.2.2.1]
        have h4 : 2 / Nat.gcd 2 2 * 2 ^ 2 = 2 ^ 2 := by decide
        rw [h4, Nat.cast_pow, Real.log_pow]; norm_num
      have hα0 := hji.2.2.2.2.2.1; rw [Fin.sum_univ_three] at hα0
      have hδ0 := hji.2.2.2.2.2.2.2.1
      have hε0 := hji.2.2.2.2.2.2.2.2.1
      have hζ0 := hji.2.2.2.2.2.2.2.2.2.1
      have hmod0 : subgroupRank (jiC 2 2) + subgroupRank ((Finset.univ.erase (0 : Fin 3)).sup (jiA 2 2)) -
          subgroupRank (jiC 2 2 ⊔ (Finset.univ.erase (0 : Fin 3)).sup (jiA 2 2)) = 0 := by
        linarith [subgroupRank_modular (jiC 2 2) ((Finset.univ.erase (0 : Fin 3)).sup (jiA 2 2)), hδ0 0]
      have hmod1 : subgroupRank (jiC 2 2) + subgroupRank ((Finset.univ.erase (1 : Fin 3)).sup (jiA 2 2)) -
          subgroupRank (jiC 2 2 ⊔ (Finset.univ.erase (1 : Fin 3)).sup (jiA 2 2)) = 0 := by
        linarith [subgroupRank_modular (jiC 2 2) ((Finset.univ.erase (1 : Fin 3)).sup (jiA 2 2)), hδ0 1]
      have hmod2 : subgroupRank (jiC 2 2) + subgroupRank ((Finset.univ.erase (2 : Fin 3)).sup (jiA 2 2)) -
          subgroupRank (jiC 2 2 ⊔ (Finset.univ.erase (2 : Fin 3)).sup (jiA 2 2)) = 0 := by
        linarith [subgroupRank_modular (jiC 2 2) ((Finset.univ.erase (2 : Fin 3)).sup (jiA 2 2)), hδ0 2]
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hU0 : Uji7 0 = jiA 2 2 0 := rfl
      have hU1 : Uji7 1 = jiA 2 2 1 := rfl
      have hU2 : Uji7 2 = jiA 2 2 2 := rfl
      have hU6 : Uji7 6 = jiC 2 2 := rfl
      change ΦB (fun Y => 2 * (subgroupPolymatroid Uji7).val Y) < 0
      simp only [ΦB, subgroupPolymatroid, subsum_singleton, hU0, hU1, hU2, hU6, s012, s345, s12, s02, s01,
        s126, s026, s016, s123, s024, s015, s03, s14, s25, s036, s146, s256]
      have hε0' := hε0 0; have hε1' := hε0 1; have hε2' := hε0 2
      have hζ0' := hζ0 0; have hζ1' := hζ0 1; have hζ2' := hζ0 2
      linarith
    have hlin : ΦB (hCtr (fun X => st.entropy (emb8 X) + ∑ i ∈ X, st.entropy {⟨i.1, by omega⟩})) =
        ∑ j : Fin k, w j * ΦB (hCtr (fun X => (sts j).entropy (emb8 X) + ∑ i ∈ X, (sts j).entropy {⟨i.1, by omega⟩})) := by
      have hpt := hctr_lin st k w sts hcomb
      simp only [ΦB, hpt, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_nn : 0 ≤ ∑ j : Fin k, w j *
        ΦB (hCtr (fun X => (sts j).entropy (emb8 X) + ∑ i ∈ X, (sts j).entropy {⟨i.1, by omega⟩})) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hΦB_nn j)
    linarith
  · -- Part 2: `d' = 2`, `N = 4` cube state violated by pulled-back `LA_2` (`lemma1_LA_general (t := 2)`)!
    rintro rfl
    let st := padZdStabState (by omega : 8 ≤ n + 1) (genCubeCSSState 2 4 (by decide))
    refine ⟨st, fun k w sts hw hcomb => ?_⟩
    let ΦA (g : Finset (Fin 7) → ℝ) : ℝ :=
      2 * g {6} - g {3, 4, 5} +
      3 * (g {0} + g {1} + g {2} - g {0, 1, 2}) +
      3 * (g {0, 1, 2, 6} - g {0, 1, 2}) +
      ((g {1, 2, 3} - g {1, 2}) + (g {0, 2, 4} - g {0, 2}) + (g {0, 1, 5} - g {0, 1})) +
      ((g {0, 3, 6} - g {0, 6}) + (g {1, 4, 6} - g {1, 6}) + (g {2, 5, 6} - g {2, 6}))
    have hΦA_nn : ∀ j : Fin k, 0 ≤ ΦA (hCtr (fun X => (sts j).entropy (emb8 X) + ∑ i ∈ X, (sts j).entropy {⟨i.1, by omega⟩})) := by
      intro j
      rcases hL8_sub (sts j) with ⟨V, _, _, U7, hExp, hU7⟩
      have hfn : hCtr (fun X => (sts j).entropy (emb8 X) + ∑ i ∈ X, (sts j).entropy {⟨i.1, by omega⟩}) =
          (subgroupPolymatroid U7).val := funext hU7
      rw [hfn]
      have hLA := lemma1_LA_general (t := 2) hExp ![U7 0, U7 1, U7 2] ![U7 3, U7 4, U7 5] (U7 6)
      have s012 : subsum U7 {0, 1, 2} = Finset.univ.sup ![U7 0, U7 1, U7 2] := by
        unfold subsum; have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu]; simp [Finset.sup_insert, Finset.sup_singleton]
      have s345 : subsum U7 {3, 4, 5} = Finset.univ.sup ![U7 3, U7 4, U7 5] := by
        unfold subsum; have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu]; simp [Finset.sup_insert, Finset.sup_singleton]
      have s0126 : subsum U7 {0, 1, 2, 6} = U7 6 ⊔ Finset.univ.sup ![U7 0, U7 1, U7 2] := by
        rw [← s012]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s12 : subsum U7 {1, 2} = (Finset.univ.erase (0 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
        rw [he]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s02 : subsum U7 {0, 2} = (Finset.univ.erase (1 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
        rw [he]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s01 : subsum U7 {0, 1} = (Finset.univ.erase (2 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
        rw [he]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s123 : subsum U7 {1, 2, 3} = U7 3 ⊔ (Finset.univ.erase (0 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        rw [← s12]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s024 : subsum U7 {0, 2, 4} = U7 4 ⊔ (Finset.univ.erase (1 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        rw [← s02]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s015 : subsum U7 {0, 1, 5} = U7 5 ⊔ (Finset.univ.erase (2 : Fin 3)).sup ![U7 0, U7 1, U7 2] := by
        rw [← s01]; unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s06 : subsum U7 {0, 6} = U7 0 ⊔ U7 6 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s16 : subsum U7 {1, 6} = U7 1 ⊔ U7 6 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s26 : subsum U7 {2, 6} = U7 2 ⊔ U7 6 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]
      have s036 : subsum U7 {0, 3, 6} = U7 3 ⊔ U7 0 ⊔ U7 6 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s146 : subsum U7 {1, 4, 6} = U7 4 ⊔ U7 1 ⊔ U7 6 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s256 : subsum U7 {2, 5, 6} = U7 5 ⊔ U7 2 ⊔ U7 6 := by unfold subsum; simp [Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      simp only [ΦA, subgroupPolymatroid, subsum_singleton, s012, s345, s0126, s12, s02, s01,
        s123, s024, s015, s06, s16, s26, s036, s146, s256]
      dsimp only at hLA
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hLA
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at hLA
      norm_num at hLA
      linarith
    have hΦA_neg : ΦA (hCtr (fun X => st.entropy (emb8 X) + ∑ i ∈ X, st.entropy {⟨i.1, by omega⟩})) < 0 := by
      have hfn : hCtr (fun X => st.entropy (emb8 X) + ∑ i ∈ X, st.entropy {⟨i.1, by omega⟩}) =
          fun Y => 2 * (subgroupPolymatroid ![jiA 2 4 0, jiA 2 4 1, jiA 2 4 2, jiB 2 4 0, jiB 2 4 1, jiB 2 4 2, jiC 2 4]).val Y :=
        funext (hcube_ctr 4 (by decide))
      rw [hfn]
      let Uji7 : Fin 7 → AddSubgroup (Fin 3 → ZMod 4) :=
        ![jiA 2 4 0, jiA 2 4 1, jiA 2 4 2, jiB 2 4 0, jiB 2 4 1, jiB 2 4 2, jiC 2 4]
      have hji := jiConfig_eval (t := 2) (N := 4) (le_refl 2)
      have s012 : subsum Uji7 {0, 1, 2} = Finset.univ.sup (jiA 2 4) := by
        unfold subsum; have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu]; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s345 : subsum Uji7 {3, 4, 5} = Finset.univ.sup (jiB 2 4) := by
        unfold subsum; have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu]; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s0126 : subsum Uji7 {0, 1, 2, 6} = jiC 2 4 ⊔ Finset.univ.sup (jiA 2 4) := by
        rw [← s012]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s12 : subsum Uji7 {1, 2} = (Finset.univ.erase (0 : Fin 3)).sup (jiA 2 4) := by
        have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
        rw [he]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s02 : subsum Uji7 {0, 2} = (Finset.univ.erase (1 : Fin 3)).sup (jiA 2 4) := by
        have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
        rw [he]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s01 : subsum Uji7 {0, 1} = (Finset.univ.erase (2 : Fin 3)).sup (jiA 2 4) := by
        have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
        rw [he]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s123 : subsum Uji7 {1, 2, 3} = jiB 2 4 0 ⊔ (Finset.univ.erase (0 : Fin 3)).sup (jiA 2 4) := by
        rw [← s12]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s024 : subsum Uji7 {0, 2, 4} = jiB 2 4 1 ⊔ (Finset.univ.erase (1 : Fin 3)).sup (jiA 2 4) := by
        rw [← s02]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s015 : subsum Uji7 {0, 1, 5} = jiB 2 4 2 ⊔ (Finset.univ.erase (2 : Fin 3)).sup (jiA 2 4) := by
        rw [← s01]; unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s06 : subsum Uji7 {0, 6} = jiA 2 4 0 ⊔ jiC 2 4 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s16 : subsum Uji7 {1, 6} = jiA 2 4 1 ⊔ jiC 2 4 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s26 : subsum Uji7 {2, 6} = jiA 2 4 2 ⊔ jiC 2 4 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]
      have s036 : subsum Uji7 {0, 3, 6} = jiB 2 4 0 ⊔ jiA 2 4 0 ⊔ jiC 2 4 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s146 : subsum Uji7 {1, 4, 6} = jiB 2 4 1 ⊔ jiA 2 4 1 ⊔ jiC 2 4 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have s256 : subsum Uji7 {2, 5, 6} = jiB 2 4 2 ⊔ jiA 2 4 2 ⊔ jiC 2 4 := by unfold subsum; simp [Uji7, Finset.sup_insert, Finset.sup_singleton]; ac_rfl
      have hC4 : subgroupRank (jiC 2 4) = 2 * Real.log 2 := by
        unfold subgroupRank; rw [hji.2.2.1]
        have h4 : (4 : ℕ) = 2 ^ 2 := by decide
        rw [h4, Nat.cast_pow, Real.log_pow]; norm_num
      have hBall4 : subgroupRank (Finset.univ.sup (jiB 2 4)) = 5 * Real.log 2 := by
        unfold subgroupRank; rw [hji.2.2.2.2.1]
        have h32 : 4 / Nat.gcd 2 4 * 4 ^ 2 = 2 ^ 5 := by decide
        rw [h32, Nat.cast_pow, Real.log_pow]; norm_num
      have hα0 := hji.2.2.2.2.2.1; rw [Fin.sum_univ_three] at hα0
      have hγ0 := hji.2.2.2.2.2.2.1
      have hζ0 := hji.2.2.2.2.2.2.2.2.2.1
      have hη0 := hji.2.2.2.2.2.2.2.2.2.2.1
      have hζ0' := hζ0 0; have hζ1' := hζ0 1; have hζ2' := hζ0 2
      have hη0' := hη0 0; have hη1' := hη0 1; have hη2' := hη0 2
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hU0 : Uji7 0 = jiA 2 4 0 := rfl
      have hU1 : Uji7 1 = jiA 2 4 1 := rfl
      have hU2 : Uji7 2 = jiA 2 4 2 := rfl
      have hU6 : Uji7 6 = jiC 2 4 := rfl
      change ΦA (fun Y => 2 * (subgroupPolymatroid Uji7).val Y) < 0
      simp only [ΦA, subgroupPolymatroid, subsum_singleton, hU0, hU1, hU2, hU6, s012, s345, s0126, s12, s02, s01,
        s123, s024, s015, s06, s16, s26, s036, s146, s256]
      linarith
    have hlin : ΦA (hCtr (fun X => st.entropy (emb8 X) + ∑ i ∈ X, st.entropy {⟨i.1, by omega⟩})) =
        ∑ j : Fin k, w j * ΦA (hCtr (fun X => (sts j).entropy (emb8 X) + ∑ i ∈ X, (sts j).entropy {⟨i.1, by omega⟩})) := by
      have hpt := hctr_lin st k w sts hcomb
      simp only [ΦA, hpt, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_nn : 0 ≤ ∑ j : Fin k, w j *
        ΦA (hCtr (fun X => (sts j).entropy (emb8 X) + ∑ i ∈ X, (sts j).entropy {⟨i.1, by omega⟩})) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hΦA_nn j)
    linarith

/-- **M1 Theorem 7 (`thm:primes`, Incomparability of primes)**:
For any two primes `p < q` and any `n` visible parties (`n + 1` total systems) with
`n ≥ 6` when `p = 2` and `n ≥ 2 * p + 2` when `p ≥ 3`, the cones `Stab_n(Z_p)` and `Stab_n(Z_q)`
are mutually incomparable:
1. There exists `st_p : ZdStabState p (n + 1)` outside the conic hull of `ZdStabState q (n + 1)`.
2. There exists `st_q : ZdStabState q (n + 1)` outside the conic hull of `ZdStabState p (n + 1)`. -/
theorem thm7_primes_incomparable {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : if p = 2 then 6 ≤ n else 2 * p + 2 ≤ n) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero q := ⟨hq.ne_zero⟩
    (∃ stp : ZdStabState p (n + 1),
      ∀ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState q (n + 1)),
        (∀ j, 0 ≤ w j) →
        ¬ (∀ X : Finset (Fin (n + 1)), stp.entropy X = ∑ j : Fin k, w j * (sts j).entropy X)) ∧
    (∃ stq : ZdStabState q (n + 1),
      ∀ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState p (n + 1)),
        (∀ j, 0 ≤ w j) →
        ¬ (∀ X : Finset (Fin (n + 1)), stq.entropy X = ∑ j : Fin k, w j * (sts j).entropy X)) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte] at hn
    have hq_ge3 : 3 ≤ q := by omega
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    constructor
    · -- `st_2`: padded `sevenPointCSSState 2` (Steane state on `7` systems), separated from `Z_q` by `TransferF9` `f_9`!
      let st2 := padZdStabState (by omega : 7 ≤ n + 1) (sevenPointCSSState 2 (le_refl 2))
      refine ⟨st2, fun k w sts hw hcomb => ?_⟩
      let emb6 : Finset (Fin 7) → Finset (Fin (n + 1)) := fun T =>
        T.biUnion fun i =>
          if i.1 < 6 then {⟨i.1, by omega⟩}
          else Finset.univ.filter (fun j : Fin (n + 1) => 6 ≤ j.1)
      have hsteane_eq : ∀ T : Finset (Fin 7), st2.entropy (emb6 T) = steanePureS.val T := by
        intro T
        rw [padZdStabState_emb6_entropy (by omega : 7 ≤ n + 1) (sevenPointCSSState 2 (le_refl 2)) T,
            sevenPointCSSState_entropy 2 (le_refl 2) T]
        have hgcd2 : Nat.gcd 2 2 = 2 := by decide
        rw [hgcd2]
        unfold steanePureS nonFanoPureS
        dsimp only
        have hall : ∀ m : Fin 128,
            (steaneEntropyInt m.val : ℝ) * Real.log 2 =
              Real.log 2 * (nonFanoEntropyInt m.val : ℝ) -
                if maskToFinset7 m.val = {3, 4, 5} ∨ maskToFinset7 m.val = {0, 1, 2, 6} then Real.log 2 else 0 := by
          intro m
          have hint : steaneEntropyInt m.val = nonFanoEntropyInt m.val -
              if m.val = 56 ∨ m.val = 71 then 1 else 0 := by
            revert m; decide
          have hm56 : maskToFinset7 m.val = {3, 4, 5} ↔ m.val = 56 := by
            have : ∀ k : Fin 128, maskToFinset7 k.val = {3, 4, 5} ↔ k.val = 56 := by decide
            exact this m
          have hm71 : maskToFinset7 m.val = {0, 1, 2, 6} ↔ m.val = 71 := by
            have : ∀ k : Fin 128, maskToFinset7 k.val = {0, 1, 2, 6} ↔ k.val = 71 := by decide
            exact this m
          simp only [hm56, hm71, hint]
          split_ifs <;> push_cast <;> ring
        have hlt : finsetToMask7 T < 128 := by
          unfold finsetToMask7
          have h1 := Finset.sum_le_sum_of_subset (f := fun i : Fin 7 => (1 <<< i.val)) (Finset.subset_univ T)
          have h2 : (∑ i : Fin 7, (1 <<< i.val)) = 127 := by decide
          omega
        have h1 := hall ⟨finsetToMask7 T, hlt⟩
        have hmask : maskToFinset7 (finsetToMask7 T) = T := maskToFinset7_finsetToMask7 T
        simpa [hmask] using h1.symm
      -- Merge each `sts j : ZdStabState q (n + 1)` into a 7-system `ZdStabState q 7`, then apply `f9_nonneg_of_odd`!
      let st7 : Fin k → ZdStabState q 7 := fun j => (mergeTailToSeven (by omega : 7 ≤ n + 1) (sts j)).1
      have hent7 : ∀ (j : Fin k) (T : Finset (Fin 7)), (st7 j).entropy T = (sts j).entropy (emb6 T) :=
        fun j T => (mergeTailToSeven (by omega : 7 ≤ n + 1) (sts j)).2 T
      have hf9_nn : ∀ j : Fin k, 0 ≤ evalSparse7 form_f9 (liftS (st7 j).pureEntropy) := by
        intro j
        rcases lemma1_4_stab_lift (st7 j) with ⟨V, _, _, U, hExp, hU⟩
        have hoddV : Odd (Fintype.card V) := odd_card_of_odd_exp hq_odd hExp
        have hfn : liftS (st7 j).pureEntropy = (subgroupPolymatroid U).val := funext fun T => (hU T).symm
        rw [hfn]
        exact f9_nonneg_of_odd hoddV U
      have hlift_comb : ∀ T : Finset (Fin 7),
          liftS steanePureS T = ∑ j : Fin k, w j * liftS (st7 j).pureEntropy T := by
        intro T
        unfold liftS ZdStabState.pureEntropy
        simp_rw [← hsteane_eq, hent7, hcomb]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [mul_add, Finset.mul_sum]
      have hlin_f9 : ∀ l : List (Nat × Int),
          evalSparse7 l (liftS steanePureS) =
            ∑ j : Fin k, w j * evalSparse7 l (liftS (st7 j).pureEntropy) := by
        intro l
        induction l with
        | nil => simp [evalSparse7]
        | cons p tl ih =>
          rcases p with ⟨m, c⟩
          simp only [evalSparse7, hlift_comb (maskToFinset7 m), ih]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      have hsum_nn : 0 ≤ ∑ j : Fin k, w j * evalSparse7 form_f9 (liftS (st7 j).pureEntropy) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hf9_nn j)
      have hneg : evalSparse7 form_f9 (liftS steanePureS) < 0 := by
        rw [eval_f9_steanePureS]
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      rw [hlin_f9 form_f9] at hneg
      linarith
    · -- `st_q`: padded `sevenPointCSSState q`, separated from `Z_2` by `thm3_seven_point_reverse`!
      have h3 := thm3_seven_point_reverse (d := q) (n := n + 1) hq_ge3 (by omega)
      exact ⟨padZdStabState (by omega) (sevenPointCSSState q (by omega)), h3.2.2⟩
  · -- `p ≥ 3`: `2 * p + 2 ≤ n`, use `doubled_JI_separation` with `t = p`!
    simp only [hp2, ↓reduceIte] at hn
    have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega
    have h1 := (doubled_JI_separation (t := p) (N := p) (d' := q) (n := n) hp_ge3 hp.two_le hq.two_le (by omega)).1
      hcop_pq (by rw [Nat.gcd_self]; omega)
    have h2 := (doubled_JI_separation (t := p) (N := q) (d' := p) (n := n) hp_ge3 hq.two_le hp.two_le (by omega)).2
      dvd_rfl (by rw [hcop_pq.gcd_eq_one]; exact hq.one_lt)
    exact ⟨h1, h2⟩

/-- Elementary `v_p` witness extraction: if `2 ≤ d`, `1 ≤ d'`, and `¬ (d ∣ d')`, there exist a prime `p`
and `j : ℕ` with `p ^ (j + 1) ∣ d`, `p ^ j ∣ d'`, and `¬ (p ^ (j + 1) ∣ d')`. -/
private theorem exists_prime_pow_dvd_not_dvd :
    ∀ (d d' : ℕ), 2 ≤ d → 1 ≤ d' → ¬ (d ∣ d') →
      ∃ (p j : ℕ), p.Prime ∧ p ^ (j + 1) ∣ d ∧ p ^ j ∣ d' ∧ ¬ (p ^ (j + 1) ∣ d') := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro d' hd2 hd'1 hndvd
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    by_cases hpd' : p ∣ d'
    · rcases hpd with ⟨d1, hd1⟩
      rcases hpd' with ⟨d1', hd1'⟩
      have hndvd1 : ¬ (d1 ∣ d1') := fun h => hndvd (hd1.symm ▸ hd1'.symm ▸ mul_dvd_mul_left p h)
      have hd1_ge2 : 2 ≤ d1 := by
        by_contra hlt
        have hd1_pos : 0 < d1 := by
          rcases Nat.eq_zero_or_pos d1 with rfl | h
          · simp at hd1; omega
          · exact h
        have : d1 = 1 := by omega
        subst this; exact hndvd1 (one_dvd _)
      have hd1'_pos : 1 ≤ d1' := by
        rcases Nat.eq_zero_or_pos d1' with rfl | h
        · simp at hd1'; omega
        · exact h
      have hd1_lt : d1 < d := by
        have hp2 := hp.two_le
        calc d1 = 1 * d1 := (one_mul d1).symm
          _ < p * d1 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = d := hd1.symm
      rcases ih d1 hd1_lt d1' hd1_ge2 hd1'_pos hndvd1 with ⟨q, j, hq, hqd1, hqd1', hnqd1'⟩
      by_cases hqp : q = p
      · subst hqp
        refine ⟨p, j + 1, hp, ?_, ?_, ?_⟩
        · rw [hd1, pow_succ']; exact mul_dvd_mul_left p hqd1
        · rw [hd1', pow_succ']; exact mul_dvd_mul_left p hqd1'
        · rw [hd1', pow_succ']; intro h
          exact hnqd1' ((mul_dvd_mul_iff_left hp.ne_zero).mp h)
      · refine ⟨q, j, hq, hqd1.trans ⟨p, by rw [hd1, mul_comm]⟩, hqd1'.trans ⟨p, by rw [hd1', mul_comm]⟩, ?_⟩
        intro h
        rw [hd1'] at h
        have hcop : Nat.Coprime (q ^ (j + 1)) p :=
          ((hq.coprime_iff_not_dvd.mpr fun hqp' => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp')).pow_left (j + 1))
        exact hnqd1' (hcop.dvd_of_dvd_mul_left h)
    · exact ⟨p, 0, hp, by simpa using hpd, one_dvd d', by simpa using hpd'⟩

/-- **M1 Theorem 4 (`thm:divisibility`, Divisibility poset)**:
For all local dimensions `d, d' ≥ 2` and all `n ≥ 2 * max d d' + 2` visible parties (`n + 1` total systems),
`Stab_n(Z_d) ⊆ Stab_n(Z_{d'})` **if and only if `d ∣ d'`**. -/
theorem thm4_divisibility_poset {d d' n : ℕ} [NeZero d] [NeZero d']
    (hd : 2 ≤ d) (hd' : 2 ≤ d') (hn : 2 * max d d' + 2 ≤ n) :
    (∀ st : ZdStabState d (n + 1),
      ∃ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState d' (n + 1)),
        (∀ i, 0 ≤ w i) ∧ ∀ X : Finset (Fin (n + 1)), st.entropy X = ∑ i : Fin k, w i * (sts i).entropy X) ↔
    d ∣ d' := by
  constructor
  · intro hinc
    by_contra hndvd
    rcases exists_prime_pow_dvd_not_dvd d d' hd (by omega) hndvd with ⟨p, j, hp, hpd, hpd', hnpd'⟩
    have hlift_contra : ∀ {N : ℕ} [NeZero N] (hN : 2 ≤ N), N ∣ d →
        (∃ stN : ZdStabState N (n + 1),
          ∀ (k : ℕ) (w : Fin k → ℝ) (sts : Fin k → ZdStabState d' (n + 1)),
            (∀ i, 0 ≤ w i) →
            ¬ (∀ X : Finset (Fin (n + 1)), stN.entropy X = ∑ i : Fin k, w i * (sts i).entropy X)) → False := by
      intro N _ hN hNd ⟨stN, hsep⟩
      rcases zdStabState_divisibility_embed hN hd hNd stN with ⟨std, hstd⟩
      rcases hinc std with ⟨k, w, sts, hw, hcomb⟩
      exact hsep k w sts hw fun X => (hstd X).symm.trans (hcomb X)
    by_cases hj0 : j = 0
    · subst hj0
      simp only [zero_add, pow_one] at hpd hnpd'
      by_cases hp2 : p = 2
      · subst hp2
        have hodd : Odd d' := Nat.odd_iff.mpr (by omega)
        have hsep := (cube_t2_separation (d' := d') (n := n) (by omega)).1 hodd
        exact hlift_contra (N := 2) (le_refl 2) hpd hsep
      · have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
        have hp_le_d : p ≤ d := Nat.le_of_dvd (by omega) hpd
        let _ : NeZero p := ⟨hp.ne_zero⟩
        have hcop : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hnpd'
        have hsep := (doubled_JI_separation (t := p) (N := p) (d' := d') (n := n)
          hp_ge3 hp.two_le hd' (by omega)).1 hcop (by rw [Nat.gcd_self]; omega)
        exact hlift_contra (N := p) hp.two_le hpd hsep
    · have hj_ge1 : 1 ≤ j := by omega
      by_cases hd'2 : d' = 2
      · -- `d' = 2`, `p^j ∣ 2` with `j ≥ 1` forces `p = 2` and `j = 1`, hence `4 ∣ d`!
        subst hd'2
        have hp_dvd2 : p ∣ 2 := (dvd_pow_self p (by omega)).trans hpd'
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2
        subst hp2
        have h4d : 4 ∣ d := by
          have h4p : 2 ^ 2 ∣ 2 ^ (j + 1) := Nat.pow_dvd_pow 2 (by omega)
          exact h4p.trans hpd
        have hsep := (cube_t2_separation (d' := 2) (n := n) (by omega)).2 rfl
        exact hlift_contra (N := 4) (by decide) h4d hsep
      · -- `j ≥ 1`, `d' ≥ 3`: use `doubled_JI_separation` with `t = d' ≥ 3`, `N = p^(j+1) ∣ d`!
        have hd'_ge3 : 3 ≤ d' := by omega
        let N := p ^ (j + 1)
        have hN_ge2 : 2 ≤ N := by
          have h1 : p ^ 1 ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos (by omega)
          have h2 := hp.two_le; simp at h1; omega
        let _ : NeZero N := ⟨by omega⟩
        have hgcd_lt : Nat.gcd d' N < N := by
          have hle : Nat.gcd d' N ≤ N := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d' N)
          by_contra hge
          have heq : Nat.gcd d' N = N := by omega
          have hNd' : N ∣ d' := heq ▸ Nat.gcd_dvd_left d' N
          exact hnpd' hNd'
        have hsep := (doubled_JI_separation (t := d') (N := N) (d' := d') (n := n)
          hd'_ge3 hN_ge2 hd' (by omega)).2 dvd_rfl hgcd_lt
        exact hlift_contra (N := N) hN_ge2 hpd hsep
  · intro hdvd st
    rcases cor_divisibility_stab hd hd' hdvd st with ⟨st', hst'⟩
    exact ⟨1, fun _ => 1, fun _ => st', fun _ => zero_le_one, fun X => by simp [hst' X]⟩

end DivisibilityPosetTheorems

end M1Lean
