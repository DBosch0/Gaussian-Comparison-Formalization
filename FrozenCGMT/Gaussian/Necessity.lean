/-
**`rem:necessity` (a): the observables of `thm:obs` must be `X`-free.**

Paper I, remark `rem:necessity` (a), says that the comparison of `thm:obs` fails for observables that involve `X`:
for `ζ(x) = n⁻¹‖XR‖²` the means at `s = 0` and `s = 1` differ by an amount of order one. This file proves the
exact identity behind that remark and a rigorous counterexample of the same kind, for every `n, p ≥ 1`.

* **The exact identity at `s = 0`** (`indep_sq`, `indep_zero`): `x₀` is a function of variables independent of `X`.
  For any such pair `(ℓ₀, r₀)`, `E n⁻¹‖Xr₀‖² = E p⁻¹‖r₀‖²` (the remark's `E ζ(x₀) = E tr Γ_R(x₀)`), and
  `E n⁻¹ ℓ₀ᵀXr₀ = 0`.
* **The `s = 1` problem** (`Ωr`, `Stat`): the strongly convex–concave ridge saddle problem
  `Ω(ℓ, r) = ℓᵀXr − ‖ℓ‖²/2 + a·ℓ + λ‖r‖²/2` (max over `ℓ`, min over `r`). Its stationary point exists for
  every `X` (`stat_sol`, through the invertibility of `1 + λ⁻¹XXᵀ`), is unique (`Stat.unique`) and is the saddle
  point (`Stat.saddle`: `Ω(ℓ', r) = Ω(ℓ, r) − ‖ℓ' − ℓ‖²/2`, `Ω(ℓ, r') = Ω(ℓ, r) + λ‖r' − r‖²/2`).
* **Deterministic bounds** (`Stat.zeta_upper`, `Stat.zeta_lower`): at the saddle point, `ℓᵀXr = −λ⁻¹‖Xᵀℓ‖²`, and
  `‖Xᵀa‖² − 2λ⁻¹‖XXᵀa‖² ≤ ‖Xᵀℓ‖² ≤ ‖Xᵀa‖²`. Both bounds come from one fact: `y + Ny = b` with
  `y·Ny ≥ 0` gives `‖y‖ ≤ ‖b‖` (`contr`), applied to `y = Xᵀℓ` and `y = XXᵀℓ`.
* **The counterexample** (`rem_necessity_a`, `rem_necessity_gap`): for `X = G/√p` Gaussian,
  `E n⁻¹ℓ₁ᵀXr₁ ≤ −(‖a‖²/(nλ))(1 − 2C/λ)` with `C = 512·E γ⁴·(n² + p²)/p²` (from `E‖Xᵀa‖² = ‖a‖²` and
  `opnorm_moment`). For `‖a‖² = n` and `λ ≥ 4C` this is `≤ −1/(2λ)`, while `E n⁻¹ℓ₀ᵀXr₀ = 0` for every `x₀`
  independent of `X`. For `n = αp`, `C = 512·Eγ⁴·(α² + 1)` does not depend on `p`, so the gap is of order one
  in every dimension. The observable `n⁻¹ℓᵀXr` is normalised; it fails only the `X`-freeness condition.

The numerical values quoted in the remark, and parts (b)–(d) of the remark, are not formalised.
-/
import FrozenCGMT.Gaussian.OpNormMoments

open MeasureTheory ProbabilityTheory Real Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FrozenCGMT.Necessity

open FrozenCGMT.Gauss

/-! ### Dot products -/

lemma dd_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v := by
  unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma dd_eq_zero {m : ℕ} {v : Fin m → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 := by
  unfold dotProduct at h
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).1 h i (mem_univ _)
  simpa using mul_self_eq_zero.1 this

/-- `ℓ · (X r) = (Xᵀ ℓ) · r`. -/
lemma dot_mulVec_T {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (ℓ : Fin n → ℝ) (r : Fin p → ℝ) :
    ℓ ⬝ᵥ (X *ᵥ r) = (Xᵀ *ᵥ ℓ) ⬝ᵥ r := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- `y · (Xᵀ z) = (X y) · z`. -/
lemma dot_mulVecT {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin p → ℝ) (z : Fin n → ℝ) :
    y ⬝ᵥ (Xᵀ *ᵥ z) = (X *ᵥ y) ⬝ᵥ z := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- **Contraction**: if `b = y + c` with `y · c ≥ 0`, then `‖y‖² ≤ ‖b‖²`. -/
lemma contr {m : ℕ} {y b c : Fin m → ℝ} (hb : b = y + c) (hpos : 0 ≤ y ⬝ᵥ c) :
    y ⬝ᵥ y ≤ b ⬝ᵥ b := by
  subst hb
  have := dd_nonneg c
  have e : (y + c) ⬝ᵥ (y + c) = y ⬝ᵥ y + 2 * (y ⬝ᵥ c) + c ⬝ᵥ c := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm c y]; ring
  linarith

/-! ### The ridge saddle problem (deterministic) -/

section Det

variable {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (a : Fin n → ℝ) (lam : ℝ)

/-- The ridge saddle problem `Ω(ℓ, r) = ℓᵀXr − ‖ℓ‖²/2 + a·ℓ + λ‖r‖²/2` (max over `ℓ`, min over `r`). -/
noncomputable def Ωr (ℓ : Fin n → ℝ) (r : Fin p → ℝ) : ℝ :=
  ℓ ⬝ᵥ (X *ᵥ r) - ℓ ⬝ᵥ ℓ / 2 + a ⬝ᵥ ℓ + lam * (r ⬝ᵥ r) / 2

/-- Stationarity: `∇_ℓΩ = Xr − ℓ + a = 0` and `∇_rΩ = Xᵀℓ + λr = 0`. -/
def Stat (ℓ : Fin n → ℝ) (r : Fin p → ℝ) : Prop :=
  ℓ = X *ᵥ r + a ∧ lam • r = -(Xᵀ *ᵥ ℓ)

/-- `1 + λ⁻¹XXᵀ`. -/
noncomputable def Amat : Matrix (Fin n) (Fin n) ℝ := 1 + lam⁻¹ • (X * Xᵀ)

/-- The `ℓ`-part of the saddle point, `(1 + λ⁻¹XXᵀ)⁻¹a`. -/
noncomputable def solL : Fin n → ℝ := (Amat X lam)⁻¹ *ᵥ a

/-- The `r`-part of the saddle point, `−λ⁻¹Xᵀℓ`. -/
noncomputable def solR : Fin p → ℝ := -(lam⁻¹ • (Xᵀ *ᵥ solL X a lam))

variable {X a lam}

theorem Stat.right {ℓ : Fin n → ℝ} {r : Fin p → ℝ} (h : Stat X a lam ℓ r) (r' : Fin p → ℝ) :
    Ωr X a lam ℓ r' = Ωr X a lam ℓ r + lam * ((r' - r) ⬝ᵥ (r' - r)) / 2 := by
  have hT : Xᵀ *ᵥ ℓ = -(lam • r) := by rw [h.2, neg_neg]
  have e1 : ℓ ⬝ᵥ (X *ᵥ r') - ℓ ⬝ᵥ (X *ᵥ r) = -lam * (r ⬝ᵥ (r' - r)) := by
    rw [← dotProduct_sub, ← mulVec_sub, dot_mulVec_T, hT, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have e2 : r' ⬝ᵥ r' = r ⬝ᵥ r + 2 * (r ⬝ᵥ (r' - r)) + (r' - r) ⬝ᵥ (r' - r) := by
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm r' r]; ring
  unfold Ωr; linear_combination e1 + lam / 2 * e2

theorem Stat.left {ℓ : Fin n → ℝ} {r : Fin p → ℝ} (h : Stat X a lam ℓ r) (ℓ' : Fin n → ℝ) :
    Ωr X a lam ℓ' r = Ωr X a lam ℓ r - (ℓ' - ℓ) ⬝ᵥ (ℓ' - ℓ) / 2 := by
  have hX : X *ᵥ r = ℓ - a := by rw [h.1, add_sub_cancel_right]
  unfold Ωr
  rw [hX]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm a ℓ', dotProduct_comm a ℓ,
    dotProduct_comm ℓ ℓ']
  ring

/-- **The stationary point is the saddle point**: `Ω(ℓ', r) ≤ Ω(ℓ, r) ≤ Ω(ℓ, r')` for all `ℓ'`, `r'`. -/
theorem Stat.saddle (hl : 0 ≤ lam) {ℓ : Fin n → ℝ} {r : Fin p → ℝ} (h : Stat X a lam ℓ r)
    (ℓ' : Fin n → ℝ) (r' : Fin p → ℝ) :
    Ωr X a lam ℓ' r ≤ Ωr X a lam ℓ r ∧ Ωr X a lam ℓ r ≤ Ωr X a lam ℓ r' := by
  rw [h.left ℓ', h.right r']
  have h1 := dd_nonneg (ℓ' - ℓ); have h2 := dd_nonneg (r' - r)
  constructor
  · linarith
  · nlinarith

/-- **Uniqueness of the stationary point** (for `λ > 0`). -/
theorem Stat.unique (hl : 0 < lam) {ℓ ℓ' : Fin n → ℝ} {r r' : Fin p → ℝ} (h : Stat X a lam ℓ r)
    (h' : Stat X a lam ℓ' r') : ℓ = ℓ' ∧ r = r' := by
  have hd : ℓ - ℓ' = X *ᵥ (r - r') := by
    rw [mulVec_sub]
    rw [h.1, h'.1]; abel
  have he : lam • (r - r') = -(Xᵀ *ᵥ (ℓ - ℓ')) := by
    rw [smul_sub, h.2, h'.2, mulVec_sub]; abel
  have key : lam * ((r - r') ⬝ᵥ (r - r')) = -((ℓ - ℓ') ⬝ᵥ (ℓ - ℓ')) := by
    calc lam * ((r - r') ⬝ᵥ (r - r')) = (lam • (r - r')) ⬝ᵥ (r - r') := by
          rw [smul_dotProduct, smul_eq_mul]
      _ = -((Xᵀ *ᵥ (ℓ - ℓ')) ⬝ᵥ (r - r')) := by rw [he, neg_dotProduct]
      _ = -((ℓ - ℓ') ⬝ᵥ (X *ᵥ (r - r'))) := by rw [dot_mulVec_T]
      _ = -((ℓ - ℓ') ⬝ᵥ (ℓ - ℓ')) := by rw [← hd]
  have h1 := dd_nonneg (ℓ - ℓ'); have h2 := dd_nonneg (r - r')
  have h3 : (r - r') ⬝ᵥ (r - r') = 0 := by nlinarith
  have h4 : (ℓ - ℓ') ⬝ᵥ (ℓ - ℓ') = 0 := by nlinarith
  exact ⟨sub_eq_zero.1 (dd_eq_zero h4), sub_eq_zero.1 (dd_eq_zero h3)⟩

lemma Amat_mulVec (v : Fin n → ℝ) : Amat X lam *ᵥ v = v + lam⁻¹ • (X *ᵥ (Xᵀ *ᵥ v)) := by
  rw [Amat, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec]

lemma Amat_det_ne (hl : 0 < lam) : (Amat X lam).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  apply hv
  have e : v ⬝ᵥ (Amat X lam *ᵥ v) = v ⬝ᵥ v + lam⁻¹ * ((Xᵀ *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ v)) := by
    rw [Amat_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, dot_mulVec_T]
  rw [hAv, dotProduct_zero] at e
  have h1 := dd_nonneg v
  have h3 : 0 ≤ lam⁻¹ * ((Xᵀ *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ v)) := mul_nonneg (inv_nonneg.2 hl.le) (dd_nonneg _)
  exact dd_eq_zero (by linarith)

/-- **Existence**: `(solL, solR)` is a stationary point, for every `X` and every `λ > 0`. -/
theorem stat_sol (hl : 0 < lam) : Stat X a lam (solL X a lam) (solR X a lam) := by
  have hA : Amat X lam *ᵥ solL X a lam = a := by
    rw [solL, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Amat_det_ne hl)), one_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Amat_mulVec] at hA
    rw [solR, mulVec_neg, mulVec_smul, eq_neg_add_iff_add_eq, add_comm]
    exact hA
  · rw [solR, smul_neg, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

section Bounds

variable {ℓ : Fin n → ℝ} {r : Fin p → ℝ} (hl : 0 < lam) (h : Stat X a lam ℓ r)
include hl h

lemma Stat.r_eq : r = -(lam⁻¹ • (Xᵀ *ᵥ ℓ)) := by
  rw [← smul_neg, ← h.2, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]

/-- `ℓᵀXr = −λ⁻¹‖Xᵀℓ‖²`. -/
lemma Stat.zeta : ℓ ⬝ᵥ (X *ᵥ r) = -lam⁻¹ * ((Xᵀ *ᵥ ℓ) ⬝ᵥ (Xᵀ *ᵥ ℓ)) := by
  rw [dot_mulVec_T, h.r_eq hl, dotProduct_neg, dotProduct_smul, smul_eq_mul]; ring

/-- `Xᵀa = y + λ⁻¹XᵀXy` with `y = Xᵀℓ`. -/
lemma Stat.yeq : Xᵀ *ᵥ a = Xᵀ *ᵥ ℓ + lam⁻¹ • (Xᵀ *ᵥ (X *ᵥ (Xᵀ *ᵥ ℓ))) := by
  have hℓ : ℓ = a - lam⁻¹ • (X *ᵥ (Xᵀ *ᵥ ℓ)) := by
    have h1 := h.1
    rw [h.r_eq hl, mulVec_neg, mulVec_smul] at h1
    rw [sub_eq_neg_add]; exact h1.trans (add_comm _ _) |>.trans (by abel)
  calc Xᵀ *ᵥ a = Xᵀ *ᵥ (a - lam⁻¹ • (X *ᵥ (Xᵀ *ᵥ ℓ))) + lam⁻¹ • (Xᵀ *ᵥ (X *ᵥ (Xᵀ *ᵥ ℓ))) := by
        rw [mulVec_sub, mulVec_smul]; abel
    _ = _ := by rw [← hℓ]

/-- **Upper bound** `‖Xᵀℓ‖² ≤ ‖Xᵀa‖²`. -/
lemma Stat.upper : (Xᵀ *ᵥ ℓ) ⬝ᵥ (Xᵀ *ᵥ ℓ) ≤ (Xᵀ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ a) :=
  contr (h.yeq hl) (by
    rw [dotProduct_smul, smul_eq_mul, dot_mulVecT]
    exact mul_nonneg (inv_nonneg.2 hl.le) (dd_nonneg _))

/-- `‖XXᵀℓ‖² ≤ ‖XXᵀa‖²`. -/
lemma Stat.upperz : (X *ᵥ (Xᵀ *ᵥ ℓ)) ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ ℓ)) ≤ (X *ᵥ (Xᵀ *ᵥ a)) ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ a)) := by
  refine contr (c := lam⁻¹ • (X *ᵥ (Xᵀ *ᵥ (X *ᵥ (Xᵀ *ᵥ ℓ))))) ?_ ?_
  · rw [h.yeq hl, mulVec_add, mulVec_smul]
  · rw [dotProduct_smul, smul_eq_mul, dot_mulVec_T]
    exact mul_nonneg (inv_nonneg.2 hl.le) (dd_nonneg _)

/-- **Lower bound** `‖Xᵀℓ‖² ≥ ‖Xᵀa‖² − 2λ⁻¹‖XXᵀa‖²`. -/
lemma Stat.lower : (Xᵀ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ a) - 2 * lam⁻¹ * ((X *ᵥ (Xᵀ *ᵥ a)) ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ a))) ≤
    (Xᵀ *ᵥ ℓ) ⬝ᵥ (Xᵀ *ᵥ ℓ) := by
  set y := Xᵀ *ᵥ ℓ
  set u := Xᵀ *ᵥ a
  set z := X *ᵥ y
  set w := X *ᵥ u
  set v := Xᵀ *ᵥ z
  set c := lam⁻¹
  have hy : y = u - c • v := eq_sub_of_add_eq (h.yeq hl).symm
  have huv : u ⬝ᵥ v = w ⬝ᵥ z := dot_mulVecT X u z
  have e : y ⬝ᵥ y = u ⬝ᵥ u - 2 * c * (w ⬝ᵥ z) + c ^ 2 * (v ⬝ᵥ v) := by
    rw [hy, ← huv]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v u]
    ring
  have hwz : 2 * (w ⬝ᵥ z) ≤ w ⬝ᵥ w + z ⬝ᵥ z := by
    have := dd_nonneg (w - z)
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm z w] at this
    linarith
  have hzw : z ⬝ᵥ z ≤ w ⬝ᵥ w := h.upperz hl
  have hc : 0 ≤ c := inv_nonneg.2 hl.le
  have hvv := dd_nonneg v
  have h1 : c * (2 * (w ⬝ᵥ z)) ≤ c * (2 * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left (by linarith) hc
  have h2 : 0 ≤ c ^ 2 * (v ⬝ᵥ v) := mul_nonneg (sq_nonneg c) hvv
  rw [e]; nlinarith

/-- The `s = 1` observable is bounded above: `ℓᵀXr ≤ −λ⁻¹‖Xᵀa‖² + 2λ⁻²‖XXᵀa‖²`. -/
lemma Stat.zeta_le : ℓ ⬝ᵥ (X *ᵥ r) ≤
    -lam⁻¹ * ((Xᵀ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ a)) + 2 * lam⁻¹ ^ 2 * ((X *ᵥ (Xᵀ *ᵥ a)) ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ a))) := by
  rw [h.zeta hl]
  have := h.lower hl
  have hc : 0 ≤ lam⁻¹ := inv_nonneg.2 hl.le
  nlinarith

/-- And below: `ℓᵀXr ≥ −λ⁻¹‖Xᵀa‖²`. -/
lemma Stat.le_zeta : -lam⁻¹ * ((Xᵀ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ a)) ≤ ℓ ⬝ᵥ (X *ᵥ r) := by
  rw [h.zeta hl]
  have := h.upper hl
  have hc : 0 ≤ lam⁻¹ := inv_nonneg.2 hl.le
  nlinarith

end Bounds

/-- With `‖Xv‖² ≤ κ‖v‖²`: `‖Xᵀa‖² ≤ κ‖a‖²`. -/
lemma uu_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ v, (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ κ * (v ⬝ᵥ v)) :
    (Xᵀ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ a) ≤ κ * (a ⬝ᵥ a) := by
  set u := Xᵀ *ᵥ a
  set w := X *ᵥ u
  have e1 : u ⬝ᵥ u = a ⬝ᵥ w := (dot_mulVec_T X a u).symm
  have e2 : w ⬝ᵥ w ≤ κ * (u ⬝ᵥ u) := hκ u
  rcases hκ0.lt_or_eq with hκ | hκ
  · have e3 := dd_nonneg (κ • a - w)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w a] at e3
    have : κ * (u ⬝ᵥ u) ≤ κ * (κ * (a ⬝ᵥ a)) := by nlinarith
    exact le_of_mul_le_mul_left this hκ
  · subst hκ
    have hw : w = 0 := dd_eq_zero (le_antisymm (by simpa using e2) (dd_nonneg w))
    rw [e1, hw, dotProduct_zero, zero_mul]

/-- With `‖Xv‖² ≤ κ‖v‖²`: `‖XXᵀa‖² ≤ κ²‖a‖²`. -/
lemma ww_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ v, (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ κ * (v ⬝ᵥ v)) :
    (X *ᵥ (Xᵀ *ᵥ a)) ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ a)) ≤ κ ^ 2 * (a ⬝ᵥ a) := by
  calc _ ≤ κ * ((Xᵀ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ a)) := hκ _
    _ ≤ κ * (κ * (a ⬝ᵥ a)) := mul_le_mul_of_nonneg_left (uu_le hκ0 hκ) hκ0
    _ = _ := by ring

end Det

/-! ### Gaussian moments -/

section Moments

variable {D : ℕ}

lemma integral_coord (a : Fin D) : ∫ x, x a ∂(gaussPi D) = 0 := by
  have mp := measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) a
  have h := integral_map (μ := gaussPi D) mp.measurable.aemeasurable (f := fun t : ℝ => t)
    aestronglyMeasurable_id
  rw [mp.map_eq] at h
  rw [← h]; exact integral_id_gaussianReal

lemma integrable_coord (a : Fin D) : Integrable (fun x : Fin D → ℝ => x a) (gaussPi D) :=
  (memLp_coord_gauss a).integrable (by norm_num)

lemma integrable_coord_mul (a b : Fin D) : Integrable (fun x : Fin D → ℝ => x a * x b) (gaussPi D) :=
  ((polyGrowth_of_abs_le_norm (f := fun x : Fin D → ℝ => x b)
    fun x => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x _).mul_coord a).integrable
    (Continuous.aestronglyMeasurable (by fun_prop))

/-- `E x_a x_b = δ_ab`. -/
lemma integral_coord_mul (a b : Fin D) :
    ∫ x, x a * x b ∂(gaussPi D) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left_iff.2 (fun h => (h rfl).elim)]; simpa [sq] using integral_coord_sq (D := D) a
  rw [ite_cond_eq_false _ _ (eq_false hab)]
  set φ : (Fin D → ℝ) → (Fin D → ℝ) := fun x i => if i = a then -x i else x i
  have mp : MeasurePreserving φ (gaussPi D) (gaussPi D) := by
    have hi : ∀ i : Fin D, MeasurePreserving (fun t : ℝ => if i = a then -t else t)
        (gaussianReal 0 1) (gaussianReal 0 1) := fun i => by
      by_cases hia : i = a
      · simp only [hia, ite_true]
        exact ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
      · simp only [hia, ite_false]
        exact MeasurePreserving.id _
    exact measurePreserving_pi _ _ hi
  have h := integral_map (μ := gaussPi D) mp.measurable.aemeasurable
    (f := fun x : Fin D → ℝ => x a * x b) (Continuous.aestronglyMeasurable (by fun_prop))
  rw [mp.map_eq] at h
  have e : (fun x => φ x a * φ x b) = fun x => -(x a * x b) := by
    funext x; simp [φ, Ne.symm hab]
  simp only [e, integral_neg] at h
  linarith

lemma integrable_lin {m : ℕ} (f : Fin m → Fin D) (c : Fin m → ℝ) :
    Integrable (fun x : Fin D → ℝ => ∑ i, c i * x (f i)) (gaussPi D) :=
  integrable_finsetSum _ fun i _ => (integrable_coord (f i)).const_mul (c i)

/-- `E Σ c_i x_{f i} = 0`. -/
lemma integral_lin {m : ℕ} (f : Fin m → Fin D) (c : Fin m → ℝ) :
    ∫ x, ∑ i, c i * x (f i) ∂(gaussPi D) = 0 := by
  rw [integral_finsetSum _ fun i _ => (integrable_coord (f i)).const_mul (c i)]
  simp [integral_const_mul, integral_coord]

lemma lin_sq_expand {m : ℕ} (f : Fin m → Fin D) (c : Fin m → ℝ) (x : Fin D → ℝ) :
    (∑ i, c i * x (f i)) ^ 2 = ∑ i, ∑ k, (c i * c k) * (x (f i) * x (f k)) := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

lemma integrable_lin_sq {m : ℕ} (f : Fin m → Fin D) (c : Fin m → ℝ) :
    Integrable (fun x : Fin D → ℝ => (∑ i, c i * x (f i)) ^ 2) (gaussPi D) := by
  simp_rw [lin_sq_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    (integrable_coord_mul _ _).const_mul _

/-- `E (Σ c_i x_{f i})² = Σ c_i²` for injective `f`. -/
lemma integral_lin_sq {m : ℕ} (f : Fin m → Fin D) (hf : Function.Injective f) (c : Fin m → ℝ) :
    ∫ x, (∑ i, c i * x (f i)) ^ 2 ∂(gaussPi D) = ∑ i, c i ^ 2 := by
  simp_rw [lin_sq_expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    (integrable_coord_mul _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (integrable_coord_mul _ _).const_mul _]
  simp only [integral_const_mul, integral_coord_mul, hf.eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

end Moments

/-! ### The Gaussian matrix `X = G/√p` -/

section Gauss

variable {n p : ℕ}

lemma iG_inj {i i' : Fin n} {j j' : Fin p} (h : iG (n := n) (p := p) i j = iG i' j') :
    i = i' ∧ j = j' := by
  have : finProdFinEquiv (i, j) = finProdFinEquiv (i', j') := by
    apply Fin.ext; simpa [iG] using congrArg Fin.val h
  simpa using finProdFinEquiv.injective this

/-- `X = G/√p`. -/
noncomputable def Xm (x : Fin (n * p + p + n + 1) → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  (√(p : ℝ))⁻¹ • Gx x

lemma continuous_Xm : Continuous (Xm (n := n) (p := p)) := by
  have hG : Continuous (Gx (n := n) (p := p)) := continuous_matrix fun i j => continuous_apply (iG i j)
  show Continuous fun x => (√(p : ℝ))⁻¹ • Gx x
  exact hG.const_smul ((√(p : ℝ))⁻¹)

lemma Xm_mulVec_apply (x : Fin (n * p + p + n + 1) → ℝ) (r : Fin p → ℝ) (i : Fin n) :
    (Xm x *ᵥ r) i = (√(p : ℝ))⁻¹ * ∑ j, r j * x (iG i j) := by
  simp only [Xm, mulVec, dotProduct, Matrix.smul_apply, Gx, of_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma XmT_mulVec_apply (x : Fin (n * p + p + n + 1) → ℝ) (a : Fin n → ℝ) (j : Fin p) :
    ((Xm x)ᵀ *ᵥ a) j = (√(p : ℝ))⁻¹ * ∑ i, a i * x (iG i j) := by
  simp only [Xm, transpose_smul, mulVec, dotProduct, Matrix.smul_apply, transpose_apply, Gx, of_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma inv_sqrt_sq (p : ℕ) : ((√(p : ℝ))⁻¹) ^ 2 = (p : ℝ)⁻¹ := by
  rw [inv_pow, sq_sqrt (Nat.cast_nonneg _)]

/-- `‖Xr‖² = p⁻¹ Σ_i (Σ_j r_j G_ij)²`. -/
lemma Xm_sq (x : Fin (n * p + p + n + 1) → ℝ) (r : Fin p → ℝ) :
    (Xm x *ᵥ r) ⬝ᵥ (Xm x *ᵥ r) = ∑ i, (p : ℝ)⁻¹ * (∑ j, r j * x (iG i j)) ^ 2 := by
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Xm_mulVec_apply, ← inv_sqrt_sq]; ring

lemma XmT_sq (x : Fin (n * p + p + n + 1) → ℝ) (a : Fin n → ℝ) :
    ((Xm x)ᵀ *ᵥ a) ⬝ᵥ ((Xm x)ᵀ *ᵥ a) = ∑ j, (p : ℝ)⁻¹ * (∑ i, a i * x (iG i j)) ^ 2 := by
  unfold dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [XmT_mulVec_apply, ← inv_sqrt_sq]; ring

lemma integrable_Xm_sq (r : Fin p → ℝ) :
    Integrable (fun x => (Xm (n := n) x *ᵥ r) ⬝ᵥ (Xm x *ᵥ r)) (gaussPi (n * p + p + n + 1)) := by
  simp_rw [Xm_sq]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_lin_sq (fun j => iG i j) r).const_mul _

lemma integrable_XmT_sq (a : Fin n → ℝ) :
    Integrable (fun x => ((Xm (p := p) x)ᵀ *ᵥ a) ⬝ᵥ ((Xm x)ᵀ *ᵥ a)) (gaussPi (n * p + p + n + 1)) := by
  simp_rw [XmT_sq]
  exact integrable_finsetSum _ fun j _ =>
    (integrable_lin_sq (fun i => iG i j) a).const_mul _

lemma dd_eq_sum_sq {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = ∑ i, v i ^ 2 := by
  unfold dotProduct; simp [sq]

/-- `E‖Xr‖² = (n/p)‖r‖²`. -/
lemma integral_Xm_sq (r : Fin p → ℝ) :
    ∫ x, (Xm (n := n) x *ᵥ r) ⬝ᵥ (Xm x *ᵥ r) ∂(gaussPi (n * p + p + n + 1)) =
      (n : ℝ) / p * (r ⬝ᵥ r) := by
  simp_rw [Xm_sq]
  rw [integral_finsetSum _ fun i _ => (integrable_lin_sq (fun j => iG i j) r).const_mul _]
  simp only [integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ => by
    rw [integral_lin_sq (fun j => iG i j) (fun j j' h => (iG_inj h).2) r]]
  simp [dd_eq_sum_sq]; ring

/-- `E‖Xᵀa‖² = ‖a‖²` (`p > 0`). -/
lemma integral_XmT_sq (hp : 0 < p) (a : Fin n → ℝ) :
    ∫ x, ((Xm (p := p) x)ᵀ *ᵥ a) ⬝ᵥ ((Xm x)ᵀ *ᵥ a) ∂(gaussPi (n * p + p + n + 1)) = a ⬝ᵥ a := by
  simp_rw [XmT_sq]
  rw [integral_finsetSum _ fun j _ => (integrable_lin_sq (fun i => iG i j) a).const_mul _]
  simp only [integral_const_mul]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [integral_lin_sq (fun i => iG i j) (fun i i' h => (iG_inj h).1) a]]
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [dd_eq_sum_sq]; field_simp

/-- `E ℓᵀXr = 0` for fixed `ℓ`, `r`. -/
lemma integral_bil (ℓ : Fin n → ℝ) (r : Fin p → ℝ) :
    ∫ x, ℓ ⬝ᵥ (Xm x *ᵥ r) ∂(gaussPi (n * p + p + n + 1)) = 0 := by
  have e : ∀ x, ℓ ⬝ᵥ (Xm x *ᵥ r) =
      ∑ k : Fin n × Fin p, (ℓ k.1 * (√(p : ℝ))⁻¹ * r k.2) * x (iG k.1 k.2) := by
    intro x
    unfold dotProduct
    simp only [Xm_mulVec_apply, Finset.mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => (integrable_coord _).const_mul _]
  simp [integral_const_mul, integral_coord]

/-- `‖Xv‖² ≤ (‖G‖²/p)‖v‖²`. -/
lemma Xm_opnorm (x : Fin (n * p + p + n + 1) → ℝ) (v : Fin p → ℝ) :
    (Xm x *ᵥ v) ⬝ᵥ (Xm x *ᵥ v) ≤ gop (n := n) (p := p) x ^ 2 / p * (v ⬝ᵥ v) := by
  have h := (GxL (n := n) (p := p) x).le_opNorm (WithLp.toLp 2 v)
  rw [norm_eq_enrm, norm_eq_enrm, GxL_apply, WithLp.ofLp_toLp] at h
  have hs : enrm (Gv x v) ^ 2 ≤ (gop x * enrm v) ^ 2 := pow_le_pow_left₀ (enrm_nonneg _) h 2
  have e1 : ∀ {d : ℕ} (u : Fin d → ℝ), enrm u ^ 2 = u ⬝ᵥ u := fun u => by
    rw [sq, enrm_mul_self]; rfl
  rw [mul_pow, e1, e1] at hs
  have hG : Gx x *ᵥ v = Gv x v := by ext i; simp [Gx, Gv, mulVec, dotProduct]
  rw [Xm, smul_mulVec, hG, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_sqrt_sq, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))

lemma integrable_gop_pow (k : ℕ) :
    Integrable (fun x => gop (n := n) (p := p) x ^ k) (gaussPi (n * p + p + n + 1)) := by
  set L := LinearMap.toContinuousLinearMap (GxL (n := n) (p := p))
  refine PolyGrowth.integrable ⟨‖L‖ ^ k, k, fun x => ?_⟩ (continuous_gop.pow k).aestronglyMeasurable
  have h1 : gop x ≤ ‖L‖ * ‖x‖ := by
    have : gop (n := n) (p := p) x = ‖L x‖ := rfl
    rw [this]; exact L.le_opNorm x
  rw [abs_of_nonneg (pow_nonneg (gop_nonneg x) k), ← mul_pow]
  exact pow_le_pow_left₀ (gop_nonneg x) (h1.trans (mul_le_mul_of_nonneg_left (by linarith)
    (norm_nonneg L))) k

end Gauss

/-! ### `rem:necessity` (a) -/

section Main

variable {n p : ℕ}

/-- The `s = 1` observable `ℓ₁ᵀXr₁` at the saddle point of `Ωr` with `X = G/√p`. -/
noncomputable def zeta1 (a : Fin n → ℝ) (lam : ℝ) (x : Fin (n * p + p + n + 1) → ℝ) : ℝ :=
  solL (Xm x) a lam ⬝ᵥ (Xm x *ᵥ solR (Xm x) a lam)

/-- The constant `C = 512·Eγ⁴·(n² + p²)/p²`; for `n = αp` it equals `512·Eγ⁴·(α² + 1)`. -/
noncomputable def Cnp (n p : ℕ) : ℝ := 512 * gm 2 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2) / (p : ℝ) ^ 2

lemma continuous_zeta1 {lam : ℝ} (hl : 0 < lam) (a : Fin n → ℝ) :
    Continuous (zeta1 (p := p) a lam) := by
  have hX := continuous_Xm (n := n) (p := p)
  have hA : Continuous fun x => Amat (Xm (n := n) (p := p) x) lam := by
    have e : (fun x => Amat (Xm (n := n) (p := p) x) lam) = fun x => 1 + lam⁻¹ • (Xm x * (Xm x)ᵀ) := rfl
    rw [e]; exact continuous_const.add ((hX.matrix_mul hX.matrix_transpose).const_smul lam⁻¹)
  have hinv : Continuous fun x => (Amat (Xm (n := n) (p := p) x) lam)⁻¹ := by
    have e : (fun x => (Amat (Xm (n := n) (p := p) x) lam)⁻¹) =
        fun x => ((Amat (Xm x) lam).det)⁻¹ • (Amat (Xm x) lam).adjugate := by
      funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    exact (hA.matrix_det.inv₀ fun x => Amat_det_ne hl).smul hA.matrix_adjugate
  have hL : Continuous fun x => solL (Xm (n := n) (p := p) x) a lam :=
    hinv.matrix_mulVec continuous_const
  have hR : Continuous fun x => solR (Xm (n := n) (p := p) x) a lam := by
    show Continuous fun x => -(lam⁻¹ • ((Xm (n := n) (p := p) x)ᵀ *ᵥ solL (Xm x) a lam))
    exact ((hX.matrix_transpose.matrix_mulVec hL).const_smul lam⁻¹).neg
  exact hL.dotProduct (hX.matrix_mulVec hR)

/-- **`rem:necessity` (a), the `s = 1` side**: for every `n, p ≥ 1`, `λ > 0` and every `a`,
`E n⁻¹ℓ₁ᵀXr₁ ≤ −(‖a‖²/(nλ))(1 − 2C/λ)`. -/
theorem rem_necessity_a (hn : 0 < n) (hp : 0 < p) {lam : ℝ} (hl : 0 < lam) (a : Fin n → ℝ) :
    ∫ x, (n : ℝ)⁻¹ * zeta1 (p := p) a lam x ∂(gaussPi (n * p + p + n + 1)) ≤
      -(a ⬝ᵥ a) / (n * lam) * (1 - 2 * Cnp n p / lam) := by
  set μ := gaussPi (n * p + p + n + 1)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- pointwise bound
  have hpt : ∀ x, zeta1 (p := p) a lam x ≤ -lam⁻¹ * (((Xm x)ᵀ *ᵥ a) ⬝ᵥ ((Xm x)ᵀ *ᵥ a)) +
      2 * lam⁻¹ ^ 2 * (a ⬝ᵥ a) * (p : ℝ)⁻¹ ^ 2 * gop (n := n) (p := p) x ^ 4 := by
    intro x
    have h := (stat_sol (X := Xm x) (a := a) hl).zeta_le hl
    have hw := ww_le (X := Xm x) (a := a) (by positivity) (Xm_opnorm x)
    have hc : 0 ≤ 2 * lam⁻¹ ^ 2 := by positivity
    calc zeta1 a lam x ≤ _ := h
      _ ≤ -lam⁻¹ * (((Xm x)ᵀ *ᵥ a) ⬝ᵥ ((Xm x)ᵀ *ᵥ a)) +
          2 * lam⁻¹ ^ 2 * ((gop x ^ 2 / p) ^ 2 * (a ⬝ᵥ a)) := by gcongr
      _ = _ := by rw [div_pow, div_eq_mul_inv]; ring
  have hint1 : Integrable (zeta1 (p := p) a lam) μ := by
    refine Integrable.mono' ((integrable_XmT_sq (p := p) a).const_mul lam⁻¹)
      (continuous_zeta1 hl a).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have h1 := (stat_sol (X := Xm x) (a := a) hl).le_zeta hl
    have h2 : zeta1 (p := p) a lam x ≤ 0 := by
      rw [zeta1, (stat_sol (X := Xm x) (a := a) hl).zeta hl]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (inv_nonneg.2 hl.le)) (dd_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonpos h2]
    simp only [zeta1] at h2 ⊢; linarith
  have hint2 : Integrable (fun x => -lam⁻¹ * (((Xm (n := n) (p := p) x)ᵀ *ᵥ a) ⬝ᵥ ((Xm x)ᵀ *ᵥ a)) +
      2 * lam⁻¹ ^ 2 * (a ⬝ᵥ a) * (p : ℝ)⁻¹ ^ 2 * gop (n := n) (p := p) x ^ 4) μ :=
    ((integrable_XmT_sq a).const_mul _).add ((integrable_gop_pow 4).const_mul _)
  have hmono := integral_mono hint1 hint2 hpt
  rw [integral_add ((integrable_XmT_sq a).const_mul _) ((integrable_gop_pow 4).const_mul _),
    integral_const_mul, integral_const_mul, integral_XmT_sq hp] at hmono
  have hmom : ∫ x, gop (n := n) (p := p) x ^ 4 ∂μ ≤ 512 * gm 2 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2) := by
    have := opnorm_moment (n := n) (p := p) hn hp (q := 2) (by norm_num)
    norm_num at this ⊢; linarith
  have haa := dd_nonneg a
  have hK : 0 ≤ 2 * lam⁻¹ ^ 2 * (a ⬝ᵥ a) * (p : ℝ)⁻¹ ^ 2 := by positivity
  have hC : (p : ℝ)⁻¹ ^ 2 * (512 * gm 2 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) = Cnp n p := by
    rw [Cnp]; field_simp
  rw [integral_const_mul]
  have hfin : ∫ x, zeta1 (p := p) a lam x ∂μ ≤
      -lam⁻¹ * (a ⬝ᵥ a) + 2 * lam⁻¹ ^ 2 * (a ⬝ᵥ a) * Cnp n p := by
    rw [← hC]
    calc _ ≤ _ := hmono
      _ ≤ -lam⁻¹ * (a ⬝ᵥ a) + 2 * lam⁻¹ ^ 2 * (a ⬝ᵥ a) * (p : ℝ)⁻¹ ^ 2 *
          (512 * gm 2 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) := by gcongr
      _ = _ := by ring
  calc (n : ℝ)⁻¹ * ∫ x, zeta1 (p := p) a lam x ∂μ ≤
        (n : ℝ)⁻¹ * (-lam⁻¹ * (a ⬝ᵥ a) + 2 * lam⁻¹ ^ 2 * (a ⬝ᵥ a) * Cnp n p) :=
        mul_le_mul_of_nonneg_left hfin (inv_nonneg.2 hn'.le)
    _ = _ := by field_simp; ring

/-- **The order-one gap.** With `‖a‖² = n` and `λ ≥ 4C`, `E n⁻¹ℓ₁ᵀXr₁ ≤ −1/(2λ)`. -/
theorem rem_necessity_a' (hn : 0 < n) (hp : 0 < p) {lam : ℝ} (hl : 0 < lam) (a : Fin n → ℝ)
    (ha : a ⬝ᵥ a = n) (hlam : 4 * Cnp n p ≤ lam) :
    ∫ x, (n : ℝ)⁻¹ * zeta1 (p := p) a lam x ∂(gaussPi (n * p + p + n + 1)) ≤ -1 / (2 * lam) := by
  refine (rem_necessity_a hn hp hl a).trans ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ha]
  have h1 : 2 * Cnp n p / lam ≤ 1 / 2 := by rw [div_le_iff₀ hl]; linarith
  have e : -(n : ℝ) / (n * lam) = -1 / lam := by field_simp
  rw [e]
  have : -1 / lam * (1 - 2 * Cnp n p / lam) ≤ -1 / lam * (1 / 2) :=
    mul_le_mul_of_nonpos_left (by linarith) (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  calc _ ≤ _ := this
    _ = _ := by field_simp

/-- **`s = 0` side: `E n⁻¹ℓ₀ᵀXr₀ = 0`** for every `(ℓ₀, r₀)` independent of `X`, i.e. a function of the
first factor of a product space whose second factor carries `X`. -/
theorem indep_zero {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [SFinite ν]
    (ℓ₀ : Ω' → Fin n → ℝ) (r₀ : Ω' → Fin p → ℝ)
    (hint : Integrable (fun z : Ω' × (Fin (n * p + p + n + 1) → ℝ) =>
      (n : ℝ)⁻¹ * (ℓ₀ z.1 ⬝ᵥ (Xm z.2 *ᵥ r₀ z.1))) (ν.prod (gaussPi (n * p + p + n + 1)))) :
    ∫ z, (n : ℝ)⁻¹ * (ℓ₀ z.1 ⬝ᵥ (Xm z.2 *ᵥ r₀ z.1)) ∂(ν.prod (gaussPi (n * p + p + n + 1))) = 0 := by
  rw [integral_prod _ hint]
  simp [integral_const_mul, integral_bil]

/-- **The exact identity of the remark: `E n⁻¹‖Xr₀‖² = E p⁻¹‖r₀‖²`** (that is `E ζ(x₀) = E tr Γ_R(x₀)`) for
every `r₀` independent of `X`. -/
theorem indep_sq (hn : 0 < n) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [SFinite ν]
    (r₀ : Ω' → Fin p → ℝ)
    (hint : Integrable (fun z : Ω' × (Fin (n * p + p + n + 1) → ℝ) =>
      (n : ℝ)⁻¹ * ((Xm z.2 *ᵥ r₀ z.1) ⬝ᵥ (Xm z.2 *ᵥ r₀ z.1))) (ν.prod (gaussPi (n * p + p + n + 1)))) :
    ∫ z, (n : ℝ)⁻¹ * ((Xm z.2 *ᵥ r₀ z.1) ⬝ᵥ (Xm z.2 *ᵥ r₀ z.1)) ∂(ν.prod (gaussPi (n * p + p + n + 1))) =
      ∫ ω, (p : ℝ)⁻¹ * (r₀ ω ⬝ᵥ r₀ ω) ∂ν := by
  rw [integral_prod _ hint]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [integral_const_mul, integral_Xm_sq]
  field_simp

/-- **`rem:necessity` (a), the gap**: under the hypotheses of `rem_necessity_a'`, for every `x₀ = (ℓ₀, r₀)`
independent of `X`, `E n⁻¹ℓ₁ᵀXr₁ − E n⁻¹ℓ₀ᵀXr₀ ≤ −1/(2λ)`, uniformly in the dimension when `n = αp`. -/
theorem rem_necessity_gap (hn : 0 < n) (hp : 0 < p) {lam : ℝ} (hl : 0 < lam) (a : Fin n → ℝ)
    (ha : a ⬝ᵥ a = n) (hlam : 4 * Cnp n p ≤ lam)
    {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [SFinite ν]
    (ℓ₀ : Ω' → Fin n → ℝ) (r₀ : Ω' → Fin p → ℝ)
    (hint : Integrable (fun z : Ω' × (Fin (n * p + p + n + 1) → ℝ) =>
      (n : ℝ)⁻¹ * (ℓ₀ z.1 ⬝ᵥ (Xm z.2 *ᵥ r₀ z.1))) (ν.prod (gaussPi (n * p + p + n + 1)))) :
    ∫ x, (n : ℝ)⁻¹ * zeta1 (p := p) a lam x ∂(gaussPi (n * p + p + n + 1)) -
      ∫ z, (n : ℝ)⁻¹ * (ℓ₀ z.1 ⬝ᵥ (Xm z.2 *ᵥ r₀ z.1)) ∂(ν.prod (gaussPi (n * p + p + n + 1))) ≤
      -1 / (2 * lam) := by
  rw [indep_zero ν ℓ₀ r₀ hint, sub_zero]
  exact rem_necessity_a' hn hp hl a ha hlam

/-- For `n = αp` the constant `C` does not depend on `p`: `C = 512·Eγ⁴·(α² + 1)`. -/
lemma Cnp_eq {α : ℝ} (hp : 0 < p) (hnα : (n : ℝ) = α * p) : Cnp n p = 512 * gm 2 * (α ^ 2 + 1) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Cnp, hnα]; field_simp

end Main

end FrozenCGMT.Necessity
