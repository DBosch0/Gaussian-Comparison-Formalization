/-
**The main results for a row-separable model** (Paper I, `thm:main`, `cor:rowlaw`).

With `R : RowSep C` and the decoupling of `Frozen/RowSep` at `s = 0`:
* `gf0_le`: `‖∇f_r(0)‖ ≤ c₁` for all rows gives `‖∇f(0)‖ ≤ c₁√(1+α⁻¹)·√n`;
* `h0_of_fp`: the fixed-point equations of `def:fp` for the row problems (`RowFP`) give `β(0) = 0`;
* `EV0_eq`: `E V(0) = n v̄₀` with `v̄₀ = n⁻¹ Σ_r E ω_r(x^{(r)})`.
The row inputs are fixed (the `f_r` are deterministic), so the expectations over the row law in `def:fp` are the row
averages `n⁻¹Σ_i`, `p⁻¹Σ_j` of Gaussian expectations.
-/
import FrozenCGMT.Frozen.RowSep

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (bd vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS
local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'

lemma thS0_fst (g : Fin (N + 1) → ℝ) : (θs 0 g).1 = 0 := by
  simp [Frozen.Core.thS, Frozen.Core.th]

/-! ### Integrability on a general model -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma continuous_thS_in_g (s : ℝ) : Continuous (fun g : Fin (N + 1) → ℝ => θs s g) := by
  unfold Frozen.Core.thS Frozen.Core.th; fun_prop

lemma int_X_comp (m' : Frozen.Model E N) {F : E → ℝ} (hF : PolyGrowth F) (hc : Continuous F)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : Integrable (fun g => F (m'.X (θs s g))) γ := by
  refine (hF.comp (K := m'.μ⁻¹ * (m'.Kn + ‖m'.gf 0‖)) fun g => ?_).integrable
    (hc.comp (m'.differentiable_X.continuous.comp (continuous_thS_in_g s))).aestronglyMeasurable
  have h := m'.norm_X_thS_le hs g
  have := m'.Kn_nonneg; have := norm_nonneg g; have := norm_nonneg (m'.gf 0)
  have hμ := inv_nonneg.2 m'.hμ.le
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hμ

lemma int_HiX_entry (m' : Frozen.Model E N) (s : ℝ) (u v : E) :
    Integrable (fun g => ⟪u, m'.HiX (θs s g) v⟫) γ := by
  refine PolyGrowth.integrable (F := fun g => ⟪u, m'.HiX (θs s g) v⟫)
    ⟨‖u‖ * (m'.μ⁻¹ * ‖v‖), 0, fun g => ?_⟩ ?_
  · rw [pow_zero, mul_one]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((m'.HiX _).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (m'.norm_HiX_le _) (norm_nonneg _))
  · exact (continuous_const.inner (((m'.contDiff_HiX.continuous.comp
      (continuous_thS_in_g s)).clm_apply continuous_const))).aestronglyMeasurable

end Abstract

lemma apply_eq_inner (y : EK) (a : K) : y a = ⟪EuclideanSpace.single a (1:ℝ), y⟫ := by
  rw [EuclideanSpace.inner_single_left]; simp

lemma pg_coord_mul (a b : K) : PolyGrowth (fun y : EK => y a * y b) := by
  refine ⟨1, 2, fun y => ?_⟩
  simp_rw [apply_eq_inner]
  rw [abs_mul]
  have h1 := abs_real_inner_le_norm (EuclideanSpace.single a (1:ℝ)) y
  have h2 := abs_real_inner_le_norm (EuclideanSpace.single b (1:ℝ)) y
  simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, one_mul] at h1 h2
  have := norm_nonneg y
  nlinarith [abs_nonneg ⟪EuclideanSpace.single a (1:ℝ), y⟫, abs_nonneg ⟪EuclideanSpace.single b (1:ℝ), y⟫]

lemma continuous_coord_mul (a b : K) : Continuous (fun y : EK => y a * y b) := by
  simp_rw [apply_eq_inner]; fun_prop

/-! ### `‖∇f(0)‖ ≤ c₀√n` -/

lemma gf0_le {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (Q : Consts ι κ) {c₁ : ℝ}
    (hc₁ : 0 ≤ c₁) (hg : ∀ r, ‖R.gr r 0‖ ≤ c₁) :
    ‖m.gf 0‖ ≤ c₁ * Real.sqrt (1 + Q.α⁻¹) * Real.sqrt nR := by
  have hn := nR_pos Q
  have hα := Q.hα
  have e : m.gf 0 = ∑ r, embL r (R.gr r 0) := by rw [R.hgf 0]; simp
  have hsq : ‖m.gf 0‖ ^ 2 ≤ (c₁ * Real.sqrt (1 + Q.α⁻¹) * Real.sqrt nR) ^ 2 := by
    rw [e, norm_sum_embL_sq]
    calc ∑ r, ‖R.gr r 0‖ ^ 2 ≤ ∑ _r : ι ⊕ κ, c₁ ^ 2 :=
          Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hg r) 2
      _ = (nR + pR) * c₁ ^ 2 := by simp [Finset.sum_const, Fintype.card_sum]
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn.le]
          have hp : pR = nR / Q.α := by rw [Q.hnp]; field_simp
          rw [hp]; field_simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-! ### The fixed point and `β(0) = 0` -/

/-- The saddle point of row `r` at `s = 0`. -/
noncomputable abbrev xr {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (r : ι ⊕ κ)
    (g : Fin (N + 1) → ℝ) : EK :=
  (R.rowModel r).X (θs 0 g)

/-- **`def:fp` for the row problems**: `Q_L = n⁻¹Σ_i E ℓ^{(i)}ℓ^{(i)ᵀ}`, `Q_R = p⁻¹Σ_j E ρ^{(j)}ρ^{(j)ᵀ}`,
`χ⁰_L = n⁻¹Σ_i E (H^{(i)})⁻¹`, `χ⁰_R = p⁻¹Σ_j E (H^{(j)})⁻¹`. The Onsager blocks `S_L = −χ⁰_R/2`,
`S_R = −αχ⁰_L/2` are built into the row models through `Coords.hS0`. -/
structure RowFP {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) : Prop where
  hQL : ∀ a b, nR⁻¹ * ∑ i, ∫ g, xr R (Sum.inl i) g a * xr R (Sum.inl i) g b ∂γ = C.QL a b
  hQR : ∀ a b, pR⁻¹ * ∑ j, ∫ g, xr R (Sum.inr j) g a * xr R (Sum.inr j) g b ∂γ = C.QR a b
  hχL : ∀ a b, nR⁻¹ * ∑ i, ∫ g, (R.rowModel (Sum.inl i)).HiX (θs 0 g)
    (EuclideanSpace.single b 1) a ∂γ = C.χ0L a b
  hχR : ∀ a b, pR⁻¹ * ∑ j, ∫ g, (R.rowModel (Sum.inr j)).HiX (θs 0 g)
    (EuclideanSpace.single b 1) a ∂γ = C.χ0R a b

lemma int_xr_mul {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (r : ι ⊕ κ) (a b : K) :
    Integrable (fun g => xr R r g a * xr R r g b) γ :=
  int_X_comp (R.rowModel r) (pg_coord_mul a b) (continuous_coord_mul a b) ⟨le_rfl, zero_le_one⟩

lemma int_HiX_r {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (r : ι ⊕ κ) (a b : K) :
    Integrable (fun g => (R.rowModel r).HiX (θs 0 g) (EuclideanSpace.single b 1) a) γ := by
  simp_rw [apply_eq_inner]; exact int_HiX_entry _ 0 _ _

lemma X_entry {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (g : Fin (N + 1) → ℝ)
    (r : ι ⊕ κ) (a : K) : ofLp (m.X (θs 0 g)) (r, a) = xr R r g a := by
  show _ = ((R.rowModel r).X (θs 0 g)) a
  rw [← rowL_X R _ (thS0_fst g) r]; rfl

/-- **`β(0) = 0` from the fixed point.** -/
theorem h0_of_fp {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (fp : RowFP R) :
    βv C 0 = 0 := by
  funext ⟨k, a, b⟩
  fin_cases k
  · simp only [Fin.zero_eta, βv_0, Pi.zero_apply]
    simp only [Est.ΓL, X_entry R]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => int_xr_mul R _ a b, fp.hQL, sub_self]
  · simp only [Fin.mk_one, βv_1, Pi.zero_apply]
    simp only [Est.ΓR, X_entry R]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => int_xr_mul R _ a b, fp.hQR, sub_self]
  · simp only [Fin.reduceFinMk, βv_2, Pi.zero_apply]
    simp only [Est.χL, Gm_rows R _ (thS0_fst _)]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => int_HiX_r R _ a b, fp.hχL, sub_self]
  · simp only [Fin.reduceFinMk, βv_3, Pi.zero_apply]
    simp only [Est.χR, Gm_rows R _ (thS0_fst _)]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => int_HiX_r R _ a b, fp.hχR, sub_self]

/-! ### The value at `s = 0` -/

/-- `v̄₀ = n⁻¹ Σ_r E ω_r(x^{(r)})`, i.e. `E ω^L(ℓ*) + α⁻¹ E ω^R(ρ*)` with the row averages. -/
noncomputable def vbar {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) : ℝ :=
  nR⁻¹ * ∑ r, ∫ g, (R.rowModel r).Ω (R.fr r) (θs 0 g) (xr R r g) ∂γ

lemma EV0_eq {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (Q : Consts ι κ) :
    ∫ g, m.Ω (fsum R) (θs 0 g) (m.X (θs 0 g)) ∂γ = nR * vbar R := by
  have hn := nR_pos Q
  have e : ∀ g, m.Ω (fsum R) (θs 0 g) (m.X (θs 0 g)) =
      ∑ r, (R.rowModel r).Ω (R.fr r) (θs 0 g) (xr R r g) := fun g => by
    rw [Ω_rows R _ (thS0_fst g)]; simp_rw [rowL_X R _ (thS0_fst g)]
  simp_rw [e]
  rw [integral_finsetSum _ fun r _ => ?_, vbar, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  exact (memLp_of_pg ((R.rowModel r).contDiff_FV (Real.sqrt 0) (Real.sqrt (1 - 0)) (R.hfr r)).continuous
    ((R.rowModel r).pg_FV (Real.sqrt 0) (Real.sqrt (1 - 0)) (R.pfr r))).integrable one_le_two

/-! ### The main results -/

/-- The constant `c₀ = c₁√(1+α⁻¹)` of `‖∇f(0)‖ ≤ c₀√n`. -/
noncomputable def c0r (Q : Consts ι κ) (c₁ : ℝ) : ℝ := c₁ * Real.sqrt (1 + Q.α⁻¹)

lemma c0r_nonneg (Q : Consts ι κ) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) : 0 ≤ c0r Q c₁ := by
  unfold c0r; positivity

lemma gf0_le' {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (Q : Consts ι κ) {c₁ : ℝ}
    (hc₁ : 0 ≤ c₁) (hg : ∀ r, ‖R.gr r 0‖ ≤ c₁) : ‖m.gf 0‖ ≤ c0r Q c₁ * Real.sqrt nR :=
  gf0_le R Q hc₁ hg

/-- **`thm:main`, first display, for a row-separable model**: under `MHyps`, the row fixed point and
`‖∇f_r(0)‖ ≤ c₁`, for all `s ∈ [0,1]`, `‖β(s)‖ ≤ n^{-1/2}(e^{K s} − 1)`. -/
theorem main_first [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) (R : RowSep C) (fp : RowFP R) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hg : ∀ r, ‖R.gr r 0‖ ≤ c₁) :
    let M := Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL)
    let V := (KΦ C Q + KΨ C Q) * M
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ ≤ Q.s⁻¹ * (Real.exp (Kc Q K M M (Cvar Q K V) * s) - 1) :=
  frozen_comparison_full H (c0r_nonneg Q hc₁) (gf0_le' R Q hc₁ hg) (h0_of_fp R fp)

/-- **`thm:main`, value bound**: `|E V(1) − n(v̄₀ + c⋆)| ≤ C`. -/
theorem main_value [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) (R : RowSep C) (fp : RowFP R) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hg : ∀ r, ‖R.gr r 0‖ ≤ c₁) :
    let M := Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL)
    let V := (KΦ C Q + KΨ C Q) * M
    let Kb := Kc Q K M M (Cvar Q K V)
    |∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ∂γ - nR * (vbar R + cstar C)| ≤
      Cvar Q K V ^ 2 * Real.exp Kb ^ 2 / Q.α + Q.μ⁻¹ * kR * Q.α * M := by
  intro M V Kb
  have h := frozen_value H (c0r_nonneg Q hc₁) (gf0_le' R Q hc₁ hg) (h0_of_fp R fp)
    (hasFDerivAt_fsum R) (pg_fsum R)
  rw [EV0_eq R Q] at h
  rwa [mul_add, ← sub_sub]

/-- The constant of `main_value`. -/
noncomputable def Cvr {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*)
    [Fintype K] [DecidableEq K] (c₁ : ℝ) : ℝ :=
  Cvar Q K ((KΦ C Q + KΨ C Q) * Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL)) ^ 2 *
      Real.exp (Kc Q K (Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL))
        (Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL))
        (Cvar Q K ((KΦ C Q + KΨ C Q) * Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL)))) ^ 2 /
      Q.α + Q.μ⁻¹ * kR * Q.α * Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL)

/-- **`thm:main`, value fluctuation**: `V(1)/n = v̄₀ + c⋆ + O_P(n^{-1/2})`:
`P(|V(1)/n − v̄₀ − c⋆| ≥ (C/√n + t)/√n) ≤ K_V/t²`. -/
theorem main_value_fluct [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) (R : RowSep C) (fp : RowFP R) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hg : ∀ r, ‖R.gr r 0‖ ≤ c₁) {t : ℝ} (ht : 0 < t) :
    γ {g | (Cvr C Q K c₁ / Q.s + t) / Q.s ≤
        |m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) / nR - (vbar R + cstar C)|} ≤
      ENNReal.ofReal (KV C Q (Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL)) / t ^ 2) := by
  have hn := nR_pos Q
  have hs := Q.s_pos
  have hs2 : Q.s ^ 2 = nR := Q.s_sq
  have hY := (memLp_V m (hasFDerivAt_fsum R) (pg_fsum R) 1).const_mul nR⁻¹
  have e : ∀ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) / nR =
      nR⁻¹ * m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) := fun g => by rw [div_eq_inv_mul]
  simp_rw [e]
  refine cheb_step hY hs ht ?_ ?_
  · rw [integral_const_mul]
    have h := main_value H R fp hc₁ hg
    simp only at h
    rw [div_div, ← sq, hs2]
    have : nR⁻¹ * ∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ∂γ - (vbar R + cstar C) =
        nR⁻¹ * (∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ∂γ - nR * (vbar R + cstar C)) := by
      field_simp
    rw [this, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h hn.le
  · have hv := var_V_le H (c0r_nonneg Q hc₁) (gf0_le' R Q hc₁ hg) (hasFDerivAt_fsum R) (pg_fsum R)
      (s := 1) ⟨zero_le_one, le_rfl⟩
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_const_mul, hs2, mul_pow, ← mul_sub]
    calc (nR⁻¹) ^ 2 * (∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ^ 2 ∂γ -
          (∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ∂γ) ^ 2) ≤
          (nR⁻¹) ^ 2 * (KV C Q (Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL)) * nR) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by field_simp

/-- **`thm:main`, the law of large numbers at `s = 0`**: `V(0)/n = v̄₀ + O_P(n^{-1/2})`,
`P(|V(0)/n − v̄₀| ≥ t/√n) ≤ K_V/t²`. -/
theorem main_value0 {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) (R : RowSep C) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hg : ∀ r, ‖R.gr r 0‖ ≤ c₁) {t : ℝ} (ht : 0 < t) :
    γ {g | t / Q.s ≤ |m.Ω (fsum R) (θs 0 g) (m.X (θs 0 g)) / nR - vbar R|} ≤
      ENNReal.ofReal (KV C Q (Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL)) / t ^ 2) := by
  have hn := nR_pos Q
  have hs := Q.s_pos
  have hs2 : Q.s ^ 2 = nR := Q.s_sq
  have hY := (memLp_V m (hasFDerivAt_fsum R) (pg_fsum R) 0).const_mul nR⁻¹
  have e : ∀ g, m.Ω (fsum R) (θs 0 g) (m.X (θs 0 g)) / nR =
      nR⁻¹ * m.Ω (fsum R) (θs 0 g) (m.X (θs 0 g)) := fun g => by rw [div_eq_inv_mul]
  simp_rw [e]
  have h := cheb_step (A := 0) (c := vbar R)
    (B := KV C Q (Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL))) hY hs ht ?_ ?_
  · simpa using h
  · rw [integral_const_mul, EV0_eq R Q, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul, sub_self,
      abs_zero, zero_div]
  · have hv := var_V_le H (c0r_nonneg Q hc₁) (gf0_le' R Q hc₁ hg) (hasFDerivAt_fsum R) (pg_fsum R)
      (s := 0) ⟨le_rfl, zero_le_one⟩
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_const_mul, hs2, mul_pow, ← mul_sub]
    calc (nR⁻¹) ^ 2 * (∫ g, m.Ω (fsum R) (θs 0 g) (m.X (θs 0 g)) ^ 2 ∂γ -
          (∫ g, m.Ω (fsum R) (θs 0 g) (m.X (θs 0 g)) ∂γ) ^ 2) ≤
          (nR⁻¹) ^ 2 * (KV C Q (Frozen.Model.M4 m.μ (c0r Q c₁) (trace C.QR + trace C.QL)) * nR) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by field_simp

/-- **`cor:rowlaw`, order parameters**, for a row-separable model. -/
theorem rowlaw_order [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) (R : RowSep C) (fp : RowFP R) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hg : ∀ r, ‖R.gr r 0‖ ≤ c₁) (i : Fin 4 × K × K) {t : ℝ} (ht : 0 < t) :
    γ {g | (Real.exp (Kbc C Q K (c0r Q c₁)) - 1 + t) / Q.s ≤ |ent m i (θs 1 g) - tgt C i|} ≤
      ENNReal.ofReal (Vc C Q (c0r Q c₁) / t ^ 2) :=
  order_params_fluct H (c0r_nonneg Q hc₁) (gf0_le' R Q hc₁ hg) (h0_of_fp R fp) i ht

lemma continuous_rowFn (F : RowFn K) : Continuous F.φ :=
  continuous_iff_continuousAt.2 fun y => (F.hφ y).continuousAt

lemma E_rows {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (F : RowFn K)
    (w : ℝ) (S : Finset (ι ⊕ κ)) :
    ∫ g, w * ∑ r ∈ S, F.φ (rowL r (m.X (θs 0 g))) ∂γ = w * ∑ r ∈ S, ∫ g, F.φ (xr R r g) ∂γ := by
  simp_rw [rowL_X R _ (thS0_fst _)]
  rw [integral_const_mul, integral_finsetSum _ fun r _ =>
    int_X_comp (R.rowModel r) F.pg_φ (continuous_rowFn F) ⟨le_rfl, zero_le_one⟩]

/-- **`cor:rowlaw`, `L`-rows**: `n⁻¹Σ_i φ(ℓ_i(x₁)) = n⁻¹Σ_i Eφ(ℓ^{(i)}) + O_P(n^{-1/2})`, with `ℓ^{(i)}`
the saddle point of the `i`-th row problem (`def:rows`). -/
theorem rowlaw_L_rows [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) (R : RowSep C) (fp : RowFP R) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hg : ∀ r, ‖R.gr r 0‖ ≤ c₁)
    (F : RowFn K) (hF1 : Real.sqrt 2 * F.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * F.h₂ ≤ Q.φ₁)
    (hF3 : F.h₂ ≤ Q.φ₂) {t : ℝ} (ht : 0 < t) :
    γ {g | (KO C Q K (c0r Q c₁) + t) / Q.s ≤
        |nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
          nR⁻¹ * ∑ i, ∫ g, F.φ (xr R (Sum.inl i) g) ∂γ|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C (c0r Q c₁) / t ^ 2) := by
  have h := rowlaw_L H (c0r_nonneg Q hc₁) (gf0_le' R Q hc₁ hg) (h0_of_fp R fp) F hF1 hF2 hF3 ht
  have e := E_rows R F nR⁻¹ (univ.map ⟨Sum.inl, Sum.inl_injective⟩)
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at e
  rwa [e] at h

/-- **`cor:rowlaw`, `R`-rows**: `p⁻¹Σ_j φ(ρ_j(x₁)) = p⁻¹Σ_j Eφ(ρ^{(j)}) + O_P(n^{-1/2})`. -/
theorem rowlaw_R_rows [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) (R : RowSep C) (fp : RowFP R) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hg : ∀ r, ‖R.gr r 0‖ ≤ c₁)
    (F : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * F.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * F.h₂ ≤ Q.φ₁) (hF3 : Q.α * F.h₂ ≤ Q.φ₂) {t : ℝ} (ht : 0 < t) :
    γ {g | (KO C Q K (c0r Q c₁) + t) / Q.s ≤
        |pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
          pR⁻¹ * ∑ j, ∫ g, F.φ (xr R (Sum.inr j) g) ∂γ|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C (c0r Q c₁) / t ^ 2) := by
  have h := rowlaw_R H (c0r_nonneg Q hc₁) (gf0_le' R Q hc₁ hg) (h0_of_fp R fp) F hF1 hF2 hF3 ht
  have e := E_rows R F pR⁻¹ (univ.map ⟨Sum.inr, Sum.inr_injective⟩)
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at e
  rwa [e] at h

end FrozenCGMT.Bridge
