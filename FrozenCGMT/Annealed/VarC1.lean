/-
**`lem:var`, last clause: row averages with only a gradient bound.**

The paper's `lem:var` bounds `Var(n⁻¹Σ_i φ(ℓ_i(x_s))) ≤ C/n` for `φ` with `|∇φ(ℓ)| ≤ C(1 + |ℓ|)`, with no bound
on `∇²φ`. `obs_smooth_var_ann` (`VarW`) needs `C²` observables, because the Poincaré inequality in the Gaussian
variables (`gaussian_poincare`) is for `C²` functions. Here both Poincaré inequalities are the `C¹` one
(`gauss_lpoincare`, constant `π²/4`), so `C¹` observables suffice:

* `gpi_lpoincare`: `E|F(g') − F(g)|² ≤ (π²/4) E Σ_c (∂_c F)²` on `gaussPi`, for `F ∈ C¹`.
* `evar_g_C1`: the Gaussian part, for one model (fixed row inputs), for any `Φ ∈ C¹`.
* `rowNormSq_C1`: the gradient in the row inputs, `Σ_i ‖∂_{ξ_i}Φ(x)‖² + Σ_j ‖∂_{ς_j}Φ(x)‖² ≤ C_ξ² ‖H⁻¹∇Φ(x)‖²`.
* `var_C1_ann`: `Var Φ(x_s) ≤ C/n` over the row inputs and the Gaussian variables, if
  `‖∇Φ(z)‖ ≤ c n^{-1/2}(1 + ‖z‖/√n)^q`.
* `rowAvg_grad_le`, `var_rowAvg_ann`: the row averages `Σ_r a_r φ(z_r)`, and `lem:var` for
  `n⁻¹Σ_i φ(ℓ_i)` and `p⁻¹Σ_j φ(ρ_j)` with `φ ∈ C¹`, `‖∇φ(y)‖ ≤ C(1 + ‖y‖)`.
-/
import FrozenCGMT.Annealed.VarW

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Annealed

local notation "γ₁" => gaussianReal 0 1

section GPi

variable {N : ℕ}

lemma rowVar_std : rowVar γ₁ = 1 := by
  have h0 : ∫ y, y ∂γ₁ = 0 := by simp
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hv
  simp only [rowVar, h0, sub_zero, Real.norm_eq_abs, sq_abs]
  simpa [h0] using hv

lemma norm_comp_single_le (L : (Fin (N + 1) → ℝ) →L[ℝ] ℝ) (c : Fin (N + 1)) :
    ‖L ∘L ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℝ) c‖ ≤ |L (Pi.single c 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun t => ?_
  have e : (Pi.single c t : Fin (N + 1) → ℝ) = t • Pi.single c 1 := by
    ext j; by_cases h : j = c <;> simp [h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, e, map_smul, smul_eq_mul,
    Real.norm_eq_abs, abs_mul]
  rw [mul_comm]

/-- **Gaussian Poincaré on `gaussPi` for `C¹` functions**, with constant `π²/4`. -/
theorem gpi_lpoincare {F : (Fin (N + 1) → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    ∫⁻ g, (∫⁻ g', ‖F g' - F g‖ₑ ^ 2 ∂(gaussPi (N + 1))) ∂(gaussPi (N + 1)) ≤
      ENNReal.ofReal (Real.pi ^ 2 / 4) * ∫⁻ g, ENNReal.ofReal (∑ c, pd F c g ^ 2) ∂(gaussPi (N + 1)) := by
  set μ := gaussPi (N + 1)
  have h := gauss_lpoincare μ hF
  have c0 := hF.continuous
  have c1 := hF.continuous_fderiv one_ne_zero
  have m1 : Measurable fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) => ‖F p.2 - F p.1‖ₑ ^ 2 :=
    (by fun_prop : Continuous fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) =>
      F p.2 - F p.1).measurable.eNorm.pow_const 2
  have m2 : Measurable fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) =>
      ‖fderiv ℝ F p.1 (p.2 - ∫ x, x ∂μ)‖ₑ ^ 2 :=
    (by fun_prop : Continuous fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) =>
      fderiv ℝ F p.1 (p.2 - ∫ x, x ∂μ)).measurable.eNorm.pow_const 2
  rw [lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2.aemeasurable] at h
  refine h.trans ?_
  gcongr with g
  rw [lint_lin μ (fderiv ℝ F g)]
  refine ENNReal.ofReal_le_ofReal ((var_pi γ₁ (fderiv ℝ F g)).trans ?_)
  rw [rowVar_std, mul_one]
  refine sum_le_sum fun c _ => ?_
  rw [← sq_abs (pd F c g)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_comp_single_le _ c) 2

end GPi

/-! ### The Gaussian part, for one model -/

section OneModel

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K] {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-- The gradient `∇Φ(z)` of a differentiable `Φ`. -/
noncomputable def gradC (Φ : Sp → ℝ) (z : Sp) : Sp := (InnerProductSpace.toDual ℝ Sp).symm (fderiv ℝ Φ z)

lemma inner_gradC (Φ : Sp → ℝ) (z v : Sp) : ⟪gradC Φ z, v⟫ = fderiv ℝ Φ z v := by
  simp [gradC, InnerProductSpace.toDual_symm_apply]

lemma norm_gradC (Φ : Sp → ℝ) (z : Sp) : ‖gradC Φ z‖ = ‖fderiv ℝ Φ z‖ := by
  simp [gradC]

variable (m : Frozen.Model (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N) (Φ : EuclideanSpace ℝ ((ι ⊕ κ) × K) → ℝ)

/-- `u = H⁻¹∇Φ(x)`. -/
noncomputable def uC (θ : Frozen.Par N) : Sp := m.Hinv θ (m.X θ) (gradC Φ (m.X θ))

lemma norm_uC_le (θ : Frozen.Par N) : ‖uC m Φ θ‖ ≤ ‖fderiv ℝ Φ (m.X θ)‖ / m.μ := by
  have h := m.norm_le_of_Hop θ (m.X θ) (m.Hop_HinvX θ (gradC Φ (m.X θ)))
  rw [norm_gradC] at h
  exact h

variable {Φ}

/-- `∂_{g_c} Φ(x) = -(a⟪u, M_c x⟫ + b⟪u, n_c⟫)` for `Φ ∈ C¹`. -/
lemma pd_FC (hΦ : ContDiff ℝ 1 Φ) (a b : ℝ) (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) :
    pd (fun g => Φ (m.X (Frozen.Core.th a b g))) c g =
      -(a * ⟪uC m Φ (Frozen.Core.th a b g), m.M c (m.X (Frozen.Core.th a b g))⟫ +
        b * ⟪uC m Φ (Frozen.Core.th a b g), m.nv c⟫) := by
  set θ := Frozen.Core.th a b g
  have hd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hF : Differentiable ℝ (fun g => Φ (m.X (Frozen.Core.th a b g))) :=
    (hΦ.comp ((m.contDiff_X_th a b).of_le (by norm_num))).differentiable one_ne_zero
  refine pd_eq_of_hasDerivAt (hF g) c ?_
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (Frozen.Core.hasDerivAt_line' θ (Frozen.Core.ec c))
  simp only [zero_smul, add_zero] at hx
  have h := (hd _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hx
  convert h using 1
  · funext t; simp [θ, Frozen.Core.th_line, Function.comp_def]
  · simp only [Function.comp_apply, zero_smul, add_zero]
    show _ = fderiv ℝ Φ (m.X θ) (m.xd θ c)
    symm
    rw [← inner_gradC, m.xd_eq', inner_neg_right, Frozen.Core.HiX_eq, ← m.HinvX_sym, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    rfl

/-- **The Gaussian part of `lem:var` for `C¹` observables**, for one model (fixed row inputs). -/
theorem evar_g_C1 (C : Coords m Λ) (Q : Consts ι κ) (hΦ : ContDiff ℝ 1 Φ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫⁻ g, (∫⁻ g', ‖Φ (m.X (Frozen.Core.thS s g')) - Φ (m.X (Frozen.Core.thS s g))‖ₑ ^ 2
        ∂(gaussPi (N + 1))) ∂(gaussPi (N + 1)) ≤
      ENNReal.ofReal (Real.pi ^ 2 / 4) * ∫⁻ g, ENNReal.ofReal
        ((2 * pR⁻¹ * ‖m.X (Frozen.Core.thS s g)‖ ^ 2 + G0 C) * ‖uC m Φ (Frozen.Core.thS s g)‖ ^ 2)
        ∂(gaussPi (N + 1)) := by
  obtain ⟨h1, h2⟩ := sqrt_s_le hs
  refine (gpi_lpoincare (F := fun g => Φ (m.X (Frozen.Core.thS s g)))
    (hΦ.comp ((m.contDiff_X_th _ _).of_le (by norm_num)))).trans ?_
  gcongr with g
  simp_rw [show (fun g => Φ (m.X (Frozen.Core.thS s g))) =
    fun g => Φ (m.X (Frozen.Core.th (Real.sqrt s) (Real.sqrt (1 - s)) g)) from rfl, pd_FC m hΦ, neg_sq]
  exact gradΦ_sum C Q _ _ h1 h2

end OneModel

/-! ### The row inputs -/

section Rows

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
  [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
  [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {Q : Consts ι κ} {FL : RowSide EL K} {FR : RowSide ER K}

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "W" => (ι → EL) × (κ → ER)
local notation "θs" => Frozen.Core.thS

variable (F : IIDFam Q FL FR Λ N) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
  {Φ : EuclideanSpace ℝ ((ι ⊕ κ) × K) → ℝ} (hΦ : ContDiff ℝ 1 Φ)

include hL hR hΦ in
/-- `D_w Φ(x_w) η = −⟪u, ∂_w∇f η⟫`, `u = H⁻¹∇Φ(x)`. -/
lemma dΦw (θ : Frozen.Par N) (w η : (ι → EL) × (κ → ER)) :
    fderiv ℝ (fun w : W => Φ ((F.m w).X θ)) w η =
      -⟪uC (F.m w) Φ θ, fderiv ℝ (fun w' : W => (F.m w').gf ((F.m w).X θ)) w η⟫ := by
  have hX := ((X_w_C1 F hL hR θ).differentiable one_ne_zero w).hasFDerivAt
  have h := ((hΦ.differentiable one_ne_zero) ((F.m w).X θ)).hasFDerivAt.comp w hX
  show fderiv ℝ (Φ ∘ fun w : W => (F.m w).X θ) w η = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ← inner_gradC]
  have hU : (F.m w).Hop θ ((F.m w).X θ) (uC (F.m w) Φ θ) = gradC Φ ((F.m w).X θ) :=
    (F.m w).Hop_HinvX θ _
  rw [← hU, (F.m w).Hop_sym, dX_w F hL hR, inner_neg_right]

include hL hR hΦ in
/-- **The gradient in the row inputs**: `Σ_i ‖∂_{ξ_i}Φ(x)‖² + Σ_j ‖∂_{ς_j}Φ(x)‖² ≤ C_ξ²‖u‖²`. -/
theorem rowNormSq_C1 (θ : Frozen.Par N) (w : (ι → EL) × (κ → ER)) :
    rowNormSq (fderiv ℝ (fun w : W => Φ ((F.m w).X θ)) w) ≤ Cξ ^ 2 * ‖uC (F.m w) Φ θ‖ ^ 2 := by
  set D := fderiv ℝ (fun w : W => Φ ((F.m w).X θ)) w with hD
  set U := uC (F.m w) Φ θ with hU
  have hl : ∀ i, ‖D ∘L incL κ ER i‖ ^ 2 ≤ (Cξ * ‖rowL (Sum.inl i) U‖) ^ 2 := fun i => by
    have hC0 : 0 ≤ Cξ := (norm_nonneg _).trans (hL.hξ (w.1 i) 0)
    refine pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_) 2
    show ‖D (incL κ ER i e)‖ ≤ _
    rw [hD, dΦw F hL hR hΦ, dgf_incL F hL hR, real_inner_comm, inner_embL, real_inner_comm, norm_neg]
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖rowL (Sum.inl i) U‖ * (Cξ * ‖e‖) := mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hL.hξ _ _) (norm_nonneg _)))
          (norm_nonneg _)
      _ = _ := by ring
  have hr : ∀ j, ‖D ∘L incR ι EL j‖ ^ 2 ≤ (Cξ * ‖rowL (Sum.inr j) U‖) ^ 2 := fun j => by
    have hC0 : 0 ≤ Cξ := (norm_nonneg _).trans (hR.hξ (w.2 j) 0)
    refine pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_) 2
    show ‖D (incR ι EL j e)‖ ≤ _
    rw [hD, dΦw F hL hR hΦ, dgf_incR F hL hR, real_inner_comm, inner_embL, real_inner_comm, norm_neg]
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖rowL (Sum.inr j) U‖ * (Cξ * ‖e‖) := mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hR.hξ _ _) (norm_nonneg _)))
          (norm_nonneg _)
      _ = _ := by ring
  refine (add_le_add (sum_le_sum fun i _ => hl i) (sum_le_sum fun j _ => hr j)).trans (le_of_eq ?_)
  rw [← sum_rowL_sq U]
  simp only [mul_pow, ← mul_sum]
  ring

/-! ### The variance over the row inputs and the Gaussian variables -/

/-- The growth hypothesis on a `C¹` observable: `‖∇Φ(z)‖ ≤ c n^{-1/2}(1 + ‖z‖/√n)^q`. -/
def GradGrowth (Q : Consts ι κ) (Φ : EuclideanSpace ℝ ((ι ⊕ κ) × K) → ℝ) (cζ : ℝ) (q : ℕ) : Prop :=
  ∀ z, ‖fderiv ℝ Φ z‖ ≤ cζ * Q.s⁻¹ * (1 + ‖z‖ / Q.s) ^ q

variable {cζ : ℝ} {q : ℕ}

lemma GradGrowth.c_nonneg (hb : GradGrowth Q Φ cζ q) : 0 ≤ cζ := by
  have := (norm_nonneg _).trans (hb 0)
  simp only [norm_zero, zero_div, add_zero, one_pow, mul_one] at this
  exact nonneg_of_mul_nonneg_left this (inv_pos.2 Q.s_pos)

include hΦ in
lemma abs_Φ_le (hb : GradGrowth Q Φ cζ q) (z : Sp) : |Φ z| ≤ |Φ 0| + cζ * (1 + ‖z‖ / Q.s) ^ (q + 1) := by
  have hs0 := Q.s_pos
  have hc := hb.c_nonneg
  have hball : ∀ y ∈ Metric.closedBall (0:Sp) ‖z‖, ‖fderiv ℝ Φ y‖ ≤ cζ * Q.s⁻¹ * (1 + ‖z‖ / Q.s) ^ q := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    refine (hb y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ q) (by positivity))
    have := div_le_div_of_nonneg_right hy hs0.le
    linarith
  have hd := hΦ.differentiable one_ne_zero
  have hmv := (convex_closedBall (0:Sp) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hd y).hasFDerivAt.hasFDerivWithinAt) hball (Metric.mem_closedBall_self (norm_nonneg z))
    (by simp : z ∈ Metric.closedBall (0:Sp) ‖z‖)
  rw [sub_zero] at hmv
  have e : cζ * Q.s⁻¹ * (1 + ‖z‖ / Q.s) ^ q * ‖z‖ ≤ cζ * (1 + ‖z‖ / Q.s) ^ (q + 1) := by
    rw [pow_succ]
    have h1 : Q.s⁻¹ * ‖z‖ ≤ 1 + ‖z‖ / Q.s := by rw [div_eq_inv_mul]; linarith
    calc cζ * Q.s⁻¹ * (1 + ‖z‖ / Q.s) ^ q * ‖z‖ = cζ * (1 + ‖z‖ / Q.s) ^ q * (Q.s⁻¹ * ‖z‖) := by ring
      _ ≤ cζ * (1 + ‖z‖ / Q.s) ^ q * (1 + ‖z‖ / Q.s) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have := abs_sub_abs_le_abs_sub (Φ z) (Φ 0)
  rw [← Real.norm_eq_abs (Φ z - Φ 0)] at this
  linarith

include hΦ in
lemma pg_Φ (hb : GradGrowth Q Φ cζ q) : PolyGrowth Φ := by
  have hs1 := Q.s_one
  have hc := hb.c_nonneg
  refine ⟨|Φ 0| + cζ, q + 1, fun z => (abs_Φ_le hΦ hb z).trans ?_⟩
  have h1 : 1 + ‖z‖ / Q.s ≤ 1 + ‖z‖ := by
    have := div_le_self (norm_nonneg z) hs1; linarith
  have h2 : (1 + ‖z‖ / Q.s) ^ (q + 1) ≤ (1 + ‖z‖) ^ (q + 1) := pow_le_pow_left₀ (by positivity) h1 _
  have h3 : 1 ≤ (1 + ‖z‖) ^ (q + 1) := one_le_pow₀ (by linarith [norm_nonneg z])
  nlinarith [abs_nonneg (Φ 0)]

variable {aL : EL → ℝ} {aR : ER → ℝ}

lemma le_Vw (w : (ι → EL) × (κ → ER)) (z : Sp) : 1 + ‖z‖ / Q.s ≤ Vw Q aL aR w z := by
  have := Real.sqrt_nonneg (RS aL aR w)
  unfold Vw; linarith

lemma norm_uC_V (hb : GradGrowth Q Φ cζ q) (w : (ι → EL) × (κ → ER)) (θ : Frozen.Par N) :
    ‖uC (F.m w) Φ θ‖ ≤ cζ * Q.s⁻¹ * Vw Q aL aR w ((F.m w).X θ) ^ q * Q.μ⁻¹ := by
  have hs0 := Q.s_pos
  have hc := hb.c_nonneg
  refine (norm_uC_le (F.m w) Φ θ).trans ?_
  rw [← (F.H w).hμ, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ((hb _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (le_Vw w _) q) (by positivity))) (inv_nonneg.2 Q.hμ.le)

variable (PL : Measure EL) (PR : Measure ER) [IsGaussian PL] [IsGaussian PR]

include hΦ in
lemma int_ΦC_ann (h : RowMom FL FR PL PR aL aR) (hb : GradGrowth Q Φ cζ q) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => Φ ((F.m p.1).X (θs s p.2))) (PA ι κ PL PR N) := by
  have hc := hb.c_nonneg
  refine ((integrable_const |Φ 0|).add ((V_ann PL PR F h (q + 1) hs).1.const_mul cζ)).mono'
    ((hΦ.continuous.comp (cont_XS F s)).aestronglyMeasurable) (Filter.Eventually.of_forall fun p => ?_)
  set V := Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2))
  have hV1 : 1 ≤ V := one_le_Vw aL aR _ _
  rw [Real.norm_eq_abs]
  refine (abs_Φ_le hΦ hb _).trans ?_
  show _ ≤ |Φ 0| + cζ * V ^ (2 * (q + 1))
  have h1 : (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (q + 1) ≤ V ^ (q + 1) :=
    pow_le_pow_left₀ (by have := div_nonneg (norm_nonneg ((F.m p.1).X (θs s p.2))) Q.s_pos.le; linarith)
      (le_Vw _ _) _
  have h2 : V ^ (q + 1) ≤ V ^ (2 * (q + 1)) := pow_le_pow_right₀ hV1 (by omega)
  nlinarith

/-- The constant of the Gaussian part. -/
noncomputable def KCg (cζ : ℝ) : ℝ := Real.pi ^ 2 / 4 * KVg F cζ

/-- The constant of the row-input part. -/
noncomputable def KCw (Q : Consts ι κ) (cζ Cξ : ℝ) : ℝ :=
  Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR) * (Cξ ^ 2 * (cζ * Q.μ⁻¹) ^ 2)

include hΦ in
/-- **The Gaussian part for fixed row inputs**: `Var_g Φ(x_s) ≤ (π²/4) K/n · E_g V^{2(q+1)}`, `V = 1 + ‖x‖/√n + ‖w‖/√n`. -/
theorem evar_g_C1_V (hb : GradGrowth Q Φ cζ q) (w : (ι → EL) × (κ → ER)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    evariance (fun g => Φ ((F.m w).X (θs s g))) (gaussPi (N + 1)) ≤
      ENNReal.ofReal (KCg F cζ / nR) *
        ∫⁻ g, ENNReal.ofReal (Vw Q aL aR w ((F.m w).X (θs s g)) ^ (2 * (q + 1))) ∂(gaussPi (N + 1)) := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hμ := Q.hμ
  have hα := Q.hα
  have hc := hb.c_nonneg
  have hG := G0_nonneg F.C₀
  have hpi : 0 ≤ Real.pi ^ 2 / 4 := by positivity
  have hiw : Integrable (fun g => Φ ((F.m w).X (θs s g))) (gaussPi (N + 1)) :=
    (memLp_of_pg (hΦ.continuous.comp (continuous_X_s (m := F.m w) s))
      ((F.m w).pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) (pg_Φ hΦ hb))).integrable (by norm_num)
  refine (evar_le_double _ hiw).trans ((evar_g_C1 (F.m w) (F.C w) Q hΦ hs).trans ?_)
  rw [show KCg F cζ / nR = Real.pi ^ 2 / 4 * (KVg F cζ / nR) by unfold KCg; ring,
    ENNReal.ofReal_mul hpi, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun g => ?_
  rw [← ENNReal.ofReal_mul (div_nonneg (KVg_nonneg F cζ) hn.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  set θ := θs s g
  set V := Vw Q aL aR w ((F.m w).X θ) with hVd
  have hV1 : 1 ≤ V := one_le_Vw aL aR w _
  have eG : G0 (F.C w) = G0 F.C₀ := by simp only [G0, F.hQL w, F.hQR w]
  rw [eG]
  have hxV : ‖(F.m w).X θ‖ ^ 2 ≤ nR * V ^ 2 := by
    have hx : ‖(F.m w).X θ‖ / Q.s ≤ V := by
      have := le_Vw (aL := aL) (aR := aR) (Q := Q) w ((F.m w).X θ); linarith
    rw [div_le_iff₀ hs0] at hx
    refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans (le_of_eq ?_)
    rw [mul_pow, Q.s_sq]; ring
  have hA : 2 * (Fintype.card κ : ℝ)⁻¹ * ‖(F.m w).X θ‖ ^ 2 + G0 F.C₀ ≤ (2 * Q.α + G0 F.C₀) * V ^ 2 := by
    rw [pinv_eq Q]
    have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
    have : 2 * (Q.α / nR) * ‖(F.m w).X θ‖ ^ 2 ≤ 2 * Q.α * V ^ 2 := by
      calc 2 * (Q.α / nR) * ‖(F.m w).X θ‖ ^ 2 ≤ 2 * (Q.α / nR) * (nR * V ^ 2) := by gcongr
        _ = 2 * Q.α * V ^ 2 := by field_simp
    nlinarith
  have hU2 := pow_le_pow_left₀ (norm_nonneg _) (norm_uC_V F hb w θ (aL := aL) (aR := aR)) 2
  refine (mul_le_mul hA hU2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [← hVd, KVg, show (2 * (q + 1)) = 2 + q * 2 by ring, pow_add, pow_mul, ← Q.s_sq]
  field_simp

include hL hR hΦ in
/-- **`lem:var` for `C¹` observables**: over the row inputs, `X` and `ψ`, `Var Φ(x_s) ≤ C/n` for every
`s ∈ [0,1]`, if `‖∇Φ(z)‖ ≤ c n^{-1/2}(1 + ‖z‖/√n)^q`. No bound on `∇²Φ` is needed. -/
theorem var_C1_ann (h : RowMom FL FR PL PR aL aR) (hb : GradGrowth Q Φ cζ q) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    MemLp (fun p : W × (Fin (N + 1) → ℝ) => Φ ((F.m p.1).X (θs s p.2))) 2 (PA ι κ PL PR N) ∧
      variance (fun p : W × (Fin (N + 1) → ℝ) => Φ ((F.m p.1).X (θs s p.2))) (PA ι κ PL PR N) ≤
        (2 * (KCg F cζ * MV PL PR F aL aR (q + 1)) + 2 * (KCw PL PR Q cζ Cξ * MV PL PR F aL aR q)) / nR := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hμ := Q.hμ
  have hα := Q.hα
  have hc := hb.c_nonneg
  have hYm : Measurable fun p : W × (Fin (N + 1) → ℝ) => Φ ((F.m p.1).X (θs s p.2)) :=
    (hΦ.continuous.comp (cont_XS F s)).measurable
  have hYi := int_ΦC_ann F hΦ PL PR h hb hs
  have hpg := pg_Φ hΦ hb
  have hv : 0 ≤ rowVar PL + rowVar PR := add_nonneg (rowVar_nonneg _) (rowVar_nonneg _)
  have hpi : 0 ≤ Real.pi ^ 2 / 4 := by positivity
  have hG := G0_nonneg F.C₀
  have hKg : 0 ≤ KCg F cζ / nR := div_nonneg (mul_nonneg hpi (KVg_nonneg F cζ)) hn.le
  have hKw : 0 ≤ KCw PL PR Q cζ Cξ / nR := by unfold KCw; positivity
  have hiw : ∀ w, Integrable (fun g => Φ ((F.m w).X (θs s g))) (gaussPi (N + 1)) := fun w =>
    (memLp_of_pg (hΦ.continuous.comp (continuous_X_s (m := F.m w) s))
      ((F.m w).pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) hpg)).integrable (by norm_num)
  -- the Gaussian part
  have A : ∫⁻ w, evariance (fun g => Φ ((F.m w).X (θs s g))) (gaussPi (N + 1)) ∂(PW ι κ PL PR) ≤
      ENNReal.ofReal (KCg F cζ / nR * MV PL PR F aL aR (q + 1)) := by
    refine le_trans ?_ (ofReal_int_V PL PR F h (q + 1) hs hKg)
    rw [lintegral_prod _ (meas_V PL PR F h s (q + 1) _).aemeasurable]
    refine lintegral_mono fun w => (evar_g_C1_V F hΦ hb w hs (aL := aL) (aR := aR)).trans (le_of_eq ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun g => ?_
    rw [← ENNReal.ofReal_mul hKg]
  -- the row-input part
  have B : ∫⁻ g, evariance (fun w : W => Φ ((F.m w).X (θs s g))) (PW ι κ PL PR) ∂(gaussPi (N + 1)) ≤
      ENNReal.ofReal (KCw PL PR Q cζ Cξ / nR * MV PL PR F aL aR q) := by
    refine le_trans ?_ (ofReal_int_V PL PR F h q hs hKw)
    rw [lintegral_prod_symm _ (meas_V PL PR F h s q _).aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hYi.prod_left_ae] with g hg
    refine (evar_le_double _ hg).trans ((row_poincare PL PR
      (hΦ.comp (X_w_C1 F hL hR (θs s g))) (rowNormSq_C1 F hL hR hΦ (θs s g))).trans ?_)
    rw [show KCw PL PR Q cζ Cξ / nR = Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR) *
      (Cξ ^ 2 * (cζ * Q.μ⁻¹) ^ 2 / nR) by unfold KCw; ring]
    simp_rw [mul_assoc (Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR)),
      ENNReal.ofReal_mul (mul_nonneg hpi hv)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_of_nonneg_left (lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_) (zero_le)
    set V := Vw Q aL aR w ((F.m w).X (θs s g)) with hVd
    have hU2 := pow_le_pow_left₀ (norm_nonneg _) (norm_uC_V F hb w (θs s g) (aL := aL) (aR := aR)) 2
    refine (mul_le_mul_of_nonneg_left hU2 (sq_nonneg Cξ)).trans (le_of_eq ?_)
    rw [← hVd, pow_mul, ← Q.s_sq]
    field_simp
    ring
  refine var_of_evar hYm (mul_nonneg hKg (MV_nonneg PL PR F h _)) (mul_nonneg hKw (MV_nonneg PL PR F h _)) A B
    (evar_prod_le (PW ι κ PL PR) (gaussPi (N + 1)) hYm hYi hiw) ?_
  ring

end Rows

/-! ### Row averages of a `C¹` row function -/

section RowAvg

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-- The row average `Σ_r a_r φ(z_r)`. -/
noncomputable def rowAvg (φ : EuclideanSpace ℝ K → ℝ) (a : ι ⊕ κ → ℝ) (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) : ℝ :=
  ∑ r, a r * φ (rowL r z)

variable {φ : EuclideanSpace ℝ K → ℝ} (hφ : ContDiff ℝ 1 φ) (a : ι ⊕ κ → ℝ)

include hφ in
lemma contDiff_rowAvg : ContDiff ℝ 1 (rowAvg (ι := ι) (κ := κ) φ a) := by
  unfold rowAvg
  exact ContDiff.sum fun r _ => contDiff_const.mul (hφ.comp (rowL (ι := ι) (κ := κ) (K := K) r).contDiff)

include hφ in
lemma hasFDerivAt_rowAvg (z : Sp) :
    HasFDerivAt (rowAvg φ a) (∑ r, a r • (fderiv ℝ φ (rowL r z) ∘L rowL r)) z := by
  have hd := hφ.differentiable one_ne_zero
  have h := HasFDerivAt.sum (u := Finset.univ) (A := fun r (z : Sp) => a r * φ (rowL r z))
    (fun r _ => (((hd (rowL r z)).hasFDerivAt.comp z (rowL r).hasFDerivAt).const_mul (a r)))
  convert h using 1
  funext z; simp [rowAvg]

include hφ in
/-- `‖∇Σ_r a_r φ(z_r)‖² ≤ Σ_r a_r² ‖∇φ(z_r)‖²`: the rows are orthogonal. -/
lemma norm_fderiv_rowAvg_sq (z : Sp) :
    ‖fderiv ℝ (rowAvg φ a) z‖ ^ 2 ≤ ∑ r, a r ^ 2 * ‖fderiv ℝ φ (rowL r z)‖ ^ 2 := by
  set S := ∑ r, a r ^ 2 * ‖fderiv ℝ φ (rowL r z)‖ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun r _ => by positivity
  rw [(hasFDerivAt_rowAvg hφ a z).fderiv]
  have hb : ‖∑ r, a r • (fderiv ℝ φ (rowL r z) ∘L rowL r)‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hS]
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul]
    have h1 : |∑ r, a r * fderiv ℝ φ (rowL r z) (rowL r v)| ≤
        ∑ r, (|a r| * ‖fderiv ℝ φ (rowL r z)‖) * ‖rowL r v‖ :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact (fderiv ℝ φ _).le_opNorm _)
          (abs_nonneg _))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => |a r| * ‖fderiv ℝ φ (rowL r z)‖)
      (fun r => ‖rowL r v‖)
    rw [sum_norm_rowL_sq] at h2
    have e : ∑ r, (|a r| * ‖fderiv ℝ φ (rowL r z)‖) ^ 2 = S := by
      refine sum_congr rfl fun r _ => ?_; rw [mul_pow, sq_abs]
    rw [e] at h2
    refine (sq_abs _).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_)
    exact h2
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (Real.sq_sqrt hS).le

/-- The gradient hypothesis of `lem:var`: `‖∇φ(y)‖ ≤ C(1 + ‖y‖)`. -/
def LinGrad (φ : EuclideanSpace ℝ K → ℝ) (Cφ : ℝ) : Prop := ∀ y, ‖fderiv ℝ φ y‖ ≤ Cφ * (1 + ‖y‖)

include hφ in
/-- `‖∇Σ_r a_r φ(z_r)‖² ≤ 2C²(Σ_r a_r² + ā²‖z‖²)` if `|a_r| ≤ ā`. -/
lemma norm_fderiv_rowAvg_le {Cφ : ℝ} (hg : LinGrad φ Cφ) {abar : ℝ} (ha : ∀ r, |a r| ≤ abar) (z : Sp) :
    ‖fderiv ℝ (rowAvg φ a) z‖ ^ 2 ≤ 2 * Cφ ^ 2 * (∑ r, a r ^ 2 + abar ^ 2 * ‖z‖ ^ 2) := by
  refine (norm_fderiv_rowAvg_sq hφ a z).trans ?_
  have hC : 0 ≤ Cφ := by
    have := (norm_nonneg _).trans (hg 0); simp at this; linarith
  rw [← sum_norm_rowL_sq z, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  have h1 : ‖fderiv ℝ φ (rowL r z)‖ ^ 2 ≤ 2 * Cφ ^ 2 * (1 + ‖rowL r z‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hg _) 2).trans ?_
    nlinarith [sq_nonneg (1 - ‖rowL r z‖), sq_nonneg Cφ]
  have h2 : a r ^ 2 ≤ abar ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha r) 2
  have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (a r))
  have h3 : a r ^ 2 * ‖rowL r z‖ ^ 2 ≤ abar ^ 2 * ‖rowL r z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  nlinarith [sq_nonneg Cφ]

/-- The weights of `n⁻¹Σ_i φ(ℓ_i)`. -/
noncomputable def wL : ι ⊕ κ → ℝ := Sum.elim (fun _ => nR⁻¹) (fun _ => 0)

/-- The weights of `p⁻¹Σ_j φ(ρ_j)`. -/
noncomputable def wR : ι ⊕ κ → ℝ := Sum.elim (fun _ => 0) (fun _ => pR⁻¹)

lemma rowAvg_wL (z : Sp) : rowAvg φ wL z = nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) z) := by
  simp [rowAvg, wL, Fintype.sum_sum_type, Finset.mul_sum]

lemma rowAvg_wR (z : Sp) : rowAvg φ wR z = pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) z) := by
  simp [rowAvg, wR, Fintype.sum_sum_type, Finset.mul_sum]

include hφ in
/-- `n⁻¹Σ_i φ(ℓ_i)` satisfies `GradGrowth` with `c = √2 C`, `q = 1`. -/
lemma gradGrowth_wL (Q : Consts ι κ) {Cφ : ℝ} (hg : LinGrad φ Cφ) :
    GradGrowth Q (rowAvg φ wL) (Real.sqrt 2 * Cφ) 1 := by
  intro z
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hC : 0 ≤ Cφ := by
    have := (norm_nonneg _).trans (hg 0); simp at this; linarith
  have h := norm_fderiv_rowAvg_le hφ wL hg (abar := nR⁻¹) (fun r => by
    rcases r with i | j <;> simp [wL, abs_of_pos (inv_pos.2 hn), inv_nonneg.2 hn.le]) z
  have e : ∑ r, (wL (ι := ι) (κ := κ) r) ^ 2 = nR⁻¹ := by
    simp [wL, Fintype.sum_sum_type]; field_simp
  rw [e] at h
  have hR : 0 ≤ Real.sqrt 2 * Cφ * Q.s⁻¹ * (1 + ‖z‖ / Q.s) ^ 1 := by positivity
  have key : 2 * Cφ ^ 2 * (nR⁻¹ + nR⁻¹ ^ 2 * ‖z‖ ^ 2) ≤ (Real.sqrt 2 * Cφ * Q.s⁻¹ * (1 + ‖z‖ / Q.s) ^ 1) ^ 2 := by
    set t := ‖z‖ / Q.s with ht
    have ht0 : 0 ≤ t := div_nonneg (norm_nonneg z) hs0.le
    have hz : ‖z‖ ^ 2 = nR * t ^ 2 := by rw [ht, div_pow, Q.s_sq]; field_simp
    have e1 : (Real.sqrt 2 * Cφ * Q.s⁻¹ * (1 + t) ^ 1) ^ 2 = 2 * Cφ ^ 2 * nR⁻¹ * (1 + t) ^ 2 := by
      rw [pow_one, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, inv_pow, Q.s_sq]
    have e2 : 2 * Cφ ^ 2 * (nR⁻¹ + nR⁻¹ ^ 2 * ‖z‖ ^ 2) = 2 * Cφ ^ 2 * nR⁻¹ * (1 + t ^ 2) := by
      rw [hz]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 (h.trans key)

include hφ in
/-- `p⁻¹Σ_j φ(ρ_j)` satisfies `GradGrowth` with `c = √(2α max(1, α)) C`, `q = 1`. -/
lemma gradGrowth_wR (Q : Consts ι κ) {Cφ : ℝ} (hg : LinGrad φ Cφ) :
    GradGrowth Q (rowAvg φ wR) (Real.sqrt (2 * Q.α * max 1 Q.α) * Cφ) 1 := by
  intro z
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hs0 := Q.s_pos
  have hα := Q.hα
  have hC : 0 ≤ Cφ := by
    have := (norm_nonneg _).trans (hg 0); simp at this; linarith
  have h := norm_fderiv_rowAvg_le hφ wR hg (abar := pR⁻¹) (fun r => by
    rcases r with i | j <;> simp [wR, abs_of_pos (inv_pos.2 hp), inv_nonneg.2 hp.le]) z
  have e : ∑ r, (wR (ι := ι) (κ := κ) r) ^ 2 = pR⁻¹ := by
    simp [wR, Fintype.sum_sum_type]; field_simp
  rw [e, pinv_eq Q] at h
  have hM : 0 ≤ 2 * Q.α * max 1 Q.α := by positivity
  have hR : 0 ≤ Real.sqrt (2 * Q.α * max 1 Q.α) * Cφ * Q.s⁻¹ * (1 + ‖z‖ / Q.s) ^ 1 := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 (h.trans ?_)
  rw [pow_one, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM, inv_pow, Q.s_sq]
  set t := ‖z‖ / Q.s with ht
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg z) hs0.le
  have hz : ‖z‖ ^ 2 = nR * t ^ 2 := by rw [ht, div_pow, Q.s_sq]; field_simp
  rw [hz]
  have hm1 : 1 ≤ max 1 Q.α := le_max_left _ _
  have hm2 : Q.α ≤ max 1 Q.α := le_max_right _ _
  have e2 : 2 * Cφ ^ 2 * (Q.α / nR + (Q.α / nR) ^ 2 * (nR * t ^ 2)) =
      2 * Cφ ^ 2 * Q.α / nR * (1 + Q.α * t ^ 2) := by field_simp
  rw [e2]
  have e3 : 2 * Q.α * max 1 Q.α * Cφ ^ 2 * nR⁻¹ * (1 + t) ^ 2 =
      2 * Cφ ^ 2 * Q.α / nR * (max 1 Q.α * (1 + t) ^ 2) := by field_simp
  rw [e3]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hm2 (sq_nonneg t), mul_nonneg (sub_nonneg.2 hm1) (sq_nonneg (1 + t))]

/-! ### `lem:var` for row averages -/

variable {N : ℕ} {Λ : Type*} [Fintype Λ]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
  [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
  [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {Q : Consts ι κ} {FL : RowSide EL K} {FR : RowSide ER K}
  (F : IIDFam Q FL FR Λ N) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
  {aL : EL → ℝ} {aR : ER → ℝ} (PL : Measure EL) (PR : Measure ER) [IsGaussian PL] [IsGaussian PR]

include hL hR hφ in
/-- **`lem:var`, row averages** (`L`-rows): for `φ ∈ C¹` with `‖∇φ(y)‖ ≤ C(1 + ‖y‖)` and no bound on `∇²φ`,
`Var(n⁻¹Σ_i φ(ℓ_i(x_s))) ≤ C'/n` for every `s ∈ [0,1]`, over the row inputs, `X` and `ψ`. -/
theorem var_rowAvgL_ann (h : RowMom FL FR PL PR aL aR) {Cφ : ℝ} (hg : LinGrad φ Cφ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    MemLp (fun p : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) =>
        nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) ((F.m p.1).X (Frozen.Core.thS s p.2)))) 2 (PA ι κ PL PR N) ∧
      variance (fun p : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) =>
          nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) ((F.m p.1).X (Frozen.Core.thS s p.2)))) (PA ι κ PL PR N) ≤
        (2 * (KCg F (Real.sqrt 2 * Cφ) * MV PL PR F aL aR 2) +
          2 * (KCw PL PR Q (Real.sqrt 2 * Cφ) Cξ * MV PL PR F aL aR 1)) / nR := by
  have e : (fun p : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) =>
      nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) ((F.m p.1).X (Frozen.Core.thS s p.2)))) =
      fun p => rowAvg φ wL ((F.m p.1).X (Frozen.Core.thS s p.2)) := by
    funext p; rw [rowAvg_wL]
  rw [e]
  exact var_C1_ann F hL hR (contDiff_rowAvg hφ wL) PL PR h (gradGrowth_wL hφ Q hg) hs

include hL hR hφ in
/-- **`lem:var`, row averages** (`R`-rows): `Var(p⁻¹Σ_j φ(ρ_j(x_s))) ≤ C'/n`. -/
theorem var_rowAvgR_ann (h : RowMom FL FR PL PR aL aR) {Cφ : ℝ} (hg : LinGrad φ Cφ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    MemLp (fun p : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) =>
        pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) ((F.m p.1).X (Frozen.Core.thS s p.2)))) 2 (PA ι κ PL PR N) ∧
      variance (fun p : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) =>
          pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) ((F.m p.1).X (Frozen.Core.thS s p.2)))) (PA ι κ PL PR N) ≤
        (2 * (KCg F (Real.sqrt (2 * Q.α * max 1 Q.α) * Cφ) * MV PL PR F aL aR 2) +
          2 * (KCw PL PR Q (Real.sqrt (2 * Q.α * max 1 Q.α) * Cφ) Cξ * MV PL PR F aL aR 1)) / nR := by
  have e : (fun p : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) =>
      pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) ((F.m p.1).X (Frozen.Core.thS s p.2)))) =
      fun p => rowAvg φ wR ((F.m p.1).X (Frozen.Core.thS s p.2)) := by
    funext p; rw [rowAvg_wR]
  rw [e]
  exact var_C1_ann F hL hR (contDiff_rowAvg hφ wR) PL PR h (gradGrowth_wR hφ Q hg) hs

end RowAvg

end FrozenCGMT.Annealed
