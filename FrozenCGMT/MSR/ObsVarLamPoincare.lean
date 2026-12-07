/-
**`thm:nonconvex`: `cor:obs-smooth` combining the `‖ξ‖/√n` factor `λ(w)` with non-Gaussian row-input laws**
(Poincaré inequality on product row-input spaces).

Closes the gap noted in `MSR/ObsVarLam` / `MSR/ObsVarBlockXi`: `MSR/ObsVarLam` proved the variance and tail
parts with the factor `λ(w)` (in particular `‖ξ‖/√n`) only for Gaussian row inputs, while `MSR/ObsVarBlockXi`
proved the non-Gaussian case only for bounded differences uniform in `ξ`. Here we combine `row_poincare_gen`
(`Annealed/PoincareGen`) with `obs_L2_var_tail_ann_lam` (`MSR/ObsVarLam`) to cover arbitrary non-Gaussian
row-input laws satisfying `HasPoincare` (e.g. uniform, strongly log-concave, etc.) together with the `λ(w)`
factor in all derivative bounds.

* `PopProb.var0_le_abstract_w_poincare`: `Var_w(E_g F) ≤ max C_L C_R · K_f · L_M / n` under `HasPoincare`.
* `PopProb.var0_le_fam_lam_poincare`: `Var_w(E_g ζ_w(x_0)) ≤ V₀/n` with the `λ(w)` factor.
* `PopProb.obs_var_tail_ann_fam_lam_poincare`: unconditional annealed `L²`, variance, and Chebyshev tail at
  every `s ∈ [0, 1]` with the `λ(w)` factor for non-Gaussian Poincaré laws.
* `GDPop.obs_var_tail_ann_gd_lam_poincare`: gradient descent instantiation for arbitrary non-Gaussian
  Poincaré label and initial-weight laws with `λ(w) = (n⁻¹(∑ h_L(y_i)² + ∑ h_R(w_{0,j})²))^{1/2}`.
* `GDPop.obs_var_tail_ann_gd_lam_uniform`: concrete uniform-label & uniform-initial-weight instance.
-/
import FrozenCGMT.MSR.ObsVarLam
import FrozenCGMT.Annealed.PoincareGen

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge FrozenCGMT.Annealed
open FrozenCGMT.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

/-! ### Non-Gaussian Poincaré bound at `s = 0` with weight `Λ(w)` -/

section FamPoincareLam

variable {ι κ K τ EL ER : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [MeasurableSpace EL] [BorelSpace EL]
  [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [MeasurableSpace ER] [BorelSpace ER]
  [SecondCountableTopology ER] [CompleteSpace ER]
  {S : Cols K} (P : PopProb S τ EL ER) (V : KP S)

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "W" => (ι → EL) × (κ → ER)

/-- **Non-Gaussian Poincaré bound at `s = 0` with a weight `Λ(w)`**: for any row-input laws satisfying
`HasPoincare P.PL CpL` and `HasPoincare P.PR CpR`, if `rowNormSq(∂_w F) ≤ K_f/n · Λ(w) W_t^{4(q+1)}`
and `E_w[Λ M_w] ≤ L_M`, then `Var_w(E_g F) ≤ max CpL CpR · K_f · L_M / n`. -/
theorem PopProb.var0_le_abstract_w_poincare [Nonempty ι] [Nonempty κ]
    {CpL CpR : ℝ} (hPL : HasPoincare P.PL CpL) (hPR : HasPoincare P.PR CpR)
    {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ) {F : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ}
    (hFc : Continuous F) (hFi : ∀ w, Integrable (fun g => F (w, g)) (gaussPi (NC ι κ K + 1)))
    (hF2 : Integrable (fun x => F x ^ 2) (P.PJ ι κ))
    (hcd : ∀ g, ContDiff ℝ 1 fun w => F (w, g)) {Kf : ℝ} (hKf : 0 ≤ Kf)
    {Λ : W → ℝ} (hΛm : Measurable Λ) (hΛ0 : ∀ w, 0 ≤ Λ w)
    (hbd : ∀ g w, rowNormSq (fderiv ℝ (fun w' => F (w', g)) w) ≤
      Kf / nR * Λ w * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)))
    (hLM : Integrable (fun w => Λ w * P.Mw V q w) (PW ι κ P.PL P.PR)) {LM : ℝ}
    (hLMb : ∫ w, Λ w * P.Mw V q w ∂(PW ι κ P.PL P.PR) ≤ LM) :
    variance (fun w : W => ∫ g, F (w, g) ∂(gaussPi (NC ι κ K + 1))) (PW ι κ P.PL P.PR) ≤
      max CpL CpR * Kf * LM / nR := by
  have := P.pL
  have := P.pR
  set γ := gaussPi (NC ι κ K + 1)
  set μW := PW ι κ P.PL P.PR
  set μ0 : W → ℝ := fun w => ∫ g, F (w, g) ∂γ
  set N := 4 * (q + 1)
  have hFLp : MemLp F 2 (μW.prod γ) := (memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).2 hF2
  have hF0_int : Integrable F (μW.prod γ) := hFLp.integrable one_le_two
  have hμ0_int : Integrable μ0 μW := hF0_int.integral_prod_left
  -- For `γ`-a.e. `g`, `w ↦ F (w, g)` is in `L²(μW)` and integrable.
  have hae_Lp : ∀ᵐ g ∂γ, MemLp (fun w => F (w, g)) 2 μW :=
    ES.ae_memLp_slice hFLp
  have hm_mean : Measurable (fun g => ∫ w', F (w', g) ∂μW) :=
    hFc.stronglyMeasurable.integral_prod_left'.measurable
  -- Step 1: `evariance μ0 μW ≤ ∫⁻ g, evariance (fun w => F (w, g)) μW ∂γ` by Jensen + Tonelli.
  have hevar1 : evariance μ0 μW ≤ ∫⁻ g, evariance (fun w => F (w, g)) μW ∂γ := by
    have heq_mean : ∫ w', μ0 w' ∂μW = ∫ g, (∫ w', F (w', g) ∂μW) ∂γ := by
      rw [← integral_prod _ hF0_int, integral_prod_symm _ hF0_int]
    have hpt : ∀ w : W, ‖μ0 w - ∫ w', μ0 w' ∂μW‖ₑ ^ 2 ≤
        ∫⁻ g, ‖F (w, g) - ∫ w', F (w', g) ∂μW‖ₑ ^ 2 ∂γ := fun w => by
      have hi1 : Integrable (fun g => ∫ w', F (w', g) ∂μW) γ := hF0_int.integral_prod_right
      have e : μ0 w - ∫ w', μ0 w' ∂μW = ∫ g, (F (w, g) - ∫ w', F (w', g) ∂μW) ∂γ := by
        rw [heq_mean, ← integral_sub (hFi w) hi1]
      rw [e]
      exact sq_int_le γ ((hFi w).sub hi1).aestronglyMeasurable
    have hm_sub : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        ‖F x - ∫ w', F (w', x.2) ∂μW‖ₑ ^ 2 :=
      ((hFc.measurable.sub (hm_mean.comp measurable_snd)).eNorm).pow_const 2
    rw [evariance]
    calc ∫⁻ w, ‖μ0 w - ∫ w', μ0 w' ∂μW‖ₑ ^ 2 ∂μW
        ≤ ∫⁻ w, (∫⁻ g, ‖F (w, g) - ∫ w', F (w', g) ∂μW‖ₑ ^ 2 ∂γ) ∂μW := lintegral_mono hpt
      _ = ∫⁻ g, (∫⁻ w, ‖F (w, g) - ∫ w', F (w', g) ∂μW‖ₑ ^ 2 ∂μW) ∂γ :=
          lintegral_lintegral_swap hm_sub.aemeasurable
  -- Step 2: apply `row_poincare_gen` for `γ`-a.e. `g`.
  set Kfac : ℝ := Kf / nR
  have hKfac0 : 0 ≤ Kfac := div_nonneg hKf (nR_pos Q).le
  set Kpoin : ℝ := max CpL CpR
  have hKpoin0 : 0 ≤ Kpoin := hPL.hC.trans (le_max_left _ _)
  set Wf : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun x => Mask.Wt (P.inst V x.1.1 x.1.2).core (θs 0 x.2) ^ N
  have hWf0 : ∀ x, 0 ≤ Wf x := fun x =>
    pow_nonneg (by have := Mask.one_le_Wt ((P.inst V x.1.1 x.1.2).bhyps H.h3 H.h4 H.hQ) (θs 0 x.2); linarith) _
  have hWt_meas : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) => ENNReal.ofReal (Wf x) := by
    have hX_c : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        (P.inst V x.1.1 x.1.2).core.X (θs 0 x.2) := P.continuous_Xs V 0
    have hκ_c : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        (P.inst V x.1.1 x.1.2).core.κb (θs 0 x.2) := by
      have e : ∀ x : W × (Fin (NC ι κ K + 1) → ℝ),
          (P.inst V x.1.1 x.1.2).core.κb (θs 0 x.2) =
            (1 + (1 + (P.inst V (fun _ : ι => (0 : EL)) (fun _ : κ => (0 : ER))).cH +
              ‖(P.inst V (fun _ : ι => (0 : EL)) (fun _ : κ => (0 : ER))).data.S0‖)) ^ ((Cols.glay ι κ S).m - 1) :=
        fun x => by
          show CData.κb _ _ _ (θs 0 x.2) = _
          simp only [CData.κb, CData.βb, Frozen.Core.thS, Frozen.Core.th, Real.sqrt_zero, abs_zero, zero_mul,
            add_zero, sub_zero, Real.sqrt_one, one_pow, one_mul]
          rfl
      simp_rw [e]; exact continuous_const
    have hWt_c : Continuous Wf := by
      simp only [Wf]; unfold Mask.Wt
      exact ((hκ_c.pow 5).mul (continuous_const.add (hX_c.norm.div_const _))).pow _
    exact ENNReal.continuous_ofReal.comp hWt_c |>.measurable
  have hevar2 : ∫⁻ g, evariance (fun w => F (w, g)) μW ∂γ ≤
      ENNReal.ofReal Kpoin * ENNReal.ofReal Kfac *
        ∫⁻ w, ENNReal.ofReal (Λ w) * (∫⁻ g, ENNReal.ofReal (Wf (w, g)) ∂γ) ∂μW := by
    have hpt_g : ∀ᵐ g ∂γ, evariance (fun w => F (w, g)) μW ≤
        ENNReal.ofReal Kpoin * ∫⁻ w, ENNReal.ofReal (Kfac * Λ w * Wf (w, g)) ∂μW := by
      filter_upwards [hae_Lp] with g hg
      exact row_poincare_gen P.PL P.PR hPL hPR (hcd g) hg (hbd g)
    refine (lintegral_mono_ae hpt_g).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpull : ∀ g, ∫⁻ w, ENNReal.ofReal (Kfac * Λ w * Wf (w, g)) ∂μW =
        ENNReal.ofReal Kfac * ∫⁻ w, ENNReal.ofReal (Λ w) * ENNReal.ofReal (Wf (w, g)) ∂μW := fun g => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun w => ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hKfac0 (hΛ0 w)), ENNReal.ofReal_mul hKfac0, mul_assoc]
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    have hj : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        ENNReal.ofReal (Λ x.1) * ENNReal.ofReal (Wf x) :=
      ((hΛm.comp measurable_fst).ennreal_ofReal).mul hWt_meas
    rw [← lintegral_lintegral_swap hj.aemeasurable]
    refine le_of_eq (congrArg _ (congrArg _ (lintegral_congr fun w => ?_)))
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Step 3: bound the inner `g`-integral by `M_w`.
  have hMw_bound : ∫⁻ w, ENNReal.ofReal (Λ w) * (∫⁻ g, ENNReal.ofReal (Wf (w, g)) ∂γ) ∂μW ≤
      ENNReal.ofReal LM := by
    have hinner : ∀ w : W, ENNReal.ofReal (Λ w) * ∫⁻ g, ENNReal.ofReal (Wf (w, g)) ∂γ ≤
        ENNReal.ofReal (Λ w * P.Mw V q w) := fun w => by
      have hi := (Mask.pg_Wt_s (P.inst V w.1 w.2).core 0 N).integrable
        (Mask.continuous_Wt_s (P.inst V w.1 w.2).core 0 N).aestronglyMeasurable
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun g => hWf0 (w, g)),
        ENNReal.ofReal_mul (hΛ0 w)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (P.moments_w V H.hα w q ⟨le_rfl, zero_le_one⟩)) _
    refine (lintegral_mono hinner).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hLM
      (ae_of_all _ fun w => mul_nonneg (hΛ0 w) (P.Mw_nonneg V H q w))]
    exact ENNReal.ofReal_le_ofReal hLMb
  -- Step 4: conclude.
  have hLM0 : 0 ≤ LM := (integral_nonneg fun w => mul_nonneg (hΛ0 w) (P.Mw_nonneg V H q w)).trans hLMb
  have hevar_all : evariance μ0 μW ≤ ENNReal.ofReal (Kpoin * Kf * LM / nR) := by
    refine (hevar1.trans hevar2).trans ?_
    refine (mul_le_mul_right hMw_bound _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hKpoin0, ← ENNReal.ofReal_mul (mul_nonneg hKpoin0 hKfac0)]
    congr 1; simp only [Kfac]; ring
  rw [variance]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hevar_all).trans
    (le_of_eq (ENNReal.toReal_ofReal (div_nonneg (by positivity) (nR_pos Q).le)))

/-- The constant `V₀` of `var0_le_fam_lam_poincare`. -/
noncomputable def PopProb.V0LamP (Q : Consts ι κ) (CL CR Cζ Cξ CpL CpR : ℝ) (q : ℕ) (Λ4 : ℝ) : ℝ :=
  max CpL CpR *
    (2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2) *
      (Real.sqrt (Real.sqrt Λ4) * Real.sqrt (Real.sqrt (P.DMw4 V Q q)))

/-- **Non-Gaussian Poincaré bound for observables depending on the row inputs, with the factor `λ(w)`**:
`Var_w(E_g ζ_w(x_0)) ≤ V₀/n`, with `V₀` independent of `n`. -/
theorem PopProb.var0_le_fam_lam_poincare [Nonempty ι] [Nonempty κ]
    {CpL CpR : ℝ} (hPL : HasPoincare P.PL CpL) (hPR : HasPoincare P.PR CpR)
    {Q : Consts ι κ} (H : P.QHyps Q) {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : W → Frozen.Obs Sp) (hoC : ContDiff ℝ 1 fun p : W × Sp => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ) {lam : W → ℝ} (hlm : Measurable lam) (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤
      Cξ ^ 2 / nR * (1 + ‖y‖ / Q.s + lam w) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    {Λ4 : ℝ} (il : Integrable (fun w => (1 + lam w) ^ (8 * q)) (PW ι κ P.PL P.PR))
    (hΛ : ∫ w, (1 + lam w) ^ (8 * q) ∂(PW ι κ P.PL P.PR) ≤ Λ4) :
    variance (fun w : W => ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
      (PW ι κ P.PL P.PR) ≤ P.V0LamP V Q CL CR Cζ Cξ CpL CpR q Λ4 / nR := by
  have hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2 := hoC.continuous
  have hFc : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) :=
    hoc.comp (continuous_fst.prodMk (P.continuous_Xs V 0))
  have hF2 := P.integrable_F2_lam V H o hoc hC q hlm hl0 h1 h00 mNL mNR il ⟨le_rfl, zero_le_one⟩
  have hKf : 0 ≤ 2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2 := by
    positivity
  have h := P.var0_le_abstract_w_poincare V hPL hPR H q (Λ := fun w => (1 + lam w) ^ (2 * q)) hFc
    (fun w => P.integrable_obs_w V w (o w) 0) hF2
    (fun g => (P.rowNormSq_dF0_lam V H hCL hCR o hoC hC q hl0 h1 hξ g).1) hKf
    ((measurable_const.add hlm).pow_const (2 * q)) (fun w => by have := hl0 w; positivity)
    (fun g w => (P.rowNormSq_dF0_lam V H hCL hCR o hoC hC q hl0 h1 hξ g).2 w)
    (P.integrable_LamMw V H q hlm hl0 mNL mNR il) (P.int_LamMw_le V H q hlm hl0 mNL mNR il hΛ)
  refine h.trans (le_of_eq ?_)
  simp only [PopProb.V0LamP]

/-- **`cor:obs-smooth`, variance part, in the paper's form (with the `λ(w)` / `‖ξ‖/√n` factor) for
arbitrary non-Gaussian row-input laws satisfying `HasPoincare`**: for every `s ∈ [0, 1]`,
`E(ζ(x_s) − E ζ(x_0))² ≤ C/n`, `Var ζ(x_s) ≤ C/n`, and `P(|ζ(x_s) − E ζ(x_0)| ≥ t/√n) ≤ C/t²` with
`C` independent of `n`. -/
theorem PopProb.obs_var_tail_ann_fam_lam_poincare [Nonempty ι] [Nonempty κ]
    {CpL CpR : ℝ} (hPL : HasPoincare P.PL CpL) (hPR : HasPoincare P.PR CpR)
    {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : W → Frozen.Obs Sp) (hoC : ContDiff ℝ 1 fun p : W × Sp => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ) {lam : W → ℝ} (hlm : Measurable lam) (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤
      Cξ ^ 2 / nR * (1 + ‖y‖ / Q.s + lam w) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    {Λ4 : ℝ} (il : Integrable (fun w => (1 + lam w) ^ (8 * q)) (PW ι κ P.PL P.PR))
    (hΛ : ∫ w, (1 + lam w) ^ (8 * q) ∂(PW ι κ P.PL P.PR) ≤ Λ4)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsLamV V Q Cζ q Λ4 + 2 * P.V0LamP V Q CL CR Cζ Cξ CpL CpR q Λ4
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) :=
  P.obs_L2_var_tail_ann_lam V H hA hV o hoC.continuous hC q hlm hl0 h1 h2 h00 mNL mNR il hΛ hs
    (P.var0_le_fam_lam_poincare V hPL hPR H hCL hCR o hoC hC q hlm hl0 h1 hξ h00 mNL mNR il hΛ)

end FamPoincareLam

/-! ### Non-convex gradient descent with non-Gaussian Poincaré laws and the `‖ξ‖/√n` factor -/

section GDLamPoincare

open Fld

/-- **`cor:obs-smooth`, variance part, with the `‖ξ‖/√n` factor for non-convex gradient descent**
(`thm:nonconvex`) with arbitrary non-Gaussian Poincaré label and initial-weight laws `D.PL, D.PR`
having finite `32(q+1)`-th moments. -/
theorem GDPop.obs_var_tail_ann_gd_lam_poincare (D : GDPop) {M : ℕ} (hM : 0 < M)
    {CpL CpR : ℝ} (hPL : HasPoincare D.PL CpL) (hPR : HasPoincare D.PR CpR)
    {Cy : ℝ} (hCy : 0 ≤ Cy)
    (hlp_cd : ContDiff ℝ 1 fun q : ℝ × ℝ => D.G.lp q.1 q.2)
    (hlp_dy : ∀ y u, |deriv (fun y' => D.G.lp y' u) y| ≤ Cy)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (o : (ι → ℝ) × (κ → ℝ) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M)))
    (hoC : ContDiff ℝ 1 fun p : ((ι → ℝ) × (κ → ℝ)) × EuclideanSpace ℝ ((ι ⊕ κ) × GK M) => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    {hL hR : ℝ → ℝ} (hLm : Measurable hL) (hRm : Measurable hR)
    (iL : Integrable (fun y => hL y ^ (8 * q)) D.PL) (iR : Integrable (fun w => hR w ^ (8 * q)) D.PR)
    (mL : Integrable (fun y : ℝ => |y| ^ (32 * (q + 1))) D.PL)
    (mR : Integrable (fun w : ℝ => |w| ^ (32 * (q + 1))) D.PR)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤
      Cξ ^ 2 / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s + lamH hL hR w) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ D.PL D.PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let P := D.pop M
    let V := D.fp M
    let CL := (M : ℝ) * |D.G.η| * Cy
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂(P.PJ ι κ)
    let Λ4 := 2 ^ (8 * q) * (1 + 2 ^ (4 * q) * ((∫ y, hL y ^ (8 * q) ∂D.PL) +
      Q.α⁻¹ ^ (4 * q) * ∫ w, hR w ^ (8 * q) ∂D.PR))
    let C := 2 * P.CObsLamV V Q Cζ q Λ4 + 2 * P.V0LamP V Q CL 1 Cζ Cξ CpL CpR q Λ4
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) (P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have := D.pL
  have := D.pR
  have hmL : Integrable (fun y => |D.G.lp y 0| ^ (32 * (q + 1))) D.PL := by
    have hlip : ∀ y : ℝ, |D.G.lp y 0| ≤ |D.G.lp 0 0| + Cy * |y| := fun y => by
      have hdiff : ∀ x : ℝ, HasDerivAt (fun y' => D.G.lp y' 0) (deriv (fun y' => D.G.lp y' 0) x) x := fun x =>
        ((hlp_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x).hasDerivAt
      have hsub : |D.G.lp y 0 - D.G.lp 0 0| ≤ Cy * |y| := by
        rcases lt_trichotomy 0 y with hy | rfl | hy
        · obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope (fun y' => D.G.lp y' 0)
            (fun x => deriv (fun y' => D.G.lp y' 0) x) hy
            (fun x _ => (hdiff x).continuousAt.continuousWithinAt) (fun x _ => hdiff x)
          have h1 : D.G.lp y 0 - D.G.lp 0 0 = deriv (fun y' => D.G.lp y' 0) c * y := by
            rw [sub_zero] at hsl; rw [hsl, div_mul_cancel₀ _ hy.ne']
          rw [h1, abs_mul]
          exact mul_le_mul_of_nonneg_right (hlp_dy c 0) (abs_nonneg y)
        · simp
        · obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope (fun y' => D.G.lp y' 0)
            (fun x => deriv (fun y' => D.G.lp y' 0) x) hy
            (fun x _ => (hdiff x).continuousAt.continuousWithinAt) (fun x _ => hdiff x)
          have h1 : D.G.lp 0 0 - D.G.lp y 0 = deriv (fun y' => D.G.lp y' 0) c * (-y) := by
            rw [zero_sub] at hsl; rw [hsl, div_mul_cancel₀ _ (neg_pos.2 hy).ne']
          rw [abs_sub_comm, h1, abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_right (hlp_dy c 0) (abs_nonneg y)
      have := abs_add_le (D.G.lp 0 0) (D.G.lp y 0 - D.G.lp 0 0)
      simp only [add_sub_cancel] at this; linarith
    have hc : Continuous fun y : ℝ => |D.G.lp y 0| ^ (32 * (q + 1)) :=
      ((D.hl0.comp (continuous_id.prodMk continuous_const)).abs).pow _
    have hdom : Integrable (fun y : ℝ =>
        2 ^ (32 * (q + 1)) * |D.G.lp 0 0| ^ (32 * (q + 1)) +
          2 ^ (32 * (q + 1)) * Cy ^ (32 * (q + 1)) * |y| ^ (32 * (q + 1))) D.PL :=
      (integrable_const _).add (mL.const_mul _)
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    have h1' := pow_le_pow_left₀ (abs_nonneg _) (hlip y) (32 * (q + 1))
    have h2' := add_pow_le' (q := 32 * (q + 1)) (abs_nonneg (D.G.lp 0 0)) hCy (abs_nonneg y)
    refine (h1'.trans h2').trans (le_of_eq ?_); ring
  have hmNL := int_g0sqN (N := 16 * (q + 1)) (D.famL M) D.PL
    (by simpa [show 2 * (16 * (q + 1)) = 32 * (q + 1) by omega] using hmL) (by positivity) le_rfl (D.norm_grL M)
  have hmNR := int_g0sqN (N := 16 * (q + 1)) (D.famR M) D.PR (h := fun w => w)
    (by simpa [show 2 * (16 * (q + 1)) = 32 * (q + 1) by omega] using mR) zero_le_one (by positivity) (D.norm_grR M)
  have e8 : 2 * (4 * q) = 8 * q := by ring
  obtain ⟨li, le⟩ := lamH_moment (ι := ι) (κ := κ) Q D.PL D.PR hLm hRm (4 * q) (by rw [e8]; exact iL)
    (by rw [e8]; exact iR)
  rw [e8] at li le
  obtain ⟨il, hΛ⟩ := one_add_pow_moment (measurable_lamH hLm hRm) (lamH_nonneg hL hR) (8 * q) li le
  exact (D.pop M).obs_var_tail_ann_fam_lam_poincare (D.fp M) hPL hPR H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec
    (D.rowFamC1_L M hCy hlp_cd hlp_dy) (D.rowFamC1_R M) o hoC hC q (measurable_lamH hLm hRm) (lamH_nonneg hL hR)
    h1 h2 hξ h00 hmNL hmNR il hΛ hs

end GDLamPoincare

end FrozenCGMT.MSR
