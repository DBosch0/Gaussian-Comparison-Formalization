/-
**The Gaussian Poincaré inequality in the row inputs.** For independent Gaussian row inputs `ξ_i ~ P_L`, `ς_j ~ P_R`
and a `C¹` function `F(w)`, `w = (ξ, ς)`,

  `E|F(w') − F(w)|² ≤ (π²/4)(v_L + v_R) E b(w)`   if `Σ_i ‖∂_{ξ_i}F‖² + Σ_j ‖∂_{ς_j}F‖² ≤ b`,

with `v = E‖ξ − Eξ‖²` (`row_poincare`). The left side is `2 Var F(w)` when the variance exists.
-/
import FrozenCGMT.Annealed.Poincare
import FrozenCGMT.Annealed.RowAvg

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Annealed

section Lin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

/-- `v = E‖ξ − Eξ‖²`. -/
noncomputable def rowVar (μ : Measure E) : ℝ := ∫ x, ‖x - ∫ y, y ∂μ‖ ^ 2 ∂μ

lemma rowVar_nonneg (μ : Measure E) : 0 ≤ rowVar μ := integral_nonneg fun _ => sq_nonneg _

lemma memLp_lin (μ : Measure E) [IsGaussian μ] (L : E →L[ℝ] ℝ) : MemLp L 2 μ :=
  ContinuousLinearMap.comp_memLp' L (IsGaussian.memLp_two_id (μ := μ))

lemma lin_mean (μ : Measure E) [IsGaussian μ] (L : E →L[ℝ] ℝ) : L (∫ x, x ∂μ) = ∫ x, L x ∂μ :=
  (L.integral_comp_comm (IsGaussian.integrable_id (μ := μ))).symm

/-- `∫⁻ |L(x − m)|² = Var L`. -/
lemma lint_lin (μ : Measure E) [IsGaussian μ] (L : E →L[ℝ] ℝ) :
    ∫⁻ x, ‖L (x - ∫ y, y ∂μ)‖ₑ ^ 2 ∂μ = ENNReal.ofReal (variance L μ) := by
  have e : ∀ x, L (x - ∫ y, y ∂μ) = L x - ∫ y, L y ∂μ := fun x => by rw [map_sub, lin_mean]
  simp only [e]
  rw [ofReal_variance (memLp_lin μ L)]
  rfl

lemma var_lin_le (μ : Measure E) [IsGaussian μ] (L : E →L[ℝ] ℝ) : variance L μ ≤ ‖L‖ ^ 2 * rowVar μ := by
  have e : ∀ x, L x - ∫ y, L y ∂μ = L (x - ∫ y, y ∂μ) := fun x => by rw [map_sub, lin_mean]
  have hi : Integrable (fun x => ‖x - ∫ y, y ∂μ‖ ^ 2) μ :=
    ((IsGaussian.memLp_two_id (μ := μ)).sub (memLp_const _)).integrable_norm_pow (by norm_num)
  rw [variance_eq_integral L.continuous.aemeasurable, rowVar, ← integral_const_mul]
  simp only [e]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) (hi.const_mul _)
    (Filter.Eventually.of_forall fun x => ?_)
  show L (x - ∫ y, y ∂μ) ^ 2 ≤ ‖L‖ ^ 2 * ‖x - ∫ y, y ∂μ‖ ^ 2
  rw [← mul_pow, ← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

/-- A product of Gaussian measures is Gaussian. -/
lemma isGaussian_pi {τ : Type*} [Fintype τ] (μ : Measure E) [IsGaussian μ] :
    IsGaussian (Measure.pi fun _ : τ => μ) := by
  have h := iIndepFun.hasGaussianLaw (P := Measure.pi fun _ : τ => μ) (X := fun (i : τ) (x : τ → E) => x i)
    (fun i => ⟨(measurable_pi_apply i).aemeasurable, by
      have := (measurePreserving_eval (fun _ : τ => μ) i).map_eq
      show IsGaussian ((Measure.pi fun _ : τ => μ).map (Function.eval i))
      rw [this]; infer_instance⟩)
    (iIndepFun_pi (X := fun _ : τ => (id : E → E)) fun i => aemeasurable_id)
  have h2 := h.isGaussian_map
  have e : (fun (x : τ → E) (i : τ) => x i) = id := rfl
  rw [e, Measure.map_id] at h2
  exact h2

lemma var_pi {τ : Type*} [Fintype τ] [DecidableEq τ] (μ : Measure E) [IsGaussian μ] (L : (τ → E) →L[ℝ] ℝ) :
    variance L (Measure.pi fun _ : τ => μ) ≤
      (∑ i, ‖L ∘L ContinuousLinearMap.single ℝ (fun _ : τ => E) i‖ ^ 2) * rowVar μ := by
  have e : (L : (τ → E) → ℝ) = ∑ i, fun x : τ → E => (L ∘L ContinuousLinearMap.single ℝ (fun _ : τ => E) i) (x i) := by
    funext x
    rw [Finset.sum_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
    rw [← map_sum, Finset.univ_sum_single]
  rw [e, variance_sum_pi (μ := fun _ : τ => μ)
    (X := fun i => (L ∘L ContinuousLinearMap.single ℝ (fun _ : τ => E) i)) fun i => memLp_lin μ _, sum_mul]
  exact sum_le_sum fun i _ => var_lin_le μ _

end Lin

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [MeasurableSpace EL] [BorelSpace EL]
  [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [MeasurableSpace ER] [BorelSpace ER]
  [SecondCountableTopology ER] [CompleteSpace ER]

/-- The inclusion of row `i` of `L`. -/
noncomputable def incL (κ ER : Type*) [Fintype κ] [NormedAddCommGroup ER] [NormedSpace ℝ ER] (i : ι) :
    EL →L[ℝ] (ι → EL) × (κ → ER) :=
  ContinuousLinearMap.inl ℝ (ι → EL) (κ → ER) ∘L ContinuousLinearMap.single ℝ (fun _ : ι => EL) i

/-- The inclusion of row `j` of `R`. -/
noncomputable def incR (ι EL : Type*) [Fintype ι] [NormedAddCommGroup EL] [NormedSpace ℝ EL] (j : κ) :
    ER →L[ℝ] (ι → EL) × (κ → ER) :=
  ContinuousLinearMap.inr ℝ (ι → EL) (κ → ER) ∘L ContinuousLinearMap.single ℝ (fun _ : κ => ER) j

/-- `Σ_i ‖∂_{ξ_i}‖² + Σ_j ‖∂_{ς_j}‖²` of a linear form. -/
noncomputable def rowNormSq (L : (ι → EL) × (κ → ER) →L[ℝ] ℝ) : ℝ :=
  ∑ i, ‖L ∘L incL κ ER i‖ ^ 2 + ∑ j, ‖L ∘L incR ι EL j‖ ^ 2

variable (PL : Measure EL) (PR : Measure ER) [IsGaussian PL] [IsGaussian PR]

lemma isGaussian_PW : IsGaussian (PW ι κ PL PR) := by
  have := isGaussian_pi (τ := ι) PL
  have := isGaussian_pi (τ := κ) PR
  infer_instance

lemma var_PW (L : (ι → EL) × (κ → ER) →L[ℝ] ℝ) :
    variance L (PW ι κ PL PR) ≤ (rowVar PL + rowVar PR) * rowNormSq L := by
  have := isGaussian_pi (τ := ι) PL
  have := isGaussian_pi (τ := κ) PR
  rw [variance_dual_prod' (memLp_lin _ _) (memLp_lin _ _)]
  have h1 := var_pi PL (L ∘L ContinuousLinearMap.inl ℝ (ι → EL) (κ → ER))
  have h2 := var_pi PR (L ∘L ContinuousLinearMap.inr ℝ (ι → EL) (κ → ER))
  have v1 := rowVar_nonneg PL
  have v2 := rowVar_nonneg PR
  set A := ∑ i, ‖L ∘L incL κ ER i‖ ^ 2 with hA
  set B := ∑ j, ‖L ∘L incR ι EL j‖ ^ 2 with hB
  have a0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have b0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have h1' : variance (L ∘L ContinuousLinearMap.inl ℝ (ι → EL) (κ → ER)) (Measure.pi fun _ : ι => PL) ≤
    A * rowVar PL := h1
  have h2' : variance (L ∘L ContinuousLinearMap.inr ℝ (ι → EL) (κ → ER)) (Measure.pi fun _ : κ => PR) ≤
    B * rowVar PR := h2
  have e : rowNormSq L = A + B := rfl
  rw [e]
  nlinarith [mul_nonneg a0 v2, mul_nonneg b0 v1]

/-- **Gaussian Poincaré in the row inputs.** -/
theorem row_poincare {F : (ι → EL) × (κ → ER) → ℝ} (hF : ContDiff ℝ 1 F) {b : (ι → EL) × (κ → ER) → ℝ}
    (hb : ∀ w, rowNormSq (fderiv ℝ F w) ≤ b w) :
    ∫⁻ w, (∫⁻ w', ‖F w' - F w‖ₑ ^ 2 ∂(PW ι κ PL PR)) ∂(PW ι κ PL PR) ≤
      ENNReal.ofReal (Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR)) *
        ∫⁻ w, ENNReal.ofReal (b w) ∂(PW ι κ PL PR) := by
  have hG : IsGaussian (PW ι κ PL PR) := isGaussian_PW PL PR
  have hv : 0 ≤ rowVar PL + rowVar PR := add_nonneg (rowVar_nonneg _) (rowVar_nonneg _)
  have h := gauss_lpoincare (PW ι κ PL PR) hF
  have c0 := hF.continuous
  have c1 := hF.continuous_fderiv one_ne_zero
  have m1 : Measurable fun p : ((ι → EL) × (κ → ER)) × ((ι → EL) × (κ → ER)) => ‖F p.2 - F p.1‖ₑ ^ 2 :=
    (by fun_prop : Continuous fun p : ((ι → EL) × (κ → ER)) × ((ι → EL) × (κ → ER)) =>
      F p.2 - F p.1).measurable.eNorm.pow_const 2
  have m2 : Measurable fun p : ((ι → EL) × (κ → ER)) × ((ι → EL) × (κ → ER)) =>
      ‖fderiv ℝ F p.1 (p.2 - ∫ x, x ∂(PW ι κ PL PR))‖ₑ ^ 2 :=
    ((c1.comp continuous_fst).clm_apply
      (continuous_snd.sub continuous_const)).measurable.eNorm.pow_const 2
  rw [lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2.aemeasurable] at h
  refine h.trans ?_
  have hc : ENNReal.ofReal (rowVar PL + rowVar PR) * ∫⁻ w, ENNReal.ofReal (b w) ∂(PW ι κ PL PR) =
      ∫⁻ w, ENNReal.ofReal (rowVar PL + rowVar PR) * ENNReal.ofReal (b w) ∂(PW ι κ PL PR) :=
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc, hc]
  refine mul_le_mul_right (lintegral_mono fun w => ?_) _
  show ∫⁻ y, ‖fderiv ℝ F w (y - ∫ x, x ∂(PW ι κ PL PR))‖ₑ ^ 2 ∂(PW ι κ PL PR) ≤ _
  rw [lint_lin (PW ι κ PL PR) (fderiv ℝ F w), ← ENNReal.ofReal_mul hv]
  exact ENNReal.ofReal_le_ofReal ((var_PW PL PR _).trans (mul_le_mul_of_nonneg_left (hb w) hv))

end FrozenCGMT.Annealed
