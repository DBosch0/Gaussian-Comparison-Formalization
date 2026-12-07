import FrozenCGMT.BEN.GalerkinSrcProb
open MeasureTheory
lemma int_sq_le_of_eLpNorm {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal δ) : ∫ x, f x ^ 2 ∂μ ≤ δ ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.ofReal_le_ofReal_iff hδ] at h
  have e : ∀ x, ‖f x‖ ^ (2:ENNReal).toReal = f x ^ 2 := by
    intro x; rw [show (2:ENNReal).toReal = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  simp_rw [e] at h
  rw [show ((2:ENNReal).toReal)⁻¹ = (1/2:ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_le_iff] at h
  exact h.2
#check @Continuous.integral_hasStrictDerivAt
#check @intervalIntegral.norm_integral_le_of_norm_le_const
#check @intervalIntegral.integral_interval_sub_left
#check @BoundedContinuousFunction.norm_coe_le_norm
#check @contDiff_one_iff_deriv
#check @intervalIntegral.integral_of_le
#check @MemLp.integrable_sq
