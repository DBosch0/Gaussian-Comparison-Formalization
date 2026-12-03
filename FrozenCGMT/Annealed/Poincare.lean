/-
**The Gaussian Poincaré inequality for `C¹` functions**, on any separable Banach space and for any Gaussian law.

`Frozen/…` uses `gaussian_poincare` (constant `1`, `F ∈ C²`). The row inputs enter only through `C¹` functions
(`ass:main`), so `lem:var` needs a `C¹` version there. Let `z_θ = cos θ x + sin θ y` for independent `x, y ∼ μ`
(centred). Then `F(y) − F(x) = ∫₀^{π/2} F'(z_θ) z'_θ dθ`, and `(z_θ, z'_θ)` has the law of `(x, y)`
(Mathlib's `IsGaussian.map_rotation_eq_self`). Hence

  `∫∫ |F(y) − F(x)|² ≤ (π²/4) ∫∫ |F'(x)(y − m)|²`   (`gauss_lpoincare`).

It is stated with `∫⁻`, so it has no integrability hypothesis.
-/
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Annealed

/-- Cauchy–Schwarz on `[0, T]` for a continuous function. -/
lemma sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ t in (0:ℝ)..T, f t‖ₑ ^ 2 ≤ ENNReal.ofReal T * ∫⁻ t in Set.Ioc 0 T, ‖f t‖ₑ ^ 2 := by
  have hi : IntervalIntegrable f volume 0 T := hf.intervalIntegrable _ _
  have h1 : ‖∫ t in (0:ℝ)..T, f t‖ₑ ≤ ∫⁻ t in Set.Ioc 0 T, ‖f t‖ₑ := by
    rw [intervalIntegral.integral_of_le hT]
    exact eNorm_integral_le_lintegral_eNorm _
  have hm : AEMeasurable (fun t => ‖f t‖ₑ) (volume.restrict (Set.Ioc 0 T)) :=
    hf.measurable.eNorm.aemeasurable
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioc 0 T)) Real.HolderConjugate.two_two
    hm (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero] at h2
  have h3 := pow_le_pow_left' (h1.trans h2) 2
  refine h3.trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num
  rw [mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

/-- The rotated pair `(cos θ x + sin θ y, −sin θ x + cos θ y)`. -/
noncomputable def rotP (θ : ℝ) (p : E × E) : E × E :=
  (Real.cos θ • p.1 + Real.sin θ • p.2, -Real.sin θ • p.1 + Real.cos θ • p.2)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
lemma continuous_rotP : Continuous fun q : ℝ × (E × E) => rotP q.1 q.2 := by
  unfold rotP; fun_prop

/-- `G(x, y) = F'(x) y`. -/
noncomputable def dirD (F : E → ℝ) (p : E × E) : ℝ := fderiv ℝ F p.1 p.2

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
lemma continuous_dirD {F : E → ℝ} (hF : ContDiff ℝ 1 F) : Continuous (dirD F) :=
  ((hF.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
lemma hasDerivAt_rotP {F : E → ℝ} (hF : ContDiff ℝ 1 F) (p : E × E) (θ : ℝ) :
    HasDerivAt (fun θ => F (rotP θ p).1) (dirD F (rotP θ p)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (rotP θ p).1) (rotP θ p).2 θ :=
    ((Real.hasDerivAt_cos θ).smul_const p.1).add ((Real.hasDerivAt_sin θ).smul_const p.2)
  have h2 : HasFDerivAt F (fderiv ℝ F (rotP θ p).1) (rotP θ p).1 :=
    ((hF.differentiable one_ne_zero) _).hasFDerivAt
  have h3 : HasFDerivAt (fun θ : ℝ => F ((rotP θ p).1))
      (fderiv ℝ F (rotP θ p).1 ∘L ContinuousLinearMap.toSpanSingleton ℝ (rotP θ p).2) θ :=
    HasFDerivAt.comp θ h2 h1.hasFDerivAt
  have h4 := h3.hasDerivAt
  simpa [dirD] using h4

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
lemma rot_pointwise {F : E → ℝ} (hF : ContDiff ℝ 1 F) (p : E × E) : ‖F p.2 - F p.1‖ₑ ^ 2 ≤
    ENNReal.ofReal (π / 2) * ∫⁻ θ in Set.Ioc 0 (π / 2), ‖dirD F (rotP θ p)‖ₑ ^ 2 := by
  have cr : Continuous fun θ : ℝ => rotP θ p := by unfold rotP; fun_prop
  have cθ : Continuous fun θ => dirD F (rotP θ p) := (continuous_dirD hF).comp cr
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π / 2)
    (f := fun θ => F (rotP θ p).1) (f' := fun θ => dirD F (rotP θ p)) (fun θ _ => hasDerivAt_rotP hF p θ) (cθ.intervalIntegrable _ _)
  have e : F p.2 - F p.1 = ∫ θ in (0:ℝ)..(π / 2), dirD F (rotP θ p) := by rw [h]; simp [rotP]
  rw [e]
  exact sq_integral_le cθ (by positivity)

lemma lintegral_rotP (μ : Measure E) [IsGaussian μ] (hμ : μ[id] = 0) {g : E × E → ℝ≥0∞} (hg : Measurable g)
    (θ : ℝ) : ∫⁻ p, g (rotP θ p) ∂(μ.prod μ) = ∫⁻ p, g p ∂(μ.prod μ) := by
  have e : ∀ p : E × E, rotP θ p = ContinuousLinearMap.rotation θ p := fun p => by
    simp [rotP, ContinuousLinearMap.rotation_apply]
  simp only [e]
  conv_rhs => rw [← IsGaussian.map_rotation_eq_self hμ θ]
  rw [lintegral_map hg (by fun_prop)]

/-- The centred case. -/
theorem gauss_lpoincare₀ (μ : Measure E) [IsGaussian μ] (hμ : μ[id] = 0) {F : E → ℝ} (hF : ContDiff ℝ 1 F) :
    ∫⁻ p, ‖F p.2 - F p.1‖ₑ ^ 2 ∂(μ.prod μ) ≤
      ENNReal.ofReal (π ^ 2 / 4) * ∫⁻ p, ‖dirD F p‖ₑ ^ 2 ∂(μ.prod μ) := by
  have hT : (0:ℝ) ≤ π / 2 := by positivity
  have hg : Measurable fun p : E × E => ‖dirD F p‖ₑ ^ 2 :=
    (continuous_dirD hF).measurable.eNorm.pow_const 2
  have hmeas : Measurable fun q : (E × E) × ℝ => ‖dirD F (rotP q.2 q.1)‖ₑ ^ 2 :=
    hg.comp (continuous_rotP.comp continuous_swap).measurable
  calc ∫⁻ p, ‖F p.2 - F p.1‖ₑ ^ 2 ∂(μ.prod μ)
      ≤ ∫⁻ p, (ENNReal.ofReal (π / 2) * ∫⁻ θ in Set.Ioc 0 (π / 2), ‖dirD F (rotP θ p)‖ₑ ^ 2) ∂(μ.prod μ) :=
        lintegral_mono (rot_pointwise hF)
    _ = ENNReal.ofReal (π / 2) * ∫⁻ θ in Set.Ioc 0 (π / 2), ∫⁻ p, ‖dirD F (rotP θ p)‖ₑ ^ 2 ∂(μ.prod μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas.aemeasurable]
    _ = ENNReal.ofReal (π / 2) * ∫⁻ _ in Set.Ioc 0 (π / 2), ∫⁻ p, ‖dirD F p‖ₑ ^ 2 ∂(μ.prod μ) := by
        congr 1
        exact lintegral_congr fun θ => lintegral_rotP μ hμ hg θ
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
          sub_zero, mul_comm (∫⁻ p, ‖dirD F p‖ₑ ^ 2 ∂(μ.prod μ)), ← mul_assoc, ← ENNReal.ofReal_mul hT]
        congr 2; ring

/-- **Gaussian Poincaré for `C¹` functions**, with mean `m`. -/
theorem gauss_lpoincare (μ : Measure E) [IsGaussian μ] {F : E → ℝ} (hF : ContDiff ℝ 1 F) :
    ∫⁻ p, ‖F p.2 - F p.1‖ₑ ^ 2 ∂(μ.prod μ) ≤
      ENNReal.ofReal (π ^ 2 / 4) * ∫⁻ p, ‖fderiv ℝ F p.1 (p.2 - ∫ x, x ∂μ)‖ₑ ^ 2 ∂(μ.prod μ) := by
  set m := ∫ x, x ∂μ with hm
  set ν := μ.map (fun x => x - m) with hν
  have hid : Integrable (fun x : E => x) μ := IsGaussian.integrable_id
  have hν0 : ν[id] = 0 := by
    rw [hν, integral_map (by fun_prop) aestronglyMeasurable_id]
    simp only [id]
    rw [integral_sub hid (integrable_const _)]; simp [hm]
  have hF' : ContDiff ℝ 1 (fun x => F (x + m)) := hF.comp (contDiff_id.add contDiff_const)
  have h := gauss_lpoincare₀ ν hν0 hF'
  have hp : ν.prod ν = (μ.prod μ).map (fun p => (p.1 - m, p.2 - m)) := by
    rw [hν, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]; rfl
  have hmp : Measurable fun p : E × E => (p.1 - m, p.2 - m) := by fun_prop
  have c1 : Measurable fun p : E × E => ‖F (p.2 + m) - F (p.1 + m)‖ₑ ^ 2 := by
    have : Continuous F := hF.continuous
    exact (by fun_prop : Continuous fun p : E × E => F (p.2 + m) - F (p.1 + m)).measurable.eNorm.pow_const 2
  have c2 : Measurable fun p : E × E => ‖dirD (fun x => F (x + m)) p‖ₑ ^ 2 :=
    (continuous_dirD hF').measurable.eNorm.pow_const 2
  rw [hp, lintegral_map c1 hmp, lintegral_map c2 hmp] at h
  simpa [dirD, fderiv_comp_add_right] using h

end FrozenCGMT.Annealed
