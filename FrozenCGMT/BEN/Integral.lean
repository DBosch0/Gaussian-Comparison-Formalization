/-
**Differentiation under the time integral for Galerkin row functions.**

`G h Φ A y = ∫₀¹ h(⟪Φ(t), y⟫) A(t) dt`. If `h' = h'` is bounded, `DG(y) = G h' Φ (up Φ A) y` with
`up Φ A t = ⟪Φ(t), ·⟫ A(t)`; iterating gives the derivatives of the BEN row gradients and their bounds.
-/
import Mathlib

open MeasureTheory intervalIntegral RealInnerProductSpace

namespace FrozenCGMT.BENRow

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- `G h Φ A y = ∫₀¹ h(⟪Φ t, y⟫) • A t`. -/
noncomputable def G (h : ℝ → ℝ) (Φ : ℝ → E) (A : ℝ → F) (y : E) : F :=
  ∫ t in (0:ℝ)..1, h ⟪Φ t, y⟫ • A t

/-- `up Φ A t = ⟪Φ t, ·⟫ • A t`. -/
noncomputable def up (Φ : ℝ → E) (A : ℝ → F) (t : ℝ) : E →L[ℝ] F := (innerSL ℝ (Φ t)).smulRight (A t)

@[simp] lemma up_apply (Φ : ℝ → E) (A : ℝ → F) (t : ℝ) (v : E) : up Φ A t v = ⟪Φ t, v⟫ • A t := by
  simp [up]

lemma continuous_up {Φ : ℝ → E} {A : ℝ → F} (hΦ : Continuous Φ) (hA : Continuous A) :
    Continuous (up Φ A) := by
  have h1 : Continuous fun t => ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (innerSL ℝ (Φ t)) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).continuous.comp ((innerSL ℝ).continuous.comp hΦ)
  exact h1.clm_apply hA

lemma norm_up_le (Φ : ℝ → E) (A : ℝ → F) (t : ℝ) : ‖up Φ A t‖ ≤ ‖Φ t‖ * ‖A t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [up_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪Φ t, v⟫| * ‖A t‖ ≤ (‖Φ t‖ * ‖v‖) * ‖A t‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := by ring

lemma integrand_cont {h : ℝ → ℝ} (hh : Continuous h) {Φ : ℝ → E} {A : ℝ → F} (hΦ : Continuous Φ)
    (hA : Continuous A) (y : E) : Continuous fun t => h ⟪Φ t, y⟫ • A t :=
  (hh.comp (hΦ.inner continuous_const)).smul hA

/-- **Differentiation under the integral**, with a local bound on `h'`. -/
theorem hasFDerivAt_G_loc {h h' : ℝ → ℝ} (hd : ∀ u, HasDerivAt h (h' u) u) (hc' : Continuous h')
    {Φ : ℝ → E} {A : ℝ → F} (hΦ : Continuous Φ) (hA : Continuous A) (y : E) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Metric.ball y 1, |h' ⟪Φ t, x⟫| ≤ B) :
    HasFDerivAt (G h Φ A) (G h' Φ (up Φ A) y) y := by
  have hh : Continuous h := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  have hder : ∀ x t, HasFDerivAt (fun x => h ⟪Φ t, x⟫ • A t) (h' ⟪Φ t, x⟫ • up Φ A t) x := by
    intro x t
    have h1 := (hd ⟪Φ t, x⟫).comp_hasFDerivAt x ((innerSL ℝ (Φ t)).hasFDerivAt)
    have h2 := h1.smul_const (A t)
    have e : h' ⟪Φ t, x⟫ • up Φ A t = (h' ⟪Φ t, x⟫ • innerSL ℝ (Φ t)).smulRight (A t) := by
      ext v; simp [up, smul_smul]
    rw [e]; exact h2
  have hup := continuous_up hΦ hA
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (s := Metric.ball y 1) (bound := fun t => B * ‖up Φ A t‖) (F' := fun x t => h' ⟪Φ t, x⟫ • up Φ A t)
    (Metric.ball_mem_nhds y one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x => (integrand_cont hh hΦ hA x).aestronglyMeasurable
  · exact (integrand_cont hh hΦ hA y).intervalIntegrable _ _
  · exact (integrand_cont hc' hΦ hup y).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [norm_smul, Real.norm_eq_abs]
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact mul_le_mul_of_nonneg_right (hB t (Set.Ioc_subset_Icc_self ht) x hx) (norm_nonneg _)
  · exact (continuous_const.mul hup.norm).intervalIntegrable _ _
  · exact Filter.Eventually.of_forall fun t _ x _ => hder x t

/-- **Differentiation under the integral** (global bound on `h'`). -/
theorem hasFDerivAt_G {h h' : ℝ → ℝ} (hd : ∀ u, HasDerivAt h (h' u) u) (hc' : Continuous h') {B : ℝ}
    (hB : ∀ u, |h' u| ≤ B) {Φ : ℝ → E} {A : ℝ → F} (hΦ : Continuous Φ) (hA : Continuous A) (y : E) :
    HasFDerivAt (G h Φ A) (G h' Φ (up Φ A) y) y :=
  hasFDerivAt_G_loc hd hc' hΦ hA y (B := B) fun _ _ _ _ => hB _

/-- A local bound for a continuous `k` along `⟪Φ t, x⟫`. -/
lemma exists_bound [ProperSpace E] {k : ℝ → ℝ} (hk : Continuous k) {Φ : ℝ → E} (hΦ : Continuous Φ) (y : E) :
    ∃ B, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Metric.ball y 1, |k ⟪Φ t, x⟫| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall y 1)).exists_bound_of_continuousOn
    (f := fun p : ℝ × E => k ⟪Φ p.1, p.2⟫) (hk.comp ((hΦ.comp continuous_fst).inner continuous_snd)).continuousOn
  exact ⟨B, fun t ht x hx => by
    simpa using hB (t, x) ⟨ht, Metric.ball_subset_closedBall hx⟩⟩

lemma fderiv_G {h h' : ℝ → ℝ} (hd : ∀ u, HasDerivAt h (h' u) u) (hc' : Continuous h') {B : ℝ}
    (hB : ∀ u, |h' u| ≤ B) {Φ : ℝ → E} {A : ℝ → F} (hΦ : Continuous Φ) (hA : Continuous A) :
    fderiv ℝ (G h Φ A) = G h' Φ (up Φ A) :=
  funext fun y => (hasFDerivAt_G hd hc' hB hΦ hA y).fderiv

/-- **The bound**: `‖G h Φ A y‖ ≤ B ∫₀¹ ‖A‖` when `|h| ≤ B`. -/
theorem norm_G_le {h : ℝ → ℝ} (hh : Continuous h) {B : ℝ} (hB : ∀ u, |h u| ≤ B) {Φ : ℝ → E} {A : ℝ → F}
    (hΦ : Continuous Φ) (hA : Continuous A) (y : E) :
    ‖G h Φ A y‖ ≤ B * ∫ t in (0:ℝ)..1, ‖A t‖ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall fun t _ => ?_)
    ((continuous_const.mul hA.norm).intervalIntegrable _ _)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

/-- The second-derivative quadratic form: `⟪G h Φ (up Φ Φ) y v, w⟫ = ∫ h(⟪Φ,y⟫) ⟪Φ,v⟫⟪Φ,w⟫`. -/
theorem inner_G_up {h : ℝ → ℝ} (hh : Continuous h) {Φ : ℝ → E} (hΦ : Continuous Φ) (y v w : E) :
    ⟪G h Φ (up Φ Φ) y v, w⟫ = ∫ t in (0:ℝ)..1, h ⟪Φ t, y⟫ * (⟪Φ t, v⟫ * ⟪Φ t, w⟫) := by
  have hi : IntervalIntegrable (fun t => h ⟪Φ t, y⟫ • up Φ Φ t) volume 0 1 :=
    (integrand_cont hh hΦ (continuous_up hΦ hΦ) y).intervalIntegrable _ _
  rw [G, ContinuousLinearMap.intervalIntegral_apply hi]
  have hi2 : IntervalIntegrable (fun t => (h ⟪Φ t, y⟫ • up Φ Φ t) v) volume 0 1 :=
    ((integrand_cont hh hΦ (continuous_up hΦ hΦ) y).clm_apply continuous_const).intervalIntegrable _ _
  rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ), ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi2]
  refine integral_congr fun t _ => ?_
  rw [innerSL_apply_apply, real_inner_comm]
  simp only [ContinuousLinearMap.smul_apply, up_apply, inner_smul_left, real_inner_smul_left]
  simp [real_inner_comm]

/-- The gradient identity for the scalar functional: `D(∫ h(⟪Φ,·⟫)) = ⟪∫ h'(⟪Φ,·⟫)Φ, ·⟫` (no bound on `h'`
needed: `E` is proper). -/
theorem hasFDerivAt_G_scalar [ProperSpace E] {h h' : ℝ → ℝ} (hd : ∀ u, HasDerivAt h (h' u) u)
    (hc' : Continuous h') {Φ : ℝ → E} (hΦ : Continuous Φ) (y : E) :
    HasFDerivAt (G h Φ (fun _ => (1:ℝ))) (innerSL ℝ (G h' Φ Φ y)) y := by
  obtain ⟨B, hB⟩ := exists_bound hc' hΦ y
  have := hasFDerivAt_G_loc hd hc' hΦ (continuous_const (y := (1:ℝ))) y hB
  convert this using 1
  have hi : IntervalIntegrable (fun t => h' ⟪Φ t, y⟫ • Φ t) volume 0 1 :=
    (integrand_cont hc' hΦ hΦ y).intervalIntegrable _ _
  rw [G, G, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
  refine integral_congr fun t _ => ?_
  ext v; simp [up, real_inner_comm]
  exact Or.inl (by rw [innerSL_apply_apply, real_inner_comm])

end FrozenCGMT.BENRow
