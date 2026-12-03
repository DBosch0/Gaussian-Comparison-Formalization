/-
**Explicit density and support of the Marchenko–Pastur law (`prop:mp`) for all `α > 0`.**

* `lamMinus α = (√α − 1)²`, `lamPlus α = (√α + 1)²`.
* `mpDensity α t`: `√((λ_+ − t)(t − λ_-)) / (2π t)` on `(λ_-, λ_+)`, `0` elsewhere.
* `mpMeasure α`: `(1 − α)₊ δ₀ + (mpDensity α) · Leb` on `ℝ≥0`.
* `mpMeasure_isProbability`: `mpMeasure α` is a probability measure for every `α > 0`.
* `mpMeasure_support_ge_one` / `mpMeasure_support`: supported on `[λ_-, λ_+]` for `α ≥ 1`, and on
  `{0} ∪ [λ_-, λ_+]` for `0 < α < 1`.
* `isMP_mpMeasure`: `IsMP α (mpMeasure α)` for every `α > 0` (via the trigonometric integral
  `∫₀^π sin²θ / (A + B cos θ) dθ = (π/B²)(A − √(A² − B²))`).
* `eq_mpMeasure_of_isMP`: every measure satisfying `IsMP α` equals `mpMeasure α`.
-/
import FrozenCGMT.Ridge.MP

open MeasureTheory Filter Topology Set Real intervalIntegral
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.Ridge

/-! ### The trigonometric integral `∫₀^π sin²θ / (A + B cos θ) dθ` -/

lemma add_mul_cos_pos {A B : ℝ} (hAB : |B| < A) (θ : ℝ) : 0 < A + B * Real.cos θ := by
  have h1 : |B * Real.cos θ| ≤ |B| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg B) (Real.abs_cos_le_one θ)
  have h2 := neg_abs_le (B * Real.cos θ)
  linarith

private lemma tendsto_tan_pi_div_two_left :
    Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
  have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    have h := Real.continuous_sin.continuousAt (x := Real.pi / 2)
    rw [ContinuousAt, Real.sin_pi_div_two] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
    have h := Real.continuous_cos.continuousAt (x := Real.pi / 2)
    rw [ContinuousAt, Real.cos_pi_div_two] at h
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h.mono_left nhdsWithin_le_nhds) ?_
    have hmem : Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) :=
      Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
    filter_upwards [hmem] with u hu
    exact Real.cos_pos_of_mem_Ioo hu
  have hinv : Tendsto (fun u => (Real.cos u)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hcos
  have hmul : Tendsto (fun u => Real.sin u * (Real.cos u)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one hsin hinv
  have heq : Real.tan = fun u => Real.sin u * (Real.cos u)⁻¹ :=
    funext fun u => by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  rw [heq]; exact hmul

/-- For `|B| < A`, `∫₀^π (A + B cos θ)⁻¹ dθ = π / √(A² − B²)`. -/
lemma integral_inv_add_mul_cos {A B : ℝ} (hAB : |B| < A) :
    ∫ θ in (0:ℝ)..Real.pi, (A + B * Real.cos θ)⁻¹ = Real.pi / Real.sqrt (A ^ 2 - B ^ 2) := by
  have hApos : 0 < A := (abs_nonneg B).trans_lt hAB
  have hApB : 0 < A + B := by linarith [neg_le_abs B]
  have hAmB : 0 < A - B := by linarith [le_abs_self B]
  have hsq : 0 < A ^ 2 - B ^ 2 := by nlinarith
  set c := Real.sqrt (A ^ 2 - B ^ 2)
  have hc : 0 < c := Real.sqrt_pos.2 hsq
  set r := Real.sqrt ((A - B) / (A + B))
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hAmB hApB)
  have hr2 : r ^ 2 = (A - B) / (A + B) := Real.sq_sqrt (div_nonneg hAmB.le hApB.le)
  have hrc : r * (A + B) = c := by
    have h1 : (r * (A + B)) ^ 2 = c ^ 2 := by
      rw [mul_pow, hr2, Real.sq_sqrt hsq.le]; field_simp; ring
    exact (sq_eq_sq₀ (by positivity) hc.le).1 h1
  set F : ℝ → ℝ := fun θ => (2 / c) * Real.arctan (r * Real.tan (θ / 2))
  have hderiv : ∀ θ ∈ Ioo (0:ℝ) Real.pi, HasDerivAt F (A + B * Real.cos θ)⁻¹ θ := fun θ hθ => by
    have hcos : Real.cos (θ / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
    have h1 : HasDerivAt (fun t => t / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t => Real.tan (t / 2)) (1 / (2 * Real.cos (θ / 2) ^ 2)) θ := by
      have hcomp := (Real.hasDerivAt_tan hcos).comp θ h1
      have hd : 1 / Real.cos (θ / 2) ^ 2 * (1 / 2) = 1 / (2 * Real.cos (θ / 2) ^ 2) := by ring
      rw [hd] at hcomp; exact hcomp
    have h3 : HasDerivAt (fun t => r * Real.tan (t / 2)) (r / (2 * Real.cos (θ / 2) ^ 2)) θ := by
      have hmul := h2.const_mul r
      have hd : r * (1 / (2 * Real.cos (θ / 2) ^ 2)) = r / (2 * Real.cos (θ / 2) ^ 2) := by ring
      rw [hd] at hmul; exact hmul
    have h4 : HasDerivAt F
        ((2 / c) * (1 / (1 + (r * Real.tan (θ / 2)) ^ 2) * (r / (2 * Real.cos (θ / 2) ^ 2)))) θ :=
      ((Real.hasDerivAt_arctan _).comp θ h3).const_mul (2 / c)
    have hval : (2 / c) * (1 / (1 + (r * Real.tan (θ / 2)) ^ 2) * (r / (2 * Real.cos (θ / 2) ^ 2))) =
        (A + B * Real.cos θ)⁻¹ := by
      have hcs2 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := by
        rw [add_comm]; exact Real.sin_sq_add_cos_sq (θ / 2)
      have hcos_dbl : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at this
        exact this
      have hden : (A + B) * Real.cos (θ / 2) ^ 2 + (A - B) * Real.sin (θ / 2) ^ 2 = A + B * Real.cos θ := by
        rw [hcos_dbl]; nlinarith
      have hpos_den : 0 < A + B * Real.cos θ := add_mul_cos_pos hAB θ
      rw [Real.tan_eq_sin_div_cos, mul_pow, hr2, div_pow]
      have hsimp : 1 + (A - B) / (A + B) * (Real.sin (θ / 2) ^ 2 / Real.cos (θ / 2) ^ 2) =
          (A + B * Real.cos θ) / ((A + B) * Real.cos (θ / 2) ^ 2) := by
        rw [← hden]; field_simp [hApB.ne', hcos]
      rw [hsimp]
      field_simp [hc.ne', hApB.ne', hcos, hpos_den.ne']
      rw [← hrc]; ring
    rw [hval] at h4; exact h4
  have hcont : ContinuousOn (fun θ => (A + B * Real.cos θ)⁻¹) (uIcc (0:ℝ) Real.pi) :=
    (Continuous.inv₀ (continuous_const.add (continuous_const.mul Real.continuous_cos))
      fun θ => (add_mul_cos_pos hAB θ).ne').continuousOn
  have hint : IntervalIntegrable (fun θ => (A + B * Real.cos θ)⁻¹) volume 0 Real.pi :=
    hcont.intervalIntegrable
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hc0 : Real.cos ((0:ℝ) / 2) ≠ 0 := by simp
    have h1 : Tendsto (fun θ : ℝ => θ / 2) (𝓝[>] 0) (𝓝 ((0:ℝ) / 2)) :=
      ((continuous_id.div_const 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun θ : ℝ => Real.tan (θ / 2)) (𝓝[>] 0) (𝓝 0) := by
      have ht := (Real.continuousAt_tan.2 hc0).tendsto.comp h1
      rwa [zero_div, Real.tan_zero] at ht
    have h3 : Tendsto (fun θ : ℝ => r * Real.tan (θ / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using h2.const_mul r
    have h4 : Tendsto (fun θ : ℝ => Real.arctan (r * Real.tan (θ / 2))) (𝓝[>] 0) (𝓝 0) := by
      have ha := (Real.continuous_arctan.continuousAt.tendsto).comp h3
      rwa [Real.arctan_zero] at ha
    simpa [F] using h4.const_mul (2 / c)
  have hlimPi : Tendsto F (𝓝[<] Real.pi) (𝓝 (Real.pi / c)) := by
    have hhalf : Tendsto (fun θ : ℝ => θ / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact div_lt_div_of_pos_right hθ (by norm_num : (0 : ℝ) < 2)
    have htan : Tendsto (fun θ : ℝ => Real.tan (θ / 2)) (𝓝[<] Real.pi) atTop :=
      tendsto_tan_pi_div_two_left.comp hhalf
    have hrtan : Tendsto (fun θ : ℝ => r * Real.tan (θ / 2)) (𝓝[<] Real.pi) atTop :=
      Filter.Tendsto.const_mul_atTop hr htan
    have harc : Tendsto (fun θ : ℝ => Real.arctan (r * Real.tan (θ / 2))) (𝓝[<] Real.pi) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hrtan
    have hF := harc.const_mul (2 / c)
    rw [show (2 / c) * (Real.pi / 2) = Real.pi / c by ring] at hF
    exact hF
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos hderiv hint hlim0 hlimPi
  rw [sub_zero] at heq; exact heq

/-- For `|B| ≤ A` and `B ≠ 0`, `∫₀^π sin²θ / (A + B cos θ) dθ = (π/B²)(A − √(A² − B²))`. -/
lemma integral_sin_sq_div_add_mul_cos {A B : ℝ} (hAB : |B| ≤ A) (hB : B ≠ 0) :
    ∫ θ in (0:ℝ)..Real.pi, Real.sin θ ^ 2 / (A + B * Real.cos θ) =
      Real.pi / B ^ 2 * (A - Real.sqrt (A ^ 2 - B ^ 2)) := by
  have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hB
  rcases hAB.eq_or_lt with hEq | hLt
  · -- Edge case `A = |B|` (corresponds to `α = 1`, `x = 0`)
    have hsq0 : A ^ 2 - B ^ 2 = 0 := by rw [← hEq, sq_abs]; ring
    rw [hsq0, Real.sqrt_zero, sub_zero]
    rcases lt_or_gt_of_ne hB with hBn | hBp
    · have hA : A = -B := by rw [← hEq, abs_of_neg hBn]
      have hae : ∀ θ ∈ Ioo (0:ℝ) Real.pi,
          Real.sin θ ^ 2 / (A + B * Real.cos θ) = -(1 + Real.cos θ) / B := fun θ hθ => by
        have h1m : 1 - Real.cos θ ≠ 0 := by
          have : Real.cos θ < 1 := by
            simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
          linarith
        have hden : A + B * Real.cos θ = (-B) * (1 - Real.cos θ) := by rw [hA]; ring
        have hnum : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
          have := Real.sin_sq_add_cos_sq θ; linarith
        rw [hden, hnum]; field_simp [hB, h1m]
      have hcongr : ∫ θ in (0:ℝ)..Real.pi, Real.sin θ ^ 2 / (A + B * Real.cos θ) =
          ∫ θ in (0:ℝ)..Real.pi, -(1 + Real.cos θ) / B := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo hae
      rw [hcongr]
      simp only [neg_div, intervalIntegral.integral_neg, intervalIntegral.integral_div]
      rw [intervalIntegral.integral_add intervalIntegrable_const (Real.continuous_cos.intervalIntegrable 0 Real.pi),
        intervalIntegral.integral_const, integral_cos, Real.sin_pi, Real.sin_zero, sub_self, add_zero,
        sub_zero, smul_eq_mul, mul_one, hA]
      field_simp [hB]
    · have hA : A = B := by rw [← hEq, abs_of_pos hBp]
      have hae : ∀ θ ∈ Ioo (0:ℝ) Real.pi,
          Real.sin θ ^ 2 / (A + B * Real.cos θ) = (1 - Real.cos θ) / B := fun θ hθ => by
        have h1p : 1 + Real.cos θ ≠ 0 := by
          have : -1 < Real.cos θ := by
            simpa using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ (right_mem_Icc.2 Real.pi_pos.le) hθ.2
          linarith
        have hden : A + B * Real.cos θ = B * (1 + Real.cos θ) := by rw [hA]; ring
        have hnum : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
          have := Real.sin_sq_add_cos_sq θ; linarith
        rw [hden, hnum]; field_simp [hB, h1p]
      have hcongr : ∫ θ in (0:ℝ)..Real.pi, Real.sin θ ^ 2 / (A + B * Real.cos θ) =
          ∫ θ in (0:ℝ)..Real.pi, (1 - Real.cos θ) / B := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo hae
      rw [hcongr, intervalIntegral.integral_div,
        intervalIntegral.integral_sub intervalIntegrable_const (Real.continuous_cos.intervalIntegrable 0 Real.pi),
        intervalIntegral.integral_const, integral_cos, Real.sin_pi, Real.sin_zero, sub_self, sub_zero,
        sub_zero, smul_eq_mul, mul_one, hA]
      field_simp [hB]
  · -- Strict case `|B| < A`
    have hsq : 0 < A ^ 2 - B ^ 2 := by nlinarith [sq_abs B, abs_nonneg B]
    have hpt : ∀ θ : ℝ, Real.sin θ ^ 2 / (A + B * Real.cos θ) =
        (A - B * Real.cos θ) / B ^ 2 - ((A ^ 2 - B ^ 2) / B ^ 2) * (A + B * Real.cos θ)⁻¹ := fun θ => by
      have hpos := (add_mul_cos_pos hLt θ).ne'
      have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      have h1 : (A - B * Real.cos θ) / B ^ 2 - ((A ^ 2 - B ^ 2) / B ^ 2) * (A + B * Real.cos θ)⁻¹ =
          ((A - B * Real.cos θ) * (A + B * Real.cos θ) - (A ^ 2 - B ^ 2)) / (B ^ 2 * (A + B * Real.cos θ)) := by
        rw [← div_eq_mul_inv, div_div, div_sub_div _ _ hB2.ne' (mul_ne_zero hB2.ne' hpos)]
        field_simp [hB, hpos]
      rw [h1, hs]
      have hnum : (A - B * Real.cos θ) * (A + B * Real.cos θ) - (A ^ 2 - B ^ 2) =
          B ^ 2 * (1 - Real.cos θ ^ 2) := by ring
      rw [hnum, mul_div_mul_left _ _ hB2.ne']
    simp_rw [hpt]
    have hi1 : IntervalIntegrable (fun θ => (A - B * Real.cos θ) / B ^ 2) volume 0 Real.pi :=
      (((continuous_const.sub (continuous_const.mul Real.continuous_cos)).div_const _)).intervalIntegrable 0 Real.pi
    have hi2 : IntervalIntegrable (fun θ => ((A ^ 2 - B ^ 2) / B ^ 2) * (A + B * Real.cos θ)⁻¹) volume 0 Real.pi :=
      ((Continuous.inv₀ (continuous_const.add (continuous_const.mul Real.continuous_cos))
        fun θ => (add_mul_cos_pos hLt θ).ne').const_mul _).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_div,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((Real.continuous_cos.const_mul B).intervalIntegrable 0 Real.pi),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_cos, Real.sin_pi, Real.sin_zero, sub_self, mul_zero, sub_zero, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_inv_add_mul_cos hLt]
    have hc : 0 < Real.sqrt (A ^ 2 - B ^ 2) := Real.sqrt_pos.2 hsq
    have hcsq : Real.sqrt (A ^ 2 - B ^ 2) ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hsq.le
    field_simp [hB, hc.ne']
    nlinarith [hcsq]

/-! ### The explicit Marchenko–Pastur density and measure -/

/-- Lower edge `λ_- = (√α − 1)²` of the Marchenko–Pastur bulk. -/
noncomputable def lamMinus (α : ℝ) : ℝ := (Real.sqrt α - 1) ^ 2

/-- Upper edge `λ_+ = (√α + 1)²` of the Marchenko–Pastur bulk. -/
noncomputable def lamPlus (α : ℝ) : ℝ := (Real.sqrt α + 1) ^ 2

lemma lamMinus_nonneg (α : ℝ) : 0 ≤ lamMinus α := sq_nonneg _

lemma lamMinus_lt_lamPlus {α : ℝ} (hα : 0 < α) : lamMinus α < lamPlus α := by
  unfold lamMinus lamPlus
  have : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  nlinarith

/-- The Marchenko–Pastur bulk density `√((λ_+ − t)(t − λ_-)) / (2π t)` on `(λ_-, λ_+)`, `0` elsewhere. -/
noncomputable def mpDensity (α : ℝ) (t : ℝ) : ℝ :=
  if t ∈ Ioo (lamMinus α) (lamPlus α) then
    Real.sqrt ((lamPlus α - t) * (t - lamMinus α)) / (2 * Real.pi * t)
  else 0

lemma mpDensity_nonneg (α t : ℝ) : 0 ≤ mpDensity α t := by
  unfold mpDensity
  split_ifs with h
  · have ht : 0 < t := lt_of_le_of_lt (lamMinus_nonneg α) h.1
    positivity
  · exact le_rfl

lemma measurable_mpDensity (α : ℝ) : Measurable (mpDensity α) := by
  unfold mpDensity
  exact Measurable.ite measurableSet_Ioo
    (((Real.continuous_sqrt.comp ((continuous_const.sub continuous_id).mul
      (continuous_id.sub continuous_const))).measurable).div
      ((measurable_const.mul measurable_id)))
    measurable_const

/-- The bulk component of the Marchenko–Pastur measure on `ℝ`. -/
noncomputable def mpBulkReal (α : ℝ) : Measure ℝ :=
  volume.withDensity fun t => ENNReal.ofReal (mpDensity α t)

/-- The explicit Marchenko–Pastur measure on `ℝ≥0`: `(1 − α)₊ δ₀ + mpDensity(α) · Leb`. -/
noncomputable def mpMeasure (α : ℝ) : Measure ℝ≥0 :=
  ENNReal.ofReal (max 0 (1 - α)) • Measure.dirac 0 + (mpBulkReal α).map Real.toNNReal

/-- Change of variables `t = φ(θ) = (α + 1) − 2√α cos θ` for integrals against `mpDensity α`. -/
lemma integral_mpDensity_mul {α : ℝ} (hα : 0 < α) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (lamMinus α) (lamPlus α))) :
    Integrable (fun t => mpDensity α t * h t) volume ∧
      ∫ t, mpDensity α t * h t =
        (2 * α / Real.pi) *
          ∫ θ in (0:ℝ)..Real.pi,
            (Real.sin θ ^ 2 / ((α + 1) + (-2 * Real.sqrt α) * Real.cos θ)) *
              h ((α + 1) + (-2 * Real.sqrt α) * Real.cos θ) := by
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  set φ : ℝ → ℝ := fun θ => (α + 1) + (-2 * Real.sqrt α) * Real.cos θ
  have hφ_cont : Continuous φ := continuous_const.add (continuous_const.mul Real.continuous_cos)
  have hφ_deriv : ∀ θ ∈ Ioo (0:ℝ) Real.pi, HasDerivWithinAt φ (2 * Real.sqrt α * Real.sin θ) (Ioo 0 Real.pi) θ :=
    fun θ _ => by
      have h1 := ((Real.hasDerivAt_cos θ).const_mul (-2 * Real.sqrt α)).const_add (α + 1)
      have hd : -2 * Real.sqrt α * -Real.sin θ = 2 * Real.sqrt α * Real.sin θ := by ring
      rw [hd] at h1
      exact h1.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo 0 Real.pi) := fun x hx y hy hxy => by
    have hcos : Real.cos x = Real.cos y := by
      simp only [φ] at hxy; nlinarith [hsα]
    exact Real.injOn_cos ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hcos
  have hφ_img : φ '' Ioo (0:ℝ) Real.pi = Ioo (lamMinus α) (lamPlus α) := by
    ext t; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 : Real.cos θ < 1 := by
        simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
      have h2 : -1 < Real.cos θ := by
        simpa using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ (right_mem_Icc.2 Real.pi_pos.le) hθ.2
      exact ⟨by simp only [φ, lamMinus]; nlinarith [hsqα, hsα],
             by simp only [φ, lamPlus]; nlinarith [hsqα, hsα]⟩
    · intro ht
      set c := ((α + 1) - t) / (2 * Real.sqrt α)
      have hc1 : -1 < c := by
        have ht2 : t < α + 1 + 2 * Real.sqrt α := by
          have : t < (Real.sqrt α + 1) ^ 2 := ht.2
          nlinarith [hsqα]
        simp only [c]; rw [lt_div_iff₀ (by positivity)]; linarith
      have hc2 : c < 1 := by
        have ht1 : α + 1 - 2 * Real.sqrt α < t := by
          have : (Real.sqrt α - 1) ^ 2 < t := ht.1
          nlinarith [hsqα]
        simp only [c]; rw [div_lt_iff₀ (by positivity)]; linarith
      refine ⟨Real.arccos c, ⟨Real.arccos_pos.2 hc2, Real.arccos_lt_pi.2 hc1⟩, ?_⟩
      simp only [φ, Real.cos_arccos hc1.le hc2.le, c]
      field_simp [hsα.ne']; ring
  have hsin_nn : ∀ θ ∈ Ioo (0:ℝ) Real.pi, 0 ≤ 2 * Real.sqrt α * Real.sin θ := fun θ hθ =>
    mul_nonneg (by positivity) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have hsub : ∀ θ ∈ Ioo (0:ℝ) Real.pi,
      |2 * Real.sqrt α * Real.sin θ| • (mpDensity α (φ θ) * h (φ θ)) =
        (2 * α / Real.pi) * ((Real.sin θ ^ 2 / φ θ) * h (φ θ)) := fun θ hθ => by
    have hmem : φ θ ∈ Ioo (lamMinus α) (lamPlus α) := hφ_img ▸ Set.mem_image_of_mem φ hθ
    have hrad : (lamPlus α - φ θ) * (φ θ - lamMinus α) = (2 * Real.sqrt α * Real.sin θ) ^ 2 := by
      simp only [φ, lamPlus, lamMinus]
      have h1 : (Real.sqrt α + 1) ^ 2 - (α + 1 + -2 * Real.sqrt α * Real.cos θ) =
          2 * Real.sqrt α * (1 + Real.cos θ) := by nlinarith [hsqα]
      have h2 : (α + 1 + -2 * Real.sqrt α * Real.cos θ) - (Real.sqrt α - 1) ^ 2 =
          2 * Real.sqrt α * (1 - Real.cos θ) := by nlinarith [hsqα]
      rw [h1, h2]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (Real.sqrt α), hsc]
    rw [abs_of_nonneg (hsin_nn θ hθ), smul_eq_mul, mpDensity, if_pos hmem, hrad,
      Real.sqrt_sq (hsin_nn θ hθ)]
    field_simp [Real.pi_pos.ne']
    rw [hsqα]; ring
  have hφ_Icc : ∀ θ ∈ Icc (0:ℝ) Real.pi, φ θ ∈ Icc (lamMinus α) (lamPlus α) := fun θ _ => by
    have h1 := Real.neg_one_le_cos θ
    have h2 := Real.cos_le_one θ
    exact ⟨by simp only [φ, lamMinus]; nlinarith [hsqα, hsα],
           by simp only [φ, lamPlus]; nlinarith [hsqα, hsα]⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hh).isBounded.subset_closedBall (0 : ℝ)
  have hMb : ∀ t ∈ Icc (lamMinus α) (lamPlus α), |h t| ≤ M := fun t ht => by
    have := hM (Set.mem_image_of_mem h ht)
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hMb (lamMinus α) (left_mem_Icc.2 (lamMinus_lt_lamPlus hα).le))
  have hbound : ∀ θ ∈ Ioo (0:ℝ) Real.pi,
      ‖(Real.sin θ ^ 2 / φ θ) * h (φ θ)‖ ≤ (2 / Real.sqrt α) * M := fun θ hθ => by
    have hmem := hφ_Icc θ ⟨hθ.1.le, hθ.2.le⟩
    have hφpos : 0 < φ θ := lt_of_le_of_lt (lamMinus_nonneg α) (hφ_img ▸ Set.mem_image_of_mem φ hθ).1
    have hsin_le : Real.sin θ ^ 2 / φ θ ≤ 2 / Real.sqrt α := by
      rw [div_le_div_iff₀ hφpos hsα]
      have hsin_eq : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
        linarith [Real.sin_sq_add_cos_sq θ]
      have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      have h2 : 1 + Real.cos θ ≤ 2 := by linarith [Real.cos_le_one θ]
      have h4 : φ θ = (Real.sqrt α - 1) ^ 2 + 2 * Real.sqrt α * (1 - Real.cos θ) := by
        simp only [φ]; nlinarith [hsqα]
      rw [h4, hsin_eq]
      have hprod : (1 - Real.cos θ) * (1 + Real.cos θ) ≤ 2 * (1 - Real.cos θ) := by nlinarith
      nlinarith [sq_nonneg (Real.sqrt α - 1), mul_le_mul_of_nonneg_right hprod hsα.le]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hφpos.le)]
    exact mul_le_mul hsin_le (hMb _ hmem) (abs_nonneg _) (by positivity)
  have hmeas_g : AEStronglyMeasurable (fun θ => (Real.sin θ ^ 2 / φ θ) * h (φ θ)) (volume.restrict (Ioo 0 Real.pi)) := by
    have hcφ : ContinuousOn (fun θ => h (φ θ)) (Ioo 0 Real.pi) :=
      hh.comp hφ_cont.continuousOn (fun θ hθ => hφ_Icc θ ⟨hθ.1.le, hθ.2.le⟩)
    have hc1 : ContinuousOn (fun θ => Real.sin θ ^ 2 / φ θ) (Ioo 0 Real.pi) :=
      ContinuousOn.div (Real.continuous_sin.pow 2).continuousOn hφ_cont.continuousOn fun θ hθ =>
        (lt_of_le_of_lt (lamMinus_nonneg α) (hφ_img ▸ Set.mem_image_of_mem φ hθ).1).ne'
    exact (hc1.mul hcφ).aestronglyMeasurable measurableSet_Ioo
  have hint_θ : IntegrableOn (fun θ => (Real.sin θ ^ 2 / φ θ) * h (φ θ)) (Ioo 0 Real.pi) volume := by
    refine Integrable.mono' (integrableOn_const (C := (2 / Real.sqrt α) * M) (by simp)) hmeas_g ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact hbound θ hθ
  have hset_eq : ∫ t, mpDensity α t * h t = ∫ t in Ioo (lamMinus α) (lamPlus α), mpDensity α t * h t := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1; ext t; by_cases ht : t ∈ Ioo (lamMinus α) (lamPlus α)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, mpDensity, if_neg ht, zero_mul]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj
    (fun t => mpDensity α t * h t)
  rw [hφ_img] at hchg
  have hint_full : Integrable (fun t => mpDensity α t * h t) volume := by
    rw [show (fun t => mpDensity α t * h t) = (Ioo (lamMinus α) (lamPlus α)).indicator (fun t => mpDensity α t * h t) by
      ext t; by_cases ht : t ∈ Ioo (lamMinus α) (lamPlus α)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, mpDensity, if_neg ht, zero_mul]]
    rw [integrable_indicator_iff measurableSet_Ioo]
    have hmeas_t : AEStronglyMeasurable (fun t => mpDensity α t * h t)
        (volume.restrict (Ioo (lamMinus α) (lamPlus α))) :=
      ((measurable_mpDensity α).aestronglyMeasurable.mul
        ((hh.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))
    refine ⟨hmeas_t, ?_⟩
    show ∫⁻ t in Ioo (lamMinus α) (lamPlus α), ‖mpDensity α t * h t‖ₑ < ⊤
    rw [← hφ_img, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hφ_deriv hφ_inj]
    have hcongr_e : ∫⁻ θ in Ioo (0:ℝ) Real.pi,
        ENNReal.ofReal |2 * Real.sqrt α * Real.sin θ| * ‖mpDensity α (φ θ) * h (φ θ)‖ₑ =
        ∫⁻ θ in Ioo (0:ℝ) Real.pi, ‖(2 * α / Real.pi) * ((Real.sin θ ^ 2 / φ θ) * h (φ θ))‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      rw [← hsub θ hθ, enorm_smul, Real.enorm_eq_ofReal (abs_nonneg _)]
    rw [hcongr_e]
    exact (hint_θ.const_mul (2 * α / Real.pi)).hasFiniteIntegral
  refine ⟨hint_full, ?_⟩
  rw [hset_eq, hchg]
  have hcongr : ∫ θ in Ioo (0:ℝ) Real.pi, |2 * Real.sqrt α * Real.sin θ| • (mpDensity α (φ θ) * h (φ θ)) =
      (2 * α / Real.pi) * ∫ θ in Ioo (0:ℝ) Real.pi, (Real.sin θ ^ 2 / φ θ) * h (φ θ) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ => hsub θ hθ
  rw [hcongr, intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Total mass of the Marchenko–Pastur bulk density is `min 1 α`. -/
lemma integral_mpDensity {α : ℝ} (hα : 0 < α) :
    Integrable (mpDensity α) volume ∧ ∫ t, mpDensity α t = min 1 α := by
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  obtain ⟨hi, heq⟩ := integral_mpDensity_mul hα (h := fun _ => (1:ℝ)) continuousOn_const
  simp only [mul_one] at hi heq
  refine ⟨hi, ?_⟩
  rw [heq]
  have hAB : |-2 * Real.sqrt α| ≤ α + 1 := by
    rw [abs_of_neg (by linarith : -2 * Real.sqrt α < 0)]
    nlinarith [sq_nonneg (Real.sqrt α - 1), hsqα]
  have hB : (-2 * Real.sqrt α) ≠ 0 := by linarith
  rw [integral_sin_sq_div_add_mul_cos hAB hB]
  have hsq : (α + 1) ^ 2 - (-2 * Real.sqrt α) ^ 2 = (α - 1) ^ 2 := by nlinarith [hsqα]
  rw [hsq, Real.sqrt_sq_eq_abs]
  have hB2 : (-2 * Real.sqrt α) ^ 2 = 4 * α := by nlinarith [hsqα]
  rw [hB2]
  have hmin : (α + 1 - |α - 1|) / 2 = min 1 α := by
    rcases le_or_gt 1 α with h1 | h1
    · rw [abs_of_nonneg (by linarith), min_eq_left h1]; ring
    · rw [abs_of_neg (by linarith), min_eq_right h1.le]; ring
  rw [← hmin]; field_simp [Real.pi_pos.ne', hα.ne']; ring

/-- **`mpMeasure α` is a probability measure for every `α > 0`.** -/
theorem mpMeasure_isProbability {α : ℝ} (hα : 0 < α) : IsProbabilityMeasure (mpMeasure α) := by
  constructor
  obtain ⟨hi, hint⟩ := integral_mpDensity hα
  simp only [mpMeasure, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
    Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, preimage_univ,
    mpBulkReal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (mpDensity_nonneg α)), hint,
    ← ENNReal.ofReal_add (le_max_left _ _) (le_min zero_le_one hα.le)]
  have hsum : max 0 (1 - α) + min 1 α = 1 := by
    rcases le_or_gt 1 α with h1 | h1
    · rw [max_eq_left (by linarith), min_eq_left h1]; ring
    · rw [max_eq_right (by linarith), min_eq_right h1.le]; ring
  rw [hsum, ENNReal.ofReal_one]

/-- **Support of `mpMeasure α` for `α ≥ 1`**: supported on `[(√α − 1)², (√α + 1)²]`. -/
theorem mpMeasure_support_ge_one {α : ℝ} (hα : 1 ≤ α) :
    mpMeasure α {l : ℝ≥0 | (l : ℝ) ∉ Icc (lamMinus α) (lamPlus α)} = 0 := by
  have hm : MeasurableSet {l : ℝ≥0 | (l : ℝ) ∉ Icc (lamMinus α) (lamPlus α)} :=
    (measurableSet_Icc.preimage NNReal.continuous_coe.measurable).compl
  have hmax : max 0 (1 - α) = 0 := max_eq_left (by linarith)
  simp only [mpMeasure, hmax, ENNReal.ofReal_zero, zero_smul, zero_add,
    Measure.map_apply measurable_real_toNNReal hm, mpBulkReal,
    withDensity_apply _ (hm.preimage measurable_real_toNNReal)]
  refine (lintegral_eq_zero_iff (measurable_mpDensity α).ennreal_ofReal).2 ?_
  filter_upwards [ae_restrict_mem (hm.preimage measurable_real_toNNReal)] with t ht
  simp only [mem_preimage, mem_setOf_eq] at ht
  have hnot : t ∉ Ioo (lamMinus α) (lamPlus α) := fun h => by
    have hnn : 0 ≤ t := (lamMinus_nonneg α).trans h.1.le
    have hcoe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t hnn
    rw [hcoe] at ht
    exact ht ⟨h.1.le, h.2.le⟩
  simp [mpDensity, hnot]

/-- **Support of `mpMeasure α` for all `α > 0`**: supported on `{0} ∪ [(√α − 1)², (√α + 1)²]`. -/
theorem mpMeasure_support {α : ℝ} (hα : 0 < α) :
    mpMeasure α {l : ℝ≥0 | l ≠ 0 ∧ (l : ℝ) ∉ Icc (lamMinus α) (lamPlus α)} = 0 := by
  have hm : MeasurableSet {l : ℝ≥0 | l ≠ 0 ∧ (l : ℝ) ∉ Icc (lamMinus α) (lamPlus α)} :=
    (measurableSet_singleton (0 : ℝ≥0)).compl.inter
      (measurableSet_Icc.preimage NNReal.continuous_coe.measurable).compl
  have hnot0 : (0 : ℝ≥0) ∉ {l : ℝ≥0 | l ≠ 0 ∧ (l : ℝ) ∉ Icc (lamMinus α) (lamPlus α)} := by simp
  simp only [mpMeasure, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ hm, Set.indicator_of_notMem hnot0,
    smul_zero, zero_add, Measure.map_apply measurable_real_toNNReal hm, mpBulkReal,
    withDensity_apply _ (hm.preimage measurable_real_toNNReal)]
  refine (lintegral_eq_zero_iff (measurable_mpDensity α).ennreal_ofReal).2 ?_
  filter_upwards [ae_restrict_mem (hm.preimage measurable_real_toNNReal)] with t ht
  simp only [mem_preimage, mem_setOf_eq] at ht
  have hnot : t ∉ Ioo (lamMinus α) (lamPlus α) := fun h => by
    have hnn : 0 ≤ t := (lamMinus_nonneg α).trans h.1.le
    have hcoe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t hnn
    rw [hcoe] at ht
    exact ht.2 ⟨h.1.le, h.2.le⟩
  simp [mpDensity, hnot]

/-- **`prop:mp` (density & support)**: `mpMeasure α` solves the Marchenko–Pastur Stieltjes equation
for every `α > 0`. -/
theorem isMP_mpMeasure {α : ℝ} (hα : 0 < α) : IsMP α (mpMeasure α) := by
  intro x hx
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hres_int_dirac : Integrable (Stieltjes.res x) (ENNReal.ofReal (max 0 (1 - α)) • Measure.dirac 0) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hbulk_fin : IsFiniteMeasure ((mpBulkReal α).map Real.toNNReal) := by
    constructor
    rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, preimage_univ,
      mpBulkReal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    obtain ⟨hi, -⟩ := integral_mpDensity hα
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (mpDensity_nonneg α))]
    exact ENNReal.ofReal_lt_top
  have hres_int_bulk : Integrable (Stieltjes.res x) ((mpBulkReal α).map Real.toNNReal) :=
    Integrable.of_bound (Stieltjes.continuous_res hx).aestronglyMeasurable x⁻¹
      (Filter.Eventually.of_forall fun l => by
        rw [Real.norm_eq_abs, abs_of_pos (Stieltjes.res_pos hx l)]; exact Stieltjes.res_le hx l)
  have hS_split : Stieltjes.S (mpMeasure α) x =
      max 0 (1 - α) * x⁻¹ + ∫ t, mpDensity α t * (t + x)⁻¹ := by
    unfold Stieltjes.S mpMeasure
    rw [integral_add_measure hres_int_dirac hres_int_bulk, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, ENNReal.toReal_ofReal (le_max_left _ _), smul_eq_mul,
      integral_map measurable_real_toNNReal.aemeasurable (Stieltjes.continuous_res hx).aestronglyMeasurable]
    congr 1
    · simp [Stieltjes.res]
    · unfold mpBulkReal
      rw [integral_withDensity_eq_integral_toReal_smul (measurable_mpDensity α).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only
      rw [ENNReal.toReal_ofReal (mpDensity_nonneg α t), smul_eq_mul]
      by_cases ht : t ∈ Ioo (lamMinus α) (lamPlus α)
      · have hnn : 0 ≤ t := (lamMinus_nonneg α).trans ht.1.le
        simp [Stieltjes.res, Real.coe_toNNReal t hnn]
      · simp [mpDensity, ht]
  have hcont_inv : ContinuousOn (fun t : ℝ => (t + x)⁻¹) (Icc (lamMinus α) (lamPlus α)) :=
    ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun t ht =>
      (add_pos_of_nonneg_of_pos ((lamMinus_nonneg α).trans ht.1) hx).ne'
  obtain ⟨-, hbulk_eq⟩ := integral_mpDensity_mul hα hcont_inv
  have hAB : |-2 * Real.sqrt α| ≤ α + 1 := by
    rw [abs_of_neg (by linarith : -2 * Real.sqrt α < 0)]
    nlinarith [sq_nonneg (Real.sqrt α - 1), hsqα]
  have hABx : |-2 * Real.sqrt α| < α + 1 + x := by
    rw [abs_of_neg (by linarith : -2 * Real.sqrt α < 0)]
    nlinarith [sq_nonneg (Real.sqrt α - 1), hsqα]
  have hB : (-2 * Real.sqrt α) ≠ 0 := by linarith
  have hpf : ∀ θ ∈ Ioo (0:ℝ) Real.pi,
      (Real.sin θ ^ 2 / ((α + 1) + (-2 * Real.sqrt α) * Real.cos θ)) *
          (((α + 1) + (-2 * Real.sqrt α) * Real.cos θ) + x)⁻¹ =
        x⁻¹ * (Real.sin θ ^ 2 / ((α + 1) + (-2 * Real.sqrt α) * Real.cos θ) -
          Real.sin θ ^ 2 / ((α + 1 + x) + (-2 * Real.sqrt α) * Real.cos θ)) := fun θ hθ => by
    have hcos_lt : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    have hp0 : (α + 1) + (-2 * Real.sqrt α) * Real.cos θ ≠ 0 := by
      have : 0 < (α + 1) + (-2 * Real.sqrt α) * Real.cos θ := by
        nlinarith [sq_nonneg (Real.sqrt α - 1), hsqα, hsα]
      exact this.ne'
    have hpx : (α + 1 + x) + (-2 * Real.sqrt α) * Real.cos θ ≠ 0 := (add_mul_cos_pos hABx θ).ne'
    have hadd : ((α + 1) + (-2 * Real.sqrt α) * Real.cos θ) + x =
        (α + 1 + x) + (-2 * Real.sqrt α) * Real.cos θ := by ring
    set u := (α + 1) + (-2 * Real.sqrt α) * Real.cos θ
    rw [← hadd]
    have hux : u + x ≠ 0 := by rw [hadd]; exact hpx
    have heq : x⁻¹ * (Real.sin θ ^ 2 / u - Real.sin θ ^ 2 / (u + x)) =
        Real.sin θ ^ 2 / u * (u + x)⁻¹ := by
      rw [div_sub_div _ _ hp0 hux]
      field_simp [hx.ne', hp0, hux]; ring
    exact heq.symm
  have hi_a : IntervalIntegrable (fun θ => Real.sin θ ^ 2 / ((α + 1) + (-2 * Real.sqrt α) * Real.cos θ))
      volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    have hcont : ContinuousOn (fun θ => Real.sin θ ^ 2 / ((α + 1) + (-2 * Real.sqrt α) * Real.cos θ))
        (Ioo 0 Real.pi) :=
      ContinuousOn.div (Real.continuous_sin.pow 2).continuousOn
        (continuous_const.add (continuous_const.mul Real.continuous_cos)).continuousOn fun θ hθ => by
        have : Real.cos θ < 1 := by
          simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
        have : 0 < (α + 1) + (-2 * Real.sqrt α) * Real.cos θ := by
          nlinarith [sq_nonneg (Real.sqrt α - 1), hsqα, hsα]
        exact this.ne'
    refine Integrable.mono' (integrableOn_const (C := 2 / Real.sqrt α) (by simp))
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have h1 : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    have hpos : 0 < (α + 1) + (-2 * Real.sqrt α) * Real.cos θ := by
      nlinarith [sq_nonneg (Real.sqrt α - 1), hsqα, hsα]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le),
      div_le_div_iff₀ hpos hsα]
    have hsc := Real.sin_sq_add_cos_sq θ
    have h1m : 0 ≤ 1 - Real.cos θ := by linarith
    have h2 : (α + 1) + (-2 * Real.sqrt α) * Real.cos θ =
        (Real.sqrt α - 1) ^ 2 + 2 * Real.sqrt α * (1 - Real.cos θ) := by nlinarith [hsqα]
    rw [h2]
    nlinarith [sq_nonneg (Real.sqrt α - 1), hsc, mul_nonneg hsα.le h1m, Real.cos_le_one θ]
  have hi_b : IntervalIntegrable (fun θ => Real.sin θ ^ 2 / ((α + 1 + x) + (-2 * Real.sqrt α) * Real.cos θ))
      volume 0 Real.pi :=
    (Continuous.div (Real.continuous_sin.pow 2)
      (continuous_const.add (continuous_const.mul Real.continuous_cos))
      fun θ => (add_mul_cos_pos hABx θ).ne').intervalIntegrable 0 Real.pi
  have hcongr_pf : ∫ θ in (0:ℝ)..Real.pi,
      (Real.sin θ ^ 2 / ((α + 1) + (-2 * Real.sqrt α) * Real.cos θ)) *
        (((α + 1) + (-2 * Real.sqrt α) * Real.cos θ) + x)⁻¹ =
      ∫ θ in (0:ℝ)..Real.pi,
        x⁻¹ * (Real.sin θ ^ 2 / ((α + 1) + (-2 * Real.sqrt α) * Real.cos θ) -
          Real.sin θ ^ 2 / ((α + 1 + x) + (-2 * Real.sqrt α) * Real.cos θ)) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hpf
  have hint_diff : ∫ θ in (0:ℝ)..Real.pi,
      (Real.sin θ ^ 2 / ((α + 1) + (-2 * Real.sqrt α) * Real.cos θ)) *
        (((α + 1) + (-2 * Real.sqrt α) * Real.cos θ) + x)⁻¹ =
      x⁻¹ * (Real.pi / (4 * α) * ((α + 1) - |α - 1|) -
        Real.pi / (4 * α) * ((α + 1 + x) - Real.sqrt ((x + α - 1) ^ 2 + 4 * x))) := by
    rw [hcongr_pf, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi_a hi_b,
      integral_sin_sq_div_add_mul_cos hAB hB, integral_sin_sq_div_add_mul_cos hABx.le hB]
    have hB2 : (-2 * Real.sqrt α) ^ 2 = 4 * α := by nlinarith [hsqα]
    have hsq1 : (α + 1) ^ 2 - (-2 * Real.sqrt α) ^ 2 = (α - 1) ^ 2 := by nlinarith [hsqα]
    have hsq2 : (α + 1 + x) ^ 2 - (-2 * Real.sqrt α) ^ 2 = (x + α - 1) ^ 2 + 4 * x := by nlinarith [hsqα]
    rw [hsq1, hsq2, Real.sqrt_sq_eq_abs, hB2]
  have hS_val : Stieltjes.S (mpMeasure α) x =
      (-(x + α - 1) + Real.sqrt ((x + α - 1) ^ 2 + 4 * x)) / (2 * x) := by
    rw [hS_split, hbulk_eq, hint_diff]
    have hsum : max 0 (1 - α) + (α + 1 - |α - 1|) / 2 = 1 := by
      rcases le_or_gt 1 α with h1 | h1
      · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
      · rw [max_eq_right (by linarith), abs_of_neg (by linarith)]; ring
    have h2 : (2 * α / Real.pi) * (x⁻¹ * (Real.pi / (4 * α) * (α + 1 - |α - 1|) -
        Real.pi / (4 * α) * (α + 1 + x - Real.sqrt ((x + α - 1) ^ 2 + 4 * x)))) =
        x⁻¹ * ((α + 1 - |α - 1|) / 2 - (α + 1 + x - Real.sqrt ((x + α - 1) ^ 2 + 4 * x)) / 2) := by
      field_simp [Real.pi_pos.ne', hα.ne', hx.ne']; ring
    rw [h2]
    field_simp [hx.ne']
    linarith [hsum]
  set D := Real.sqrt ((x + α - 1) ^ 2 + 4 * x)
  have hDsq : D ^ 2 = (x + α - 1) ^ 2 + 4 * x := Real.sq_sqrt (by positivity)
  have hDgt : |x + α - 1| < D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  set m := (-(x + α - 1) + D) / (2 * x)
  have hm_pos : 0 < m := div_pos (by linarith [le_abs_self (x + α - 1)]) (by positivity)
  have h1m : 0 < 1 + m := by linarith
  have hquad : x * m ^ 2 + (x + α - 1) * m - 1 = 0 := by
    simp only [m]; field_simp [hx.ne']; nlinarith [hDsq]
  rw [hS_val]
  show m = (x + α / (1 + m))⁻¹
  have hden : 0 < x + α / (1 + m) := by positivity
  rw [eq_comm, inv_eq_iff_eq_inv]
  field_simp [hm_pos.ne', h1m.ne']
  nlinarith [hquad]

/-- **Uniqueness identification**: any probability measure solving `IsMP α` equals `mpMeasure α`. -/
theorem eq_mpMeasure_of_isMP {α : ℝ} (hα : 0 < α) {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (hμ : IsMP α μ) : μ = mpMeasure α := by
  haveI : IsProbabilityMeasure (mpMeasure α) := mpMeasure_isProbability hα
  exact hμ.unique hα (isMP_mpMeasure hα)

end FrozenCGMT.Ridge
