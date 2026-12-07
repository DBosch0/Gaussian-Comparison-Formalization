/-
**Poincaré inequality for non-Gaussian row inputs, tensorization via Efron–Stein, and `cor:obs-smooth`
for arbitrary row-input laws satisfying a Poincaré inequality.**

1. `HasPoincare μ C`: a probability measure `μ` on a normed space `E` satisfies the Poincaré inequality
   with constant `C ≥ 0` if `ENNReal.ofReal (variance f μ) ≤ ENNReal.ofReal C * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 ∂μ`
   for every `C¹` function `f : E → ℝ` in `L²(μ)`.
2. Concrete instances:
   * **`hasPoincare_dirac`**: `Measure.dirac x` satisfies `HasPoincare · 0`.
   * **`hasPoincare_of_isGaussian`**: any Gaussian measure satisfies `HasPoincare μ (π² / 4 * rowVar μ)`
     (from `gauss_lpoincare`).
   * **`hasPoincare_uniform`**: the uniform probability measure `unifIcc a b` on `[a, b]` (`a < b`)
     satisfies `HasPoincare (unifIcc a b) ((b - a) ^ 2 / 2)` and has all polynomial moments finite.
3. Tensorization via Efron–Stein (`Annealed/EfronStein`):
   * **`row_poincare_gen`**: if `HasPoincare PL CL` and `HasPoincare PR CR`, then for every `C¹`
     `F : (ι → EL) × (κ → ER) → ℝ` in `L²(PW)` with `rowNormSq (fderiv ℝ F w) ≤ b w`,
     `evariance F (PW ι κ PL PR) ≤ ENNReal.ofReal (max CL CR) * ∫⁻ w, ENNReal.ofReal (b w) ∂(PW ι κ PL PR)`.
4. `cor:obs-smooth` for non-Gaussian row inputs:
   * **`obs_smooth_var_ann_poincare`**, **`obs_smooth_prob_poincare`**, **`PopSol.obs_smooth_paper_poincare`**:
     exact analogues of `obs_smooth_var_ann`, `obs_smooth_prob`, and `PopSol.obs_smooth_paper` with
     `HasPoincare` + finite polynomial moments in place of `[IsGaussian PL] [IsGaussian PR]`.
-/
import FrozenCGMT.Annealed.Paper
import FrozenCGMT.Annealed.EfronStein

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

namespace FrozenCGMT.Annealed

private lemma ofReal_norm_sq_eq {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg x), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  rfl

/-! ### Definition and concrete instances of `HasPoincare` -/

section Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- A probability measure `μ` on `E` satisfies a Poincaré inequality with constant `C ≥ 0`. -/
structure HasPoincare (μ : Measure E) (C : ℝ) : Prop where
  hC : 0 ≤ C
  poincare : ∀ f : E → ℝ, ContDiff ℝ 1 f → MemLp f 2 μ →
    ENNReal.ofReal (variance f μ) ≤ ENNReal.ofReal C * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 ∂μ

/-- A Dirac mass satisfies `HasPoincare` with constant `0`. -/
theorem hasPoincare_dirac [MeasurableSingletonClass E] (x : E) : HasPoincare (Measure.dirac x) 0 where
  hC := le_rfl
  poincare f _ _ := by
    simp [variance_dirac]

/-- Any Gaussian measure on `E` satisfies `HasPoincare` with constant `π² / 4 * rowVar μ`. -/
theorem hasPoincare_of_isGaussian [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] : HasPoincare μ (Real.pi ^ 2 / 4 * rowVar μ) where
  hC := mul_nonneg (by positivity) (rowVar_nonneg μ)
  poincare f hf hLp := by
    have h1 := evar_le_double μ (hLp.integrable one_le_two)
    have hm1 : Measurable (fun p : E × E => ‖f p.2 - f p.1‖ₑ ^ 2) :=
      ((hf.continuous.comp continuous_snd).sub (hf.continuous.comp continuous_fst)).eNorm.measurable.pow_const 2
    have hm2 : Measurable (fun p : E × E => ‖fderiv ℝ f p.1 (p.2 - ∫ z, z ∂μ)‖ₑ ^ 2) :=
      (((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
        (continuous_snd.sub continuous_const)).eNorm.measurable.pow_const 2
    have h2 : ∫⁻ x, ∫⁻ y, ‖f y - f x‖ₑ ^ 2 ∂μ ∂μ ≤
        ENNReal.ofReal (Real.pi ^ 2 / 4) *
          ∫⁻ x, ∫⁻ y, ‖fderiv ℝ f x (y - ∫ z, z ∂μ)‖ₑ ^ 2 ∂μ ∂μ := by
      rw [← lintegral_prod _ hm1.aemeasurable, ← lintegral_prod _ hm2.aemeasurable]
      have hgp := gauss_lpoincare μ hf
      simpa [map_sub] using hgp
    have h3 : ∫⁻ x, ∫⁻ y, ‖fderiv ℝ f x (y - ∫ z, z ∂μ)‖ₑ ^ 2 ∂μ ∂μ ≤
        ENNReal.ofReal (rowVar μ) * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [lint_lin μ (fderiv ℝ f x)]
      refine (ENNReal.ofReal_le_ofReal (var_lin_le μ (fderiv ℝ f x))).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm, ofReal_norm_sq_eq]
    rw [ofReal_variance hLp]
    refine h1.trans (h2.trans ?_)
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul_right h3 _

end Def

/-! ### Uniform distribution on `[a, b]` -/

section Uniform

/-- The uniform probability measure on `[a, b]` (`a < b`). -/
noncomputable def unifIcc (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)

lemma isProbabilityMeasure_unifIcc {a b : ℝ} (hab : a < b) : IsProbabilityMeasure (unifIcc a b) := by
  constructor
  simp only [unifIcc, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  have hpos : 0 < b - a := sub_pos.2 hab
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top

private lemma ae_mem_Icc_unifIcc {a b : ℝ} : ∀ᵐ x ∂(unifIcc a b), x ∈ Set.Icc a b := by
  rw [ae_iff]
  simp only [unifIcc, smul_apply, smul_eq_mul, mul_eq_zero]
  right
  rw [Measure.restrict_apply' measurableSet_Icc]
  have h : {x | x ∉ Set.Icc a b} ∩ Set.Icc a b = ∅ := Set.compl_inter_self _
  rw [h, measure_empty]

lemma integrable_pow_unifIcc {a b : ℝ} (hab : a < b) (k : ℕ) :
    Integrable (fun x : ℝ => ‖x‖ ^ k) (unifIcc a b) := by
  have : IsProbabilityMeasure (unifIcc a b) := isProbabilityMeasure_unifIcc hab
  set M := max |a| |b|
  refine (integrable_const (M ^ k)).mono' (continuous_norm.pow k).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc_unifIcc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩

/-- **Poincaré inequality for the uniform distribution on `[a, b]`** (`C = (b - a)² / 2`):
for any `C¹` function `f : ℝ → ℝ`, `Var_{U[a,b]}(f) ≤ ((b - a)² / 2) E_{U[a,b]}[(f')²]`. -/
theorem hasPoincare_uniform {a b : ℝ} (hab : a < b) :
    HasPoincare (unifIcc a b) ((b - a) ^ 2 / 2) where
  hC := by positivity
  poincare f hf hLp := by
    have : IsProbabilityMeasure (unifIcc a b) := isProbabilityMeasure_unifIcc hab
    have hba : 0 < b - a := sub_pos.2 hab
    have hdf : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
    have hdiff : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hf.differentiable one_ne_zero x).hasDerivAt
    -- For `x, y ∈ [a, b]`, `(f y - f x)² ≤ (b - a) * ∫ t in a..b, (deriv f t)²`.
    have hpt : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        (f y - f x) ^ 2 ≤ (b - a) * ∫ t in a..b, deriv f t ^ 2 := by
      intro x hx y hy
      have hftc : f y - f x = ∫ t in x..y, deriv f t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdiff t) (hdf.intervalIntegrable _ _)).symm
      rw [hftc]
      have hcs : (∫ t in x..y, deriv f t) ^ 2 ≤ |y - x| * ∫ t in Set.uIoc x y, deriv f t ^ 2 := by
        set u := min x y
        set v := max x y
        have huv : u ≤ v := min_le_max
        have heq1 : |∫ t in x..y, deriv f t| = |∫ t in u..v, deriv f t| := by
          rcases le_total x y with hxy | hyx
          · simp [u, v, min_eq_left hxy, max_eq_right hxy]
          · simp only [u, v, min_eq_right hyx, max_eq_left hyx]
            rw [intervalIntegral.integral_symm, abs_neg]
        have heq2 : ∫ t in Set.uIoc x y, deriv f t ^ 2 = ∫ t in u..v, deriv f t ^ 2 := by
          rw [intervalIntegral.integral_of_le huv]; rfl
        have heq3 : |y - x| = v - u := by
          rcases le_total x y with hxy | hyx
          · rw [abs_of_nonneg (sub_nonneg.2 hxy)]; simp [u, v, min_eq_left hxy, max_eq_right hxy]
          · rw [abs_of_nonpos (sub_nonpos.2 hyx)]; simp [u, v, min_eq_right hyx, max_eq_left hyx]
        rw [← sq_abs (∫ t in x..y, deriv f t), heq1, heq2, heq3]
        have hquad : ∀ t : ℝ, 0 ≤ (∫ s in u..v, deriv f s ^ 2) - 2 * t * (∫ s in u..v, deriv f s) +
            t ^ 2 * (v - u) := fun t => by
          have hexp : ∀ s, (deriv f s - t) ^ 2 = deriv f s ^ 2 - 2 * t * deriv f s + t ^ 2 := fun s => by ring
          have h0 : 0 ≤ ∫ s in u..v, (deriv f s - t) ^ 2 :=
            intervalIntegral.integral_nonneg huv fun _ _ => sq_nonneg _
          simp_rw [hexp] at h0
          rw [intervalIntegral.integral_add
                (f := fun s => deriv f s ^ 2 - 2 * t * deriv f s) (g := fun _ => t ^ 2)
                (((hdf.pow 2).sub (continuous_const.mul hdf)).intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _),
              intervalIntegral.integral_sub (f := fun s => deriv f s ^ 2) (g := fun s => 2 * t * deriv f s)
                ((hdf.pow 2).intervalIntegrable _ _)
                ((continuous_const.mul hdf).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h0
          linarith
        by_cases hvu : v - u = 0
        · have huv' : u = v := by linarith
          rw [huv']; simp
        · have hvu_pos : 0 < v - u := lt_of_le_of_ne (sub_nonneg.2 huv) (Ne.symm hvu)
          have hq := hquad ((∫ s in u..v, deriv f s) / (v - u))
          have hsimp : (∫ s in u..v, deriv f s ^ 2) -
              2 * ((∫ s in u..v, deriv f s) / (v - u)) * (∫ s in u..v, deriv f s) +
              ((∫ s in u..v, deriv f s) / (v - u)) ^ 2 * (v - u) =
              (∫ s in u..v, deriv f s ^ 2) - (∫ s in u..v, deriv f s) ^ 2 / (v - u) := by
            field_simp; ring
          rw [hsimp] at hq
          have hdiv : (∫ s in u..v, deriv f s) ^ 2 / (v - u) ≤ ∫ s in u..v, deriv f s ^ 2 := by linarith
          rw [div_le_iff₀ hvu_pos] at hdiv
          rw [sq_abs]; linarith
      have hsub : Set.uIoc x y ⊆ Set.Ioc a b :=
        Set.Ioc_subset_Ioc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
      have hmono : ∫ t in Set.uIoc x y, deriv f t ^ 2 ≤ ∫ t in a..b, deriv f t ^ 2 := by
        rw [intervalIntegral.integral_of_le hab.le]
        exact setIntegral_mono_set ((hdf.pow 2).integrableOn_Ioc)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
      have hdist : |y - x| ≤ b - a := by
        rw [abs_le]; exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
      have hnn : 0 ≤ ∫ t in a..b, deriv f t ^ 2 :=
        intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
      exact hcs.trans ((mul_le_mul_of_nonneg_left hmono (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hdist hnn))
    have hvar_eq : variance f (unifIcc a b) =
        (1 / 2 : ℝ) * ∫ x, (∫ y, (f y - f x) ^ 2 ∂(unifIcc a b)) ∂(unifIcc a b) := by
      set m := ∫ y, f y ∂(unifIcc a b)
      have hinner : ∀ x, ∫ y, (f y - f x) ^ 2 ∂(unifIcc a b) =
          variance f (unifIcc a b) + (f x - m) ^ 2 := fun x => by
        have := ES.integral_sub_const_sq hLp (f x)
        rw [ES.V] at this
        have hv : variance f (unifIcc a b) = ∫ y, (f y - m) ^ 2 ∂(unifIcc a b) :=
          variance_eq_integral hLp.aestronglyMeasurable.aemeasurable
        rw [this, ← hv]; ring
      simp_rw [hinner]
      have hsub_sq : Integrable (fun x => (f x - m) ^ 2) (unifIcc a b) :=
        (hLp.sub (memLp_const m)).integrable_sq
      rw [integral_add (integrable_const _) hsub_sq, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hv : ∫ x, (f x - m) ^ 2 ∂(unifIcc a b) = variance f (unifIcc a b) :=
        (variance_eq_integral hLp.aestronglyMeasurable.aemeasurable).symm
      rw [hv]; ring
    have hvar_le : variance f (unifIcc a b) ≤ ((b - a) / 2) * ∫ t in a..b, deriv f t ^ 2 := by
      rw [hvar_eq]
      have hinner_le : ∀ᵐ x ∂(unifIcc a b),
          ∫ y, (f y - f x) ^ 2 ∂(unifIcc a b) ≤ (b - a) * ∫ t in a..b, deriv f t ^ 2 := by
        filter_upwards [ae_mem_Icc_unifIcc] with x hx
        have hi_y : Integrable (fun y => (f y - f x) ^ 2) (unifIcc a b) :=
          (hLp.sub (memLp_const (f x))).integrable_sq
        refine (integral_mono_ae hi_y (integrable_const ((b - a) * ∫ t in a..b, deriv f t ^ 2)) ?_).trans_eq (by simp)
        filter_upwards [ae_mem_Icc_unifIcc] with y hy using hpt x hx y hy
      have hi_outer : Integrable (fun x => ∫ y, (f y - f x) ^ 2 ∂(unifIcc a b)) (unifIcc a b) := by
        have hinner : ∀ x, ∫ y, (f y - f x) ^ 2 ∂(unifIcc a b) =
            variance f (unifIcc a b) + (f x - ∫ y, f y ∂(unifIcc a b)) ^ 2 := fun x => by
          have := ES.integral_sub_const_sq hLp (f x)
          rw [ES.V] at this
          have hv : variance f (unifIcc a b) = ∫ y, (f y - ∫ z, f z ∂(unifIcc a b)) ^ 2 ∂(unifIcc a b) :=
            variance_eq_integral hLp.aestronglyMeasurable.aemeasurable
          rw [this, ← hv]; ring
        simp_rw [hinner]
        exact (integrable_const _).add (hLp.sub (memLp_const _)).integrable_sq
      have hout : ∫ x, (∫ y, (f y - f x) ^ 2 ∂(unifIcc a b)) ∂(unifIcc a b) ≤
          (b - a) * ∫ t in a..b, deriv f t ^ 2 :=
        (integral_mono_ae hi_outer (integrable_const ((b - a) * ∫ t in a..b, deriv f t ^ 2))
          hinner_le).trans_eq (by simp)
      linarith
    have hnorm_deriv : ∀ x, ‖fderiv ℝ f x‖ ^ 2 = deriv f x ^ 2 := fun x => by
      rw [(hdiff x).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, sq_abs]
    have hlint : ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 ∂(unifIcc a b) =
        ENNReal.ofReal ((b - a)⁻¹ * ∫ t in a..b, deriv f t ^ 2) := by
      have hi_d : Integrable (fun x => deriv f x ^ 2) (unifIcc a b) := by
        have hc : Continuous (fun x => deriv f x ^ 2) := hdf.pow 2
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
        refine (integrable_const M).mono' hc.aestronglyMeasurable ?_
        filter_upwards [ae_mem_Icc_unifIcc] with x hx using hM x hx
      have heq_int : ∫ x, deriv f x ^ 2 ∂(unifIcc a b) = (b - a)⁻¹ * ∫ t in a..b, deriv f t ^ 2 := by
        simp only [unifIcc, MeasureTheory.integral_smul_measure, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal hba.le, smul_eq_mul]
        congr 1
        rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
      have heq_e : ∀ x, ‖fderiv ℝ f x‖ₑ ^ 2 = ENNReal.ofReal (deriv f x ^ 2) := fun x => by
        rw [← hnorm_deriv x, ofReal_norm_sq_eq]
      simp_rw [heq_e]
      rw [← ofReal_integral_eq_lintegral_ofReal hi_d (Filter.Eventually.of_forall fun _ => sq_nonneg _), heq_int]
    rw [hlint, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (b - a) ^ 2 / 2 * ((b - a)⁻¹ * ∫ t in a..b, deriv f t ^ 2) =
        (b - a) / 2 * ∫ t in a..b, deriv f t ^ 2 := by field_simp
    rw [e]
    exact hvar_le

end Uniform

/-! ### Tensorization of Poincaré via Efron–Stein -/

section Tensor

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [MeasurableSpace EL] [BorelSpace EL]
  [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [MeasurableSpace ER] [BorelSpace ER]
  [SecondCountableTopology ER] [CompleteSpace ER]

private lemma mp_update_pi {E : Type*} [MeasurableSpace E] {τ : Type*} [Fintype τ] [DecidableEq τ]
    (μ : Measure E) [IsProbabilityMeasure μ] (i : τ) :
    MeasurePreserving (fun p : E × (τ → E) => Function.update p.2 i p.1)
      (μ.prod (Measure.pi fun _ : τ => μ)) (Measure.pi fun _ : τ => μ) := by
  have hn : 0 < Fintype.card τ := Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set σ : Fin (m + 1) ≃ τ := (Fintype.equivFinOfCardEq hm).symm
  set k : Fin (m + 1) := σ.symm i
  set e1 := MeasurableEquiv.piCongrLeft (fun _ : τ => E) σ
  have mp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin (m + 1) => μ) (Measure.pi fun _ : τ => μ) :=
    measurePreserving_piCongrLeft (fun _ : τ => μ) σ
  set e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E) k
  have mp2 : MeasurePreserving e2 (Measure.pi fun _ : Fin (m + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) k
  have mpf := (MeasurePreserving.id μ).prod (mp2.comp mp1.symm)
  have mpt : MeasurePreserving (fun q : E × (E × (Fin m → E)) => (q.1, q.2.2))
      (μ.prod (μ.prod (Measure.pi fun _ : Fin m => μ)))
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    (MeasurePreserving.id μ).prod measurePreserving_snd
  have hcomp := (mp1.comp mp2.symm).comp (mpt.comp mpf)
  have heq : (e1 ∘ e2.symm) ∘ (fun q : E × (E × (Fin m → E)) => (q.1, q.2.2)) ∘
      Prod.map id (e2 ∘ e1.symm) = (fun p : E × (τ → E) => Function.update p.2 i p.1) := by
    funext p j
    simp only [Function.comp_apply, Prod.map_apply, id_eq, e1, e2, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.piFinSuccAbove_symm_apply,
      MeasurableEquiv.piFinSuccAbove_apply]
    by_cases hj : j = i
    · subst hj
      simp [Function.update_self, k]
    · rw [Function.update_of_ne hj]
      have hne : σ.symm j ≠ k := fun h => hj (σ.symm.injective h)
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
      have h1 : σ (k.succAbove r) = j := by rw [hr, σ.apply_symm_apply]
      simp [← hr, MeasurableEquiv.piCongrLeft, Fin.removeNth, Equiv.piCongrLeft_symm_apply, h1]
  rwa [← heq]

/-- Tensorization of `HasPoincare` on a single coordinate of `τ → E`. -/
private lemma efron_stein_coord_poincare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {τ : Type*} [Fintype τ] [DecidableEq τ]
    (μ : Measure E) [IsProbabilityMeasure μ] {C : ℝ} (hP : HasPoincare μ C)
    {f : (τ → E) → ℝ} (hf : ContDiff ℝ 1 f) (hLp : MemLp f 2 (Measure.pi fun _ : τ => μ))
    (i : τ) :
    ENNReal.ofReal (∫ w, (f w - ∫ a, f (Function.update w i a) ∂μ) ^ 2 ∂(Measure.pi fun _ : τ => μ)) ≤
      ENNReal.ofReal C *
        ∫⁻ w, ‖fderiv ℝ f w ∘L ContinuousLinearMap.single ℝ (fun _ : τ => E) i‖ₑ ^ 2
          ∂(Measure.pi fun _ : τ => μ) := by
  have hn : 0 < Fintype.card τ := Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set σ : Fin (m + 1) ≃ τ := (Fintype.equivFinOfCardEq hm).symm
  set k : Fin (m + 1) := σ.symm i
  have hσk : σ k = i := σ.apply_symm_apply i
  set e1 := MeasurableEquiv.piCongrLeft (fun _ : τ => E) σ
  have mp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin (m + 1) => μ) (Measure.pi fun _ : τ => μ) :=
    measurePreserving_piCongrLeft (fun _ : τ => μ) σ
  set e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E) k
  have mp2 : MeasurePreserving e2 (Measure.pi fun _ : Fin (m + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) k
  set e := e2.symm.trans e1
  have mp : MeasurePreserving e (μ.prod (Measure.pi fun _ : Fin m => μ)) (Measure.pi fun _ : τ => μ) :=
    mp1.comp mp2.symm
  let g : E × (Fin m → E) → ℝ := fun p => f (e p)
  have he_upd : ∀ (p : E × (Fin m → E)) (a : E), Function.update (e p) i a = e (a, p.2) := by
    intro p a
    funext j
    simp only [e, MeasurableEquiv.trans_apply, e1, e2, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.piFinSuccAbove_symm_apply]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, k]
      exact (Fin.insertNth_apply_same (α := fun _ => E) (σ.symm j) a p.2).symm
    · rw [Function.update_of_ne hj]
      have hne : σ.symm j ≠ k := fun h => hj (by rw [← hσk, ← h, σ.apply_symm_apply])
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
      simp [Equiv.piCongrLeft_apply_eq_cast, ← hr]
  have hgLp : MemLp g 2 (μ.prod (Measure.pi fun _ : Fin m => μ)) := hLp.comp_measurePreserving mp
  have he_slice : ∀ (b : Fin m → E) (a : E),
      e (a, b) = e (0, b) + ContinuousLinearMap.single ℝ (fun _ : τ => E) i a := fun b a => by
    funext j
    have h1 := congrFun (he_upd (0, b) a) j
    by_cases hj : j = i
    · subst hj
      have h0 : e (0, b) j = 0 := by
        simp only [e, MeasurableEquiv.trans_apply, e1, e2, MeasurableEquiv.coe_piCongrLeft,
          Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.piFinSuccAbove_symm_apply, k]
        exact Fin.insertNth_apply_same (α := fun _ => E) (σ.symm j) (0 : E) b
      simp [← h1, h0]
    · simp only [Pi.add_apply, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hj, add_zero]
      rw [← h1, Function.update_of_ne hj]
  have hgc1 : ∀ b : Fin m → E, ContDiff ℝ 1 (fun a : E => g (a, b)) := fun b => by
    have hlin : ContDiff ℝ 1 (fun a : E => e (a, b)) := by
      have : (fun a : E => e (a, b)) = fun a => e (0, b) + ContinuousLinearMap.single ℝ (fun _ : τ => E) i a :=
        funext (he_slice b)
      rw [this]
      exact contDiff_const.add (ContinuousLinearMap.single ℝ (fun _ : τ => E) i).contDiff
    exact hf.comp hlin
  have hderiv : ∀ (b : Fin m → E) (a : E),
      fderiv ℝ (fun x : E => g (x, b)) a =
        fderiv ℝ f (e (a, b)) ∘L ContinuousLinearMap.single ℝ (fun _ : τ => E) i := fun b a => by
    have hlin : HasFDerivAt (fun x : E => e (x, b)) (ContinuousLinearMap.single ℝ (fun _ : τ => E) i) a := by
      have : (fun x : E => e (x, b)) = fun x => e (0, b) + ContinuousLinearMap.single ℝ (fun _ : τ => E) i x :=
        funext (he_slice b)
      rw [this]
      simpa using (ContinuousLinearMap.single ℝ (fun _ : τ => E) i).hasFDerivAt.const_add (e (0, b))
    exact ((hf.differentiable one_ne_zero (e (a, b))).hasFDerivAt.comp a hlin).fderiv
  have hLHS : ∫ w, (f w - ∫ a, f (Function.update w i a) ∂μ) ^ 2 ∂(Measure.pi fun _ : τ => μ) =
      ∫ b, variance (fun a => g (a, b)) μ ∂(Measure.pi fun _ : Fin m => μ) := by
    rw [← mp.integral_comp' (g := fun w => (f w - ∫ a, f (Function.update w i a) ∂μ) ^ 2)]
    have hcongr : ∀ p : E × (Fin m → E),
        (f (e p) - ∫ a, f (Function.update (e p) i a) ∂μ) ^ 2 =
          (g p - ∫ a, g (a, p.2) ∂μ) ^ 2 := fun p => by simp only [g, he_upd]
    simp_rw [hcongr]
    have hphi_Lp := (ES.memLp_integral_fst hgLp).1
    have hsub_Lp : MemLp (fun p : E × (Fin m → E) => g p - ∫ a, g (a, p.2) ∂μ) 2
        (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
      hgLp.sub (hphi_Lp.comp_measurePreserving measurePreserving_snd)
    rw [integral_prod_symm _ hsub_Lp.integrable_sq]
    refine integral_congr_ae ?_
    filter_upwards [ES.ae_memLp_slice hgLp] with b hb
    exact (variance_eq_integral hb.aestronglyMeasurable.aemeasurable).symm
  rw [hLHS]
  have hvar_int : Integrable (fun b => variance (fun a => g (a, b)) μ) (Measure.pi fun _ : Fin m => μ) := by
    have hphi_Lp := (ES.memLp_integral_fst hgLp).1
    have hsub_Lp : MemLp (fun p : E × (Fin m → E) => g p - ∫ a, g (a, p.2) ∂μ) 2
        (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
      hgLp.sub (hphi_Lp.comp_measurePreserving measurePreserving_snd)
    refine hsub_Lp.integrable_sq.integral_prod_right.congr ?_
    filter_upwards [ES.ae_memLp_slice hgLp] with b hb
    exact (variance_eq_integral hb.aestronglyMeasurable.aemeasurable).symm
  rw [ofReal_integral_eq_lintegral_ofReal hvar_int (Filter.Eventually.of_forall fun _ => variance_nonneg _ _)]
  have hstep : ∫⁻ b, ENNReal.ofReal (variance (fun a => g (a, b)) μ) ∂(Measure.pi fun _ : Fin m => μ) ≤
      ENNReal.ofReal C * ∫⁻ b, (∫⁻ a, ‖fderiv ℝ f (e (a, b)) ∘L
        ContinuousLinearMap.single ℝ (fun _ : τ => E) i‖ₑ ^ 2 ∂μ) ∂(Measure.pi fun _ : Fin m => μ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ES.ae_memLp_slice hgLp] with b hb
    have hp := hP.poincare (fun a => g (a, b)) (hgc1 b) hb
    simpa [hderiv b] using hp
  refine hstep.trans (le_of_eq ?_)
  congr 1
  have hm_norm : Measurable (fun w : τ → E =>
      ‖fderiv ℝ f w ∘L ContinuousLinearMap.single ℝ (fun _ : τ => E) i‖ₑ ^ 2) :=
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const).eNorm.measurable.pow_const 2
  have hprod := lintegral_prod_symm (μ := μ) (ν := Measure.pi fun _ : Fin m => μ)
    (fun p : E × (Fin m → E) => ‖fderiv ℝ f (e p) ∘L ContinuousLinearMap.single ℝ (fun _ : τ => E) i‖ₑ ^ 2)
    (hm_norm.comp mp.measurable).aemeasurable
  exact hprod.symm.trans (mp.lintegral_comp hm_norm)

/-- **Poincaré tensorization on `PW ι κ PL PR` via Efron–Stein**:
for arbitrary probability measures `PL, PR` satisfying `HasPoincare PL CL` and `HasPoincare PR CR`,
every `C¹` function `F : (ι → EL) × (κ → ER) → ℝ` in `L²(PW)` with `rowNormSq (fderiv ℝ F w) ≤ b w`
satisfies `evariance F PW ≤ ENNReal.ofReal (max CL CR) * ∫⁻ w, ENNReal.ofReal (b w) ∂PW`. -/
theorem row_poincare_gen (PL : Measure EL) (PR : Measure ER)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] {CL CR : ℝ}
    (hPL : HasPoincare PL CL) (hPR : HasPoincare PR CR)
    {F : (ι → EL) × (κ → ER) → ℝ} (hF : ContDiff ℝ 1 F) (hLp : MemLp F 2 (PW ι κ PL PR))
    {b : (ι → EL) × (κ → ER) → ℝ} (hb : ∀ w, rowNormSq (fderiv ℝ F w) ≤ b w) :
    evariance F (PW ι κ PL PR) ≤
      ENNReal.ofReal (max CL CR) * ∫⁻ w, ENNReal.ofReal (b w) ∂(PW ι κ PL PR) := by
  set μL := Measure.pi fun _ : ι => PL
  set μR := Measure.pi fun _ : κ => PR
  set μW := PW ι κ PL PR
  let cL : ι → (ι → EL) × (κ → ER) → ℝ := fun i w => ∫ a, F (Function.update w.1 i a, w.2) ∂PL
  let cR : κ → (ι → EL) × (κ → ER) → ℝ := fun j w => ∫ a, F (w.1, Function.update w.2 j a) ∂PR
  have hcL_Lp : ∀ i, MemLp (cL i) 2 μW := fun i => by
    have hupd_mp : MeasurePreserving (fun p : EL × ((ι → EL) × (κ → ER)) =>
        (Function.update p.2.1 i p.1, p.2.2)) (PL.prod μW) μW := by
      have h1 := mp_update_pi PL i
      have h2 := (MeasureTheory.measurePreserving_prodAssoc (μa := PL) (μb := μL) (μc := μR)).symm
      exact (h1.prod (MeasurePreserving.id μR)).comp h2
    exact (ES.memLp_integral_fst (hLp.comp_measurePreserving hupd_mp)).1
  have hcR_Lp : ∀ j, MemLp (cR j) 2 μW := fun j => by
    have hupd_mp : MeasurePreserving (fun p : ER × ((ι → EL) × (κ → ER)) =>
        (p.2.1, Function.update p.2.2 j p.1)) (PR.prod μW) μW := by
      have h1 := mp_update_pi PR j
      have ha := (MeasureTheory.measurePreserving_prodAssoc (μa := PR) (μb := μL) (μc := μR)).symm
      have hb := (Measure.measurePreserving_swap (μ := PR) (ν := μL)).prod (MeasurePreserving.id μR)
      have hc := MeasureTheory.measurePreserving_prodAssoc (μa := μL) (μb := PR) (μc := μR)
      exact ((MeasurePreserving.id μL).prod h1).comp (hc.comp (hb.comp ha))
    exact (ES.memLp_integral_fst (hLp.comp_measurePreserving hupd_mp)).1
  have hES := ES.efron_stein_two PL PR F cL cR hLp hcL_Lp hcR_Lp
    (fun i w t => by simp [cL, Function.update_idem])
    (fun j w t => by simp [cR, Function.update_idem])
  have hL_term : ∀ i : ι,
      ENNReal.ofReal (∫ w, (F w - cL i w) ^ 2 ∂μW) ≤
        ENNReal.ofReal CL * ∫⁻ w, ‖fderiv ℝ F w ∘L incL κ ER i‖ₑ ^ 2 ∂μW := fun i => by
    have hsq_int : Integrable (fun w => (F w - cL i w) ^ 2) μW := (hLp.sub (hcL_Lp i)).integrable_sq
    rw [integral_prod_symm _ hsq_int,
      ofReal_integral_eq_lintegral_ofReal hsq_int.integral_prod_right
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
    have hm_norm : Measurable (fun w : (ι → EL) × (κ → ER) => ‖fderiv ℝ F w ∘L incL κ ER i‖ₑ ^ 2) :=
      ((hF.continuous_fderiv one_ne_zero).clm_comp continuous_const).eNorm.measurable.pow_const 2
    rw [lintegral_prod_symm _ hm_norm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ES.ae_memLp_slice hLp] with b hb
    have hFc : ContDiff ℝ 1 (fun a : ι → EL => F (a, b)) := hF.comp (contDiff_id.prodMk contDiff_const)
    have hslice := efron_stein_coord_poincare PL hPL hFc hb i
    refine hslice.trans (le_of_eq ?_)
    congr 1; refine lintegral_congr fun a => ?_
    have hd : fderiv ℝ (fun a' : ι → EL => F (a', b)) a =
        fderiv ℝ F (a, b) ∘L ContinuousLinearMap.inl ℝ (ι → EL) (κ → ER) := by
      have h1 : HasFDerivAt (fun a' : ι → EL => (a', b))
          (ContinuousLinearMap.inl ℝ (ι → EL) (κ → ER)) a :=
        (hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)
      exact ((hF.differentiable one_ne_zero (a, b)).hasFDerivAt.comp a h1).fderiv
    rw [hd, ContinuousLinearMap.comp_assoc]; rfl
  have hR_term : ∀ j : κ,
      ENNReal.ofReal (∫ w, (F w - cR j w) ^ 2 ∂μW) ≤
        ENNReal.ofReal CR * ∫⁻ w, ‖fderiv ℝ F w ∘L incR ι EL j‖ₑ ^ 2 ∂μW := fun j => by
    have hsq_int : Integrable (fun w => (F w - cR j w) ^ 2) μW := (hLp.sub (hcR_Lp j)).integrable_sq
    rw [integral_prod _ hsq_int,
      ofReal_integral_eq_lintegral_ofReal hsq_int.integral_prod_left
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
    have hm_norm : Measurable (fun w : (ι → EL) × (κ → ER) => ‖fderiv ℝ F w ∘L incR ι EL j‖ₑ ^ 2) :=
      ((hF.continuous_fderiv one_ne_zero).clm_comp continuous_const).eNorm.measurable.pow_const 2
    rw [lintegral_prod _ hm_norm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ES.ae_memLp_slice (hLp.comp_measurePreserving (Measure.measurePreserving_swap (μ := μR) (ν := μL)))] with a ha
    have hFc : ContDiff ℝ 1 (fun b : κ → ER => F (a, b)) := hF.comp (contDiff_const.prodMk contDiff_id)
    have hslice := efron_stein_coord_poincare PR hPR hFc ha j
    refine hslice.trans (le_of_eq ?_)
    congr 1; refine lintegral_congr fun b => ?_
    have hd : fderiv ℝ (fun b' : κ → ER => F (a, b')) b =
        fderiv ℝ F (a, b) ∘L ContinuousLinearMap.inr ℝ (ι → EL) (κ → ER) := by
      have h1 : HasFDerivAt (fun b' : κ → ER => (a, b'))
          (ContinuousLinearMap.inr ℝ (ι → EL) (κ → ER)) b :=
        (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
      exact ((hF.differentiable one_ne_zero (a, b)).hasFDerivAt.comp b h1).fderiv
    rw [hd, ContinuousLinearMap.comp_assoc]; rfl
  have hvar_eq : evariance F μW = ENNReal.ofReal (ES.V μW F) := by
    rw [← ofReal_variance hLp, variance_eq_integral hLp.aestronglyMeasurable.aemeasurable]
    rfl
  rw [hvar_eq]
  set C := max CL CR
  have hCL : ENNReal.ofReal CL ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hCR : ENNReal.ofReal CR ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  calc ENNReal.ofReal (ES.V μW F)
      ≤ ENNReal.ofReal ((∑ i, ∫ w, (F w - cL i w) ^ 2 ∂μW) + ∑ j, ∫ w, (F w - cR j w) ^ 2 ∂μW) :=
        ENNReal.ofReal_le_ofReal hES
    _ = (∑ i, ENNReal.ofReal (∫ w, (F w - cL i w) ^ 2 ∂μW)) +
          ∑ j, ENNReal.ofReal (∫ w, (F w - cR j w) ^ 2 ∂μW) := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _,
          ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _]
    _ ≤ (∑ i, ENNReal.ofReal C * ∫⁻ w, ‖fderiv ℝ F w ∘L incL κ ER i‖ₑ ^ 2 ∂μW) +
          ∑ j, ENNReal.ofReal C * ∫⁻ w, ‖fderiv ℝ F w ∘L incR ι EL j‖ₑ ^ 2 ∂μW := by
        refine add_le_add (Finset.sum_le_sum fun i _ => (hL_term i).trans (mul_le_mul_left hCL _))
          (Finset.sum_le_sum fun j _ => (hR_term j).trans (mul_le_mul_left hCR _))
    _ = ENNReal.ofReal C *
          ∫⁻ w, ((∑ i, ‖fderiv ℝ F w ∘L incL κ ER i‖ₑ ^ 2) +
            ∑ j, ‖fderiv ℝ F w ∘L incR ι EL j‖ₑ ^ 2) ∂μW := by
        have hmL : ∀ i, Measurable fun w : (ι → EL) × (κ → ER) => ‖fderiv ℝ F w ∘L incL κ ER i‖ₑ ^ 2 :=
          fun i => ((hF.continuous_fderiv one_ne_zero).clm_comp continuous_const).eNorm.measurable.pow_const 2
        have hmR : ∀ j, Measurable fun w : (ι → EL) × (κ → ER) => ‖fderiv ℝ F w ∘L incR ι EL j‖ₑ ^ 2 :=
          fun j => ((hF.continuous_fderiv one_ne_zero).clm_comp continuous_const).eNorm.measurable.pow_const 2
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add,
          ← lintegral_finsetSum _ fun i _ => hmL i,
          ← lintegral_finsetSum _ fun j _ => hmR j,
          ← lintegral_add_left (Finset.measurable_sum _ fun i _ => hmL i)]
    _ ≤ ENNReal.ofReal C * ∫⁻ w, ENNReal.ofReal (b w) ∂μW := by
        refine mul_le_mul_right (lintegral_mono fun w => ?_) _
        have hsum : (∑ i, ‖fderiv ℝ F w ∘L incL κ ER i‖ₑ ^ 2) +
            ∑ j, ‖fderiv ℝ F w ∘L incR ι EL j‖ₑ ^ 2 = ENNReal.ofReal (rowNormSq (fderiv ℝ F w)) := by
          simp only [← ofReal_norm_sq_eq, rowNormSq]
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
            ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
            ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [hsum]
        exact ENNReal.ofReal_le_ofReal (hb w)

end Tensor

/-! ### `cor:obs-smooth` for non-Gaussian row inputs satisfying `HasPoincare` -/

section ObsSmoothGen

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
  [MeasurableSpace EL] [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER]
  [MeasurableSpace ER] [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {Q : Consts ι κ} {FL : RowSide EL K} {FR : RowSide ER K}

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "W" => (ι → EL) × (κ → ER)
local notation "θs" => Frozen.Core.thS

/-- Variance constant for `cor:obs-smooth` with Poincaré constants `CL, CR`. -/
noncomputable def KSVAP (PL : Measure EL) (PR : Measure ER) (F : IIDFam Q FL FR Λ N)
    (aL : EL → ℝ) (aR : ER → ℝ) (cζ Cξ CL CR : ℝ) (q : ℕ) : ℝ :=
  2 * (KVg F cζ * MV PL PR F aL aR (q + 1)) +
    2 * (max CL CR * (2 * cζ ^ 2 * (1 + (Cξ / Q.μ) ^ 2)) * MV PL PR F aL aR q)

lemma KSVAP_congr {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ']
    {N' : ℕ} {Λ' : Type*} [Fintype Λ'] {Q' : Consts ι' κ'}
    {F : IIDFam Q FL FR Λ N} {F' : IIDFam Q' FL FR Λ' N'} (h : SameData F F')
    (PL : Measure EL) (PR : Measure ER) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (aL : EL → ℝ) (aR : ER → ℝ) (cζ Cξ CL CR : ℝ) (q : ℕ) :
    KSVAP PL PR F aL aR cζ Cξ CL CR q = KSVAP PL PR F' aL aR cζ Cξ CL CR q := by
  have hrat : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = (Fintype.card ι' : ℝ) / (Fintype.card κ' : ℝ) := by
    have hp1 : (Fintype.card κ : ℝ) ≠ 0 := by
      have : 0 < (Fintype.card ι : ℝ) := nR_pos Q
      intro h0; have := Q.hnp; rw [h0, mul_zero] at this; linarith
    have hp2 : (Fintype.card κ' : ℝ) ≠ 0 := by
      have : 0 < (Fintype.card ι' : ℝ) := nR_pos Q'
      intro h0; have := Q'.hnp; rw [h0, mul_zero] at this; linarith
    have h1 : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = Q.α := by rw [div_eq_iff hp1]; exact Q.hnp
    have h2 : (Fintype.card ι' : ℝ) / (Fintype.card κ' : ℝ) = Q'.α := by rw [div_eq_iff hp2]; exact Q'.hnp
    rw [h1, h2, h.hQ.hα]
  simp only [KSVAP, KVg, G0, MV_congr h, h.hm, h.hL, h.hR, h.hQ.hμ, h.hQ.hα, hrat]

private lemma MV_nonneg_gen (PL : Measure EL) (PR : Measure ER)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (F : IIDFam Q FL FR Λ N) {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR) (k : ℕ) :
    0 ≤ MV PL PR F aL aR k :=
  (integral_nonneg fun _ => pow_nonneg (zero_le_one.trans (one_le_Vw aL aR _ _)) _).trans
    (V_ann PL PR F h k (s := 0) ⟨le_rfl, zero_le_one⟩).2

private lemma meas_V_gen (PL : Measure EL) (PR : Measure ER)
    (F : IIDFam Q FL FR Λ N) {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    (s : ℝ) (k : ℕ) (c : ℝ) :
    Measurable fun p : W × (Fin (N + 1) → ℝ) =>
      ENNReal.ofReal (c * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k)) := by
  have hc : Continuous fun p : W × (Fin (N + 1) → ℝ) =>
      c * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k) :=
    continuous_const.mul (((continuous_const.add ((cont_XS F s).norm.div_const _)).add
      ((cont_RS h.cL h.cR).comp continuous_fst).sqrt).pow _)
  exact (ENNReal.continuous_ofReal.comp hc).measurable

private lemma ofReal_int_V_gen (PL : Measure EL) (PR : Measure ER)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (F : IIDFam Q FL FR Λ N) {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    (k : ℕ) {s c : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    ∫⁻ p, ENNReal.ofReal (c * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k)) ∂(PA ι κ PL PR N) ≤
      ENNReal.ofReal (c * MV PL PR F aL aR k) := by
  obtain ⟨hi, hle⟩ := V_ann PL PR F h k hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
      (Filter.Eventually.of_forall fun _ => mul_nonneg hc (pow_nonneg (zero_le_one.trans (one_le_Vw aL aR _ _)) _)),
    MeasureTheory.integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle hc)

private lemma evar_g_ann_gen (PL : Measure EL) (PR : Measure ER)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (F : IIDFam Q FL FR Λ N) {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} (hN : ObsNormA o Q aL aR cζ q)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ w, evariance (fun g => (o w).Φ ((F.m w).X (θs s g))) (gaussPi (N + 1)) ∂(PW ι κ PL PR) ≤
      ENNReal.ofReal (KVg F cζ / nR * MV PL PR F aL aR (q + 1)) := by
  have hn := nR_pos Q
  have hc1 : 0 ≤ KVg F cζ / nR := div_nonneg (KVg_nonneg F cζ) hn.le
  refine le_trans ?_ (ofReal_int_V_gen PL PR F h (q + 1) hs hc1)
  rw [lintegral_prod _ (meas_V_gen PL PR F h s (q + 1) _).aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [(V_ann PL PR F h (q + 1) hs).1.prod_right_ae] with w hw
  rw [← ofReal_variance (memLp_Φ_g F o s w), ← ofReal_integral_eq_lintegral_ofReal (hw.const_mul _)
    (Filter.Eventually.of_forall fun g => mul_nonneg hc1 (pow_nonneg
      (zero_le_one.trans (one_le_Vw aL aR _ _)) _)), MeasureTheory.integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [variance_eq_sub (memLp_Φ_g F o s w)]
  exact var_g F hcζ hN w hs hw

/-- `RowMom` from finite polynomial moments of `‖ξ‖`, `‖ς‖` and `RowC1`. -/
lemma rowMom_of_mom (PL : Measure EL) (PR : Measure ER)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    (mL : ∀ k : ℕ, Integrable (fun ξ => ‖ξ‖ ^ k) PL)
    (mR : ∀ k : ℕ, Integrable (fun ς => ‖ς‖ ^ k) PR) :
    RowMom FL FR PL PR (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) := by
  have h1 : ∀ (ξ : EL), ‖FL.g ξ 0‖ ≤ ‖FL.g 0 0‖ + Cξ * ‖ξ‖ := fun ξ => by
    have hlip : ‖FL.g ξ 0 - FL.g 0 0‖ ≤ Cξ * ‖ξ - 0‖ := by
      have hcd : ContDiff ℝ 1 (fun x => FL.g x 0) := hL.hC1.comp (contDiff_id.prodMk contDiff_const)
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hcd.differentiable one_ne_zero x)
        (fun x _ => hL.hξ x 0) convex_univ (Set.mem_univ 0) (Set.mem_univ ξ)
    rw [sub_zero] at hlip
    have htri := norm_sub_norm_le (FL.g ξ 0) (FL.g 0 0)
    linarith
  have h2 : ∀ (ς : ER), ‖FR.g ς 0‖ ≤ ‖FR.g 0 0‖ + Cξ * ‖ς‖ := fun ς => by
    have hlip : ‖FR.g ς 0 - FR.g 0 0‖ ≤ Cξ * ‖ς - 0‖ := by
      have hcd : ContDiff ℝ 1 (fun x => FR.g x 0) := hR.hC1.comp (contDiff_id.prodMk contDiff_const)
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hcd.differentiable one_ne_zero x)
        (fun x _ => hR.hξ x 0) convex_univ (Set.mem_univ 0) (Set.mem_univ ς)
    rw [sub_zero] at hlip
    have htri := norm_sub_norm_le (FR.g ς 0) (FR.g 0 0)
    linarith
  have hCξ : 0 ≤ Cξ := (norm_nonneg _).trans (hL.hξ 0 0)
  have hpow2 : ∀ (x : ℝ) (k : ℕ), 0 ≤ x → (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := fun x k hx => by
    have h1' : 1 + x ≤ 2 * max 1 x := by
      have := le_max_left 1 x; have := le_max_right 1 x; linarith
    calc (1 + x) ^ k ≤ (2 * max 1 x) ^ k := pow_le_pow_left₀ (by linarith) h1' k
      _ = 2 ^ k * (max 1 x) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + x ^ k) := by
          gcongr
          rcases le_total 1 x with h1x | hx1
          · rw [max_eq_right h1x]; linarith
          · rw [max_eq_left hx1, one_pow]; linarith [pow_nonneg hx k]
  refine ⟨continuous_norm.pow 2, continuous_norm.pow 2, fun _ => sq_nonneg _, fun _ => sq_nonneg _,
    fun k => by simpa [← pow_mul] using mL (2 * k),
    fun k => by simpa [← pow_mul] using mR (2 * k), fun k => ?_, fun k => ?_⟩
  · set M := 4 * (‖FL.g 0 0‖ ^ 2 + Cξ ^ 2 + 1)
    have hM : 0 ≤ M := by positivity
    have hdom : Integrable (fun ξ => (2 * M) ^ k * (1 + ‖ξ‖ ^ (2 * k))) PL :=
      ((integrable_const (1 : ℝ)).add (mL (2 * k))).const_mul _
    refine hdom.mono' ((continuous_g0sq FL).pow k).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
    have hg : g0sq FL ξ ≤ M * (1 + ‖ξ‖ ^ 2) := by
      have hsq : ‖FL.g ξ 0‖ ^ 2 ≤ 2 * (‖FL.g 0 0‖ ^ 2 + Cξ ^ 2 * ‖ξ‖ ^ 2) := by
        have h' := h1 ξ
        have := sq_nonneg (‖FL.g 0 0‖ - Cξ * ‖ξ‖)
        nlinarith [norm_nonneg (FL.g ξ 0)]
      have h0 : 0 ≤ ‖FL.g 0 0‖ ^ 2 := sq_nonneg _
      have hC : 0 ≤ Cξ ^ 2 := sq_nonneg _
      have hξ : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
      simp only [g0sq, M]; nlinarith
    calc g0sq FL ξ ^ k ≤ (M * (1 + ‖ξ‖ ^ 2)) ^ k := pow_le_pow_left₀ (sq_nonneg _) hg k
      _ = M ^ k * (1 + ‖ξ‖ ^ 2) ^ k := mul_pow _ _ _
      _ ≤ M ^ k * (2 ^ k * (1 + (‖ξ‖ ^ 2) ^ k)) :=
          mul_le_mul_of_nonneg_left (hpow2 (‖ξ‖ ^ 2) k (sq_nonneg _)) (pow_nonneg hM k)
      _ = (2 * M) ^ k * (1 + ‖ξ‖ ^ (2 * k)) := by rw [← pow_mul, ← mul_assoc, ← mul_pow, mul_comm M 2]
  · set M := 4 * (‖FR.g 0 0‖ ^ 2 + Cξ ^ 2 + 1)
    have hM : 0 ≤ M := by positivity
    have hdom : Integrable (fun ς => (2 * M) ^ k * (1 + ‖ς‖ ^ (2 * k))) PR :=
      ((integrable_const (1 : ℝ)).add (mR (2 * k))).const_mul _
    refine hdom.mono' ((continuous_g0sq FR).pow k).aestronglyMeasurable (Filter.Eventually.of_forall fun ς => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
    have hg : g0sq FR ς ≤ M * (1 + ‖ς‖ ^ 2) := by
      have hsq : ‖FR.g ς 0‖ ^ 2 ≤ 2 * (‖FR.g 0 0‖ ^ 2 + Cξ ^ 2 * ‖ς‖ ^ 2) := by
        have h' := h2 ς
        have := sq_nonneg (‖FR.g 0 0‖ - Cξ * ‖ς‖)
        nlinarith [norm_nonneg (FR.g ς 0)]
      have h0 : 0 ≤ ‖FR.g 0 0‖ ^ 2 := sq_nonneg _
      have hC : 0 ≤ Cξ ^ 2 := sq_nonneg _
      have hς : 0 ≤ ‖ς‖ ^ 2 := sq_nonneg _
      simp only [g0sq, M]; nlinarith
    calc g0sq FR ς ^ k ≤ (M * (1 + ‖ς‖ ^ 2)) ^ k := pow_le_pow_left₀ (sq_nonneg _) hg k
      _ = M ^ k * (1 + ‖ς‖ ^ 2) ^ k := mul_pow _ _ _
      _ ≤ M ^ k * (2 ^ k * (1 + (‖ς‖ ^ 2) ^ k)) :=
          mul_le_mul_of_nonneg_left (hpow2 (‖ς‖ ^ 2) k (sq_nonneg _)) (pow_nonneg hM k)
      _ = (2 * M) ^ k * (1 + ‖ς‖ ^ (2 * k)) := by rw [← pow_mul, ← mul_assoc, ← mul_pow, mul_comm M 2]

/-- Polynomial growth in `w` implies `MemLp · 2 (PW ι κ PL PR)` under finite polynomial moments. -/
lemma memLp_zero_of_mom (PL : Measure EL) (PR : Measure ER)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (mL : ∀ k : ℕ, Integrable (fun ξ => ‖ξ‖ ^ k) PL)
    (mR : ∀ k : ℕ, Integrable (fun ς => ‖ς‖ ^ k) PR)
    {f : W → ℝ} (hm : Measurable f) {c : ℝ} {m : ℕ} (h0 : ∀ w, |f w| ≤ c * (1 + ‖w‖) ^ m) :
    MemLp f 2 (PW ι κ PL PR) := by
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  have hpow2 : ∀ (x : ℝ) (k : ℕ), 0 ≤ x → (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := fun x k hx => by
    have h1 : 1 + x ≤ 2 * max 1 x := by
      have := le_max_left 1 x; have := le_max_right 1 x; linarith
    calc (1 + x) ^ k ≤ (2 * max 1 x) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      _ = 2 ^ k * (max 1 x) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + x ^ k) := by
          gcongr
          rcases le_total 1 x with h1x | hx1
          · rw [max_eq_right h1x]; linarith
          · rw [max_eq_left hx1, one_pow]; linarith [pow_nonneg hx k]
  have hw_le : ∀ w : W, ‖w‖ ^ (2 * m) ≤
      1 + (∑ i : ι, ‖w.1 i‖ ^ (2 * m)) + ∑ j : κ, ‖w.2 j‖ ^ (2 * m) := fun w => by
    rcases m with _ | m'
    · simp only [mul_zero, pow_zero]
      have h1 : (0 : ℝ) ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_nonneg fun _ _ => zero_le_one
      have h2 : (0 : ℝ) ≤ ∑ _j : κ, (1 : ℝ) := Finset.sum_nonneg fun _ _ => zero_le_one
      linarith
    · have hpos : 0 < 2 * (m' + 1) := by omega
      have hle1 : ‖w.1‖ ^ (2 * (m' + 1)) ≤ ∑ i : ι, ‖w.1 i‖ ^ (2 * (m' + 1)) := by
        by_cases hi : IsEmpty ι
        · have h0' : ‖w.1‖ = 0 := by
            rw [norm_eq_zero]; ext i; exact (IsEmpty.false i).elim
          rw [h0', zero_pow hpos.ne']; exact Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
        · rw [not_isEmpty_iff] at hi
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι => ‖w.1 i‖)
          have hnorm : ‖w.1‖ ≤ ‖w.1 i₀‖ := by
            rw [Pi.norm_def]
            have hle : ∀ i : ι, ‖w.1 i‖₊ ≤ ‖w.1 i₀‖₊ := fun i => by
              exact_mod_cast (Finset.le_sup' (f := fun i : ι => ‖w.1 i‖) (Finset.mem_univ i)).trans_eq hi₀
            exact_mod_cast Finset.sup_le fun i _ => hle i
          calc ‖w.1‖ ^ (2 * (m' + 1)) ≤ ‖w.1 i₀‖ ^ (2 * (m' + 1)) := pow_le_pow_left₀ (norm_nonneg _) hnorm _
            _ ≤ ∑ i : ι, ‖w.1 i‖ ^ (2 * (m' + 1)) :=
                Finset.single_le_sum (fun i _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ i₀)
      have hle2 : ‖w.2‖ ^ (2 * (m' + 1)) ≤ ∑ j : κ, ‖w.2 j‖ ^ (2 * (m' + 1)) := by
        by_cases hj : IsEmpty κ
        · have h0' : ‖w.2‖ = 0 := by
            rw [norm_eq_zero]; ext j; exact (IsEmpty.false j).elim
          rw [h0', zero_pow hpos.ne']; exact Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
        · rw [not_isEmpty_iff] at hj
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : κ => ‖w.2 j‖)
          have hnorm : ‖w.2‖ ≤ ‖w.2 j₀‖ := by
            rw [Pi.norm_def]
            have hle : ∀ j : κ, ‖w.2 j‖₊ ≤ ‖w.2 j₀‖₊ := fun j => by
              exact_mod_cast (Finset.le_sup' (f := fun j : κ => ‖w.2 j‖) (Finset.mem_univ j)).trans_eq hj₀
            exact_mod_cast Finset.sup_le fun j _ => hle j
          calc ‖w.2‖ ^ (2 * (m' + 1)) ≤ ‖w.2 j₀‖ ^ (2 * (m' + 1)) := pow_le_pow_left₀ (norm_nonneg _) hnorm _
            _ ≤ ∑ j : κ, ‖w.2 j‖ ^ (2 * (m' + 1)) :=
                Finset.single_le_sum (fun j _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ j₀)
      rw [Prod.norm_def]
      rcases le_total ‖w.1‖ ‖w.2‖ with h12 | h21
      · rw [max_eq_right h12]
        have : 0 ≤ ∑ i : ι, ‖w.1 i‖ ^ (2 * (m' + 1)) := Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
        linarith
      · rw [max_eq_left h21]
        have : 0 ≤ ∑ j : κ, ‖w.2 j‖ ^ (2 * (m' + 1)) := Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
        linarith
  have hL_int : ∀ i : ι, Integrable (fun w : W => ‖w.1 i‖ ^ (2 * m)) (PW ι κ PL PR) := fun i => by
    have mp : MeasurePreserving (fun w : W => w.1 i) (PW ι κ PL PR) PL :=
      (measurePreserving_eval (fun _ : ι => PL) i).comp measurePreserving_fst
    exact mp.integrable_comp_of_integrable (mL (2 * m))
  have hR_int : ∀ j : κ, Integrable (fun w : W => ‖w.2 j‖ ^ (2 * m)) (PW ι κ PL PR) := fun j => by
    have mp : MeasurePreserving (fun w : W => w.2 j) (PW ι κ PL PR) PR :=
      (measurePreserving_eval (fun _ : κ => PR) j).comp measurePreserving_snd
    exact mp.integrable_comp_of_integrable (mR (2 * m))
  have hsum_int : Integrable (fun w : W =>
      c ^ 2 * 2 ^ (2 * m) * (2 + (∑ i : ι, ‖w.1 i‖ ^ (2 * m)) + ∑ j : κ, ‖w.2 j‖ ^ (2 * m)))
      (PW ι κ PL PR) :=
    (((integrable_const (2 : ℝ)).add (integrable_finsetSum _ fun i _ => hL_int i)).add
      (integrable_finsetSum _ fun j _ => hR_int j)).const_mul _
  refine hsum_int.mono' (hm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc f w ^ 2 = |f w| ^ 2 := (sq_abs _).symm
    _ ≤ (c * (1 + ‖w‖) ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h0 w) 2
    _ = c ^ 2 * (1 + ‖w‖) ^ (2 * m) := by rw [mul_pow, ← pow_mul, mul_comm m 2]
    _ ≤ c ^ 2 * (2 ^ (2 * m) * (1 + ‖w‖ ^ (2 * m))) :=
        mul_le_mul_of_nonneg_left (hpow2 ‖w‖ (2 * m) (norm_nonneg _)) (sq_nonneg c)
    _ ≤ c ^ 2 * (2 ^ (2 * m) * (2 + (∑ i : ι, ‖w.1 i‖ ^ (2 * m)) + ∑ j : κ, ‖w.2 j‖ ^ (2 * m))) := by
        have := hw_le w
        have hc2 : 0 ≤ c ^ 2 * 2 ^ (2 * m) := by positivity
        nlinarith
    _ = c ^ 2 * 2 ^ (2 * m) * (2 + (∑ i : ι, ‖w.1 i‖ ^ (2 * m)) + ∑ j : κ, ‖w.2 j‖ ^ (2 * m)) := by ring

/-- `Y(w, g) = (o w).Φ (X(w, g))` is in `L²(PA)` under `ObsNormA`, `RowMom`, and `Φ(0) ∈ L²(PW)`. -/
lemma memLp_Φ_ann (PL : Measure EL) (PR : Measure ER)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (F : IIDFam Q FL FR Λ N) {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ}
    (hN : ObsNormA o Q aL aR cζ q) (h0 : MemLp (fun w => (o w).Φ 0) 2 (PW ι κ PL PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2))) 2 (PA ι κ PL PR N) := by
  have sec : Measurable fun p : W × (Fin (N + 1) → ℝ) => (s, p) := measurable_prodMk_left
  have hYm : Measurable fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2)) :=
    (meas_ΦJ ho F).comp sec
  refine (memLp_two_iff_integrable_sq hYm.aestronglyMeasurable).2 ?_
  have h0sq : Integrable (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ 0 ^ 2) (PA ι κ PL PR N) :=
    h0.integrable_sq.comp_fst (gaussPi (N + 1))
  have hV := (V_ann PL PR F h (q + 1) hs).1
  have hdom : Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      2 * (o p.1).Φ 0 ^ 2 + 2 * cζ ^ 2 * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * (q + 1)))
      (PA ι κ PL PR N) :=
    (h0sq.const_mul 2).add (hV.const_mul (2 * cζ ^ 2))
  refine hdom.mono' (hYm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  set x := (F.m p.1).X (θs s p.2)
  have hdiff : |(o p.1).Φ x - (o p.1).Φ 0| ≤ cζ * Vw Q aL aR p.1 x ^ (q + 1) := by
    have hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(o p.1).gΦ (t • x)‖ ≤ cζ * Q.s⁻¹ * Vw Q aL aR p.1 x ^ q := by
      intro t ht
      have hs0 := Q.s_pos
      refine (hN.hg p.1 (t • x)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine pow_le_pow_left₀ (zero_le_one.trans (one_le_Vw aL aR _ _)) ?_ q
      simp only [Vw, norm_smul, Real.norm_of_nonneg ht.1]
      have : t * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      have := div_le_div_of_nonneg_right this Q.s_pos.le
      linarith
    have hftc : (o p.1).Φ x - (o p.1).Φ 0 = ∫ t in (0 : ℝ)..1, ⟪(o p.1).gΦ (t • x), x⟫ := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => (o p.1).Φ (u • x)) ⟪(o p.1).gΦ (t • x), x⟫ t := fun t _ => by
        have h1 : HasDerivAt (fun u : ℝ => u • x) x t := by simpa using (hasDerivAt_id t).smul_const x
        have h2 := ((o p.1).hΦ (t • x)).comp_hasDerivAt t h1
        simpa [Function.comp_def, innerSL_apply_apply] using h2
      have hc : Continuous (fun t : ℝ => ⟪(o p.1).gΦ (t • x), x⟫) :=
        ((o p.1).hgΦ.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)).symm
    rw [hftc]
    have h1 : |∫ t in (0 : ℝ)..1, ⟪(o p.1).gΦ (t • x), x⟫| ≤
        ∫ t in (0 : ℝ)..1, cζ * Q.s⁻¹ * Vw Q aL aR p.1 x ^ q * ‖x‖ := by
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      have hc : Continuous (fun t : ℝ => |⟪(o p.1).gΦ (t • x), x⟫|) :=
        (((o p.1).hgΦ.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const).abs
      refine intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => ?_
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgrad t ht) (norm_nonneg _))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h1
    refine h1.trans ?_
    have hVx : ‖x‖ / Q.s ≤ Vw Q aL aR p.1 x := by
      simp only [Vw]; linarith [Real.sqrt_nonneg (RS aL aR p.1)]
    calc cζ * Q.s⁻¹ * Vw Q aL aR p.1 x ^ q * ‖x‖
        = cζ * (Vw Q aL aR p.1 x ^ q * (‖x‖ / Q.s)) := by rw [div_eq_mul_inv]; ring
      _ ≤ cζ * (Vw Q aL aR p.1 x ^ q * Vw Q aL aR p.1 x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVx
            (pow_nonneg (zero_le_one.trans (one_le_Vw aL aR _ _)) _)) hcζ
      _ = cζ * Vw Q aL aR p.1 x ^ (q + 1) := by rw [pow_succ]
  have habs : |(o p.1).Φ x| ≤ |(o p.1).Φ 0| + cζ * Vw Q aL aR p.1 x ^ (q + 1) := by
    have := abs_sub_abs_le_abs_sub ((o p.1).Φ x) ((o p.1).Φ 0)
    linarith
  have hsq1 : (o p.1).Φ x ^ 2 ≤ (|(o p.1).Φ 0| + cζ * Vw Q aL aR p.1 x ^ (q + 1)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq2 : (|(o p.1).Φ 0| + cζ * Vw Q aL aR p.1 x ^ (q + 1)) ^ 2 ≤
      2 * (o p.1).Φ 0 ^ 2 + 2 * cζ ^ 2 * Vw Q aL aR p.1 x ^ (2 * (q + 1)) := by
    have hpow : (cζ * Vw Q aL aR p.1 x ^ (q + 1)) ^ 2 = cζ ^ 2 * Vw Q aL aR p.1 x ^ (2 * (q + 1)) := by
      rw [mul_pow, ← pow_mul, mul_comm (q + 1) 2]
    nlinarith [sq_nonneg (|(o p.1).Φ 0| - cζ * Vw Q aL aR p.1 x ^ (q + 1)), sq_abs ((o p.1).Φ 0), hpow]
  exact hsq1.trans hsq2

/-- **`cor:obs-smooth`, variance**, for arbitrary row-input laws satisfying `HasPoincare`. -/
theorem obs_smooth_var_ann_poincare (PL : Measure EL) (PR : Measure ER)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {CL CR : ℝ} (hPL : HasPoincare PL CL) (hPR : HasPoincare PR CR)
    (F : IIDFam Q FL FR Λ N) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ}
    (hN : ObsNormA o Q aL aR cζ q) (hW : ObsW o Q aL aR cζ q)
    (h0 : MemLp (fun w => (o w).Φ 0) 2 (PW ι κ PL PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2))) 2 (PA ι κ PL PR N) ∧
      variance (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2))) (PA ι κ PL PR N) ≤
        KSVAP PL PR F aL aR cζ Cξ CL CR q / nR := by
  have hn := nR_pos Q
  have sec : Measurable fun p : W × (Fin (N + 1) → ℝ) => (s, p) := measurable_prodMk_left
  have hYm : Measurable fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2)) :=
    (meas_ΦJ ho F).comp sec
  have hYLp := memLp_Φ_ann PL PR F h ho hcζ hN h0 hs
  have hYi : Integrable (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2))) (PA ι κ PL PR N) :=
    hYLp.integrable one_le_two
  have hC0 : 0 ≤ max CL CR := le_trans hPL.hC (le_max_left _ _)
  have A := evar_g_ann_gen PL PR F h hcζ hN hs
  have B : ∫⁻ g, evariance (fun w : W => (o w).Φ ((F.m w).X (θs s g))) (PW ι κ PL PR) ∂(gaussPi (N + 1)) ≤
      ENNReal.ofReal (max CL CR * (cW Q cζ Cξ * MV PL PR F aL aR q)) := by
    rw [ENNReal.ofReal_mul hC0]
    refine le_trans ?_ (mul_le_mul_right (ofReal_int_V_gen PL PR F h q hs (cW_nonneg Q cζ Cξ)) _)
    rw [lintegral_prod_symm _ (meas_V_gen PL PR F h s q _).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ES.ae_memLp_slice hYLp] with g hg
    exact row_poincare_gen PL PR hPL hPR (contDiff_ζw F hL hR hW.hC1 (θs s g)) hg
      (rowNormSq_V F hL hR hN hW (θs s g))
  refine var_of_evar hYm (mul_nonneg (div_nonneg (KVg_nonneg F cζ) hn.le) (MV_nonneg_gen PL PR F h _))
    (mul_nonneg hC0 (mul_nonneg (cW_nonneg Q cζ Cξ) (MV_nonneg_gen PL PR F h _))) A B
    (evar_prod_le (PW ι κ PL PR) (gaussPi (N + 1)) hYm hYi
      fun w => (memLp_Φ_g F o s w).integrable (by norm_num)) ?_
  rw [KSVAP, cW]; ring

/-- **`cor:obs-smooth`, last display**, for arbitrary row-input laws satisfying `HasPoincare`. -/
theorem obs_smooth_prob_poincare [Nonempty K] [Nonempty ι] [Nonempty κ]
    (PL : Measure EL) (PR : Measure ER) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {CL CR : ℝ} (hPL : HasPoincare PL CL) (hPR : HasPoincare PR CR)
    (F : IIDFam Q FL FR Λ N) (fp : PopFP F.C₀ Q FL FR PL PR) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ}
    (hN : ObsNormA o Q aL aR cζ q) (hW : ObsW o Q aL aR cζ q)
    (h0 : MemLp (fun w => (o w).Φ 0) 2 (PW ι κ PL PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    (PA ι κ PL PR N) {p | (KSA PL PR F aL aR cζ q + t) / Q.s ≤ |(o p.1).Φ ((F.m p.1).X (θs s p.2)) -
        ∫ p, (o p.1).Φ ((F.m p.1).X (θs 0 p.2)) ∂(PA ι κ PL PR N)|} ≤
      ENNReal.ofReal (KSVAP PL PR F aL aR cζ Cξ CL CR q / t ^ 2) := by
  have hs0 := Q.s_pos
  have hmean := obs_smooth_ann PL PR F fp h ho hcζ hN (h0.integrable one_le_two) hs
  obtain ⟨hLp, hvar⟩ := obs_smooth_var_ann_poincare PL PR hPL hPR F hL hR h ho hcζ hN hW h0 hs
  set Y : W × (Fin (N + 1) → ℝ) → ℝ := fun p => (o p.1).Φ ((F.m p.1).X (θs s p.2))
  set m0 := ∫ p, (o p.1).Φ ((F.m p.1).X (θs 0 p.2)) ∂(PA ι κ PL PR N)
  refine (measure_mono fun p hp => ?_).trans
    ((meas_ge_le_variance_div_sq hLp (div_pos ht hs0)).trans (ENNReal.ofReal_le_ofReal ?_))
  · show t / Q.s ≤ |Y p - ∫ p, Y p ∂(PA ι κ PL PR N)|
    have hp' : (KSA PL PR F aL aR cζ q + t) / Q.s ≤ |Y p - m0| := hp
    have h3 := abs_sub_le (Y p) (∫ p, Y p ∂(PA ι κ PL PR N)) m0
    rw [add_div] at hp'
    linarith
  · rw [div_pow, Q.s_sq]
    have hn := nR_pos Q
    refine (div_le_div_of_nonneg_right hvar (by positivity)).trans (le_of_eq ?_)
    field_simp

end ObsSmoothGen

/-! ### `PopSol.obs_smooth_paper_poincare` (uniform-in-`n` `cor:obs-smooth` for non-Gaussian laws) -/

section SeqPoincare

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ι₀ κ₀ : Type*} [Fintype ι₀] [Fintype κ₀] [DecidableEq ι₀] [DecidableEq κ₀]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
  [MeasurableSpace EL] [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER]
  [MeasurableSpace ER] [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {Q : Consts ι₀ κ₀} {FL : RowSide EL K} {FR : RowSide ER K}
  {PL : Measure EL} {PR : Measure ER} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)] [∀ n, DecidableEq (b n)]
  [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]

/-- **`cor:obs-smooth` at the population fixed point, for arbitrary row-input laws satisfying
`HasPoincare` and finite polynomial moments** (generalising `PopSol.obs_smooth_paper` beyond
Gaussian row inputs). -/
theorem PopSol.obs_smooth_paper_poincare (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {CL CR : ℝ} (hPL : HasPoincare PL CL) (hPR : HasPoincare PR CR)
    (mL : ∀ k : ℕ, Integrable (fun ξ => ‖ξ‖ ^ k) PL)
    (mR : ∀ k : ℕ, Integrable (fun ς => ‖ς‖ ^ k) PR)
    {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ) (Qn : ∀ n, Consts (a n) (b n))
    (hs : ∀ n, SameScalars (Qn n) Q) (x : EL) (y : ER) {cζ : ℝ} (hcζ : 0 ≤ cζ) (q : ℕ) :
    ∃ C : ℝ, ∀ n (o : (a n → EL) × (b n → ER) → Frozen.Obs (EuclideanSpace ℝ ((a n ⊕ b n) × K))), MeasObs o →
      ObsNormA o (Qn n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q →
      (∃ (c : ℝ) (m : ℕ), ∀ w, |(o w).Φ 0| ≤ c * (1 + ‖w‖) ^ m) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2)) ∂(PA (a n) (b n) PL PR _) -
          ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS 0 p.2))
            ∂(PA (a n) (b n) PL PR _)| ≤ C / Real.sqrt (Fintype.card (a n)) ∧
        (ObsW o (Qn n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q →
          MemLp (fun p : ((a n → EL) × (b n → ER)) × (Fin (NC (a n) (b n) K + 1) → ℝ) =>
            (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))) 2 (PA (a n) (b n) PL PR _) ∧
          variance (fun p : ((a n → EL) × (b n → ER)) × (Fin (NC (a n) (b n) K + 1) → ℝ) =>
            (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))) (PA (a n) (b n) PL PR _) ≤
              C / Fintype.card (a n) ∧
          ∀ t : ℝ, 0 < t → (PA (a n) (b n) PL PR _) {p | (C + t) / Real.sqrt (Fintype.card (a n)) ≤
            |(o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2)) -
              ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS 0 p.2))
                ∂(PA (a n) (b n) PL PR _)|} ≤ ENNReal.ofReal (C / t ^ 2)) := by
  have hL' := hL.withT S.tL
  have hR' := hR.withT S.tR
  have hm := rowMom_of_mom PL PR hL' hR' mL mR
  set A := KSA PL PR (S.seqFam H Qn hs x y 0) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  set B := KSVAP PL PR (S.seqFam H Qn hs x y 0) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ Cξ CL CR q
  refine ⟨max A B, fun n o ho hN ⟨c, m, h0⟩ s hs' => ?_⟩
  have hn := nR_pos (Qn n)
  have hsn := (Qn n).s_pos
  have eA := KSA_congr (seqFam_same S H Qn hs x y n) PL PR (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  have eB := KSVAP_congr (seqFam_same S H Qn hs x y n) PL PR (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ Cξ CL CR q
  have mz : Measurable fun w : (a n → EL) × (b n → ER) => (o w).Φ 0 :=
    ho.mΦ.comp (measurable_id.prodMk measurable_const)
  have h0Lp := memLp_zero_of_mom PL PR mL mR mz h0
  have fp := (S.transfer (Qn n) (hs n)).popFP (H.transfer (hs n)) (fun _ : a n => x) (fun _ : b n => y)
  refine ⟨?_, fun hW => ?_⟩
  · have h := obs_smooth_ann PL PR (S.seqFam H Qn hs x y n) fp hm ho hcζ hN (h0Lp.integrable one_le_two) hs'
    rw [eA] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) hsn.le)
  · obtain ⟨h1, h2⟩ := obs_smooth_var_ann_poincare PL PR hPL hPR (S.seqFam H Qn hs x y n) hL' hR' hm ho hcζ hN hW
      h0Lp hs'
    rw [eB] at h2
    refine ⟨h1, h2.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn.le), fun t ht => ?_⟩
    have h3 := obs_smooth_prob_poincare PL PR hPL hPR (S.seqFam H Qn hs x y n) fp hL' hR' hm ho hcζ hN hW h0Lp hs' ht
    rw [eA, eB] at h3
    refine (measure_mono fun p hp => ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))))
    have hp' : (max A B + t) / Real.sqrt (Fintype.card (a n)) ≤ _ := hp
    refine le_trans ?_ hp'
    exact div_le_div_of_nonneg_right (add_le_add (le_max_left _ _) le_rfl) hsn.le

end SeqPoincare

end FrozenCGMT.Annealed
