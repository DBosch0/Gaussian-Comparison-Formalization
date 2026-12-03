/-
**Smoothing.** A bounded `K`-Lipschitz `g : ℝ^k → ℝ` is within `η` (uniformly) of the row function
`ψ ⋆ g ∈ C^∞` (`ψ` a normed bump of radius `η/(K+1)`), whose Hessian is bounded by `M ∫‖D²ψ‖`
(`smoothRowFn`, `smoothRowFn_close`). So the row functions of `cor:rowlaw` (`RowFn`: `C²`, bounded Hessian) are
uniformly dense in the bounded Lipschitz functions.
-/
import FrozenCGMT.W2.ConvP
import FrozenCGMT.Frozen.RowObs

open MeasureTheory Filter Topology Set Convolution

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.W2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ℝι" => EuclideanSpace ℝ ι

/-- `‖(F ⋆ g)(x)‖ ≤ ‖L‖ M ∫ ‖F‖` for bounded `g`. -/
lemma norm_conv_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] {F : ℝι → E₁} (hF : Continuous F) (hcF : HasCompactSupport F)
    (L : E₁ →L[ℝ] ℝ →L[ℝ] E₂) {g : ℝι → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) (x : ℝι) :
    ‖(F ⋆[L, volume] g) x‖ ≤ ‖L‖ * M * ∫ t, ‖F t‖ := by
  rw [convolution_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hF.norm.integrable_of_hasCompactSupport hcF.norm).const_mul _)
    (ae_of_all _ fun t => ?_)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  calc ‖L (F t) (g (x - t))‖ ≤ ‖L‖ * ‖F t‖ * ‖g (x - t)‖ := L.le_opNorm₂ _ _
    _ ≤ ‖L‖ * ‖F t‖ * M := by
        rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
    _ = ‖L‖ * M * ‖F t‖ := by ring

variable {g : EuclideanSpace ℝ ι → ℝ} {M : ℝ}

/-- Scalar multiplication and the two derivative couplings. -/
noncomputable abbrev Ls : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
noncomputable abbrev L1 : (ℝι →L[ℝ] ℝ) →L[ℝ] ℝ →L[ℝ] (ℝι →L[ℝ] ℝ) := Ls.precompL ℝι
noncomputable abbrev L2 : (ℝι →L[ℝ] ℝι →L[ℝ] ℝ) →L[ℝ] ℝ →L[ℝ] (ℝι →L[ℝ] ℝι →L[ℝ] ℝ) :=
  (L1 (ι := ι)).precompL ℝι

/-- The smoothed function `ψ ⋆ g`. -/
noncomputable def smooth (bp : ContDiffBump (0 : ℝι)) (g : ℝι → ℝ) : ℝι → ℝ :=
  bp.normed volume ⋆[Ls, volume] g

section
variable (bp : ContDiffBump (0 : EuclideanSpace ℝ ι))

lemma contDiff_smooth (hg : Continuous g) : ContDiff ℝ (⊤ : ℕ∞) (smooth bp g) := by
  unfold smooth
  exact bp.hasCompactSupport_normed.contDiff_convolution_left _ bp.contDiff_normed hg.locallyIntegrable

lemma fderiv_smooth (hg : Continuous g) :
    fderiv ℝ (smooth bp g) = fderiv ℝ (bp.normed volume) ⋆[L1, volume] g := by
  funext x
  unfold smooth
  exact (bp.hasCompactSupport_normed.hasFDerivAt_convolution_left _ (bp.contDiff_normed (n := 1))
    hg.locallyIntegrable x).fderiv

lemma contDiff_fderiv_normed : ContDiff ℝ 1 (fderiv ℝ (bp.normed (volume : Measure ℝι))) :=
  (bp.contDiff_normed (n := (⊤ : ℕ∞))).fderiv_right (by simp)

lemma fderiv2_smooth (hg : Continuous g) (x : ℝι) :
    fderiv ℝ (fderiv ℝ (smooth bp g)) x =
      (fderiv ℝ (fderiv ℝ (bp.normed volume)) ⋆[L2, volume] g) x := by
  rw [fderiv_smooth bp hg]
  exact ((bp.hasCompactSupport_normed.fderiv ℝ).hasFDerivAt_convolution_left _ (contDiff_fderiv_normed bp)
    hg.locallyIntegrable x).fderiv

/-- The Hessian bound. -/
noncomputable def hessB (bp : ContDiffBump (0 : ℝι)) (M : ℝ) : ℝ :=
  ‖L2 (ι := ι)‖ * M * ∫ t, ‖fderiv ℝ (fderiv ℝ (bp.normed (volume : Measure ℝι))) t‖

lemma norm_fderiv2_smooth_le (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) (x : ℝι) :
    ‖fderiv ℝ (fderiv ℝ (smooth bp g)) x‖ ≤ hessB bp M := by
  rw [fderiv2_smooth bp hg]
  have h2 : Continuous (fderiv ℝ (fderiv ℝ (bp.normed (volume : Measure ℝι)))) :=
    (contDiff_fderiv_normed bp).continuous_fderiv (by simp)
  exact norm_conv_le h2 ((bp.hasCompactSupport_normed.fderiv ℝ).fderiv ℝ) _ hM x

/-- `|ψ ⋆ g − g| ≤ K r` for `K`-Lipschitz `g` and a bump of radius `r`. -/
lemma smooth_close {Kl : NNReal} (hg : LipschitzWith Kl g) (x : ℝι) :
    |smooth bp g x - g x| ≤ Kl * bp.rOut := by
  have := bp.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := Kl * bp.rOut)
    hg.continuous.aestronglyMeasurable fun y hy => by
      refine (hg.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hy).le Kl.2)
  rwa [Real.dist_eq] at this

end

/-! ### Gradient vectors -/

/-- `ℓ ↦ Σ_a ℓ(e_a) e_a`, the Riesz map. -/
noncomputable def riesz : (ℝι →L[ℝ] ℝ) →L[ℝ] ℝι :=
  ∑ a, (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1:ℝ) : ℝι)).smulRight
    (EuclideanSpace.single a (1:ℝ) : ℝι)

lemma inner_riesz (l : ℝι →L[ℝ] ℝ) (v : ℝι) : inner ℝ (riesz l) v = l v := by
  have hv : v = ∑ a, v a • EuclideanSpace.single a (1:ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
    simp
  simp only [riesz, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.apply_apply, sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left,
    map_one, one_mul]
  conv_rhs => rw [hv]
  simp [map_sum, map_smul, mul_comm]

lemma norm_riesz_le : ‖riesz (ι := ι)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun l => ?_
  have h := inner_riesz l (riesz l)
  rw [real_inner_self_eq_norm_sq] at h
  have h2 : l (riesz l) ≤ ‖l‖ * ‖riesz l‖ := (le_abs_self _).trans (l.le_opNorm _)
  rw [one_mul]
  rcases eq_or_lt_of_le (norm_nonneg (riesz l)) with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-- The gradient `∇(ψ ⋆ g)` as a vector. -/
noncomputable def sgrad (bp : ContDiffBump (0 : ℝι)) (g : ℝι → ℝ) (y : ℝι) : ℝι :=
  riesz (fderiv ℝ (smooth bp g) y)

/-- `ψ ⋆ g` as a row function of `cor:rowlaw`. -/
noncomputable def smoothRowFn (bp : ContDiffBump (0 : ℝι)) (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    Bridge.RowFn ι where
  φ := smooth bp g
  gφ := sgrad bp g
  hφ y := by
    have hd := ((contDiff_smooth bp hg).differentiable (by simp) y).hasFDerivAt
    convert hd using 1
    ext v
    simp only [innerSL_apply_apply, sgrad, inner_riesz]
  hgφ := (riesz.contDiff.comp ((contDiff_smooth bp hg).fderiv_right (m := 1) (by simp)) :)
  h₁ := ‖sgrad bp g 0‖
  h₂ := hessB bp M
  hb1 := le_rfl
  hb2 y := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (smooth bp g)) y :=
      ((contDiff_smooth bp hg).fderiv_right (m := 1) (by simp)).differentiable (by simp) y
    have e : fderiv ℝ (sgrad bp g) y = riesz.comp (fderiv ℝ (fderiv ℝ (smooth bp g)) y) :=
      (riesz.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    rw [e]
    calc ‖riesz.comp (fderiv ℝ (fderiv ℝ (smooth bp g)) y)‖ ≤
          ‖riesz (ι := ι)‖ * ‖fderiv ℝ (fderiv ℝ (smooth bp g)) y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * hessB bp M :=
          mul_le_mul norm_riesz_le (norm_fderiv2_smooth_le bp hg hM y) (norm_nonneg _) zero_le_one
      _ = hessB bp M := one_mul _

lemma smoothRowFn_φ (bp : ContDiffBump (0 : ℝι)) (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    (smoothRowFn bp hg hM).φ = smooth bp g := rfl

/-- **Bounded Lipschitz functions are uniform limits of row functions.** -/
theorem exists_rowFn_close {Kl : NNReal} (hg : LipschitzWith Kl g) (hM : ∀ x, |g x| ≤ M) {η : ℝ}
    (hη : 0 < η) : ∃ F : Bridge.RowFn ι, ∀ x, |g x - F.φ x| ≤ η := by
  set r := η / (Kl + 1)
  have hr : 0 < r := by positivity
  let bp : ContDiffBump (0 : ℝι) := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨smoothRowFn bp hg.continuous hM, fun x => ?_⟩
  have h := smooth_close bp hg x
  rw [abs_sub_comm, smoothRowFn_φ]
  refine h.trans ?_
  show (Kl : ℝ) * r ≤ η
  have : (Kl : ℝ) * r ≤ (Kl + 1) * r := by nlinarith
  calc (Kl : ℝ) * r ≤ (Kl + 1) * r := this
    _ = η := by simp only [r]; field_simp

end FrozenCGMT.W2
