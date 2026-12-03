/-
**Smoothing a pseudo-Lipschitz row function.** For `|φ(a) − φ(b)| ≤ L(β + |a| + |b|)|a − b|` (`IsPLip φ L β`) and
`0 < δ ≤ 1`, the mollification `φ_δ = ρ_δ ⋆ φ` satisfies `|φ_δ(a) − φ(a)| ≤ Lδ(β + 1 + 2|a|)` (`molF_approxP`) and
is a `RowFn2` with `‖∇φ_δ(a)‖ ≤ L(β + 3) + 2L|a|` and `‖∇²φ_δ(a)‖ ≤ c_k L(β + 3)/δ + (2c_k L/δ)|a|`
(`mollifyP`). With `β = 1 + |ξ_i|` this is the class `|φ(a,b) − φ(a',b)| ≤ C(1+|a|+|a'|+|b|)|a − a'|` of
`thm:obs-w2`(iii).
-/
import FrozenCGMT.W2.RowFam

open MeasureTheory Module ContinuousLinearMap
open scoped Convolution

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Bridge

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

/-- `|φ(a) − φ(b)| ≤ L(β + |a| + |b|)|a − b|`. -/
def IsPLip (φ : EK → ℝ) (L β : ℝ) : Prop := ∀ a b, |φ a - φ b| ≤ L * (β + ‖a‖ + ‖b‖) * ‖a - b‖

variable {δ : ℝ}

lemma IsPLip.cont {φ : EK → ℝ} {L β : ℝ} (hL0 : 0 ≤ L) (hβ : 0 ≤ β) (h : IsPLip φ L β) : Continuous φ := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  have hlip : LipschitzOnWith (L * (β + 2 * (‖a‖ + 1))).toNNReal φ (Metric.ball a 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
      have hx' : ‖x‖ ≤ ‖a‖ + 1 := by
        have := norm_le_norm_add_norm_sub' x a; rw [Metric.mem_ball, dist_eq_norm] at hx; linarith
      have hy' : ‖y‖ ≤ ‖a‖ + 1 := by
        have := norm_le_norm_add_norm_sub' y a; rw [Metric.mem_ball, dist_eq_norm] at hy; linarith
      refine (h x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left (by linarith) hL0
  exact (hlip.continuousOn.continuousAt (Metric.ball_mem_nhds a one_pos))

lemma molF_intC {φ : EK → ℝ} (hδ : 0 < δ) (hc : Continuous φ) (a : EK) :
    Integrable (fun t => rhoD δ t * φ (a - t)) := by
  have := (hcs_rhoD (K := K) hδ).convolutionExists_left (lsmul ℝ ℝ) (μ := (volume : Measure EK))
    (contDiff_rhoD (n := 0)).continuous hc.locallyIntegrable a
  exact this

lemma molD_intC {φ : EK → ℝ} (hδ : 0 < δ) (hc : Continuous φ) (a : EK) :
    Integrable (fun t => (lsmul ℝ ℝ).precompL EK (fderiv ℝ (rhoD δ) t) (φ (a - t))) := by
  have := ((hcs_rhoD (K := K) hδ).fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL EK)
    (μ := (volume : Measure EK)) ((contDiff_rhoD (n := 1)).continuous_fderiv one_ne_zero)
    hc.locallyIntegrable a
  exact this

lemma hasFDerivAt_molFC {φ : EK → ℝ} (hδ : 0 < δ) (hc : Continuous φ) (a : EK) :
    HasFDerivAt (molF φ δ) (molD φ δ a) a :=
  (hcs_rhoD hδ).hasFDerivAt_convolution_left (lsmul ℝ ℝ) (contDiff_rhoD (n := 1)) hc.locallyIntegrable a

lemma contDiff_molFC {φ : EK → ℝ} (hδ : 0 < δ) (hc : Continuous φ) {n : ℕ∞} : ContDiff ℝ n (molF φ δ) :=
  (hcs_rhoD hδ).contDiff_convolution_left (lsmul ℝ ℝ) contDiff_rhoD hc.locallyIntegrable

lemma fderiv_rhoD_supp (hδ : 0 < δ) {t : EK} (h : fderiv ℝ (rhoD (K := K) δ) t ≠ 0) : ‖t‖ ≤ δ := by
  have h1 : t ∈ tsupport (rhoD (K := K) δ) := support_fderiv_subset ℝ h
  have h2 : tsupport (rhoD (K := K) δ) ⊆ Metric.closedBall 0 δ :=
    closure_minimal (fun z hz => by
      have := rhoD_supp hδ hz
      simpa [Metric.mem_closedBall, dist_zero_right] using this.le) Metric.isClosed_closedBall
  simpa [Metric.mem_closedBall, dist_zero_right] using h2 h1

/-- `|φ_δ − φ| ≤ Lδ(β + 2|a| + δ)`. -/
lemma molF_approxP {φ : EK → ℝ} {L β : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hβ : 0 ≤ β) (hL : IsPLip φ L β) (a : EK) :
    |molF φ δ a - φ a| ≤ L * δ * (β + 2 * ‖a‖ + δ) := by
  have hc := hL.cont hL0 hβ
  have e : φ a = ∫ t : EK, rhoD δ t * φ a := by
    rw [integral_mul_const, integral_rhoD hδ, one_mul]
  rw [molF_eq, e, ← integral_sub (molF_intC hδ hc a) ((rhoD_int hδ).mul_const _)]
  have hb : ∀ t, |rhoD δ t * φ (a - t) - rhoD δ t * φ a| ≤ rhoD δ t * (L * δ * (β + 2 * ‖a‖ + δ)) :=
    fun t => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (rhoD_nonneg hδ t)]
      by_cases h0 : rhoD δ t = 0
      · simp [h0]
      refine mul_le_mul_of_nonneg_left ?_ (rhoD_nonneg hδ t)
      have hs := (rhoD_supp hδ h0).le
      have h1 : ‖a - t‖ ≤ ‖a‖ + δ := (norm_sub_le _ _).trans (by linarith)
      calc |φ (a - t) - φ a| ≤ L * (β + ‖a - t‖ + ‖a‖) * ‖a - t - a‖ := hL _ _
        _ = L * (β + ‖a - t‖ + ‖a‖) * ‖t‖ := by rw [sub_sub_cancel_left, norm_neg]
        _ ≤ L * (β + 2 * ‖a‖ + δ) * δ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hL0) hs (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((molF_intC hδ hc a).sub ((rhoD_int hδ).mul_const _)).abs
    ((rhoD_int hδ).mul_const _) hb).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_rhoD hδ, one_mul]

/-- `|φ_δ(x) − φ_δ(y)| ≤ L(β + |x| + |y| + 2δ)|x − y|`. -/
lemma molF_plip {φ : EK → ℝ} {L β : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hβ : 0 ≤ β) (hL : IsPLip φ L β) (x y : EK) :
    |molF φ δ x - molF φ δ y| ≤ L * (β + ‖x‖ + ‖y‖ + 2 * δ) * ‖x - y‖ := by
  have hc := hL.cont hL0 hβ
  rw [molF_eq, molF_eq, ← integral_sub (molF_intC hδ hc x) (molF_intC hδ hc y)]
  have hb : ∀ t, |rhoD δ t * φ (x - t) - rhoD δ t * φ (y - t)| ≤
      rhoD δ t * (L * (β + ‖x‖ + ‖y‖ + 2 * δ) * ‖x - y‖) := fun t => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (rhoD_nonneg hδ t)]
    by_cases h0 : rhoD δ t = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (rhoD_nonneg hδ t)
    have hs := (rhoD_supp hδ h0).le
    have h1 : ‖x - t‖ ≤ ‖x‖ + δ := (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖y - t‖ ≤ ‖y‖ + δ := (norm_sub_le _ _).trans (by linarith)
    refine (hL _ _).trans ?_
    rw [show x - t - (y - t) = x - y by abel]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hL0) (norm_nonneg _)
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((molF_intC hδ hc x).sub (molF_intC hδ hc y)).abs
    ((rhoD_int hδ).mul_const _) hb).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_rhoD hδ, one_mul]

/-- `‖∇φ_δ(x) − ∇φ_δ(y)‖ ≤ (c_k L/δ)(β + |x| + |y| + 2δ)|x − y|`. -/
lemma molD_plip {φ : EK → ℝ} {L β : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hβ : 0 ≤ β) (hL : IsPLip φ L β) (x y : EK) :
    ‖molD φ δ x - molD φ δ y‖ ≤ cK K * L / δ * (β + ‖x‖ + ‖y‖ + 2 * δ) * ‖x - y‖ := by
  have hc := hL.cont hL0 hβ
  simp only [molD, convolution_def]
  rw [← integral_sub (molD_intC hδ hc x) (molD_intC hδ hc y)]
  set D := L * (β + ‖x‖ + ‖y‖ + 2 * δ) * ‖x - y‖
  have hb : ∀ t, ‖(lsmul ℝ ℝ).precompL EK (fderiv ℝ (rhoD δ) t) (φ (x - t)) -
      (lsmul ℝ ℝ).precompL EK (fderiv ℝ (rhoD δ) t) (φ (y - t))‖ ≤
      ‖fderiv ℝ (rhoD (K := K) δ) t‖ * D := fun t => by
    rw [← map_sub]
    refine (precomp_norm_le _ _).trans ?_
    by_cases h0 : fderiv ℝ (rhoD (K := K) δ) t = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hs := fderiv_rhoD_supp hδ h0
    have h1 : ‖x - t‖ ≤ ‖x‖ + δ := (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖y - t‖ ≤ ‖y‖ + δ := (norm_sub_le _ _).trans (by linarith)
    refine (hL _ _).trans ?_
    rw [show x - t - (y - t) = x - y by abel]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hL0) (norm_nonneg _)
  have hD : 0 ≤ D := by positivity
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono ((molD_intC hδ hc x).sub (molD_intC hδ hc y)).norm
    ((integrable_fderiv_rhoD hδ).mul_const _) hb).trans ?_
  rw [integral_mul_const]
  calc (∫ z, ‖fderiv ℝ (rhoD (K := K) δ) z‖) * D ≤ cK K / δ * D :=
        mul_le_mul_of_nonneg_right (integral_fderiv_rhoD_le hδ) hD
    _ = _ := by simp only [D]; ring

lemma fderiv_molFC {φ : EK → ℝ} (hδ : 0 < δ) (hc : Continuous φ) : fderiv ℝ (molF φ δ) = molD φ δ :=
  funext fun a => (hasFDerivAt_molFC hδ hc a).fderiv

/-- **The mollified pseudo-Lipschitz row function** (`δ ≤ 1`). -/
noncomputable def mollifyP (φ : EK → ℝ) {L β : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL0 : 0 ≤ L) (hβ : 0 ≤ β)
    (hL : IsPLip φ L β) : RowFn2 K where
  φ := molF φ δ
  gφ := molG φ δ
  hφ y := by
    refine (hasFDerivAt_molFC hδ (hL.cont hL0 hβ) y).congr_fderiv ?_
    ext v
    simp [molG, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  hgφ := by
    have h2 : ContDiff ℝ 2 (molF φ δ) := contDiff_molFC hδ (hL.cont hL0 hβ)
    have h1 : ContDiff ℝ 1 (fderiv ℝ (molF φ δ)) := h2.fderiv_right (by norm_num)
    rw [fderiv_molFC hδ (hL.cont hL0 hβ)] at h1
    exact (InnerProductSpace.toDual ℝ EK).symm.contDiff.comp h1
  g₁ := L * (β + 3)
  g₂ := 2 * L
  k₁ := cK K * L / δ * (β + 3)
  k₂ := 2 * (cK K * L / δ)
  hg₂ := by positivity
  hk₂ := by have := cK_nonneg (K := K); positivity
  hg y := by
    show ‖(InnerProductSpace.toDual ℝ EK).symm (molD φ δ y)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, ← fderiv_molFC hδ (hL.cont hL0 hβ)]
    have hC : 0 ≤ L * (β + 2 * ‖y‖ + 3) := by positivity
    refine (norm_fderiv_le_of_lip' ℝ hC ?_).trans (le_of_eq (by ring))
    filter_upwards [Metric.ball_mem_nhds y one_pos] with x hx
    rw [Real.norm_eq_abs]
    refine (molF_plip hδ hL0 hβ hL x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : ‖x‖ ≤ ‖y‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x y; rw [Metric.mem_ball, dist_eq_norm] at hx; linarith
    exact mul_le_mul_of_nonneg_left (by linarith) hL0
  hk y := by
    have hc0 := cK_nonneg (K := K)
    have hC : 0 ≤ cK K * L / δ * (β + 2 * ‖y‖ + 3) := by positivity
    refine (norm_fderiv_le_of_lip' ℝ hC ?_).trans (le_of_eq (by ring))
    filter_upwards [Metric.ball_mem_nhds y one_pos] with x hx
    show ‖(InnerProductSpace.toDual ℝ EK).symm (molD φ δ x) -
      (InnerProductSpace.toDual ℝ EK).symm (molD φ δ y)‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    refine (molD_plip hδ hL0 hβ hL x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : ‖x‖ ≤ ‖y‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x y; rw [Metric.mem_ball, dist_eq_norm] at hx; linarith
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma mollifyP_φ {φ : EK → ℝ} {L β : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL0 : 0 ≤ L) (hβ : 0 ≤ β) (hL : IsPLip φ L β) :
    (mollifyP φ hδ hδ1 hL0 hβ hL).φ = molF φ δ := rfl

end FrozenCGMT.Bridge
