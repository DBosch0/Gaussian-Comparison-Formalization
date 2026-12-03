/-
**Smoothing a Lipschitz row function** (the first step of the `O(n^{-1/4})` case of `thm:obs-w2`(iii)).
For `φ : ℝ^k → ℝ` with `|φ(a) − φ(a')| ≤ L|a − a'|` and `0 < δ`, the mollification `φ_δ = ρ_δ ⋆ φ`
(`ρ_δ(z) = δ^{-k} ρ(z/δ)`, `ρ` a fixed smooth bump supported in the unit ball) is a `RowFn` with
`|φ_δ − φ| ≤ Lδ`, `‖∇φ_δ(0)‖ ≤ L` and `‖∇²φ_δ‖ ≤ c_k L/δ`, where `c_k = ∫‖∇ρ‖` (`mollify`).
-/
import FrozenCGMT.Frozen.RowObs
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Module ContinuousLinearMap
open scoped Convolution

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Bridge

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

/-- The fixed bump `ρ` (supported in the unit ball, `∫ρ = 1`). -/
noncomputable def bump1 : ContDiffBump (0 : EK) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def rho1 : EK → ℝ := (bump1 (K := K)).normed volume

/-- `ρ_δ(z) = δ^{-k} ρ(z/δ)`. -/
noncomputable def rhoD (δ : ℝ) (z : EK) : ℝ := (δ ^ finrank ℝ EK)⁻¹ * rho1 (δ⁻¹ • z)

/-- `c_k = ∫‖∇ρ‖`. -/
noncomputable def cK (K : Type*) [Fintype K] [DecidableEq K] : ℝ :=
  ∫ z, ‖fderiv ℝ (rho1 (K := K)) z‖

lemma contDiff_rho1 {n : ℕ∞} : ContDiff ℝ n (rho1 (K := K)) := ContDiffBump.contDiff_normed _
lemma hcs_rho1 : HasCompactSupport (rho1 (K := K)) := ContDiffBump.hasCompactSupport_normed _
lemma rho1_nonneg (z : EK) : 0 ≤ rho1 z := ContDiffBump.nonneg_normed _ z
lemma integral_rho1 : ∫ z, rho1 (K := K) z = 1 := ContDiffBump.integral_normed _
lemma rho1_supp {z : EK} (h : rho1 z ≠ 0) : ‖z‖ < 1 := by
  have : z ∈ Function.support (rho1 (K := K)) := h
  rw [rho1, ContDiffBump.support_normed_eq] at this
  simpa [bump1] using this

lemma cK_nonneg : 0 ≤ cK K := integral_nonneg fun _ => norm_nonneg _

variable {δ : ℝ}

lemma contDiff_rhoD {n : ℕ∞} : ContDiff ℝ n (rhoD (K := K) δ) :=
  contDiff_const.mul (contDiff_rho1.comp (contDiff_const_smul _))

lemma hcs_rhoD (hδ : 0 < δ) : HasCompactSupport (rhoD (K := K) δ) :=
  (hcs_rho1.comp_smul (inv_ne_zero hδ.ne')).mul_left

lemma rhoD_nonneg (hδ : 0 < δ) (z : EK) : 0 ≤ rhoD δ z :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hδ.le _)) (rho1_nonneg _)

lemma rhoD_supp (hδ : 0 < δ) {z : EK} (h : rhoD δ z ≠ 0) : ‖z‖ < δ := by
  have h1 : rho1 (δ⁻¹ • z) ≠ 0 := fun h0 => h (by simp [rhoD, h0])
  have := rho1_supp h1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)] at this
  rwa [inv_mul_lt_iff₀ hδ, mul_one] at this

lemma integral_rhoD (hδ : 0 < δ) : ∫ z, rhoD (K := K) δ z = 1 := by
  unfold rhoD
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ hδ.le, integral_rho1,
    smul_eq_mul, mul_one, inv_mul_cancel₀ (pow_pos hδ _).ne']

lemma fderiv_rhoD (z : EK) : fderiv ℝ (rhoD (K := K) δ) z =
    (δ ^ finrank ℝ EK)⁻¹ • ((fderiv ℝ rho1 (δ⁻¹ • z)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ EK)) := by
  have h1 : HasFDerivAt (fun z : EK => δ⁻¹ • z) (δ⁻¹ • ContinuousLinearMap.id ℝ EK) z :=
    (hasFDerivAt_id z).const_smul δ⁻¹
  have h2 := ((contDiff_rho1 (n := 1)).differentiable one_ne_zero (δ⁻¹ • z)).hasFDerivAt.comp z h1
  exact (h2.const_mul _).fderiv

lemma norm_fderiv_rhoD_le (hδ : 0 < δ) (z : EK) : ‖fderiv ℝ (rhoD (K := K) δ) z‖ ≤
    (δ ^ finrank ℝ EK)⁻¹ * δ⁻¹ * ‖fderiv ℝ rho1 (δ⁻¹ • z)‖ := by
  rw [fderiv_rhoD, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos hδ _)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_nonneg hδ.le _))
  refine (opNorm_comp_le _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]
  exact (mul_le_mul_of_nonneg_left (norm_id_le) (inv_nonneg.2 hδ.le)).trans (by rw [mul_one])

lemma continuous_fderiv_rho1 : Continuous (fun z => fderiv ℝ (rho1 (K := K)) z) :=
  (contDiff_rho1 (n := 1)).continuous_fderiv one_ne_zero

lemma integrable_fderiv_rho1 : Integrable (fun z => ‖fderiv ℝ (rho1 (K := K)) z‖) := by
  have h : HasCompactSupport (fun z => fderiv ℝ (rho1 (K := K)) z) := hcs_rho1.fderiv ℝ
  exact (continuous_fderiv_rho1.norm).integrable_of_hasCompactSupport h.norm

lemma integral_fderiv_rhoD_le (hδ : 0 < δ) :
    ∫ z, ‖fderiv ℝ (rhoD (K := K) δ) z‖ ≤ cK K / δ := by
  have hi : Integrable (fun z : EK => (δ ^ finrank ℝ EK)⁻¹ * δ⁻¹ * ‖fderiv ℝ rho1 (δ⁻¹ • z)‖) :=
    ((integrable_fderiv_rho1 (K := K)).comp_smul (inv_ne_zero hδ.ne')).const_mul _
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi
    (Filter.Eventually.of_forall (norm_fderiv_rhoD_le hδ))).trans (le_of_eq ?_)
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z => ‖fderiv ℝ (rho1 (K := K)) z‖) hδ.le, smul_eq_mul, cK]
  have := (pow_pos hδ (finrank ℝ EK)).ne'
  field_simp

/-! ### The mollification -/

noncomputable def molF (φ : EK → ℝ) (δ : ℝ) : EK → ℝ := rhoD δ ⋆[lsmul ℝ ℝ, volume] φ

/-- `|φ(a) − φ(b)| ≤ L|a − b|`. -/
def IsLip (φ : EK → ℝ) (L : ℝ) : Prop := ∀ a b, |φ a - φ b| ≤ L * ‖a - b‖

lemma IsLip.cont {φ : EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hL : IsLip φ L) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun a b => by
    rw [Real.coe_toNNReal _ hL0, Real.dist_eq, dist_eq_norm]; exact hL a b).continuous

lemma molF_eq (φ : EK → ℝ) (a : EK) : molF φ δ a = ∫ t, rhoD δ t * φ (a - t) := by
  rw [molF, convolution_lsmul]; rfl

lemma molF_int {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) (a : EK) :
    Integrable (fun t => rhoD δ t * φ (a - t)) := by
  have := (hcs_rhoD (K := K) hδ).convolutionExists_left (lsmul ℝ ℝ) (μ := (volume : Measure EK))
    (contDiff_rhoD (n := 0)).continuous (hL.cont hL0).locallyIntegrable a
  exact this

lemma rhoD_int (hδ : 0 < δ) : Integrable (rhoD (K := K) δ) :=
  (contDiff_rhoD (n := 0)).continuous.integrable_of_hasCompactSupport (hcs_rhoD hδ)

/-- `|φ_δ − φ| ≤ Lδ`. -/
lemma molF_approx {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) (a : EK) :
    |molF φ δ a - φ a| ≤ L * δ := by
  have e : φ a = ∫ t : EK, rhoD δ t * φ a := by
    rw [integral_mul_const, integral_rhoD hδ, one_mul]
  rw [molF_eq, e, ← integral_sub (molF_int hδ hL0 hL a) ((rhoD_int hδ).mul_const _)]
  have hb : ∀ t, |rhoD δ t * φ (a - t) - rhoD δ t * φ a| ≤ rhoD δ t * (L * δ) := fun t => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (rhoD_nonneg hδ t)]
    by_cases h0 : rhoD δ t = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (rhoD_nonneg hδ t)
    have hs := rhoD_supp hδ h0
    calc |φ (a - t) - φ a| ≤ L * ‖a - t - a‖ := hL _ _
      _ = L * ‖t‖ := by rw [sub_sub_cancel_left, norm_neg]
      _ ≤ L * δ := mul_le_mul_of_nonneg_left hs.le hL0
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((molF_int hδ hL0 hL a).sub ((rhoD_int hδ).mul_const _)).abs
    ((rhoD_int hδ).mul_const _) hb).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_rhoD hδ, one_mul]


/-- `φ_δ` is `L`-Lipschitz. -/
lemma molF_lip {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) :
    IsLip (molF φ δ) L := fun a b => by
  rw [molF_eq, molF_eq, ← integral_sub (molF_int hδ hL0 hL a) (molF_int hδ hL0 hL b)]
  have hb : ∀ t, |rhoD δ t * φ (a - t) - rhoD δ t * φ (b - t)| ≤ rhoD δ t * (L * ‖a - b‖) :=
    fun t => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (rhoD_nonneg hδ t)]
      refine mul_le_mul_of_nonneg_left ((hL _ _).trans (le_of_eq ?_)) (rhoD_nonneg hδ t)
      congr 2; abel
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((molF_int hδ hL0 hL a).sub (molF_int hδ hL0 hL b)).abs
    ((rhoD_int hδ).mul_const _) hb).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_rhoD hδ, one_mul]

/-- The derivative `∇φ_δ = ∇ρ_δ ⋆ φ`. -/
noncomputable def molD (φ : EK → ℝ) (δ : ℝ) : EK → (EK →L[ℝ] ℝ) :=
  fderiv ℝ (rhoD δ) ⋆[(lsmul ℝ ℝ).precompL EK, volume] φ

lemma hasFDerivAt_molF {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) (a : EK) :
    HasFDerivAt (molF φ δ) (molD φ δ a) a :=
  (hcs_rhoD hδ).hasFDerivAt_convolution_left (lsmul ℝ ℝ) (contDiff_rhoD (n := 1))
    (hL.cont hL0).locallyIntegrable a

lemma contDiff_molF {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) {n : ℕ∞} :
    ContDiff ℝ n (molF φ δ) :=
  (hcs_rhoD hδ).contDiff_convolution_left (lsmul ℝ ℝ) contDiff_rhoD (hL.cont hL0).locallyIntegrable

lemma precomp_norm_le (A : EK →L[ℝ] ℝ) (y : ℝ) :
    ‖(lsmul ℝ ℝ).precompL EK A y‖ ≤ ‖A‖ * |y| := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [precompL_apply, lsmul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  have := A.le_opNorm v
  rw [Real.norm_eq_abs] at this
  nlinarith [abs_nonneg y, abs_nonneg (A v)]

lemma molD_int {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) (a : EK) :
    Integrable (fun t => (lsmul ℝ ℝ).precompL EK (fderiv ℝ (rhoD δ) t) (φ (a - t))) := by
  have := ((hcs_rhoD (K := K) hδ).fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL EK)
    (μ := (volume : Measure EK)) ((contDiff_rhoD (n := 1)).continuous_fderiv one_ne_zero)
    (hL.cont hL0).locallyIntegrable a
  exact this

lemma integrable_fderiv_rhoD (hδ : 0 < δ) : Integrable (fun z => ‖fderiv ℝ (rhoD (K := K) δ) z‖) := by
  have hc : Continuous (fun z => fderiv ℝ (rhoD (K := K) δ) z) :=
    (contDiff_rhoD (n := 1)).continuous_fderiv one_ne_zero
  have h : HasCompactSupport (fun z => fderiv ℝ (rhoD (K := K) δ) z) := (hcs_rhoD hδ).fderiv ℝ
  exact hc.norm.integrable_of_hasCompactSupport h.norm

/-- `‖∇φ_δ(a) − ∇φ_δ(b)‖ ≤ (c_k L/δ)|a − b|`. -/
lemma molD_lip {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) (a b : EK) :
    ‖molD φ δ a - molD φ δ b‖ ≤ cK K * L / δ * ‖a - b‖ := by
  simp only [molD, convolution_def]
  rw [← integral_sub (molD_int hδ hL0 hL a) (molD_int hδ hL0 hL b)]
  have hb : ∀ t, ‖(lsmul ℝ ℝ).precompL EK (fderiv ℝ (rhoD δ) t) (φ (a - t)) -
      (lsmul ℝ ℝ).precompL EK (fderiv ℝ (rhoD δ) t) (φ (b - t))‖ ≤
      ‖fderiv ℝ (rhoD (K := K) δ) t‖ * (L * ‖a - b‖) := fun t => by
    rw [← map_sub]
    refine (precomp_norm_le _ _).trans (mul_le_mul_of_nonneg_left ((hL _ _).trans (le_of_eq ?_))
      (norm_nonneg _))
    congr 2; abel
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono ((molD_int hδ hL0 hL a).sub (molD_int hδ hL0 hL b)).norm
    ((integrable_fderiv_rhoD hδ).mul_const _) hb).trans ?_
  rw [integral_mul_const]
  have := integral_fderiv_rhoD_le (K := K) hδ
  have h2 : 0 ≤ L * ‖a - b‖ := by positivity
  calc (∫ z, ‖fderiv ℝ (rhoD (K := K) δ) z‖) * (L * ‖a - b‖) ≤ cK K / δ * (L * ‖a - b‖) :=
        mul_le_mul_of_nonneg_right this h2
    _ = _ := by ring


lemma fderiv_molF {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) :
    fderiv ℝ (molF φ δ) = molD φ δ :=
  funext fun a => (hasFDerivAt_molF hδ hL0 hL a).fderiv

/-- The gradient vector of `φ_δ`. -/
noncomputable def molG (φ : EK → ℝ) (δ : ℝ) (a : EK) : EK :=
  (InnerProductSpace.toDual ℝ EK).symm (molD φ δ a)

/-- **The mollified row function** `φ_δ`: `h₁ = L`, `h₂ = c_k L/δ`. -/
noncomputable def mollify (φ : EK → ℝ) {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) :
    RowFn K where
  φ := molF φ δ
  gφ := molG φ δ
  hφ y := by
    refine (hasFDerivAt_molF hδ hL0 hL y).congr_fderiv ?_
    ext v
    simp [molG, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  hgφ := by
    have h2 : ContDiff ℝ 2 (molF φ δ) := contDiff_molF hδ hL0 hL
    have h1 : ContDiff ℝ 1 (fderiv ℝ (molF φ δ)) := h2.fderiv_right (by norm_num)
    rw [fderiv_molF hδ hL0 hL] at h1
    exact (InnerProductSpace.toDual ℝ EK).symm.contDiff.comp h1
  h₁ := L
  h₂ := cK K * L / δ
  hb1 := by
    show ‖(InnerProductSpace.toDual ℝ EK).symm (molD φ δ 0)‖ ≤ L
    rw [LinearIsometryEquiv.norm_map, ← fderiv_molF hδ hL0 hL]
    refine norm_fderiv_le_of_lip' ℝ hL0 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]; exact molF_lip hδ hL0 hL x 0
  hb2 y := by
    have hc : 0 ≤ cK K * L / δ := by have := cK_nonneg (K := K); positivity
    refine norm_fderiv_le_of_lip' ℝ hc (Filter.Eventually.of_forall fun x => ?_)
    show ‖(InnerProductSpace.toDual ℝ EK).symm (molD φ δ x) -
      (InnerProductSpace.toDual ℝ EK).symm (molD φ δ y)‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact molD_lip hδ hL0 hL x y

lemma mollify_φ {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) :
    (mollify φ hδ hL0 hL).φ = molF φ δ := rfl
lemma mollify_h₁ {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) :
    (mollify φ hδ hL0 hL).h₁ = L := rfl
lemma mollify_h₂ {φ : EK → ℝ} {L : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) :
    (mollify φ hδ hL0 hL).h₂ = cK K * L / δ := rfl

end FrozenCGMT.Bridge
