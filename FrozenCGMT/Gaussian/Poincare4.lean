/-
**A fourth-moment Gaussian Poincaré inequality**: `E (F − E F)⁴ ≤ 18 E |∇F|⁴` (`gaussian_poincare4`).

It follows from `gaussian_poincare`. With `G = F − E F`, the inequality for `G²` gives
`E G⁴ ≤ (E G²)² + 4 E[G²|∇F|²]`. Here `(E G²)² ≤ (E|∇F|²)² ≤ E|∇F|⁴`, and `4G²|∇F|² ≤ G⁴/2 + 8|∇F|⁴`.
-/
import FrozenCGMT.Gaussian.Poincare

open MeasureTheory ProbabilityTheory Real

namespace FrozenCGMT.Gauss

variable {n : ℕ}

local notation "γ" => gaussPi (n + 1)

/-- `E (X − c)² = E X² − 2c E X + c²`. -/
lemma integral_sub_sq {X : (Fin (n + 1) → ℝ) → ℝ} (h1 : Integrable X γ)
    (h2 : Integrable (fun x => X x ^ 2) γ) (c : ℝ) :
    ∫ x, (X x - c) ^ 2 ∂γ = ∫ x, X x ^ 2 ∂γ - 2 * c * ∫ x, X x ∂γ + c ^ 2 := by
  have e : (fun x => (X x - c) ^ 2) = fun x => X x ^ 2 + ((-2 * c) * X x + c ^ 2) := by funext x; ring
  have i1 : Integrable (fun x => (-2 * c) * X x) γ := h1.const_mul _
  have i2 : Integrable (fun x => (-2 * c) * X x + c ^ 2) γ := i1.add (integrable_const _)
  rw [e, integral_add h2 i2, integral_add i1 (integrable_const _), integral_const_mul]
  simp; ring

/-- **`E (F − E F)⁴ ≤ 18 E |∇F|⁴`.** -/
theorem gaussian_poincare4 {F : (Fin (n + 1) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (h0 : PolyGrowth F)
    (h1 : ∀ a, PolyGrowth (pd F a)) (h2 : ∀ a b, PolyGrowth (pd (pd F a) b)) :
    ∫ x, (F x - ∫ y, F y ∂γ) ^ 4 ∂γ ≤ 18 * ∫ x, (∑ a, pd F a x ^ 2) ^ 2 ∂γ := by
  set c := ∫ y, F y ∂γ with hc
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hcd : ∀ a, ContDiff ℝ 1 (pd F a) := fun a =>
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  set G : (Fin (n + 1) → ℝ) → ℝ := fun x => F x - c with hG
  have cG : Continuous G := hF.continuous.sub continuous_const
  have pG : PolyGrowth G := by
    simpa [hG, sub_eq_add_neg] using h0.add (polyGrowth_const (-c))
  have hG2 : ContDiff ℝ 2 fun x => G x ^ 2 := (hF.sub contDiff_const).pow 2
  have e1 : ∀ a, pd (fun x => G x ^ 2) a = fun x => 2 * (G x * pd F a x) := fun a => by
    funext x
    have h := (((hF1 x).hasFDerivAt.sub_const c).pow 2)
    unfold pd
    rw [show fderiv ℝ (fun x => G x ^ 2) x = _ from h.fderiv]
    simp [hG]; ring
  have e2 : ∀ a b, pd (pd (fun x => G x ^ 2) a) b =
      fun x => 2 * (pd F b x * pd F a x + G x * pd (pd F a) b x) := fun a b => by
    rw [e1]
    funext x
    have h := (((hF1 x).hasFDerivAt.sub_const c).mul
      (((hcd a).differentiable one_ne_zero) x).hasFDerivAt).const_mul 2
    show fderiv ℝ (fun x => 2 * (G x * pd F a x)) x (Pi.single b 1) = _
    rw [show fderiv ℝ (fun x => 2 * (G x * pd F a x)) x = _ from h.fderiv]
    simp [hG, pd]; ring
  have hP := gaussian_poincare hG2 (pG.pow 2)
    (fun a => by rw [e1]; exact (pG.mul (h1 a)).const_mul 2)
    (fun a b => by rw [e2]; exact (((h1 b).mul (h1 a)).add (pG.mul (h2 a b))).const_mul 2)
  have hV := gaussian_poincare hF h0 h1 h2
  -- the squared gradient
  set S : (Fin (n + 1) → ℝ) → ℝ := fun x => ∑ a, pd F a x ^ 2 with hS
  have cS : Continuous S := continuous_finsetSum _ fun a _ => (hcd a).continuous.pow 2
  have ia : ∀ a, Integrable (fun x => pd F a x ^ 2) γ := fun a =>
    ((h1 a).pow 2).integrable ((hcd a).continuous.pow 2).aestronglyMeasurable
  have pS : PolyGrowth S := by
    have : ∀ s : Finset (Fin (n + 1)), PolyGrowth fun x => ∑ a ∈ s, pd F a x ^ 2 := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using polyGrowth_const (E := Fin (n + 1) → ℝ) 0
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact ((h1 a).pow 2).add ih
    exact this _
  have iS : Integrable S γ := pS.integrable cS.aestronglyMeasurable
  have iS2 : Integrable (fun x => S x ^ 2) γ := (pS.pow 2).integrable (cS.pow 2).aestronglyMeasurable
  have iG4 : Integrable (fun x => G x ^ 4) γ := (pG.pow 4).integrable (cG.pow 4).aestronglyMeasurable
  have iG2 : Integrable (fun x => G x ^ 2) γ := (pG.pow 2).integrable (cG.pow 2).aestronglyMeasurable
  have iF : Integrable F γ := h0.integrable hF.continuous.aestronglyMeasurable
  have iF2 : Integrable (fun x => F x ^ 2) γ :=
    (h0.pow 2).integrable (hF.continuous.pow 2).aestronglyMeasurable
  -- `E G² ≤ E S`
  have k1 : ∫ x, G x ^ 2 ∂γ ≤ ∫ x, S x ∂γ := by
    have e : ∫ x, G x ^ 2 ∂γ = ∫ x, F x ^ 2 ∂γ - c ^ 2 := by
      rw [show (∫ x, G x ^ 2 ∂γ) = _ from integral_sub_sq iF iF2 c, ← hc]; ring
    rw [e, hS, integral_finsetSum _ fun a _ => ia a]
    exact hV
  -- `(E S)² ≤ E S²`
  have k2 : (∫ x, S x ∂γ) ^ 2 ≤ ∫ x, S x ^ 2 ∂γ := by
    set t := ∫ x, S x ∂γ
    have h : 0 ≤ ∫ x, (S x - t) ^ 2 ∂γ := integral_nonneg fun x => sq_nonneg _
    rw [integral_sub_sq iS iS2 t] at h
    nlinarith
  have k3 : (∫ x, G x ^ 2 ∂γ) ^ 2 ≤ ∫ x, S x ^ 2 ∂γ :=
    (pow_le_pow_left₀ (integral_nonneg fun x => sq_nonneg _) k1 2).trans k2
  -- the gradient of `G²`
  have k4 : ∑ a, ∫ x, pd (fun x => G x ^ 2) a x ^ 2 ∂γ ≤
      (∫ x, G x ^ 4 ∂γ) / 2 + 8 * ∫ x, S x ^ 2 ∂γ := by
    have ib : ∀ a, Integrable (fun x => pd (fun x => G x ^ 2) a x ^ 2) γ := fun a => by
      rw [e1]
      exact (((pG.mul (h1 a)).const_mul 2).pow 2).integrable
        (((continuous_const.mul (cG.mul (hcd a).continuous))).pow 2).aestronglyMeasurable
    rw [← integral_finsetSum _ fun a _ => ib a, ← integral_const_mul, ← integral_div,
      ← integral_add (iG4.div_const 2) (iS2.const_mul 8)]
    refine integral_mono (integrable_finsetSum _ fun a _ => ib a)
      ((iG4.div_const 2).add (iS2.const_mul 8)) fun x => ?_
    have e : ∑ a, pd (fun x => G x ^ 2) a x ^ 2 = 4 * (G x ^ 2 * S x) := by
      simp only [e1, hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    show ∑ a, pd (fun x => G x ^ 2) a x ^ 2 ≤ G x ^ 4 / 2 + 8 * S x ^ 2
    rw [e]
    nlinarith [sq_nonneg (G x ^ 2 - 4 * S x)]
  have e4 : ∫ x, (G x ^ 2) ^ 2 ∂γ = ∫ x, G x ^ 4 ∂γ := by simp_rw [← pow_mul]
  rw [e4] at hP
  show ∫ x, G x ^ 4 ∂γ ≤ 18 * ∫ x, S x ^ 2 ∂γ
  linarith

end FrozenCGMT.Gauss
