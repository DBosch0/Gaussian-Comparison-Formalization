/-
Gaussian integration by parts (Stein's lemma) in one dimension:
  `E[g F(g)] = E[F'(g)]`, `g ~ N(0,1)`.

This is the scalar case of the identities `E[X_ij F] = p⁻¹ E[∂_{X_ij} F]` and
`E[ψ_a F] = ∑_b G(Q)_ab E[∂_{ψ_b} F]` that drive `prop:V`, `prop:O1`, `prop:O2` and `lem:stein`.
The multivariate version (needed for the identities of Paper I) is not formalised here.

Integrability hypotheses are stated against Lebesgue measure with the density `φ` written out.
-/

import Mathlib

open MeasureTheory ProbabilityTheory Real

namespace FrozenCGMT

/-- The standard Gaussian density. -/
noncomputable abbrev φ : ℝ → ℝ := gaussianPDFReal 0 1

lemma φ_eq (x : ℝ) : φ x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
  simp [φ, gaussianPDFReal]

lemma hasDerivAt_φ (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have h : HasDerivAt (fun x : ℝ => (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2))
      ((√(2 * π))⁻¹ * (rexp (-x ^ 2 / 2) * (-(2 * x) / 2))) x := by
    refine HasDerivAt.const_mul _ ?_
    have := ((hasDerivAt_pow 2 x).neg.div_const 2).exp
    simpa using this
  have hfun : φ = fun x : ℝ => (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := funext φ_eq
  rw [hfun]
  convert h using 1
  ring

/-- **Stein's lemma** for the standard Gaussian. -/
theorem stein_lemma {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (h1 : Integrable (fun x => F x * (-x * φ x)))
    (h2 : Integrable (fun x => F' x * φ x))
    (h3 : Integrable (fun x => F x * φ x)) :
    ∫ x, x * F x ∂(gaussianReal 0 1) = ∫ x, F' x ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := F) (v := φ)
    (u' := F') (v' := fun x => -x * φ x)
    (fun x _ => hF x) (fun x _ => hasDerivAt_φ x) h1 h2 h3
  simp only [smul_eq_mul]
  have e1 : (fun x => φ x * (x * F x)) = fun x => -(F x * (-x * φ x)) := by
    funext x; ring
  have e2 : (fun x => φ x * F' x) = fun x => F' x * φ x := by
    funext x; ring
  rw [e1, e2, integral_neg, hibp, neg_neg]

end FrozenCGMT
