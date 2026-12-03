/-
**`lem:galerkin`, the abstract error estimate** (Céa-type lemma for a strongly monotone operator).

Let `F` be an operator on a real inner-product space with
`μ‖z − z'‖² + β(z − z') ≤ ⟨F z − F z', z − z'⟩`, `β ≥ 0` (in the paper: the BEN action's operator, with
`μ = min(λ, 1/A)` and `β(e) = ½|e_w(T)|²`). Let `z_∞` be the continuous saddle and `z_K ∈ V` the Galerkin saddle,
so that `⟨F z_K − F z_∞, ζ⟩ = 0` for `ζ ∈ V` (Galerkin orthogonality), and let `ẑ ∈ V` with
`⟨F z_∞ − F ẑ, e⟩ ≤ Λ‖z_∞ − ẑ‖‖e‖` for `e ∈ V` (in the paper `ẑ` is the Legendre projection and
`Λ = λ + κ* + 2‖X‖`, the derivative couplings and the boundary term vanishing exactly). Then
`‖z_K − z_∞‖ ≤ (1 + Λ/μ)‖z_∞ − ẑ‖` and `β(z_K − ẑ) ≤ Λ‖z_∞ − ẑ‖‖z_K − ẑ‖` (`galerkin_cea`).

Not formalised: the BEN operator itself and its term-by-term bound, and the Legendre approximation rate
`‖(I − P)g‖ ≤ CTK⁻¹‖g'‖`.
-/
import Mathlib

open RealInnerProductSpace

namespace FrozenCGMT

theorem galerkin_cea {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (F : H → H)
    (V : Submodule ℝ H) {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : 0 ≤ Λ) (β : H → ℝ) (hβ : ∀ z, 0 ≤ β z)
    (hmono : ∀ z z', μ * ‖z - z'‖ ^ 2 + β (z - z') ≤ ⟪F z - F z', z - z'⟫)
    {zK zinf zhat : H} (hzK : zK ∈ V) (hzhat : zhat ∈ V) (horth : ∀ ζ ∈ V, ⟪F zK - F zinf, ζ⟫ = 0)
    (hbd : ∀ e ∈ V, ⟪F zinf - F zhat, e⟫ ≤ Λ * ‖zinf - zhat‖ * ‖e‖) :
    ‖zK - zinf‖ ≤ (1 + Λ / μ) * ‖zinf - zhat‖ ∧
      β (zK - zhat) ≤ Λ * ‖zinf - zhat‖ * ‖zK - zhat‖ := by
  set e := zK - zhat
  set d := zinf - zhat
  have he : e ∈ V := V.sub_mem hzK hzhat
  have key : μ * ‖e‖ ^ 2 + β e ≤ Λ * ‖d‖ * ‖e‖ := by
    have h1 := hmono zK zhat
    have h2 : ⟪F zK - F zhat, e⟫ = ⟪F zK - F zinf, e⟫ + ⟪F zinf - F zhat, e⟫ := by
      rw [← inner_add_left]; congr 1; abel
    rw [h2, horth e he, zero_add] at h1
    exact h1.trans (hbd e he)
  have hβe := hβ e
  have hen : ‖e‖ ≤ Λ / μ * ‖d‖ := by
    rcases (norm_nonneg e).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : μ * ‖e‖ ≤ Λ * ‖d‖ := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
  refine ⟨?_, by nlinarith [norm_nonneg e]⟩
  calc ‖zK - zinf‖ = ‖e - d‖ := by congr 1; simp only [e, d]; abel
    _ ≤ ‖e‖ + ‖d‖ := norm_sub_le _ _
    _ ≤ Λ / μ * ‖d‖ + ‖d‖ := by linarith
    _ = (1 + Λ / μ) * ‖d‖ := by ring

end FrozenCGMT
