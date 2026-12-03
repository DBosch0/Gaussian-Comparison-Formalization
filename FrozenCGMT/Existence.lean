/-
**Existence of the saddle point** (`lem:B`, the part previously attributed to Browder–Minty).

A Brouwer-free argument in finite dimension: if `F` is differentiable with `⟨DF(x) z, z⟩ ≥ μ‖z‖²`, then
`‖F‖²` is coercive, so it attains its minimum at some `x⋆`. At `x⋆` the derivative
`z ↦ 2⟨F x⋆, DF(x⋆) z⟩` vanishes. Taking `z = F x⋆` gives `μ‖F x⋆‖² ≤ 0`.
-/
import FrozenCGMT.BlockDefinite

open RealInnerProductSpace

namespace FrozenCGMT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coercivity: `‖F x‖ ≥ μ‖x‖ - ‖F 0‖`. -/
lemma strongMono_norm_ge {μ : ℝ} {F : E → E} (hF : StronglyMonotone μ F) (x : E) :
    μ * ‖x‖ - ‖F 0‖ ≤ ‖F x‖ := by
  have h := strongMono_inner_ge hF x
  have hcs := real_inner_le_norm (F x) x
  rcases (norm_nonneg x).lt_or_eq with hx | hx
  · have : (μ * ‖x‖ - ‖F 0‖) * ‖x‖ ≤ ‖F x‖ * ‖x‖ := by nlinarith
    exact le_of_mul_le_mul_right this hx
  · rw [← hx]; simp; linarith [norm_nonneg (F 0), norm_nonneg (F x)]

/-- **`lem:B` (existence)**: a differentiable map with `⟨DF(x) z, z⟩ ≥ μ‖z‖²`, `μ > 0`, on a
finite-dimensional space has a (unique) zero. -/
theorem exists_zero_of_deriv {μ : ℝ} (hμ : 0 < μ) {F : E → E} {DF : E → E →L[ℝ] E}
    (hD : ∀ x, HasFDerivAt F (DF x) x) (hpos : ∀ x z, μ * ‖z‖ ^ 2 ≤ ⟪DF x z, z⟫) :
    ∃ x, F x = 0 := by
  have hF : StronglyMonotone μ F := strongMono_of_deriv hD hpos
  have hc : Continuous F := continuous_iff_continuousAt.2 fun x => (hD x).continuousAt
  set g : E → ℝ := fun x => ‖F x‖ ^ 2
  have hg : Continuous g := by fun_prop
  set R := 2 * ‖F 0‖ / μ + 1
  obtain ⟨x, hxB, hmin⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hg.continuousOn
  -- `x` is a global minimiser
  have hglob : ∀ y, g x ≤ g y := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : E) R
    · exact hmin hy
    · have hy' : R < ‖y‖ := by simpa using hy
      have h0 : g x ≤ g 0 := hmin (Metric.mem_closedBall_self (by positivity))
      have hFy := strongMono_norm_ge hF y
      have : ‖F 0‖ ≤ ‖F y‖ := by
        have : μ * R = 2 * ‖F 0‖ + μ := by simp only [R]; field_simp
        nlinarith [norm_nonneg (F 0)]
      have : g 0 ≤ g y := by
        simp only [g]; exact pow_le_pow_left₀ (norm_nonneg _) this 2
      linarith
  have hloc : IsLocalMin g x := Filter.Eventually.of_forall hglob
  have hzero := hloc.hasFDerivAt_eq_zero (hD x).norm_sq
  have h1 := congrArg (fun L => L (F x)) hzero
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul] at h1
  have h2 := hpos x (F x)
  rw [real_inner_comm] at h2
  have h3 : ⟪F x, DF x (F x)⟫ = 0 := by rw [two_smul] at h1; linarith
  have : μ * ‖F x‖ ^ 2 ≤ 0 := by linarith
  have : ‖F x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖F x‖]
  exact ⟨x, norm_eq_zero.mp (by nlinarith [norm_nonneg (F x)])⟩

/-- Existence and uniqueness together, with the bound `‖x⋆‖ ≤ ‖F 0‖ / μ`. -/
theorem existsUnique_zero_of_deriv {μ : ℝ} (hμ : 0 < μ) {F : E → E} {DF : E → E →L[ℝ] E}
    (hD : ∀ x, HasFDerivAt F (DF x) x) (hpos : ∀ x z, μ * ‖z‖ ^ 2 ≤ ⟪DF x z, z⟫) :
    ∃! x, F x = 0 ∧ ‖x‖ ≤ ‖F 0‖ / μ := by
  have hF : StronglyMonotone μ F := strongMono_of_deriv hD hpos
  obtain ⟨x, hx⟩ := exists_zero_of_deriv hμ hD hpos
  exact ⟨x, ⟨hx, strongMono_zero_norm_le hμ hF hx⟩,
    fun y hy => strongMono_zero_unique hμ hF hy.1 hx⟩

end FrozenCGMT
