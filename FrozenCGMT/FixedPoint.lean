/-
Paper I, `cor:fp-unique` (uniqueness of the fixed point, from the comparison theorem) and the moment
bound of `prop:fp-exist`.

`fp_unique`: abstractly, let `a n` be the (fixed-point independent) quantity `E Γ(x_1)` at size `n`.
If for every fixed point `q` in a set `FP` there is a constant `C_q` with `‖a n - q‖ ≤ C_q / √n` for
all `n ≥ 1` (`thm:main` at `s = 1`), then `FP` has at most one element.

`fp_moment_bound`: the last step of the a-priori estimate. If pointwise
`g ≥ μ a² - b a` on each side (strong monotonicity, `strongMono_inner_ge`), and the two a-priori
identities add up to zero, `E g_L + α⁻¹ E g_R = 0` (`apriori_cancellation`), then
`E a_L² + α⁻¹ E a_R² ≤ μ⁻² (E b_L² + α⁻¹ E b_R²)`, i.e.
`tr Q_L + α⁻¹ tr Q_R ≤ μ⁻² (E|∇f^L(0)|² + α⁻¹ E|∇f^R(0)|²)`.
The existence part (Brouwer degree) is not formalised.
-/
import Mathlib

open MeasureTheory Filter Topology

namespace FrozenCGMT

/-- **`cor:fp-unique`**, abstract form. -/
theorem fp_unique {E : Type*} [NormedAddCommGroup E] (a : ℕ → E) (FP : Set E)
    (hcmp : ∀ q ∈ FP, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖a n - q‖ ≤ C / Real.sqrt n) :
    FP.Subsingleton := by
  intro q hq q' hq'
  obtain ⟨C, hC⟩ := hcmp q hq
  obtain ⟨C', hC'⟩ := hcmp q' hq'
  have hbound : ∀ n : ℕ, 1 ≤ n → ‖q - q'‖ ≤ (C + C') / Real.sqrt n := by
    intro n hn
    calc ‖q - q'‖ = ‖(a n - q') - (a n - q)‖ := by congr 1; abel
      _ ≤ ‖a n - q'‖ + ‖a n - q‖ := norm_sub_le _ _
      _ ≤ C' / Real.sqrt n + C / Real.sqrt n := add_le_add (hC' n hn) (hC n hn)
      _ = (C + C') / Real.sqrt n := by ring
  have hlim : Tendsto (fun n : ℕ => (C + C') / Real.sqrt n) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact this.const_div_atTop _
  have h0 : ‖q - q'‖ ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn => hbound n hn⟩)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Pointwise: `μ a² - b a ≥ (μ/2) a² - b²/(2μ)`. -/
lemma amgm_lower {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    μ / 2 * a ^ 2 - b ^ 2 / (2 * μ) ≤ μ * a ^ 2 - b * a := by
  have h : 0 ≤ (μ * a - b) ^ 2 / (2 * μ) := by positivity
  have e : (μ * a - b) ^ 2 / (2 * μ) = μ / 2 * a ^ 2 - b * a + b ^ 2 / (2 * μ) := by
    field_simp; ring
  linarith

/-- **`prop:fp-exist`, moment bound.** -/
theorem fp_moment_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α)
    {gL aL bL : Ω₁ → ℝ} {gR aR bR : Ω₂ → ℝ}
    (hgL : Integrable gL P₁) (haL : Integrable (fun ω => aL ω ^ 2) P₁)
    (hbL : Integrable (fun ω => bL ω ^ 2) P₁)
    (hgR : Integrable gR P₂) (haR : Integrable (fun ω => aR ω ^ 2) P₂)
    (hbR : Integrable (fun ω => bR ω ^ 2) P₂)
    (hL : ∀ ω, μ * aL ω ^ 2 - bL ω * aL ω ≤ gL ω)
    (hR : ∀ ω, μ * aR ω ^ 2 - bR ω * aR ω ≤ gR ω)
    (hsum : ∫ ω, gL ω ∂P₁ + α⁻¹ * ∫ ω, gR ω ∂P₂ = 0) :
    ∫ ω, aL ω ^ 2 ∂P₁ + α⁻¹ * ∫ ω, aR ω ^ 2 ∂P₂ ≤
      (μ ^ 2)⁻¹ * (∫ ω, bL ω ^ 2 ∂P₁ + α⁻¹ * ∫ ω, bR ω ^ 2 ∂P₂) := by
  -- integrate the pointwise lower bound `(μ/2) a² - b²/(2μ) ≤ g`
  have iL : μ / 2 * ∫ ω, aL ω ^ 2 ∂P₁ - (∫ ω, bL ω ^ 2 ∂P₁) / (2 * μ) ≤ ∫ ω, gL ω ∂P₁ := by
    rw [← integral_const_mul, ← integral_div, ← integral_sub (haL.const_mul _) (hbL.div_const _)]
    exact integral_mono ((haL.const_mul _).sub (hbL.div_const _)) hgL
      (fun ω => (amgm_lower hμ _ _).trans (hL ω))
  have iR : μ / 2 * ∫ ω, aR ω ^ 2 ∂P₂ - (∫ ω, bR ω ^ 2 ∂P₂) / (2 * μ) ≤ ∫ ω, gR ω ∂P₂ := by
    rw [← integral_const_mul, ← integral_div, ← integral_sub (haR.const_mul _) (hbR.div_const _)]
    exact integral_mono ((haR.const_mul _).sub (hbR.div_const _)) hgR
      (fun ω => (amgm_lower hμ _ _).trans (hR ω))
  set A := ∫ ω, aL ω ^ 2 ∂P₁ + α⁻¹ * ∫ ω, aR ω ^ 2 ∂P₂
  set B := ∫ ω, bL ω ^ 2 ∂P₁ + α⁻¹ * ∫ ω, bR ω ^ 2 ∂P₂
  have hαi : 0 < α⁻¹ := inv_pos.mpr hα
  have hcomb : μ / 2 * A - B / (2 * μ) ≤ 0 := by
    have := add_le_add iL (mul_le_mul_of_nonneg_left iR hαi.le)
    rw [hsum] at this
    have e : μ / 2 * A - B / (2 * μ) =
        μ / 2 * ∫ ω, aL ω ^ 2 ∂P₁ - (∫ ω, bL ω ^ 2 ∂P₁) / (2 * μ) +
          α⁻¹ * (μ / 2 * ∫ ω, aR ω ^ 2 ∂P₂ - (∫ ω, bR ω ^ 2 ∂P₂) / (2 * μ)) := by
      simp only [A, B]; ring
    linarith
  have h2 : A ≤ B / μ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : μ / 2 * A * (2 * μ) - B ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left hcomb (by positivity : (0:ℝ) ≤ 2 * μ)
      have e : 2 * μ * (μ / 2 * A - B / (2 * μ)) = μ / 2 * A * (2 * μ) - B := by
        field_simp
      linarith
    nlinarith
  calc A ≤ B / μ ^ 2 := h2
    _ = (μ ^ 2)⁻¹ * B := by ring

end FrozenCGMT
