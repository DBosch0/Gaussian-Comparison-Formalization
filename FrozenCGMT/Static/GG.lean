/-
Paper II, `lem:gg` (GG identities from a constant-variance perturbation): the elementary convexity fact of Step 3
(`panchenko2013book`, Lemma 3.2), which the paper proves inline.

* **`convex_deriv_diff_le`**: for `φ`, `ψ` convex and differentiable and `y > 0`,
  `|φ'(ξ) − ψ'(ξ)| ≤ ψ'(ξ+y) − ψ'(ξ−y) + y⁻¹ Σ_{z ∈ {ξ−y, ξ, ξ+y}} |φ(z) − ψ(z)|`.
-/
import Mathlib

open Real

noncomputable section

namespace FrozenCGMT.Static

lemma slope_eq_div' (f : ℝ → ℝ) (a y : ℝ) (hy : 0 < y) : slope f a (a + y) = (f (a + y) - f a) / y := by
  rw [slope_def_field]; congr 1; ring

/-- **`lem:gg`, Step 3** (Panchenko's Lemma 3.2): for convex `φ, ψ` on an interval `S ∋ ξ − y, ξ, ξ + y`,
differentiable at these three points, `|φ'(ξ) − ψ'(ξ)| ≤ ψ'(ξ+y) − ψ'(ξ−y) + y⁻¹ Σ_z |φ(z) − ψ(z)|`. -/
theorem convex_deriv_diff_le {S : Set ℝ} {φ ψ : ℝ → ℝ} (hφ : ConvexOn ℝ S φ) (hψ : ConvexOn ℝ S ψ) {ξ y : ℝ}
    (hy : 0 < y) (hm : ξ - y ∈ S) (h0 : ξ ∈ S) (hp : ξ + y ∈ S)
    (dφ : DifferentiableAt ℝ φ ξ) (dψm : DifferentiableAt ℝ ψ (ξ - y)) (dψ0 : DifferentiableAt ℝ ψ ξ)
    (dψp : DifferentiableAt ℝ ψ (ξ + y)) :
    |deriv φ ξ - deriv ψ ξ| ≤ deriv ψ (ξ + y) - deriv ψ (ξ - y) +
      (|φ (ξ - y) - ψ (ξ - y)| + |φ ξ - ψ ξ| + |φ (ξ + y) - ψ (ξ + y)|) / y := by
  have hlt1 : ξ - y < ξ := by linarith
  have hlt2 : ξ < ξ + y := by linarith
  have e1 : ξ - y + y = ξ := by ring
  -- the slope inequalities
  have u1 := hφ.deriv_le_slope h0 hp hlt2 dφ
  have u2 := hψ.slope_le_deriv h0 hp hlt2 dψp
  have u3 := hψ.deriv_le_slope hm h0 hlt1 dψm
  have u4 := hψ.slope_le_deriv hm h0 hlt1 dψ0
  have l1 := hφ.slope_le_deriv hm h0 hlt1 dφ
  have l2 := hψ.deriv_le_slope h0 hp hlt2 dψ0
  rw [slope_eq_div' _ _ _ hy] at u1 u2 l2
  have s1 : slope φ (ξ - y) ξ = (φ ξ - φ (ξ - y)) / y := by
    rw [slope_def_field]; congr 1; ring
  have s2 : slope ψ (ξ - y) ξ = (ψ ξ - ψ (ξ - y)) / y := by
    rw [slope_def_field]; congr 1; ring
  rw [s2] at u3 u4
  rw [s1] at l1
  have a1 := le_abs_self (φ (ξ - y) - ψ (ξ - y)); have a1' := neg_abs_le (φ (ξ - y) - ψ (ξ - y))
  have a2 := le_abs_self (φ ξ - ψ ξ); have a2' := neg_abs_le (φ ξ - ψ ξ)
  have a3 := le_abs_self (φ (ξ + y) - ψ (ξ + y)); have a3' := neg_abs_le (φ (ξ + y) - ψ (ξ + y))
  have hn : 0 ≤ |φ (ξ - y) - ψ (ξ - y)| := abs_nonneg _
  rw [abs_le]
  constructor
  · -- lower bound on `φ' − ψ'`
    have : (φ ξ - φ (ξ - y)) / y - (ψ ξ - ψ (ξ - y)) / y ≥
        -((|φ (ξ - y) - ψ (ξ - y)| + |φ ξ - ψ ξ|) / y) := by
      rw [← sub_div, ← neg_div, ge_iff_le, div_le_div_iff_of_pos_right hy]; linarith
    have : (|φ (ξ - y) - ψ (ξ - y)| + |φ ξ - ψ ξ|) / y ≤
        (|φ (ξ - y) - ψ (ξ - y)| + |φ ξ - ψ ξ| + |φ (ξ + y) - ψ (ξ + y)|) / y :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg (φ (ξ + y) - ψ (ξ + y))]) hy.le
    linarith
  · -- upper bound on `φ' − ψ'`
    have : (φ (ξ + y) - φ ξ) / y - (ψ (ξ + y) - ψ ξ) / y ≤ (|φ ξ - ψ ξ| + |φ (ξ + y) - ψ (ξ + y)|) / y := by
      rw [← sub_div, div_le_div_iff_of_pos_right hy]; linarith
    have : (|φ ξ - ψ ξ| + |φ (ξ + y) - ψ (ξ + y)|) / y ≤
        (|φ (ξ - y) - ψ (ξ - y)| + |φ ξ - ψ ξ| + |φ (ξ + y) - ψ (ξ + y)|) / y :=
      div_le_div_of_nonneg_right (by linarith) hy.le
    linarith

end FrozenCGMT.Static

end
