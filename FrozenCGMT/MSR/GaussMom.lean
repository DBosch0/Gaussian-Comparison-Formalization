/-
**Moment hypotheses of the GD/SGD theorems, derived from Gaussian row inputs.**

The annealed statements for gradient descent and SGD assume moments `E|ℓ'(0; y)|^N < ∞` and `E|w₀|^N < ∞` (for various `N`).
`thm:nonconvex` takes `y_i`, `w_{0,j}` i.i.d. Gaussian and `|∂_y ℓ'| ≤ C`, so `|ℓ'(0; y)| ≤ |ℓ'(0; 0)| + C|y|`. Then every moment
is finite. This file proves that, for every `N`:

* `integrable_pow_gauss`: `E|h(y)|^N < ∞` under `y ∼ N(m, v)` when `h` is continuous with `|h(y)| ≤ a + b|y|`;
* `GDPop.gauss_moments`: all moment hypotheses of the GD theorems for Gaussian labels and initialisations;
* `SGDPop.gauss_moments`: the same for SGD, when the label (resp. initial weight) marginal of the row-input law is Gaussian,
  whatever the law of the masks.
-/
import FrozenCGMT.MSR.ObsVarBlock

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FrozenCGMT.MSR

/-- Moments of affinely bounded functions of a Gaussian. -/
lemma integrable_pow_gauss (m : ℝ) (v : ℝ≥0) {h : ℝ → ℝ} (hc : Continuous h) {a b : ℝ}
    (hb : ∀ y, |h y| ≤ a + b * |y|) (N : ℕ) :
    Integrable (fun y => |h y| ^ N) (gaussianReal m v) := by
  have ha : 0 ≤ a := by simpa using (abs_nonneg (h 0)).trans (hb 0)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hm : MemLp (fun y : ℝ => a + |b| * ‖y‖) (N : ℕ) (gaussianReal m v) :=
    (memLp_const a).add ((memLp_id_gaussianReal' (N : ENNReal) (by simp)).norm.const_mul |b|)
  have hi := hm.integrable_norm_pow (by omega)
  refine hi.mono' ((hc.abs.pow N).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  have h0 : 0 ≤ a + |b| * ‖y‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), Real.norm_eq_abs, abs_of_nonneg h0]
  refine pow_le_pow_left₀ (abs_nonneg _) ((hb y).trans ?_) N
  rw [Real.norm_eq_abs]
  nlinarith [le_abs_self b, abs_nonneg y, abs_nonneg b]

/-- **Gradient descent with Gaussian inputs**: if `y ∼ N(m_L, v_L)`, `w₀ ∼ N(m_R, v_R)` and `|ℓ'(0; y)| ≤ a + b|y|` (which follows
from `|∂_y ℓ'| ≤ b`, `a = |ℓ'(0; 0)|`), then `E|ℓ'(0; y)|^N < ∞` and `E|w₀|^N < ∞` for every `N`. -/
theorem GDPop.gauss_moments (D : GDPop) {mL mR : ℝ} {vL vR : ℝ≥0} (hPL : D.PL = gaussianReal mL vL)
    (hPR : D.PR = gaussianReal mR vR) {a b : ℝ} (hb : ∀ y, |D.G.lp y 0| ≤ a + b * |y|) (N : ℕ) :
    Integrable (fun y => |D.G.lp y 0| ^ N) D.PL ∧ Integrable (fun w : ℝ => |w| ^ N) D.PR := by
  have hc : Continuous fun y => D.G.lp y 0 := D.hl0.comp (continuous_id.prodMk continuous_const)
  refine ⟨hPL ▸ integrable_pow_gauss mL vL hc hb N, hPR ▸ integrable_pow_gauss mR vR continuous_id
    (a := 0) (b := 1) (fun y => by simp) N⟩

/-- **SGD with Gaussian labels and initial weights**: if the label marginal of `P_L` is `N(m_L, v_L)` and the initial-weight
marginal of `P_R` is `N(m_R, v_R)`, whatever the law of the masks, then all moments `E|ℓ'(0; y)|^N`, `E|w₀|^N` are finite. -/
theorem SGDPop.gauss_moments {M : ℕ} (D : SGDPop M) {mL mR : ℝ} {vL vR : ℝ≥0}
    (hPL : D.PL.map Prod.fst = gaussianReal mL vL) (hPR : D.PR.map Prod.fst = gaussianReal mR vR)
    {a b : ℝ} (hb : ∀ y, |D.G.lp y 0| ≤ a + b * |y|) (N : ℕ) :
    Integrable (fun x => |D.G.lp x.1 0| ^ N) D.PL ∧ Integrable (fun x => |x.1| ^ N) D.PR := by
  have hc : Continuous fun y => D.G.lp y 0 := D.hl0.comp (continuous_id.prodMk continuous_const)
  have h1 := integrable_pow_gauss mL vL hc hb N
  have h2 := integrable_pow_gauss mR vR continuous_id (a := 0) (b := 1) (fun y => by simp) N
  rw [← hPL] at h1
  rw [← hPR] at h2
  exact ⟨(integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).1 h1,
    (integrable_map_measure h2.aestronglyMeasurable measurable_fst.aemeasurable).1 h2⟩

end FrozenCGMT.MSR
