/-
**`thm:nonconvex` and `thm:sgd`, `cor:obs-smooth` in expectation over the row inputs and `X` jointly**, for gradient
descent and SGD: `obs_smooth_ann` applied to `GDPop.pop` and `SGDPop.pop`. The moments `E‖∇f(0;ξ)‖^{16(q+1)} < ∞` that
it needs follow from the same moments of `ℓ'(0;y)` and of the initialisation (true for Gaussian ones).
-/
import FrozenCGMT.MSR.ObsAnn
import FrozenCGMT.MSR.OrderAnnGD

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)
open Fld PopProb

/-- `E g0sq^N < ∞` from `‖∇f_ξ(0)‖ ≤ a|h(ξ)| + b` and `E|h|^{2N} < ∞`. -/
lemma int_g0sqN {K τ Ξ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ) (P : Measure Ξ)
    [IsProbabilityMeasure P] {h : Ξ → ℝ} {N : ℕ} (hh : Integrable (fun x => |h x| ^ (2 * N)) P) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : ∀ x, ‖(F.R x).gr 0‖ ≤ a * |h x| + b) :
    Integrable (fun x => g0sq F x ^ N) P := by
  have hc := continuous_g0sq F
  refine ((hh.const_mul (2 ^ (2 * N) * a ^ (2 * N))).add (integrable_const (2 ^ (2 * N) * b ^ (2 * N)))).mono'
    (hc.pow N).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hle x) (2 * N)
  have h2 := add_pow_le_two (mul_nonneg ha (abs_nonneg (h x))) hb (2 * N)
  have e : g0sq F x ^ N = ‖(F.R x).gr 0‖ ^ (2 * N) := by unfold g0sq; rw [← pow_mul]
  rw [e]
  refine (h1.trans h2).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [mul_pow]
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "θs" => Frozen.Core.thS

namespace GDPop

variable (D : GDPop) (M : ℕ)

/-- **`cor:obs-smooth` for gradient descent in expectation**, jointly over `X` and the i.i.d. row inputs, for every
`s₁ ∈ [0, 1]`: `|E ζ(x_{s₁}) − E ζ(x₀)| ≤ C n^{-1/2}` if `E|ℓ'(0;y)|^{16(q+1)} < ∞` and `E|w₀|^{16(q+1)} < ∞`.
`C` does not depend on `n`. -/
theorem obs_smooth_ann_gd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M))) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ (2 * (8 * (q + 1)))) D.PL)
    (mR : Integrable (fun w => |w| ^ (2 * (8 * (q + 1)))) D.PR) {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) :
    |∫ x, o.Φ ((D.path M x.1.1 x.1.2).core.X (θs s₁ x.2)) ∂((D.pop M).PJ ι κ) -
      ∫ x, o.Φ ((D.path M x.1.1 x.1.2).core.X (θs 0 x.2)) ∂((D.pop M).PJ ι κ)| ≤
      (D.pop M).CObsAnn (D.fp M) Q o Cζ q * Q.s⁻¹ := by
  have := D.pL
  have := D.pR
  exact (D.pop M).obs_smooth_ann (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec o hC q h1 h2
    (int_g0sqN (D.famL M) D.PL mL (by positivity) le_rfl (D.norm_grL M))
    (int_g0sqN (D.famR M) D.PR (h := fun w => w) mR zero_le_one (by positivity) (D.norm_grR M)) hs₁

end GDPop

namespace SGDPop

variable {M : ℕ} (D : SGDPop M)

/-- **`cor:obs-smooth` for SGD in expectation**, jointly over `X` and the i.i.d. row inputs (which contain the masks),
for every `s₁ ∈ [0, 1]`, if `E|ℓ'(0;y)|^{16(q+1)} < ∞` and `E|w₀|^{16(q+1)} < ∞`. -/
theorem obs_smooth_ann_sgd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : D.pop.QHyps Q)
    (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × SK M))) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q)
    (mL : Integrable (fun x => |D.G.lp x.1 0| ^ (2 * (8 * (q + 1)))) D.PL)
    (mR : Integrable (fun x => |x.1| ^ (2 * (8 * (q + 1)))) D.PR) {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) :
    |∫ x, o.Φ ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s₁ x.2)) ∂(D.pop.PJ ι κ) -
      ∫ x, o.Φ ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(D.pop.PJ ι κ)| ≤
      D.pop.CObsAnn D.pop.fp Q o Cζ q * Q.s⁻¹ := by
  have := D.pL
  have := D.pR
  have := D.cm_nonneg
  exact D.pop.obs_smooth_ann D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec o hC q h1 h2
    (int_g0sqN D.famL D.PL mL (by positivity) (by positivity) D.norm_grL)
    (int_g0sqN D.famR D.PR (h := fun x => x.1) mR zero_le_one (by positivity) D.norm_grR) hs₁

end SGDPop

end FrozenCGMT.MSR
