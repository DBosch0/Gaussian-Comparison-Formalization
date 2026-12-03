/-
**`thm:nonconvex` and `thm:sgd`, order parameters in expectation over the row inputs and `X` jointly**, for gradient
descent and SGD: `order_mean_ann` applied to `GDPop.pop` and `SGDPop.pop`. The eighth moments of `∇f(0;ξ)` that it needs
follow from eighth moments of `ℓ'(0;y)` and of the initialisation (true for Gaussian ones).
-/
import FrozenCGMT.MSR.OrderAnn
import FrozenCGMT.MSR.ObsRateGD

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

/-- `E g0sq⁴ < ∞` from `‖∇f_ξ(0)‖ ≤ a|h(ξ)| + b` and `E|h|⁸ < ∞`. -/
lemma int_g0sq4 {K τ Ξ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ) (P : Measure Ξ)
    [IsProbabilityMeasure P] {h : Ξ → ℝ} (hh : Integrable (fun x => |h x| ^ 8) P) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hle : ∀ x, ‖(F.R x).gr 0‖ ≤ a * |h x| + b) : Integrable (fun x => g0sq F x ^ 4) P := by
  have hc := continuous_g0sq F
  refine ((hh.const_mul (2 ^ 8 * a ^ 8)).add (integrable_const (2 ^ 8 * b ^ 8))).mono'
    (hc.pow 4).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hle x) 8
  have h2 := add_pow_le' (q := 8) hb ha (abs_nonneg (h x))
  have e : g0sq F x ^ 4 = ‖(F.R x).gr 0‖ ^ 8 := by unfold g0sq; ring
  rw [e]
  rw [add_comm (a * |h x|) b] at h1
  refine (h1.trans h2).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "θs" => Frozen.Core.thS

namespace GDPop

variable (D : GDPop) (M : ℕ)

lemma norm_grL (y : ℝ) : ‖((D.famL M).R y).gr 0‖ ≤ ((M : ℝ) * |D.G.η|) * |D.G.lp y 0| + 0 := by
  refine (norm_gr0_le (D.G.rows M (Sum.inl y))).trans (le_of_eq ?_)
  have hc : (D.G.rows M (Sum.inl y)).c = 0 := rfl
  have hφ : ∀ t : Fin M, |(D.G.rows M (Sum.inl y)).φ t 0| = |D.G.η| * |D.G.lp y 0| := fun t => by
    show |D.G.η * D.G.lp y 0 - 0 * 0| = _
    rw [mul_zero, sub_zero, abs_mul]
  rw [hc, norm_zero, sum_congr rfl fun t _ => hφ t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma norm_grR (w : ℝ) : ‖((D.famR M).R w).gr 0‖ ≤ 1 * |(fun w : ℝ => w) w| + (M : ℝ) * |D.G.η * D.G.rp 0| := by
  refine (norm_gr0_le (D.G.rows M (Sum.inr w))).trans (le_of_eq ?_)
  have hc : ‖(D.G.rows M (Sum.inr w)).c‖ = |w| := by
    show ‖(-(D.G.w0 w)) • ev ((Fin.last M, U) : GK M)‖ = _
    rw [norm_smul, norm_ev, mul_one, norm_neg, D.hw0]; rfl
  have hφ : ∀ t : Fin M, |(D.G.rows M (Sum.inr w)).φ t 0| = |D.G.η * D.G.rp 0| := fun t => by
    show |D.G.η * D.G.rp 0 - 1 * 0| = _
    rw [mul_zero, sub_zero]
  rw [hc, sum_congr rfl fun t _ => hφ t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]

/-- **The order parameters of gradient descent in expectation**, at every `s ∈ [0, 1]`: `|E ent_i − target_i| ≤ C n^{-1/2}`, jointly over
`X` and the i.i.d. row inputs, if `E|ℓ'(0;y)|⁸ < ∞` and `E|w₀|⁸ < ∞`. `C` does not depend on `n`. -/
theorem order_mean_ann_gd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (m8L : Integrable (fun y => |D.G.lp y 0| ^ 8) D.PL) (m8R : Integrable (fun w => |w| ^ 8) D.PR)
    (i : Fin 4 × GK M × GK M) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |∫ q, Mask.entC (D.path M q.1.1 q.1.2).core (gdCols M).A i (θs s q.2) ∂((D.pop M).PJ ι κ) -
        tgtV (D.fp M) i| ≤ (D.pop M).Cann (D.fp M) Q i * Q.s⁻¹ := by
  have := D.pL
  have := D.pR
  exact (D.pop M).order_mean_ann (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec
    (int_g0sq4 (D.famL M) D.PL m8L (by positivity) le_rfl (D.norm_grL M))
    (int_g0sq4 (D.famR M) D.PR (h := fun w => w) m8R zero_le_one (by positivity) (D.norm_grR M)) i hs

end GDPop

namespace SGDPop

variable {M : ℕ} (D : SGDPop M)

/-- **The order parameters of SGD in expectation**, jointly over `X` and the i.i.d. row inputs (which contain the
masks), if `E|ℓ'(0;y)|⁸ < ∞` and `E|w₀|⁸ < ∞`. -/
theorem order_mean_ann_sgd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : D.pop.QHyps Q)
    (m8L : Integrable (fun x => |D.G.lp x.1 0| ^ 8) D.PL) (m8R : Integrable (fun x => |x.1| ^ 8) D.PR)
    (i : Fin 4 × SK M × SK M) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |∫ q, Mask.entC (D.path D.pop.fp q.1.1 q.1.2).core (sgdCols M).A i (θs s q.2) ∂(D.pop.PJ ι κ) -
        tgtV D.pop.fp i| ≤ D.pop.Cann D.pop.fp Q i * Q.s⁻¹ := by
  have := D.pL
  have := D.pR
  have := D.cm_nonneg
  exact D.pop.order_mean_ann D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec
    (int_g0sq4 D.famL D.PL m8L (by positivity) (by positivity) D.norm_grL)
    (int_g0sq4 D.famR D.PR (h := fun x => x.1) m8R zero_le_one (by positivity) D.norm_grR) i hs

end SGDPop

end FrozenCGMT.MSR
