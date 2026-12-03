/-
**`thm:nonconvex` and `thm:sgd`, `lem:var` for the order parameters, annealed**: `order_L2_ann` and `order_L1_ann`
applied to `GDPop.pop` and `SGDPop.pop`. The moments `E‖∇f(0;ξ)‖¹⁶ < ∞` that they need follow from sixteenth moments of
`ℓ'(0;y)` and of the initialisation (true for Gaussian ones).
-/
import FrozenCGMT.MSR.OrderL2
import FrozenCGMT.MSR.ObsAnnGD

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

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "θs" => Frozen.Core.thS

namespace GDPop

variable (D : GDPop) (M : ℕ)

/-- **The order parameters of gradient descent in `L²` and `L¹`**, at every `s ∈ [0, 1]`, jointly over `X` and the i.i.d. row inputs:
`E(ent − target)² ≤ C/n` and `E|ent − target| ≤ √C/√n`, if `E|ℓ'(0;y)|¹⁶ < ∞` and `E|w₀|¹⁶ < ∞`. -/
theorem order_L2_ann_gd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ 16) D.PL) (mR : Integrable (fun w => |w| ^ 16) D.PR)
    (i : Fin 4 × GK M × GK M) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ q, (Mask.entC (D.path M q.1.1 q.1.2).core (gdCols M).A i (θs s q.2) - tgtV (D.fp M) i) ^ 2
        ∂((D.pop M).PJ ι κ) ≤ (D.pop M).CL2 (D.fp M) Q i / (Fintype.card ι : ℝ) ∧
    ∫ q, |Mask.entC (D.path M q.1.1 q.1.2).core (gdCols M).A i (θs s q.2) - tgtV (D.fp M) i|
        ∂((D.pop M).PJ ι κ) ≤ Real.sqrt ((D.pop M).CL2 (D.fp M) Q i) * Q.s⁻¹ := by
  have := D.pL
  have := D.pR
  have m8L := int_g0sqN (N := 8) (D.famL M) D.PL mL (by positivity) le_rfl (D.norm_grL M)
  have m8R := int_g0sqN (N := 8) (D.famR M) D.PR (h := fun w => w) mR zero_le_one (by positivity) (D.norm_grR M)
  exact ⟨((D.pop M).order_L2_ann (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec m8L m8R i hs).2,
    (D.pop M).order_L1_ann (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec m8L m8R i hs⟩

end GDPop

namespace SGDPop

variable {M : ℕ} (D : SGDPop M)

/-- **The order parameters of SGD in `L²` and `L¹`**, at every `s ∈ [0, 1]`, jointly over `X` and the i.i.d. row inputs (which contain the
masks), if `E|ℓ'(0;y)|¹⁶ < ∞` and `E|w₀|¹⁶ < ∞`. -/
theorem order_L2_ann_sgd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : D.pop.QHyps Q)
    (mL : Integrable (fun x => |D.G.lp x.1 0| ^ 16) D.PL) (mR : Integrable (fun x => |x.1| ^ 16) D.PR)
    (i : Fin 4 × SK M × SK M) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ q, (Mask.entC (D.path D.pop.fp q.1.1 q.1.2).core (sgdCols M).A i (θs s q.2) - tgtV D.pop.fp i) ^ 2
        ∂(D.pop.PJ ι κ) ≤ D.pop.CL2 D.pop.fp Q i / (Fintype.card ι : ℝ) ∧
    ∫ q, |Mask.entC (D.path D.pop.fp q.1.1 q.1.2).core (sgdCols M).A i (θs s q.2) - tgtV D.pop.fp i|
        ∂(D.pop.PJ ι κ) ≤ Real.sqrt (D.pop.CL2 D.pop.fp Q i) * Q.s⁻¹ := by
  have := D.pL
  have := D.pR
  have := D.cm_nonneg
  have m8L := int_g0sqN (N := 8) D.famL D.PL mL (by positivity) (by positivity) D.norm_grL
  have m8R := int_g0sqN (N := 8) D.famR D.PR (h := fun x => x.1) mR zero_le_one (by positivity) D.norm_grR
  exact ⟨(D.pop.order_L2_ann D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec m8L m8R i hs).2,
    D.pop.order_L1_ann D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec m8L m8R i hs⟩

end SGDPop

end FrozenCGMT.MSR
